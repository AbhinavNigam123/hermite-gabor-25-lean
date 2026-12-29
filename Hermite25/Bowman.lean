module
public import Hermite25.Local

@[expose] public section


/-! The sign, normalization and direct modulus constraint in Bowman (3.7).
Coordinates are j=m+5b on input and m+5n on output. -/
noncomputable section
namespace Gabor.Bowman
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1600000

def negF (x : Signal) (k : Fin 25) : ℂ :=
  (∑ j : Fin 25, W ^ (-(j*k)).val * x j) / 5

def objective (x : Signal) : ℝ :=
  (∑ j : Fin 25, ‖x (j+1) - x j‖^2) +
  (∑ j : Fin 25, ‖negF x (j+1) - negF x j‖^2)

def ZB (x : Signal) : Grid := fun m n =>
  (∑ b : Q, conj (χ b n) * x (slot m b)) / (Real.sqrt 5 : ℂ)

def feasible (x : Signal) : Prop := ∀ m n, ‖ZB x m n‖^2 = 1/25

def Zadj (G : Grid) : Signal := assemble (fun m b =>
  (∑ n : Q, χ b n * G m n) / (Real.sqrt 5 : ℂ))

def pointwise (G : Grid) : Grid := fun m n => phase (G m n) / 5
def canonical (x : Signal) : Signal := Zadj (pointwise (ZB x))

theorem negF_eq (x : Signal) (k : Fin 25) : negF x k = F x (-k) := by
  simp [negF,F,mul_neg]

theorem objective_eq (x : Signal) : objective x = cost x := by
  let e := (Equiv.addRight (1 : Fin 25)).trans (Equiv.neg (Fin 25))
  unfold objective cost
  congr 1
  · exact sum_congr rfl (fun i _ => by rw [norm_sub_rev])
  · rw [← e.sum_comp (fun k => ‖F x k - F x (k+1)‖^2)]
    apply sum_congr rfl
    intro i _
    change ‖negF x (i+1) - negF x i‖^2 = ‖F x (-(i+1)) - F x (-(i+1)+1)‖^2
    rw [negF_eq, negF_eq, show -(i+1)+1 = -i by abel]

theorem normalized (x : Signal) (m n : Q) :
    ZB x m n = (Real.sqrt 5 : ℂ)⁻¹ * zak25 x m n := by
  unfold ZB zak25
  rw [div_eq_mul_inv,mul_comm]

theorem canonical_eq (x : Signal) : canonical x = proposed x := by
  unfold canonical Zadj proposed
  apply congrArg assemble
  funext m b
  have eq (n : Q) : phase (ZB x m n) = phase (zak25 x m n) := by
    rw [normalized, ← Complex.ofReal_inv, phase_scale (by positivity)]
  simp only [pointwise,eq,synth,line,scale,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
  ring

theorem ZB_synth (v : Grid) (m n : Q) :
    ZB (assemble (synth v)) m n = v m n / 5 := by
  have r : (Real.sqrt 5 : ℂ)^2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h : (Real.sqrt 5 : ℂ) * zak25 (assemble (synth v)) m n = v m n := by
    simp only [zak25,assemble_slot]
    exact zak_synth_scaled v m n
  rw [normalized]
  conv_rhs => rw [← h, ← r]
  have nz : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

theorem flat (v : Grid) (hv : ∀ m n, ‖v m n‖ = 1) : feasible (assemble (synth v)) := by
  intro m n
  rw [ZB_synth, norm_div, hv]
  norm_num

def positive (l : ℝ) (u : Fin 25 → ℝ) : Prop :=
  (∀ j, 0 < u j) ∧ mass (liftReal u) = 1 ∧ objective (liftReal u) = l

/-- Explicit single-coordinate descent for the negative-DFT problem.
The changed coefficient is at zero-based flat index 11. -/
theorem direct25 :
    ∃ l : ℝ, (∀ x : Signal, l * mass x ≤ objective x) ∧
    (∃ u, positive l u) ∧
    ∀ u, positive l u →
      let p := canonical (liftReal u)
      (∀ m n, ZB (liftReal u) m n ≠ 0) ∧ feasible p ∧ Basis25 p ∧
      (∀ m n, ZB p m n = phase (ZB (liftReal u) m n) / 5) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1/50 → ∃ w : Signal, feasible w ∧ Basis25 w ∧
        (∀ m n, ZB w m n = vary t (fun i j => phase (ZB (liftReal u) i j)) m n / 5) ∧
        w 0 = p 0 ∧
        (1+t^2)*(25 * mass (w-p)) = 4*t^2 ∧
        objective w + 3*t/500 < objective p ∧
        (t = 1/100 → 25 * objective w + 3/1000 < 25 * objective p) := by
  obtain ⟨l,g,hg,sm⟩ := exists_ground A coefficients
  have he (u) : positive l u ↔ positiveUnit l u := by
    simp only [positive,positiveUnit,objective_eq]
  obtain ⟨u0,h0⟩ := unit_exists hg
  refine ⟨l, fun x => by rw [objective_eq]; exact spectral hg x, ⟨u0,(he _).mpr h0⟩,?_⟩
  intro u hu
  obtain ⟨c,cp,hs⟩ := unique_ray hg ((he _).mp hu)
  have nz := allnz (sizes sm) (known verified_roots)
  have ph : (fun m n => phase (zak25 (liftReal u) m n)) = candidate g := by
    funext m n
    rw [raw_identity hs,phase_scale cp]; rfl
  have phb : (fun i j => phase (ZB (liftReal u) i j)) = candidate g := by
    funext m n
    rw [normalized, ← Complex.ofReal_inv, phase_scale (by positivity)]
    exact congrFun (congrFun ph m) n
  have unit : ∀ m n, ‖candidate g m n‖ = 1 := fun m n => phase_unit _ (nz m n)
  have prop : canonical (liftReal u) = assemble (synth (candidate g)) := by
    rw [canonical_eq,proposed,ph]
  dsimp only
  rw [prop]
  refine ⟨?_,flat _ unit,as_basis _ unit,?_,?_⟩
  · intro m n
    rw [normalized,raw_identity hs]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr cp.ne') (nz m n))
  · intro m n
    rw [ZB_synth, ← phb]
  intro t ht ht'
  have hv := vary_unit _ unit t
  refine ⟨assemble (synth (vary t (candidate g))), flat _ hv, as_basis _ hv,
    ?_,?_,vary_distance _ unit t,?_,?_⟩
  · intro m n
    rw [ZB_synth,phb]
  · change synth (vary t (candidate g)) 0 0 = synth (candidate g) 0 0
    simp [synth,line,vary]
  · rw [objective_eq,objective_eq]
    linarith only [scaled_cost (candidate g),scaled_cost (vary t (candidate g)),
      vary_decrease (sizes sm) ht ht']
  · intro h
    subst t
    rw [objective_eq,objective_eq,scaled_cost,scaled_cost]
    obtain ⟨hj,hp⟩ := gain (sizes sm) verified_roots
    linarith only [hj,hp,vary_gain (candidate g) (1/100)]
end Gabor.Bowman
