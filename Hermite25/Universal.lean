module
public import Hermite25.Orbit

@[expose] public section
/- Adapted here from the 06 Sharp proof. Expose the rotation for all real t. -/

/- Standalone strengthening of the frozen orbit theorem, using its verified lemmas.
   The common construction is adapted from Hermite25/Orbit.lean.
   The count below charges a boundary edge once, an internal edge four times. -/
noncomputable section
namespace Gabor.Orbit
open Finset Bowman
open scoped ComplexConjugate
set_option maxHeartbeats 4000000

def price (a b : ℤ) : ℤ :=
  if a = 0 then b^2 else if b = 0 then a^2 else 2*(a^2+b^2)

lemma tariff (t : ℝ) (a b : ℤ) (x y : ℂ)
    (hx : (1+t^2)*‖x‖^2 = (a:ℝ)^2*(4*t^2))
    (hy : (1+t^2)*‖y‖^2 = (b:ℝ)^2*(4*t^2)) :
    (1+t^2)*‖x-y‖^2 ≤ (price a b : ℝ)*(4*t^2) := by
  unfold price
  by_cases ha : a = 0
  · have h : x = 0 := by
      simp [ha] at hx
      exact hx.resolve_left (by positivity)
    simp [ha,h] at hy ⊢
    linarith
  by_cases hb : b = 0
  · have h : y = 0 := by
      simp [hb] at hy
      exact hy.resolve_left (by positivity)
    simp [ha,hb,h] at hx ⊢
    linarith
  simp only [ha, hb, ite_false, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_pow]
  have d : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
    nlinarith [norm_sub_le x y, norm_nonneg (x-y), sq_nonneg (‖x‖-‖y‖)]
  linarith only [mul_le_mul_of_nonneg_left d (show 0 ≤ 1+t^2 by positivity),hx,hy]

def bill (i j : Q) := price (full (i+1) j) (full i j) + price (full i (j+1)) (full i j)

lemma eightEnergy (v : Grid) (t : ℝ) (unit : ∀ i j, ‖v i j‖=1) :
    (1+t^2)*energy (act v t full - v) ≤ 160*t^2 := by
  let z := act v t full - v
  have h (i j : Q) : (1+t^2)*‖z i j‖^2 = (full i j : ℝ)^2*(4*t^2) := by
    have e := rotate_diff ((full i j : ℝ)*t) (v i j)
    rw [unit] at e
    have a : ∀ i j, full i j = 0 ∨ full i j = 1 ∨ full i j = -1 := by decide
    change (1+t^2)*‖rotateAt _ (v i j) - v i j‖^2 = _
    rcases a i j with k|k|k <;> simp [k] at e ⊢ <;> linarith
  have count : (∑ i : Q, ∑ j : Q, (bill i j : ℝ)) = 40 := by
    exact_mod_cast (show (∑ i : Q, ∑ j : Q, bill i j) = (40:ℤ) by decide)
  have rhs : 160*t^2 = ∑ i : Q, ∑ j : Q, (bill i j : ℝ)*(4*t^2) := by
    simp_rw [← sum_mul]
    rw [count]
    ring
  change (1+t^2)*energy z ≤ _
  rw [rhs,energy,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_add,bill,Int.cast_add,add_mul _ _ (4*t^2)]
  apply add_le_add
  · apply tariff
    · split
      · subst i
        simpa [Z,norm_mul,norm_pow,root_unit,show (4:Q)+1=0 by decide] using h 0 j
      · exact h _ _
    · exact h _ _
  · apply tariff
    · exact h _ _
    · simpa [norm_mul,norm_pow,root_unit] using h i j

theorem allGain :
    ∃ l : ℝ, (∀ x : Signal, l * mass x ≤ objective x) ∧
    (∃ u, positive l u) ∧
    ∀ u, positive l u →
      let p := canonical (liftReal u)
      (∀ m n, ZB (liftReal u) m n ≠ 0) ∧
      (∀ m n, ZB p m n = phase (ZB (liftReal u) m n) / 5) ∧
      p 0 = 1 / (Real.sqrt 5 : ℂ) ∧ realFixed p ∧ feasible p ∧ Basis25 p ∧
      ∀ t : ℝ, ∃ w : Signal, realFixed w ∧ feasible w ∧ Basis25 w ∧
        (∀ m n, ZB w m n = rotateAt ((full m n : ℝ)*t) (phase (ZB (liftReal u) m n)) / 5) ∧
        w 0 = p 0 ∧ (1+t^2)*(25 * mass (w-p)) = 32*t^2 ∧
        (0 < t → t ≤ 1/100 → 25 * objective w + 2*t < 25 * objective p) := by
  obtain ⟨l,g,hg,sm⟩ := exists_ground A coefficients
  have he (u) : positive l u ↔ positiveUnit l u := by
    simp only [positive,positiveUnit,objective_eq]
  obtain ⟨u0,h0⟩ := unit_exists hg
  refine ⟨l, fun x => by rw [objective_eq]; exact spectral hg x, ⟨u0,(he _).mpr h0⟩,?_⟩
  intro u hu
  obtain ⟨hc,hp,hs⟩ := unique_ray hg ((he _).mp hu)
  let v := candidate g
  obtain ⟨hv,hh⟩ := symmGround hg ((he _).mp hu)
  change R v = v at hv
  change H v = v at hh
  have unit : ∀ m n, ‖v m n‖ = 1 := fun m n =>
    phase_unit _ (allnz (sizes sm) (known verified_roots) m n)
  have ph (m n : Q) : phase (zak25 (liftReal u) m n) = v m n := by
    rw [raw_identity hs,phase_scale hp]; rfl
  have prop : canonical (liftReal u) = S v := by
    simp only [canonical_eq,proposed,ph,S]
  dsimp only
  rw [prop]
  refine ⟨?_,?_,?_,fixedBoth (by rw [CS,hh]) (by rw [FS,hv]), flat _ unit, as_basis _ unit,?_⟩
  · intro m n
    rw [normalized,raw_identity hs]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (allnz (sizes sm) (known verified_roots) m n))
  · intro m n
    rw [S,ZB_synth,normalized,← Complex.ofReal_inv,phase_scale (by positivity),ph]
  · have axis (n : Q) : v 0 n = 1 := by
      have h0 := congrFun (congrFun hv 0) n
      simp only [R, Fin.val_zero, zero_mul, pow_zero, one_mul, neg_zero] at h0
      rw [← h0, ← ph]
      let r : ℝ := ∑ b : Q, u (slot n b)
      have rp : 0 < r := sum_pos (fun b _ => hu.1 _) univ_nonempty
      have ze : zak25 (liftReal u) n 0 = (r : ℂ) := by
        simp [zak25, χ, liftReal, r]
      rw [ze,phase,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,
        div_self (Complex.ofReal_ne_zero.mpr rp.ne')]
    change synth v 0 0 = _
    simp [synth,line,χ,axis,scale]
  intro t
  let y := act v t full
  have hy : ∀ m n, ‖y m n‖ = 1 := by
    intro m n
    have e := rotate_sq ((full m n : ℝ)*t) (v m n)
    rw [unit] at e
    change ‖y m n‖^2 = 1^2 at e
    nlinarith [norm_nonneg (y m n)]
  refine ⟨S y, fixedBoth ?_ ?_, flat _ hy, as_basis _ hy, ?_, ?_, dist _ _ unit, ?_⟩
  · have h : c full = full := by funext i j; exact (show ∀ m n, c full m n = full m n by decide) i j
    rw [CS,show H y = y by unfold y; rw [← actH,hh,h]]
  · have h : r full = full := by funext i j; exact (show ∀ m n, r full m n = full m n by decide) i j
    rw [FS,show R y = y by unfold y; rw [← actR,hv,h]]
  · intro m n
    rw [S,ZB_synth,normalized,← Complex.ofReal_inv,phase_scale (by positivity),ph]
    rfl
  · have eq : y 0 = v 0 := by
      funext n
      simp [y,act,show ∀ j, full 0 j = 0 by decide]
    change synth y 0 0 = synth v 0 0
    rw [synth,eq]; rfl
  · intro ht ht'
    have ub : (1+t^2)*energy (y-v) ≤ 160*t^2 := eightEnergy v t unit
    have resp := orbitResponse v t hv hh
    unfold response at resp
    change energy v + energy (y-v) - energy y = _ at resp
    have se := singleEnergy v t unit
    have gain1 := vary_gain v t
    obtain ⟨hj,hp'⟩ := gain (sizes sm) verified_roots
    change 11439 ≤ 100000*J v at hj
    change 100000*P v ≤ 384276 at hp'
    have strict : (1+t^2)*2 < 32*(J v - t*P v) - 32*t := by
      nlinarith [mul_le_mul_of_nonneg_left hp' ht.le,
        mul_le_mul_of_nonneg_left ht' ht.le]
    rw [objective_eq,objective_eq,← scaled,← scaled]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+t^2 by positivity)
    linarith only [ub,congrArg (fun z : ℝ => (1+t^2)*z) resp,se,gain1,
      mul_lt_mul_of_pos_right strict ht]


end Gabor.Orbit
