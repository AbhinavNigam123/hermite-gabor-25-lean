module
public import Hermite25.Trig
public import Hermite25.GroundState
public import Hermite25.Minimal
public import Hermite25.Split
public import Hermite25.Completeness
public import Hermite25.Descent

@[expose] public section


/-! Closed theorem for the 25-dimensional unitary formulation. -/
noncomputable section
namespace Gabor
open scoped ComplexConjugate
set_option maxHeartbeats 1500000

abbrev Signal := Fin 25 → ℂ
def mass (x : Signal) := ∑ j, ‖x j‖^2
def liftReal (u : Fin 25 → ℝ) : Signal := fun j => (u j : ℂ)
def positiveUnit (l : ℝ) (u : Fin 25 → ℝ) : Prop :=
  (∀ j, 0 < u j) ∧ mass (liftReal u) = 1 ∧ cost (liftReal u) = l

def zak25 (x : Signal) : Grid := fun m n =>
  ∑ b : Q, conj (χ b n) * x (slot m b)
def proposed (x : Signal) : Signal :=
  assemble (synth (fun m n => phase (zak25 x m n)))

def Basis25 (x : Signal) : Prop :=
  Admissible25 x ∧ ∀ y : Signal, ∃ c : Q × Q → ℂ, ∀ j,
    y j = ∑ i : Q × Q, c i * atom25 x i.1 i.2 j

theorem as_basis (v : Grid) (h : ∀ m n, ‖v m n‖ = 1) : Basis25 (assemble (synth v)) :=
  ⟨gram25 v h,spans25 _ (gram25 v h)⟩

theorem scaled_cost (v : Grid) : 25 * cost (assemble (synth v)) = energy v := by
  rw [← energy_eq,oscillator_eq,Finset.sum_add_distrib,cost,fourier_identity]

theorem a_zero : A 0 = 2 := by norm_num [A]

theorem mass_split (x : Signal) :
    mass x = (∑ j, (x j).re^2) + ∑ j, (x j).im^2 := by
  rw [mass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]

theorem spectral {l : ℝ} {g : ℕ → ℝ} (h : Ground A l g) (x : Signal) :
    l * mass x ≤ cost x := by
  rw [mass_split,mul_add,cost_split]
  exact add_le_add (minimal A a_zero l g h (fun j => (x j).re))
    (minimal A a_zero l g h (fun j => (x j).im))

theorem real_cost (u : Fin 25 → ℝ) : cost (liftReal u) = form A u := by
  rw [cost_split]
  simp [liftReal,realForm,form,site]

theorem real_mass (u : Fin 25 → ℝ) : mass (liftReal u) = ∑ j, (u j)^2 := by
  simp [mass_split,liftReal]

theorem unit_exists {l : ℝ} {g : ℕ → ℝ} (h : Ground A l g) :
    ∃ u, positiveUnit l u := by
  let t := ∑ j : Fin 25, (g (site j))^2
  have tp : 0 < t := by
    apply Finset.sum_pos
    · intro j _
      exact pow_pos (site_pos h j) 2
    · exact Finset.univ_nonempty
  let c := (Real.sqrt t)⁻¹
  have cp : 0 < c := by unfold c; positivity
  have eq : c^2*t = 1 := by
    rw [show c = (Real.sqrt t)⁻¹ by rfl,inv_pow,Real.sq_sqrt tp.le,inv_mul_cancel₀ tp.ne']
  refine ⟨fun j => c*g (site j), fun j => mul_pos cp (site_pos h j),?_,?_⟩
  · rw [real_mass]
    simp_rw [mul_pow, ← Finset.mul_sum]
    exact eq
  · rw [real_cost]
    calc
      _ = c^2 * form A (fun j => g (site j)) := by
        unfold form
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = l := by rw [← attained A a_zero l g h, mul_left_comm,eq,mul_one]

theorem unique_ray {l : ℝ} {g : ℕ → ℝ} (h : Ground A l g)
    {u : Fin 25 → ℝ} (hu : positiveUnit l u) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, u j = c * g (site j) := by
  have he : l * ∑ j, (u j)^2 = form A u := by
    rw [← real_mass,← real_cost,hu.2.1,hu.2.2,mul_one]
  obtain ⟨c,hc⟩ := rigidity A a_zero l g h u he
  refine ⟨c,?_,hc⟩
  by_contra! hn
  exact (hu.1 0).not_ge ((hc 0).le.trans (mul_nonpos_of_nonpos_of_nonneg hn (site_pos h 0).le))

theorem chi_negate (b n : Q) : conj (χ b n) = χ (-b) n := by
  apply mul_right_cancel₀ (show χ b n ≠ 0 by
    apply norm_ne_zero_iff.mp
    rw [chi_norm]; norm_num)
  rw [conj_sq,chi_norm, ← chi_add,neg_add_cancel,chi_zero]
  norm_num

theorem raw_identity {u : Fin 25 → ℝ} {g : ℕ → ℝ} {c : ℝ}
    (hs : ∀ j, u j = c * g (site j)) (m n : Q) :
    zak25 (liftReal u) m n = (c:ℂ) * raw g m n := by
  unfold zak25 raw liftReal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hs,Complex.ofReal_mul,chi_negate]
  change Z ^ (-b*n).val * ((c:ℂ) * (g (site (slot m b)) : ℂ)) =
    (c:ℂ) * ((g (site (slot m b)) : ℂ) * Z ^ (-b*n).val)
  ring

theorem phase_scale {c : ℝ} (hc : 0 < c) (z : ℂ) : phase ((c:ℂ)*z) = phase z := by
  unfold phase
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hc.ne')

theorem verified_roots : Roots := by
  simpa [Roots,B] using trig

/-- No mathematical hypotheses. The unitary transform, admissibility, ground
state, canonical choice and strict improvement all refer to the same 25-cycle. -/
theorem counterexample25 :
    ∃ l : ℝ, (∀ x : Signal, l * mass x ≤ cost x) ∧
    (∃ u, positiveUnit l u) ∧
    ∀ u, positiveUnit l u →
    (∀ m n, zak25 (liftReal u) m n ≠ 0) ∧
    Basis25 (proposed (liftReal u)) ∧
    (∀ m n, (Real.sqrt 5 : ℂ) * zak25 (proposed (liftReal u)) m n =
      phase (zak25 (liftReal u) m n)) ∧
    ∃ w : Signal, Basis25 w ∧
      25 * cost w + 3/1000 < 25 * cost (proposed (liftReal u)) := by
  obtain ⟨l,g,hg,sm⟩ := exists_ground A coefficients
  refine ⟨l,spectral hg,unit_exists hg,?_⟩
  intro u hu
  obtain ⟨c,cp,hs⟩ := unique_ray hg hu
  have nz := allnz (sizes sm) (known verified_roots)
  have ph : (fun m n => phase (zak25 (liftReal u) m n)) = candidate g := by
    funext m n
    rw [raw_identity hs,phase_scale cp]; rfl
  have unit : ∀ m n, ‖candidate g m n‖ = 1 := fun m n => phase_unit _ (nz m n)
  have prop : proposed (liftReal u) = assemble (synth (candidate g)) := by rw [proposed,ph]
  rw [prop]
  refine ⟨?_,as_basis _ unit,?_,assemble (synth (competitor (candidate g))),
    as_basis _ (unit_competitor _ unit),?_⟩
  · intro m n
    rw [raw_identity hs]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr cp.ne') (nz m n)
  · intro m n
    rw [raw_identity hs,phase_scale cp]
    simp only [zak25,assemble_slot]
    exact zak_synth_scaled (candidate g) m n
  · rw [scaled_cost,scaled_cost]
    exact descent (sizes sm) verified_roots

/-- The literal negation of exact minimization. An alternative positive
ground vector cannot rescue the universal claim. -/
def exactOptimality25 : Prop :=
  ∃ (l : ℝ) (u : Fin 25 → ℝ), (∀ x : Signal, l * mass x ≤ cost x) ∧
    positiveUnit l u ∧ ∀ w : Signal, Basis25 w →
      cost (proposed (liftReal u)) ≤ cost w

theorem not_exactOptimality25 : ¬ exactOptimality25 := by
  obtain ⟨l,hl,⟨u,hu⟩,bad⟩ := counterexample25
  rintro ⟨k,v,hk,hv,minimizes⟩
  have e : l = k := by
    have a := hl (liftReal v)
    have b := hk (liftReal u)
    rw [hv.2.1,hv.2.2,mul_one] at a
    rw [hu.2.1,hu.2.2,mul_one] at b
    exact le_antisymm a b
  subst k
  obtain ⟨_,_,_,w,hw,gain⟩ := bad v hv
  linarith only [minimizes w hw,gain]

end Gabor
