module
public import Hermite25.Counterexample

@[expose] public section


/-! An explicit path of lower-energy orthonormal Gabor generators, through
the normalized Hermite candidate. The distance is in the original signal. -/
noncomputable section
open Finset
namespace Gabor

def rotateAt (t : ℝ) (z : ℂ) : ℂ :=
  ⟨((1-t^2)*z.re - 2*t*z.im)/(1+t^2), ((1-t^2)*z.im + 2*t*z.re)/(1+t^2)⟩

def vary (t : ℝ) (v : Grid) : Grid := fun m n =>
  if m = 1 ∧ n = 2 then rotateAt t (v 1 2) else v m n

theorem rotate_sq (t : ℝ) (z : ℂ) : ‖rotateAt t z‖^2 = ‖z‖^2 := by
  have ht : 0 < 1+t^2 := by positivity
  simp only [Complex.sq_norm, Complex.normSq_apply, rotateAt]
  field_simp
  ring

theorem rotate_diff (t : ℝ) (z : ℂ) :
    (1+t^2) * ‖rotateAt t z - z‖^2 = 4*t^2 * ‖z‖^2 := by
  have ht : 0 < 1+t^2 := by positivity
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, rotateAt]
  field_simp
  ring

theorem vary_unit (v : Grid) (hv : ∀ m n, ‖v m n‖ = 1) (t : ℝ) :
    ∀ m n, ‖vary t v m n‖ = 1 := by
  intro m n
  unfold vary
  split
  · have hw := rotate_sq t (v 1 2)
    rw [hv] at hw
    nlinarith [norm_nonneg (rotateAt t (v 1 2))]
  · exact hv m n

theorem vary_local (v : Grid) (t : ℝ) :
    energy v - energy (vary t v) = around v (v 1 2) - around v (rotateAt t (v 1 2)) := by
  unfold energy
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_five,around]
  simp [vary, show (0 : Q) ≠ 1 by decide,
    show (0 : Q) ≠ 2 by decide,
    show (0 : Q) ≠ 4 by decide,
    show (1 : Q) ≠ 2 by decide,
    show (1 : Q) ≠ 4 by decide,
    show (2 : Q) ≠ 1 by decide,
    show (2 : Q) ≠ 4 by decide,
    show (3 : Q) ≠ 1 by decide,
    show (3 : Q) ≠ 2 by decide,
    show (3 : Q) ≠ 4 by decide,
    show (4 : Q) ≠ 1 by decide,
    show (4 : Q) ≠ 2 by decide, show (1 : Q) + 1 = 2 by decide, show (2 : Q) + 1 = 3 by decide,
    show (3 : Q) + 1 = 4 by decide, show (4 : Q) + 1 = 0 by decide]
  ring

theorem vary_gain (v : Grid) (t : ℝ) :
    (1+t^2)*(energy v-energy (vary t v)) = 4*t*(J v-t*P v) := by
  rw [vary_local,local_identity,rotate_sq,sub_self,mul_zero,zero_add]
  have ht : 0 < 1+t^2 := by positivity
  unfold J P rotateAt
  dsimp
  field_simp
  ring

theorem distance_formula (v w : Grid) :
    25 * mass (assemble (synth v) - assemble (synth w)) =
      ∑ m : Q, ∑ n : Q, ‖v m n - w m n‖^2 := by
  unfold mass
  rw [← sum_slots, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simpa only [Pi.sub_apply, assemble_slot, synth, line_sub] using
    norm_line (fun n => v m n - w m n)

theorem vary_distance (v : Grid) (hv : ∀ m n, ‖v m n‖ = 1) (t : ℝ) :
    (1+t^2)*(25 * mass (assemble (synth (vary t v)) - assemble (synth v))) = 4*t^2 := by
  rw [distance_formula]
  have hs : ∀ m n, ‖vary t v m n - v m n‖^2 =
      if m = 1 then (if n = 2 then ‖rotateAt t (v 1 2) - v 1 2‖^2 else 0) else 0 := by
    intro m n
    by_cases hm : m = 1
    · subst m
      by_cases hn : n = 2
      · subst n; simp [vary]
      · simp [vary, hn]
    · simp [vary, hm]
  simp_rw [hs]
  simp [Finset.sum_ite_irrel, rotate_diff, hv]

theorem vary_decrease {g : ℕ → ℝ} (hg : Sizes g) {t : ℝ}
    (ht : 0 < t) (hs : t ≤ 1/50) :
    energy (vary t (candidate g)) + 3*t/20 < energy (candidate g) := by
  obtain ⟨hj,hp⟩ := gain hg verified_roots
  have hi : 3*(1+t^2)/20 < 4*(J (candidate g) - t*P (candidate g)) := by
    nlinarith [mul_le_mul_of_nonneg_left hp ht.le,
      mul_le_mul_of_nonneg_left hs ht.le]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+t^2 by positivity)
  linarith only [mul_lt_mul_of_pos_left hi ht, vary_gain (candidate g) t]

/-- With the Euclidean squared radius measured on the 25 signal entries,
there are improved admissible generators in every punctured ball.
For radii ε ≤ 1/50 the certified scaled decrease is at least .15 ε. -/
theorem no_local_minimum25 :
    ∃ l : ℝ, (∀ x : Signal, l * mass x ≤ cost x) ∧
    (∃ u, positiveUnit l u) ∧
    ∀ u, positiveUnit l u → Basis25 (proposed (liftReal u)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ w : Signal, Basis25 w ∧
      0 < mass (w - proposed (liftReal u)) ∧
      mass (w - proposed (liftReal u)) < ε^2 ∧
      25 * cost w + 3 * min ε (1/50) / 20 < 25 * cost (proposed (liftReal u)) := by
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
  refine ⟨as_basis _ unit,?_⟩
  intro ε he
  let t := min ε (1/50)
  have ht : 0 < t := lt_min he (by norm_num)
  have hs' : t ≤ 1/50 := min_le_right _ _
  have hl : t ≤ ε := min_le_left _ _
  refine ⟨_,as_basis _ (vary_unit _ unit t),?_,?_,?_⟩
  · apply pos_of_mul_pos_right _ (show 0 ≤ (1+t^2)*25 by positivity)
    rw [mul_assoc, vary_distance _ unit]
    positivity
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1+t^2)*25 by positivity)
    rw [mul_assoc, vary_distance _ unit]
    nlinarith [sq_pos_of_pos he, sq_nonneg (t*ε), pow_le_pow_left₀ ht.le hl 2]
  · rw [scaled_cost,scaled_cost]
    exact vary_decrease (sizes sm) ht hs'

end Gabor
