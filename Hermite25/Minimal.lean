module
public import Hermite25.Base

@[expose] public section


/- Discrete ground-state representation on the *whole* 25-cycle.
   Nothing is assumed about the parity, signs, or size of a competitor. -/
noncomputable section

namespace Gabor

def site (j : Fin 25) : ℕ := min j.val (25 - j.val)
def form (a : ℕ → ℝ) (f : Fin 25 → ℝ) : ℝ :=
  ∑ j, (a (site j) * (f j)^2 - 2 * f j * f (j+1))

set_option maxHeartbeats 2000000

theorem site_pos {a : ℕ → ℝ} {l : ℝ} {g : ℕ → ℝ} (h : Ground a l g) (j : Fin 25) :
    0 < g (site j) :=
  h.2.1 _ (by unfold site; omega)

theorem site_rec {a : ℕ → ℝ} (h0 : a 0 = 2) {l : ℝ} {g : ℕ → ℝ}
    (h : Ground a l g) (j : Fin 25) :
    (a (site j) - l) * g (site j) = g (site (j-1)) + g (site (j+1)) := by
  have hr := h.2.2.2.1
  have h12 : (a 12 - l) * g 12 = g 11 + g 13 := hr 12 (by decide) (by decide)
  rw [h.2.2.2.2] at h12
  have hs (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 12) :
      (a i - l) * g i = g (i+1) + g (i-1) :=
    (hr i hi hi').trans (add_comm _ _)
  fin_cases j
  · change (a 0 - l) * g 0 = g 1 + g 1
    rw [h0, h.2.2.1, two_mul]
  · exact hr 1 (by decide) (by decide)
  · exact hr 2 (by decide) (by decide)
  · exact hr 3 (by decide) (by decide)
  · exact hr 4 (by decide) (by decide)
  · exact hr 5 (by decide) (by decide)
  · exact hr 6 (by decide) (by decide)
  · exact hr 7 (by decide) (by decide)
  · exact hr 8 (by decide) (by decide)
  · exact hr 9 (by decide) (by decide)
  · exact hr 10 (by decide) (by decide)
  · exact hr 11 (by decide) (by decide)
  · exact h12
  · exact h12.trans (add_comm _ _)
  · exact hs 11 (by decide) (by decide)
  · exact hs 10 (by decide) (by decide)
  · exact hs 9 (by decide) (by decide)
  · exact hs 8 (by decide) (by decide)
  · exact hs 7 (by decide) (by decide)
  · exact hs 6 (by decide) (by decide)
  · exact hs 5 (by decide) (by decide)
  · exact hs 4 (by decide) (by decide)
  · exact hs 3 (by decide) (by decide)
  · exact hs 2 (by decide) (by decide)
  · exact hs 1 (by decide) (by decide)

private def loss (u f : Fin 25 → ℝ) (j : Fin 25) : ℝ :=
  u j * u (j+1) * (f j / u j - f (j+1) / u (j+1))^2

private theorem decomposition {a : ℕ → ℝ} (h0 : a 0 = 2) {l : ℝ}
    {g : ℕ → ℝ} (h : Ground a l g) (f : Fin 25 → ℝ) :
    form a f - l * ∑ j, (f j)^2 = ∑ j, loss (fun i => g (site i)) f j := by
  let u : Fin 25 → ℝ := fun i => g (site i)
  let q : Fin 25 → ℝ := fun i => u i / u (i+1) * (f (i+1))^2
  have shift : ∑ j : Fin 25, q (j-1) = ∑ j, q j := (Equiv.subRight 1).sum_comp q
  have addzero : ∑ j : Fin 25, (q (j-1) - q j) = 0 := by
    rw [Finset.sum_sub_distrib, shift, sub_self]
  change form a f - l * ∑ j, (f j)^2 = ∑ j, loss u f j
  rw [← add_zero (∑ j, loss u f j), ← addzero, ← Finset.sum_add_distrib,
      form, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Fintype.sum_congr
  intro j
  have hp : u j ≠ 0 := (site_pos h j).ne'
  have hn : u (j+1) ≠ 0 := (site_pos h (j+1)).ne'
  have hr : a (site j) = (u (j-1) + u (j+1))/u j + l := by
    apply sub_eq_iff_eq_add.mp
    exact ((div_eq_iff hp).mpr (site_rec h0 h j).symm).symm
  unfold q loss
  rw [sub_add_cancel, hr]
  field_simp
  ring

theorem minimal (a : ℕ → ℝ) (h0 : a 0 = 2) (l : ℝ) (g : ℕ → ℝ) (h : Ground a l g)
    (f : Fin 25 → ℝ) : l * ∑ j, (f j)^2 ≤ form a f := by
  rw [← sub_nonneg, decomposition h0 h f]
  exact Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_pos (site_pos h j) (site_pos h (j+1))).le (sq_nonneg _))

theorem attained (a : ℕ → ℝ) (h0 : a 0 = 2) (l : ℝ) (g : ℕ → ℝ) (h : Ground a l g) :
    l * ∑ j : Fin 25, (g (site j))^2 = form a (fun j => g (site j)) := by
  symm
  rw [← sub_eq_zero, decomposition h0 h]
  apply Finset.sum_eq_zero
  intro j _
  simp [loss, (site_pos h j).ne', (site_pos h (j+1)).ne']

theorem rigidity (a : ℕ → ℝ) (h0 : a 0 = 2) (l : ℝ) (g : ℕ → ℝ) (h : Ground a l g)
    (f : Fin 25 → ℝ) (he : l * ∑ j, (f j)^2 = form a f) :
    ∃ c : ℝ, ∀ j, f j = c * g (site j) := by
  let u : Fin 25 → ℝ := fun i => g (site i)
  have z : ∑ j, loss u f j = 0 := (decomposition h0 h f).symm.trans (sub_eq_zero.mpr he.symm)
  have hz : ∀ j ∈ Finset.univ, loss u f j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (mul_pos (site_pos h j) (site_pos h (j+1))).le (sq_nonneg _))).mp z
  have eq (j : Fin 25) : f j / u j = f (j+1) / u (j+1) := by
    have ez := hz j (Finset.mem_univ j)
    have pos : 0 < u j * u (j+1) := mul_pos (site_pos h j) (site_pos h (j+1))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ez).resolve_left pos.ne'))
  have e (j : Fin 25) : f j / u j = f 0 / u 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hi : i.castSucc + 1 = i.succ := by
        apply Fin.ext
        rw [Fin.val_add_one]
        rw [ite_eq_right (Fin.castSucc_ne_last i)]
        rfl
      have step := eq i.castSucc
      rw [hi] at step
      exact step.symm.trans ih
  refine ⟨f 0 / u 0, fun j => ?_⟩
  exact (div_eq_iff (site_pos h j).ne').mp (e j)


end Gabor
