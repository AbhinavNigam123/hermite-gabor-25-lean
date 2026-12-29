module
public import Hermite25.Base
public import Hermite25.Fourier

@[expose] public section


/-!
The real cyclic Jacobi quadratic form underlying the full complex
difference objective.  The two Hermitian components decouple.
-/
noncomputable section
namespace Gabor
open Real

def realForm (f : Fin 25 → ℝ) :=
  ∑ j : Fin 25, (A (min j.val (25-j.val)) * (f j)^2 - 2*f j * f (j+1))

def cost (f : Fin 25 → ℂ) :=
  (∑ j : Fin 25, ‖f j - f (j+1)‖^2) + ∑ j : Fin 25, ‖F f j - F f (j+1)‖^2

private theorem angle_reflect (j : Fin 25) :
    cos ((min j.val (25-j.val) : ℕ) * θ) = (W^j.val).re := by
  unfold W
  rw [← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rcases le_total j.val (25-j.val) with hl|hr
  · rw [min_eq_left hl]
  · rw [min_eq_right hr, Nat.cast_sub (le_of_lt j.isLt)]
    have eq : ((↑(25 : ℕ) : ℝ) - j.val) * θ = 2*π - j.val * θ := by
      unfold θ
      push_cast
      ring
    rw [eq, cos_two_pi_sub]

private theorem pointwise (j : Fin 25) (x y : ℂ) :
    ‖x-y‖^2 + ‖x-W^j.val*x‖^2 + (‖x‖^2-‖y‖^2) =
    (A (min j.val (25-j.val))*x.re^2 - 2*x.re*y.re) +
    (A (min j.val (25-j.val))*x.im^2 - 2*x.im*y.im) := by
  have e : x-W^j.val*x = (1-W^j.val)*x := by ring
  have u : ‖W^j.val‖^2 = 1 := by
    rw [norm_pow, W, Complex.norm_exp_ofReal_mul_I]
    simp
  unfold A
  rw [angle_reflect, e, norm_mul, mul_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im] at u ⊢
  linear_combination (x.re^2+x.im^2) * u

theorem cost_split (f : Fin 25 → ℂ) :
    cost f = realForm (fun j => (f j).re) + realForm (fun j => (f j).im) := by
  have hz : (∑ j : Fin 25, (‖f j‖^2 - ‖f (j+1)‖^2)) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1:Fin 25)) (fun j => ‖f j‖^2)).symm
  unfold cost realForm
  rw [fourier_identity, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  conv_lhs =>
    rw [← add_zero (∑ j : Fin 25, (‖f j - f (j+1)‖^2 + ‖f j - W^j.val*f j‖^2)),
      ← hz, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact pointwise j (f j) (f (j+1))

end Gabor
