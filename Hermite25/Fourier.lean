module
public import Hermite25.Base

@[expose] public section


/-!
Dimension-25 Parseval identity for the positive-exponent Fourier matrix
and conjugation of the cyclic first difference by that matrix.
-/
noncomputable section
namespace Gabor
open Real ComplexConjugate

def F (f : Fin 25 → ℂ) (k : Fin 25) : ℂ :=
  (∑ j : Fin 25, W ^ (j*k).val * f j) / 5

private def omega (j : Fin 25) : ℂ := W ^ j.val

private theorem omega_period : W^25 = 1 := by
  unfold W θ
  rw [← Complex.exp_natCast_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring

private theorem omega_zero : omega 0 = 1 := by simp [omega]

private theorem omega_add (u v : Fin 25) : omega (u+v) = omega u * omega v := by
  unfold omega
  rw [Fin.val_add, ← pow_add]
  set n := u.val + v.val
  calc
    W ^ (n % 25) = W ^ (n % 25) * (W ^ 25) ^ (n / 25) := by simp [omega_period]
    _ = W ^ n := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem omega_conj (x : Fin 25) : conj (omega x) = omega (-x) := by
  have hn : omega x ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  apply mul_left_cancel₀ hn
  rw [← omega_add, add_neg_cancel, omega_zero, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, omega, norm_pow, W, Complex.norm_exp_ofReal_mul_I]
  simp

private theorem omega_faithful {j : Fin 25} (hj : j ≠ 0) : omega j ≠ 1 := by
  intro he
  have eq := congrArg Complex.re he
  unfold omega W at eq
  rw [← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.one_re] at eq
  have hp : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
  have hpr : (0:ℝ) < j.val := by exact_mod_cast hp
  have hpl : (j.val:ℝ) < 25 := by exact_mod_cast j.isLt
  have ht : 0 < θ := by unfold θ; positivity
  have hl : 0 < j.val * θ := mul_pos hpr ht
  have hu : (j.val:ℝ)*θ < 2*π := by
    calc
      _ < 25 * θ := mul_lt_mul_of_pos_right hpl ht
      _ = 2 * π := by unfold θ; ring
  exact (ne_of_gt hl) ((Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith only [pi_pos,hl]) hu).mp eq)

private theorem character_sum (j : Fin 25) :
    (∑ k : Fin 25, omega (j*k)) = if j = 0 then 25 else 0 := by
  by_cases h : j = 0
  · subst j
    simp [omega_zero]
  rw [ite_eq_right h]
  have e : (∑ k : Fin 25, omega (j*k)) * omega j =
      (∑ k : Fin 25, omega (j*k)) * 1 := by
    rw [mul_one, Finset.sum_mul]
    calc
      _ = ∑ k : Fin 25, omega (j*(k+1)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_add,mul_one,omega_add]
      _ = _ := Equiv.sum_comp (Equiv.addRight (1 : Fin 25)) (fun k => omega (j*k))
  exact (mul_eq_mul_left_iff.mp e).resolve_left (omega_faithful h)

private theorem pair_sum (i j : Fin 25) (x y : ℂ) :
    (∑ k : Fin 25, (omega (i*k) * x) * conj (omega (j*k) * y)) =
      if i = j then 25 * (x * conj y) else 0 := by
  calc
    _ = (∑ k : Fin 25, omega ((i-j)*k)) * (x * conj y) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul, omega_conj, sub_mul, sub_eq_add_neg, omega_add]
      ring
    _ = _ := by
      rw [character_sum]
      by_cases h : i = j
      · rw [ite_eq_left (sub_eq_zero.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt sub_eq_zero.mp h), ite_eq_right h, zero_mul]

private theorem raw (f : Fin 25 → ℂ) :
    (∑ k : Fin 25, (∑ j : Fin 25, omega (j*k) * f j) *
      conj (∑ j : Fin 25, omega (j*k) * f j)) =
    25 * ∑ j : Fin 25, f j * conj (f j) := by
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [pair_sum]
  simp

theorem parseval25 (f : Fin 25 → ℂ) :
    (∑ k : Fin 25, ‖F f k‖^2) = ∑ j : Fin 25, ‖f j‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj]
  apply mul_left_cancel₀ (show (25 : ℂ) ≠ 0 by norm_num)
  rw [← raw f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold F omega
  rw [map_div₀, map_ofNat]
  ring

theorem fourier_identity (f : Fin 25 → ℂ) :
    (∑ j : Fin 25, ‖F f j - F f (j+1)‖^2) = ∑ j : Fin 25, ‖f j - W^j.val * f j‖^2 := by
  rw [← parseval25 (fun j => f j - W^j.val * f j)]
  apply Finset.sum_congr rfl
  intro k _
  have eq : F f k - F f (k+1) = F (fun j => f j - W^j.val * f j) k := by
    unfold F
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change omega (j*k) * f j - omega (j*(k+1)) * f j =
      omega (j*k) * (f j - omega j * f j)
    rw [mul_add, mul_one, omega_add]
    ring
  rw [eq]

end Gabor
