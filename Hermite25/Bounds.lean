module
public import Hermite25.Base

@[expose] public section

noncomputable section
namespace Gabor
set_option maxHeartbeats 1500000

/-- Fixed denominator intervals. Every endpoint check is an integer inequality. -/
def B (x : ℝ) (l u : ℤ) : Prop := (l:ℝ) ≤ 100000*x ∧ 100000*x ≤ (u:ℝ)
variable {x y : ℝ} {a b c d l u : ℤ}
theorem B.add (h : B x a b) (k : B y c d) : B (x+y) (a+c) (b+d) := by
  unfold B at *
  push_cast
  constructor <;> linarith
theorem B.sub (h : B x a b) (k : B y c d) : B (x-y) (a-d) (b-c) := by
  unfold B at *
  push_cast
  constructor <;> linarith
theorem B.neg (h : B x a b) : B (-x) (-b) (-a) := by
  unfold B at *
  push_cast
  constructor <;> linarith
theorem B.widen (h : B x a b) (m : l ≤ a ∧ b ≤ u) : B x l u := by
  exact ⟨le_trans (by exact_mod_cast m.1 : (l:ℝ) ≤ a) h.1,
    le_trans h.2 (by exact_mod_cast m.2 : (b:ℝ) ≤ u)⟩
theorem between (x y a b c d l u : ℝ) (h : a ≤ x ∧ x ≤ b) (k : c ≤ y ∧ y ≤ d)
    (e : l ≤ a*c ∧ l ≤ a*d ∧ l ≤ b*c ∧ l ≤ b*d ∧
      a*c ≤ u ∧ a*d ≤ u ∧ b*c ≤ u ∧ b*d ≤ u) : l ≤ x*y ∧ x*y ≤ u := by
  have t : l ≤ a*y ∧ a*y ≤ u := by
    rcases le_total 0 a with ha|ha
    · exact ⟨e.1.trans (mul_le_mul_of_nonneg_left k.1 ha),
        (mul_le_mul_of_nonneg_left k.2 ha).trans e.2.2.2.2.2.1⟩
    · exact ⟨e.2.1.trans (mul_le_mul_of_nonpos_left k.2 ha),
        (mul_le_mul_of_nonpos_left k.1 ha).trans e.2.2.2.2.1⟩
  have s : l ≤ b*y ∧ b*y ≤ u := by
    rcases le_total 0 b with hb|hb
    · exact ⟨e.2.2.1.trans (mul_le_mul_of_nonneg_left k.1 hb),
        (mul_le_mul_of_nonneg_left k.2 hb).trans e.2.2.2.2.2.2.2⟩
    · exact ⟨e.2.2.2.1.trans (mul_le_mul_of_nonpos_left k.2 hb),
        (mul_le_mul_of_nonpos_left k.1 hb).trans e.2.2.2.2.2.2.1⟩
  rcases le_total 0 y with hy|hy
  · exact ⟨t.1.trans (mul_le_mul_of_nonneg_right h.1 hy),
      (mul_le_mul_of_nonneg_right h.2 hy).trans s.2⟩
  · exact ⟨s.1.trans (mul_le_mul_of_nonpos_right h.2 hy),
      (mul_le_mul_of_nonpos_right h.1 hy).trans t.2⟩

theorem B.mul (h : B x a b) (k : B y c d)
    (e : 100000*l ≤ a*c ∧ 100000*l ≤ a*d ∧ 100000*l ≤ b*c ∧ 100000*l ≤ b*d ∧
      a*c ≤ 100000*u ∧ a*d ≤ 100000*u ∧ b*c ≤ 100000*u ∧ b*d ≤ 100000*u) :
    B (x*y) l u := by
  have z := between _ _ _ _ _ _ (100000*(l:ℝ)) (100000*(u:ℝ)) h k (by exact_mod_cast e)
  unfold B
  constructor <;> linarith

theorem B.positive (h : B x a b) (e : 0 < a) : 0 < x := by
  have t : (0:ℝ) < a := by exact_mod_cast e
  unfold B at h
  linarith

theorem B.sqrtNorm {z : ℂ} (h : B (z.re*z.re + z.im*z.im) a b)
    (e : 0 < l ∧ 0 < u ∧ l*l ≤ 100000*a ∧ 100000*b ≤ u*u) :
    B ‖z‖ l u := by
  have t : (0:ℝ) < l ∧ (0:ℝ) < u ∧ (l:ℝ)*l ≤ 100000*a ∧ 100000*(b:ℝ) ≤ (u:ℝ)*u :=
    by exact_mod_cast e
  have eq : ‖z‖^2 = z.re*z.re + z.im*z.im := by rw [Complex.sq_norm,Complex.normSq_apply]
  unfold B at *
  constructor
  · by_contra! p
    have := mul_self_lt_mul_self (show 0 ≤ 100000*‖z‖ by positivity) p
    linarith
  · by_contra! p
    have := mul_self_lt_mul_self t.2.1.le p
    linarith

theorem B.ratio (h : B x a b) (k : B y c d)
    (e : 0 < c ∧ l*c ≤ 100000*a ∧ l*d ≤ 100000*a ∧
      100000*b ≤ u*c ∧ 100000*b ≤ u*d) : B (x/y) l u := by
  have py := k.positive e.1
  have t : (l:ℝ)*c ≤ 100000*a ∧ (l:ℝ)*d ≤ 100000*a ∧
      100000*(b:ℝ) ≤ (u:ℝ)*c ∧ 100000*(b:ℝ) ≤ (u:ℝ)*d := by exact_mod_cast e.2
  unfold B at *
  rw [← mul_div_assoc, le_div_iff₀ py, div_le_iff₀ py]
  constructor
  · rcases le_total 0 (l:ℝ) with hl|hl
    · linarith [mul_le_mul_of_nonneg_left k.2 hl]
    · linarith [mul_le_mul_of_nonpos_left k.1 hl]
  · rcases le_total 0 (u:ℝ) with hu|hu
    · linarith [mul_le_mul_of_nonneg_left k.1 hu]
    · linarith [mul_le_mul_of_nonpos_left k.2 hu]

def phase (z : ℂ) := z / (‖z‖:ℂ)
theorem phase_re (z : ℂ) : (phase z).re = z.re/‖z‖ := by
  unfold phase
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
theorem phase_im (z : ℂ) : (phase z).im = z.im/‖z‖ := by
  unfold phase
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
theorem phase_unit (z : ℂ) (hz : z ≠ 0) : ‖phase z‖ = 1 := by
  rw [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]
end Gabor
