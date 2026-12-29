module
public import Hermite25.Base

@[expose] public section


/-!
Five by five Zak synthesis, its finite orthogonality theorem and the energy identity.
An input signal is indexed by (m,b), corresponding to j = m + 5b.
-/
noncomputable section
open scoped ComplexConjugate
open Finset
namespace Gabor

def energy (v : Grid) : ℝ := ∑ m : Q, ∑ n : Q,
    (‖(if m=4 then Z^n.val*v 0 n else v (m+1) n) - v m n‖^2 +
     ‖v m (n+1) - W^m.val*v m n‖^2)

def oscillator (f : Grid) : ℝ := 25 * ∑ m : Q, ∑ b : Q,
    (‖(if m=4 then f 0 (b+1) else f (m+1) b) - f m b‖^2 +
     ‖f m b - W^m.val*Z^b.val*f m b‖^2)

def χ (b n : Q) : ℂ := Z ^ (b*n).val
def scale : ℂ := 1 / (5 * (Real.sqrt 5 : ℂ))
def line (v : Q → ℂ) (b : Q) : ℂ := scale * ∑ n : Q, χ b n * v n
def synth (v : Grid) : Grid := fun m => line (v m)
def atom (f : Grid) (k l : Q) : Grid := fun m b => χ l m * f m (b+k)
def Admissible (f : Grid) : Prop := ∀ k l r s : Q,
  (∑ m : Q, ∑ b : Q, conj (atom f k l m b) * atom f r s m b) =
      if k = r ∧ l = s then 1 else 0

theorem root25 : W ^ 25 = 1 := by
  rw [W, ← Complex.exp_natCast_mul, θ]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring

theorem root5 : Z ^ 5 = 1 := by
  rw [Z, ← pow_mul]
  exact root25

theorem normZ : ‖Z‖ = 1 := by
  simp [Z, W, Complex.norm_exp_ofReal_mul_I]

theorem root_ne : Z ≠ 1 := by
  rw [Z, W, ← Complex.exp_natCast_mul]
  have h : ((5 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
      (↑(2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    unfold θ
    push_cast
    ring
  rw [h]
  intro e
  have im := congrArg Complex.im e
  simp [Complex.exp_im] at im
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2 * Real.pi / 5)
    (by linarith [Real.pi_pos])).ne' im

theorem chi_comm (b n : Q) : χ b n = χ n b := by
  simp [χ, mul_comm b n]

@[simp] theorem chi_zero (n : Q) : χ 0 n = 1 := by simp [χ]
@[simp] theorem chi_one (n : Q) : χ 1 n = Z ^ n.val := by simp [χ]

theorem chi_add (b c n : Q) : χ (b+c) n = χ b n * χ c n := by
  unfold χ
  rw [add_mul, Fin.val_add, ← pow_add]
  set t := (b*n).val + (c*n).val
  calc
    _ = Z ^ (t % 5) * (Z^5)^(t/5) := by rw [root5,one_pow,mul_one]
    _ = Z ^ t := by rw [← pow_mul, ← pow_add,Nat.mod_add_div]

theorem chi_add_right (b c n : Q) : χ b (c+n) = χ b c * χ b n := by
  rw [chi_comm, chi_add, chi_comm c, chi_comm n]

@[simp] theorem chi_norm (b n : Q) : ‖χ b n‖ = 1 := by simp [χ, norm_pow, normZ]

theorem rootOnly (n : Q) (h : Z ^ n.val = 1) : n = 0 := by
  fin_cases n
  · rfl
  · exact (root_ne (by simpa using h)).elim
  · change Z ^ 2 = 1 at h
    exact (root_ne (calc Z = (Z^2)^3 := by rw [← pow_mul]; exact (show Z ^ 6 = Z by rw [pow_succ,root5,one_mul]).symm
                           _ = 1 := by rw [h,one_pow])).elim
  · change Z ^ 3 = 1 at h
    exact (root_ne (calc Z = (Z^3)^2 := by rw [← pow_mul]; exact (show Z ^ 6 = Z by rw [pow_succ,root5,one_mul]).symm
                           _ = 1 := by rw [h,one_pow])).elim
  · change Z ^ 4 = 1 at h
    exact (root_ne (calc Z = Z^4 * Z := by rw [h, one_mul]
                           _ = 1 := by rw [← pow_succ]; exact root5)).elim


theorem conj_sq (x : ℂ) : conj x * x = (↑(‖x‖^2) : ℂ) := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]

theorem charSum (n : Q) : (∑ b : Q, χ b n) = if n = 0 then 5 else 0 := by
  split_ifs with e
  · simp [e,χ,Q]
  have h : Z^n.val ≠ 1 := fun h => e (rootOnly n h)
  apply (mul_eq_zero.mp (show (Z^n.val - 1) * (∑ b : Q, χ b n) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr h)
  rw [sub_mul,one_mul,sub_eq_zero,Finset.mul_sum]
  calc
    _ = ∑ b : Q, χ ((Equiv.addRight (1:Q)) b) n := by
      apply sum_congr rfl
      intro b _
      change Z^n.val * χ b n = χ (b+1) n
      rw [chi_add,chi_one,mul_comm]
    _ = _ := Equiv.sum_comp _ (fun b => χ b n)

theorem orth (i j : Q) : (∑ b : Q, conj (χ b i) * χ b j) = if i = j then 5 else 0 := by
  calc
    _ = ∑ b : Q, χ b (j-i) := by
      apply sum_congr rfl
      intro b _
      conv_lhs => rhs; rw [show j = i + (j - i) by rw [add_comm, sub_add_cancel]]
      rw [chi_add_right, ← mul_assoc, conj_sq,chi_norm]
      simp
    _ = _ := by simp only [charSum,sub_eq_zero,eq_comm (a:=j)]

theorem scale_sq : conj scale * scale * 5 = (1 : ℂ)/25 := by
  have h : (Real.sqrt 5 : ℂ)^2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold scale
  simp only [map_div₀,map_one,map_ofNat,map_mul,Complex.conj_ofReal]
  have nz : (Real.sqrt 5 : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp
  linear_combination -5 * h


theorem coeff_line (v : Q → ℂ) (i : Q) :
    (∑ b : Q, conj (χ b i) * line v b) = (scale * 5) * v i := by
  calc
    _ = scale * ∑ j : Q, (∑ b : Q, conj (χ b i) * χ b j) * v j := by
      simp only [line, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by simp [orth,ite_mul,mul_assoc]

theorem parseval (u v : Q → ℂ) :
    (∑ b : Q, conj (line u b) * line v b) =
        (1 / 25 : ℂ) * ∑ n : Q, conj (u n) * v n := by
  calc
    _ = ∑ i : Q, conj scale * conj (u i) * (∑ b : Q, conj (χ b i) * line v b) := by
      simp only [line,map_mul,map_sum]
      conv_lhs =>
        arg 2; ext b; lhs; rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext b; rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [coeff_line, ← scale_sq]
      ring

theorem norm_line (v : Q → ℂ) :
    (25:ℝ) * (∑ b : Q, ‖line v b‖ ^ 2) = ∑ n : Q, ‖v n‖ ^ 2 := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum]
  simp only [← conj_sq, parseval]
  push_cast
  ring

theorem atom_line (v : Grid) (k l m b : Q) :
    atom (synth v) k l m b = line (fun n => χ l m * χ k n * v m n) b := by
  simp only [atom,synth,line,chi_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem gram (v : Grid) (hv : ∀ m n, ‖v m n‖ = 1) : Admissible (synth v) := by
  intro k l r s
  calc
    _ = (1/25 : ℂ) * (∑ m : Q, conj (χ m l) * χ m s) * (∑ n : Q, conj (χ n k) * χ n r) := by
      rw [mul_assoc (1/25 : ℂ), Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      simp only [atom_line,parseval]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [chi_comm l,chi_comm s,chi_comm k,chi_comm r]
      simp only [map_mul]
      have hu : conj (v m n) * v m n = 1 := by simp [conj_sq,hv]
      linear_combination (1/25 * conj (χ m l) * χ m s * conj (χ n k) * χ n r) * hu
    _ = _ := by rw [orth,orth]; split_ifs <;> simp_all; norm_num


def zak (f : Grid) (m n : Q) : ℂ := ∑ b : Q, conj (χ b n) * f m b

theorem zak_synth (v : Grid) (m n : Q) : zak (synth v) m n = (scale * 5) * v m n :=
  coeff_line (v m) n

theorem zak_synth_scaled (v : Grid) (m n : Q) :
    (Real.sqrt 5 : ℂ) * zak (synth v) m n = v m n := by
  rw [zak_synth,scale]
  have nz : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp


theorem line_sub (u v : Q → ℂ) (b : Q) :
    line (fun n => u n - v n) b = line u b - line v b := by
  simp only [line, mul_sub, Finset.sum_sub_distrib]

theorem line_const (c : ℂ) (u : Q → ℂ) (b : Q) :
    line (fun n => c * u n) b = c * line u b := by
  simp only [line, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem line_horizontal (u : Q → ℂ) (b : Q) :
    line (fun n => Z^n.val * u n) b = line u (b + 1) := by
  simp only [line,chi_add,chi_one,mul_assoc]

theorem line_vertical (u : Q → ℂ) (b : Q) :
    Z^b.val * line (fun n => u (n+1)) b = line u b := by
  calc
    _ = scale * (∑ n : Q, χ b ((Equiv.addRight (1:Q)) n) * u ((Equiv.addRight (1:Q)) n)) := by
      simp only [line,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      change Z^b.val * (scale * (χ b n * u (n+1))) = scale * (χ b (n+1) * u (n+1))
      rw [chi_add_right,chi_comm b 1,chi_one]
      ring
    _ = line u b := by
      exact congrArg (scale * ·) (Equiv.sum_comp _ (fun n => χ b n * u n))

theorem horiz_energy (v : Grid) (m : Q) :
    (25:ℝ) * (∑ b : Q, ‖(if m=4 then synth v 0 (b+1) else synth v (m+1) b) - synth v m b‖^2) =
      ∑ n : Q, ‖(if m=4 then Z^n.val*v 0 n else v (m+1) n) - v m n‖^2 := by
  by_cases e : m = 4
  · simpa only [e,ite_true,line_sub,line_horizontal,synth] using
      norm_line (fun n : Q => Z^n.val * v 0 n - v 4 n)
  · simpa only [ite_eq_right e,line_sub,synth] using
      norm_line (fun n : Q => v (m+1) n - v m n)

theorem vert_energy (v : Grid) (m : Q) :
    (25:ℝ) * (∑ b : Q, ‖synth v m b - W^m.val*Z^b.val*synth v m b‖^2) =
      ∑ n : Q, ‖v m (n+1) - W^m.val*v m n‖^2 := by
  rw [← norm_line (fun n : Q => v m (n+1) - W^m.val*v m n)]
  apply congrArg ((25:ℝ) * ·)
  apply Finset.sum_congr rfl
  intro b _
  have e : synth v m b - W^m.val*Z^b.val*synth v m b =
      Z^b.val * line (fun n => v m (n+1) - W^m.val*v m n) b := by
    rw [line_sub, line_const, mul_sub, line_vertical]
    unfold synth
    ring
  rw [e, norm_mul, norm_pow,normZ,one_pow,one_mul]

theorem energy_eq (v : Grid) : oscillator (synth v) = energy v := by
  unfold oscillator energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, horiz_energy, vert_energy]

end Gabor
