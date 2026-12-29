module
public import Hermite25.Bounds

@[expose] public section

noncomputable section
namespace Gabor
open scoped ComplexConjugate
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
def raw (g : ℕ → ℝ) (m n : Q) : ℂ :=
  ∑ b : Q, (g (min (m.val+5*b.val) (25-(m.val+5*b.val))) : ℂ) * Z ^ (-b*n).val
def candidate (g : ℕ → ℝ) : Grid := fun m n => phase (raw g m n)
theorem root_five : Z ^ 5 = 1 := by
  rw [Z, W, ← pow_mul, ← Complex.exp_natCast_mul]
  convert Complex.exp_two_pi_mul_I using 2
  unfold θ
  push_cast
  ring
theorem root_unit : ‖W‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem conjugate1 : Z ^ 4 = conj Z := by
  have h : ‖Z‖ = 1 := by rw [Z, norm_pow, root_unit,one_pow]
  apply mul_left_cancel₀ (show Z ≠ 0 from norm_ne_zero_iff.mp (by rw [h]; norm_num))
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,h, ← pow_succ',root_five]
  norm_num
theorem conjugate2 : Z ^ 3 = conj (Z ^ 2) := by
  rw [map_pow, ← conjugate1, ← pow_mul, show 4*2=5+3 by decide, pow_add, root_five,one_mul]
def Roots : Prop :=
  B W.re 96857 96859 ∧ B W.im 24868 24870 ∧
  B Z.re 30901 30902 ∧ B Z.im 95105 95106 ∧
  B (Z^2).re (-80902) (-80901) ∧ B (Z^2).im 58778 58779
def Known : Prop :=
  B (Z^0).re 100000 100000 ∧ B (Z^0).im 0 0 ∧
  B (Z^1).re 30901 30902 ∧ B (Z^1).im 95105 95106 ∧
  B (Z^2).re (-80902) (-80901) ∧ B (Z^2).im 58778 58779 ∧
  B (Z^3).re (-80902) (-80901) ∧ B (Z^3).im (-58779) (-58778) ∧
  B (Z^4).re 30901 30902 ∧ B (Z^4).im (-95106) (-95105)
theorem known (h : Roots) : Known := by
  obtain ⟨_,_,a,b,c,d⟩ := h
  unfold Known
  rw [conjugate1,conjugate2,Complex.conj_re,Complex.conj_im,Complex.conj_re,Complex.conj_im,pow_one]
  exact ⟨by norm_num [B],by norm_num [B],a,b,c,d,c,d.neg,a,b.neg⟩
def Sizes (g : ℕ → ℝ) : Prop :=
  B (g 0) 113763 113964 ∧
  B (g 1) 99900 100101 ∧
  B (g 2) 67969 68170 ∧
  B (g 3) 36302 36503 ∧
  B (g 4) 15503 15704 ∧
  B (g 5) 5389 5590 ∧
  B (g 6) 1526 1727 ∧
  B (g 7) 316 517 ∧
  B (g 8) 0 195 ∧
  B (g 9) 0 120 ∧
  B (g 10) 0 104 ∧
  B (g 11) 0 101 ∧
  B (g 12) 0 101
theorem sizes {g : ℕ → ℝ} (h : Small g) : Sizes g := by
  simpa only [Sizes,Small,B,Int.cast_ofNat,Int.cast_zero] using h

theorem cell00 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 0 0) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 0 0) = ((g 0 : ℂ) * Z ^ (0 : ℕ)) + ((g 5 : ℂ) * Z ^ (0 : ℕ)) + ((g 10 : ℂ) * Z ^ (0 : ℕ)) + ((g 10 : ℂ) * Z ^ (0 : ℕ)) + ((g 5 : ℂ) * Z ^ (0 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h0.mul (l := 113763) (u := 113964) r0 (by decide)
  have b3 := h5.mul (l := 5389) (u := 5590) r0 (by decide)
  have b5 := h10.mul (l := 0) (u := 104) r0 (by decide)
  have b7 := h10.mul (l := 0) (u := 104) r0 (by decide)
  have b9 := h5.mul (l := 5389) (u := 5590) r0 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 0 0).re 124541 125352 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 0 0) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell01 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 0 1) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 0 1) = ((g 0 : ℂ) * Z ^ (0 : ℕ)) + ((g 5 : ℂ) * Z ^ (4 : ℕ)) + ((g 10 : ℂ) * Z ^ (3 : ℕ)) + ((g 10 : ℂ) * Z ^ (2 : ℕ)) + ((g 5 : ℂ) * Z ^ (1 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h0.mul (l := 113763) (u := 113964) r0 (by decide)
  have b3 := h5.mul (l := 1665) (u := 1728) r4 (by decide)
  have b5 := h10.mul (l := (-85)) (u := 0) r3 (by decide)
  have b7 := h10.mul (l := (-85)) (u := 0) r2 (by decide)
  have b9 := h5.mul (l := 1665) (u := 1728) r1 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 0 1).re 116923 117420 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 0 1) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell02 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 0 2) ≠ 0 ∧ B (candidate g 0 2).re 99434 100570 ∧ B (candidate g 0 2).im (-209) 209 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 0 2) = ((g 0 : ℂ) * Z ^ (0 : ℕ)) + ((g 5 : ℂ) * Z ^ (3 : ℕ)) + ((g 10 : ℂ) * Z ^ (1 : ℕ)) + ((g 10 : ℂ) * Z ^ (4 : ℕ)) + ((g 5 : ℂ) * Z ^ (2 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h0.mul (l := 113763) (u := 113964) r0 (by decide)
  have b2 := h0.mul (l := 0) (u := 0) i0 (by decide)
  have b3 := h5.mul (l := (-4523)) (u := (-4359)) r3 (by decide)
  have b4 := h5.mul (l := (-3286)) (u := (-3167)) i3 (by decide)
  have b5 := h10.mul (l := 0) (u := 33) r1 (by decide)
  have b6 := h10.mul (l := 0) (u := 99) i1 (by decide)
  have b7 := h10.mul (l := 0) (u := 33) r4 (by decide)
  have b8 := h10.mul (l := (-99)) (u := 0) i4 (by decide)
  have b9 := h5.mul (l := (-4523)) (u := (-4359)) r2 (by decide)
  have b10 := h5.mul (l := 3167) (u := 3286) i2 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have b15 := b2.add b4
  have b16 := b15.add b6
  have b17 := b16.add b8
  have b18 := b17.add b10
  have h : B (raw g 0 2).re 104717 105312 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 0 2) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  have h' : B (raw g 0 2).im (-218) 218 := by
    rw [eq]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact b18.widen (by decide)
  have b19 := h.mul (l := 109656) (u := 110907) h (by decide)
  have b20 := h'.mul (l := (-1)) (u := 1) h' (by decide)
  have b21 := b19.add b20
  have b22 := b21.sqrtNorm (z := (raw g 0 2)) (l := 104716) (u := 105313) (by decide)
  have b23 := h.ratio (l := 99434) (u := 100570) b22 (by decide)
  have b24 := h'.ratio (l := (-209)) (u := 209) b22 (by decide)
  unfold candidate
  rw [phase_re,phase_im]
  exact ⟨nz,b23,b24⟩

theorem cell03 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 0 3) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 0 3) = ((g 0 : ℂ) * Z ^ (0 : ℕ)) + ((g 5 : ℂ) * Z ^ (2 : ℕ)) + ((g 10 : ℂ) * Z ^ (4 : ℕ)) + ((g 10 : ℂ) * Z ^ (1 : ℕ)) + ((g 5 : ℂ) * Z ^ (3 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h0.mul (l := 113763) (u := 113964) r0 (by decide)
  have b3 := h5.mul (l := (-4523)) (u := (-4359)) r2 (by decide)
  have b5 := h10.mul (l := 0) (u := 33) r4 (by decide)
  have b7 := h10.mul (l := 0) (u := 33) r1 (by decide)
  have b9 := h5.mul (l := (-4523)) (u := (-4359)) r3 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 0 3).re 104717 105312 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 0 3) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell04 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 0 4) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 0 4) = ((g 0 : ℂ) * Z ^ (0 : ℕ)) + ((g 5 : ℂ) * Z ^ (1 : ℕ)) + ((g 10 : ℂ) * Z ^ (2 : ℕ)) + ((g 10 : ℂ) * Z ^ (3 : ℕ)) + ((g 5 : ℂ) * Z ^ (4 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h0.mul (l := 113763) (u := 113964) r0 (by decide)
  have b3 := h5.mul (l := 1665) (u := 1728) r1 (by decide)
  have b5 := h10.mul (l := (-85)) (u := 0) r2 (by decide)
  have b7 := h10.mul (l := (-85)) (u := 0) r3 (by decide)
  have b9 := h5.mul (l := 1665) (u := 1728) r4 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 0 4).re 116923 117420 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 0 4) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell10 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 1 0) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 1 0) = ((g 1 : ℂ) * Z ^ (0 : ℕ)) + ((g 6 : ℂ) * Z ^ (0 : ℕ)) + ((g 11 : ℂ) * Z ^ (0 : ℕ)) + ((g 9 : ℂ) * Z ^ (0 : ℕ)) + ((g 4 : ℂ) * Z ^ (0 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h1.mul (l := 99900) (u := 100101) r0 (by decide)
  have b3 := h6.mul (l := 1526) (u := 1727) r0 (by decide)
  have b5 := h11.mul (l := 0) (u := 101) r0 (by decide)
  have b7 := h9.mul (l := 0) (u := 120) r0 (by decide)
  have b9 := h4.mul (l := 15503) (u := 15704) r0 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 1 0).re 116929 117753 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 1 0) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell11 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 1 1) ≠ 0 ∧ B (candidate g 1 1).re 98706 99718 ∧ B (candidate g 1 1).im 12261 12815 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 1 1) = ((g 1 : ℂ) * Z ^ (0 : ℕ)) + ((g 6 : ℂ) * Z ^ (4 : ℕ)) + ((g 11 : ℂ) * Z ^ (3 : ℕ)) + ((g 9 : ℂ) * Z ^ (2 : ℕ)) + ((g 4 : ℂ) * Z ^ (1 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h1.mul (l := 99900) (u := 100101) r0 (by decide)
  have b2 := h1.mul (l := 0) (u := 0) i0 (by decide)
  have b3 := h6.mul (l := 471) (u := 534) r4 (by decide)
  have b4 := h6.mul (l := (-1643)) (u := (-1451)) i4 (by decide)
  have b5 := h11.mul (l := (-82)) (u := 0) r3 (by decide)
  have b6 := h11.mul (l := (-60)) (u := 0) i3 (by decide)
  have b7 := h9.mul (l := (-98)) (u := 0) r2 (by decide)
  have b8 := h9.mul (l := 0) (u := 71) i2 (by decide)
  have b9 := h4.mul (l := 4790) (u := 4853) r1 (by decide)
  have b10 := h4.mul (l := 14744) (u := 14936) i1 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have b15 := b2.add b4
  have b16 := b15.add b6
  have b17 := b16.add b8
  have b18 := b17.add b10
  have h : B (raw g 1 1).re 104981 105488 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 1 1) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  have h' : B (raw g 1 1).im 13041 13556 := by
    rw [eq]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact b18.widen (by decide)
  have b19 := h.mul (l := 110210) (u := 111278) h (by decide)
  have b20 := h'.mul (l := 1700) (u := 1838) h' (by decide)
  have b21 := b19.add b20
  have b22 := b21.sqrtNorm (z := (raw g 1 1)) (l := 105787) (u := 106357) (by decide)
  have b23 := h.ratio (l := 98706) (u := 99718) b22 (by decide)
  have b24 := h'.ratio (l := 12261) (u := 12815) b22 (by decide)
  unfold candidate
  rw [phase_re,phase_im]
  exact ⟨nz,b23,b24⟩

theorem cell12 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 1 2) ≠ 0 ∧ B (candidate g 1 2).re 98837 100266 ∧ B (candidate g 1 2).im 9194 9786 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 1 2) = ((g 1 : ℂ) * Z ^ (0 : ℕ)) + ((g 6 : ℂ) * Z ^ (3 : ℕ)) + ((g 11 : ℂ) * Z ^ (1 : ℕ)) + ((g 9 : ℂ) * Z ^ (4 : ℕ)) + ((g 4 : ℂ) * Z ^ (2 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h1.mul (l := 99900) (u := 100101) r0 (by decide)
  have b2 := h1.mul (l := 0) (u := 0) i0 (by decide)
  have b3 := h6.mul (l := (-1398)) (u := (-1234)) r3 (by decide)
  have b4 := h6.mul (l := (-1016)) (u := (-896)) i3 (by decide)
  have b5 := h11.mul (l := 0) (u := 32) r1 (by decide)
  have b6 := h11.mul (l := 0) (u := 97) i1 (by decide)
  have b7 := h9.mul (l := 0) (u := 38) r4 (by decide)
  have b8 := h9.mul (l := (-115)) (u := 0) i4 (by decide)
  have b9 := h4.mul (l := (-12705)) (u := (-12542)) r2 (by decide)
  have b10 := h4.mul (l := 9112) (u := 9231) i2 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have b15 := b2.add b4
  have b16 := b15.add b6
  have b17 := b16.add b8
  have b18 := b17.add b10
  have h : B (raw g 1 2).re 85797 86395 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 1 2) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  have h' : B (raw g 1 2).im 7981 8432 := by
    rw [eq]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact b18.widen (by decide)
  have b19 := h.mul (l := 73611) (u := 74641) h (by decide)
  have b20 := h'.mul (l := 636) (u := 711) h' (by decide)
  have b21 := b19.add b20
  have b22 := b21.sqrtNorm (z := (raw g 1 2)) (l := 86166) (u := 86806) (by decide)
  have b23 := h.ratio (l := 98837) (u := 100266) b22 (by decide)
  have b24 := h'.ratio (l := 9194) (u := 9786) b22 (by decide)
  unfold candidate
  rw [phase_re,phase_im]
  exact ⟨nz,b23,b24⟩

theorem cell13 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 1 3) ≠ 0 ∧ B (candidate g 1 3).re 98837 100266 ∧ B (candidate g 1 3).im (-9786) (-9194) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 1 3) = ((g 1 : ℂ) * Z ^ (0 : ℕ)) + ((g 6 : ℂ) * Z ^ (2 : ℕ)) + ((g 11 : ℂ) * Z ^ (4 : ℕ)) + ((g 9 : ℂ) * Z ^ (1 : ℕ)) + ((g 4 : ℂ) * Z ^ (3 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h1.mul (l := 99900) (u := 100101) r0 (by decide)
  have b2 := h1.mul (l := 0) (u := 0) i0 (by decide)
  have b3 := h6.mul (l := (-1398)) (u := (-1234)) r2 (by decide)
  have b4 := h6.mul (l := 896) (u := 1016) i2 (by decide)
  have b5 := h11.mul (l := 0) (u := 32) r4 (by decide)
  have b6 := h11.mul (l := (-97)) (u := 0) i4 (by decide)
  have b7 := h9.mul (l := 0) (u := 38) r1 (by decide)
  have b8 := h9.mul (l := 0) (u := 115) i1 (by decide)
  have b9 := h4.mul (l := (-12705)) (u := (-12542)) r3 (by decide)
  have b10 := h4.mul (l := (-9231)) (u := (-9112)) i3 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have b15 := b2.add b4
  have b16 := b15.add b6
  have b17 := b16.add b8
  have b18 := b17.add b10
  have h : B (raw g 1 3).re 85797 86395 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 1 3) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  have h' : B (raw g 1 3).im (-8432) (-7981) := by
    rw [eq]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact b18.widen (by decide)
  have b19 := h.mul (l := 73611) (u := 74641) h (by decide)
  have b20 := h'.mul (l := 636) (u := 711) h' (by decide)
  have b21 := b19.add b20
  have b22 := b21.sqrtNorm (z := (raw g 1 3)) (l := 86166) (u := 86806) (by decide)
  have b23 := h.ratio (l := 98837) (u := 100266) b22 (by decide)
  have b24 := h'.ratio (l := (-9786)) (u := (-9194)) b22 (by decide)
  unfold candidate
  rw [phase_re,phase_im]
  exact ⟨nz,b23,b24⟩

theorem cell14 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 1 4) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 1 4) = ((g 1 : ℂ) * Z ^ (0 : ℕ)) + ((g 6 : ℂ) * Z ^ (1 : ℕ)) + ((g 11 : ℂ) * Z ^ (2 : ℕ)) + ((g 9 : ℂ) * Z ^ (3 : ℕ)) + ((g 4 : ℂ) * Z ^ (4 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h1.mul (l := 99900) (u := 100101) r0 (by decide)
  have b3 := h6.mul (l := 471) (u := 534) r1 (by decide)
  have b5 := h11.mul (l := (-82)) (u := 0) r2 (by decide)
  have b7 := h9.mul (l := (-98)) (u := 0) r3 (by decide)
  have b9 := h4.mul (l := 4790) (u := 4853) r4 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 1 4).re 104981 105488 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 1 4) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell20 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 2 0) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 2 0) = ((g 2 : ℂ) * Z ^ (0 : ℕ)) + ((g 7 : ℂ) * Z ^ (0 : ℕ)) + ((g 12 : ℂ) * Z ^ (0 : ℕ)) + ((g 8 : ℂ) * Z ^ (0 : ℕ)) + ((g 3 : ℂ) * Z ^ (0 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h2.mul (l := 67969) (u := 68170) r0 (by decide)
  have b3 := h7.mul (l := 316) (u := 517) r0 (by decide)
  have b5 := h12.mul (l := 0) (u := 101) r0 (by decide)
  have b7 := h8.mul (l := 0) (u := 195) r0 (by decide)
  have b9 := h3.mul (l := 36302) (u := 36503) r0 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 2 0).re 104587 105486 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 2 0) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell21 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 2 1) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 2 1) = ((g 2 : ℂ) * Z ^ (0 : ℕ)) + ((g 7 : ℂ) * Z ^ (4 : ℕ)) + ((g 12 : ℂ) * Z ^ (3 : ℕ)) + ((g 8 : ℂ) * Z ^ (2 : ℕ)) + ((g 3 : ℂ) * Z ^ (1 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h2.mul (l := 67969) (u := 68170) r0 (by decide)
  have b3 := h7.mul (l := 97) (u := 160) r4 (by decide)
  have b5 := h12.mul (l := (-82)) (u := 0) r3 (by decide)
  have b7 := h8.mul (l := (-158)) (u := 0) r2 (by decide)
  have b9 := h3.mul (l := 11217) (u := 11281) r1 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 2 1).re 79043 79611 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 2 1) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell22 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 2 2) ≠ 0 ∧ B (candidate g 2 2).re 86097 89123 ∧ B (candidate g 2 2).im 47211 49288 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 2 2) = ((g 2 : ℂ) * Z ^ (0 : ℕ)) + ((g 7 : ℂ) * Z ^ (3 : ℕ)) + ((g 12 : ℂ) * Z ^ (1 : ℕ)) + ((g 8 : ℂ) * Z ^ (4 : ℕ)) + ((g 3 : ℂ) * Z ^ (2 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h2.mul (l := 67969) (u := 68170) r0 (by decide)
  have b2 := h2.mul (l := 0) (u := 0) i0 (by decide)
  have b3 := h7.mul (l := (-419)) (u := (-255)) r3 (by decide)
  have b4 := h7.mul (l := (-304)) (u := (-185)) i3 (by decide)
  have b5 := h12.mul (l := 0) (u := 32) r1 (by decide)
  have b6 := h12.mul (l := 0) (u := 97) i1 (by decide)
  have b7 := h8.mul (l := 0) (u := 61) r4 (by decide)
  have b8 := h8.mul (l := (-186)) (u := 0) i4 (by decide)
  have b9 := h3.mul (l := (-29532)) (u := (-29368)) r2 (by decide)
  have b10 := h3.mul (l := 21337) (u := 21457) i2 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have b15 := b2.add b4
  have b16 := b15.add b6
  have b17 := b16.add b8
  have b18 := b17.add b10
  have h : B (raw g 2 2).re 38018 38640 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 2 2) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  have h' : B (raw g 2 2).im 20847 21369 := by
    rw [eq]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact b18.widen (by decide)
  have b19 := h.mul (l := 14453) (u := 14931) h (by decide)
  have b20 := h'.mul (l := 4345) (u := 4567) h' (by decide)
  have b21 := b19.add b20
  have b22 := b21.sqrtNorm (z := (raw g 2 2)) (l := 43356) (u := 44157) (by decide)
  have b23 := h.ratio (l := 86097) (u := 89123) b22 (by decide)
  have b24 := h'.ratio (l := 47211) (u := 49288) b22 (by decide)
  unfold candidate
  rw [phase_re,phase_im]
  exact ⟨nz,b23,b24⟩

theorem cell23 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 2 3) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 2 3) = ((g 2 : ℂ) * Z ^ (0 : ℕ)) + ((g 7 : ℂ) * Z ^ (2 : ℕ)) + ((g 12 : ℂ) * Z ^ (4 : ℕ)) + ((g 8 : ℂ) * Z ^ (1 : ℕ)) + ((g 3 : ℂ) * Z ^ (3 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h2.mul (l := 67969) (u := 68170) r0 (by decide)
  have b3 := h7.mul (l := (-419)) (u := (-255)) r2 (by decide)
  have b5 := h12.mul (l := 0) (u := 32) r4 (by decide)
  have b7 := h8.mul (l := 0) (u := 61) r1 (by decide)
  have b9 := h3.mul (l := (-29532)) (u := (-29368)) r3 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 2 3).re 38018 38640 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 2 3) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell24 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 2 4) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 2 4) = ((g 2 : ℂ) * Z ^ (0 : ℕ)) + ((g 7 : ℂ) * Z ^ (1 : ℕ)) + ((g 12 : ℂ) * Z ^ (2 : ℕ)) + ((g 8 : ℂ) * Z ^ (3 : ℕ)) + ((g 3 : ℂ) * Z ^ (4 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h2.mul (l := 67969) (u := 68170) r0 (by decide)
  have b3 := h7.mul (l := 97) (u := 160) r1 (by decide)
  have b5 := h12.mul (l := (-82)) (u := 0) r2 (by decide)
  have b7 := h8.mul (l := (-158)) (u := 0) r3 (by decide)
  have b9 := h3.mul (l := 11217) (u := 11281) r4 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 2 4).re 79043 79611 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 2 4) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell30 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 3 0) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 3 0) = ((g 3 : ℂ) * Z ^ (0 : ℕ)) + ((g 8 : ℂ) * Z ^ (0 : ℕ)) + ((g 12 : ℂ) * Z ^ (0 : ℕ)) + ((g 7 : ℂ) * Z ^ (0 : ℕ)) + ((g 2 : ℂ) * Z ^ (0 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h3.mul (l := 36302) (u := 36503) r0 (by decide)
  have b3 := h8.mul (l := 0) (u := 195) r0 (by decide)
  have b5 := h12.mul (l := 0) (u := 101) r0 (by decide)
  have b7 := h7.mul (l := 316) (u := 517) r0 (by decide)
  have b9 := h2.mul (l := 67969) (u := 68170) r0 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 3 0).re 104587 105486 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 3 0) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell31 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 3 1) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 3 1) = ((g 3 : ℂ) * Z ^ (0 : ℕ)) + ((g 8 : ℂ) * Z ^ (4 : ℕ)) + ((g 12 : ℂ) * Z ^ (3 : ℕ)) + ((g 7 : ℂ) * Z ^ (2 : ℕ)) + ((g 2 : ℂ) * Z ^ (1 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h3.mul (l := 36302) (u := 36503) r0 (by decide)
  have b3 := h8.mul (l := 0) (u := 61) r4 (by decide)
  have b5 := h12.mul (l := (-82)) (u := 0) r3 (by decide)
  have b7 := h7.mul (l := (-419)) (u := (-255)) r2 (by decide)
  have b9 := h2.mul (l := 21003) (u := 21066) r1 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 3 1).re 56804 57375 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 3 1) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell32 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 3 2) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 3 2) = ((g 3 : ℂ) * Z ^ (0 : ℕ)) + ((g 8 : ℂ) * Z ^ (3 : ℕ)) + ((g 12 : ℂ) * Z ^ (1 : ℕ)) + ((g 7 : ℂ) * Z ^ (4 : ℕ)) + ((g 2 : ℂ) * Z ^ (2 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h3.mul (l := 36302) (u := 36503) r0 (by decide)
  have b3 := h8.mul (l := (-158)) (u := 0) r3 (by decide)
  have b5 := h12.mul (l := 0) (u := 32) r1 (by decide)
  have b7 := h7.mul (l := 97) (u := 160) r4 (by decide)
  have b9 := h2.mul (l := (-55151)) (u := (-54987)) r2 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 3 2).re (-18910) (-18292) := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 3 2) ≠ 0 := by
    intro hz
    have pos := h.neg.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell33 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 3 3) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 3 3) = ((g 3 : ℂ) * Z ^ (0 : ℕ)) + ((g 8 : ℂ) * Z ^ (2 : ℕ)) + ((g 12 : ℂ) * Z ^ (4 : ℕ)) + ((g 7 : ℂ) * Z ^ (1 : ℕ)) + ((g 2 : ℂ) * Z ^ (3 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h3.mul (l := 36302) (u := 36503) r0 (by decide)
  have b3 := h8.mul (l := (-158)) (u := 0) r2 (by decide)
  have b5 := h12.mul (l := 0) (u := 32) r4 (by decide)
  have b7 := h7.mul (l := 97) (u := 160) r1 (by decide)
  have b9 := h2.mul (l := (-55151)) (u := (-54987)) r3 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 3 3).re (-18910) (-18292) := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 3 3) ≠ 0 := by
    intro hz
    have pos := h.neg.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell34 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 3 4) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 3 4) = ((g 3 : ℂ) * Z ^ (0 : ℕ)) + ((g 8 : ℂ) * Z ^ (1 : ℕ)) + ((g 12 : ℂ) * Z ^ (2 : ℕ)) + ((g 7 : ℂ) * Z ^ (3 : ℕ)) + ((g 2 : ℂ) * Z ^ (4 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h3.mul (l := 36302) (u := 36503) r0 (by decide)
  have b3 := h8.mul (l := 0) (u := 61) r1 (by decide)
  have b5 := h12.mul (l := (-82)) (u := 0) r2 (by decide)
  have b7 := h7.mul (l := (-419)) (u := (-255)) r3 (by decide)
  have b9 := h2.mul (l := 21003) (u := 21066) r4 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 3 4).re 56804 57375 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 3 4) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell40 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 4 0) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 4 0) = ((g 4 : ℂ) * Z ^ (0 : ℕ)) + ((g 9 : ℂ) * Z ^ (0 : ℕ)) + ((g 11 : ℂ) * Z ^ (0 : ℕ)) + ((g 6 : ℂ) * Z ^ (0 : ℕ)) + ((g 1 : ℂ) * Z ^ (0 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h4.mul (l := 15503) (u := 15704) r0 (by decide)
  have b3 := h9.mul (l := 0) (u := 120) r0 (by decide)
  have b5 := h11.mul (l := 0) (u := 101) r0 (by decide)
  have b7 := h6.mul (l := 1526) (u := 1727) r0 (by decide)
  have b9 := h1.mul (l := 99900) (u := 100101) r0 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 4 0).re 116929 117753 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 4 0) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell41 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 4 1) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 4 1) = ((g 4 : ℂ) * Z ^ (0 : ℕ)) + ((g 9 : ℂ) * Z ^ (4 : ℕ)) + ((g 11 : ℂ) * Z ^ (3 : ℕ)) + ((g 6 : ℂ) * Z ^ (2 : ℕ)) + ((g 1 : ℂ) * Z ^ (1 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h4.mul (l := 15503) (u := 15704) r0 (by decide)
  have b3 := h9.mul (l := 0) (u := 38) r4 (by decide)
  have b5 := h11.mul (l := (-82)) (u := 0) r3 (by decide)
  have b7 := h6.mul (l := (-1398)) (u := (-1234)) r2 (by decide)
  have b9 := h1.mul (l := 30870) (u := 30934) r1 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 4 1).re 44893 45442 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 4 1) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell42 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 4 2) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 4 2) = ((g 4 : ℂ) * Z ^ (0 : ℕ)) + ((g 9 : ℂ) * Z ^ (3 : ℕ)) + ((g 11 : ℂ) * Z ^ (1 : ℕ)) + ((g 6 : ℂ) * Z ^ (4 : ℕ)) + ((g 1 : ℂ) * Z ^ (2 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h4.mul (l := 15503) (u := 15704) r0 (by decide)
  have b3 := h9.mul (l := (-98)) (u := 0) r3 (by decide)
  have b5 := h11.mul (l := 0) (u := 32) r1 (by decide)
  have b7 := h6.mul (l := 471) (u := 534) r4 (by decide)
  have b9 := h1.mul (l := (-80984)) (u := (-80820)) r2 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 4 2).re (-65108) (-64550) := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 4 2) ≠ 0 := by
    intro hz
    have pos := h.neg.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell43 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 4 3) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 4 3) = ((g 4 : ℂ) * Z ^ (0 : ℕ)) + ((g 9 : ℂ) * Z ^ (2 : ℕ)) + ((g 11 : ℂ) * Z ^ (4 : ℕ)) + ((g 6 : ℂ) * Z ^ (1 : ℕ)) + ((g 1 : ℂ) * Z ^ (3 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h4.mul (l := 15503) (u := 15704) r0 (by decide)
  have b3 := h9.mul (l := (-98)) (u := 0) r2 (by decide)
  have b5 := h11.mul (l := 0) (u := 32) r4 (by decide)
  have b7 := h6.mul (l := 471) (u := 534) r1 (by decide)
  have b9 := h1.mul (l := (-80984)) (u := (-80820)) r3 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 4 3).re (-65108) (-64550) := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 4 3) ≠ 0 := by
    intro hz
    have pos := h.neg.positive (by decide)
    simp [hz] at pos
  exact nz

theorem cell44 {g : ℕ → ℝ} (hg : Sizes g) (rz : Known) :
    (raw g 4 4) ≠ 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hg
  obtain ⟨r0,i0,r1,i1,r2,i2,r3,i3,r4,i4⟩ := rz
  have eq : (raw g 4 4) = ((g 4 : ℂ) * Z ^ (0 : ℕ)) + ((g 9 : ℂ) * Z ^ (1 : ℕ)) + ((g 11 : ℂ) * Z ^ (2 : ℕ)) + ((g 6 : ℂ) * Z ^ (3 : ℕ)) + ((g 1 : ℂ) * Z ^ (4 : ℕ)) := by
    unfold raw
    rw [Fin.sum_univ_five]
    rfl
  have b1 := h4.mul (l := 15503) (u := 15704) r0 (by decide)
  have b3 := h9.mul (l := 0) (u := 38) r1 (by decide)
  have b5 := h11.mul (l := (-82)) (u := 0) r2 (by decide)
  have b7 := h6.mul (l := (-1398)) (u := (-1234)) r3 (by decide)
  have b9 := h1.mul (l := 30870) (u := 30934) r4 (by decide)
  have b11 := b1.add b3
  have b12 := b11.add b5
  have b13 := b12.add b7
  have b14 := b13.add b9
  have h : B (raw g 4 4).re 44893 45442 := by
    rw [eq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact b14.widen (by decide)
  have nz : (raw g 4 4) ≠ 0 := by
    intro hz
    have pos := h.positive (by decide)
    simp [hz] at pos
  exact nz
theorem allnz {g : ℕ → ℝ} (s : Sizes g) (r : Known) : ∀ m n, raw g m n ≠ 0 := by
  intro m n
  fin_cases m <;> fin_cases n
  · exact cell00 s r
  · exact cell01 s r
  · exact (cell02 s r).1
  · exact cell03 s r
  · exact cell04 s r
  · exact cell10 s r
  · exact (cell11 s r).1
  · exact (cell12 s r).1
  · exact (cell13 s r).1
  · exact cell14 s r
  · exact cell20 s r
  · exact cell21 s r
  · exact (cell22 s r).1
  · exact cell23 s r
  · exact cell24 s r
  · exact cell30 s r
  · exact cell31 s r
  · exact cell32 s r
  · exact cell33 s r
  · exact cell34 s r
  · exact cell40 s r
  · exact cell41 s r
  · exact cell42 s r
  · exact cell43 s r
  · exact cell44 s r
end Gabor
