module
public import Hermite25.Cells
public import Hermite25.Transform

@[expose] public section

noncomputable section
namespace Gabor
set_option maxHeartbeats 4000000
def X (v : Grid) :=
  (v 0 2).re + (v 2 2).re + (W.re*(v 1 1).re - W.im*(v 1 1).im) +
    (W.re*(v 1 3).re + W.im*(v 1 3).im)
def Y (v : Grid) :=
  (v 0 2).im + (v 2 2).im + (W.re*(v 1 1).im + W.im*(v 1 1).re) +
    (W.re*(v 1 3).im - W.im*(v 1 3).re)
def J (v : Grid) := (v 1 2).re * Y v - (v 1 2).im * X v
def P (v : Grid) := (v 1 2).re * X v + (v 1 2).im * Y v
theorem gain {g : ℕ → ℝ} (hg : Sizes g) (hr : Roots) :
    11439 ≤ 100000*J (candidate g) ∧ 100000*P (candidate g) ≤ 384276 := by
  have k := known hr
  obtain ⟨w,t,_⟩ := hr
  obtain ⟨_,r02,i02⟩ := cell02 hg k
  obtain ⟨_,r11,i11⟩ := cell11 hg k
  obtain ⟨_,r12,i12⟩ := cell12 hg k
  obtain ⟨_,r13,i13⟩ := cell13 hg k
  obtain ⟨_,r22,i22⟩ := cell22 hg k
  have b1 := r02.add r22
  have b2 := w.mul (l := 95603) (u := 96586) r11 (by decide)
  have b3 := t.mul (l := 3049) (u := 3188) i11 (by decide)
  have b4 := b2.sub b3
  have b5 := b1.add b4
  have b6 := w.mul (l := 95730) (u := 97117) r13 (by decide)
  have b7 := t.mul (l := (-2434)) (u := (-2286)) i13 (by decide)
  have b8 := b6.add b7
  have b9 := b5.add b8
  have b10 := i02.add i22
  have b11 := w.mul (l := 11875) (u := 12413) i11 (by decide)
  have b12 := t.mul (l := 24546) (u := 24800) r11 (by decide)
  have b13 := b11.add b12
  have b14 := b10.add b13
  have b15 := w.mul (l := (-9479)) (u := (-8905)) i13 (by decide)
  have b16 := t.mul (l := 24578) (u := 24937) r13 (by decide)
  have b17 := b15.sub b16
  have b18 := b14.add b17
  have b19 := r12.mul (l := 48437) (u := 53369) b18 (by decide)
  have b20 := i12.mul (l := 34131) (u := 36998) b9 (by decide)
  have b21 := b19.sub b20
  have b22 := r12.mul (l := 366924) (u := 379067) b9 (by decide)
  have b23 := i12.mul (l := 4505) (u := 5209) b18 (by decide)
  have b24 := b22.add b23
  have hj : B (J (candidate g)) 11439 19238 := b21.widen (by decide)
  have hp : B (P (candidate g)) 371429 384276 := b24.widen (by decide)
  unfold B at hj hp
  norm_num at hj hp
  exact ⟨hj.1,hp.2⟩

def turn (z : ℂ) : ℂ := ⟨(9999*z.re-200*z.im)/10001,(9999*z.im+200*z.re)/10001⟩
theorem turn_sq (z : ℂ) : ‖turn z‖^2 = ‖z‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, turn]
  ring
def competitor (v : Grid) : Grid := fun m n =>
  if m = 1 ∧ n = 2 then turn (v 1 2) else v m n
theorem unit_competitor (v : Grid) (h : ∀ m n, ‖v m n‖ = 1) :
    ∀ m n, ‖competitor v m n‖ = 1 := by
  intro m n
  unfold competitor
  split
  · have hw := turn_sq (v 1 2)
    rw [h] at hw
    nlinarith [norm_nonneg (turn (v 1 2))]
  · exact h m n

def around (v : Grid) (z : ℂ) :=
    ‖z - v 0 2‖^2 + ‖v 2 2 - z‖^2 + ‖z - W * v 1 1‖^2 + ‖v 1 3 - W * z‖^2
theorem change_local (v : Grid) :
    energy v - energy (competitor v) = around v (v 1 2) - around v (turn (v 1 2)) := by
  unfold energy
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_five,around]
  simp [competitor, show (0 : Q) ≠ 1 by decide,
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
theorem local_identity (v : Grid) (z z' : ℂ) :
    around v z - around v z' =
    (3+W.re^2+W.im^2)*(‖z‖^2-‖z'‖^2) +
      2*((z'.re-z.re)*X v + (z'.im-z.im)*Y v) := by
  simp only [around, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,X,Y]
  ring
theorem change_total (v : Grid) :
    10001 * (energy v - energy (competitor v)) = 2*(200*J v - 2*P v) := by
  rw [change_local,local_identity,turn_sq,sub_self,mul_zero,zero_add]
  unfold J P turn
  dsimp
  ring
theorem descent {g : ℕ → ℝ} (hg : Sizes g) (hr : Roots) :
    energy (competitor (candidate g)) + 3/1000 < energy (candidate g) := by
  linarith only [gain hg hr,change_total (candidate g)]
end Gabor
