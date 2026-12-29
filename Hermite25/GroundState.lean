module
public import Hermite25.Base

@[expose] public section


/- A positive reflected periodic eigenvector by backward shooting.
   All interval tests in this file reduce to inequalities of integers. -/
noncomputable section
namespace Gabor
namespace Shooting

set_option maxHeartbeats 2000000

/-- Index k counts steps from the far end: k=0 gives site 13. -/
def shoot (a : ℕ → ℝ) (l : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k+2 => (a (12-k) - l) * shoot a l (k+1) - shoot a l k

theorem cont (a : ℕ → ℝ) (n : ℕ) : Continuous (fun l => shoot a l n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [shoot]; exact continuous_const
  | one => simp only [shoot]; exact continuous_const
  | more k h₀ h₁ =>
    simp only [shoot]
    exact ((continuous_const.sub continuous_id).mul h₁).sub h₀

def wave (a : ℕ → ℝ) (l : ℝ) (j : ℕ) := shoot a l (13-j)

def Rec (a : ℕ → ℝ) (l : ℝ) (u : ℕ → ℝ) : Prop :=
  u 12 = 1 ∧ u 13 = 1 ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 12 → u (j-1) = (a j - l)*u j - u (j+1)

theorem wave_rec (a : ℕ → ℝ) (l : ℝ) : Rec a l (wave a l) := by
  refine ⟨?_, ?_, ?_⟩
  · change shoot a l 1 = 1
    rw [shoot]
  · change shoot a l 0 = 1
    rw [shoot]
  · intro j hj hj'
    unfold wave
    rw [show 13 - (j - 1) = (12 - j) + 2 by omega, shoot,
        show 12 - (12 - j) = j by omega, show 12 - j + 1 = 13 - j by omega,
        show 12 - j = 13 - (j+1) by omega]

def Box (x L U : ℝ) := L ≤ 100000000*x ∧ 100000000*x ≤ U

theorem startbox {u : ℝ} (h : u = 1) : Box u 100000000 100000000 := by
  subst u
  norm_num [Box]

theorem step {a l x y z A B P Q L U M N : ℝ} (S T : ℝ)
    (e : z = (a - l)*x - y)
    (ha : A ≤ 100000*a ∧ 100000*a ≤ B)
    (hl : P ≤ 100000*l ∧ 100000*l ≤ Q)
    (hx : Box x L U) (hy : Box y M N)
    (ck : 0 ≤ A-Q ∧ 0 ≤ L ∧
          100000*(S+N) ≤ (A-Q)*L ∧ (B-P)*U ≤ 100000*(T+M)) :
    Box z S T := by
  unfold Box at *
  obtain ⟨ha₀, ha₁, ha₂, ha₃⟩ := ck
  have h : A-Q ≤ 100000*(a-l) := by linarith
  have h' : 100000*(a-l) ≤ B-P := by linarith
  have h₀ := mul_le_mul h hx.1 ha₁ (le_trans ha₀ h)
  have h₁ := mul_le_mul h' hx.2 (le_trans ha₁ hx.1) (le_trans (le_trans ha₀ h) h')
  constructor <;> linarith

theorem lower {a : ℕ → ℝ} {u : ℕ → ℝ} (ha : Coeff a)
    (h : Rec a (24340/100000) u) : 0 ≤ (2-(24340/100000))*u 0 - 2*u 1 := by
  have hl : 24340 ≤ (100000:ℝ)*(24340/100000) ∧ (100000:ℝ)*(24340/100000) ≤ 24340 := by norm_num
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := ha
  have b13 := startbox h.2.1
  have b12 := startbox h.1
  have b11 : Box (u 11) 474082000 474083000 :=
    step _ _ (h.2.2 12 (by decide) (by decide)) c12 hl b12 b13 (by norm_num)
  have b10 : Box (u 10) 2562515624 2562525982 :=
    step _ _ (h.2.2 11 (by decide) (by decide)) c11 hl b11 b12 (by norm_num)
  have b9 : Box (u 9) 13298490348 13298572644 :=
    step _ _ (h.2.2 10 (by decide) (by decide)) c10 hl b10 b11 (by norm_num)
  have b8 : Box (u 8) 64348030294 64348587706 :=
    step _ _ (h.2.2 9 (by decide) (by decide)) c9 hl b9 b10 (by norm_num)
  have b7 : Box (u 7) 283226803155 283230097576 :=
    step _ _ (h.2.2 8 (by decide) (by decide)) c8 hl b8 b9 (by norm_num)
  have b6 : Box (u 6) 1105763297776 1105780297929 :=
    step _ _ (h.2.2 7 (by decide) (by decide)) c7 hl b7 b8 (by norm_num)
  have b5 : Box (u 5) 3731807494281 3731883574232 :=
    step _ _ (h.2.2 6 (by decide) (by decide)) c6 hl b6 b7 (by norm_num)
  have b4 : Box (u 4) 10606721431321 10607014531802 :=
    step _ _ (h.2.2 5 (by decide) (by decide)) c5 hl b5 b6 (by norm_num)
  have b3 : Box (u 3) 24746527065579 24747496172881 :=
    step _ _ (h.2.2 4 (by decide) (by decide)) c4 hl b4 b5 (by norm_num)
  have b2 : Box (u 2) 46276837372761 46279605596396 :=
    step _ _ (h.2.2 3 (by decide) (by decide)) c3 hl b3 b4 (by norm_num)
  have b1 : Box (u 1) 67990360385384 67997339753543 :=
    step _ _ (h.2.2 2 (by decide) (by decide)) c2 hl b2 b3 (by norm_num)
  have b0 : Box (u 0) 77424095799583 77440242468426 :=
    step _ _ (h.2.2 1 (by decide) (by decide)) c1 hl b1 b2 (by norm_num)
  unfold Box at b0 b1
  linarith only [b0, b1]

theorem upper {a : ℕ → ℝ} {u : ℕ → ℝ} (ha : Coeff a)
    (h : Rec a (24360/100000) u) : (2-(24360/100000))*u 0 - 2*u 1 ≤ 0 := by
  have hl : 24360 ≤ (100000:ℝ)*(24360/100000) ∧ (100000:ℝ)*(24360/100000) ≤ 24360 := by norm_num
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := ha
  have b13 := startbox h.2.1
  have b12 := startbox h.1
  have b11 : Box (u 11) 474062000 474063000 :=
    step _ _ (h.2.2 12 (by decide) (by decide)) c12 hl b12 b13 (by norm_num)
  have b10 : Box (u 10) 2562308488 2562318846 :=
    step _ _ (h.2.2 11 (by decide) (by decide)) c11 hl b11 b12 (by norm_num)
  have b9 : Box (u 9) 13296884607 13296966899 :=
    step _ _ (h.2.2 10 (by decide) (by decide)) c10 hl b10 b11 (by norm_num)
  have b8 : Box (u 8) 64337498864 64338056223 :=
    step _ _ (h.2.2 9 (by decide) (by decide)) c9 hl b9 b10 (by norm_num)
  have b7 : Box (u 7) 283167010991 283170304947 :=
    step _ _ (h.2.2 8 (by decide) (by decide)) c8 hl b8 b9 (by norm_num)
  have b6 : Box (u 6) 1105470172902 1105487169824 :=
    step _ _ (h.2.2 7 (by decide) (by decide)) c7 hl b7 b8 (by norm_num)
  have b5 : Box (u 5) 3730581853527 3730657914950 :=
    step _ _ (h.2.2 6 (by decide) (by decide)) c6 hl b6 b7 (by norm_num)
  have b4 : Box (u 4) 10602421696010 10602714707640 :=
    step _ _ (h.2.2 5 (by decide) (by decide)) c5 hl b5 b6 (by norm_num)
  have b3 : Box (u 3) 24734087709195 24735056457810 :=
    step _ _ (h.2.2 4 (by decide) (by decide)) c4 hl b4 b5 (by norm_num)
  have b2 : Box (u 2) 46247596528436 46250363520573 :=
    step _ _ (h.2.2 3 (by decide) (by decide)) c3 hl b3 b4 (by norm_num)
  have b1 : Box (u 1) 67934952513939 67941928209694 :=
    step _ _ (h.2.2 2 (by decide) (by decide)) c2 hl b2 b3 (by norm_num)
  have b0 : Box (u 0) 77338940141360 77355076947768 :=
    step _ _ (h.2.2 1 (by decide) (by decide)) c1 hl b1 b2 (by norm_num)
  unfold Box at b0 b1
  linarith only [b0, b1]

theorem enclose {a : ℕ → ℝ} {u : ℕ → ℝ} (ha : Coeff a)
    {l : ℝ} (hl : 24340 ≤ 100000*l ∧ 100000*l ≤ 24360) (h : Rec a l u) :
    Box (u 0) 77220114587268 77559082688465 ∧
    Box (u 1) 67892886197407 68039410622821 ∧
    Box (u 2) 46234542575121 46292660769640 ∧
    Box (u 3) 24730618632930 24750965523768 ∧
    Box (u 4) 10601641150880 10607795127923 ∧
    Box (u 5) 3730434004949 3732031430483 ∧
    Box (u 6) 1105446758849 1105803712891 ∧
    Box (u 7) 283163967099 283233141547 ∧
    Box (u 8) 64337191103 64348895471 ∧
    Box (u 9) 13296864607 13298592644 ∧
    Box (u 10) 2562308488 2562525982 ∧
    Box (u 11) 474062000 474083000 ∧
    Box (u 12) 100000000 100000000 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := ha
  have b13 := startbox h.2.1
  have b12 := startbox h.1
  have b11 : Box (u 11) 474062000 474083000 :=
    step _ _ (h.2.2 12 (by decide) (by decide)) c12 hl b12 b13 (by norm_num)
  have b10 : Box (u 10) 2562308488 2562525982 :=
    step _ _ (h.2.2 11 (by decide) (by decide)) c11 hl b11 b12 (by norm_num)
  have b9 : Box (u 9) 13296864607 13298592644 :=
    step _ _ (h.2.2 10 (by decide) (by decide)) c10 hl b10 b11 (by norm_num)
  have b8 : Box (u 8) 64337191103 64348895471 :=
    step _ _ (h.2.2 9 (by decide) (by decide)) c9 hl b9 b10 (by norm_num)
  have b7 : Box (u 7) 283163967099 283233141547 :=
    step _ _ (h.2.2 8 (by decide) (by decide)) c8 hl b8 b9 (by norm_num)
  have b6 : Box (u 6) 1105446758849 1105803712891 :=
    step _ _ (h.2.2 7 (by decide) (by decide)) c7 hl b7 b8 (by norm_num)
  have b5 : Box (u 5) 3730434004949 3732031430483 :=
    step _ _ (h.2.2 6 (by decide) (by decide)) c6 hl b6 b7 (by norm_num)
  have b4 : Box (u 4) 10601641150880 10607795127923 :=
    step _ _ (h.2.2 5 (by decide) (by decide)) c5 hl b5 b6 (by norm_num)
  have b3 : Box (u 3) 24730618632930 24750965523768 :=
    step _ _ (h.2.2 4 (by decide) (by decide)) c4 hl b4 b5 (by norm_num)
  have b2 : Box (u 2) 46234542575121 46292660769640 :=
    step _ _ (h.2.2 3 (by decide) (by decide)) c3 hl b3 b4 (by norm_num)
  have b1 : Box (u 1) 67892886197407 68039410622821 :=
    step _ _ (h.2.2 2 (by decide) (by decide)) c2 hl b2 b3 (by norm_num)
  have b0 : Box (u 0) 77220114587268 77559082688465 :=
    step _ _ (h.2.2 1 (by decide) (by decide)) c1 hl b1 b2 (by norm_num)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩

theorem normalize {a : ℕ → ℝ} {l : ℝ} {u : ℕ → ℝ}
    (ha : Coeff a) (hl : 24340 ≤ 100000*l ∧ 100000*l ≤ 24360)
    (h : Rec a l u) (h0 : (2-l)*u 0 - 2*u 1 = 0) :
    ∃ g, Ground a l g ∧ Small g := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := enclose ha hl h
  unfold Box at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  have hu : 0 < u 1 := by linarith only [b1]
  let g : ℕ → ℝ := fun j => u j / u 1
  have h1 : g 1 = 1 := div_self hu.ne'
  have h2 : (2-l)*g 0 = 2*g 1 := by
    unfold g
    rw [← mul_div_assoc, ← mul_div_assoc, sub_eq_zero.mp h0]
  have hr : ∀ j : ℕ, 1 ≤ j → j ≤ 12 → (a j - l)*g j = g (j-1) + g (j+1) := by
    intro j hj h'
    unfold g
    rw [← mul_div_assoc, ← add_div, h.2.2 j hj h', sub_add_cancel]
  have hg : ∀ j ≤ 12, 0 < g j := by
    intro j hj
    refine div_pos ?_ hu
    interval_cases j <;> linarith only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
  refine ⟨g, ⟨h1, hg, h2, hr, by unfold g; rw [h.1, h.2.1]⟩, ?_⟩
  have hg0 : 113840 ≤ 100000*g 0 ∧ 100000*g 0 ≤ 113880 := by
    have s := hg 0 (by decide)
    constructor <;> nlinarith only [s, hl.1, hl.2, h1, h2]
  have hg2 : 67969 ≤ 100000*g 2 ∧ 100000*g 2 ≤ 68170 := by
    have e : (a 1 - l)*g 1 = g 0 + g 2 := hr 1 (by decide) (by decide)
    rw [h1, mul_one] at e
    constructor <;> linarith only [ha.1, hl, e, hg0]
  unfold Small
  refine ⟨by constructor <;> linarith only [hg0], by rw [h1]; norm_num, hg2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold g
    rw [← mul_div_assoc, le_div_iff₀ hu, div_le_iff₀ hu]
    constructor <;> linarith only [b1, b3]
  · unfold g
    rw [← mul_div_assoc, le_div_iff₀ hu, div_le_iff₀ hu]
    constructor <;> linarith only [b1, b4]
  · unfold g
    rw [← mul_div_assoc, le_div_iff₀ hu, div_le_iff₀ hu]
    constructor <;> linarith only [b1, b5]
  · unfold g
    rw [← mul_div_assoc, le_div_iff₀ hu, div_le_iff₀ hu]
    constructor <;> linarith only [b1, b6]
  · unfold g
    rw [← mul_div_assoc, le_div_iff₀ hu, div_le_iff₀ hu]
    constructor <;> linarith only [b1, b7]
  · unfold g
    rw [← mul_div_assoc, le_div_iff₀ hu, div_le_iff₀ hu]
    constructor <;> linarith only [b1, b8]
  · unfold g
    rw [← mul_div_assoc, le_div_iff₀ hu, div_le_iff₀ hu]
    constructor <;> linarith only [b1, b9]
  · unfold g
    rw [← mul_div_assoc, le_div_iff₀ hu, div_le_iff₀ hu]
    constructor <;> linarith only [b1, b10]
  · unfold g
    rw [← mul_div_assoc, le_div_iff₀ hu, div_le_iff₀ hu]
    constructor <;> linarith only [b1, b11]
  · unfold g
    rw [← mul_div_assoc, le_div_iff₀ hu, div_le_iff₀ hu]
    constructor <;> linarith only [b1, b12]

end Shooting

open Shooting

/-- Existence for the entire rational box of diagonal perturbations. -/
theorem exists_ground (a : ℕ → ℝ) (ha : Coeff a) :
    ∃ l g, Ground a l g ∧ Small g := by
  let F : ℝ → ℝ := fun l => (2-l)*wave a l 0 - 2*wave a l 1
  have cf : Continuous F :=
    ((continuous_const.sub continuous_id).mul (cont a 13)).sub
      (continuous_const.mul (cont a 12))
  have h : (24340/100000:ℝ) ≤ 24360/100000 := by norm_num
  have hF : 0 ∈ Set.Icc (F (24360/100000)) (F (24340/100000)) :=
    ⟨upper ha (wave_rec _ _), lower ha (wave_rec _ _)⟩
  obtain ⟨l, hl, ht⟩ := intermediate_value_Icc' h cf.continuousOn hF
  rw [Set.mem_Icc] at hl
  exact ⟨l, normalize ha (by constructor <;> linarith only [hl]) (wave_rec a l) ht⟩


end Gabor
