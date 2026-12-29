module
public import Hermite25.Coordinates

@[expose] public section


/-!
The Gram condition yields an expansion of every cyclic signal.
The proof uses only finite sums. The squared Hilbert–Schmidt norm of the
difference between the identity and the orthogonal projection is zero.
-/
noncomputable section
open scoped ComplexConjugate
open Finset
namespace Gabor

namespace Completion
abbrev U := (Q × Q) → Fin 25 → ℂ

def onbGram (u : U) : Prop := ∀ i r : Q × Q,
    (∑ j : Fin 25, conj (u i j) * u r j) = if i = r then 1 else 0

def p (u : U) (k j : Fin 25) := ∑ i : Q × Q, conj (u i k) * u i j

theorem row_fixed (u : U) (h : onbGram u) (i : Q × Q) (k : Fin 25) :
    (∑ j, conj (u i j) * p u k j) = conj (u i k) := by
  calc
    _ = ∑ r, conj (u r k) * ∑ j, conj (u i j) * u r j := by
      simp only [p,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      unfold onbGram at h
      simp [h,mul_ite]

theorem row_sq (u : U) (h : onbGram u) (k : Fin 25) :
    (∑ j, conj (p u k j) * p u k j) = p u k k := by
  calc
    _ = ∑ i, (∑ j, conj (u i j) * p u k j) * u i k := by
      conv_lhs =>
        arg 2; ext j; lhs; unfold p; rw [map_sum]
      conv_lhs =>
        arg 2; ext j; rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_mul,starRingEnd_apply,star_star]
      ring
    _ = _ := by
      simp only [row_fixed u h]
      rfl

theorem diag_real (u : U) (k : Fin 25) : conj (p u k k) = p u k k := by
  simp only [p,map_sum,map_mul,starRingEnd_apply,star_star]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem trace_p (u : U) (h : onbGram u) : (∑ k, p u k k) = 25 := by
  unfold p
  rw [Finset.sum_comm]
  unfold onbGram at h
  simp [h,Q]

theorem deficit (u : U) (h : onbGram u) (k : Fin 25) :
    ((∑ j, ‖p u k j - if k = j then 1 else 0‖^2 : ℝ) : ℂ) = 1 - p u k k := by
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ j, (conj (p u k j) * p u k j +
             if k = j then 1 - 2 * p u k k else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← conj_sq]
      split_ifs with e
      · subst j
        rw [map_sub,map_one,diag_real]
        ring
      · simp
    _ = _ := by
      rw [Finset.sum_add_distrib,row_sq u h]
      simp
      ring

theorem complete (u : U) (h : onbGram u) (k j : Fin 25) :
    p u k j = if k = j then 1 else 0 := by
  have z : (∑ a, ∑ b, ‖p u a b - if a = b then 1 else 0‖^2 : ℝ) = 0 := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_sum]
    simp only [deficit u h,Finset.sum_sub_distrib,trace_p u h]
    norm_num
  have zn := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))).mp z k (mem_univ _)
  have zk := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => sq_nonneg _)).mp zn j (mem_univ _)
  simpa [sub_eq_zero] using zk

theorem reconstruct (u : U) (h : onbGram u) (x : Fin 25 → ℂ) (j : Fin 25) :
    x j = ∑ i, (∑ k, x k * conj (u i k)) * u i j := by
  symm
  calc
    _ = ∑ k, x k * p u k j := by
      simp only [p,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp [complete u h,mul_ite]
end Completion

theorem spans25 (f : Fin 25 → ℂ) (h : Admissible25 f) (x : Fin 25 → ℂ) :
    ∃ c : Q × Q → ℂ, ∀ j, x j = ∑ i : Q × Q, c i * atom25 f i.1 i.2 j := by
  let u : Completion.U := fun i => atom25 f i.1 i.2
  have hg : Completion.onbGram u := by
    rintro ⟨k,l⟩ ⟨r,s⟩
    simpa [u] using h k l r s
  exact ⟨fun i => ∑ k, x k * conj (u i k), Completion.reconstruct u hg x⟩

end Gabor
