module
public import Hermite25.Transform

@[expose] public section


/-! Explicit identification of the two-coordinate formalization with the cyclic group of order 25. -/
noncomputable section
open scoped ComplexConjugate
open Finset
namespace Gabor

def assemble (f : Grid) (j : Fin 25) : ℂ :=
  f ⟨j.val % 5, by omega⟩ ⟨j.val / 5, by omega⟩

def slot (m b : Q) : Fin 25 := ⟨m.val+5*b.val, by omega⟩

def slotEquiv : (Q × Q) ≃ Fin 25 where
  toFun p := slot p.1 p.2
  invFun j := (⟨j.val % 5, by omega⟩, ⟨j.val / 5, by omega⟩)
  left_inv := by
    rintro ⟨m,b⟩
    apply Prod.ext <;> apply Fin.ext <;> simp only [slot] <;> omega
  right_inv := by
    intro j
    apply Fin.ext
    simp only [slot]
    omega

@[simp] theorem assemble_slot (f : Grid) (m b : Q) : assemble f (slot m b) = f m b := by
  unfold assemble slot
  congr 1 <;> apply Fin.ext <;> simp only <;> omega

theorem sum_slots {R : Type} [AddCommMonoid R] (u : Fin 25 → R) :
    (∑ m : Q, ∑ b : Q, u (slot m b)) = ∑ j : Fin 25, u j := by
  calc
    _ = ∑ p : Q × Q, u (slotEquiv p) := by rw [Fintype.sum_prod_type]; rfl
    _ = _ := Equiv.sum_comp slotEquiv u

theorem slot_succ (m b : Q) :
    slot m b + 1 = if m = 4 then slot 0 (b+1) else slot (m+1) b := by
  split_ifs with e
  · subst m
    apply Fin.ext
    rw [Fin.val_add]
    simp only [slot,Fin.val_add,Fin.val_one]
    change (4+5*b.val+1)%25 = 0+5*((b.val+1)%5)
    omega
  · have hm : m.val ≠ 4 := fun h => e (Fin.ext h)
    apply Fin.ext
    rw [Fin.val_add]
    simp only [slot,Fin.val_add,Fin.val_one]
    omega

theorem slot_phase (m b : Q) : W ^ (slot m b).val = W ^ m.val * Z ^ b.val := by
  unfold slot Z
  rw [← pow_mul, ← pow_add]

theorem oscillator_eq (f : Grid) : oscillator f = 25 * (∑ j : Fin 25,
    (‖assemble f j - assemble f (j+1)‖^2 + ‖assemble f j - W^j.val * assemble f j‖^2)) := by
  unfold oscillator
  rw [← sum_slots]
  apply congrArg ((25:ℝ) * ·)
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro b _
  rw [slot_phase, slot_succ, assemble_slot, norm_sub_rev]
  split_ifs <;> rw [assemble_slot]


def multiple (k : Q) : Fin 25 := ⟨5*k.val, by omega⟩

theorem slot_shift (m b k : Q) : slot m b + multiple k = slot m (b+k) := by
  apply Fin.ext
  rw [Fin.val_add]
  simp only [slot,multiple,Fin.val_add]
  omega

theorem slot_modulation (m b l : Q) :
    W ^ (5*l.val*(slot m b).val) = χ l m := by
  change W ^ (5*l.val*(m.val + 5*b.val)) = _
  rw [mul_assoc, pow_mul]
  change Z ^ (l.val * (m.val + 5*b.val)) = _
  rw [Nat.mul_add, pow_add]
  have h : l.val * (5*b.val) = 5 * (l.val*b.val) := by ring
  rw [h,pow_mul Z 5,root5,one_pow,mul_one,χ,Fin.val_mul]
  set t := l.val*m.val
  calc
    _ = Z ^ (t % 5 + 5 * (t/5)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,root5,one_pow,mul_one]

def atom25 (f : Fin 25 → ℂ) (k l : Q) (j : Fin 25) :=
  W ^ (5*l.val*j.val) * f (j + multiple k)

def Admissible25 (f : Fin 25 → ℂ) : Prop := ∀ k l r s : Q,
    (∑ j : Fin 25, conj (atom25 f k l j) * atom25 f r s j) =
      if k = r ∧ l = s then 1 else 0

theorem atom_slot (f : Grid) (k l m b : Q) :
    atom25 (assemble f) k l (slot m b) = atom f k l m b := by
  unfold atom25 atom
  rw [slot_shift,slot_modulation,assemble_slot]

theorem assemble_admissible (f : Grid) (h : Admissible f) : Admissible25 (assemble f) := by
  intro k l r s
  rw [← sum_slots]
  simpa only [atom_slot] using h k l r s

theorem gram25 (v : Grid) (hv : ∀ m n, ‖v m n‖ = 1) : Admissible25 (assemble (synth v)) :=
  assemble_admissible _ (gram v hv)

end Gabor
