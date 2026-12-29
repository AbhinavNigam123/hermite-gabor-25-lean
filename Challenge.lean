module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic

/- Count all 25 samples, with addition in the cyclic group. Use all
   25 distinct atoms and require both orthogonality and spanning. -/
@[expose] public section
noncomputable section
namespace Window
open Finset
open scoped ComplexConjugate

abbrev I5 := Fin 5
abbrev X := Fin 25 → ℂ
abbrev Array5 := I5 → I5 → ℂ

def root : ℂ := Complex.exp ((↑(2 * Real.pi / 25 : ℝ)) * Complex.I)
def size2 (x : X) : ℝ := ∑ j, ‖x j‖ ^ 2
def embed (g : Fin 25 → ℝ) : X := fun j => g j
def minus (x : X) : X := fun k => (∑ j, root ^ (-(j*k)).val * x j) / 5
def plus (x : X) : X := fun k => (∑ j, root ^ (j*k).val * x j) / 5
def rough (x : X) : ℝ := ∑ j, ‖x (j+1) - x j‖ ^ 2
def E (x : X) := rough x + rough (minus x)
def GroundState (g : Fin 25 → ℝ) : Prop :=
  (∀ j, 0 < g j) ∧ size2 (embed g) = 1 ∧
  ∀ x : X, size2 x = 1 → E (embed g) ≤ E x

def entry (m b : I5) : Fin 25 :=
  ⟨m.val + 5*b.val, Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_of_lt_succ m.isLt)
    (Nat.mul_le_mul_left 5 (Nat.le_of_lt_succ b.isLt)))⟩

def Z (x : X) : Array5 := fun m n =>
  (∑ b : I5, conj ((root ^ 5) ^ (b*n).val) * x (entry m b)) / (Real.sqrt 5 : ℂ)

def translate (x : X) (k l : I5) : X := fun j =>
  root ^ (5*l.val*j.val) *
    x (j + ⟨5*k.val, Nat.mul_lt_mul_of_pos_left k.isLt (Nat.succ_pos 4)⟩)

def Generator (x : X) : Prop :=
  (∀ k l r s, (∑ j, conj (translate x k l j) * translate x r s j) =
    if k = r ∧ l = s then 1 else 0) ∧
  ∀ y : X, ∃ a : I5 × I5 → ℂ, ∀ j,
    y j = ∑ i : I5 × I5, a i * translate x i.1 i.2 j

def Restricted (x : X) : Prop :=
  Generator x ∧ (∀ j, conj (x j) = x j) ∧ plus x = x ∧ minus x = x ∧
  x 0 = 1 / (Real.sqrt 5 : ℂ)

def sign (m n : I5) : ℤ :=
  if (m,n) ∈ ([(1,2),(3,1),(4,3),(2,4)] : List (I5 × I5)) then 1
  else if (m,n) ∈ ([(1,3),(3,4),(4,2),(2,1)] : List (I5 × I5)) then -1 else 0

def factor (s : ℤ) (t : ℝ) : ℂ :=
  (1 + Complex.I * (↑((s : ℝ)*t) : ℂ)) / (1 - Complex.I * (↑((s : ℝ)*t) : ℂ))

def Local (p : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x, Restricted x → size2 (x-p) < r^2 → E p ≤ E x

/-- Finite unitary formulation. The canonical projection is specified
    in transform coordinates. Unitarity makes these coordinates unique.
    All radii refer to the Euclidean norm on complex signals. -/
theorem strictDescent :
    Function.Bijective Z ∧
    (∀ x y, size2 (x-y) = ∑ m, ∑ n, ‖Z x m n - Z y m n‖^2) ∧
    (∀ x, Generator x ↔ ∀ m n, ‖Z x m n‖^2 = 1/25) ∧
    (∃! g, GroundState g) ∧
    ∀ g, GroundState g →
      (∀ m n, Z (embed g) m n ≠ 0) ∧
      ∃ p, (∀ m n, Z p m n = (Z (embed g) m n / (‖Z (embed g) m n‖ : ℂ)) / 5) ∧
        Restricted p ∧
        (∀ x, Generator x → x ≠ p → size2 (p - embed g) < size2 (x - embed g)) ∧
        (∀ t : ℝ, ∃ w, Restricted w ∧
          (∀ m n, Z w m n = Z p m n * factor (sign m n) t) ∧
          25 * size2 (w-p) = 32*t^2 / (1+t^2) ∧
          (0 < t → t ≤ 1/100 → 25*E p - 25*E w > 2*t)) ∧
        (∀ r : ℝ, 0 < r → ∃ w, Restricted w ∧ 0 < size2 (w-p) ∧
          size2 (w-p) < r^2 ∧ E w < E p) ∧ ¬ Local p := by
  sorry
end Window
