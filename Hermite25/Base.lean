module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section
namespace Gabor
open Real
abbrev Q := Fin 5
abbrev Grid := Q → Q → ℂ
def θ : ℝ := 2 * π / 25
def W : ℂ := Complex.exp (θ * Complex.I)
def Z : ℂ := W ^ 5
def A (j : ℕ) := 4 - 2 * cos (j * θ)
def Ground (a : ℕ → ℝ) (l : ℝ) (g : ℕ → ℝ) : Prop :=
  g 1 = 1 ∧ (∀ j ≤ 12, 0 < g j) ∧ (2 - l)*g 0 = 2*g 1 ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ 12 → (a j - l)*g j = g (j-1) + g (j+1)) ∧ g 13 = g 12
def Coeff (a : ℕ → ℝ) : Prop :=
  (206283 ≤ 100000*a 1 ∧ 100000*a 1 ≤ 206284) ∧
  (224738 ≤ 100000*a 2 ∧ 100000*a 2 ≤ 224739) ∧
  (254206 ≤ 100000*a 3 ∧ 100000*a 3 ≤ 254207) ∧
  (292834 ≤ 100000*a 4 ∧ 100000*a 4 ≤ 292835) ∧
  (338196 ≤ 100000*a 5 ∧ 100000*a 5 ≤ 338197) ∧
  (387441 ≤ 100000*a 6 ∧ 100000*a 6 ≤ 387442) ∧
  (437476 ≤ 100000*a 7 ∧ 100000*a 7 ≤ 437477) ∧
  (485155 ≤ 100000*a 8 ∧ 100000*a 8 ≤ 485156) ∧
  (527484 ≤ 100000*a 9 ∧ 100000*a 9 ≤ 527485) ∧
  (561803 ≤ 100000*a 10 ∧ 100000*a 10 ≤ 561804) ∧
  (585955 ≤ 100000*a 11 ∧ 100000*a 11 ≤ 585956) ∧
  (598422 ≤ 100000*a 12 ∧ 100000*a 12 ≤ 598423)
def Small (g : ℕ → ℝ) : Prop :=
  (113763 ≤ 100000*g 0 ∧ 100000*g 0 ≤ 113964) ∧
  (99900 ≤ 100000*g 1 ∧ 100000*g 1 ≤ 100101) ∧
  (67969 ≤ 100000*g 2 ∧ 100000*g 2 ≤ 68170) ∧
  (36302 ≤ 100000*g 3 ∧ 100000*g 3 ≤ 36503) ∧
  (15503 ≤ 100000*g 4 ∧ 100000*g 4 ≤ 15704) ∧
  (5389 ≤ 100000*g 5 ∧ 100000*g 5 ≤ 5590) ∧
  (1526 ≤ 100000*g 6 ∧ 100000*g 6 ≤ 1727) ∧
  (316 ≤ 100000*g 7 ∧ 100000*g 7 ≤ 517) ∧
  (0 ≤ 100000*g 8 ∧ 100000*g 8 ≤ 195) ∧
  (0 ≤ 100000*g 9 ∧ 100000*g 9 ≤ 120) ∧
  (0 ≤ 100000*g 10 ∧ 100000*g 10 ≤ 104) ∧
  (0 ≤ 100000*g 11 ∧ 100000*g 11 ≤ 101) ∧
  (0 ≤ 100000*g 12 ∧ 100000*g 12 ≤ 101)
end Gabor
