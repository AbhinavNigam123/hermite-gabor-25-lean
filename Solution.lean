module
public import Hermite25.Bridge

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

set_option maxHeartbeats 4000000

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
  obtain ⟨l,lower,⟨u,hu⟩,hall⟩ := Gabor.Orbit.allGain
  have state : GroundState u := by
    refine ⟨hu.1,hu.2.1,?_⟩
    intro x hx
    change Gabor.Bowman.objective (Gabor.liftReal u) ≤ Gabor.Bowman.objective x
    change Gabor.mass x = 1 at hx
    simpa only [hx,mul_one,hu.2.2] using lower x
  have level (g) (hg : GroundState g) : Gabor.Bowman.positive l g := by
    refine ⟨hg.1,hg.2.1,?_⟩
    have H : Gabor.mass (Gabor.liftReal g) = 1 := hg.2.1
    have top : Gabor.Bowman.objective (Gabor.liftReal g) ≤
        Gabor.Bowman.objective (Gabor.liftReal u) := hg.2.2 _ state.2.1
    rw [hu.2.2] at top
    exact le_antisymm top (by simpa only [H,mul_one] using lower (Gabor.liftReal g))
  refine ⟨Gabor.Cert.bij,Gabor.Cert.distZ,Gabor.Cert.equivalence,
    ⟨u,state,fun g hg => Gabor.Cert.unique lower (level g hg) hu⟩,?_⟩
  intro g hg
  let p := Gabor.Bowman.canonical (Gabor.liftReal g)
  obtain ⟨nz,phase,sample,sym,_,basis,trial⟩ := hall g (level g hg)
  have rp : Restricted p := ⟨basis,fun j => congrFun sym.1 j,sym.2.1,sym.2.2,sample⟩
  have path (t : ℝ) : ∃ w, Restricted w ∧
      (∀ m n, Z w m n = Z p m n * factor (sign m n) t) ∧
      25 * size2 (w-p) = 32*t^2 / (1+t^2) ∧
      (0 < t → t ≤ 1/100 → 25*E p - 25*E w > 2*t) := by
    obtain ⟨w,hw,_,bw,zw,sw,dist,gain⟩ := trial t
    refine ⟨w,⟨bw,fun j => congrFun hw.1 j,hw.2.1,hw.2.2,sw.trans sample⟩,?_,?_,?_⟩
    · intro m n
      have mask : ∀ i j, sign i j = Gabor.Orbit.full i j := by decide
      change Gabor.Bowman.ZB w m n = Gabor.Bowman.ZB (Gabor.Bowman.canonical
        (Gabor.liftReal g)) m n * factor (sign m n) t
      rw [zw,phase,mask]
      exact Gabor.Cert.cayley _ _
    · apply (eq_div_iff (by positivity)).mpr
      rw [mul_comm]
      exact dist
    · intro ht ht'
      have h : 25*E w + 2*t < 25*E p := gain ht ht'
      linarith only [h]
  have nearby (r : ℝ) (hr : 0 < r) : ∃ w, Restricted w ∧ 0 < size2 (w-p) ∧
      size2 (w-p) < r^2 ∧ E w < E p := by
    let t := min (r/2) (1/100)
    have ht : 0 < t := lt_min (by positivity) (by norm_num)
    have hb : t ≤ r/2 := min_le_left _ _
    obtain ⟨w,rw',_,hd,hg'⟩ := path t
    have h := (eq_div_iff (by positivity)).mp hd
    have pos : 0 < 25 * size2 (w-p) := by rw [hd]; positivity
    refine ⟨w,rw',by linarith only [pos],?_,?_⟩
    · nlinarith only [h,pos,mul_nonneg pos.le (sq_nonneg t),sq_pos_of_pos hr,
        mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ r/2+t by positivity)]
    · linarith only [hg' ht (min_le_right _ _),ht]
  refine ⟨nz,p,phase,rp,fun x hx ne => Gabor.Cert.nearest hx basis ne nz phase,
    path,nearby,?_⟩
  rintro ⟨r,hr,loc⟩
  obtain ⟨w,rw',_,small,better⟩ := nearby r hr
  exact better.not_ge (loc w rw' small)
end Window
