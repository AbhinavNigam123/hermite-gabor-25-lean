module
public import Hermite25.Universal
@[expose] public section
noncomputable section
namespace Gabor.Cert
open Finset Bowman Orbit
open scoped ComplexConjugate
set_option maxHeartbeats 4000000

lemma bij : Function.Bijective ZB := by
  constructor
  · intro x y e
    apply Orbit.inject
    funext m n
    have h := congrFun (congrFun e m) n
    rw [normalized, normalized] at h
    exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))) h
  · intro v
    refine ⟨S (fun m n => 5 * v m n), ?_⟩
    funext m n
    rw [S, ZB_synth]
    ring

lemma represent (x : Signal) : ∃ v, x = S v := by
  refine ⟨fun m n => 5 * ZB x m n, bij.1 ?_⟩
  funext m n
  rw [S,ZB_synth]
  ring

lemma distZ (x y : Signal) :
    mass (x-y) = ∑ m, ∑ n, ‖ZB x m n - ZB y m n‖^2 := by
  obtain ⟨v,rfl⟩ := represent x
  obtain ⟨w,rfl⟩ := represent y
  unfold S
  apply mul_left_cancel₀ (by norm_num : (25 : ℝ) ≠ 0)
  rw [distance_formula,mul_sum]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [ZB_synth,ZB_synth,← sub_div,norm_div]
  norm_num
  ring

lemma innerZ (x y : Signal) :
    (∑ j, conj (assemble (ZB x) j) * assemble (ZB y) j) = ∑ j, conj (x j) * y j := by
  obtain ⟨v,rfl⟩ := represent x
  obtain ⟨w,rfl⟩ := represent y
  simp only [S,← sum_slots,assemble_slot,ZB_synth,synth,parseval]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [map_div₀,map_ofNat]
  ring

lemma atomZ (x : Signal) (k l m n : Q) :
    ‖ZB (atom25 x k l) m n‖ = ‖ZB x m n‖ := by
  obtain ⟨v,rfl⟩ := represent x
  have eq : atom25 (S v) k l = S (fun i j => χ l i * χ k j * v i j) := by
    funext a
    obtain ⟨⟨u,b⟩,rfl⟩ := slotEquiv.surjective a
    change atom25 (assemble (synth v)) k l (slot u b) = assemble _ (slot u b)
    rw [atom_slot,assemble_slot,atom_line]
    rfl
  rw [eq,S,S,ZB_synth,ZB_synth]
  simp only [norm_div,norm_mul,chi_norm,one_mul]

lemma equivalence (x : Signal) : Basis25 x ↔ feasible x := by
  constructor
  · intro hx m n
    let u : Completion.U := fun i => assemble (ZB (atom25 x i.1 i.2))
    have h : Completion.onbGram u := by
      rintro ⟨k,l⟩ ⟨r,s⟩
      simp only [u,innerZ,Prod.mk.injEq]
      exact hx.1 k l r s
      /-
        (show (∑ j, conj (assemble (ZB (atom25 x k l)) j) * assemble (ZB (atom25 x r s)) j) =
          if k = r ∧ l = s then 1 else 0 by rw [innerZ]; exact hx.1 k l r s) -/
    have e := Completion.complete u h (slot m n) (slot m n)
    simp only [Completion.p,u,assemble_slot,conj_sq,atomZ,ite_true,sum_const,card_univ,
      Fintype.card_prod,Fintype.card_fin] at e
    norm_num at e
    have e' : (25 : ℝ) * ‖ZB x m n‖^2 = 1 := by exact_mod_cast e
    linarith only [e']
  · intro hx
    obtain ⟨v,rfl⟩ := represent x
    apply as_basis
    intro m n
    have e := hx m n
    rw [S,ZB_synth,norm_div] at e
    norm_num at e
    nlinarith [norm_nonneg (v m n)]

lemma radial (x p z : ℂ) (hx : ‖x‖^2 = 1/25) (hp : ‖p‖^2 = 1/25)
    (hz : z ≠ 0) (e : p = phase z / 5) :
    ‖x-z‖^2 = ‖p-z‖^2 + 5*‖z‖*‖x-p‖^2 := by
  have h : z = (↑(5*‖z‖ : ℝ) : ℂ) * p := by
    rw [e,phase,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp
  generalize ‖z‖ = r at h ⊢
  rw [h]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at hx hp ⊢
  linear_combination (1 - 5*r) * hx + (5*r - 1) * hp

lemma nearest {x p z : Signal} (hx : Basis25 x) (hp : Basis25 p) (hne : x ≠ p)
    (hz : ∀ m n, ZB z m n ≠ 0) (e : ∀ m n, ZB p m n = phase (ZB z m n) / 5) :
    mass (p-z) < mass (x-z) := by
  have h : ∃ m n, ZB x m n ≠ ZB p m n := by
    by_contra! h
    exact hne (bij.1 (by funext i j; exact h i j))
  obtain ⟨i,j,hij⟩ := h
  have diff (m n) := radial _ _ _ ((equivalence x).mp hx m n)
    ((equivalence p).mp hp m n) (hz m n) (e m n)
  rw [distZ,distZ]
  simp_rw [diff,sum_add_distrib]
  apply lt_add_of_pos_right
  apply sum_pos' (fun m _ => sum_nonneg fun n _ => by positivity)
  refine ⟨i,mem_univ _,sum_pos' (fun _ _ => by positivity) ⟨j,mem_univ _,?_⟩⟩
  exact mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (hz i j)))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij)))

lemma cayley (z : ℂ) (r : ℝ) :
    rotateAt r z / 5 = z / 5 * ((1 + Complex.I * r)/(1 - Complex.I * r)) := by
  have hn : 1 - Complex.I * (r : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [← mul_div_assoc,eq_div_iff hn]
  apply Complex.ext <;>
    simp [rotateAt] <;>
    field_simp <;> ring

lemma unique {l : ℝ} {u v : Fin 25 → ℝ} (lo : ∀ x, l * mass x ≤ objective x) (hu : positive l u) (hv : positive l v) : u = v := by
  obtain ⟨a,g,hg,_⟩ := exists_ground A coefficients
  obtain ⟨w,hw⟩ := unit_exists hg
  have he (f) : positive l f ↔ positiveUnit l f := by
    simp only [positive,positiveUnit,objective_eq]
  have U := (he u).mp hu
  have V := (he v).mp hv
  have ha : a ≤ l := by
    simpa only [U.2.1,U.2.2,mul_one] using spectral hg (liftReal u)
  -- The eigenlevel must also bound every normalized competitor.
  have hb : l ≤ a := by
    simpa only [hw.2.1,objective_eq,hw.2.2,mul_one] using lo (liftReal w)
  have hla := le_antisymm ha hb
  subst a
  obtain ⟨c,hc,ec⟩ := unique_ray hg U
  obtain ⟨d,hd,ed⟩ := unique_ray hg V
  have eu := U.2.1
  have ev := V.2.1
  rw [real_mass] at eu ev
  simp_rw [ec,mul_pow,← mul_sum] at eu
  simp_rw [ed,mul_pow,← mul_sum] at ev
  have nz : (∑ j : Fin 25, g (site j)^2) ≠ 0 := by
    intro e
    rw [e,mul_zero] at eu
    norm_num at eu
  have cd := mul_right_cancel₀ nz (eu.trans ev.symm)
  have : c = d := by nlinarith
  funext j
  rw [ec,ed,this]
end Gabor.Cert
