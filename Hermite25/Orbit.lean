module
public import Hermite25.Bowman

@[expose] public section

/-! Real, Fourier-fixed strict descent. All transforms act on actual signals. -/
noncomputable section
namespace Gabor.Orbit
open Finset Bowman
open scoped ComplexConjugate
set_option maxHeartbeats 1600000

def C (x : Signal) : Signal := fun i => conj (x i)
def S (v : Grid) := assemble (synth v)
def R (v : Grid) : Grid := fun m n => W^(m.val*n.val) * v n (-m)
def H (v : Grid) : Grid := fun m n => conj (v m (-n))

lemma pow_mod (a : ℕ) : W^(a%25) = W^a := by
  calc
    _ = W ^ (a % 25) * (W ^ 25) ^ (a / 25) := by simp [root25]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

lemma isometry (x : Signal) : cost (F x) = cost x := by
  have h (k : Fin 25) : F x k - W^k.val * F x k = F (fun j => x j - x (j-1)) k := by
    have e : W^k.val * (∑ j, W^(j*k).val * x j) =
        ∑ j, W^(j*k).val * x (j-1) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 25)) (fun j => W^(j*k).val * x (j-1)), mul_sum]
      apply sum_congr rfl
      intro j _
      change _ = W^((j+1)*k).val * x (j+1-1)
      rw [add_sub_cancel_right,add_mul,one_mul,Fin.val_add,pow_mod,pow_add]
      ring
    simp only [F, ← mul_div_assoc, e, ← sub_div, mul_sub, sum_sub_distrib]
  unfold cost
  rw [fourier_identity (F x)]
  simp_rw [h]
  rw [parseval25, add_comm, ← Equiv.sum_comp (Equiv.addRight (1 : Fin 25))
    (fun j => ‖x j - x (j-1)‖^2)]
  congr 1
  apply sum_congr rfl
  intro i _
  change ‖x (i+1) - x (i+1-1)‖^2 = _
  rw [add_sub_cancel_right,norm_sub_rev]

lemma C_cost (x : Signal) : cost (C x) = cost x := by
  rw [cost_split,cost_split]
  simp [C,realForm]

lemma positive_F {l : ℝ} {g : ℕ → ℝ} (hg : Ground A l g)
    {u : Fin 25 → ℝ} (hu : positiveUnit l u) :
    ∃ b : ℝ, 0 < b ∧ ∀ j, F (liftReal u) j = b * (g (site j) : ℂ) := by
  let x := F (liftReal u)
  have hx : l * mass x = cost x := by
    have h : mass x = 1 := (parseval25 _).trans hu.2.1
    rw [h,mul_one,isometry,hu.2.2]
  rw [mass_split,mul_add,cost_split] at hx
  change _ = form A _ + form A _ at hx
  have hr := minimal A a_zero l g hg (fun i => (x i).re)
  have hi := minimal A a_zero l g hg (fun i => (x i).im)
  obtain ⟨b,hb⟩ := rigidity A a_zero l g hg (fun i => (x i).re) (by linarith only [hx,hr,hi])
  obtain ⟨a,ha⟩ := rigidity A a_zero l g hg (fun i => (x i).im) (by linarith only [hx,hr,hi])
  have h0 : x 0 = ((∑ j, u j : ℝ) : ℂ) / 5 := by simp [x,F,liftReal]
  have z : a = 0 := by
    have e := ha 0
    rw [h0] at e
    have az : a * g (site 0) = 0 := by simpa [Complex.div_im] using e.symm
    exact (mul_eq_zero.mp az).resolve_right (site_pos hg 0).ne'
  refine ⟨b,?_,fun j => ?_⟩
  · have t : 0 < ∑ j, u j := sum_pos (fun j _ => hu.1 j) univ_nonempty
    have e : 0 < b * g (site 0) := by
      rw [← hb 0,h0]
      simp
      positivity
    exact pos_of_mul_pos_left e (site_pos hg 0).le
  · change x j = _
    apply Complex.ext <;> simp [ha,hb,z]

lemma negχ (b n : Q) : χ b (-n) = conj (χ b n) := by
  rw [chi_negate,χ,χ,mul_neg,neg_mul]

lemma invZak (x : Signal) (m b : Q) :
    ∑ n, χ b n * zak25 x m n = 5 * x (slot m b) := by
  unfold zak25
  simp_rw [mul_sum]
  rw [sum_comm]
  have h (a : Q) : ∑ n, χ b n * (conj (χ a n) * x (slot m a)) =
      (if a = b then (5 : ℂ) else 0) * x (slot m a) := by
    rw [← orth,sum_mul]
    apply sum_congr rfl
    intro n _
    rw [chi_comm n a,chi_comm n b]
    ring
  simp [h]

lemma inject : Function.Injective zak25 := by
  intro x y h
  funext j
  obtain ⟨⟨m,b⟩,rfl⟩ := slotEquiv.surjective j
  apply mul_left_cancel₀ (show (5 : ℂ) ≠ 0 by norm_num)
  change 5*x (slot m b) = 5*y (slot m b)
  rw [← invZak,← invZak,h]

lemma kernel (a b m k : Q) :
    W ^ (slot a b * slot m k).val = W^(m.val*a.val) * χ b m * χ k a := by
  rw [Fin.val_mul,pow_mod]
  have e : (slot a b).val * (slot m k).val =
      m.val*a.val + 5*b.val*(slot m k).val + 5*k.val*(slot a 0).val := by
    simp [slot]; ring
  rw [e,pow_add,pow_add,slot_modulation,slot_modulation]

lemma F_slot (x : Signal) (m k : Q) :
    F x (slot m k) = (∑ a, χ k a * (W^(m.val*a.val) * zak25 x a (-m))) / 5 := by
  rw [F,← sum_slots]
  congr 1
  apply sum_congr rfl
  intro a _
  simp only [zak25,mul_sum,negχ,starRingEnd_self_apply,kernel]
  apply sum_congr rfl
  intro b _
  ring

lemma ZF (x : Signal) : zak25 (F x) = R (zak25 x) := by
  funext m n
  simp only [zak25,F_slot,R]
  let v : Q → ℂ := fun a => W^(m.val*a.val) * zak25 x a (-m)
  change (∑ b, conj (χ b n) * ((∑ a, χ b a * v a)/5)) = v n
  simp_rw [← mul_div_assoc,mul_sum,div_eq_mul_inv,sum_mul]
  rw [sum_comm]
  have h (a : Q) : ∑ b, conj (χ b n) * (χ b a * v a) * (5 : ℂ)⁻¹ =
      (if n = a then (5 : ℂ) else 0) * v a * (5 : ℂ)⁻¹ := by
    rw [← orth,sum_mul,sum_mul]
    simp [mul_assoc]
  simp [h]
  ring

lemma ZC (x : Signal) : zak25 (C x) = H (zak25 x) := by
  funext m n
  simp [C,zak25,H,negχ]

lemma ZS (v : Grid) (m n : Q) :
    (Real.sqrt 5 : ℂ) * zak25 (S v) m n = v m n := by
  simp only [S,zak25,assemble_slot]
  exact zak_synth_scaled v m n

lemma FS (v : Grid) : F (S v) = S (R v) := by
  apply inject
  rw [ZF]
  funext m n
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (show Real.sqrt 5 ≠ 0 by positivity))
  rw [ZS,R,mul_left_comm,ZS]; rfl

lemma CS (v : Grid) : C (S v) = S (H v) := by
  apply inject
  rw [ZC]
  funext m n
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (show Real.sqrt 5 ≠ 0 by positivity))
  rw [ZS,H,H,← ZS v m (-n),map_mul,Complex.conj_ofReal]

lemma symmGround {l : ℝ} {g : ℕ → ℝ} (hg : Ground A l g)
    {u : Fin 25 → ℝ} (hu : positiveUnit l u) :
    R (candidate g) = candidate g ∧ H (candidate g) = candidate g := by
  obtain ⟨c,hc,hu'⟩ := unique_ray hg hu
  obtain ⟨b,hb,hf⟩ := positive_F hg hu
  have e (m n : Q) : phase (zak25 (liftReal u) m n) = candidate g m n := by
    rw [raw_identity hu',phase_scale hc]; rfl
  have f (m n : Q) : phase (zak25 (F (liftReal u)) m n) = candidate g m n := by
    have q : F (liftReal u) = liftReal (fun j => b * g (site j)) := by
      funext j
      simp [hf,liftReal]
    rw [q,raw_identity (g:=g) (c:=b) (fun j => rfl),phase_scale hb]; rfl
  constructor
  · funext m n
    rw [R,← e n (-m),← f m n,ZF,R]
    simp [phase,norm_pow,W,Complex.norm_exp_ofReal_mul_I,mul_div_assoc]
  · funext m n
    have q : C (liftReal u) = liftReal u := by funext j; simp [C,liftReal]
    rw [H,← e m (-n),← e m n]
    conv_rhs => rw [← q,ZC,H]
    simp [phase]

lemma diffBound (x : Signal) :
    (∑ i, ‖x i - x (i+1)‖^2) ≤ 4 * mass x := by
  calc
    _ ≤ ∑ i, (2*‖x i‖^2 + 2*‖x (i+1)‖^2) := by
      apply sum_le_sum
      intro i _
      nlinarith [norm_sub_le (x i) (x (i+1)), norm_nonneg (x i - x (i+1)),
        sq_nonneg (‖x i‖ - ‖x (i+1)‖)]
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,
        show (∑ i, ‖x (i+1)‖^2) = mass x from
          Equiv.sum_comp (Equiv.addRight (1:Fin 25)) (fun j => ‖x j‖^2)]
      unfold mass
      ring

lemma upper (x : Signal) : cost x ≤ 8 * mass x := by
  have h := diffBound (F x)
  have e : mass (F x) = mass x := parseval25 x
  rw [e] at h
  unfold cost
  linarith [diffBound x]

def response (v w : Grid) := energy v + energy (w-v) - energy w

lemma scaled (v : Grid) : energy v = 25 * cost (S v) := (scaled_cost _).symm

lemma SD (v w : Grid) : S (w-v) = S w - S v := by
  funext j
  obtain ⟨⟨m,b⟩,rfl⟩ := slotEquiv.surjective j
  change S (w-v) (slot m b) = (S w - S v) (slot m b)
  simp only [S,Pi.sub_apply,assemble_slot,synth]
  exact line_sub (w m) (v m) b

lemma eR (v : Grid) : energy (R v) = energy v := by
  rw [scaled,scaled v,← FS,isometry]

lemma eH (v : Grid) : energy (H v) = energy v := by
  rw [scaled,scaled v,← CS,C_cost]

lemma resp_add (v w y : Grid) :
    response v (w+y-v) = response v w + response v y := by
  have h : ∀ a b : Grid, S (a+b) = S a + S b := by
    intro a b
    have e := SD b (a+b)
    rw [add_sub_cancel_right] at e
    exact (eq_sub_iff_add_eq.mp e).symm
  simp only [response, scaled, SD, h, cost_split, realForm,Pi.sub_apply,Pi.add_apply,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

abbrev Mask := Q → Q → ℤ
def r (s : Mask) : Mask := fun m n => s n (-m)
def c (s : Mask) : Mask := fun m n => -s m (-n)
def seed : Mask := fun m n => if m = 1 ∧ n = 2 then 1 else 0
def pair : Mask := seed + r seed
def quad : Mask := pair + r (r pair)
def full : Mask := quad + c quad
def act (v : Grid) (t : ℝ) (s : Mask) : Grid := fun m n =>
  rotateAt ((s m n : ℝ)*t) (v m n)

lemma rot_mul (t : ℝ) (a b : ℂ) : rotateAt t (a*b) = a * rotateAt t b := by
  apply Complex.ext <;> simp [rotateAt] <;> ring

lemma rot_conj (t : ℝ) (z : ℂ) : rotateAt (-t) (conj z) = conj (rotateAt t z) := by
  apply Complex.ext <;> simp [rotateAt]
  ring

@[simp] lemma rot_zero (z : ℂ) : rotateAt 0 z = z := by
  apply Complex.ext <;> simp [rotateAt]

lemma actR (v : Grid) (t : ℝ) (s : Mask) : act (R v) t (r s) = R (act v t s) := by
  funext m n
  exact rot_mul _ _ _

lemma actH (v : Grid) (t : ℝ) (s : Mask) : act (H v) t (c s) = H (act v t s) := by
  funext m n
  simp only [act,H,c,Int.cast_neg,neg_mul,rot_conj]

lemma start (v : Grid) (t : ℝ) : act v t seed = vary t v := by
  funext m n
  by_cases h : m = 1 ∧ n = 2
  · obtain ⟨rfl,rfl⟩ := h
    simp [act,seed,vary]
  · simp [act,seed,vary,h]

lemma total (v : Grid) (t : ℝ) (f : Grid → ℝ)
    (fr : ∀ w, f (R w) = f w) (fh : ∀ w, f (H w) = f w)
    (fa : ∀ s u : Mask, (∀ i j, s i j = 0 ∨ u i j = 0) →
      f (act v t (s+u)) = f (act v t s) + f (act v t u))
    (hv : R v = v) (hh : H v = v) :
    f (act v t full) = 8 * f (vary t v) := by
  have a (s) : f (act v t (r s)) = f (act v t s) := by
    have h := actR v t s
    rw [hv] at h
    rw [h,fr]
  have b (s) : f (act v t (c s)) = f (act v t s) := by
    have h := actH v t s
    rw [hh] at h
    rw [h,fh]
  rw [full,fa _ _ (by decide), b, quad,fa _ _ (by decide),a,a,
    pair,fa _ _ (by decide),a,start]
  ring

lemma orbitResponse (v : Grid) (t : ℝ) (hv : R v = v) (hh : H v = v) :
    response v (act v t full) = 8 * response v (vary t v) := by
  apply total v t _ _ _ _ hv hh
  · intro w
    have h : R (w-v) = R w - v := by
      rw [show R (w-v) = R w - R v by funext m n; simp [R,mul_sub],hv]
    rw [response,← h,eR,eR,response]
  · intro w
    have h : H (w-v) = H w - v := by
      rw [show H (w-v) = H w - H v by funext m n; simp [H],hh]
    rw [response,← h,eH,eH,response]
  · intro s u h
    have e : act v t (s+u) = act v t s + act v t u - v := by
      funext i j
      rcases h i j with a|a <;> simp [act,a]
    rw [e,resp_add]

lemma dist (v : Grid) (t : ℝ) (unit : ∀ i j, ‖v i j‖ = 1) :
    (1+t^2)*(25 * mass (S (act v t full) - S v)) = 32*t^2 := by
  unfold S
  rw [distance_formula,mul_sum]
  simp_rw [mul_sum]
  have e (m n : Q) :
      (1+t^2)*‖act v t full m n - v m n‖^2 = (full m n : ℝ)^2 * (4*t^2) := by
    have h := rotate_diff ((full m n : ℝ)*t) (v m n)
    rw [unit] at h
    have a : ∀ i j, full i j = 0 ∨ full i j = 1 ∨ full i j = -1 := by decide
    rw [act]
    rcases a m n with k|k|k <;> simp [k] at h ⊢ <;> linarith
  simp_rw [e,← sum_mul]
  have h : (∑ m, ∑ n, (full m n : ℝ)^2) = 8 := by
    exact_mod_cast (show (∑ m, ∑ n, (full m n)^2) = (8 : ℤ) by decide)
  rw [h]
  ring

def realFixed (x : Signal) := C x = x ∧ F x = x ∧ negF x = x

lemma fixedBoth {x : Signal} (hx : C x = x) (hf : F x = x) : realFixed x := by
  have a (j : Fin 25) : conj (W^j.val) = W^(-j).val := by
    apply mul_right_cancel₀ (pow_ne_zero j.val (show W ≠ 0 from Complex.exp_ne_zero _))
    rw [conj_sq,norm_pow,root_unit,← pow_add,← pow_mod,← Fin.val_add,neg_add_cancel]
    simp
  have eq : C (F x) = negF (C x) := by
    funext k
    simp only [C,F,negF,map_div₀,map_ofNat,map_sum,map_mul,a]
  rw [hf,hx] at eq
  exact ⟨hx,hf,eq.symm⟩

lemma singleEnergy (v : Grid) (t : ℝ) (unit : ∀ i j, ‖v i j‖ = 1) :
    (1+t^2)*energy (vary t v - v) = 16*t^2 := by
  have eq : energy (vary t v - v) = 4 * ‖rotateAt t (v 1 2) - v 1 2‖^2 := by
    unfold energy
    simp only [Fin.sum_univ_five]
    simp [vary, root_unit, show (0 : Q) ≠ 1 by decide,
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
    have h (a b : ℂ) : ‖-a + b‖ = ‖a-b‖ := by rw [show -a+b = -(a-b) by ring, norm_neg]
    ring_nf
    rw [h]
    ring
  rw [eq, mul_left_comm,rotate_diff,unit]
  ring

theorem orbit25 :
    ∃ l : ℝ, (∀ x : Signal, l * mass x ≤ objective x) ∧
    (∃ u, positive l u) ∧
    ∀ u, positive l u →
      let p := canonical (liftReal u)
      (∀ m n, ZB (liftReal u) m n ≠ 0) ∧
      (∀ m n, ZB p m n = phase (ZB (liftReal u) m n) / 5) ∧
      realFixed p ∧ feasible p ∧ Basis25 p ∧
      ∀ t : ℝ, 0 < t → t ≤ 1/100 → ∃ w : Signal, realFixed w ∧ feasible w ∧ Basis25 w ∧
        (∀ m n, ZB w m n = rotateAt ((full m n : ℝ)*t) (phase (ZB (liftReal u) m n)) / 5) ∧
        w 0 = p 0 ∧ (1+t^2)*(25 * mass (w-p)) = 32*t^2 ∧
        25 * objective w + t < 25 * objective p := by
  obtain ⟨l,g,hg,sm⟩ := exists_ground A coefficients
  have he (u) : positive l u ↔ positiveUnit l u := by
    simp only [positive,positiveUnit,objective_eq]
  obtain ⟨u0,h0⟩ := unit_exists hg
  refine ⟨l, fun x => by rw [objective_eq]; exact spectral hg x, ⟨u0,(he _).mpr h0⟩,?_⟩
  intro u hu
  obtain ⟨hc,hp,hs⟩ := unique_ray hg ((he _).mp hu)
  let v := candidate g
  obtain ⟨hv,hh⟩ := symmGround hg ((he _).mp hu)
  change R v = v at hv
  change H v = v at hh
  have unit : ∀ m n, ‖v m n‖ = 1 := fun m n =>
    phase_unit _ (allnz (sizes sm) (known verified_roots) m n)
  have ph (m n : Q) : phase (zak25 (liftReal u) m n) = v m n := by
    rw [raw_identity hs,phase_scale hp]; rfl
  have prop : canonical (liftReal u) = S v := by
    simp only [canonical_eq,proposed,ph,S]
  dsimp only
  rw [prop]
  refine ⟨?_,?_,fixedBoth (by rw [CS,hh]) (by rw [FS,hv]), flat _ unit, as_basis _ unit,?_⟩
  · intro m n
    rw [normalized,raw_identity hs]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (allnz (sizes sm) (known verified_roots) m n))
  · intro m n
    rw [S,ZB_synth,normalized,← Complex.ofReal_inv,phase_scale (by positivity),ph]
  intro t ht ht'
  let y := act v t full
  have hy : ∀ m n, ‖y m n‖ = 1 := by
    intro m n
    have e := rotate_sq ((full m n : ℝ)*t) (v m n)
    rw [unit] at e
    change ‖y m n‖^2 = 1^2 at e
    nlinarith [norm_nonneg (y m n)]
  refine ⟨S y, fixedBoth ?_ ?_, flat _ hy, as_basis _ hy, ?_, ?_, dist _ _ unit, ?_⟩
  · have h : c full = full := by funext i j; exact (show ∀ m n, c full m n = full m n by decide) i j
    rw [CS,show H y = y by unfold y; rw [← actH,hh,h]]
  · have h : r full = full := by funext i j; exact (show ∀ m n, r full m n = full m n by decide) i j
    rw [FS,show R y = y by unfold y; rw [← actR,hv,h]]
  · intro m n
    rw [S,ZB_synth,normalized,← Complex.ofReal_inv,phase_scale (by positivity),ph]
    rfl
  · have eq : y 0 = v 0 := by
      funext n
      simp [y,act,show ∀ j, full 0 j = 0 by decide]
    change synth y 0 0 = synth v 0 0
    rw [synth,eq]; rfl
  · have d := dist v t unit
    have ub : energy (y-v) ≤ 8 * (25 * mass (S y - S v)) := by
      rw [scaled,SD]
      linarith only [upper (S y - S v)]
    have bd : 25 * mass (S y - S v) ≤ 32*t^2 := by
      change (1+t^2)*(25 * mass (S y - S v)) = 32*t^2 at d
      have h : 0 ≤ mass (S y - S v) := sum_nonneg (fun i _ => sq_nonneg _)
      nlinarith only [d,mul_nonneg (sq_nonneg t) h]
    have pos : 15*t^2 ≤ energy (vary t v - v) := by
      apply le_of_mul_le_mul_left _ (show 0 < 1+t^2 by positivity)
      rw [singleEnergy v t unit]
      have h : 15*(1+t^2) ≤ 16 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t)]
    have p := orbitResponse v t hv hh
    unfold response at p
    have dec : energy (vary t v) + 3*t/10 < energy v := by
      obtain ⟨hj,hp'⟩ := gain (sizes sm) verified_roots
      have hi : 3*(1+t^2)/10 < 4*(J (candidate g) - t*P (candidate g)) := by
        nlinarith [mul_le_mul_of_nonneg_left hp' ht.le,
          mul_le_mul_of_nonneg_left ht' ht.le]
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+t^2 by positivity)
      unfold v
      linarith only [mul_lt_mul_of_pos_left hi ht, vary_gain (candidate g) t]
    rw [objective_eq,objective_eq,← scaled,← scaled]
    change energy v + energy (y-v) - energy y = _ at p
    nlinarith only [dec,p,pos,ub,bd,mul_le_mul_of_nonneg_left ht' ht.le,ht]

end Gabor.Orbit
