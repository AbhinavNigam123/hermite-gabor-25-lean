module
public import Hermite25.Base

@[expose] public section


/-!
Certified real enclosures for the dimension-25 oscillator.
One fourth-order error bound at a small angle is propagated by the
double-angle identity.  Decimal endpoints denote exact rational numbers.
-/
noncomputable section
namespace Gabor
open Real

set_option maxHeartbeats 2000000
private def encl (t l u : ℝ) := l ≤ cos t ∧ cos t ≤ u

private theorem seed {t a b l u : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (hp : 0 ≤ a) (hm : b ≤ 1)
    (hl : l ≤ 1 - b^2 / 2 - b^4 * (5/96))
    (hu : 1 - a^2 / 2 + b^4 * (5/96) ≤ u) : encl t l u := by
  have ht := hp.trans ha
  have h := Real.cos_bound (show |t| ≤ 1 by rw [abs_of_nonneg ht]; exact hb.trans hm)
  rw [abs_of_nonneg ht, abs_le] at h
  have low := pow_le_pow_left₀ hp ha 2
  have high := pow_le_pow_left₀ ht hb 2
  have err := pow_le_pow_left₀ ht hb 4
  unfold encl
  constructor <;> linarith only [h, hl, hu, low, high, err]

private theorem twice {x y a b l u : ℝ} (h : encl x a b)
    (eq : y = 2*x ∨ y = 2*π - 2*x)
    (r : (0 ≤ a ∧ l ≤ 2*a^2 - 1 ∧ 2*b^2 - 1 ≤ u) ∨
         (b ≤ 0 ∧ l ≤ 2*b^2 - 1 ∧ 2*a^2 - 1 ≤ u)) : encl y l u := by
  have e : cos y = 2 * cos x ^ 2 - 1 := by
    rcases eq with e|e
    · rw [e, cos_two_mul]
    · rw [e, cos_two_pi_sub, cos_two_mul]
  unfold encl
  rw [e]
  rcases r with ⟨p,q,r⟩ | ⟨p,q,r⟩
  · have lo := pow_le_pow_left₀ p h.1 2
    have hi := pow_le_pow_left₀ (p.trans h.1) h.2 2
    constructor <;> linarith only [lo, hi, q, r]
  · have lo := pow_le_pow_left₀ (neg_nonneg.mpr p) (neg_le_neg h.2) 2
    have hi := pow_le_pow_left₀ (neg_nonneg.mpr (h.2.trans p)) (neg_le_neg h.1) 2
    constructor <;> linarith only [lo, hi, q, r]

private theorem sinOfEncl {x a b l u : ℝ} (h : encl x a b)
    (hx : 0 < x ∧ x < π) (hl : 0 ≤ l)
    (r : (0 ≤ a ∧ l^2 + b^2 ≤ 1 ∧ 1 ≤ u^2 + a^2) ∨
         (b ≤ 0 ∧ l^2 + a^2 ≤ 1 ∧ 1 ≤ u^2 + b^2)) (hu : 0 ≤ u) :
    l ≤ sin x ∧ sin x ≤ u := by
  have s := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have q : l^2 ≤ sin x ^ 2 ∧ sin x ^ 2 ≤ u^2 := by
    rcases r with ⟨p,q,r⟩ | ⟨p,q,r⟩
    · have lo := pow_le_pow_left₀ p h.1 2
      have hi := pow_le_pow_left₀ (p.trans h.1) h.2 2
      constructor <;> linarith only [lo, hi, q, r, sin_sq_add_cos_sq x]
    · have lo := pow_le_pow_left₀ (neg_nonneg.mpr p) (neg_le_neg h.2) 2
      have hi := pow_le_pow_left₀ (neg_nonneg.mpr (h.2.trans p)) (neg_le_neg h.1) 2
      constructor <;> linarith only [lo, hi, q, r, sin_sq_add_cos_sq x]
  constructor
  · by_contra! c
    have := mul_pos (sub_pos.mpr c) (add_pos_of_nonneg_of_pos hl s)
    linarith only [this, q]
  · by_contra! c
    have := mul_pos (sub_pos.mpr c) (add_pos_of_nonneg_of_pos hu s)
    linarith only [this, q]

private theorem wp (j : ℕ) : (W^j).re = cos (j*θ) ∧ (W^j).im = sin (j*θ) := by
  unfold W
  rw [← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

private theorem c1_16 : encl (1 * θ / 65536) 0.999999999992646571694981695339240502 0.999999999992646571695004225717552685 := by
  apply seed (a := 0.0000038349519697141030742919921875) (b := 0.000003834951969714103074304199218751)
  · unfold θ; linarith only [pi_gt_d20]
  · unfold θ; linarith only [pi_lt_d20]
  all_goals norm_num

private theorem c1_15 : encl (1 * θ / 32768) 0.999999999970586286780034927172636096 0.999999999970586286780125048685884167 := by
  exact twice c1_16 (by left; ring) (by left; norm_num)

private theorem c1_14 : encl (1 * θ / 16384) 0.99999999988234514712187004174131708 0.999999999882345147122230527794298761 := by
  exact twice c1_15 (by left; ring) (by left; norm_num)

private theorem c1_13 : encl (1 * θ / 8192) 0.99999999952938058851516549577681713 0.999999999529380588516607439988574203 := by
  exact twice c1_14 (by left; ring) (by left; norm_num)

private theorem c1_12 : encl (1 * θ / 4096) 0.999999998117522354503627244039932477 0.999999998117522354509395020884246342 := by
  exact twice c1_13 (by left; ring) (by left; norm_num)

private theorem c1_11 : encl (1 * θ / 2048) 0.999999992470089425101953147746864425 0.999999992470089425125024255080689042 := by
  exact twice c1_12 (by left; ring) (by left; norm_num)

private theorem c1_10 : encl (1 * θ / 1024) 0.999999969880357813806919122910326608 0.999999969880357813899203551550731577 := by
  exact twice c1_11 (by left; ring) (by left; norm_num)

private theorem c1_9 : encl (1 * θ / 512) 0.999999879521433069613367340245131347 0.999999879521433069982505043688455344 := by
  exact twice c1_10 (by left; ring) (by left; norm_num)

private theorem c1_8 : encl (1 * θ / 256) 0.99999951808576130862364856028357029 0.999999518085761310100199196164140236 := by
  exact twice c1_9 (by left; ring) (by left; norm_num)

private theorem c1_7 : encl (1 * θ / 128) 0.999998072343509717161501218853538327 0.999998072343509723067700916092715797 := by
  exact twice c1_8 (by left; ring) (by left; norm_num)

private theorem c1_6 : encl (1 * θ / 64) 0.999992289381470587735063977485502639 0.999992289381470611359817225945495431 := by
  exact twice c1_7 (by left; ring) (by left; norm_num)

private theorem c1_5 : encl (1 * θ / 32) 0.99996915764478962715248742824255928 0.999969157644789721650771776241930092 := by
  exact twice c1_6 (by left; ring) (by left; norm_num)

private theorem c1_4 : encl (1 * θ / 16) 0.999876632481660258455575982858127484 0.99987663248166063643705517624510134 := by
  exact twice c1_5 (by left; ring) (by left; norm_num)

private theorem c1_3 : encl (1 * θ / 8) 0.99950656036573019643523655059208148 0.999506560365731708174630775874371427 := by
  exact twice c1_4 (by left; ring) (by left; norm_num)

private theorem c1_2 : encl (1 * θ / 4) 0.998026728428266122375947343043342721 0.998026728428272166349715708985962485 := by
  exact twice c1_3 (by left; ring) (by left; norm_num)

private theorem c1_1 : encl (1 * θ / 2) 0.992114701314456115679280993861223403 0.992114701314480243868747988017598477 := by
  exact twice c1_2 (by left; ring) (by left; norm_num)

private theorem c1 : encl (1 * θ) 0.968583161128544942936850397854644668 0.968583161128640694662795621073219597 := by
  exact twice c1_1 (by left; ring) (by left; norm_num)

private theorem c2 : encl (2 * θ) 0.876306680043529710674404331661913654 0.876306680043900684712002503670882227 := by
  exact twice c1 (by left; ring) (by left; norm_num)

private theorem c4 : encl (4 * θ) 0.535826794977826304973580954847876447 0.535826794979126653082661220810439769 := by
  exact twice c2 (by left; ring) (by left; norm_num)

private theorem c8 : encl (8 * θ) (-0.425779291567580989756270883661041322) (-0.425779291564793944317691678706355871) := by
  exact twice c4 (by left; ring) (by left; norm_num)

private theorem c9 : encl (9 * θ) (-0.637423989749164376671294634059360384) (-0.637423989744417711741690521538017218) := by
  exact twice c8 (by right; unfold θ; ring) (by right; norm_num)

private theorem c7 : encl (7 * θ) (-0.187381314596616927689122501521517315) (-0.187381314584514375299444803707770109) := by
  exact twice c9 (by right; unfold θ; ring) (by right; norm_num)

private theorem c11 : encl (11 * θ) (-0.929776485889158520534689446979663441) (-0.929776485880087351827973451821309089) := by
  exact twice c7 (by right; unfold θ; ring) (by right; norm_num)

private theorem c3 : encl (3 * θ) 0.728968627391048549451393416526084702 0.728968627424785186903381247596256873 := by
  exact twice c11 (by right; unfold θ; ring) (by right; norm_num)

private theorem c6 : encl (6 * θ) 0.062790519440778755041533384383514064 0.062790519539150556228469748896242771 := by
  exact twice c3 (by left; ring) (by left; norm_num)

private theorem c12 : encl (12 * θ) (-0.992114701336714370438501187163002444) (-0.992114701312007104439736163001084316) := by
  exact twice c6 (by left; ring) (by left; norm_num)

private theorem c5_16 : encl (5 * θ / 65536) 0.999999999816164292367783270001402742 0.999999999816164292381864756418426908 := by
  apply seed (a := 0.0000191747598485705153714599609375) (b := 0.000019174759848570515371520996093751)
  · unfold θ; linarith only [pi_gt_d20]
  · unfold θ; linarith only [pi_lt_d20]
  all_goals norm_num

private theorem c5_15 : encl (5 * θ / 32768) 0.999999999264657169538724214806886704 0.999999999264657169595050160464628649 := by
  exact twice c5_16 (by left; ring) (by left; norm_num)

private theorem c5_14 : encl (5 * θ / 16384) 0.999999997058628679236355015849147981 0.999999997058628679461658798314440241 := by
  exact twice c5_15 (by left; ring) (by left; norm_num)

private theorem c5_13 : encl (5 * θ / 8192) 0.999999988234514734248750556618330545 0.999999988234514735149965683828691249 := by
  exact twice c5_14 (by left; ring) (by left; norm_num)

private theorem c5_12 : encl (5 * θ / 4096) 0.999999952938059213848289303692819656 0.999999952938059217453149770121329273 := by
  exact twice c5_13 (by left; ring) (by left; norm_num)

private theorem c5_11 : encl (5 * θ / 2048) 0.99999981175224128504569833327107344 0.999999811752241299465139520378192682 := by
  exact twice c5_12 (by left; ring) (by left; norm_num)

private theorem c5_10 : encl (5 * θ / 1024) 0.999999247009036014620115740390760948 0.999999247009036072297869631109296753 := by
  exact twice c5_11 (by left; ring) (by left; norm_num)

private theorem c5_9 : encl (5 * θ / 512) 0.999996988037278049264150224894863625 0.999996988037278279974992064459002765 := by
  exact twice c5_10 (by left; ring) (by left; norm_num)

private theorem c5_8 : encl (5 * θ / 256) 0.999987952167256035933442671011425788 0.999987952167256958774030459447406247 := by
  exact twice c5_9 (by left; ring) (by left; norm_num)

private theorem c5_7 : encl (5 * θ / 128) 0.999951808959324691386836142688839901 0.999951808959328382704714380230398748 := by
  exact twice c5_8 (by left; ring) (by left; norm_num)

private theorem c5_6 : encl (5 * θ / 64) 0.999807240482051568285843040134702576 0.999807240482066332845802190265632613 := by
  exact twice c5_7 (by left; ring) (by left; norm_num)

private theorem c5_5 : encl (5 * θ / 32) 0.999229036240669792566908473094826433 0.999229036240728839422707232268547526 := by
  exact twice c5_6 (by left; ring) (by left; norm_num)

private theorem c5_4 : encl (5 * θ / 16) 0.996917333732915571399651574391498918 0.996917333733151576730902925099322478 := by
  exact twice c5_5 (by left; ring) (by left; norm_num)

private theorem c5_3 : encl (5 * θ / 8) 0.987688340594290726089977368286652326 0.987688340595231837312288880013679379 := by
  exact twice c5_4 (by left; ring) (by left; norm_num)

private theorem c5_2 : encl (5 * θ / 4) 0.951056516291807283623180684315554134 0.951056516295525381949100542305006926 := by
  exact twice c5_3 (by left; ring) (by left; norm_num)

private theorem c5_1 : encl (5 * θ / 2) 0.809016994362217386194647295405665865 0.809016994376361872758993907145565507 := by
  exact twice c5_2 (by left; ring) (by left; norm_num)

private theorem c5 : encl (5 * θ) 0.309016994333752156077325485000651764 0.309016994379524676106063467426196348 := by
  exact twice c5_1 (by left; ring) (by left; norm_num)

private theorem c10 : encl (10 * θ) (-0.809016994425867575729083184889499155) (-0.809016994369289629475444608944134786) := by
  exact twice c5 (by left; ring) (by left; norm_num)

private theorem fromEncl {n : ℕ} {a b l u : ℝ} (e : encl (n*θ) a b)
    (r : l ≤ 100000*(4-2*b) ∧ 100000*(4-2*a) ≤ u) :
    l ≤ 100000 * A n ∧ 100000 * A n ≤ u := by
  unfold A
  constructor <;> linarith only [e.1,e.2,r]

theorem coefficients : Coeff A := by
  unfold Coeff
  exact ⟨
    fromEncl (n := 1) (show encl ((1:ℕ)*θ) 0.968583161128544942936850397854644668 0.968583161128640694662795621073219597 by simpa using c1) (by norm_num),
    fromEncl (n := 2) (show encl ((2:ℕ)*θ) 0.876306680043529710674404331661913654 0.876306680043900684712002503670882227 by simpa using c2) (by norm_num),
    fromEncl (n := 3) (show encl ((3:ℕ)*θ) 0.728968627391048549451393416526084702 0.728968627424785186903381247596256873 by simpa using c3) (by norm_num),
    fromEncl (n := 4) (show encl ((4:ℕ)*θ) 0.535826794977826304973580954847876447 0.535826794979126653082661220810439769 by simpa using c4) (by norm_num),
    fromEncl (n := 5) (show encl ((5:ℕ)*θ) 0.309016994333752156077325485000651764 0.309016994379524676106063467426196348 by simpa using c5) (by norm_num),
    fromEncl (n := 6) (show encl ((6:ℕ)*θ) 0.062790519440778755041533384383514064 0.062790519539150556228469748896242771 by simpa using c6) (by norm_num),
    fromEncl (n := 7) (show encl ((7:ℕ)*θ) (-0.187381314596616927689122501521517315) (-0.187381314584514375299444803707770109) by simpa using c7) (by norm_num),
    fromEncl (n := 8) (show encl ((8:ℕ)*θ) (-0.425779291567580989756270883661041322) (-0.425779291564793944317691678706355871) by simpa using c8) (by norm_num),
    fromEncl (n := 9) (show encl ((9:ℕ)*θ) (-0.637423989749164376671294634059360384) (-0.637423989744417711741690521538017218) by simpa using c9) (by norm_num),
    fromEncl (n := 10) (show encl ((10:ℕ)*θ) (-0.809016994425867575729083184889499155) (-0.809016994369289629475444608944134786) by simpa using c10) (by norm_num),
    fromEncl (n := 11) (show encl ((11:ℕ)*θ) (-0.929776485889158520534689446979663441) (-0.929776485880087351827973451821309089) by simpa using c11) (by norm_num),
    fromEncl (n := 12) (show encl ((12:ℕ)*θ) (-0.992114701336714370438501187163002444) (-0.992114701312007104439736163001084316) by simpa using c12) (by norm_num)⟩

private theorem sc (n : ℕ) {a b l u p q : ℝ} (h : encl (n*θ) a b)
    (hx : 0 < (n:ℝ)*θ ∧ (n:ℝ)*θ < π) (hp : 0 ≤ p)
    (r : (0 ≤ a ∧ (p/100000)^2 + b^2 ≤ 1 ∧ 1 ≤ (q/100000)^2 + a^2) ∨
         (b ≤ 0 ∧ (p/100000)^2 + a^2 ≤ 1 ∧ 1 ≤ (q/100000)^2 + b^2)) (hq : 0 ≤ q)
    (rc : l ≤ 100000*a ∧ 100000*b ≤ u) :
    (l ≤ 100000*(W^n).re ∧ 100000*(W^n).re ≤ u) ∧
    (p ≤ 100000*(W^n).im ∧ 100000*(W^n).im ≤ q) := by
  rw [(wp n).1, (wp n).2]
  have si := sinOfEncl h hx (div_nonneg hp (by norm_num)) r (div_nonneg hq (by norm_num))
  constructor
  · constructor <;> linarith only [rc,h.1,h.2]
  · constructor <;> linarith only [si]

theorem trig :
    (96857 ≤ 100000*W.re ∧ 100000*W.re ≤ 96859) ∧
    (24868 ≤ 100000*W.im ∧ 100000*W.im ≤ 24870) ∧
    (30901 ≤ 100000*Z.re ∧ 100000*Z.re ≤ 30902) ∧
    (95105 ≤ 100000*Z.im ∧ 100000*Z.im ≤ 95106) ∧
    (-80902 ≤ 100000*(Z^2).re ∧ 100000*(Z^2).re ≤ -80901) ∧
    (58778 ≤ 100000*(Z^2).im ∧ 100000*(Z^2).im ≤ 58779) := by
  have x := sc 1 (l := 96857) (u := 96859) (p := 24868) (q := 24870)
    (show encl ((1:ℕ)*θ) 0.968583161128544942936850397854644668 0.968583161128640694662795621073219597 by simpa using c1)
    (by norm_num; unfold θ; constructor <;> linarith only [pi_pos])
    (by norm_num) (by left; norm_num) (by norm_num) (by norm_num)
  have y := sc 5 (l := 30901) (u := 30902) (p := 95105) (q := 95106)
    (show encl ((5:ℕ)*θ) 0.309016994333752156077325485000651764 0.309016994379524676106063467426196348 by simpa using c5)
    (by norm_num; unfold θ; constructor <;> linarith only [pi_pos])
    (by norm_num) (by left; norm_num) (by norm_num) (by norm_num)
  have z := sc 10 (l := -80902) (u := -80901) (p := 58778) (q := 58779)
    (show encl ((10:ℕ)*θ) (-0.809016994425867575729083184889499155) (-0.809016994369289629475444608944134786) by simpa using c10)
    (by norm_num; unfold θ; constructor <;> linarith only [pi_pos])
    (by norm_num) (by right; norm_num) (by norm_num) (by norm_num)
  rw [pow_one] at x
  unfold Z
  rw [← pow_mul]
  exact ⟨x.1,x.2,y.1,y.2,z⟩

end Gabor
