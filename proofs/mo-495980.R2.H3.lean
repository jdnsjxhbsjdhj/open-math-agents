import OMAReductions.R_mo_495980_R2

-- Credit: @longvvy
open Filter OMA.S_mo_495980
open scoped Topology ComplexConjugate
noncomputable section
namespace Hex
/- On the primary coset, write z for the conjugate Eisenstein integer.
The primitive at zero has kernel exp(-t |z|²)/z, up to the factor 1/(2πi).
The six nearest translations on this coset shift the character argument by
all nonzero residues modulo seven. Thus the sum of three centered second
differences multiplies the series by seven. This gives a uniform summable
majorant before taking the limit, and a seventh-order tail at t = 0. -/
abbrev P := ℤ × ℤ

lemma om : omegaCM = ((-1 : ℂ) + (↑(Real.sqrt 3) : ℂ) * Complex.I) / 2 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / 3 =
      ↑(Real.pi - Real.pi / 3) * Complex.I := by push_cast; ring
  unfold omegaCM
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

lemma om_sq : omegaCM ^ 2 = -1 - omegaCM := by
  have h : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [om]
  linear_combination (Complex.I ^ 2 / 4) * h + (3 / 4 : ℂ) * Complex.I_sq

lemma ow : ‖omegaCM‖ = 1 := by
  rw [omegaCM, Complex.norm_exp]
  simp [div_eq_mul_inv]

lemma valSq (v : P) : ‖valueE v‖ ^ 2 = (normIndex v : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  norm_num [valueE, om, div_eq_mul_inv, normIndex]
  linear_combination (v.2 : ℝ)^2 / 4 * Real.sq_sqrt (show (3:ℝ) ≥ 0 by norm_num)

def pt (a : P) : P := (1+3*a.1,3*a.2)
def z (a : P) := conj (valueE (pt a))
def c (a : P) := cubicChar 7 4 ((pt a).1 + 4*(pt a).2)
def D (t : ℝ) (x : ℂ) := (Real.exp (- (t * ‖x‖^2)) : ℂ) / x
def A (t : ℝ) (a : P) := c a * D t (z a)
def L : ℂ := 2 * Real.pi * Complex.I

lemma zs (a : P) : ‖z a‖^2 =
    (1+3*(a.1:ℝ))^2 - (1+3*(a.1:ℝ))*(3*(a.2:ℝ)) + (3*(a.2:ℝ))^2 := by
  rw [z, Complex.norm_conj, valSq]
  simp [pt, normIndex]

lemma zone (a : P) : 1 ≤ ‖z a‖ := by
  have h : (1:ℝ) ≤ |1+3*(a.1:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |1+3*a.1| by rw [le_abs]; omega)
  have h' : (1:ℝ) ≤ (1+3*(a.1:ℝ))^2 := by
    nlinarith [sq_abs (1+3*(a.1:ℝ))]
  have hn : 0 < (normIndex (pt a) : ℝ) := by
    rw [← valSq, ← Complex.norm_conj, ← z, zs]
    nlinarith [sq_nonneg (1+3*(a.1:ℝ)-6*(a.2:ℝ))]
  have hi : 1 ≤ normIndex (pt a) := Int.add_one_le_of_lt (by exact_mod_cast hn)
  have hs : (1:ℝ) ≤ ‖z a‖ ^ 2 := by
    rw [z, Complex.norm_conj, valSq]; exact_mod_cast hi
  nlinarith [norm_nonneg (z a)]

lemma zn (a : P) : z a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (zone a))

lemma cn (a : P) : ‖c a‖ ≤ 1 := by
  unfold c cubicChar
  dsimp only
  split_ifs <;> simp [norm_pow, ow]

lemma phase (v : P) (hv : v.1%3=1 ∧ v.2%3=0) (y : ℝ) :
    Complex.exp (L*(normIndex v:ℂ)*(((1/3:ℚ):ℂ)+Complex.I*y)) =
    omegaCM * Complex.exp (L*(normIndex v:ℂ)*(((0:ℚ):ℂ)+Complex.I*y)) := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, normIndex v = 1+3*k := by
    unfold normIndex
    refine ⟨(v.1/3)*(2+3*(v.1/3))-v.1*(v.2/3)+3*(v.2/3)^2, ?_⟩
    generalize hx : v.1 / 3 = x
    generalize hy : v.2 / 3 = b
    rw [show v.1 = 1+3*x by omega, show v.2 = 3*b by omega]; ring
  rw [show L*(normIndex v:ℂ)*(((1/3:ℚ):ℂ)+Complex.I*y) =
    (k:ℂ)*(2*Real.pi*Complex.I) + (2*Real.pi*Complex.I/3 +
    L*(normIndex v:ℂ)*(((0:ℚ):ℂ)+Complex.I*y)) by rw [hk]; unfold L; push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add]
  rfl

lemma rotate (y : ℝ) : radial 7 4 (1/3) y = omegaCM * radial 7 4 0 y := by
  unfold radial primitive
  rw [← tsum_mul_left]
  apply tsum_congr
  intro v
  by_cases hv : v.1%3=1 ∧ v.2%3=0
  · have e := phase v hv y; unfold L at e; rw [e]; ring
  · rw [primaryCoefficient, if_neg hv]; simp

lemma rad (y : ℝ) : radial 7 4 0 y = (∑' a, A (2*Real.pi*y) a) / L := by
  have inj : Function.Injective pt := by
    intro a b h
    simp [pt] at h
    exact Prod.ext (by omega) (by omega)
  unfold radial primitive
  rw [← inj.tsum_eq, ← tsum_div_const]
  · apply tsum_congr
    intro a
    have hv : (pt a).1%3=1 ∧ (pt a).2%3=0 := by unfold pt; dsimp; omega
    rw [primaryCoefficient, if_pos hv]
    have h : (normIndex (pt a) : ℂ) = valueE (pt a) * z a := by
      rw [z, Complex.mul_conj, Complex.normSq_eq_norm_sq, valSq]; simp
    have he : Complex.exp (L*(normIndex (pt a):ℂ)*(((0:ℚ):ℂ)+Complex.I*y)) =
        (Real.exp (-(2*Real.pi*y*‖z a‖^2)) : ℂ) := by
      rw [Complex.ofReal_exp, show ‖z a‖^2 = (normIndex (pt a):ℝ) by
        rw [z, Complex.norm_conj, valSq]]
      congr 1
      unfold L
      push_cast
      linear_combination (2*(Real.pi:ℂ)*normIndex (pt a)*y) * Complex.I_sq
    have hx : valueE (pt a) ≠ 0 := fun e => zn a (by simp [z,e])
    change valueE (pt a) * c a * _ / (L * _) = _
    unfold L at he
    rw [he, h, A, D]
    have hz := zn a
    field_simp
  · intro v hv
    by_cases h : v.1%3=1 ∧ v.2%3=0
    · exact ⟨(v.1/3,v.2/3), Prod.ext (by simp [pt]; omega) (by simp [pt]; omega)⟩
    · exact False.elim (hv (by simp only [primaryCoefficient, if_neg h, zero_mul, zero_div]))

def B (n : ℕ) : Finset P := (Finset.Icc (-(n:ℤ)) n) ×ˢ (Finset.Icc (-(n:ℤ)) n)
lemma memB (n : ℕ) (a : P) : a ∈ B n ↔
    (-(n:ℤ) ≤ a.1 ∧ a.1 ≤ n) ∧ (-(n:ℤ) ≤ a.2 ∧ a.2 ≤ n) := by simp [B]

lemma monoB : Monotone B := by
  intro n m h a ha
  rw [memB] at ha ⊢
  omega

lemma tendB : Tendsto B atTop atTop := by
  apply tendsto_atTop_finset_of_monotone monoB
  intro a
  exact ⟨a.1.natAbs+a.2.natAbs, by rw [memB]; omega⟩

lemma cardB (n : ℕ) : (B (n+1) \ B n).card = 8*(n+1) := by
  rw [Finset.card_sdiff_of_subset (monoB (Nat.le_succ _))]
  have e (k : ℕ) : (B k).card = (2*k+1)^2 := by
    rw [B, Finset.card_product, Int.card_Icc, show ((k:ℤ)+1 - -k).toNat = 2*k+1 by omega, sq]
  rw [e,e,Nat.sub_eq_of_eq_add (by ring : (2*(n+1)+1)^2 = 8*(n+1)+(2*n+1)^2)]

lemma far {a : P} {n : ℕ} (hn : 6 ≤ n) (ha : a ∉ B n) :
    12/5*((n:ℝ)+1) ≤ ‖z a‖ := by
  have hk : (7:ℝ) ≤ n+1 := by exact_mod_cast (show 7 ≤ n+1 by omega)
  rw [memB] at ha
  have h : 14/5*((n:ℝ)+1) ≤ |1+3*(a.1:ℝ)| ∨
      14/5*((n:ℝ)+1) ≤ |3*(a.2:ℝ)| := by
    have hh : (3:ℝ)*(n+1)-1 ≤ |1+3*(a.1:ℝ)| ∨ (3:ℝ)*(n+1) ≤ |3*(a.2:ℝ)| := by
      exact_mod_cast (show (3:ℤ)*(n+1)-1 ≤ |1+3*a.1| ∨ (3:ℤ)*(n+1) ≤ |3*a.2| by
        rw [le_abs, le_abs]; omega)
    rcases hh with hh|hh
    · left; linarith
    · right; linarith
  have e := zs a
  rcases h with h|h
  · have q := pow_le_pow_left₀ (by positivity) h 2
    rw [sq_abs] at q
    nlinarith [sq_nonneg (1+3*(a.1:ℝ)-6*(a.2:ℝ)), norm_nonneg (z a)]
  · have q := pow_le_pow_left₀ (by positivity) h 2
    rw [sq_abs] at q
    nlinarith [sq_nonneg (2*(1+3*(a.1:ℝ))-3*(a.2:ℝ)), norm_nonneg (z a)]

lemma shells (f : P → ℝ) (hf : ∀ a, 0 ≤ f a) (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ (n : ℕ), 6 ≤ n → ∀ a ∉ B n, f a ≤ K / ((n:ℝ)+1)^3) :
    Summable f ∧ ∑' a, f a ≤ (∑ a ∈ B 6, f a) + 8*K/6 := by
  let C := (∑ a ∈ B 6, f a) + 8*K/6
  have aux (n : ℕ) (hn : 6 ≤ n) : ∑ a ∈ B n, f a ≤ C - 8*K/n := by
    induction n, hn using Nat.le_induction with
    | base => unfold C; norm_num
    | succ n hn ih =>
      have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hs : ∑ a ∈ B (n+1) \ B n, f a ≤ 8*((n:ℝ)+1) * (K / ((n:ℝ)+1)^3) := by
        refine (Finset.sum_le_sum (g := fun _ => K / ((n:ℝ)+1)^3)
          (fun a ha => h n hn a (Finset.mem_sdiff.mp ha).2)).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, cardB]; push_cast; rfl
      rw [← Finset.sum_sdiff (monoB (Nat.le_succ n))]
      push_cast
      have q : 8*((n:ℝ)+1)*(K / ((n:ℝ)+1)^3) ≤ 8*K/n - 8*K/((n:ℝ)+1) := by
        field_simp
        nlinarith
      linarith
  have b (s : Finset P) : ∑ a ∈ s, f a ≤ C := by
    obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop 6).and (tendB.eventually (eventually_ge_atTop s))).exists
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => hf a)).trans
      ((aux n hn).trans (sub_le_self _ (by positivity)))
  have sm := summable_of_sum_le (show 0 ≤ f from hf) b
  exact ⟨sm, le_of_tendsto sm.hasSum (Eventually.of_forall b)⟩

lemma major : Summable (fun a => 1 / ‖z a‖^3) := by
  refine (shells _ (fun _ => by positivity) 1 zero_le_one ?_).1
  intro n hn a ha
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith [far hn ha]) 3)

def E (t : ℝ) (x : ℂ) := Real.exp (-(t*‖x‖^2))

lemma e1 (t : ℝ) (_ht : 0 ≤ t) (x : ℂ) :
    t*‖x‖^2 * E t x ≤ 1 := by
  unfold E
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (t*‖x‖^2)]

lemma smD (t : ℝ) (ht : 0 < t) : Summable (fun a => D t (z a)) := by
  apply (major.mul_left (1/t)).of_norm_bounded
  intro a
  rw [D, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hn := norm_pos_iff.mpr (zn a)
  field_simp
  convert e1 t ht.le (z a) using 1; unfold E; ring

lemma swapE (a b : ℝ) : (1+(a-b))*Real.exp (-a) ≤ Real.exp (-b) := by
  rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub, show -b - -a = a-b by ring, add_comm]
  exact Real.add_one_le_exp _

-- Bounds for the exponential increment and its linearization error.
lemma diffE {r t a b : ℝ} (hr : 6 ≤ r) (ht : 0 ≤ t)
    (ha : t*r^2 ≤ 4*a) (hb : t*r^2 ≤ 4*b) (hd : |a-b| ≤ 8*t*r) :
    |Real.exp (-b)-Real.exp (-a)| *r ≤ 32 ∧
    |Real.exp (-b)-Real.exp (-a) - (a-b)*Real.exp (-a)| *r^2 ≤ 2048 := by
  have hp : 0 ≤ r := by linarith
  have bound (u : ℝ) (hu : t*r^2 ≤ 4*u) :
      |a-b| *r*Real.exp (-u) ≤ 32 ∧ (|a-b| *r)^2*Real.exp (-u) ≤ 2048 := by
    have hx : 0 ≤ u := by linarith [show 0 ≤ t*r^2 by positivity]
    have h : |a-b| *r ≤ 32*u := by linarith [mul_le_mul_of_nonneg_right hd hp]
    rw [Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
    constructor
    · linarith [Real.add_one_le_exp u]
    · have e := Real.pow_div_factorial_le_exp u hx 2
      norm_num at e
      linarith [pow_le_pow_left₀ (by positivity) h 2]
  obtain ⟨la,qa⟩ := bound a ha
  obtain ⟨lb,qb⟩ := bound b hb
  have e := swapE a b
  have f := swapE b a
  have m : |Real.exp (-b)-Real.exp (-a)| ≤ |a-b| *Real.exp (-a) ∨
      |Real.exp (-b)-Real.exp (-a)| ≤ |a-b| *Real.exp (-b) := by
    rcases le_total (Real.exp (-b)) (Real.exp (-a)) with h|h
    · left; rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [mul_le_mul_of_nonneg_right (neg_le_abs (a-b)) (Real.exp_pos (-a)).le]
    · right; rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [mul_le_mul_of_nonneg_right (le_abs_self (a-b)) (Real.exp_pos (-b)).le]
  constructor
  · rcases m with h|h <;> linarith [mul_le_mul_of_nonneg_right h hp]
  · rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp (-b)-Real.exp (-a) - (a-b)*Real.exp (-a))]
    have q : Real.exp (-b)-Real.exp (-a) - (a-b)*Real.exp (-a) ≤
        |a-b| * |Real.exp (-b)-Real.exp (-a)| := by
      rw [← abs_mul]
      linarith [le_abs_self ((a-b)*(Real.exp (-b)-Real.exp (-a)))]
    refine (mul_le_mul_of_nonneg_right q (sq_nonneg r)).trans ?_
    rcases m with h|h <;>
      linarith only [qa,qb,mul_le_mul_of_nonneg_right h (show 0 ≤ |a-b| *r^2 by positivity)]

lemma shiftE {t : ℝ} (ht : 0 ≤ t) (x h : ℂ) (hr : 6 ≤ ‖x‖) (hh : ‖h‖ = 3) :
    |E t (x+h) - E t x| *‖x‖ ≤ 32 ∧
    |E t (x+h) - E t x - (t*‖x‖^2-t*‖x+h‖^2)*E t x| *‖x‖^2 ≤ 2048 := by
  have s : ‖x+h‖ ≤ ‖x‖+3 := by linarith [norm_add_le x h]
  have l : ‖x‖-3 ≤ ‖x+h‖ := by
    have q := norm_sub_norm_le x (-h)
    rw [sub_neg_eq_add, norm_neg, hh] at q
    exact q
  apply diffE hr ht (by linarith [show 0 ≤ t*‖x‖^2 by positivity])
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ ht
    nlinarith [norm_nonneg (x+h)]
  · rw [← mul_sub, abs_mul, abs_of_nonneg ht, mul_comm 8, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg (x+h)]

def pairD (t : ℝ) (x h : ℂ) := 2*D t x - D t (x+h) - D t (x-h)
lemma xD (t : ℝ) {x : ℂ} (hx : x ≠ 0) : x * D t x = E t x := by
  unfold D E; field_simp

lemma shiftD {t : ℝ} (ht : 0 ≤ t) (x h : ℂ) (hr : 6 ≤ ‖x‖) (hh : ‖h‖ = 3) :
    ‖D t (x+h) - D t x‖ * ‖x‖^2 ≤ 70 := by
  have l : ‖x‖-3 ≤ ‖x+h‖ := by
    have q := norm_sub_norm_le x (-h)
    rw [sub_neg_eq_add, norm_neg, hh] at q
    exact q
  have hx := norm_pos_iff.mp (show 0 < ‖x‖ by linarith)
  have hy := norm_pos_iff.mp (show 0 < ‖x+h‖ by linarith)
  have eq : (x+h)*(D t (x+h)-D t x) =
      ↑(E t (x+h)-E t x) - h * D t x := by
    push_cast; rw [← xD t hy, ← xD t hx]; ring
  have q := norm_sub_le (↑(E t (x+h)-E t x) : ℂ) (h * D t x)
  rw [← eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, hh] at q
  have v : ‖D t x‖*‖x‖ ≤ 1 := by
    rw [mul_comm, ← norm_mul, xD t hx, Complex.norm_real, Real.norm_eq_abs,
        E, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  have q' := mul_le_mul_of_nonneg_right q (norm_nonneg x)
  linarith only [q',v,(shiftE ht x h hr hh).1, mul_le_mul_of_nonneg_right
    (show ‖x‖ ≤ 2*‖x+h‖ by linarith)
    (show 0 ≤ ‖D t (x+h)-D t x‖*‖x‖ by positivity)]

lemma pairBound {t : ℝ} (ht : 0 ≤ t) (x h : ℂ) (hr : 6 ≤ ‖x‖) (hh : ‖h‖ = 3) :
    ‖pairD t x h‖ * ‖x‖^3 ≤ 5000 := by
  have hx := norm_pos_iff.mp (show 0 < ‖x‖ by linarith)
  have hy : x+h ≠ 0 := by
    intro e
    have l := norm_sub_norm_le x (-h)
    rw [sub_neg_eq_add, e, norm_zero, norm_neg, hh] at l; linarith
  have hw : x-h ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e,hh] at hr; norm_num at hr)
  have hm : ‖-h‖ = 3 := by simp [hh]
  have a := (shiftE ht x h hr hh).2
  have b := (shiftE ht x (-h) hr hm).2
  rw [← sub_eq_add_neg] at b
  have p : ‖x+h‖^2 + ‖x-h‖^2 = 2*‖x‖^2 + 18 := by
    rw [parallelogram_law_with_norm ℂ, hh]; ring
  have v : |2*E t x - E t (x+h) - E t (x-h)| * ‖x‖^2 ≤ 4114 := by
    have conv (u : ℝ) : |u| * ‖x‖^2 = |u * ‖x‖^2| := by rw [abs_mul,abs_of_nonneg (sq_nonneg ‖x‖)]
    rw [conv, abs_le] at a b ⊢
    have u := e1 t ht x
    have j : 0 ≤ t*‖x‖^2*E t x := by unfold E; positivity
    constructor <;> linarith only [a,b,u,j,congrArg (fun k => k * t * E t x * ‖x‖^2) p]
  have eq : x * pairD t x h = (↑(2*E t x - E t (x+h) - E t (x-h)) : ℂ) +
      h * ((D t (x+h) - D t x) - (D t (x-h) - D t x)) := by
    push_cast; rw [← xD t hx, ← xD t hy, ← xD t hw, pairD]; ring
  have m := shiftD ht x (-h) hr hm
  rw [← sub_eq_add_neg] at m
  rw [show ‖pairD t x h‖ * ‖x‖^3 = ‖x*pairD t x h‖*‖x‖^2 by rw [norm_mul]; ring,eq]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (sq_nonneg _)).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, hh]
  linarith only [v, m, shiftD ht x h hr hh, mul_le_mul_of_nonneg_right
    (norm_sub_le (D t (x+h)-D t x) (D t (x-h)-D t x)) (sq_nonneg ‖x‖)]

abbrev i : P := (1,0)
abbrev j : P := (0,1)
abbrev k : P := (1,1)
def H (s : P) := conj (3 * valueE s)
lemma za (a s : P) : z (a+s) = z a + H s := by
  unfold z H pt valueE
  rw [← map_add]; congr 1; simp; ring

lemma zm (a s : P) : z (a-s) = z a - H s := by
  unfold z H pt valueE
  rw [← map_sub]; congr 1; simp; ring

lemma hi : ‖H i‖ = 3 := by simp [H,valueE]
lemma hj : ‖H j‖ = 3 := by simp [H,valueE,ow]
lemma hk : ‖H k‖ = 3 := by
  have h : ‖valueE k‖ ^ 2 = 1 := by rw [valSq]; norm_num [k,normIndex]
  rw [H, Complex.norm_conj, norm_mul, show ‖valueE k‖ = 1 by nlinarith [norm_nonneg (valueE k)]]
  norm_num

def R (t : ℝ) (a : P) := pairD t (z a) (H i) + pairD t (z a) (H j) + pairD t (z a) (H k)
def T (t : ℝ) (a : P) := c a * R t a
lemma basicD {t : ℝ} (ht : 0 ≤ t) (a : P) : ‖D t (z a)‖ ≤ 1 := by
  rw [D,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact div_le_one_of_le₀ ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans
    (zone a)) (norm_nonneg _)

lemma pairAll {t : ℝ} (ht : 0 ≤ t) (a s : P) (hs : ‖H s‖ = 3) :
    ‖pairD t (z a) (H s)‖ * ‖z a‖^3 ≤ 5000 := by
  by_cases h : 6 ≤ ‖z a‖
  · exact pairBound ht _ _ h hs
  have q : ‖pairD t (z a) (H s)‖ ≤ 4 := by
    rw [pairD, ← za, ← zm]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
    rw [norm_mul]; norm_num
    linarith [basicD ht a, basicD ht (a+s), basicD ht (a-s)]
  exact (mul_le_mul q (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge h) 3)
    (by positivity) (by norm_num)).trans (by norm_num)

lemma dom {t : ℝ} (ht : 0 ≤ t) (a : P) : ‖T t a‖ ≤ 15000*(1 / ‖z a‖^3) := by
  rw [T, norm_mul, ← mul_div_assoc, mul_one]
  refine (mul_le_of_le_one_left (norm_nonneg _) (cn a)).trans ?_
  rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr (zn a)) _), R]
  refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) (by positivity : 0 ≤ ‖z a‖^3)).trans ?_
  linarith only [pairAll ht a i hi,pairAll ht a j hj,pairAll ht a k hk]

lemma limT : Tendsto (fun y : ℝ => ∑' a, T (2*Real.pi*y) a)
    (𝓝[>] 0) (𝓝 (∑' a, T 0 a)) := by
  apply tendsto_tsum_of_dominated_convergence (major.mul_left 15000)
  · intro a
    have h : Continuous (fun y : ℝ => T (2*Real.pi*y) a) := by
      unfold T R pairD D
      fun_prop (disch := all_goals first | apply zn | rw [← za]; apply zn | rw [← zm]; apply zn)
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have : 0 < y := hy
    exact dom (by positivity)

def arg (a : P) : ℤ := (pt a).1+4*(pt a).2

lemma ce (a : P) : c a = valueE (chiE (arg a)) := by
  change cubicChar 7 4 (arg a) = _
  generalize arg a = b
  have e : b ^ 2 % 7 = (b%7)^2 % 7 := Int.ModEq.pow 2 (show b ≡ b%7 [ZMOD 7] by simp [Int.ModEq])
  unfold cubicChar chiE
  change (if b % 7 = 0 then 0 else if b ^ 2 % 7 = 1 then (1:ℂ)
    else if b ^ 2 % 7 = 4 then omegaCM ^ 2 else omegaCM) = _
  rw [e]
  have lo := Int.emod_nonneg b (by decide : (7:ℤ) ≠ 0)
  have up := Int.emod_lt_of_pos b (by decide : (0:ℤ) < 7)
  generalize b % 7 = r at *
  interval_cases r <;> norm_num [valueE,zeroE,om_sq] <;> ring

lemma orbit (a : P) : c (a-i)+c (a+i)+c (a-j)+c (a+j)+c (a-k)+c (a+k) = -c a := by
  let F := fun s : ℤ => valueE (chiE s)
  have ch (b d : ℤ) (h : b%7 = d%7) : F b = F d := by unfold F chiE; rw [h]
  simp only [ce]
  change F _ + F _ + F _ + F _ + F _ + F _ = -F _
  let r := arg a % 7
  rw [ch (arg (a-i)) (r-3) (by simp [r, arg,pt,i]; omega),
      ch (arg (a+i)) (r+3) (by simp [r,arg,pt,i]; omega),
      ch (arg (a-j)) (r-12) (by simp [r,arg,pt,j]; omega),
      ch (arg (a+j)) (r+12) (by simp [r,arg,pt,j]; omega),
      ch (arg (a-k)) (r-15) (by simp [r,arg,pt,k]; omega),
      ch (arg (a+k)) (r+15) (by simp [r,arg,pt,k]; omega),
      ch (arg a) r (by simp [r])]
  have lo : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have up : r < 7 := Int.emod_lt_of_pos _ (by decide)
  clear_value r
  interval_cases r <;> norm_num [F,chiE,valueE,zeroE] <;> ring

def W (t : ℝ) (s a : P) := c a * D t (z (a+s))
def V (t : ℝ) (s a : P) := c (a-s) * D t (z a)
lemma smV {t : ℝ} (ht : 0 < t) (s : P) : Summable (V t s) := by
  refine (smD t ht).norm.of_norm_bounded ?_
  intro a
  rw [V,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (cn _)

lemma smW {t : ℝ} (ht : 0 < t) (s : P) : Summable (W t s) := by
  have eq : W t s = (V t s) ∘ (Equiv.addRight s) := by funext a; simp [V,W]
  rw [eq]
  exact (smV ht s).comp_injective (Equiv.addRight s).injective

lemma wv (t : ℝ) (s : P) : ∑' a, W t s a = ∑' a, V t s a := by
  simpa [W,V] using (Equiv.addRight s).tsum_eq (V t s)

lemma sumT {t : ℝ} (ht : 0 < t) : ∑' a, T t a = 7 * ∑' a, A t a := by
  have sm : Summable (A t) := by
    convert smV ht 0 using 1; funext a; simp [A,V]
  have eq (a : P) : T t a = 6*A t a - (W t i a+W t (-i) a+W t j a+
      W t (-j) a+W t k a+W t (-k) a) := by
    simp only [T,R,pairD,A,W,← sub_eq_add_neg, za,zm]
    ring
  have eq' (a : P) : V t i a + V t (-i) a + V t j a + V t (-j) a +
      V t k a + V t (-k) a = -A t a := by
    simp only [V,sub_neg_eq_add,← add_mul,orbit,A,neg_mul]
  have w (s : P) : HasSum (W t s) (∑' a, V t s a) := (wv t s) ▸ (smW ht s).hasSum
  have v (s : P) := (smV ht s).hasSum
  have s1 := (((((w i).add (w (-i))).add (w j)).add (w (-j))).add (w k)).add (w (-k))
  have s2 := (((((v i).add (v (-i))).add (v j)).add (v (-j))).add (v k)).add (v (-k))
  have s3 := ((sm.hasSum.mul_left (6:ℂ)).sub s1)
  have q := s2.unique (sm.hasSum.neg.congr_fun (fun a => eq' a))
  rw [q] at s3
  exact (s3.congr_fun (fun a => eq a)).tsum_eq.trans (by ring)

-- The six directions cancel the second and fourth moments.
lemma pairPoly (x h : ℂ) (hx : x ≠ 0) (hp : x+h ≠ 0) (hm : x-h ≠ 0)
    (hs : h^6 = 729) :
    pairD 0 x h * (x*(x^6-729)) = -2*(x^4*h^2 + x^2*h^4 + 729) := by
  simp only [pairD,D, zero_mul,neg_zero,Real.exp_zero,Complex.ofReal_one]
  rw [← hs]
  field_simp
  ring

lemma moments : (H i)^6 = 729 ∧ (H j)^6 = 729 ∧ (H k)^6 = 729 ∧
    (H i)^2+(H j)^2+(H k)^2 = 0 ∧ (H i)^4+(H j)^4+(H k)^4 = 0 := by
  have l : omegaCM ^ 3 = 1 := by linear_combination (omegaCM-1)*om_sq
  have m : 1+omegaCM = -omegaCM^2 := by linear_combination om_sq
  have s : omegaCM ^ 4 = omegaCM := by rw [show 4 = 3+1 by rfl,pow_succ,l,one_mul]
  have t : omegaCM ^ 6 = 1 := by rw [show 6 = 3*2 by rfl,pow_mul,l,one_pow]
  have u : omegaCM ^ 8 = omegaCM^2 := by rw [show 8 = 6+2 by rfl,pow_add,t,one_mul]
  have v : omegaCM ^ 12 = 1 := by rw [show 12 = 6*2 by rfl,pow_mul,t,one_pow]
  let w := conj omegaCM
  have c3 : conj (3:ℂ) = 3 := map_ofNat _ _
  have a : H i = 3 := by simp [H,c3,valueE]
  have b : H j = 3*w := by simp [H,c3,valueE,w]
  have d : H k = -(3*w^2) := by simp [H,c3,valueE,w,m]
  have e : w^2 = -1-w := by simp [w,← map_pow,om_sq]
  have e4 : w^4 = w := by simp [w,← map_pow,s]
  have e6 : w^6 = 1 := by simp [w,← map_pow,t]
  have e8 : w^8 = w^2 := by simp [w,← map_pow,u]
  have e12 : w^12 = 1 := by simp [w,← map_pow,v]
  rw [a,b,d]
  norm_num [mul_pow,← pow_mul,e6,e12,e8,e4]
  rw [e]
  constructor <;> ring

lemma poly (a : P) : R 0 a * (z a*(z a^6-729)) = -4374 := by
  have aux (s : P) (h : H s ^ 6 = 729) :=
    pairPoly (z a) (H s) (zn a) (by rw [← za]; apply zn) (by rw [← zm]; apply zn) h
  obtain ⟨a1,a2,a3,b,d⟩ := moments
  rw [R,add_mul,add_mul,aux _ a1,aux _ a2,aux _ a3]
  linear_combination -2*(z a)^4*b - 2*(z a)^2*d

lemma tailTerm (n : ℕ) (hn : 6 ≤ n) (a : P) (ha : a ∉ B n) :
    ‖T 0 a‖ ≤ (1/200) / ((n:ℝ)+1)^3 := by
  have f := far hn ha
  have h : (7:ℝ) ≤ n+1 := by exact_mod_cast (show 7 ≤ n+1 by omega)
  have g : 4374 ≤ ‖z a*(z a^6-729)‖ * ((1/200) / ((n:ℝ)+1)^3) := by
    rw [norm_mul]
    have q : 99/100*‖z a‖^6 ≤ ‖z a^6-729‖ := by
      have e := norm_sub_norm_le (z a^6) 729
      rw [norm_pow] at e
      norm_num at e
      linarith only [e,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16)
        (show 16 ≤ ‖z a‖ by linarith) 6]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q (norm_nonneg _)) (by norm_num))
    have m := pow_le_pow_left₀ (by positivity) f 7
    have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) h 4)
      (show 0 ≤ ((n:ℝ)+1)^3 by positivity)
    linarith only [m,b,show 0 ≤ ((n:ℝ)+1)^3 by positivity]
  rw [T,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (cn a)).trans ?_
  have e := congrArg norm (poly a)
  rw [norm_mul] at e
  norm_num at e
  rw [← norm_mul (z a)] at e
  have hp : 0 < ‖z a*(z a^6-729)‖ := by
    by_contra! h'
    rw [le_antisymm h' (norm_nonneg _),zero_mul] at g
    norm_num at g
  apply le_of_mul_le_mul_left _ hp
  rwa [mul_comm _ ‖R 0 a‖, e]

def U := (∑' a, T 0 a) / (7*L)
def F := (∑ a ∈ B 6, T 0 a) / (7*L)

lemma tendU : Tendsto (radial 7 4 0) (𝓝[>] 0) (𝓝 U) := by
  apply (limT.div_const (7*L)).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have : 0 < y := hy
  rw [rad,sumT (by positivity)]
  ring

lemma tail : ‖U-F‖ ≤ 1/6000 := by
  obtain ⟨sm,h⟩ := shells (fun a => ‖T 0 a‖) (fun a => norm_nonneg _) (1/200)
    (by norm_num) tailTerm
  have q := sm.of_norm.sum_add_tsum_compl (s := B 6)
  have w := sm.sum_add_tsum_compl (s := B 6)
  rw [U,F,← sub_div,norm_div,← q,add_sub_cancel_left]
  have b : 42 ≤ ‖(7:ℂ)*L‖ := by
    norm_num [L,norm_mul,abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  rw [div_le_iff₀ (by linarith : 0 < ‖(7:ℂ)*L‖)]
  refine (norm_tsum_le_tsum_norm (sm.subtype _)).trans ?_
  linarith

-- Common denominator for the central square. Each quotient is checked
-- by multiplication in the Eisenstein integers before it enters the sum.
def M : ℤ := 42497298536728687494207908334292859872234021724666925997884594676526035714368456959198876895702318282826985755721495928435682639796107821371278195748179280
def answer : P := (437878924818371670215926708268067518464710639686261711492870368411259044151086838800802860315538543837712994748548478209913870364415587004284661214053546995,194874885051844153384458946999218837010585434617515716534906608866169933298972186616267219201047201330792313028153614355396723633383647533048792394206603181)
def cj (a : P) : P := (a.1-a.2,-a.2)
def denE (a : P) : P :=
  let b := cj (pt a)
  let d := mulE (mulE b b) b
  mulE b (addE (mulE d d) (-729,0))
def rhs (a : P) := mulE (-4374*M,0) (chiE (arg a))
def row (a : P) : P :=
  let b := denE a
  let w := mulE (rhs a) (cj b)
  (w.1 / normIndex b,w.2 / normIndex b)
def axis : List ℤ := [-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6]
def grid := axis ×ˢ axis
def valid (a : P) := mulE (row a) (denE a) == rhs a
lemma checked : grid.all valid = true := by decide +kernel
lemma tot : (grid.map row).foldr addE zeroE = answer := by decide +kernel

lemma vmul (a b : P) : valueE (mulE a b) = valueE a * valueE b := by
  simp only [valueE, mulE, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination -(a.2:ℂ)*b.2*om_sq

lemma vadd (a b : P) : valueE (addE a b) = valueE a + valueE b := by
  simp only [valueE, addE, Int.cast_add]
  ring

lemma vcj (a : P) : valueE (cj a) = conj (valueE a) := by
  have c2 : conj (2:ℂ) = 2 := map_ofNat _ _
  norm_num [valueE,cj,om,c2]
  ring

lemma denval (a : P) : valueE (denE a) = z a*(z a^6-729) := by
  simp only [denE, vmul,vadd,vcj,z]
  rw [show valueE (-729,0) = -729 by norm_num [valueE]]
  ring

lemma rowval (a : P) (ha : a ∈ grid) : valueE (row a) = T 0 a * M := by
  have eq : mulE (row a) (denE a) = rhs a := by
    simpa [valid] using List.all_eq_true.mp checked a ha
  have hn : z a*(z a^6-729) ≠ 0 := by
    intro h
    have e := poly a
    rw [h,mul_zero] at e; norm_num at e
  apply mul_right_cancel₀ hn
  rw [← denval,← vmul,eq,rhs,vmul,← ce,denval,T,
    show valueE (-4374*M,0) = -4374*(M:ℂ) by simp [valueE]]
  linear_combination -(c a * (M:ℂ)) * poly a

lemma gridSet : grid.toFinset = B 6 := by
  have h : axis.toFinset = Finset.Icc (-6) 6 := by decide +kernel
  ext ⟨x,y⟩
  simp only [grid,List.mem_toFinset,List.mem_product,B,Finset.mem_product]
  rw [← List.mem_toFinset,← List.mem_toFinset,h]; norm_num

lemma vfold (l : List P) :
    valueE ((l.map row).foldr addE zeroE) = (l.map (fun a => valueE (row a))).sum := by
  induction l with
  | nil => simp [zeroE,valueE]
  | cons a l ih => simp only [List.map_cons,List.foldr_cons,vadd,ih,List.sum_cons]

lemma finval : (∑ a ∈ B 6, T 0 a) = valueE answer / M := by
  have hM : (M:ℂ) ≠ 0 := by norm_num [M]
  have nd : grid.Nodup := List.Nodup.product (by decide) (by decide)
  rw [eq_div_iff hM, Finset.sum_mul,← tot,vfold,← List.sum_toFinset _ nd,← gridSet]
  exact Finset.sum_congr rfl fun a ha => (rowval a (List.mem_toFinset.mp ha)).symm

def C : ℂ := (9029 - 18214 * Complex.I) / 100000

lemma sqrtBounds : 1.732050 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.732051 := by
  constructor <;> nlinarith [Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num),Real.sqrt_nonneg 3]

lemma close : ‖valueE answer / (M:ℂ) - C * (7*L)‖ ≤ 1/1000 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  apply le_trans (b := 1/2000 + 1/2000) _ (by norm_num)
  have h := sqrtBounds
  have p := Real.pi_gt_d20
  have q := Real.pi_lt_d20
  apply add_le_add <;> rw [abs_le] <;>
    norm_num [answer,valueE,M,om,C,L,div_eq_mul_inv] <;> constructor <;> linarith

lemma near : ‖U - C‖ ≤ 1/5000 := by
  have b : 42 ≤ ‖(7:ℂ)*L‖ := by
    norm_num [L,norm_mul,abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  have h : ‖F - C‖ ≤ 1/42000 := by
    have pos : 0 < ‖(7:ℂ)*L‖ := by linarith
    rw [F,finval, div_sub' (norm_pos_iff.mp pos), mul_comm (7*L) C, norm_div,div_le_iff₀ pos]
    linarith [close]
  linarith [norm_sub_le_norm_sub_add_norm_sub U F C,tail]

lemma close1 : ‖C - (90 - 182 * Complex.I) / 1000‖ ≤ 1/2000 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  norm_num [C,div_eq_mul_inv]

lemma close2 : ‖omegaCM*C - (113 + 169 * Complex.I) / 1000‖ ≤ 7/10000 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  apply le_trans (b := 42/100000 + 28/100000) _ (by norm_num)
  have h := sqrtBounds
  apply add_le_add <;> rw [abs_le] <;>
    norm_num [om,C,div_eq_mul_inv] <;> constructor <;> linarith

end Hex

open Hex
theorem OMA.solution : OMA.R_mo_495980_R2.H3 := by
  refine ⟨U,omegaCM*U,tendU,?_,?_,?_⟩
  · simpa only [show radial 7 4 (1/3) = fun y => omegaCM * radial 7 4 0 y from
      funext rotate] using tendU.const_mul omegaCM
  · refine (norm_sub_le_norm_sub_add_norm_sub _ C _).trans_lt ?_
    linarith [near,close1]
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (omegaCM*C) _).trans_lt ?_
    rw [← mul_sub,norm_mul,ow,one_mul]
    linarith [near,close2]
