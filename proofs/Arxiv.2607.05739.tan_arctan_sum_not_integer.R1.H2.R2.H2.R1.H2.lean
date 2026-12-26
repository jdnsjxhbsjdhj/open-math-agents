import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R2_H2_R1

/-! Exact fixed-point exclusion of the 57 crossings 57 <= k <= 113
for Arxiv.2607.05739.tan_arctan_sum_not_integer.R1.H2.R2.H2.R1.H2.

Proof outline:
  1. Pure Nat/Int fixed-point interval arithmetic at scale S = 10^180 (and Sa = 10^195).
  2. pi to < 10^-180 via Machin formula 4 * arctan(1/5) - arctan(1/239) = pi / 4.
  3. angleSum 1000 to < 10^-188 via normalized chunked Gaussian product and 2^16-th root.
  4. Real.log (2001 / 2) to < 10^-188 via 2^16-th root and atanh series.
  5. Exact Binet integral representation for sum' r, d (1 / (1000 + r + 1)),
     evaluated to < 3 * 10^-177 via order-36 expansion with exact integer checkDelta/checkCM.
  6. exp(pi) and exp(-c) via 10 squarings of exp(x / 1024).
  7. Fixed-point propagation of t_k = exp(-c) * exp(pi)^k for k = 57..113,
     showing each floor(t_k) is either even or bounded away from odd + 1/2 by >= 1/1000.
-/

namespace ArctanH2Cert

open scoped Topology
open Filter Finset MeasureTheory

def S : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def Sc : ℕ := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def Sa : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def SaDivS : ℕ := 1000000000000000
def B10 : ℕ := 1024
def B630 : ℕ := 4455508415646675018204269146191690746966043464109921807206242693261010905477224010259680479802120507596330380442963288389344438204468201170168614570041224793214838549179946240315306828365824
def B640 : ℕ := 4562440617622195218641171605700291324893228507248559930579192517899275167208677386505912811317371399778642309573594407310688704721375437998252661319722214188251994674360264950082874192246603776
def M : ℕ := 36

lemma S_pos : 0 < S := by decide
lemma Sc_pos : 0 < Sc := by decide
lemma Sa_pos : 0 < Sa := by decide
lemma Sa_eq : Sa = S * SaDivS := by decide
lemma S_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
lemma Sc_posR : (0 : ℝ) < (Sc : ℝ) := by exact_mod_cast Sc_pos
lemma Sa_posR : (0 : ℝ) < (Sa : ℝ) := by exact_mod_cast Sa_pos
lemma B630_pos : 0 < B630 := by decide
lemma B630_posR : (0 : ℝ) < (B630 : ℝ) := by exact_mod_cast B630_pos

private lemma int_ediv_mul_add_emod (a b : ℤ) : b * (a / b) + a % b = a := by
  rw [Int.emod_def]; ring

private lemma natCast_natAbs_R (a : ℤ) : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

-- Fixed-point Nat interval operations at arbitrary scale sc
def mulLo (sc a b : ℕ) : ℕ := (a * b) / sc
def mulHi (sc a b : ℕ) : ℕ := (a * b + (sc - 1)) / sc

def sqPow2 (sc : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo, hi)
  | s + 1, lo, hi => sqPow2 sc s (mulLo sc lo lo) (mulHi sc hi hi)

def powNat (sc bl bh : ℕ) : ℕ → ℕ × ℕ
  | 0 => (sc, sc)
  | n + 1 =>
    let p := powNat sc bl bh n
    (mulLo sc p.1 bl, mulHi sc p.2 bh)

-- Nonnegative-quadrant complex squaring interval
def cmulSqPos (sc : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, rl, rh, il, ih => (rl, rh, il, ih)
  | s + 1, rl, rh, il, ih =>
    let r2l := mulLo sc rl rl
    let r2h := mulHi sc rh rh
    let i2l := mulLo sc il il
    let i2h := mulHi sc ih ih
    let prl := mulLo sc rl il
    let prh := mulHi sc rh ih
    cmulSqPos sc s (r2l - i2h) (r2h - i2l) (2 * prl) (2 * prh)

def cmulOkPos (sc : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | s + 1, rl, rh, il, ih =>
    let r2l := mulLo sc rl rl
    let r2h := mulHi sc rh rh
    let i2l := mulLo sc il il
    let i2h := mulHi sc ih ih
    let prl := mulLo sc rl il
    let prh := mulHi sc rh ih
    decide (i2h ≤ r2l) && cmulOkPos sc s (r2l - i2h) (r2h - i2l) (2 * prl) (2 * prh)

-- Taylor series fixed-point loops (Int accumulators for signed sums)
def atanInvLoop (sc m2 : ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, j, powM, lo, hi =>
    let rem : ℤ := (sc / ((2 * j + 1) * powM) + 1 : ℕ)
    if j % 2 = 0 then (lo, hi + rem) else (lo - rem, hi)
  | k + 1, j, powM, lo, hi =>
    let t : ℤ := (sc / ((2 * j + 1) * powM) : ℕ)
    let lo' := if j % 2 = 0 then lo + t else lo - (t + 1)
    let hi' := if j % 2 = 0 then hi + (t + 1) else hi - t
    atanInvLoop sc m2 k (j + 1) (powM * m2) lo' hi'

def atanInvBounds (sc m K : ℕ) : ℤ × ℤ := atanInvLoop sc (m * m) K 0 m 0 0

def atanRatLoop (p2 q2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, j, num, den, lo, hi =>
    let rem : ℤ := (num / ((2 * j + 1) * den) + 1 : ℕ)
    if j % 2 = 0 then (lo, hi + rem) else (lo - rem, hi)
  | k + 1, j, num, den, lo, hi =>
    let t : ℤ := (num / ((2 * j + 1) * den) : ℕ)
    let lo' := if j % 2 = 0 then lo + t else lo - (t + 1)
    let hi' := if j % 2 = 0 then hi + (t + 1) else hi - t
    atanRatLoop p2 q2 k (j + 1) (num * p2) (den * q2) lo' hi'

def atanRatBounds (sc p q K : ℕ) : ℤ × ℤ :=
  atanRatLoop (p * p) (q * q) K 0 (sc * p) q 0 0

def atanhRatLoop (p2 q2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, j, num, den, lo, hi =>
    let rem := (num * q2) / ((2 * j + 1) * den * (q2 - p2)) + 1
    (lo, hi + rem)
  | k + 1, j, num, den, lo, hi =>
    let t := num / ((2 * j + 1) * den)
    atanhRatLoop p2 q2 k (j + 1) (num * p2) (den * q2) (lo + t) (hi + t + 1)

def atanhRatBounds (sc p q K : ℕ) : ℕ × ℕ :=
  atanhRatLoop (p * p) (q * q) K 0 (sc * p) q 0 0

def expRatLoop (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, num, den, lo, hi =>
    let rem := (2 * num) / den + 1
    (lo, hi + rem)
  | k + 1, j, num, den, lo, hi =>
    let t := num / den
    expRatLoop p q k (j + 1) (num * p) (den * q * (j + 1)) (lo + t) (hi + t + 1)

def expRatBounds (sc p q K : ℕ) : ℕ × ℕ := expRatLoop p q K 0 sc 1 0 0

-- Section 1: Soundness of fixed-point interval arithmetic

lemma mulLo_le {sc a b : ℕ} (hsc : 0 < sc) {x y : ℝ}
    (hx : (a : ℝ) / (sc : ℝ) ≤ x) (hy : (b : ℝ) / (sc : ℝ) ≤ y) :
    (mulLo sc a b : ℝ) / (sc : ℝ) ≤ x * y := by
  have hs : (0 : ℝ) < (sc : ℝ) := by exact_mod_cast hsc
  have hdiv : mulLo sc a b * sc ≤ a * b := Nat.div_mul_le_self (a * b) sc
  have h1 : (mulLo sc a b : ℝ) / (sc : ℝ) ≤ ((a : ℝ) / (sc : ℝ)) * ((b : ℝ) / (sc : ℝ)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hs (mul_pos hs hs)]
    have hdivR : (mulLo sc a b : ℝ) * (sc : ℝ) ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast hdiv
    nlinarith only [hdivR, hs]
  exact h1.trans (mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx))

lemma le_mulHi {sc a b : ℕ} (hsc : 0 < sc) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ (a : ℝ) / (sc : ℝ)) (hy : y ≤ (b : ℝ) / (sc : ℝ)) :
    x * y ≤ (mulHi sc a b : ℝ) / (sc : ℝ) := by
  have hs : (0 : ℝ) < (sc : ℝ) := by exact_mod_cast hsc
  have hdiv : a * b ≤ mulHi sc a b * sc := by
    unfold mulHi
    have h1 := Nat.div_add_mod (a * b + (sc - 1)) sc
    have h2 := Nat.mod_lt (a * b + (sc - 1)) hsc
    have h3 : a * b + (sc - 1) = ((a * b + (sc - 1)) / sc) * sc + (a * b + (sc - 1)) % sc := by
      linarith [Nat.mul_comm sc ((a * b + (sc - 1)) / sc)]
    omega
  have h1 : ((a : ℝ) / (sc : ℝ)) * ((b : ℝ) / (sc : ℝ)) ≤ (mulHi sc a b : ℝ) / (sc : ℝ) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hs hs) hs]
    have hdivR : (a : ℝ) * (b : ℝ) ≤ (mulHi sc a b : ℝ) * (sc : ℝ) := by exact_mod_cast hdiv
    nlinarith only [hdivR, hs]
  by_cases hy0 : 0 ≤ y
  · exact (mul_le_mul hx hy hy0 (by positivity)).trans h1
  · exact (mul_nonpos_of_nonneg_of_nonpos hx0 (le_of_not_ge hy0)).trans (by positivity)

lemma sqPow2_sound {sc : ℕ} (hsc : 0 < sc) :
    ∀ (s lo hi : ℕ) {x : ℝ}, (lo : ℝ) / (sc : ℝ) ≤ x → x ≤ (hi : ℝ) / (sc : ℝ) →
      ((sqPow2 sc s lo hi).1 : ℝ) / (sc : ℝ) ≤ x ^ (2 ^ s) ∧
      x ^ (2 ^ s) ≤ ((sqPow2 sc s lo hi).2 : ℝ) / (sc : ℝ)
  | 0, _, _, _, hlo, hhi => by simpa [sqPow2] using And.intro hlo hhi
  | s + 1, lo, hi, x, hlo, hhi => by
    have hx0 : 0 ≤ x := le_trans (by positivity) hlo
    have h1 := mulLo_le hsc hlo hlo
    have h2 := le_mulHi hsc hx0 hhi hhi
    have ih := sqPow2_sound hsc s (mulLo sc lo lo) (mulHi sc hi hi) (x := x * x) h1 h2
    have hpow : (x * x) ^ (2 ^ s) = x ^ (2 ^ (s + 1)) := by
      rw [← sq, ← pow_mul, Nat.pow_succ, Nat.mul_comm 2 (2 ^ s)]
    simpa [sqPow2, hpow] using ih

lemma powNat_sound {sc bl bh : ℕ} (hsc : 0 < sc) {x : ℝ}
    (hx0 : 0 ≤ x) (hlo : (bl : ℝ) / (sc : ℝ) ≤ x) (hhi : x ≤ (bh : ℝ) / (sc : ℝ)) :
    ∀ n : ℕ,
      ((powNat sc bl bh n).1 : ℝ) / (sc : ℝ) ≤ x ^ n ∧
      x ^ n ≤ ((powNat sc bl bh n).2 : ℝ) / (sc : ℝ)
  | 0 => by
    have hs : (sc : ℝ) ≠ 0 := by exact_mod_cast hsc.ne'
    simp [powNat, div_self hs]
  | n + 1 => by
    obtain ⟨hl, hh⟩ := powNat_sound hsc hx0 hlo hhi n
    rw [pow_succ]
    exact ⟨mulLo_le hsc hl hlo, le_mulHi hsc (pow_nonneg hx0 n) hh hhi⟩

lemma cmulSqPos_sound {sc : ℕ} (hsc : 0 < sc) :
    ∀ (s rl rh il ih : ℕ) {z : ℂ},
      cmulOkPos sc s rl rh il ih = true →
      (rl : ℝ) / (sc : ℝ) ≤ z.re → z.re ≤ (rh : ℝ) / (sc : ℝ) →
      (il : ℝ) / (sc : ℝ) ≤ z.im → z.im ≤ (ih : ℝ) / (sc : ℝ) →
      let res := cmulSqPos sc s rl rh il ih
      (res.1 : ℝ) / (sc : ℝ) ≤ (z ^ (2 ^ s)).re ∧
      (z ^ (2 ^ s)).re ≤ (res.2.1 : ℝ) / (sc : ℝ) ∧
      (res.2.2.1 : ℝ) / (sc : ℝ) ≤ (z ^ (2 ^ s)).im ∧
      (z ^ (2 ^ s)).im ≤ (res.2.2.2 : ℝ) / (sc : ℝ)
  | 0, _, _, _, _, _, _, hrl, hrh, hil, hih => by
    dsimp [cmulSqPos]; rw [pow_one]
    exact ⟨hrl, hrh, hil, hih⟩
  | s + 1, rl, rh, il, ih, z, hok, hrl, hrh, hil, hih => by
    simp only [cmulOkPos, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hle, hok'⟩ := hok
    have hs : (0 : ℝ) < (sc : ℝ) := by exact_mod_cast hsc
    have hre0 : 0 ≤ z.re := le_trans (by positivity) hrl
    have him0 : 0 ≤ z.im := le_trans (by positivity) hil
    have hr2l := mulLo_le hsc hrl hrl
    have hr2h := le_mulHi hsc hre0 hrh hrh
    have hi2l := mulLo_le hsc hil hil
    have hi2h := le_mulHi hsc him0 hih hih
    have hprl := mulLo_le hsc hrl hil
    have hprh := le_mulHi hsc hre0 hrh hih
    have hzre : (z * z).re = z.re * z.re - z.im * z.im := by simp [Complex.mul_re]
    have hzim : (z * z).im = 2 * (z.re * z.im) := by simp [Complex.mul_im]; ring
    have hre_lo : ((mulLo sc rl rl - mulHi sc ih ih : ℕ) : ℝ) / (sc : ℝ) ≤ (z * z).re := by
      rw [Nat.cast_sub hle, sub_div, hzre]; linarith
    have hi_le_r : mulLo sc il il ≤ mulHi sc rh rh := by
      have : (mulLo sc il il : ℝ) / (sc : ℝ) ≤ (mulHi sc rh rh : ℝ) / (sc : ℝ) :=
        hi2l.trans (by linarith [hr2l, hr2h, hi2h, (show (mulHi sc ih ih : ℝ) / (sc : ℝ) ≤ (mulLo sc rl rl : ℝ) / (sc : ℝ) by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hs.le)])
      have h1 : (mulLo sc il il : ℝ) ≤ (mulHi sc rh rh : ℝ) := by
        have := (div_le_div_iff₀ hs hs).mp this; nlinarith
      exact_mod_cast h1
    have hre_hi : (z * z).re ≤ ((mulHi sc rh rh - mulLo sc il il : ℕ) : ℝ) / (sc : ℝ) := by
      rw [Nat.cast_sub hi_le_r, sub_div, hzre]; linarith
    have him_lo : ((2 * mulLo sc rl il : ℕ) : ℝ) / (sc : ℝ) ≤ (z * z).im := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, hzim]; linarith
    have him_hi : (z * z).im ≤ ((2 * mulHi sc rh ih : ℕ) : ℝ) / (sc : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, hzim]; linarith
    have ihs := cmulSqPos_sound hsc s _ _ _ _ (z := z * z) hok' hre_lo hre_hi him_lo him_hi
    have hpow : (z * z) ^ (2 ^ s) = z ^ (2 ^ (s + 1)) := by
      rw [← sq, ← pow_mul, Nat.pow_succ, Nat.mul_comm 2 (2 ^ s)]
    simpa [cmulSqPos, hpow] using ihs

lemma nat_div_bounds {a b : ℕ} (hb : 0 < b) :
    (a / b : ℕ) ≤ (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hbR]
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_le_iff₀ hbR]
    have h : a ≤ (a / b + 1) * b := by
      have := Nat.div_add_mod a b
      have := Nat.mod_lt a hb
      nlinarith
    exact_mod_cast h

-- Section 2: Elementary Taylor bounds and soundness of Taylor loops

private lemma nonneg_seg {b : ℝ} (hb0 : 0 ≤ b) {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) b, HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ g x) : 0 ≤ f b := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) b)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono ⟨le_rfl, hb0⟩ ⟨hb0, le_rfl⟩ hb0

private lemma geom_alt_sum (x : ℝ) (K : ℕ) :
    (1 + x ^ 2) * (∑ j ∈ range K, (-1 : ℝ) ^ j * x ^ (2 * j)) = 1 - (-x ^ 2) ^ K := by
  have h := geom_sum_mul (-x ^ 2) K
  have hcongr : ∑ j ∈ range K, (-1 : ℝ) ^ j * x ^ (2 * j) = ∑ j ∈ range K, (-x ^ 2) ^ j := by
    apply sum_congr rfl; intro j _
    rw [pow_mul, ← mul_pow, neg_one_mul]
  rw [hcongr]; linarith only [h]

private lemma geom_pos_sum (x : ℝ) (K : ℕ) :
    (1 - x ^ 2) * (∑ j ∈ range K, x ^ (2 * j)) = 1 - x ^ (2 * K) := by
  have h := geom_sum_mul (x ^ 2) K
  have hcongr : ∑ j ∈ range K, x ^ (2 * j) = ∑ j ∈ range K, (x ^ 2) ^ j := by
    apply sum_congr rfl; intro j _; rw [← pow_mul]
  rw [hcongr]
  have hp : (x ^ 2) ^ K = x ^ (2 * K) := (pow_mul x 2 K).symm
  rw [hp] at h; linear_combination -h

private lemma hasDerivAt_sum_range (f : ℕ → ℝ → ℝ) (f' : ℕ → ℝ) (y : ℝ) :
    ∀ K : ℕ, (∀ j ∈ range K, HasDerivAt (f j) (f' j) y) →
      HasDerivAt (fun z => ∑ j ∈ range K, f j z) (∑ j ∈ range K, f' j) y
  | 0, _ => by simpa using hasDerivAt_const y (0 : ℝ)
  | K + 1, hf => by
    have h1 := hasDerivAt_sum_range f f' y K (fun j hj => hf j (mem_range.mpr (by have := mem_range.mp hj; omega)))
    have h2 := hf K (mem_range.mpr (by omega))
    have hadd := h1.add h2
    have hfeq : (fun z => ∑ j ∈ range (K + 1), f j z) = (fun z => (∑ j ∈ range K, f j z) + f K z) := by
      ext z; exact sum_range_succ (fun j => f j z) K
    rw [hfeq, sum_range_succ]
    exact hadd

lemma arctan_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (K : ℕ) :
    let P := ∑ j ∈ range K, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / (2 * j + 1 : ℝ)
    let rem := x ^ (2 * K + 1) / (2 * K + 1 : ℝ)
    (if K % 2 = 0 then P ≤ Real.arctan x ∧ Real.arctan x ≤ P + rem
     else P - rem ≤ Real.arctan x ∧ Real.arctan x ≤ P) := by
  let Pfn (y : ℝ) := ∑ j ∈ range K, (-1 : ℝ) ^ j * y ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  have hP0 : Pfn 0 = 0 := by
    dsimp [Pfn]; apply sum_eq_zero; intro j _
    rw [zero_pow (by omega : 2 * j + 1 ≠ 0)]; ring
  have hdP (y : ℝ) : HasDerivAt Pfn (∑ j ∈ range K, (-1 : ℝ) ^ j * y ^ (2 * j)) y := by
    dsimp [Pfn]
    exact hasDerivAt_sum_range (fun j z => (-1 : ℝ) ^ j * z ^ (2 * j + 1) / (2 * j + 1 : ℝ))
      (fun j => (-1 : ℝ) ^ j * y ^ (2 * j)) y K (fun j _ => by
        have h1 := ((hasDerivAt_pow (2 * j + 1) y).const_mul ((-1 : ℝ) ^ j)).div_const (2 * j + 1 : ℝ)
        refine h1.congr_deriv ?_
        have hne : (2 * j + 1 : ℝ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel]; push_cast; field_simp [hne])
  have hd_diff (y : ℝ) :
      HasDerivAt (fun z => Real.arctan z - Pfn z) ((-1 : ℝ) ^ K * y ^ (2 * K) / (1 + y ^ 2)) y := by
    refine ((Real.hasDerivAt_arctan y).sub (hdP y)).congr_deriv ?_
    have hden : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hden, sub_mul, one_div_mul_cancel hden, mul_comm _ (1 + y ^ 2), geom_alt_sum]
    have hpow : (-y ^ 2) ^ K = (-1 : ℝ) ^ K * y ^ (2 * K) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    linarith only [hpow]
  have hrem_d (y : ℝ) : HasDerivAt (fun z : ℝ => z ^ (2 * K + 1) / (2 * K + 1 : ℝ)) (y ^ (2 * K)) y := by
    refine ((hasDerivAt_pow (2 * K + 1) y).div_const (2 * K + 1 : ℝ)).congr_deriv ?_
    have hne : (2 * K + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]; push_cast; field_simp [hne]
  by_cases hpar : K % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hsgn : (-1 : ℝ) ^ K = 1 := Even.neg_one_pow (Nat.even_iff.mpr hpar)
    constructor
    · have := nonneg_seg hx0 (f := fun z => Real.arctan z - Pfn z) (by simp [hP0])
        (fun y _ => (hd_diff y).congr_deriv (by rw [hsgn, one_mul]))
        (fun y hy => div_nonneg (pow_nonneg hy.1 _) (by positivity))
      linarith
    · have := nonneg_seg hx0 (f := fun z => z ^ (2 * K + 1) / (2 * K + 1 : ℝ) - (Real.arctan z - Pfn z))
        (by simp [hP0])
        (fun y _ => ((hrem_d y).sub (hd_diff y)).congr_deriv (by rw [hsgn, one_mul]))
        (fun y hy => by
          have h1 : y ^ (2 * K) / (1 + y ^ 2) ≤ y ^ (2 * K) :=
            div_le_self (pow_nonneg hy.1 _) (by linarith [sq_nonneg y])
          linarith)
      linarith
  · simp only [hpar, ↓reduceIte]
    have hsgn : (-1 : ℝ) ^ K = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    constructor
    · have := nonneg_seg hx0 (f := fun z => z ^ (2 * K + 1) / (2 * K + 1 : ℝ) + (Real.arctan z - Pfn z))
        (by simp [hP0])
        (fun y _ => ((hrem_d y).add (hd_diff y)).congr_deriv (by rw [hsgn]))
        (fun y hy => by
          have h1 : y ^ (2 * K) / (1 + y ^ 2) ≤ y ^ (2 * K) :=
            div_le_self (pow_nonneg hy.1 _) (by linarith [sq_nonneg y])
          rw [neg_one_mul, neg_div]; linarith)
      linarith
    · have := nonneg_seg hx0 (f := fun z => Pfn z - Real.arctan z) (by simp [hP0])
        (fun y _ => ((hdP y).sub (Real.hasDerivAt_arctan y)).congr_deriv (by
          have hden : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
          have h1 : (∑ j ∈ range K, (-1 : ℝ) ^ j * y ^ (2 * j)) - 1 / (1 + y ^ 2) =
              -((-1 : ℝ) ^ K * y ^ (2 * K) / (1 + y ^ 2)) := by
            rw [eq_neg_iff_add_eq_zero, show (∑ j ∈ range K, (-1 : ℝ) ^ j * y ^ (2 * j)) - 1 / (1 + y ^ 2) +
              (-1 : ℝ) ^ K * y ^ (2 * K) / (1 + y ^ 2) =
              ((1 + y ^ 2) * ∑ j ∈ range K, (-1 : ℝ) ^ j * y ^ (2 * j) - 1 + (-1 : ℝ) ^ K * y ^ (2 * K)) / (1 + y ^ 2) by
                field_simp [hden]]
            rw [geom_alt_sum]
            have hpow : (-y ^ 2) ^ K = (-1 : ℝ) ^ K * y ^ (2 * K) := by
              rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
            rw [hpow]; ring
          rw [h1, hsgn]))
        (fun y hy => by
          rw [neg_one_mul, neg_div, neg_neg]
          exact div_nonneg (pow_nonneg hy.1 _) (by positivity))
      linarith

lemma atanh_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    let P := ∑ j ∈ range K, x ^ (2 * j + 1) / (2 * j + 1 : ℝ)
    let rem := x ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - x ^ 2))
    P ≤ (Real.log (1 + x) - Real.log (1 - x)) / 2 ∧
    (Real.log (1 + x) - Real.log (1 - x)) / 2 ≤ P + rem := by
  let Pfn (y : ℝ) := ∑ j ∈ range K, y ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  let F (y : ℝ) := (Real.log (1 + y) - Real.log (1 - y)) / 2 - Pfn y
  have hF0 : F 0 = 0 := by
    dsimp [F, Pfn]
    have : ∑ j ∈ range K, (0 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) = 0 :=
      sum_eq_zero fun j _ => by rw [zero_pow (by omega)]; ring
    simp only [add_zero, sub_zero, Real.log_one, sub_self, zero_div, this]
  have hdF (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) x) :
      HasDerivAt F (y ^ (2 * K) / (1 - y ^ 2)) y := by
    have h1p : 1 + y ≠ 0 := by linarith [hy.1]
    have h1m : 1 - y ≠ 0 := by linarith [hy.2, hx1]
    have hden : 1 - y ^ 2 ≠ 0 := by
      have : 1 - y ^ 2 = (1 + y) * (1 - y) := by ring
      rw [this]; exact mul_ne_zero h1p h1m
    have hlog1 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y := by
      simpa using ((hasDerivAt_id y).const_add 1).log h1p
    have hlog2 : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - y)) y := by
      simpa using ((hasDerivAt_id y).const_sub 1).log h1m
    have hL : HasDerivAt (fun z : ℝ => (Real.log (1 + z) - Real.log (1 - z)) / 2) (1 / (1 - y ^ 2)) y := by
      refine ((hlog1.sub hlog2).div_const 2).congr_deriv ?_
      field_simp [h1p, h1m, hden]; ring
    have hP : HasDerivAt Pfn (∑ j ∈ range K, y ^ (2 * j)) y := by
      dsimp [Pfn]
      exact hasDerivAt_sum_range (fun j z => z ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        (fun j => y ^ (2 * j)) y K (fun j _ => by
          refine ((hasDerivAt_pow (2 * j + 1) y).div_const (2 * j + 1 : ℝ)).congr_deriv ?_
          have hne : (2 * j + 1 : ℝ) ≠ 0 := by positivity
          rw [Nat.add_sub_cancel]; push_cast; field_simp [hne])
    refine (hL.sub hP).congr_deriv ?_
    rw [eq_div_iff hden, sub_mul, one_div_mul_cancel hden, mul_comm _ (1 - y ^ 2), geom_pos_sum]
    ring
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  constructor
  · have := nonneg_seg hx0 (f := F) hF0 hdF (fun y hy => by
      have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2, hx1]
      exact div_nonneg (pow_nonneg hy.1 _) hy2.le)
    dsimp [F, Pfn] at this; linarith
  · have hdR (y : ℝ) : HasDerivAt (fun z : ℝ => z ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - x ^ 2)))
        (y ^ (2 * K) / (1 - x ^ 2)) y := by
      refine ((hasDerivAt_pow (2 * K + 1) y).div_const ((2 * K + 1 : ℝ) * (1 - x ^ 2))).congr_deriv ?_
      have hne : (2 * K + 1 : ℝ) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel]; push_cast; field_simp [hne, h1x2.ne']
    have := nonneg_seg hx0
      (f := fun z => z ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - x ^ 2)) - F z)
      (by simp [hF0]) (fun y hy => (hdR y).sub (hdF y hy)) (fun y hy => by
        have hy2 : 1 - x ^ 2 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hle : y ^ (2 * K) / (1 - y ^ 2) ≤ y ^ (2 * K) / (1 - x ^ 2) :=
          div_le_div_of_nonneg_left (pow_nonneg hy.1 _) h1x2 hy2
        linarith)
    dsimp [F, Pfn] at this; linarith

lemma exp_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {K : ℕ} (hK : 1 ≤ K) :
    ∑ j ∈ range K, x ^ j / (j.factorial : ℝ) ≤ Real.exp x ∧
    Real.exp x ≤ (∑ j ∈ range K, x ^ j / (j.factorial : ℝ)) + 2 * x ^ K / (K.factorial : ℝ) := by
  constructor
  · exact Real.sum_le_exp_of_nonneg hx0 K
  · have hb := Real.exp_bound (x := x) (n := K) (by rw [abs_of_nonneg hx0]; exact hx1) (by omega)
    rw [abs_of_nonneg hx0] at hb
    have hhi := (abs_le.mp hb).2
    rw [Nat.cast_succ] at hhi
    have hrat : ((K : ℝ) + 1) / ((K.factorial : ℝ) * (K : ℝ)) ≤ 2 / (K.factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hf : (0 : ℝ) < (K.factorial : ℝ) := by positivity
      nlinarith
    have hmul : x ^ K * (((K : ℝ) + 1) / ((K.factorial : ℝ) * (K : ℝ))) ≤
        2 * x ^ K / (K.factorial : ℝ) := by
      have := mul_le_mul_of_nonneg_left hrat (pow_nonneg hx0 K)
      linarith [show x ^ K * (2 / (K.factorial : ℝ)) = 2 * x ^ K / (K.factorial : ℝ) by ring]
    linarith

-- Soundness of fixed-point Taylor loops

private lemma atanRatLoop_sound {p q sc : ℕ} (hp : 0 ≤ p) (hq : 0 < q) (hsc : 0 < sc) :
    ∀ (k j num den : ℕ) (lo hi : ℤ),
      num = sc * p ^ (2 * j + 1) → den = q ^ (2 * j + 1) →
      (lo : ℝ) ≤ (sc : ℝ) * (∑ i ∈ range j, (-1 : ℝ) ^ i * ((p : ℝ) / q) ^ (2 * i + 1) / (2 * i + 1 : ℝ)) →
      (sc : ℝ) * (∑ i ∈ range j, (-1 : ℝ) ^ i * ((p : ℝ) / q) ^ (2 * i + 1) / (2 * i + 1 : ℝ)) ≤ (hi : ℝ) →
      let res := atanRatLoop (p * p) (q * q) k j num den lo hi
      (res.1 : ℝ) / (sc : ℝ) ≤ Real.arctan ((p : ℝ) / q) ∧
      Real.arctan ((p : ℝ) / q) ≤ (res.2 : ℝ) / (sc : ℝ)
  | 0, j, num, den, lo, hi, hnum, hden, hlo, hhi => by
    have hs : (0 : ℝ) < (sc : ℝ) := by exact_mod_cast hsc
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hx0 : (0 : ℝ) ≤ (p : ℝ) / q := by positivity
    have hd_pos : 0 < (2 * j + 1) * den := by rw [hden]; positivity
    have hterm_eq : (num : ℝ) / (((2 * j + 1) * den : ℕ) : ℝ) =
        (sc : ℝ) * (((p : ℝ) / q) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by
      rw [hnum, hden]; push_cast; rw [div_pow]; field_simp [hqR.ne']
    have hrem_ge : (sc : ℝ) * (((p : ℝ) / q) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤
        ((num / ((2 * j + 1) * den) + 1 : ℕ) : ℝ) := by
      rw [← hterm_eq]; exact (nat_div_bounds hd_pos).2
    have htb := arctan_taylor_bounds hx0 j
    dsimp only [atanRatLoop]
    by_cases hpar : j % 2 = 0
    · simp only [hpar, ↓reduceIte] at htb ⊢
      have htb1 := mul_le_mul_of_nonneg_left htb.1 hs.le
      have htb2 := mul_le_mul_of_nonneg_left htb.2 hs.le
      rw [mul_add] at htb2
      constructor
      · rw [div_le_iff₀ hs]; linarith
      · rw [le_div_iff₀ hs]; rw [Nat.cast_add, Nat.cast_one] at hrem_ge; rw [Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one]; linarith
    · simp only [hpar, ↓reduceIte] at htb ⊢
      have htb1 := mul_le_mul_of_nonneg_left htb.1 hs.le
      have htb2 := mul_le_mul_of_nonneg_left htb.2 hs.le
      rw [mul_sub] at htb1
      constructor
      · rw [div_le_iff₀ hs]; rw [Nat.cast_add, Nat.cast_one] at hrem_ge; rw [Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_one]; linarith
      · rw [le_div_iff₀ hs]; linarith
  | k + 1, j, num, den, lo, hi, hnum, hden, hlo, hhi => by
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hd_pos : 0 < (2 * j + 1) * den := by rw [hden]; positivity
    have hterm_eq : (num : ℝ) / (((2 * j + 1) * den : ℕ) : ℝ) =
        (sc : ℝ) * (((p : ℝ) / q) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by
      rw [hnum, hden]; push_cast; rw [div_pow]; field_simp [hqR.ne']
    obtain ⟨hdb_lo, hdb_hi⟩ := nat_div_bounds (a := num) hd_pos
    rw [hterm_eq] at hdb_lo hdb_hi
    rw [Nat.cast_add, Nat.cast_one] at hdb_hi
    have hnum' : num * (p * p) = sc * p ^ (2 * (j + 1) + 1) := by
      rw [hnum, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; ring
    have hden' : den * (q * q) = q ^ (2 * (j + 1) + 1) := by
      rw [hden, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; ring
    dsimp only [atanRatLoop]
    apply atanRatLoop_sound hp hq hsc k (j + 1) _ _ _ _ hnum' hden'
    · rw [sum_range_succ, mul_add]
      by_cases hpar : j % 2 = 0
      · have hsgn : (-1 : ℝ) ^ j = 1 := Even.neg_one_pow (Nat.even_iff.mpr hpar)
        simp only [hpar, ↓reduceIte, Int.cast_add, Int.cast_natCast]
        rw [hsgn, one_mul]; linarith
      · have hsgn : (-1 : ℝ) ^ j = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        simp only [hpar, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
        rw [hsgn, neg_one_mul, neg_div]; linarith
    · rw [sum_range_succ, mul_add]
      by_cases hpar : j % 2 = 0
      · have hsgn : (-1 : ℝ) ^ j = 1 := Even.neg_one_pow (Nat.even_iff.mpr hpar)
        simp only [hpar, ↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_one]
        rw [hsgn, one_mul]; linarith
      · have hsgn : (-1 : ℝ) ^ j = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        simp only [hpar, ↓reduceIte, Int.cast_sub, Int.cast_natCast]
        rw [hsgn, neg_one_mul, neg_div]; linarith

lemma atanRatBounds_sound {sc p q K : ℕ} (hq : 0 < q) (hsc : 0 < sc) :
    ((atanRatBounds sc p q K).1 : ℝ) / (sc : ℝ) ≤ Real.arctan ((p : ℝ) / q) ∧
    Real.arctan ((p : ℝ) / q) ≤ ((atanRatBounds sc p q K).2 : ℝ) / (sc : ℝ) :=
  atanRatLoop_sound (Nat.zero_le p) hq hsc K 0 (sc * p) q 0 0 (by simp) (by simp) (by simp) (by simp)

private lemma atanInvLoop_eq_atanRatLoop (sc m : ℕ) :
    ∀ (k j powM : ℕ) (lo hi : ℤ),
      atanInvLoop sc (m * m) k j powM lo hi = atanRatLoop 1 (m * m) k j sc powM lo hi
  | 0, _, _, _, _ => by simp [atanInvLoop, atanRatLoop]
  | k + 1, j, powM, lo, hi => by
    simp only [atanInvLoop, atanRatLoop, mul_one]
    exact atanInvLoop_eq_atanRatLoop sc m k (j + 1) (powM * (m * m)) _ _

lemma atanInvBounds_sound {sc m K : ℕ} (hm : 0 < m) (hsc : 0 < sc) :
    ((atanInvBounds sc m K).1 : ℝ) / (sc : ℝ) ≤ Real.arctan (1 / (m : ℝ)) ∧
    Real.arctan (1 / (m : ℝ)) ≤ ((atanInvBounds sc m K).2 : ℝ) / (sc : ℝ) := by
  have heq : atanInvBounds sc m K = atanRatBounds sc 1 m K := by
    dsimp [atanInvBounds, atanRatBounds]
    simpa only [one_mul, mul_one] using atanInvLoop_eq_atanRatLoop sc m K 0 m 0 0
  rw [heq]
  simpa only [Nat.cast_one] using atanRatBounds_sound (sc := sc) (p := 1) (q := m) (K := K) hm hsc

private lemma atanhRatLoop_sound {p q sc : ℕ} (hpq : p < q) (hsc : 0 < sc) :
    ∀ (k j num den lo hi : ℕ),
      num = sc * p ^ (2 * j + 1) → den = q ^ (2 * j + 1) →
      (lo : ℝ) ≤ (sc : ℝ) * (∑ i ∈ range j, ((p : ℝ) / q) ^ (2 * i + 1) / (2 * i + 1 : ℝ)) →
      (sc : ℝ) * (∑ i ∈ range j, ((p : ℝ) / q) ^ (2 * i + 1) / (2 * i + 1 : ℝ)) ≤ (hi : ℝ) →
      let res := atanhRatLoop (p * p) (q * q) k j num den lo hi
      (res.1 : ℝ) / (sc : ℝ) ≤ (Real.log (1 + (p : ℝ) / q) - Real.log (1 - (p : ℝ) / q)) / 2 ∧
      (Real.log (1 + (p : ℝ) / q) - Real.log (1 - (p : ℝ) / q)) / 2 ≤ (res.2 : ℝ) / (sc : ℝ)
  | 0, j, num, den, lo, hi, hnum, hden, hlo, hhi => by
    have hq : 0 < q := by omega
    have hs : (0 : ℝ) < (sc : ℝ) := by exact_mod_cast hsc
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hx0 : (0 : ℝ) ≤ (p : ℝ) / q := by positivity
    have hx1 : (p : ℝ) / q < 1 := (div_lt_one hqR).mpr (by exact_mod_cast hpq)
    have hqp : p * p < q * q := by nlinarith
    have hd_pos : 0 < (2 * j + 1) * den * (q * q - p * p) := by
      rw [hden]; exact Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hq _)) (by omega)
    have hrem_eq : ((num * (q * q) : ℕ) : ℝ) / (((2 * j + 1) * den * (q * q - p * p) : ℕ) : ℝ) =
        (sc : ℝ) * (((p : ℝ) / q) ^ (2 * j + 1) / ((2 * j + 1 : ℝ) * (1 - ((p : ℝ) / q) ^ 2))) := by
      rw [hnum, hden, Nat.cast_mul (m := (2 * j + 1) * q ^ (2 * j + 1)), Nat.cast_sub hqp.le]
      push_cast; rw [div_pow]
      have h1m : (q : ℝ) ^ 2 - (p : ℝ) ^ 2 ≠ 0 := by
        have hqp' : p ^ 2 < q ^ 2 := by rw [sq, sq]; exact hqp
        have : (p : ℝ) ^ 2 < (q : ℝ) ^ 2 := by exact_mod_cast hqp'
        linarith
      field_simp [hqR.ne', h1m]
    have hrem_ge : (sc : ℝ) * (((p : ℝ) / q) ^ (2 * j + 1) / ((2 * j + 1 : ℝ) * (1 - ((p : ℝ) / q) ^ 2))) ≤
        (((num * (q * q)) / ((2 * j + 1) * den * (q * q - p * p)) + 1 : ℕ) : ℝ) := by
      rw [← hrem_eq]; exact (nat_div_bounds hd_pos).2
    have htb := atanh_taylor_bounds hx0 hx1 j
    have htb1 := mul_le_mul_of_nonneg_left htb.1 hs.le
    have htb2 := mul_le_mul_of_nonneg_left htb.2 hs.le
    rw [mul_add] at htb2
    dsimp only [atanhRatLoop]
    constructor
    · rw [div_le_iff₀ hs]; linarith
    · rw [le_div_iff₀ hs]; rw [Nat.cast_add, Nat.cast_one] at hrem_ge; rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith
  | k + 1, j, num, den, lo, hi, hnum, hden, hlo, hhi => by
    have hq : 0 < q := by omega
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hd_pos : 0 < (2 * j + 1) * den := by rw [hden]; positivity
    have hterm_eq : (num : ℝ) / (((2 * j + 1) * den : ℕ) : ℝ) =
        (sc : ℝ) * (((p : ℝ) / q) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by
      rw [hnum, hden]; push_cast; rw [div_pow]; field_simp [hqR.ne']
    obtain ⟨hdb_lo, hdb_hi⟩ := nat_div_bounds (a := num) hd_pos
    rw [hterm_eq] at hdb_lo hdb_hi
    rw [Nat.cast_add, Nat.cast_one] at hdb_hi
    have hnum' : num * (p * p) = sc * p ^ (2 * (j + 1) + 1) := by
      rw [hnum, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; ring
    have hden' : den * (q * q) = q ^ (2 * (j + 1) + 1) := by
      rw [hden, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; ring
    dsimp only [atanhRatLoop]
    apply atanhRatLoop_sound hpq hsc k (j + 1) _ _ _ _ hnum' hden'
    · rw [sum_range_succ, mul_add, Nat.cast_add]; linarith
    · rw [sum_range_succ, mul_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith

lemma atanhRatBounds_sound {sc p q K : ℕ} (hpq : p < q) (hsc : 0 < sc) :
    ((atanhRatBounds sc p q K).1 : ℝ) / (sc : ℝ) ≤
      (Real.log (1 + (p : ℝ) / q) - Real.log (1 - (p : ℝ) / q)) / 2 ∧
    (Real.log (1 + (p : ℝ) / q) - Real.log (1 - (p : ℝ) / q)) / 2 ≤
      ((atanhRatBounds sc p q K).2 : ℝ) / (sc : ℝ) :=
  atanhRatLoop_sound hpq hsc K 0 (sc * p) q 0 0 (by simp) (by simp) (by simp) (by simp)

private lemma expRatLoop_sound {p q sc : ℕ} (hpq : p ≤ q) (hq : 0 < q) (hsc : 0 < sc) :
    ∀ (k j num den lo hi : ℕ), 1 ≤ j + k →
      num = sc * p ^ j → den = q ^ j * j.factorial →
      (lo : ℝ) ≤ (sc : ℝ) * (∑ i ∈ range j, ((p : ℝ) / q) ^ i / (i.factorial : ℝ)) →
      (sc : ℝ) * (∑ i ∈ range j, ((p : ℝ) / q) ^ i / (i.factorial : ℝ)) ≤ (hi : ℝ) →
      let res := expRatLoop p q k j num den lo hi
      (res.1 : ℝ) / (sc : ℝ) ≤ Real.exp ((p : ℝ) / q) ∧
      Real.exp ((p : ℝ) / q) ≤ (res.2 : ℝ) / (sc : ℝ)
  | 0, j, num, den, lo, hi, hK, hnum, hden, hlo, hhi => by
    have hs : (0 : ℝ) < (sc : ℝ) := by exact_mod_cast hsc
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hx0 : (0 : ℝ) ≤ (p : ℝ) / q := by positivity
    have hx1 : (p : ℝ) / q ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast hpq)
    have hd_pos : 0 < den := by rw [hden]; exact Nat.mul_pos (pow_pos hq j) (Nat.factorial_pos j)
    have hrem_eq : ((2 * num : ℕ) : ℝ) / (den : ℝ) =
        (sc : ℝ) * (2 * ((p : ℝ) / q) ^ j / (j.factorial : ℝ)) := by
      rw [hnum, hden]; push_cast; rw [div_pow]; field_simp [hqR.ne']
    have hrem_ge : (sc : ℝ) * (2 * ((p : ℝ) / q) ^ j / (j.factorial : ℝ)) ≤
        (((2 * num) / den + 1 : ℕ) : ℝ) := by
      rw [← hrem_eq]; exact (nat_div_bounds hd_pos).2
    have htb := exp_taylor_bounds hx0 hx1 (by omega : 1 ≤ j)
    have htb1 := mul_le_mul_of_nonneg_left htb.1 hs.le
    have htb2 := mul_le_mul_of_nonneg_left htb.2 hs.le
    rw [mul_add] at htb2
    dsimp only [expRatLoop]
    constructor
    · rw [div_le_iff₀ hs]; linarith
    · rw [le_div_iff₀ hs]; rw [Nat.cast_add, Nat.cast_one] at hrem_ge; rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith
  | k + 1, j, num, den, lo, hi, hK, hnum, hden, hlo, hhi => by
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hd_pos : 0 < den := by rw [hden]; exact Nat.mul_pos (pow_pos hq j) (Nat.factorial_pos j)
    have hterm_eq : (num : ℝ) / (den : ℝ) = (sc : ℝ) * (((p : ℝ) / q) ^ j / (j.factorial : ℝ)) := by
      rw [hnum, hden]; push_cast; rw [div_pow]; field_simp [hqR.ne']
    obtain ⟨hdb_lo, hdb_hi⟩ := nat_div_bounds (a := num) hd_pos
    rw [hterm_eq] at hdb_lo hdb_hi
    rw [Nat.cast_add, Nat.cast_one] at hdb_hi
    have hnum' : num * p = sc * p ^ (j + 1) := by rw [hnum, pow_succ]; ring
    have hden' : den * q * (j + 1) = q ^ (j + 1) * (j + 1).factorial := by
      rw [hden, pow_succ, Nat.factorial_succ]; ring
    dsimp only [expRatLoop]
    apply expRatLoop_sound hpq hq hsc k (j + 1) _ _ _ _ (by omega) hnum' hden'
    · rw [sum_range_succ, mul_add, Nat.cast_add]; linarith
    · rw [sum_range_succ, mul_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith

lemma expRatBounds_sound {sc p q K : ℕ} (hpq : p ≤ q) (hq : 0 < q) (hsc : 0 < sc) (hK : 1 ≤ K) :
    ((expRatBounds sc p q K).1 : ℝ) / (sc : ℝ) ≤ Real.exp ((p : ℝ) / q) ∧
    Real.exp ((p : ℝ) / q) ≤ ((expRatBounds sc p q K).2 : ℝ) / (sc : ℝ) :=
  expRatLoop_sound hpq hq hsc K 0 sc 1 0 0 (by omega) (by simp) (by simp) (by simp) (by simp)

-- Section 3: Machin formula and pi certification at scales Sa = 10^195 and S = 10^180

private lemma tan_add_formula {x y : ℝ} (hx : Real.cos x ≠ 0) (hy : Real.cos y ≠ 0)
    (h1 : 1 - Real.tan x * Real.tan y ≠ 0) :
    Real.tan (x + y) = (Real.tan x + Real.tan y) / (1 - Real.tan x * Real.tan y) := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add,
    Real.tan_eq_sin_div_cos x, Real.tan_eq_sin_div_cos y]
  have hden : Real.cos x * Real.cos y - Real.sin x * Real.sin y ≠ 0 := by
    intro h0; apply h1
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hx, hy]; rw [mul_zero]; exact h0
  field_simp [hx, hy, hden]

private lemma arctan_add_eq {a b c : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hprod : a * b ≠ 1) (heq : (a + b) / (1 - a * b) = c) :
    Real.arctan a + Real.arctan b = Real.arctan c := by
  have ha_bd : |Real.arctan a| < Real.pi / 4 := by
    rw [abs_lt]
    constructor
    · rw [show -(Real.pi / 4) = Real.arctan (-1) by rw [Real.arctan_neg, Real.arctan_one]]
      exact Real.arctan_strictMono (abs_lt.mp ha).1
    · rw [← Real.arctan_one]; exact Real.arctan_strictMono (abs_lt.mp ha).2
  have hb_bd : |Real.arctan b| < Real.pi / 4 := by
    rw [abs_lt]
    constructor
    · rw [show -(Real.pi / 4) = Real.arctan (-1) by rw [Real.arctan_neg, Real.arctan_one]]
      exact Real.arctan_strictMono (abs_lt.mp hb).1
    · rw [← Real.arctan_one]; exact Real.arctan_strictMono (abs_lt.mp hb).2
  have hsum_lo : -(Real.pi / 2) < Real.arctan a + Real.arctan b := by
    linarith [(abs_lt.mp ha_bd).1, (abs_lt.mp hb_bd).1]
  have hsum_hi : Real.arctan a + Real.arctan b < Real.pi / 2 := by
    linarith [(abs_lt.mp ha_bd).2, (abs_lt.mp hb_bd).2]
  have htan : Real.tan (Real.arctan a + Real.arctan b) = c := by
    rw [tan_add_formula (Real.cos_arctan_pos a).ne' (Real.cos_arctan_pos b).ne'
        (by rw [Real.tan_arctan, Real.tan_arctan]; exact sub_ne_zero.mpr hprod.symm),
      Real.tan_arctan, Real.tan_arctan]
    exact heq
  rw [← htan, Real.arctan_tan hsum_lo hsum_hi]

theorem machin_pi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have h1 : Real.arctan (1 / 5) + Real.arctan (1 / 5) = Real.arctan (5 / 12) :=
    arctan_add_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.arctan (5 / 12) + Real.arctan (5 / 12) = Real.arctan (120 / 119) :=
    arctan_add_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Real.arctan (120 / 119) + Real.arctan (-(1 / 239)) = Real.arctan 1 := by
    have ha : Real.arctan (120 / 119) = Real.pi / 4 + Real.arctan (1 / 239) := by
      have hsub : Real.arctan (1 : ℝ) + Real.arctan (1 / 239) = Real.arctan (120 / 119) := by
        have hsum_lo : -(Real.pi / 2) < Real.arctan (1 : ℝ) + Real.arctan (1 / 239) := by
          have := Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1)
          have := Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 239)
          linarith [Real.pi_pos]
        have hsum_hi : Real.arctan (1 : ℝ) + Real.arctan (1 / 239) < Real.pi / 2 := by
          have h1' : Real.arctan (1 / 239 : ℝ) < Real.arctan 1 :=
            Real.arctan_strictMono (by norm_num)
          rw [Real.arctan_one] at h1' ⊢; linarith
        have htan : Real.tan (Real.arctan (1 : ℝ) + Real.arctan (1 / 239)) = 120 / 119 := by
          rw [tan_add_formula (Real.cos_arctan_pos 1).ne' (Real.cos_arctan_pos _).ne'
              (by rw [Real.tan_arctan, Real.tan_arctan]; norm_num),
            Real.tan_arctan, Real.tan_arctan]
          norm_num
        rw [← htan, Real.arctan_tan hsum_lo hsum_hi]
      rw [Real.arctan_one] at hsub
      exact hsub.symm
    rw [Real.arctan_neg, Real.arctan_one]; linarith
  rw [Real.arctan_neg, Real.arctan_one] at h3
  linarith

private def atanInvStep (sc m2 : ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ → ℕ × ℕ × ℤ × ℤ
  | 0, j, powM, lo, hi => (j, powM, lo, hi)
  | k + 1, j, powM, lo, hi =>
    let t : ℤ := (sc / ((2 * j + 1) * powM) : ℕ)
    let lo' := if j % 2 = 0 then lo + t else lo - (t + 1)
    let hi' := if j % 2 = 0 then hi + (t + 1) else hi - t
    atanInvStep sc m2 k (j + 1) (powM * m2) lo' hi'

private lemma atanInvLoop_add (sc m2 : ℕ) :
    ∀ (k1 k2 j powM : ℕ) (lo hi : ℤ),
      atanInvLoop sc m2 (k1 + k2) j powM lo hi =
        let st := atanInvStep sc m2 k1 j powM lo hi
        atanInvLoop sc m2 k2 st.1 st.2.1 st.2.2.1 st.2.2.2
  | 0, _, _, _, _, _ => by simp [atanInvStep]
  | k1 + 1, k2, j, powM, lo, hi => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    exact atanInvLoop_add sc m2 k1 k2 (j + 1) (powM * m2) _ _

private def a5_s1 : ℕ × ℕ × ℤ × ℤ := (20, 45474735088646411895751953125, 197395559849880758370049765194273649305219054473783745520592566958528090615597246781804308294234209135542050428859496112546906634532750566913651156010152283512657155856528905448368617013995712834, 197395559849880758370049765194273649305219054473783745520592566958528090615597246781804308294234209135542050428859496112546906634532750566913651156010152283512657155856528905448368617013995712854)
private def a5_s2 : ℕ × ℕ × ℤ × ℤ := (40, 413590306276513837435704346034981426782906055450439453125, 197395559849880758370049765194790293447585103787852101517660211649721339160107641969009378470460457621188029490781468730445614436770547854298079766464593679679968838505429946565191570408149216616, 197395559849880758370049765194790293447585103787852101517660211649721339160107641969009378470460457621188029490781468730445614436770547854298079766464593679679968838505429946565191570408149216656)
private def a5_s3 : ℕ × ℕ × ℤ × ℤ := (60, 3761581922631320025499956919111186169019729781670680068828005460090935230255126953125, 197395559849880758370049765194790293447585103787852101517688940241033969978243785732695714146144015572397833166067133596676983616676059147114473403711063225511139257063791516424088144995623266903, 197395559849880758370049765194790293447585103787852101517688940241033969978243785732695714146144015572397833166067133596676983616676059147114473403711063225511139257063791516424088144995623266963)
private def a5_s4 : ℕ × ℕ × ℤ × ℤ := (80, 34211388289180104270598866779538968048834520065344623333912799899653102604635268590982377645559608936309814453125, 197395559849880758370049765194790293447585103787852101517688940241033969978243785732697828037288044112628118073691185451805475206562932937087497581218763475779973966286246409391963711898605361252, 197395559849880758370049765194790293447585103787852101517688940241033969978243785732697828037288044112628118073691185451805475206562932937087497581218763475779973966286246409391963711898605361332)
private def a5_s5 : ℕ × ℕ × ℤ × ℤ := (100, 311150763893057085357203202689006212029512608436058356655055830739484941701769172059197241156285680847848329477756124106235802173614501953125, 197395559849880758370049765194790293447585103787852101517688940241033969978243785732697828037288044112628118073691360104456479886794239355747550114930988988979696295481711123012655629569382366775, 197395559849880758370049765194790293447585103787852101517688940241033969978243785732697828037288044112628118073691360104456479886794239355747550114930988988979696295481711123012655629569382366875)
private def a5_s6 : ℕ × ℕ × ℤ × ℤ := (120, 2829899712133347614846599778402434931463290999418480684244567153104844162060264098356103578737799406079360137280274321767463354022897892292576216277666389942169189453125, 197395559849880758370049765194790293447585103787852101517688940241033969978243785732697828037288044112628118073691360104456479886794239355747565495216303270052210747001563091241034749074730733586, 197395559849880758370049765194790293447585103787852101517688940241033969978243785732697828037288044112628118073691360104456479886794239355747565495216303270052210747001563091241034749074730733706)
private def a5_s7 : ℕ × ℕ × ℤ × ℤ := (140, 25737787947340144590694760867358444843041897906173114135932038635517930397875389629517517994261646945955000203687398623219117817124223550241151463321024402304548761577507320907898247241973876953125, 197395559849880758370049765194790293447585103787852101517688940241033969978243785732697828037288044112628118073691360104456479886794239355747565495216303270052210747001564501556006128618552663254, 197395559849880758370049765194790293447585103787852101517688940241033969978243785732697828037288044112628118073691360104456479886794239355747565495216303270052210747001564501556006128618552663394)
private def a5 : ℤ × ℤ := (197395559849880758370049765194790293447585103787852101517688940241033969978243785732697828037288044112628118073691360104456479886794239355747565495216303270052210747001564501556006128618552663254, 197395559849880758370049765194790293447585103787852101517688940241033969978243785732697828037288044112628118073691360104456479886794239355747565495216303270052210747001564501556006128618552663395)

private def a239_s1 : ℕ × ℕ × ℤ × ℤ := (15, 53744611687356061536309036414605668316817814351515114795320962625184103439, 4184076002074723864538214959285452741048065307631950827019612887181778342023093610266303071442282607895484133734424043088955135979239064361629499629044362240994006614402284898998696984092701381, 4184076002074723864538214959285452741048065307631950827019612887181778342023093610266303071442282607895484133734424043088955135979239064361629499629044362240994006614402284898998696984092701396)
private def a239_s2 : ℕ × ℕ × ℤ × ℤ := (30, 12085704123115856753055809232141788740962380775683718942751490768337292907884347044337982591681559877640656160191703203954994273142844472076366639, 4184076002074723864538214959285452741048065307631950827019612887181778341422893273782605813622909454975450666444863756052458394789311865058922127476683229951442495554676829379233570759915066102, 4184076002074723864538214959285452741048065307631950827019612887181778341422893273782605813622909454975450666444863756052458394789311865058922127476683229951442495554676829379233570759915066132)
private def a239_s3 : ℕ × ℕ × ℤ × ℤ := (45, 2717746757594727263944578265910676846396815573525477712054940891023033123339030010365105122369016398609461938708038157453459061215808457799195223317078257168277882965183934171435416184709892565810028650490652484789839, 4184076002074723864538214959285452741048065307631950827019612887181778341422893273782605813622909454975450666444863756052458394789311865058922128833092800846271962330773375947634603318473414549, 4184076002074723864538214959285452741048065307631950827019612887181778341422893273782605813622909454975450666444863756052458394789311865058922128833092800846271962330773375947634603318473414594)
private def a239 : ℤ × ℤ := (4184076002074723864538214959285452741048065307631950827019612887181778341422893273782605813622909454975450666444863756052458394789311865058922128833092800846271962330773375947634603318473414548, 4184076002074723864538214959285452741048065307631950827019612887181778341422893273782605813622909454975450666444863756052458394789311865058922128833092800846271962330773375947634603318473414594)

private lemma a5_eq : atanInvBounds Sa 5 140 = a5 := by
  have h1 : atanInvStep Sa (5 * 5) 20 0 5 0 0 = a5_s1 := by decide
  have h2 : atanInvStep Sa (5 * 5) 20 a5_s1.1 a5_s1.2.1 a5_s1.2.2.1 a5_s1.2.2.2 = a5_s2 := by decide
  have h3 : atanInvStep Sa (5 * 5) 20 a5_s2.1 a5_s2.2.1 a5_s2.2.2.1 a5_s2.2.2.2 = a5_s3 := by decide
  have h4 : atanInvStep Sa (5 * 5) 20 a5_s3.1 a5_s3.2.1 a5_s3.2.2.1 a5_s3.2.2.2 = a5_s4 := by decide
  have h5 : atanInvStep Sa (5 * 5) 20 a5_s4.1 a5_s4.2.1 a5_s4.2.2.1 a5_s4.2.2.2 = a5_s5 := by decide
  have h6 : atanInvStep Sa (5 * 5) 20 a5_s5.1 a5_s5.2.1 a5_s5.2.2.1 a5_s5.2.2.2 = a5_s6 := by decide
  have h7 : atanInvStep Sa (5 * 5) 20 a5_s6.1 a5_s6.2.1 a5_s6.2.2.1 a5_s6.2.2.2 = a5_s7 := by decide
  have hfin : atanInvLoop Sa (5 * 5) 0 a5_s7.1 a5_s7.2.1 a5_s7.2.2.1 a5_s7.2.2.2 = a5 := by decide
  dsimp [atanInvBounds]
  rw [show (140 : ℕ) = 20 + 120 by rfl, atanInvLoop_add, h1,
      show (120 : ℕ) = 20 + 100 by rfl, atanInvLoop_add, h2,
      show (100 : ℕ) = 20 + 80 by rfl, atanInvLoop_add, h3,
      show (80 : ℕ) = 20 + 60 by rfl, atanInvLoop_add, h4,
      show (60 : ℕ) = 20 + 40 by rfl, atanInvLoop_add, h5,
      show (40 : ℕ) = 20 + 20 by rfl, atanInvLoop_add, h6,
      show (20 : ℕ) = 20 + 0 by rfl, atanInvLoop_add, h7, hfin]

private lemma a239_eq : atanInvBounds Sa 239 45 = a239 := by
  have h1 : atanInvStep Sa (239 * 239) 15 0 239 0 0 = a239_s1 := by decide
  have h2 : atanInvStep Sa (239 * 239) 15 a239_s1.1 a239_s1.2.1 a239_s1.2.2.1 a239_s1.2.2.2 = a239_s2 := by decide
  have h3 : atanInvStep Sa (239 * 239) 15 a239_s2.1 a239_s2.2.1 a239_s2.2.2.1 a239_s2.2.2.2 = a239_s3 := by decide
  have hfin : atanInvLoop Sa (239 * 239) 0 a239_s3.1 a239_s3.2.1 a239_s3.2.2.1 a239_s3.2.2.2 = a239 := by decide
  dsimp [atanInvBounds]
  rw [show (45 : ℕ) = 15 + 30 by rfl, atanInvLoop_add, h1,
      show (30 : ℕ) = 15 + 15 by rfl, atanInvLoop_add, h2,
      show (15 : ℕ) = 15 + 0 by rfl, atanInvLoop_add, h3, hfin]

def piLoA : ℤ := 16 * a5.1 - 4 * a239.2
def piHiA : ℤ := 16 * a5.2 - 4 * a239.1
def piLo : ℕ := (piLoA / (SaDivS : ℤ)).toNat
def piHi : ℕ := ((piHiA + (SaDivS : ℤ) - 1) / (SaDivS : ℤ)).toNat

lemma piA_bounds : (piLoA : ℝ) / (Sa : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHiA : ℝ) / (Sa : ℝ) := by
  have h5 := atanInvBounds_sound (sc := Sa) (m := 5) (K := 140) (by decide) Sa_pos
  have h2 := atanInvBounds_sound (sc := Sa) (m := 239) (K := 45) (by decide) Sa_pos
  rw [a5_eq] at h5
  rw [a239_eq] at h2
  obtain ⟨h5l, h5h⟩ := h5
  obtain ⟨h2l, h2h⟩ := h2
  rw [machin_pi]
  dsimp only [piLoA, piHiA]
  push_cast at h5l h5h h2l h2h ⊢
  rw [sub_div, mul_div_assoc, mul_div_assoc, sub_div, mul_div_assoc, mul_div_assoc]
  constructor <;> linarith

lemma pi_bounds : (piLo : ℝ) / (S : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHi : ℝ) / (S : ℝ) := by
  obtain ⟨hl, hh⟩ := piA_bounds
  have hd_pos : 0 < SaDivS := by decide
  have hd_posZ : (0 : ℤ) < (SaDivS : ℤ) := by exact_mod_cast hd_pos
  have hdR : (0 : ℝ) < (SaDivS : ℝ) := by exact_mod_cast hd_pos
  have hpiLo_nn : 0 ≤ piLoA := by decide
  have hpiHi_nn : 0 ≤ piHiA := by decide
  have hSaR : (Sa : ℝ) = (S : ℝ) * (SaDivS : ℝ) := by exact_mod_cast Sa_eq
  constructor
  · have hcast : (piLo : ℤ) = piLoA / (SaDivS : ℤ) := by
      unfold piLo; exact Int.toNat_of_nonneg (Int.ediv_nonneg hpiLo_nn (by exact_mod_cast hd_pos.le))
    have hmul : (piLo : ℤ) * (SaDivS : ℤ) ≤ piLoA := by
      rw [hcast]; exact Int.ediv_mul_le piLoA (by exact_mod_cast hd_pos.ne')
    have h1 : (piLo : ℝ) / (S : ℝ) ≤ (piLoA : ℝ) / (Sa : ℝ) := by
      rw [hSaR, div_le_div_iff₀ S_posR (mul_pos S_posR hdR)]
      have hmulR : (piLo : ℝ) * (SaDivS : ℝ) ≤ (piLoA : ℝ) := by exact_mod_cast hmul
      linarith only [mul_le_mul_of_nonneg_right hmulR S_posR.le]
    exact h1.trans hl
  · have hcast : (piHi : ℤ) = (piHiA + (SaDivS : ℤ) - 1) / (SaDivS : ℤ) := by
      unfold piHi
      exact Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by exact_mod_cast hd_pos.le))
    have hmul : piHiA ≤ (piHi : ℤ) * (SaDivS : ℤ) := by
      rw [hcast]
      have h1 := int_ediv_mul_add_emod (piHiA + (SaDivS : ℤ) - 1) (SaDivS : ℤ)
      have h2 := Int.emod_lt_of_pos (piHiA + (SaDivS : ℤ) - 1) hd_posZ
      have h3 : (SaDivS : ℤ) * ((piHiA + (SaDivS : ℤ) - 1) / (SaDivS : ℤ)) =
          ((piHiA + (SaDivS : ℤ) - 1) / (SaDivS : ℤ)) * (SaDivS : ℤ) := Int.mul_comm _ _
      omega
    have h1 : (piHiA : ℝ) / (Sa : ℝ) ≤ (piHi : ℝ) / (S : ℝ) := by
      rw [hSaR, div_le_div_iff₀ (mul_pos S_posR hdR) S_posR]
      have hmulR : (piHiA : ℝ) ≤ (piHi : ℝ) * (SaDivS : ℝ) := by exact_mod_cast hmul
      linarith only [mul_le_mul_of_nonneg_right hmulR S_posR.le]
    exact hh.trans h1

-- Section 4: angleSum 1000 certification via normalized Gaussian product and 2^16-th root

private def cmulZ (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def gaussChunk (lo : ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, acc => acc
  | n + 1, acc => gaussChunk (lo + 1) n (cmulZ acc ((lo : ℤ), 1))

private def scaleDownCount : ℕ → ℤ × ℤ → ℕ → (ℤ × ℤ) × ℕ
  | 0, z, cnt => (z, cnt)
  | f + 1, z, cnt =>
    if (B640 : ℕ) ≤ max z.1.natAbs z.2.natAbs then
      scaleDownCount f (z.1 / (B10 : ℤ), z.2 / (B10 : ℤ)) (cnt + 1)
    else
      (z, cnt)

private def gaussNormChunks : ℕ → ℕ → ℤ × ℤ → ℕ → (ℤ × ℤ) × ℕ
  | 0, _, z, cnt => (z, cnt)
  | c + 1, lo, z, cnt =>
    let ch := gaussChunk lo 100 (1, 0)
    let p := cmulZ z ch
    let s := scaleDownCount 120 p cnt
    gaussNormChunks c (lo + 100) s.1 s.2

private def gNormRes : (ℤ × ℤ) × ℕ := gaussNormChunks 10 1 ((B630 : ℤ), 0) 0
private def gP : ℤ := 3377874378391856414142011488412520680597542116295919549866251153323922850272729299565846328184369481893090797305099577432295125925731534520600284256242663271379473383518466482307591425437875
private def gQ : ℤ := 4498349211062134958603093150419102312605326309962321106197400614327719882789161896296361947997415802341236790016807059626307702970780653741102047443915740734985858796871849901332746677563428
private def wpr : ℕ := 999999999900023438976159026313472905484426309494177158502384914634631101079677720928886806257802567610480742456958248333989083826891974635250023905771241941320565048885317691263878931593353736980
private def wqr : ℕ := 14140478140348954785017567357466011062602248043771484709949817398918919248146551620218681832583382598367147823998358766467787688845348142594986323689944552425550630247003270405110829348284261

private def toC (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma toC_cmulZ (a b : ℤ × ℤ) : toC (cmulZ a b) = toC a * toC b := by
  apply Complex.ext <;> simp [toC, cmulZ, Complex.mul_re, Complex.mul_im]

private def ApproxDir (z : ℂ) (p : ℤ × ℤ) (ε : ℝ) : Prop :=
  ∃ r θ : ℝ, 0 < r ∧ |θ| ≤ ε ∧ z = (r : ℂ) * toC p * Complex.exp (Complex.I * (θ : ℂ))

private lemma c_eq_polar_of_re_pos {z : ℂ} (hre : 0 < z.re) :
    ∃ r : ℝ, 0 < r ∧
      z = (r : ℂ) * Complex.exp (Complex.I * (Real.arctan (z.im / z.re) : ℂ)) := by
  let φ := Real.arctan (z.im / z.re)
  have hcos : 0 < Real.cos φ := Real.cos_arctan_pos _
  have htan : Real.sin φ / Real.cos φ = z.im / z.re := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  refine ⟨z.re / Real.cos φ, div_pos hre hcos, ?_⟩
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]
  apply Complex.ext
  · rw [show ((z.re / Real.cos φ : ℝ) : ℂ) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) =
      (((z.re / Real.cos φ) * Real.cos φ : ℝ) : ℂ) + (((z.re / Real.cos φ) * Real.sin φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    exact (div_mul_cancel₀ z.re hcos.ne').symm |> fun h => by linarith
  · rw [show ((z.re / Real.cos φ : ℝ) : ℂ) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) =
      (((z.re / Real.cos φ) * Real.cos φ : ℝ) : ℂ) + (((z.re / Real.cos φ) * Real.sin φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    have hsin : Real.sin φ = (z.im / z.re) * Real.cos φ := (div_eq_iff hcos.ne').mp htan
    rw [hsin]; field_simp [hcos.ne', hre.ne']

private lemma div_B10_step_dir (p : ℤ × ℤ) (hbig : B640 ≤ max p.1.natAbs p.2.natAbs) :
    let q : ℤ × ℤ := (p.1 / (B10 : ℤ), p.2 / (B10 : ℤ))
    ∃ r φ : ℝ, 0 < r ∧ |φ| ≤ 4 / (B630 : ℝ) ∧
      toC p = (r : ℂ) * toC q * Complex.exp (Complex.I * (φ : ℂ)) := by
  intro q
  have hd : (0 : ℤ) < (B10 : ℤ) := by decide
  have hdR : (0 : ℝ) < (B10 : ℝ) := by norm_num [B10]
  have hB640_eq : B640 = B630 * B10 := by decide
  have hnat_div_ge : ∀ a : ℤ, B640 ≤ a.natAbs → B630 ≤ (a / (B10 : ℤ)).natAbs := by
    intro a ha
    have h1 := int_ediv_mul_add_emod a (B10 : ℤ)
    have h2 := Int.emod_lt_of_pos a hd
    have h3 := Int.emod_nonneg a hd.ne'
    have h4 : (B630 : ℤ) * (B10 : ℤ) ≤ |a| := by
      have : (B640 : ℤ) ≤ (a.natAbs : ℤ) := by exact_mod_cast ha
      rw [Int.natCast_natAbs, hB640_eq, Nat.cast_mul] at this; exact this
    have : (B630 : ℤ) ≤ |(a / (B10 : ℤ))| := by
      rcases le_or_gt 0 a with h | h
      · rw [abs_of_nonneg h] at h4
        have hq : 0 ≤ a / (B10 : ℤ) := Int.ediv_nonneg h hd.le
        rw [abs_of_nonneg hq]; nlinarith
      · rw [abs_of_neg h] at h4
        have hq : a / (B10 : ℤ) ≤ 0 := by
          have := int_ediv_mul_add_emod a (B10 : ℤ)
          have := Int.emod_nonneg a hd.ne'
          nlinarith
        rw [abs_of_nonpos hq]; nlinarith
    rwa [← Int.natCast_natAbs, Int.ofNat_le] at this
  have hq_big : (B630 : ℝ) ≤ max |(q.1 : ℝ)| |(q.2 : ℝ)| := by
    have hnat : B630 ≤ max q.1.natAbs q.2.natAbs := by
      rcases le_max_iff.mp hbig with h1 | h2
      · exact (hnat_div_ge p.1 h1).trans (le_max_left _ _)
      · exact (hnat_div_ge p.2 h2).trans (le_max_right _ _)
    have hR : (B630 : ℝ) ≤ ((max q.1.natAbs q.2.natAbs : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_max, natCast_natAbs_R, natCast_natAbs_R] at hR
  have herr : ∀ a : ℤ, 0 ≤ (a : ℝ) / (B10 : ℝ) - ((a / (B10 : ℤ) : ℤ) : ℝ) ∧
      (a : ℝ) / (B10 : ℝ) - ((a / (B10 : ℤ) : ℤ) : ℝ) ≤ 1 := by
    intro a
    have h1 := int_ediv_mul_add_emod a (B10 : ℤ)
    have h2 := Int.emod_lt_of_pos a hd
    have h3 := Int.emod_nonneg a hd.ne'
    have h1R : (B10 : ℝ) * ((a / (B10 : ℤ) : ℤ) : ℝ) + ((a % (B10 : ℤ) : ℤ) : ℝ) = (a : ℝ) := by
      exact_mod_cast h1
    have h2R : ((a % (B10 : ℤ) : ℤ) : ℝ) ≤ (B10 : ℝ) := by exact_mod_cast h2.le
    have h3R : 0 ≤ ((a % (B10 : ℤ) : ℤ) : ℝ) := by exact_mod_cast h3
    constructor
    · rw [sub_nonneg, le_div_iff₀ hdR]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hdR]; linarith
  let u : ℂ := ((p.1 : ℝ) / (B10 : ℝ) : ℝ) + (((p.2 : ℝ) / (B10 : ℝ) : ℝ) : ℂ) * Complex.I
  let w : ℂ := toC q
  let δr : ℝ := (p.1 : ℝ) / (B10 : ℝ) - (q.1 : ℝ)
  let δi : ℝ := (p.2 : ℝ) / (B10 : ℝ) - (q.2 : ℝ)
  obtain ⟨hδr0, hδr1⟩ := herr p.1
  obtain ⟨hδi0, hδi1⟩ := herr p.2
  have hM0_ge4 : (4 : ℝ) ≤ max |(q.1 : ℝ)| |(q.2 : ℝ)| := by
    have : (4 : ℝ) ≤ (B630 : ℝ) := by exact_mod_cast (by decide : 4 ≤ B630)
    exact this.trans hq_big
  let M0 : ℝ := max |(q.1 : ℝ)| |(q.2 : ℝ)|
  have hsq_ge : M0 ^ 2 ≤ (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 := by
    rcases le_total |(q.1 : ℝ)| |(q.2 : ℝ)| with h | h
    · have : M0 = |(q.2 : ℝ)| := max_eq_right h
      rw [this, sq_abs]; linarith only [sq_nonneg (q.1 : ℝ)]
    · have : M0 = |(q.1 : ℝ)| := max_eq_left h
      rw [this, sq_abs]; linarith only [sq_nonneg (q.2 : ℝ)]
  have hre_uw : (u * starRingEnd ℂ w).re = (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 + δr * (q.1 : ℝ) + δi * (q.2 : ℝ) := by
    simp [u, w, toC, δr, δi, Complex.mul_re]; ring
  have him_uw : (u * starRingEnd ℂ w).im = δi * (q.1 : ℝ) - δr * (q.2 : ℝ) := by
    simp [u, w, toC, δr, δi, Complex.mul_im]; ring
  have hδsum_re : |δr * (q.1 : ℝ) + δi * (q.2 : ℝ)| ≤ 2 * M0 := by
    calc |δr * (q.1 : ℝ) + δi * (q.2 : ℝ)|
        ≤ |δr * (q.1 : ℝ)| + |δi * (q.2 : ℝ)| := abs_add_le _ _
      _ = δr * |(q.1 : ℝ)| + δi * |(q.2 : ℝ)| := by rw [abs_mul, abs_mul, abs_of_nonneg hδr0, abs_of_nonneg hδi0]
      _ ≤ 1 * M0 + 1 * M0 := by
          apply add_le_add <;> apply mul_le_mul <;>
            first | exact hδr1 | exact hδi1 | exact le_max_left _ _ | exact le_max_right _ _ | exact abs_nonneg _ | norm_num
      _ = 2 * M0 := by ring
  have hδsum_im : |δi * (q.1 : ℝ) - δr * (q.2 : ℝ)| ≤ 2 * M0 := by
    calc |δi * (q.1 : ℝ) - δr * (q.2 : ℝ)|
        ≤ |δi * (q.1 : ℝ)| + |δr * (q.2 : ℝ)| := abs_sub _ _
      _ = δi * |(q.1 : ℝ)| + δr * |(q.2 : ℝ)| := by rw [abs_mul, abs_mul, abs_of_nonneg hδi0, abs_of_nonneg hδr0]
      _ ≤ 1 * M0 + 1 * M0 := by
          apply add_le_add <;> apply mul_le_mul <;>
            first | exact hδr1 | exact hδi1 | exact le_max_left _ _ | exact le_max_right _ _ | exact abs_nonneg _ | norm_num
      _ = 2 * M0 := by ring
  have hre_ge : M0 ^ 2 / 2 ≤ (u * starRingEnd ℂ w).re := by
    have := (abs_le.mp hδsum_re).1; linarith [hre_uw, hsq_ge, show 2 * M0 ≤ M0 ^ 2 / 2 by nlinarith]
  have hre_pos : 0 < (u * starRingEnd ℂ w).re := by nlinarith
  obtain ⟨r0, hr0, hpol⟩ := c_eq_polar_of_re_pos hre_pos
  let φ := Real.arctan ((u * starRingEnd ℂ w).im / (u * starRingEnd ℂ w).re)
  have hφ_bd : |φ| ≤ 4 / (B630 : ℝ) := by
    have htan_bd : |(u * starRingEnd ℂ w).im / (u * starRingEnd ℂ w).re| ≤ 4 / M0 := by
      rw [abs_div, abs_of_pos hre_pos, div_le_div_iff₀ hre_pos (by linarith)]
      have h1 : |(u * starRingEnd ℂ w).im| ≤ 2 * M0 := by rwa [him_uw]
      nlinarith
    have h4M : 4 / M0 ≤ 4 / (B630 : ℝ) := by gcongr; exact B630_posR
    have hat : |φ| ≤ |(u * starRingEnd ℂ w).im / (u * starRingEnd ℂ w).re| := by
      have up : ∀ {t : ℝ}, 0 ≤ t → Real.arctan t ≤ t := fun {t} ht => by
        simpa only [Real.tan_arctan] using
          Real.le_tan (Real.arctan_nonneg.mpr ht) (Real.arctan_lt_pi_div_two t)
      let t := (u * starRingEnd ℂ w).im / (u * starRingEnd ℂ w).re
      rcases le_or_gt 0 t with h | h
      · change |Real.arctan t| ≤ |t|
        rw [abs_of_nonneg (Real.arctan_nonneg.mpr h), abs_of_nonneg h]; exact up h
      · change |Real.arctan t| ≤ |t|
        rw [abs_of_nonpos (Real.arctan_le_zero.mpr h.le), abs_of_nonpos h.le]
        have := up (neg_nonneg.mpr h.le)
        rw [Real.arctan_neg] at this; exact this
    exact hat.trans (htan_bd.trans h4M)
  have hw2_pos : 0 < (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 := by nlinarith only [hsq_ge, hM0_ge4]
  have hw_mul : w * starRingEnd ℂ w = (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]; simp only [w, toC, map_add, map_mul, Complex.conj_I,
        map_intCast, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im]; ring
    · rw [Complex.ofReal_im]; simp only [w, toC, map_add, map_mul, Complex.conj_I,
        map_intCast, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im]; ring
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hw_mul
    have := congrArg Complex.re hw_mul
    rw [Complex.zero_re, Complex.ofReal_re] at this; linarith
  have hpu : toC p = ((B10 : ℝ) : ℂ) * u := by
    apply Complex.ext <;> simp [u, toC, Complex.mul_re, Complex.mul_im, mul_div_cancel₀ _ hdR.ne']
  have hu_eq : u = ((r0 / ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) : ℝ) : ℂ) * w * Complex.exp (Complex.I * (φ : ℂ)) := by
    have h1 : (u * starRingEnd ℂ w) * w = ((r0 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) * w :=
      congrArg (· * w) hpol
    have h2 : u * (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ) : ℂ) =
        (r0 : ℂ) * w * Complex.exp (Complex.I * (φ : ℂ)) := by
      calc u * (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ) : ℂ)
          = u * (w * starRingEnd ℂ w) := by rw [hw_mul]
        _ = (u * starRingEnd ℂ w) * w := by ring
        _ = (r0 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * w := h1
        _ = (r0 : ℂ) * w * Complex.exp (Complex.I * (φ : ℂ)) := by ring
    have hw2_ne : (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw2_pos.ne'
    calc u = u * (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ) : ℂ) / (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ) : ℂ) := by
            rw [mul_div_cancel_right₀ _ hw2_ne]
      _ = (r0 : ℂ) * w * Complex.exp (Complex.I * (φ : ℂ)) / (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ) : ℂ) := by rw [h2]
      _ = ((r0 / ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) : ℝ) : ℂ) * w * Complex.exp (Complex.I * (φ : ℂ)) := by
            push_cast; ring
  refine ⟨(B10 : ℝ) * (r0 / ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)), φ, by positivity, hφ_bd, ?_⟩
  rw [hpu, hu_eq]; push_cast; ring

private lemma scaleDownCount_sound :
    ∀ (f : ℕ) (z : ℂ) (p : ℤ × ℤ) (cnt : ℕ) (ε : ℝ),
      ApproxDir z p ε →
      let res := scaleDownCount f p cnt
      cnt ≤ res.2 ∧ ApproxDir z res.1 (ε + ((res.2 - cnt : ℕ) : ℝ) * (4 / (B630 : ℝ)))
  | 0, _, _, cnt, _, h => by simpa [scaleDownCount] using h
  | f + 1, z, p, cnt, ε, h => by
    dsimp only [scaleDownCount]
    by_cases hbig : B640 ≤ max p.1.natAbs p.2.natAbs
    · simp only [hbig, ↓reduceIte]
      obtain ⟨r1, θ1, hr1, hθ1, hz1⟩ := h
      obtain ⟨r2, φ, hr2, hφ, hp2⟩ := div_B10_step_dir p hbig
      have hstep : ApproxDir z (p.1 / (B10 : ℤ), p.2 / (B10 : ℤ)) (ε + 4 / (B630 : ℝ)) := by
        refine ⟨r1 * r2, θ1 + φ, mul_pos hr1 hr2, ?_, ?_⟩
        · calc |θ1 + φ| ≤ |θ1| + |φ| := abs_add_le _ _
            _ ≤ ε + 4 / (B630 : ℝ) := add_le_add hθ1 hφ
        · rw [hz1, hp2]; push_cast
          rw [mul_add, Complex.exp_add]; ring
      obtain ⟨hcnt, hres⟩ := scaleDownCount_sound f z _ (cnt + 1) (ε + 4 / (B630 : ℝ)) hstep
      refine ⟨by omega, ?_⟩
      obtain ⟨r, θ, hr, hθ, hz⟩ := hres
      refine ⟨r, θ, hr, hθ.trans_eq ?_, hz⟩
      have hsub : ((scaleDownCount f (p.1 / (B10 : ℤ), p.2 / (B10 : ℤ)) (cnt + 1)).2 - cnt : ℕ) =
          ((scaleDownCount f (p.1 / (B10 : ℤ), p.2 / (B10 : ℤ)) (cnt + 1)).2 - (cnt + 1)) + 1 := by omega
      rw [hsub]; push_cast; ring
    · simp only [hbig, ↓reduceIte]
      exact ⟨le_rfl, by simpa using h⟩

private lemma gaussChunk_eq_prod (lo : ℕ) :
    ∀ (n : ℕ) (acc : ℤ × ℤ),
      toC (gaussChunk lo n acc) = toC acc * ∏ k ∈ Ico lo (lo + n), ((k : ℂ) + Complex.I)
  | 0, acc => by simp [gaussChunk]
  | n + 1, acc => by
    have hsplit : Ico lo (lo + (n + 1)) = insert lo (Ico (lo + 1) (lo + 1 + n)) := by
      ext k; simp only [mem_Ico, mem_insert]; omega
    have hnotin : lo ∉ Ico (lo + 1) (lo + 1 + n) := by simp
    rw [gaussChunk, gaussChunk_eq_prod (lo + 1) n, hsplit, prod_insert hnotin, toC_cmulZ]
    simp [toC]; ring

private lemma prod_Icc_polar :
    ∀ (n : ℕ), ∃ r : ℝ, 0 < r ∧
      ∏ k ∈ Icc 1 n, ((k : ℂ) + Complex.I) =
        (r : ℂ) * Complex.exp (Complex.I * (Arxiv.«2607.05739».angleSum n : ℂ))
  | 0 => ⟨1, zero_lt_one, by simp [Arxiv.«2607.05739».angleSum]⟩
  | n + 1 => by
    obtain ⟨r, hr, hih⟩ := prod_Icc_polar n
    have hre_pos : (0 : ℝ) < (((n + 1 : ℕ) : ℂ) + Complex.I).re := by
      simp; positivity
    obtain ⟨r1, hr1, hpol⟩ := c_eq_polar_of_re_pos hre_pos
    have htan : ((((n + 1 : ℕ) : ℂ) + Complex.I).im) / ((((n + 1 : ℕ) : ℂ) + Complex.I).re) =
        1 / ((n + 1 : ℕ) : ℝ) := by simp
    rw [htan] at hpol
    refine ⟨r * r1, mul_pos hr hr1, ?_⟩
    rw [prod_Icc_succ_top (by omega), hih, hpol]
    have hang : Arxiv.«2607.05739».angleSum (n + 1) =
        Arxiv.«2607.05739».angleSum n + Real.arctan (1 / ((n + 1 : ℕ) : ℝ)) := by
      simp [Arxiv.«2607.05739».angleSum, sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rw [hang]; push_cast; rw [mul_add, Complex.exp_add]; ring

private lemma gaussNormChunks_sound :
    ∀ (c lo : ℕ) (p : ℤ × ℤ) (cnt : ℕ) (ε : ℝ) (z : ℂ),
      ApproxDir z p ε →
      let res := gaussNormChunks c lo p cnt
      cnt ≤ res.2 ∧
        ApproxDir (z * ∏ k ∈ Ico lo (lo + 100 * c), ((k : ℂ) + Complex.I))
          res.1 (ε + ((res.2 - cnt : ℕ) : ℝ) * (4 / (B630 : ℝ)))
  | 0, _, _, cnt, _, _, h => by simpa [gaussNormChunks] using h
  | c + 1, lo, p, cnt, ε, z, h => by
    dsimp only [gaussNormChunks]
    have hch_eq := gaussChunk_eq_prod lo 100 (1, 0)
    have h1 : toC (1, 0) = 1 := by simp [toC]
    rw [h1, one_mul] at hch_eq
    have hmul : ApproxDir (z * ∏ k ∈ Ico lo (lo + 100), ((k : ℂ) + Complex.I))
        (cmulZ p (gaussChunk lo 100 (1, 0))) ε := by
      obtain ⟨r, θ, hr, hθ, hz⟩ := h
      exact ⟨r, θ, hr, hθ, by rw [hz, ← hch_eq, toC_cmulZ]; ring⟩
    obtain ⟨hcnt1, hsd⟩ := scaleDownCount_sound 120 _ _ cnt ε hmul
    obtain ⟨hcnt2, hres⟩ := gaussNormChunks_sound c (lo + 100) _ _ _ _ hsd
    refine ⟨le_trans hcnt1 hcnt2, ?_⟩
    have hsplit : Ico lo (lo + 100 * (c + 1)) = Ico lo (lo + 100) ∪ Ico (lo + 100) (lo + 100 + 100 * c) := by
      ext k; simp only [mem_Ico, mem_union]; omega
    have hdisj : Disjoint (Ico lo (lo + 100)) (Ico (lo + 100) (lo + 100 + 100 * c)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_Ico] at h1 h2; omega
    rw [hsplit, prod_union hdisj, ← mul_assoc]
    obtain ⟨r, θ, hr, hθ, hz⟩ := hres
    refine ⟨r, θ, hr, hθ.trans_eq ?_, hz⟩
    have hsub : ((gaussNormChunks c (lo + 100)
        (scaleDownCount 120 (cmulZ p (gaussChunk lo 100 (1, 0))) cnt).1
        (scaleDownCount 120 (cmulZ p (gaussChunk lo 100 (1, 0))) cnt).2).2 - cnt : ℕ) =
      ((scaleDownCount 120 (cmulZ p (gaussChunk lo 100 (1, 0))) cnt).2 - cnt) +
      ((gaussNormChunks c (lo + 100)
        (scaleDownCount 120 (cmulZ p (gaussChunk lo 100 (1, 0))) cnt).1
        (scaleDownCount 120 (cmulZ p (gaussChunk lo 100 (1, 0))) cnt).2).2 -
        (scaleDownCount 120 (cmulZ p (gaussChunk lo 100 (1, 0))) cnt).2) := by omega
    rw [hsub]; push_cast; ring

private lemma angleSum_1000_crude :
    (62 / 10 : ℝ) < Arxiv.«2607.05739».angleSum 1000 ∧
    Arxiv.«2607.05739».angleSum 1000 < (82 / 10 : ℝ) := by
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hc_hi : c ≤ 32 / 100 := by
    obtain ⟨_, hw_hi⟩ := ArctanPhase45.phase_offset_approx (n := 1000000) le_rfl
    obtain ⟨h8_lo, _⟩ := ArctanR1H2R2H2Tail.phaseConst_eighth_order_bounds 1000000 (by decide)
    dsimp only at h8_lo
    have hSpos : (0 : ℝ) < ((10 ^ 52 : ℕ) : ℝ) := by positivity
    have hw_hi' : Arxiv.«2607.05739».angleSum 1000000 - Real.log ((1000000 : ℝ) + 1 / 2) -
        5 / (24 * ((1000000 : ℝ) + 1 / 2) ^ 2) ≤ (31 / 100 : ℝ) := by
      have h1 : (3016403204675331978875316577968965406598997740986476 : ℝ) +
          ((10 ^ 52 : ℕ) : ℝ) * (1 / (8 * (1000000 : ℝ) ^ 4)) ≤ ((10 ^ 52 : ℕ) : ℝ) * (31 / 100) := by
        norm_num
      exact le_of_mul_le_mul_left (hw_hi.trans h1) hSpos
    have h2 : -(1 / 100 : ℝ) ≤ -(19 / (192 * ((1000000 : ℝ) + 1 / 2) ^ 4)) +
        755 / (8064 * ((1000000 : ℝ) + 1 / 2) ^ 6) - 1 / (4 * (1000000 : ℝ) ^ 8) := by norm_num
    linarith only [hw_hi', h8_lo, h2]
  have hc_lo : (29 / 100 : ℝ) ≤ c := by
    obtain ⟨hw_lo, _⟩ := ArctanPhase45.phase_offset_approx (n := 1000000) le_rfl
    obtain ⟨_, h8_hi⟩ := ArctanR1H2R2H2Tail.phaseConst_eighth_order_bounds 1000000 (by decide)
    dsimp only at h8_hi
    have hSpos : (0 : ℝ) < ((10 ^ 52 : ℕ) : ℝ) := by positivity
    have hw_lo' : (30 / 100 : ℝ) ≤ Arxiv.«2607.05739».angleSum 1000000 - Real.log ((1000000 : ℝ) + 1 / 2) -
        5 / (24 * ((1000000 : ℝ) + 1 / 2) ^ 2) := by
      have h1 : ((10 ^ 52 : ℕ) : ℝ) * (30 / 100) ≤
          (3016403204675331978875316577968965406598997739391374 : ℝ) -
          ((10 ^ 52 : ℕ) : ℝ) * (1 / (8 * (1000000 : ℝ) ^ 4)) := by norm_num
      exact le_of_mul_le_mul_left (h1.trans hw_lo) hSpos
    have h2 : -(19 / (192 * ((1000000 : ℝ) + 1 / 2) ^ 4)) +
        755 / (8064 * ((1000000 : ℝ) + 1 / 2) ^ 6) ≤ (1 / 100 : ℝ) := by norm_num
    linarith only [hw_lo', h8_hi, h2]
  obtain ⟨h1000_lo, h1000_hi⟩ := ArctanR1H2R2H2Tail.phaseConst_eighth_order_bounds 1000 (by decide)
  dsimp only at h1000_lo h1000_hi
  have hln_lo : (62 / 10 : ℝ) < Real.log ((1000 : ℝ) + 1 / 2) := by
    have h1 : (2 : ℝ) ^ 9 ≤ (1000 : ℝ) + 1 / 2 := by norm_num
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    linarith [h2, Real.log_two_gt_d9]
  have hln_hi : Real.log ((1000 : ℝ) + 1 / 2) < (7 : ℝ) := by
    have h1 : (1000 : ℝ) + 1 / 2 ≤ (2 : ℝ) ^ 10 := by norm_num
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    linarith [h2, Real.log_two_lt_d9]
  have hrem_lo : (0 : ℝ) ≤ 5 / (24 * ((1000 : ℝ) + 1 / 2) ^ 2) -
      19 / (192 * ((1000 : ℝ) + 1 / 2) ^ 4) + 755 / (8064 * ((1000 : ℝ) + 1 / 2) ^ 6) -
      1 / (4 * (1000 : ℝ) ^ 8) := by norm_num
  have hrem_hi : 5 / (24 * ((1000 : ℝ) + 1 / 2) ^ 2) -
      19 / (192 * ((1000 : ℝ) + 1 / 2) ^ 4) + 755 / (8064 * ((1000 : ℝ) + 1 / 2) ^ 6) ≤ (1 / 10 : ℝ) := by
    norm_num
  constructor <;> linarith only [hc_lo, hc_hi, h1000_lo, h1000_hi, hln_lo, hln_hi, hrem_lo, hrem_hi]

private def w16 : ℕ × ℕ × ℕ × ℕ := cmulSqPos Sa 16 wpr wpr wqr wqr
private def awRes : ℤ × ℤ := atanRatBounds Sa wqr wpr 24
private def dotLoA : ℤ := gP * (w16.1 : ℤ) + gQ * (w16.2.2.1 : ℤ)
private def crsLoA : ℤ := gQ * (w16.1 : ℤ) - gP * (w16.2.2.2 : ℤ)
private def crsHiA : ℤ := gQ * (w16.2.1 : ℤ) - gP * (w16.2.2.1 : ℤ)
private def epsHiA : ℕ := max crsLoA.natAbs crsHiA.natAbs
private def epsSaA : ℕ := (epsHiA * Sa) / dotLoA.toNat + 1
private def angErrA : ℤ := ((10 ^ 10 + epsSaA : ℕ) : ℤ)
private def angLoA : ℤ := 2 * piLoA + 65536 * awRes.1 - angErrA
private def angHiA : ℤ := 2 * piHiA + 65536 * awRes.2 + angErrA

private lemma exp_I_pos_real_iff {α : ℝ} (h : ∃ r : ℝ, 0 < r ∧ Complex.exp (Complex.I * (α : ℂ)) = (r : ℂ)) :
    ∃ m : ℤ, α = (m : ℝ) * (2 * Real.pi) := by
  obtain ⟨r, hr, heq⟩ := h
  rw [mul_comm, Complex.exp_mul_I] at heq
  have hre : Real.cos α = r := by
    have := congrArg Complex.re heq
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero] at this
    exact this
  have him : Real.sin α = 0 := by
    have := congrArg Complex.im heq
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero, zero_add] at this
    exact this
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp him
  have hcos_pos : 0 < Real.cos α := by linarith
  rw [← hk] at hcos_pos
  have heven : Even k := by
    by_contra hodd
    have ho : Odd k := Int.not_even_iff_odd.mp hodd
    rw [Real.cos_int_mul_pi] at hcos_pos
    have : (-1 : ℝ) ^ k = -1 := by
      obtain ⟨t, rfl⟩ := ho
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one,
        show (2 : ℤ) * t = 2 * t from rfl, zpow_mul,
        show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
    linarith
  obtain ⟨m, rfl⟩ := heven
  exact ⟨m, by rw [← hk]; push_cast; ring⟩

private lemma gaussChunk_add (lo : ℕ) :
    ∀ (n1 n2 : ℕ) (acc : ℤ × ℤ),
      gaussChunk lo (n1 + n2) acc = gaussChunk (lo + n1) n2 (gaussChunk lo n1 acc)
  | 0, _, _ => by simp [gaussChunk]
  | n1 + 1, n2, acc => by
    rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega, gaussChunk,
      gaussChunk_add (lo + 1) n1 n2, gaussChunk]
    rw [show lo + 1 + n1 = lo + (n1 + 1) by omega]

private lemma scaleDownCount_add :
    ∀ (f1 f2 : ℕ) (z : ℤ × ℤ) (cnt : ℕ),
      scaleDownCount (f1 + f2) z cnt =
        let s := scaleDownCount f1 z cnt
        scaleDownCount f2 s.1 s.2
  | 0, f2, z, cnt => by simp [scaleDownCount]
  | f1 + 1, f2, z, cnt => by
    rw [show f1 + 1 + f2 = (f1 + f2) + 1 by omega, scaleDownCount, scaleDownCount]
    by_cases h : B640 ≤ max z.1.natAbs z.2.natAbs
    · simp only [h, ↓reduceIte]; exact scaleDownCount_add f1 f2 _ (cnt + 1)
    · simp only [h, ↓reduceIte]; cases f2 <;> simp [scaleDownCount, h]

private def gn_s1 : (ℤ × ℤ) × ℕ := ((45786990875286474025925368415901841928452426267616582343861016411392698244237674246564642334210836182120074820641842346145360111713548490949254962666862140998780190720000000000000000000000000, -226537774060843694959198638493501422225317735333590390019665079388873144608477805895514901953953219913919662746426925956203073009096208603558255439189089375120544235520000000000000000000000000), 52)
private def gn_s2 : (ℤ × ℤ) × ℕ := ((275858664076122733229263585398971019550533074281085973469699907308606712457296741891955248383090057906014753538673889934417248002871895434346269725420069644465472555942495996385725989990518643, -223407478022761850141198460006282534008981998636707705222335651437587603368911876735077268701858219853710449512214118565518633207014764189841464311396119276206047362905018002332053287539200897), 124)
private def gn_s3 : (ℤ × ℤ) × ℕ := ((19893510607909028845902503047059870227825541921180237785890983605207476176045680517551152603737148800290603493658892548683687523864022840152968155402968578282323921777016455477148034833386012, -5636449676184618018593591124183662435787346299847498080470806194996914955269612518867045943612727011145778121963142245042563126553089231772334835322662602650084311118453062212635489829768989), 204)
private def gn_s4 : (ℤ × ℤ) × ℕ := ((590264961076654405790731977152998075031221777883948956614632059266275036673580621816508115941388906242792170069616097213341519854931871645846422777644692876793488573434790223374051414577229512, 6593580256558456362913989147353283702427122908637930931733480094885154564289425587578435957400435145016803907340354880948176841718883801584779086363950566250255920553554193083127809081132351), 288)
private def gn_s5 : (ℤ × ℤ) × ℕ := ((1357606150541058129000329282174276996213099145071780186512703583314871877624554305085475333588002454217956433800570908751801783899123053089298236278924981725280534424819677034514892576958184489, 323699033513351150414810318449771806412953912060282903002122712776224683066061279793650160999862022090215267669716360371127394999044752549204828151081764782710624928345060379387296411272831614), 376)
private def gn_s6 : (ℤ × ℤ) × ℕ := ((1529952824488010571710458330647010485136278320270344542791430385225173504881404636063807540870615516741980128409126192864671313870531291364357486255216966503387191276313213713943779681872324550, 676306800109139202578284979754735857111961015280740954602418424119696990576019866656669340426095576511227823796713143845920135557686712851585477477279344587807720491919727754559114360293150386), 467)
private def gn_s7 : (ℤ × ℤ) × ℕ := ((28998581049561994425107653701314040455610949440387273109659197318592683859850554776253297776054733214358876546786435126193780020700553066056338809396964212705716796073671217798656806988320518, 18597400194323429409619321556463623491078534127693484202905546266446402670139916276750961415761540330641238917786493749085419709385612846307514940986011838181097393079202856697422399599321441), 561)
private def gn_s8 : (ℤ × ℤ) × ℕ := ((878713529958872327184141681760603404856555126768006376142793556595068824910442385835960750585801497285563553936329258449360890051722679576341339451839051522014012284107649898200683940412032626, 745693140407048622885413630508859690660947796683367382486596909716763842879234443796730480377839131808970115422281223939498873570386793407259855146131006518606362257418450997002714251758385713), 656)
private def gn_s9 : (ℤ × ℤ) × ℕ := ((6728643316319020615808666181206481249584847112538113827670028968559104929737023628451380610469074637896108449918418791412302541916043795820880018385038394606409888899503690138305261212598195, 7231528359863297462952671753975419355280358667015432346525421076626953337061450657990345448953079263043871786720876918178405116720573147811399999256787299074399277443099742399423386977902592), 754)
private def gn_s10 : (ℤ × ℤ) × ℕ := ((3377874378391856414142011488412520680597542116295919549866251153323922850272729299565846328184369481893090797305099577432295125925731534520600284256242663271379473383518466482307591425437875, 4498349211062134958603093150419102312605326309962321106197400614327719882789161896296361947997415802341236790016807059626307702970780653741102047443915740734985858796871849901332746677563428), 853)

private lemma gaussChunk100_eq (lo : ℕ) :
    gaussChunk lo 100 (1, 0) =
      gaussChunk (lo + 75) 25 (gaussChunk (lo + 50) 25 (gaussChunk (lo + 25) 25 (gaussChunk lo 25 (1, 0)))) := by
  rw [show (100 : ℕ) = 75 + 25 by rfl, gaussChunk_add,
      show (75 : ℕ) = 50 + 25 by rfl, gaussChunk_add,
      show (50 : ℕ) = 25 + 25 by rfl, gaussChunk_add]

private lemma scaleDown120_eq (z : ℤ × ℤ) (cnt : ℕ) :
    scaleDownCount 120 z cnt =
      let s1 := scaleDownCount 24 z cnt
      let s2 := scaleDownCount 24 s1.1 s1.2
      let s3 := scaleDownCount 24 s2.1 s2.2
      let s4 := scaleDownCount 24 s3.1 s3.2
      scaleDownCount 24 s4.1 s4.2 := by
  rw [show (120 : ℕ) = 24 + 96 by rfl, scaleDownCount_add,
      show (96 : ℕ) = 24 + 72 by rfl, scaleDownCount_add,
      show (72 : ℕ) = 24 + 48 by rfl, scaleDownCount_add,
      show (48 : ℕ) = 24 + 24 by rfl, scaleDownCount_add]

private lemma gn_step_1 : scaleDownCount 120 (cmulZ ((B630 : ℤ), 0) (gaussChunk 1 100 (1, 0))) 0 = gn_s1 := by
  rw [gaussChunk100_eq, scaleDown120_eq]
  have hc1 : gaussChunk 1 25 (1, 0) = (-26871320112876791123000000, -11330815154097786035000000) := by decide
  have hc2 : gaussChunk (1 + 25) 25 (-26871320112876791123000000, -11330815154097786035000000) = (-27106795732155002233966196141007425988681442646617463000000000000, -50980288938637214805141992508523241722616583892655205000000000000) := by decide
  have hc3 : gaussChunk (1 + 50) 25 (-27106795732155002233966196141007425988681442646617463000000000000, -50980288938637214805141992508523241722616583892655205000000000000) = (-4086017598045014517629709132840818499833262755313218460658120888379028657255231554277844680000000000000000000, -47075864858953127610624320003215355592568412087530106471138407902379429068836688121667561270000000000000000000) := by decide
  have hc4 : gaussChunk (1 + 75) 25 (-4086017598045014517629709132840818499833262755313218460658120888379028657255231554277844680000000000000000000, -47075864858953127610624320003215355592568412087530106471138407902379429068836688121667561270000000000000000000) = (35273014716039741750066294110624853824259937444672055431615334120351823384470379747466174058990200529358926952041836481744041422335030000000000000000000000000, -174518353039443559285350286698223067600115013700924083391014703342056515353847995658533612827705407175042927370860210576223118290951480000000000000000000000000) := by decide
  rw [hc1, hc2, hc3, hc4]; dsimp only
  have hs1 : scaleDownCount 24 (cmulZ ((B630 : ℤ), 0) (35273014716039741750066294110624853824259937444672055431615334120351823384470379747466174058990200529358926952041836481744041422335030000000000000000000000000, -174518353039443559285350286698223067600115013700924083391014703342056515353847995658533612827705407175042927370860210576223118290951480000000000000000000000000)) 0 = ((88948962842042339589007510438565078109793322463585696329612787332083257203341217371146150178970667108725097658360331551951210999498648015167639060317392737829990046583296369491255389951859444520043464638431896215737154009937234932916874785590052126720000000000000000000000000, -440087886582061722738489628634121397470344421183024722751369971435320019445332127761971208368424349624446560662478896276780955113632459398128024902205564500555058972854343772419549872583905434453022707740382162817907728184473420791302384734833234411520000000000000000000000000), 24) := by decide
  rw [hs1]; dsimp only
  have hs2 : scaleDownCount 24 (88948962842042339589007510438565078109793322463585696329612787332083257203341217371146150178970667108725097658360331551951210999498648015167639060317392737829990046583296369491255389951859444520043464638431896215737154009937234932916874785590052126720000000000000000000000000, -440087886582061722738489628634121397470344421183024722751369971435320019445332127761971208368424349624446560662478896276780955113632459398128024902205564500555058972854343772419549872583905434453022707740382162817907728184473420791302384734833234411520000000000000000000000000) 24 = ((50343328868251090066560745851660732781789374134083728648748567515200235717682542423064724268895396702980920652730823323105851735539864905916723727416287702663757233928970929438720000000000000000000000000, -249080916710389960708494900914512721148730167415437920100952656089204178530839270569746559225056147825710306986816816085940666088644742776288393303585601440297936268615608717803520000000000000000000000000), 48) := by decide
  rw [hs2]; dsimp only
  have hs3 : scaleDownCount 24 (50343328868251090066560745851660732781789374134083728648748567515200235717682542423064724268895396702980920652730823323105851735539864905916723727416287702663757233928970929438720000000000000000000000000, -249080916710389960708494900914512721148730167415437920100952656089204178530839270569746559225056147825710306986816816085940666088644742776288393303585601440297936268615608717803520000000000000000000000000) 48 = ((45786990875286474025925368415901841928452426267616582343861016411392698244237674246564642334210836182120074820641842346145360111713548490949254962666862140998780190720000000000000000000000000, -226537774060843694959198638493501422225317735333590390019665079388873144608477805895514901953953219913919662746426925956203073009096208603558255439189089375120544235520000000000000000000000000), 52) := by decide
  rw [hs3]; dsimp only
  have hs4 : scaleDownCount 24 (45786990875286474025925368415901841928452426267616582343861016411392698244237674246564642334210836182120074820641842346145360111713548490949254962666862140998780190720000000000000000000000000, -226537774060843694959198638493501422225317735333590390019665079388873144608477805895514901953953219913919662746426925956203073009096208603558255439189089375120544235520000000000000000000000000) 52 = ((45786990875286474025925368415901841928452426267616582343861016411392698244237674246564642334210836182120074820641842346145360111713548490949254962666862140998780190720000000000000000000000000, -226537774060843694959198638493501422225317735333590390019665079388873144608477805895514901953953219913919662746426925956203073009096208603558255439189089375120544235520000000000000000000000000), 52) := by decide
  rw [hs4]; dsimp only
  have hs5 : scaleDownCount 24 (45786990875286474025925368415901841928452426267616582343861016411392698244237674246564642334210836182120074820641842346145360111713548490949254962666862140998780190720000000000000000000000000, -226537774060843694959198638493501422225317735333590390019665079388873144608477805895514901953953219913919662746426925956203073009096208603558255439189089375120544235520000000000000000000000000) 52 = gn_s1 := by decide
  exact hs5
private lemma gn_step_2 : scaleDownCount 120 (cmulZ gn_s1.1 (gaussChunk 101 100 (1, 0))) gn_s1.2 = gn_s2 := by
  rw [gaussChunk100_eq, scaleDown120_eq]
  have hc1 : gaussChunk 101 25 (1, 0) = (1969689799941954514959447002342891718998558393000000, 444890245360477394916570342697907038555207765000000) := by decide
  have hc2 : gaussChunk (101 + 25) 25 (1969689799941954514959447002342891718998558393000000, 444890245360477394916570342697907038555207765000000) = (563891596526176927374712005266014818672861250912752313856981552120491828173174772260515842421000000000000, 240935391551321190589163523462852174632702310317735668118347532299623831877637644481468705075000000000000) := by decide
  have hc3 : gaussChunk (101 + 50) 25 (563891596526176927374712005266014818672861250912752313856981552120491828173174772260515842421000000000000, 240935391551321190589163523462852174632702310317735668118347532299623831877637644481468705075000000000000) = (10246167227261057552740204887242414193429623959476484174516422995542018184229251716192835736980436318841243702728854633972210731835168104434696000000000000000000, 6387738494351864187197871843291714997020026199880328181690755664292543681148469743198857776032829000679954976539940465819093356872521453959690000000000000000000) := by decide
  have hc4 : gaussChunk (101 + 75) 25 (10246167227261057552740204887242414193429623959476484174516422995542018184229251716192835736980436318841243702728854633972210731835168104434696000000000000000000, 6387738494351864187197871843291714997020026199880328181690755664292543681148469743198857776032829000679954976539940465819093356872521453959690000000000000000000) = (6530186359319962520420089762505058072734824070828941831119829212596697852576267969776779819021546956087729923824502947524310049841002266968805578673076372827336471788503664681999432484655219030000000000000000000000000, 5396640302607115657017154512477596877801729809942924442289653861948456090297792740776376274737503035544870066189577967086240879601678101955483718039170675306366276772946891780183841736678491440000000000000000000000000) := by decide
  rw [hc1, hc2, hc3, hc4]; dsimp only
  have hs1 : scaleDownCount 24 (cmulZ gn_s1.1 (6530186359319962520420089762505058072734824070828941831119829212596697852576267969776779819021546956087729923824502947524310049841002266968805578673076372827336471788503664681999432484655219030000000000000000000000000, 5396640302607115657017154512477596877801729809942924442289653861948456090297792740776376274737503035544870066189577967086240879601678101955483718039170675306366276772946891780183841736678491440000000000000000000000000)) gn_s1.2 = ((861161384671742426887850893615863864169373150442373587884042566061260364036453915393896348487306007759159359981367843909822874333408345531992269588237182358349360766399354871611618918694625851368300132867397601156106066851569496333167178390172971458015344893308396748745799605224792391876006251322126398927320112382763803195001019157693, -697421970647308700161351248323214062784734469912303582199026527887374179069203412148687711200552896731565125346477175627564723186438973022939356956628694651331194149172226430002597464120346338362541249433035859746229110352764630373772771689956129241253052004194578856067090788735619551117530935158733050353554015075644589538708166784341), 76) := by decide
  rw [hs1]; dsimp only
  have hs2 : scaleDownCount 24 (861161384671742426887850893615863864169373150442373587884042566061260364036453915393896348487306007759159359981367843909822874333408345531992269588237182358349360766399354871611618918694625851368300132867397601156106066851569496333167178390172971458015344893308396748745799605224792391876006251322126398927320112382763803195001019157693, -697421970647308700161351248323214062784734469912303582199026527887374179069203412148687711200552896731565125346477175627564723186438973022939356956628694651331194149172226430002597464120346338362541249433035859746229110352764630373772771689956129241253052004194578856067090788735619551117530935158733050353554015075644589538708166784341) 76 = ((487400070916583785006416472684474262878240142741012543151440172746940990921390154658385299194658825919123022225613337041863035375092774579371091731956892744941213977933402819230539416644471570358154592502873159345631561810616975066209819100397253303139707330805756, -394726846794058180097827237530332517596240729075615606767305761090531194327581875714772868374927417446206760434912829134884320899581842960981076213417915620231014156873658547846734692725032841095240939827471672196336901737999465766964316771825786699772102624141071), 100) := by decide
  rw [hs2]; dsimp only
  have hs3 : scaleDownCount 24 (487400070916583785006416472684474262878240142741012543151440172746940990921390154658385299194658825919123022225613337041863035375092774579371091731956892744941213977933402819230539416644471570358154592502873159345631561810616975066209819100397253303139707330805756, -394726846794058180097827237530332517596240729075615606767305761090531194327581875714772868374927417446206760434912829134884320899581842960981076213417915620231014156873658547846734692725032841095240939827471672196336901737999465766964316771825786699772102624141071) 100 = ((275858664076122733229263585398971019550533074281085973469699907308606712457296741891955248383090057906014753538673889934417248002871895434346269725420069644465472555942495996385725989990518643, -223407478022761850141198460006282534008981998636707705222335651437587603368911876735077268701858219853710449512214118565518633207014764189841464311396119276206047362905018002332053287539200897), 124) := by decide
  rw [hs3]; dsimp only
  have hs4 : scaleDownCount 24 (275858664076122733229263585398971019550533074281085973469699907308606712457296741891955248383090057906014753538673889934417248002871895434346269725420069644465472555942495996385725989990518643, -223407478022761850141198460006282534008981998636707705222335651437587603368911876735077268701858219853710449512214118565518633207014764189841464311396119276206047362905018002332053287539200897) 124 = ((275858664076122733229263585398971019550533074281085973469699907308606712457296741891955248383090057906014753538673889934417248002871895434346269725420069644465472555942495996385725989990518643, -223407478022761850141198460006282534008981998636707705222335651437587603368911876735077268701858219853710449512214118565518633207014764189841464311396119276206047362905018002332053287539200897), 124) := by decide
  rw [hs4]; dsimp only
  have hs5 : scaleDownCount 24 (275858664076122733229263585398971019550533074281085973469699907308606712457296741891955248383090057906014753538673889934417248002871895434346269725420069644465472555942495996385725989990518643, -223407478022761850141198460006282534008981998636707705222335651437587603368911876735077268701858219853710449512214118565518633207014764189841464311396119276206047362905018002332053287539200897) 124 = gn_s2 := by decide
  exact hs5
private lemma gn_step_3 : scaleDownCount 120 (cmulZ gn_s2.1 (gaussChunk 201 100 (1, 0))) gn_s2.2 = gn_s3 := by
  rw [gaussChunk100_eq, scaleDown120_eq]
  have hc1 : gaussChunk 201 25 (1, 0) = (15862676114478008594140124229880495353405747520491909000000, 1872567372615232877564337819833724623816646887231965000000) := by decide
  have hc2 : gaussChunk (201 + 25) 25 (15862676114478008594140124229880495353405747520491909000000, 1872567372615232877564337819833724623816646887231965000000) = (3999998737182668782998278720179111977150968348074698571141696566315156103057126970860090480258468426642817000000000000, 905583857609838972465109013466943114247317527451014309959230821856339765416424894556865313353340849300555000000000000) := by decide
  have hc3 : gaussChunk (201 + 50) 25 (3999998737182668782998278720179111977150968348074698571141696566315156103057126970860090480258468426642817000000000000, 905583857609838972465109013466943114247317527451014309959230821856339765416424894556865313353340849300555000000000000) = (12175755011337829286291545122417755274559957745554755841815655488659477783685572387179302673516065074779335465831315054013880420009790409525405575068910216339864000000000000000000, 4004817425503201111640712109445726092659482811732755866068425072779761324230697057091416926226505852732496769237576800014074253688654625990929557212016926850090000000000000000000) := by decide
  have hc4 : gaussChunk (201 + 75) 25 (12175755011337829286291545122417755274559957745554755841815655488659477783685572387179302673516065074779335465831315054013880420009790409525405575068910216339864000000000000000000, 4004817425503201111640712109445726092659482811732755866068425072779761324230697057091416926226505852732496769237576800014074253688654625990929557212016926850090000000000000000000) = (357032245392981103679352200948679447826560553400381010706407075421514487026868618475597012132679808644697521585458346583032392543778063843352350202407112843136694449869306436762815181703631519938702816635094782511894000000000000000000000000, 152903465498586979465963186401205014118894825773275340470670196530668825749450838140120759124068137431681032062773751570458811557166706846034682352495339837058401739267236657352712839308466352678049333144077014227800000000000000000000000000) := by decide
  rw [hc1, hc2, hc3, hc4]; dsimp only
  have hs1 : scaleDownCount 24 (cmulZ gn_s2.1 (357032245392981103679352200948679447826560553400381010706407075421514487026868618475597012132679808644697521585458346583032392543778063843352350202407112843136694449869306436762815181703631519938702816635094782511894000000000000000000000000, 152903465498586979465963186401205014118894825773275340470670196530668825749450838140120759124068137431681032062773751570458811557166706846034682352495339837058401739267236657352712839308466352678049333144077014227800000000000000000000000000)) gn_s2.2 = ((75077361532037413680421426937498343737597726877853996245537353555710083275013503264330912021980309428978261320253358103804704288244253060599268037416873348267895522652197382689330326805063589791673239066403167853105490218356566705940408491641750330084420868441914558725651770488921207487085301510355301192778916185443240788106901280390043118949939134626384618, -21271749287318292577779729758280238976192623019014694850241161283721982024522847787574936461531708862252051517281436411183663387823002359782422321365584986278015004781222099718638610967601166895222063580664546675181118048561176323320492894263046063246200285705590348171664066024939824187722747829991341319277760705964186562959970732042071184686154600307643590), 148) := by decide
  rw [hs1]; dsimp only
  have hs2 : scaleDownCount 24 (75077361532037413680421426937498343737597726877853996245537353555710083275013503264330912021980309428978261320253358103804704288244253060599268037416873348267895522652197382689330326805063589791673239066403167853105490218356566705940408491641750330084420868441914558725651770488921207487085301510355301192778916185443240788106901280390043118949939134626384618, -21271749287318292577779729758280238976192623019014694850241161283721982024522847787574936461531708862252051517281436411183663387823002359782422321365584986278015004781222099718638610967601166895222063580664546675181118048561176323320492894263046063246200285705590348171664066024939824187722747829991341319277760705964186562959970732042071184686154600307643590) 148 = ((42492280757448788567344501487626625578444936368672512464598964408994024103327825235985481330797627097940079869799067588129596324342362554782510353415907450760659236325512271172943691596007762969064767266301162401090324283055049330828369672292160435930854465044283381775013978136997729351, -12039383436950955689853869569814346790616751706079406443625181438167150045066160122078188669941644787889408021548164504096277501265493608593692805228323654178708916062451441048984079406661172549032059631240150185119423314758224500503465374408494419768719925784786875296582629681554216152), 172) := by decide
  rw [hs2]; dsimp only
  have hs3 : scaleDownCount 24 (42492280757448788567344501487626625578444936368672512464598964408994024103327825235985481330797627097940079869799067588129596324342362554782510353415907450760659236325512271172943691596007762969064767266301162401090324283055049330828369672292160435930854465044283381775013978136997729351, -12039383436950955689853869569814346790616751706079406443625181438167150045066160122078188669941644787889408021548164504096277501265493608593692805228323654178708916062451441048984079406661172549032059631240150185119423314758224500503465374408494419768719925784786875296582629681554216152) 172 = ((24049778616678742581974992304066844243838647014617807977045316546838160507054576920191500934732506986861301087910227357513520889417667611192534479964006107702716714885037383393534837794325358927025853813473854350734, -6814049544498100546076659108757909184852836208294082892215886416684383061992253487247746774716429575039027959511253136913937705197854153851810472463959073391279209854254791510588071964827118420680304738650352757897), 196) := by decide
  rw [hs3]; dsimp only
  have hs4 : scaleDownCount 24 (24049778616678742581974992304066844243838647014617807977045316546838160507054576920191500934732506986861301087910227357513520889417667611192534479964006107702716714885037383393534837794325358927025853813473854350734, -6814049544498100546076659108757909184852836208294082892215886416684383061992253487247746774716429575039027959511253136913937705197854153851810472463959073391279209854254791510588071964827118420680304738650352757897) 196 = ((19893510607909028845902503047059870227825541921180237785890983605207476176045680517551152603737148800290603493658892548683687523864022840152968155402968578282323921777016455477148034833386012, -5636449676184618018593591124183662435787346299847498080470806194996914955269612518867045943612727011145778121963142245042563126553089231772334835322662602650084311118453062212635489829768989), 204) := by decide
  rw [hs4]; dsimp only
  have hs5 : scaleDownCount 24 (19893510607909028845902503047059870227825541921180237785890983605207476176045680517551152603737148800290603493658892548683687523864022840152968155402968578282323921777016455477148034833386012, -5636449676184618018593591124183662435787346299847498080470806194996914955269612518867045943612727011145778121963142245042563126553089231772334835322662602650084311118453062212635489829768989) 204 = gn_s3 := by decide
  exact hs5
private lemma gn_step_4 : scaleDownCount 120 (cmulZ gn_s3.1 (gaussChunk 301 100 (1, 0))) gn_s3.2 = gn_s4 := by
  rw [gaussChunk100_eq, scaleDown120_eq]
  have hc1 : gaussChunk 301 25 (1, 0) = (242322020215575489113495047821704057242762559580863777425000000, 19406340037230540725940076380541187117402539548529566565000000) := by decide
  have hc2 : gaussChunk (301 + 25) 25 (242322020215575489113495047821704057242762559580863777425000000, 19406340037230540725940076380541187117402539548529566565000000) = (399125811304757348169131638233641954345049669692137769427808286896243284066659613198530887656471227789450231735725000000000000, 61920103936840662431682659310067640059506403207949571003706795072324037653606711257994674411464017063592953009635000000000000) := by decide
  have hc3 : gaussChunk (301 + 50) 25 (399125811304757348169131638233641954345049669692137769427808286896243284066659613198530887656471227789450231735725000000000000, 61920103936840662431682659310067640059506403207949571003706795072324037653606711257994674411464017063592953009635000000000000) = (3899128461797694838519648217266863863840912644579352883688737137074334204614901527435371833477617827907802188222928693328874813591799648631343314653061613576709707715159400000000000000000000, 883432094826230274354853737506455742416024413288727662339193953977595733230226560738195153037015601357384535875139966866287706509690603656066015453845824451537832721900330000000000000000000) := by decide
  have hc4 : gaussChunk (301 + 75) 25 (3899128461797694838519648217266863863840912644579352883688737137074334204614901527435371833477617827907802188222928693328874813591799648631343314653061613576709707715159400000000000000000000, 883432094826230274354853737506455742416024413288727662339193953977595733230226560738195153037015601357384535875139966866287706509690603656066015453845824451537832721900330000000000000000000) = (200733704365101896651444916793253905825614037871627235693547232886040772515112775106867463553551879147191419413080406430532167458553393756722328755762834797962143234137942480801191769860604832836395663125273856620815391522631519350000000000000000000000000, 59304095267591452429920037884511745209713640948610202011951060477664659362990746031282852560163149995631932646961410618133939391217986638832696869250104440544520618529285247823982860066366650054051297959885417319102589726976688960000000000000000000000000) := by decide
  rw [hc1, hc2, hc3, hc4]; dsimp only
  have hs1 : scaleDownCount 24 (cmulZ gn_s3.1 (200733704365101896651444916793253905825614037871627235693547232886040772515112775106867463553551879147191419413080406430532167458553393756722328755762834797962143234137942480801191769860604832836395663125273856620815391522631519350000000000000000000000000, 59304095267591452429920037884511745209713640948610202011951060477664659362990746031282852560163149995631932646961410618133939391217986638832696869250104440544520618529285247823982860066366650054051297959885417319102589726976688960000000000000000000000000)) gn_s3.2 = ((2449313645752510772549564726730129996914116076824555273230980364677780299610248703509614875563160204991967032165201134323401801761310550893128879053000993549610418812726406746725607014836777417413879113563136585383915778219377202298696100925024812625616137049281402193679140510155396352265250173241659644870592552356369395177621492619915997862965785952662604126693207374378, 27360163929255646557374691556342350396564086036414666755054236322515348349312983188349854085171174598951202698690975897126465143449546352333950978086701545463425290950899150002138758456294043415815811569715319904227979413094047294950147320418679598044773758553855323397218516783021495816967149309650910990401802478728987796024016626039192618197717759774146030597099827445), 228) := by decide
  rw [hs1]; dsimp only
  have hs2 : scaleDownCount 24 (2449313645752510772549564726730129996914116076824555273230980364677780299610248703509614875563160204991967032165201134323401801761310550893128879053000993549610418812726406746725607014836777417413879113563136585383915778219377202298696100925024812625616137049281402193679140510155396352265250173241659644870592552356369395177621492619915997862965785952662604126693207374378, 27360163929255646557374691556342350396564086036414666755054236322515348349312983188349854085171174598951202698690975897126465143449546352333950978086701545463425290950899150002138758456294043415815811569715319904227979413094047294950147320418679598044773758553855323397218516783021495816967149309650910990401802478728987796024016626039192618197717759774146030597099827445) 228 = ((1386262396207862078237447532331974073036285581168561270633029709977849848043276417076018519270509641333388313776748777961401620561685310388792573703473782113341972230680251408262751458444396008616863540815712137144282557556367570065819962827228708329154202129459577526319272058583488135564037621179995, 15485304005464351033773329019079480432015654537132111090243662817317078894428116599936221525787716709476770005367271128477548679159202698689227572404389625222795203340378109878978007474650257247090866185251707331729759083532929238446371260386371257725543586151084999248570733207931213624876814190478), 252) := by decide
  rw [hs2]; dsimp only
  have hs3 : scaleDownCount 24 (1386262396207862078237447532331974073036285581168561270633029709977849848043276417076018519270509641333388313776748777961401620561685310388792573703473782113341972230680251408262751458444396008616863540815712137144282557556367570065819962827228708329154202129459577526319272058583488135564037621179995, 15485304005464351033773329019079480432015654537132111090243662817317078894428116599936221525787716709476770005367271128477548679159202698689227572404389625222795203340378109878978007474650257247090866185251707331729759083532929238446371260386371257725543586151084999248570733207931213624876814190478) 252 = ((784596711193982714285144946594522712252399674103042744540606365636605012625098991925455072087758432912151463218113432435641206529849555825495761252209217387062910708704007267693905738036705553008750842192496842430070460679230619, 8764371469472188354209043035261365729887157619238241344041224172533299659642040440863375884945551402255560383782096820933160897427351650331394185936054539813328030932134798588532689140245274547196003347911392458271429137718916), 276) := by decide
  rw [hs3]; dsimp only
  have hs4 : scaleDownCount 24 (784596711193982714285144946594522712252399674103042744540606365636605012625098991925455072087758432912151463218113432435641206529849555825495761252209217387062910708704007267693905738036705553008750842192496842430070460679230619, 8764371469472188354209043035261365729887157619238241344041224172533299659642040440863375884945551402255560383782096820933160897427351650331394185936054539813328030932134798588532689140245274547196003347911392458271429137718916) 276 = ((590264961076654405790731977152998075031221777883948956614632059266275036673580621816508115941388906242792170069616097213341519854931871645846422777644692876793488573434790223374051414577229512, 6593580256558456362913989147353283702427122908637930931733480094885154564289425587578435957400435145016803907340354880948176841718883801584779086363950566250255920553554193083127809081132351), 288) := by decide
  rw [hs4]; dsimp only
  have hs5 : scaleDownCount 24 (590264961076654405790731977152998075031221777883948956614632059266275036673580621816508115941388906242792170069616097213341519854931871645846422777644692876793488573434790223374051414577229512, 6593580256558456362913989147353283702427122908637930931733480094885154564289425587578435957400435145016803907340354880948176841718883801584779086363950566250255920553554193083127809081132351) 288 = gn_s4 := by decide
  exact hs5
private lemma gn_step_5 : scaleDownCount 120 (cmulZ gn_s4.1 (gaussChunk 401 100 (1, 0))) gn_s4.2 = gn_s5 := by
  rw [gaussChunk100_eq, scaleDown120_eq]
  have hc1 : gaussChunk 401 25 (1, 0) = (249075524800661678158621331862775332621534150243817310382941000000, 15100239570292160957069317373517601371783307012274159571565000000) := by decide
  have hc2 : gaussChunk (401 + 25) 25 (249075524800661678158621331862775332621534150243817310382941000000, 15100239570292160957069317373517601371783307012274159571565000000) = (268859047088976025127188406314123007746176210846805942111398779205068053564709003453607261473061674164149984872244817145000000000000, 31776395828172780091968467210243949625756704583675681906923078553335748970936391579338089087770114203928880903206910715000000000000) := by decide
  have hc3 : gaussChunk (401 + 50) 25 (268859047088976025127188406314123007746176210846805942111398779205068053564709003453607261473061674164149984872244817145000000000000, 31776395828172780091968467210243949625756704583675681906923078553335748970936391579338089087770114203928880903206910715000000000000) = (1159685161896434031936321044916683707239658346577101523074618663209141886706906517501475882583503764662374401144221789341138940888900254003910573528780762126422909603620036596101880000000000000000000, 201041563464753162645331797995027954218456391236772583901293987915701418168308851034564840772604106633037765014297337519137071080618259562243788340780548149568256835435194851987210000000000000000000) := by decide
  have hc4 : gaussChunk (401 + 75) 25 (1159685161896434031936321044916683707239658346577101523074618663209141886706906517501475882583503764662374401144221789341138940888900254003910573528780762126422909603620036596101880000000000000000000, 201041563464753162645331797995027954218456391236772583901293987915701418168308851034564840772604106633037765014297337519137071080618259562243788340780548149568256835435194851987210000000000000000000) = (18587627735298814407124570869443653146097614861016567245005517699499813136173156411133832496048854259094202442277780009715037165994079375907233906219270906951906848241267767087026712877991877122402881275569117080977091332322145708985925455990000000000000000000000000, 4213061416272790907713287300487471426850722191256948835252804736151028071480943441726809154724752118603002590261522218939656077035172386360738245385237424535127160410740421462671519693390842235249201294028790481854633197012409574861657103080000000000000000000000000) := by decide
  rw [hc1, hc2, hc3, hc4]; dsimp only
  have hs1 : scaleDownCount 24 (cmulZ gn_s4.1 (18587627735298814407124570869443653146097614861016567245005517699499813136173156411133832496048854259094202442277780009715037165994079375907233906219270906951906848241267767087026712877991877122402881275569117080977091332322145708985925455990000000000000000000000000, 4213061416272790907713287300487471426850722191256948835252804736151028071480943441726809154724752118603002590261522218939656077035172386360738245385237424535127160410740421462671519693390842235249201294028790481854633197012409574861657103080000000000000000000000000)) gn_s4.2 = ((6193997443962236189573620919341409108740638116752695246590817773625764388350842484496900001147011060625471123602821344497747388766508117332413615315887285409103081390056789854941428909595172551231384204483525571965653263441982859367620476049692296423089475511460444124308015403471820322790214281787211786453579700531228309959773865036435832087704314867078203932045603625968252173956174, 1476857618386361491366982449270224831562209795429086716573835456072839210428404539469290563023996046357541280511164301556942043215229762713964875911377149796681347975528741239824457277428055054308010338457126430807497771665328810006158921551059404356812111316680675132784332039951070147902615123422247675698363390282810294776603056923522460972876075906702046054978988028617621064564170), 312) := by decide
  rw [hs1]; dsimp only
  have hs2 : scaleDownCount 24 (6193997443962236189573620919341409108740638116752695246590817773625764388350842484496900001147011060625471123602821344497747388766508117332413615315887285409103081390056789854941428909595172551231384204483525571965653263441982859367620476049692296423089475511460444124308015403471820322790214281787211786453579700531228309959773865036435832087704314867078203932045603625968252173956174, 1476857618386361491366982449270224831562209795429086716573835456072839210428404539469290563023996046357541280511164301556942043215229762713964875911377149796681347975528741239824457277428055054308010338457126430807497771665328810006158921551059404356812111316680675132784332039951070147902615123422247675698363390282810294776603056923522460972876075906702046054978988028617621064564170) 312 = ((3505678316724684623453733401581840085751061476815848082823960195945973422364910833237611684966017743007768548127017347193449417258248121069805523272949611462289338551341813924635068538146101836669804784363793175492655567381772551110704224841331973517572321707898820216279748915900299855633764689230199632240236562, 835871789826701146005433057394394804051719470184627167297762622232076654548981038835560315248273899211972763287601237574098965232331223595023822407409825933380666771303963043223882349723987003389796514755888427075667414217240403778371802246005048789721395666842688978895322921342717025320226495123313246968515423), 336) := by decide
  rw [hs2]; dsimp only
  have hs3 : scaleDownCount 24 (3505678316724684623453733401581840085751061476815848082823960195945973422364910833237611684966017743007768548127017347193449417258248121069805523272949611462289338551341813924635068538146101836669804784363793175492655567381772551110704224841331973517572321707898820216279748915900299855633764689230199632240236562, 835871789826701146005433057394394804051719470184627167297762622232076654548981038835560315248273899211972763287601237574098965232331223595023822407409825933380666771303963043223882349723987003389796514755888427075667414217240403778371802246005048789721395666842688978895322921342717025320226495123313246968515423) 336 = ((1984143611866260728231445614798122498809882896516346733798085376833078570130876228541857954763178295242811794234089048225561689930707414549930346891075314443489166010614768811296096482242445045033772622268326152757430068425525816928692056356, 473086667482193522496358780581339862154415406720672643699332162699985431748801020688162635013691098007671794924606829526885827253111742812807753213388230195514486410634085049622842385893867480922233131728318658086412371194276673541381964465), 360) := by decide
  rw [hs3]; dsimp only
  have hs4 : scaleDownCount 24 (1984143611866260728231445614798122498809882896516346733798085376833078570130876228541857954763178295242811794234089048225561689930707414549930346891075314443489166010614768811296096482242445045033772622268326152757430068425525816928692056356, 473086667482193522496358780581339862154415406720672643699332162699985431748801020688162635013691098007671794924606829526885827253111742812807753213388230195514486410634085049622842385893867480922233131728318658086412371194276673541381964465) 360 = ((1357606150541058129000329282174276996213099145071780186512703583314871877624554305085475333588002454217956433800570908751801783899123053089298236278924981725280534424819677034514892576958184489, 323699033513351150414810318449771806412953912060282903002122712776224683066061279793650160999862022090215267669716360371127394999044752549204828151081764782710624928345060379387296411272831614), 376) := by decide
  rw [hs4]; dsimp only
  have hs5 : scaleDownCount 24 (1357606150541058129000329282174276996213099145071780186512703583314871877624554305085475333588002454217956433800570908751801783899123053089298236278924981725280534424819677034514892576958184489, 323699033513351150414810318449771806412953912060282903002122712776224683066061279793650160999862022090215267669716360371127394999044752549204828151081764782710624928345060379387296411272831614) 376 = gn_s5 := by decide
  exact hs5
private lemma gn_step_6 : scaleDownCount 120 (cmulZ gn_s5.1 (gaussChunk 501 100 (1, 0))) gn_s5.2 = gn_s6 := by
  rw [gaussChunk100_eq, scaleDown120_eq]
  have hc1 : gaussChunk 501 25 (1, 0) = (56411260708439773077391352769319384718401217297011677998276457000000, 2751806304886603074986606593812744227741875651093480140686965000000) := by decide
  have hc2 : gaussChunk (501 + 25) 25 (56411260708439773077391352769319384718401217297011677998276457000000, 2751806304886603074986606593812744227741875651093480140686965000000) = (10435429684429620552698408919099692826782702394608974221881063763891462294805935533038301788162058361794678770229602913727077000000000000, 996667387073320020278832934162720158067000626798740847216875286876769800696959813762038297153521390043282215283513662082195000000000000) := by decide
  have hc3 : gaussChunk (501 + 50) 25 (10435429684429620552698408919099692826782702394608974221881063763891462294805935533038301788162058361794678770229602913727077000000000000, 996667387073320020278832934162720158067000626798740847216875286876769800696959813762038297153521390043282215283513662082195000000000000) = (5998889619579175628922742827512855525648215246610428277256947993960562707984135160764293250203219503087749739664141156097093180382886161646925611153251673903686787408937720409696335975880000000000000000000, 843120071124540907230479781759051895345942368299852492734969909437664264702549389019045738716300311252099014313164274141796472879090373511748234527644248983615865485076487274936127273930000000000000000000) := by decide
  have hc4 : gaussChunk (501 + 75) 25 (5998889619579175628922742827512855525648215246610428277256947993960562707984135160764293250203219503087749739664141156097093180382886161646925611153251673903686787408937720409696335975880000000000000000000, 843120071124540907230479781759051895345942368299852492734969909437664264702549389019045738716300311252099014313164274141796472879090373511748234527644248983615865485076487274936127273930000000000000000000) = (10202473028199660343776345054855071164372589769446679930211017735835035982402199241355965920341083663642484057778319243523994239576966949136863188181950649980414033857048838637431221883749298596137283747757513408656882178131069799354261720131458165270000000000000000000000000, 1879260291207720180878773427479128610152584866351641206585700595928065431201832882228295080471120924427936332647116962479300742692202140924520697852068272128898228421698042201843840489926979923620103481707448209476572761115650526615750176164017111120000000000000000000000000) := by decide
  rw [hc1, hc2, hc3, hc4]; dsimp only
  have hs1 : scaleDownCount 24 (cmulZ gn_s5.1 (10202473028199660343776345054855071164372589769446679930211017735835035982402199241355965920341083663642484057778319243523994239576966949136863188181950649980414033857048838637431221883749298596137283747757513408656882178131069799354261720131458165270000000000000000000000000, 1879260291207720180878773427479128610152584866351641206585700595928065431201832882228295080471120924427936332647116962479300742692202140924520697852068272128898228421698042201843840489926979923620103481707448209476572761115650526615750176164017111120000000000000000000000000)) gn_s5.2 = ((7495060357977377202920118189275539620226149511331142698359415136224414001547000485998339854880664709906864024551667280716559080700238294864868731859250367856652061297519982289928805756042001429588650167274397614981962175056751561136006920871100337642457537184087547481666705283733876874720121673629044160953201417608636667649318852045416246923646350344857202244082833782555689343854676000902228, 3313148095938733378085613556984176745818697753857508366124503902253375153077965167242744155768121922617163886517695015708861421015226737970139944710938423903144974554288172110314765972658366468570948683603617766515476488014488537473315867100335121101977424667193739703469428610794846978408693014351312618071216821931580546661018252706627532946398838255902526624192845065580432829085358389394467), 400) := by decide
  rw [hs1]; dsimp only
  have hs2 : scaleDownCount 24 (7495060357977377202920118189275539620226149511331142698359415136224414001547000485998339854880664709906864024551667280716559080700238294864868731859250367856652061297519982289928805756042001429588650167274397614981962175056751561136006920871100337642457537184087547481666705283733876874720121673629044160953201417608636667649318852045416246923646350344857202244082833782555689343854676000902228, 3313148095938733378085613556984176745818697753857508366124503902253375153077965167242744155768121922617163886517695015708861421015226737970139944710938423903144974554288172110314765972658366468570948683603617766515476488014488537473315867100335121101977424667193739703469428610794846978408693014351312618071216821931580546661018252706627532946398838255902526624192845065580432829085358389394467) 400 = ((4242053829892449014185318715400144964710150316569260782517897067592389049395861845217597173890623404664190994557585615529503876900898082783952463537129018370637216842820287497895566020517729296750998412385381600766475581860139109739017740430259393527996874331822732282947944231001487273615300870526700005630174104484249709, 1875175368590434070503249709247774944700926144965676986907560089066834575750833465921323049271320896780689534282305189718667096715995421409745333813824125074476756366139020884854135172844936463368098303279667364399020538254592701897732323347603095271185797444132281256818155316330322380426659516910899239578820763287399498), 424) := by decide
  rw [hs2]; dsimp only
  have hs3 : scaleDownCount 24 (4242053829892449014185318715400144964710150316569260782517897067592389049395861845217597173890623404664190994557585615529503876900898082783952463537129018370637216842820287497895566020517729296750998412385381600766475581860139109739017740430259393527996874331822732282947944231001487273615300870526700005630174104484249709, 1875175368590434070503249709247774944700926144965676986907560089066834575750833465921323049271320896780689534282305189718667096715995421409745333813824125074476756366139020884854135172844936463368098303279667364399020538254592701897732323347603095271185797444132281256818155316330322380426659516910899239578820763287399498) 424 = ((2400917382413361243296951826471098469300325484166766737041360884662399664664177757053607250314542688903327426562640561612637396029616844309391070578749413358919236781024530180997249948840348148451863072315764489062969829577211873187453368583461818775, 1061311647154722676978552405060928781715276334521285068208831636992360100745637397357476404882009369012747102039161523947284938809536803843771951450414067193572897533533005690362054449501613477606879301167424843326717992709814236652211645361288005287), 448) := by decide
  rw [hs3]; dsimp only
  have hs4 : scaleDownCount 24 (2400917382413361243296951826471098469300325484166766737041360884662399664664177757053607250314542688903327426562640561612637396029616844309391070578749413358919236781024530180997249948840348148451863072315764489062969829577211873187453368583461818775, 1061311647154722676978552405060928781715276334521285068208831636992360100745637397357476404882009369012747102039161523947284938809536803843771951450414067193572897533533005690362054449501613477606879301167424843326717992709814236652211645361288005287) 448 = ((1529952824488010571710458330647010485136278320270344542791430385225173504881404636063807540870615516741980128409126192864671313870531291364357486255216966503387191276313213713943779681872324550, 676306800109139202578284979754735857111961015280740954602418424119696990576019866656669340426095576511227823796713143845920135557686712851585477477279344587807720491919727754559114360293150386), 467) := by decide
  rw [hs4]; dsimp only
  have hs5 : scaleDownCount 24 (1529952824488010571710458330647010485136278320270344542791430385225173504881404636063807540870615516741980128409126192864671313870531291364357486255216966503387191276313213713943779681872324550, 676306800109139202578284979754735857111961015280740954602418424119696990576019866656669340426095576511227823796713143845920135557686712851585477477279344587807720491919727754559114360293150386) 467 = gn_s6 := by decide
  exact hs5
private lemma gn_step_7 : scaleDownCount 120 (cmulZ gn_s6.1 (gaussChunk 601 100 (1, 0))) gn_s6.2 = gn_s7 := by
  rw [gaussChunk100_eq, scaleDown120_eq]
  have hc1 : gaussChunk 601 25 (1, 0) = (4846337049597804089977687797445497059961776894408693855670225973000000, 197785210528979663214830477200586986155831402054198973162432765000000) := by decide
  have hc2 : gaussChunk (601 + 25) 25 (4846337049597804089977687797445497059961776894408693855670225973000000, 197785210528979663214830477200586986155831402054198973162432765000000) = (63711997199447267859025278356901612092784103557508758028983814428263026813976912320261713378897604525968827881416414271476449521000000000000, 5106487143375729768137093119763068703716710457318392637054703886369971917899836563496724608188944950482580035590090756734402475000000000000) := by decide
  have hc3 : gaussChunk (601 + 50) 25 (63711997199447267859025278356901612092784103557508758028983814428263026813976912320261713378897604525968827881416414271476449521000000000000, 5106487143375729768137093119763068703716710457318392637054703886369971917899836563496724608188944950482580035590090756734402475000000000000) = (2186781114158449507586471347886978105624423402474869830301406209142318077656830866627697544650408580913952429371083214637067769000084060857788994994151629800117840886285937494613614152800069976000000000000000000, 258558001043161265703780983764355974774817818970283163596274188958853084363691681824364599951701729186271671499444640235924496420015143016971731889050100809364603718205594096248204394177610090000000000000000000) := by decide
  have hc4 : gaussChunk (601 + 75) 25 (2186781114158449507586471347886978105624423402474869830301406209142318077656830866627697544650408580913952429371083214637067769000084060857788994994151629800117840886285937494613614152800069976000000000000000000, 258558001043161265703780983764355974774817818970283163596274188958853084363691681824364599951701729186271671499444640235924496420015143016971731889050100809364603718205594096248204394177610090000000000000000000) = (189135699996734348375044681999341713953603146335106812608263344512218928851336497659708913107992122089900228815967097467392742342013741547758674898710094421883401117115387201004941797408356198026332962155520667932086529633926838654891957973806105822411879510000000000000000000000000, 29365476256194174603620521416321359650615124101001225496749620669400238393330454723810108471802861153715442494138445409930151420121630517473096630894675797367975454789097052640720814333540383361254528364397500006784741667436224642565405180276252697051582840000000000000000000000000) := by decide
  rw [hc1, hc2, hc3, hc4]; dsimp only
  have hs1 : scaleDownCount 24 (cmulZ gn_s6.1 (189135699996734348375044681999341713953603146335106812608263344512218928851336497659708913107992122089900228815967097467392742342013741547758674898710094421883401117115387201004941797408356198026332962155520667932086529633926838654891957973806105822411879510000000000000000000000000, 29365476256194174603620521416321359650615124101001225496749620669400238393330454723810108471802861153715442494138445409930151420121630517473096630894675797367975454789097052640720814333540383361254528364397500006784741667436224642565405180276252697051582840000000000000000000000000)) gn_s6.2 = ((152536477272761360795831041371792111618852384580911958468776360529588335682519651060114141884655847360816009970052191688134277439840988425623165298605133239074683675993193230964970823568438701256818276041322148173535655279918472204000334038267660229063420488216615149506376621976918689497527550467186233315616552884388345173849988182080889813536783208041120646815751436051808999947218535171438201076816, 97824852437623369013103233834742276761842806334554361513451960203526107994419509819686934664046472416783628523351553856246977431645472849630330319160803570210788746680163537273317072617269669170030980961983956802760294042418814152239413729141113063133892646083117139600253547113346640537242008452663051107756102143115274689141325034064072915761881622114160123666508270918457743855145528721216851042619), 491) := by decide
  rw [hs1]; dsimp only
  have hs2 : scaleDownCount 24 (152536477272761360795831041371792111618852384580911958468776360529588335682519651060114141884655847360816009970052191688134277439840988425623165298605133239074683675993193230964970823568438701256818276041322148173535655279918472204000334038267660229063420488216615149506376621976918689497527550467186233315616552884388345173849988182080889813536783208041120646815751436051808999947218535171438201076816, 97824852437623369013103233834742276761842806334554361513451960203526107994419509819686934664046472416783628523351553856246977431645472849630330319160803570210788746680163537273317072617269669170030980961983956802760294042418814152239413729141113063133892646083117139600253547113346640537242008452663051107756102143115274689141325034064072915761881622114160123666508270918457743855145528721216851042619) 491 = ((86332586624804459156455131457923922476354001650021599592813835093163106104681800980318739793510319896425306382481455795253362578494230772486062153853530667249619483763302226010597103105389204586595847220103047944539377922179392231171303513475257605538315445081374129788752348380175695291542962478555346208908239979583456761943529, 55366904350543516135985644827937503282071399193737822592207446037611858055112592707319409938979490980702212344229086141226006534624475692705042560656019545325942000642383900286072213322688980916818101034753874032645837112495534458078318139572024375350495468454656735592026933174052166097438350347190710423369447786709117519552344), 515) := by decide
  rw [hs2]; dsimp only
  have hs3 : scaleDownCount 24 (86332586624804459156455131457923922476354001650021599592813835093163106104681800980318739793510319896425306382481455795253362578494230772486062153853530667249619483763302226010597103105389204586595847220103047944539377922179392231171303513475257605538315445081374129788752348380175695291542962478555346208908239979583456761943529, 55366904350543516135985644827937503282071399193737822592207446037611858055112592707319409938979490980702212344229086141226006534624475692705042560656019545325942000642383900286072213322688980916818101034753874032645837112495534458078318139572024375350495468454656735592026933174052166097438350347190710423369447786709117519552344) 515 = ((48862512407452287106624655200848653161676361968666838229740403052426147137054194044450477725223920735891808771005532580921188859274308347830077785069704078887745543791299123900634682755676071258089334668012026299596836649181402444741177018476107986707660017, 31336557336663537598655587113723553333140049369609865257570244626621457994370585628875563526621387657150606808267777201738350935052417106652518661007511110020057513618506890151704235030116405533239819926123449258597101120585433696275096138804024474387140776), 539) := by decide
  rw [hs3]; dsimp only
  have hs4 : scaleDownCount 24 (48862512407452287106624655200848653161676361968666838229740403052426147137054194044450477725223920735891808771005532580921188859274308347830077785069704078887745543791299123900634682755676071258089334668012026299596836649181402444741177018476107986707660017, 31336557336663537598655587113723553333140049369609865257570244626621457994370585628875563526621387657150606808267777201738350935052417106652518661007511110020057513618506890151704235030116405533239819926123449258597101120585433696275096138804024474387140776) 539 = ((28998581049561994425107653701314040455610949440387273109659197318592683859850554776253297776054733214358876546786435126193780020700553066056338809396964212705716796073671217798656806988320518, 18597400194323429409619321556463623491078534127693484202905546266446402670139916276750961415761540330641238917786493749085419709385612846307514940986011838181097393079202856697422399599321441), 561) := by decide
  rw [hs4]; dsimp only
  have hs5 : scaleDownCount 24 (28998581049561994425107653701314040455610949440387273109659197318592683859850554776253297776054733214358876546786435126193780020700553066056338809396964212705716796073671217798656806988320518, 18597400194323429409619321556463623491078534127693484202905546266446402670139916276750961415761540330641238917786493749085419709385612846307514940986011838181097393079202856697422399599321441) 561 = gn_s7 := by decide
  exact hs5
private lemma gn_step_8 : scaleDownCount 120 (cmulZ gn_s7.1 (gaussChunk 701 100 (1, 0))) gn_s7.2 = gn_s8 := by
  rw [gaussChunk100_eq, scaleDown120_eq]
  have hc1 : gaussChunk 701 25 (1, 0) = (212044256815847835455986701533581826305736826245138998579422599489000000, 7438736949825514947632195564934910119149339531594371486880408965000000) := by decide
  have hc2 : gaussChunk (701 + 25) 25 (212044256815847835455986701533581826305736826245138998579422599489000000, 7438736949825514947632195564934910119149339531594371486880408965000000) = (106306847499105970945307632910844754916855030522805969670319078158346187215418057830937104235478337788524991007488848363412306712477000000000000, 7340985460420440500580392998784572796816712750955716997570233642142401738785892179722437897558079534325315700547933890469425349955000000000000) := by decide
  have hc3 : gaussChunk (701 + 50) 25 (106306847499105970945307632910844754916855030522805969670319078158346187215418057830937104235478337788524991007488848363412306712477000000000000, 7340985460420440500580392998784572796816712750955716997570233642142401738785892179722437897558079534325315700547933890469425349955000000000000) = (122456455511326527015162018467781906458557813552671910901642656134776013390350932801121728896950464563263327211876655831124107216077707060825060005779623118537012324991692609386089206443158525032744000000000000000000, 12498611243341466991147529127272761069451552903483712746321233968358777053343934507618799766216074799570235569283062263397753775008747997538929143552187008176992083631711022758741899934514582131690000000000000000000) := by decide
  have hc4 : gaussChunk (701 + 75) 25 (122456455511326527015162018467781906458557813552671910901642656134776013390350932801121728896950464563263327211876655831124107216077707060825060005779623118537012324991692609386089206443158525032744000000000000000000, 12498611243341466991147529127272761069451552903483712746321233968358777053343934507618799766216074799570235569283062263397753775008747997538929143552187008176992083631711022758741899934514582131690000000000000000000) = (315546526398089571186450512367304353557735121500322505677686244705248380362723067205925612393642282294934996599183535682230093334035805954008470674187137067738338183669810510690533521608396634256569059803201283074116811972384259498688233349499837383582856142819894000000000000000000000000, 42358905072018480128726087373246015254024313627621212646221487567466110901565273247760227797387308962307704527491867902825293361283982181085163409561262122840772187624703759303567735370666613418387200630601678304148630379282594125513582655258867757104841781832800000000000000000000000000) := by decide
  rw [hc1, hc2, hc3, hc4]; dsimp only
  have hs1 : scaleDownCount 24 (cmulZ gn_s7.1 (315546526398089571186450512367304353557735121500322505677686244705248380362723067205925612393642282294934996599183535682230093334035805954008470674187137067738338183669810510690533521608396634256569059803201283074116811972384259498688233349499837383582856142819894000000000000000000000000, 42358905072018480128726087373246015254024313627621212646221487567466110901565273247760227797387308962307704527491867902825293361283982181085163409561262122840772187624703759303567735370666613418387200630601678304148630379282594125513582655258867757104841781832800000000000000000000000000)) gn_s7.2 = ((4733084248179677800427908457054882958976661436681972194313847459206483241010659491298349050569994363084073821425836473055617809799729612025076496895482305314489714295000647711818306191035724420996371640826654714039920791146726353682494657362502961135478791419493790147617280767253508835523291647086851153150853405806616142891321829335165731427685612802542622272899697802686319842939227383030895938135391284, 4016585993618911823280881265148729832754245339551402262235368817851146377159202511162214638126818663057941080076746822841855318452982983639311677443080944303312628387057331623470837582474755655402110914290483949305321291856915812233095117850599774227825711621561135317417967982807589631091410977457819119534677374228672918178119770618743656631101408213763468740837442365677075673299435005967194018860344620), 585) := by decide
  rw [hs1]; dsimp only
  have hs2 : scaleDownCount 24 (4733084248179677800427908457054882958976661436681972194313847459206483241010659491298349050569994363084073821425836473055617809799729612025076496895482305314489714295000647711818306191035724420996371640826654714039920791146726353682494657362502961135478791419493790147617280767253508835523291647086851153150853405806616142891321829335165731427685612802542622272899697802686319842939227383030895938135391284, 4016585993618911823280881265148729832754245339551402262235368817851146377159202511162214638126818663057941080076746822841855318452982983639311677443080944303312628387057331623470837582474755655402110914290483949305321291856915812233095117850599774227825711621561135317417967982807589631091410977457819119534677374228672918178119770618743656631101408213763468740837442365677075673299435005967194018860344620) 585 = ((2678830750285310445409300714605355598108083714330414356849344718997259864412571984037559651458734244586711834401699556058417264901136514194621982199058751929200351449714998964149458313069512241424295576616821656554844189642251805399532176127041706730729803081641273572796044264332125866204217249559078334993761265600349440796958864712, 2273307109420198913706260543278715206930308440270525906656871767922290927204315622904978401040190068044194296518574260834761033210607018915814460375713785156743246436069858871051542124016737686106527407273680470375861866146048943025157881727644155118104673088205309765155743288509724704967049852725152505201347463622106303561727563621), 609) := by decide
  rw [hs2]; dsimp only
  have hs3 : scaleDownCount 24 (2678830750285310445409300714605355598108083714330414356849344718997259864412571984037559651458734244586711834401699556058417264901136514194621982199058751929200351449714998964149458313069512241424295576616821656554844189642251805399532176127041706730729803081641273572796044264332125866204217249559078334993761265600349440796958864712, 2273307109420198913706260543278715206930308440270525906656871767922290927204315622904978401040190068044194296518574260834761033210607018915814460375713785156743246436069858871051542124016737686106527407273680470375861866146048943025157881727644155118104673088205309765155743288509724704967049852725152505201347463622106303561727563621) 609 = ((1516164473817271927684529060219373966716438677557886456430051177452811179116970955665133163431816808570376667359071231886985653373394966920296710541556514316477535303096954950186399039703298423483138828817785595883052421466244999216093396957538978234435079136588, 1286646226907782694747012261529068347992950384944879668520732814094787498124081080224006571259080251104011123863007956816378080378762636873631691887742220262835898362957097030621452160326970117191201432598539903427039865537222438970910714966233987676254410126101), 633) := by decide
  rw [hs3]; dsimp only
  have hs4 : scaleDownCount 24 (1516164473817271927684529060219373966716438677557886456430051177452811179116970955665133163431816808570376667359071231886985653373394966920296710541556514316477535303096954950186399039703298423483138828817785595883052421466244999216093396957538978234435079136588, 1286646226907782694747012261529068347992950384944879668520732814094787498124081080224006571259080251104011123863007956816378080378762636873631691887742220262835898362957097030621452160326970117191201432598539903427039865537222438970910714966233987676254410126101) 633 = ((878713529958872327184141681760603404856555126768006376142793556595068824910442385835960750585801497285563553936329258449360890051722679576341339451839051522014012284107649898200683940412032626, 745693140407048622885413630508859690660947796683367382486596909716763842879234443796730480377839131808970115422281223939498873570386793407259855146131006518606362257418450997002714251758385713), 656) := by decide
  rw [hs4]; dsimp only
  have hs5 : scaleDownCount 24 (878713529958872327184141681760603404856555126768006376142793556595068824910442385835960750585801497285563553936329258449360890051722679576341339451839051522014012284107649898200683940412032626, 745693140407048622885413630508859690660947796683367382486596909716763842879234443796730480377839131808970115422281223939498873570386793407259855146131006518606362257418450997002714251758385713) 656 = gn_s8 := by decide
  exact hs5
private lemma gn_step_9 : scaleDownCount 120 (cmulZ gn_s8.1 (gaussChunk 801 100 (1, 0))) gn_s8.2 = gn_s9 := by
  rw [gaussChunk100_eq, scaleDown120_eq]
  have hc1 : gaussChunk 801 25 (1, 0) = (5644680209974956025140699948916344880960826416729324016895454165005000000, 173643965686234213723623260232628589143936271123376716410556295565000000) := by decide
  have hc2 : gaussChunk (801 + 25) 25 (5644680209974956025140699948916344880960826416729324016895454165005000000, 173643965686234213723623260232628589143936271123376716410556295565000000) = (67881794231194399018019818457822228009476129999486052402621051449283399100723199644588041164145802370588183663362318972478439749187945000000000000, 4117851399112562997802740181946746975689884060953857091742293018713158136971498694673829141633526835429872656512959431537068662803035000000000000) := by decide
  have hc3 : gaussChunk (801 + 50) 25 (67881794231194399018019818457822228009476129999486052402621051449283399100723199644588041164145802370588183663362318972478439749187945000000000000, 4117851399112562997802740181946746975689884060953857091742293018713158136971498694673829141633526835429872656512959431537068662803035000000000000) = (1701002835038355370608717974211356989956316343195285670387289722665191600319804709311010647202393222807431146610783932805166034091363756997678843253357265562440583099050019257257061529251892179990552760000000000000000000, 152747976928400018010937761276226217627469201845979856099475416568397607331849210879739275749998809505232398308001492483489384920645755386358279023179761269341419711819553367843983373424234480706061130000000000000000000) := by decide
  have hc4 : gaussChunk (801 + 75) 25 (1701002835038355370608717974211356989956316343195285670387289722665191600319804709311010647202393222807431146610783932805166034091363756997678843253357265562440583099050019257257061529251892179990552760000000000000000000, 152747976928400018010937761276226217627469201845979856099475416568397607331849210879739275749998809505232398308001492483489384920645755386358279023179761269341419711819553367843983373424234480706061130000000000000000000) = (86977355343478380909368144250385815240734145077281202744685853604117750096569797285249506497844604844136557183153731575272546210810704121955885231888429112134199288405351856323384813409526295322828449795265529575329338583761930898975457845775129043006576675053650636470000000000000000000000000, 10285967540362368665257350985308920234613337497115470621038300974326064473132211510275769673656731540739065303834009976849211567834629539216828297557906625983370956856101462529448488722060116146896053669915616536502923940079659879918942680269892086608721174218186436360000000000000000000000000) := by decide
  rw [hc1, hc2, hc3, hc4]; dsimp only
  have hs1 : scaleDownCount 24 (cmulZ gn_s8.1 (86977355343478380909368144250385815240734145077281202744685853604117750096569797285249506497844604844136557183153731575272546210810704121955885231888429112134199288405351856323384813409526295322828449795265529575329338583761930898975457845775129043006576675053650636470000000000000000000000000, 10285967540362368665257350985308920234613337497115470621038300974326064473132211510275769673656731540739065303834009976849211567834629539216828297557906625983370956856101462529448488722060116146896053669915616536502923940079659879918942680269892086608721174218186436360000000000000000000000000)) gn_s8.2 = ((38915650864033108638269924020939786590541508155337806057449171647867531361804201064949912931013090998237973919396274967830956612884217503353768371374457636284169697398386306628432288237564855793862353543958060709138288221846249129829479084881898153182868415283440331593725790441141523898870075514686122187616199255999815741120970236086384868716510369192988954665164282922251384380793646625002363861888377964669901, 41824127039586905951074737903890853754334390106822826398462025592596885915270353382015915648814025493991278758176984073421491919254108109782307081155383717212112908858161444155677304138084999405828507619120401160257564561862561963632604218636744173744602662860111724944514657369657695135472661279713005904474661172534016217314062313281112102717357238069791149696719087121126580447518029717538209740125095267515107), 680) := by decide
  rw [hs1]; dsimp only
  have hs2 : scaleDownCount 24 (38915650864033108638269924020939786590541508155337806057449171647867531361804201064949912931013090998237973919396274967830956612884217503353768371374457636284169697398386306628432288237564855793862353543958060709138288221846249129829479084881898153182868415283440331593725790441141523898870075514686122187616199255999815741120970236086384868716510369192988954665164282922251384380793646625002363861888377964669901, 41824127039586905951074737903890853754334390106822826398462025592596885915270353382015915648814025493991278758176984073421491919254108109782307081155383717212112908858161444155677304138084999405828507619120401160257564561862561963632604218636744173744602662860111724944514657369657695135472661279713005904474661172534016217314062313281112102717357238069791149696719087121126580447518029717538209740125095267515107) 680 = ((22025477835521830903365321003382484548838841530186945097665585270890280580674701716909768378409092127505063497310712422751725381558075691555224476841672441233675558517751888792961220479416404547034470210638511610781861568071591430333815174481039348458399955513965939337693880833046841521875658617218949488723316044646723963947384745683342912, 23671617013911109066737516204500797848511820066259830378923913132185844685557411511242760181701325687072965339348868563313398481624291372060153562883787558271053723634981273558520395514391620981419172698403284013895078119083767148076513292795208554923037174233948432752515462562314177632706974831527238283247015806825432424956431766256706012), 704) := by decide
  rw [hs2]; dsimp only
  have hs3 : scaleDownCount 24 (22025477835521830903365321003382484548838841530186945097665585270890280580674701716909768378409092127505063497310712422751725381558075691555224476841672441233675558517751888792961220479416404547034470210638511610781861568071591430333815174481039348458399955513965939337693880833046841521875658617218949488723316044646723963947384745683342912, 23671617013911109066737516204500797848511820066259830378923913132185844685557411511242760181701325687072965339348868563313398481624291372060153562883787558271053723634981273558520395514391620981419172698403284013895078119083767148076513292795208554923037174233948432752515462562314177632706974831527238283247015806825432424956431766256706012) 704 = ((12465978677268531515673941397779079679375142209341908856298915959874670681254848852981191487206447940729549396275398942868002065025111428103416208609617371125830437887519384059004633264219606126221250860464209797776731234312963377502646311687923279242010309237099617235, 13397660434679580241985664561451961780736539082586810690648997574186298502246876300145739437881278870979870249465603541488420547300617932475705513624378371539409495555277454928885042830805122835618068953081238819463892462354347018555664741819367023393386244034471311332), 728) := by decide
  rw [hs3]; dsimp only
  have hs4 : scaleDownCount 24 (12465978677268531515673941397779079679375142209341908856298915959874670681254848852981191487206447940729549396275398942868002065025111428103416208609617371125830437887519384059004633264219606126221250860464209797776731234312963377502646311687923279242010309237099617235, 13397660434679580241985664561451961780736539082586810690648997574186298502246876300145739437881278870979870249465603541488420547300617932475705513624378371539409495555277454928885042830805122835618068953081238819463892462354347018555664741819367023393386244034471311332) 728 = ((7055493894052533361242187949624767282764680645876765244962928295735832010803929288227034875003220407506549813981655902623946550192157539246675086158110019662810855662685981390463577581261365119909, 7582807081472017000513060737096529325882457369624373988190239930845184222362547685152884469481424041325490902632630235355839323670391709039486565620684998914237296744175755486217777423741188717025), 752) := by decide
  rw [hs4]; dsimp only
  have hs5 : scaleDownCount 24 (7055493894052533361242187949624767282764680645876765244962928295735832010803929288227034875003220407506549813981655902623946550192157539246675086158110019662810855662685981390463577581261365119909, 7582807081472017000513060737096529325882457369624373988190239930845184222362547685152884469481424041325490902632630235355839323670391709039486565620684998914237296744175755486217777423741188717025) 752 = gn_s9 := by decide
  exact hs5
private lemma gn_step_10 : scaleDownCount 120 (cmulZ gn_s9.1 (gaussChunk 901 100 (1, 0))) gn_s9.2 = gn_s10 := by
  rw [gaussChunk100_eq, scaleDown120_eq]
  have hc1 : gaussChunk 901 25 (1, 0) = (102630022548219338496502512453730463496268558606975834393163814890521000000, 2811118489391187816558404708379968380754421147932279654669697852565000000) := by decide
  have hc2 : gaussChunk (901 + 25) 25 (102630022548219338496502512453730463496268558606975834393163814890521000000, 2811118489391187816558404708379968380754421147932279654669697852565000000) = (20680410220714741724603513900024445704801009000370251766692294266681049777705427575737509745715342424409783100750342226043611991044291925000000000000, 1118616444493232527525055006137429383830293908110049344024921723106219497905891987984423504214855242119614740393680109276378320401840115000000000000) := by decide
  have hc3 : gaussChunk (901 + 50) 25 (20680410220714741724603513900024445704801009000370251766692294266681049777705427575737509745715342424409783100750342226043611991044291925000000000000, 1118616444493232527525055006137429383830293908110049344024921723106219497905891987984423504214855242119614740393680109276378320401840115000000000000) = (8038239497969543794105496574172204843624391021288567401516201262680787406734778317340469221104241234208418238553848158007281243371651523871380374998888929529154064901370856500549859224676350438499092638600000000000000000000, 644434196320246156545172837136684160154537848729916601428576469294333050868582497162854434081580582243409964147780932037360808090644431262992034535629769280271545983805069652432895255333171771517604707210000000000000000000) := by decide
  have hc4 : gaussChunk (901 + 75) 25 (8038239497969543794105496574172204843624391021288567401516201262680787406734778317340469221104241234208418238553848158007281243371651523871380374998888929529154064901370856500549859224676350438499092638600000000000000000000, 644434196320246156545172837136684160154537848729916601428576469294333050868582497162854434081580582243409964147780932037360808090644431262992034535629769280271545983805069652432895255333171771517604707210000000000000000000) = (5926246374383584981246634787572936837412701324022234127019901501064779830443451680761212542746637206862983478757537083881846002393917777532873972438180925800359157926344914745126526991609644868559198703095312411609859587236438284066253653724032569031091957077742005838888150000000000000000000000000, 626380072810468866870195226733099343769568051538509131682749274563797851606859724869367745954522326021445230659686712434311422414133781185538685708216753433960270003773105431562224717543551205619982365719111873878287302776045319186012658734603940850002870354943995456845680000000000000000000000000) := by decide
  rw [hc1, hc2, hc3, hc4]; dsimp only
  have hs1 : scaleDownCount 24 (cmulZ gn_s9.1 (5926246374383584981246634787572936837412701324022234127019901501064779830443451680761212542746637206862983478757537083881846002393917777532873972438180925800359157926344914745126526991609644868559198703095312411609859587236438284066253653724032569031091957077742005838888150000000000000000000000000, 626380072810468866870195226733099343769568051538509131682749274563797851606859724869367745954522326021445230659686712434311422414133781185538685708216753433960270003773105431562224717543551205619982365719111873878287302776045319186012658734603940850002870354943995456845680000000000000000000000000)) gn_s9.2 = ((20005077690019103835353674488011407824255078696298981638505652120265989652045749010947531414671145966148506242350816575200866588049863183368668437737367352783789137058470266444144328851252582532338069650010307128931446266549050251388036883014724510313927574662362599955016428148892703945857957995275153829202331605597761556156178432639513656117954934432577867439012482709743282743796961304073662892774067802989450576, 26640962736742343370680693625657950433962846829086185700559794678274724685520879112836717355131033596898295257514763027825975350011057793921069645893736685032566890763185557174892158180575626346412484280863642664057376249012348803433081977850666393807063824559278535543388895284990555480516974978312178456930460021432510476763813018082150256943058350239177766927725154234032645947981515660589249773605881024792583560), 778) := by decide
  rw [hs1]; dsimp only
  have hs2 : scaleDownCount 24 (20005077690019103835353674488011407824255078696298981638505652120265989652045749010947531414671145966148506242350816575200866588049863183368668437737367352783789137058470266444144328851252582532338069650010307128931446266549050251388036883014724510313927574662362599955016428148892703945857957995275153829202331605597761556156178432639513656117954934432577867439012482709743282743796961304073662892774067802989450576, 26640962736742343370680693625657950433962846829086185700559794678274724685520879112836717355131033596898295257514763027825975350011057793921069645893736685032566890763185557174892158180575626346412484280863642664057376249012348803433081977850666393807063824559278535543388895284990555480516974978312178456930460021432510476763813018082150256943058350239177766927725154234032645947981515660589249773605881024792583560) 778 = ((11322472719238063322590086460384311997110601181097916819989186313702060959547329849814143848579149966934937918629964077035362950610720629763755353129204628557952963614263745978165604651739898936814486374408576957821897367918626126251779927890531575112922454374478589064019434946817725631268293028292109599958407543701977278973958441980289876861, 15078250555932479632211227781162450429664654686826482242182034963694321827306281025177137807009735037960500877247113078521049413263541092246366598156999370936232815279358156336809999981670867336047746753995233432778118724458763155938612418302962851402385398050348032298699226910383946912481849743307876862277043394217931311523379308748599111772), 802) := by decide
  rw [hs2]; dsimp only
  have hs3 : scaleDownCount 24 (11322472719238063322590086460384311997110601181097916819989186313702060959547329849814143848579149966934937918629964077035362950610720629763755353129204628557952963614263745978165604651739898936814486374408576957821897367918626126251779927890531575112922454374478589064019434946817725631268293028292109599958407543701977278973958441980289876861, 15078250555932479632211227781162450429664654686826482242182034963694321827306281025177137807009735037960500877247113078521049413263541092246366598156999370936232815279358156336809999981670867336047746753995233432778118724458763155938612418302962851402385398050348032298699226910383946912481849743307876862277043394217931311523379308748599111772) 802 = ((6408292457761895397462307861083904706060730062505749947626583954966298225816028294872240963631480994767703515461817734475961361494293093716670158788534182709066287561061569412856905698582808210537314917590614750408453280275703692415388298075651297884945140996354708105202, 8533987381541562550066686540897162166686674681129276646837144037885775957585297750984749023056471087500740463427096447319408981264978757106110116998299238837717775774999312807671095531941413579712333913297776831751314483375496942062379485537591797216804180246047785161017), 826) := by decide
  rw [hs3]; dsimp only
  have hs4 : scaleDownCount 24 (6408292457761895397462307861083904706060730062505749947626583954966298225816028294872240963631480994767703515461817734475961361494293093716670158788534182709066287561061569412856905698582808210537314917590614750408453280275703692415388298075651297884945140996354708105202, 8533987381541562550066686540897162166686674681129276646837144037885775957585297750984749023056471087500740463427096447319408981264978757106110116998299238837717775774999312807671095531941413579712333913297776831751314483375496942062379485537591797216804180246047785161017) 826 = ((3626964996297338092866942810597014820022526281868400781230647469412132584087119255574074244528387495777822285695991904773781805017804666410468314792216480647628802746978569738395816946196424581403445, 4830065686874817767784649731372913281579461264174132035842094639686966480707100901960554522606938390892303061328551402859228391373096237851883336192564625159094816638759625607311243448496895638972519), 850) := by decide
  rw [hs4]; dsimp only
  have hs5 : scaleDownCount 24 (3626964996297338092866942810597014820022526281868400781230647469412132584087119255574074244528387495777822285695991904773781805017804666410468314792216480647628802746978569738395816946196424581403445, 4830065686874817767784649731372913281579461264174132035842094639686966480707100901960554522606938390892303061328551402859228391373096237851883336192564625159094816638759625607311243448496895638972519) 850 = gn_s10 := by decide
  exact hs5

private lemma gNormRes_eq : gNormRes = gn_s10 := by
  dsimp [gNormRes]
  rw [gaussNormChunks, gn_step_1, show (1 : ℕ) + 100 = 101 by rfl,
      gaussNormChunks, gn_step_2, show (101 : ℕ) + 100 = 201 by rfl,
      gaussNormChunks, gn_step_3, show (201 : ℕ) + 100 = 301 by rfl,
      gaussNormChunks, gn_step_4, show (301 : ℕ) + 100 = 401 by rfl,
      gaussNormChunks, gn_step_5, show (401 : ℕ) + 100 = 501 by rfl,
      gaussNormChunks, gn_step_6, show (501 : ℕ) + 100 = 601 by rfl,
      gaussNormChunks, gn_step_7, show (601 : ℕ) + 100 = 701 by rfl,
      gaussNormChunks, gn_step_8, show (701 : ℕ) + 100 = 801 by rfl,
      gaussNormChunks, gn_step_9, show (801 : ℕ) + 100 = 901 by rfl,
      gaussNormChunks, gn_step_10, gaussNormChunks]

lemma angleSum_1000_bounds :
    (angLoA : ℝ) / (Sa : ℝ) ≤ Arxiv.«2607.05739».angleSum 1000 ∧
    Arxiv.«2607.05739».angleSum 1000 ≤ (angHiA : ℝ) / (Sa : ℝ) := by
  have hres_eq : gNormRes.1 = (gP, gQ) := by rw [gNormRes_eq]; decide
  have hcnt_ok : gNormRes.2 * 4 * Sa ≤ 10 ^ 10 * B630 := by rw [gNormRes_eq]; decide
  have hw_ok : cmulOkPos Sa 16 wpr wpr wqr wqr = true := by decide
  have hwpr_pos : 0 < wpr := by decide
  have hgP_pos : 0 < gP := by decide
  have hgQ_pos : 0 < gQ := by decide
  have hdot_pos : 0 < dotLoA := by decide
  -- Normalized product direction
  have hbase : ApproxDir 1 ((B630 : ℤ), 0) 0 := by
    refine ⟨1 / (B630 : ℝ), 0, div_pos one_pos B630_posR, by simp, ?_⟩
    have hne : (B630 : ℂ) ≠ 0 := by exact_mod_cast B630_pos.ne'
    simp only [toC, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      Complex.ofReal_zero, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero, mul_zero,
      Complex.exp_zero, mul_one]
    exact (div_mul_cancel₀ 1 hne).symm
  have hgn := gaussNormChunks_sound 10 1 ((B630 : ℤ), 0) 0 0 1 hbase
  dsimp only [gNormRes] at hres_eq
  dsimp only at hgn
  have hIco : Ico 1 (1 + 100 * 10) = Icc 1 1000 := by ext k; simp only [mem_Ico, mem_Icc]; omega
  rw [hIco, one_mul, Nat.sub_zero, zero_add] at hgn
  have hdir := hgn.2
  rw [hres_eq] at hdir
  have hε_le : ((gNormRes.2 : ℕ) : ℝ) * (4 / (B630 : ℝ)) ≤ (10 ^ 10 : ℝ) / (Sa : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff₀ B630_posR Sa_posR]
    have hR : ((gNormRes.2 * 4 * Sa : ℕ) : ℝ) ≤ ((10 ^ 10 * B630 : ℕ) : ℝ) := by exact_mod_cast hcnt_ok
    push_cast at hR; linarith only [hR]
  obtain ⟨r2, θ, hr2, hθ_bd, hz2⟩ := hdir
  have hθ_bd' : |θ| ≤ (10 ^ 10 : ℝ) / (Sa : ℝ) := hθ_bd.trans hε_le
  -- Polar form of angleSum 1000
  obtain ⟨r1, hr1, hz1⟩ := prod_Icc_polar 1000
  -- w and w^(2^16)
  let w : ℂ := ((wpr : ℝ) / (Sa : ℝ) : ℝ) + (((wqr : ℝ) / (Sa : ℝ) : ℝ) : ℂ) * Complex.I
  have hw_re_pos : 0 < w.re := by simp [w]; exact div_pos (by exact_mod_cast hwpr_pos) Sa_posR
  obtain ⟨rw0, hrw0, hw_pol⟩ := c_eq_polar_of_re_pos hw_re_pos
  have hwtan : w.im / w.re = (wqr : ℝ) / (wpr : ℝ) := by
    simp [w]; field_simp [Sa_posR.ne']
  rw [hwtan] at hw_pol
  have hw16_pol : w ^ (2 ^ 16) =
      ((rw0 ^ (2 ^ 16) : ℝ) : ℂ) * Complex.exp (Complex.I * ((65536 * Real.arctan ((wqr : ℝ) / (wpr : ℝ)) : ℝ) : ℂ)) := by
    rw [hw_pol, mul_pow, ← Complex.exp_nat_mul]
    rw [← Complex.ofReal_pow, show (2 ^ 16 : ℕ) = 65536 by norm_num]
    exact congrArg (((rw0 ^ 65536 : ℝ) : ℂ) * ·) (congrArg Complex.exp (by push_cast; ring))
  have hw16_bd := cmulSqPos_sound Sa_pos 16 wpr wpr wqr wqr (z := w) hw_ok
    (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w])
  change (w16.1 : ℝ) / (Sa : ℝ) ≤ (w ^ (2 ^ 16)).re ∧
    (w ^ (2 ^ 16)).re ≤ (w16.2.1 : ℝ) / (Sa : ℝ) ∧
    (w16.2.2.1 : ℝ) / (Sa : ℝ) ≤ (w ^ (2 ^ 16)).im ∧
    (w ^ (2 ^ 16)).im ≤ (w16.2.2.2 : ℝ) / (Sa : ℝ) at hw16_bd
  obtain ⟨hrl, hrh, hil, hih⟩ := hw16_bd
  -- Cross product zP * conj(w^(2^16))
  let zP : ℂ := toC (gP, gQ)
  let cross : ℂ := zP * starRingEnd ℂ (w ^ (2 ^ 16))
  have hzP_re : zP.re = (gP : ℝ) := by simp [zP, toC]
  have hzP_im : zP.im = (gQ : ℝ) := by simp [zP, toC]
  have hcre : cross.re = (gP : ℝ) * (w ^ (2 ^ 16)).re + (gQ : ℝ) * (w ^ (2 ^ 16)).im := by
    dsimp only [cross]; rw [Complex.mul_re, hzP_re, hzP_im, Complex.conj_re, Complex.conj_im]; ring
  have hcim : cross.im = (gQ : ℝ) * (w ^ (2 ^ 16)).re - (gP : ℝ) * (w ^ (2 ^ 16)).im := by
    dsimp only [cross]; rw [Complex.mul_im, hzP_re, hzP_im, Complex.conj_re, Complex.conj_im]; ring
  have hgPR : (0 : ℝ) < (gP : ℝ) := by exact_mod_cast hgP_pos
  have hgQR : (0 : ℝ) < (gQ : ℝ) := by exact_mod_cast hgQ_pos
  have hcre_ge : (dotLoA : ℝ) / (Sa : ℝ) ≤ cross.re := by
    rw [hcre]; dsimp only [dotLoA]; push_cast
    have h1 : (gP : ℝ) * ((w16.1 : ℝ) / (Sa : ℝ)) ≤ (gP : ℝ) * (w ^ (2 ^ 16)).re :=
      mul_le_mul_of_nonneg_left hrl hgPR.le
    have h2 : (gQ : ℝ) * ((w16.2.2.1 : ℝ) / (Sa : ℝ)) ≤ (gQ : ℝ) * (w ^ (2 ^ 16)).im :=
      mul_le_mul_of_nonneg_left hil hgQR.le
    linarith [h1, h2, show ((gP : ℝ) * (w16.1 : ℝ) + (gQ : ℝ) * (w16.2.2.1 : ℝ)) / (Sa : ℝ) =
      (gP : ℝ) * ((w16.1 : ℝ) / (Sa : ℝ)) + (gQ : ℝ) * ((w16.2.2.1 : ℝ) / (Sa : ℝ)) by ring]
  have hdotR : (0 : ℝ) < (dotLoA : ℝ) := by exact_mod_cast hdot_pos
  have hcre_pos : 0 < cross.re := lt_of_lt_of_le (div_pos hdotR Sa_posR) hcre_ge
  have hcim_lo : (crsLoA : ℝ) / (Sa : ℝ) ≤ cross.im := by
    rw [hcim]; dsimp only [crsLoA]; push_cast
    have h1 : (gQ : ℝ) * ((w16.1 : ℝ) / (Sa : ℝ)) ≤ (gQ : ℝ) * (w ^ (2 ^ 16)).re :=
      mul_le_mul_of_nonneg_left hrl hgQR.le
    have h2 : (gP : ℝ) * (w ^ (2 ^ 16)).im ≤ (gP : ℝ) * ((w16.2.2.2 : ℝ) / (Sa : ℝ)) :=
      mul_le_mul_of_nonneg_left hih hgPR.le
    linarith [h1, h2, show ((gQ : ℝ) * (w16.1 : ℝ) - (gP : ℝ) * (w16.2.2.2 : ℝ)) / (Sa : ℝ) =
      (gQ : ℝ) * ((w16.1 : ℝ) / (Sa : ℝ)) - (gP : ℝ) * ((w16.2.2.2 : ℝ) / (Sa : ℝ)) by ring]
  have hcim_hi : cross.im ≤ (crsHiA : ℝ) / (Sa : ℝ) := by
    rw [hcim]; dsimp only [crsHiA]; push_cast
    have h1 : (gQ : ℝ) * (w ^ (2 ^ 16)).re ≤ (gQ : ℝ) * ((w16.2.1 : ℝ) / (Sa : ℝ)) :=
      mul_le_mul_of_nonneg_left hrh hgQR.le
    have h2 : (gP : ℝ) * ((w16.2.2.1 : ℝ) / (Sa : ℝ)) ≤ (gP : ℝ) * (w ^ (2 ^ 16)).im :=
      mul_le_mul_of_nonneg_left hil hgPR.le
    linarith [h1, h2, show ((gQ : ℝ) * (w16.2.1 : ℝ) - (gP : ℝ) * (w16.2.2.1 : ℝ)) / (Sa : ℝ) =
      (gQ : ℝ) * ((w16.2.1 : ℝ) / (Sa : ℝ)) - (gP : ℝ) * ((w16.2.2.1 : ℝ) / (Sa : ℝ)) by ring]
  have hcim_abs : |cross.im| ≤ (epsHiA : ℝ) / (Sa : ℝ) := by
    have h1 : |(crsLoA : ℝ)| ≤ (epsHiA : ℝ) := by
      have : crsLoA.natAbs ≤ epsHiA := le_max_left _ _
      have h := (by exact_mod_cast this : ((crsLoA.natAbs : ℕ) : ℝ) ≤ (epsHiA : ℝ))
      rwa [natCast_natAbs_R] at h
    have h2 : |(crsHiA : ℝ)| ≤ (epsHiA : ℝ) := by
      have : crsHiA.natAbs ≤ epsHiA := le_max_right _ _
      have h := (by exact_mod_cast this : ((crsHiA.natAbs : ℕ) : ℝ) ≤ (epsHiA : ℝ))
      rwa [natCast_natAbs_R] at h
    rw [abs_le]
    constructor
    · have := (abs_le.mp h1).1
      rw [show -((epsHiA : ℝ) / (Sa : ℝ)) = (-(epsHiA : ℝ)) / (Sa : ℝ) from (neg_div _ _).symm]
      exact (div_le_div_of_nonneg_right (by linarith) Sa_posR.le).trans hcim_lo
    · exact hcim_hi.trans (div_le_div_of_nonneg_right (abs_le.mp h2).2 Sa_posR.le)
  obtain ⟨r4, hr4, hcross_pol⟩ := c_eq_polar_of_re_pos hcre_pos
  let φ := Real.arctan (cross.im / cross.re)
  have hφ_bd : |φ| ≤ (epsSaA : ℝ) / (Sa : ℝ) := by
    have hup : ∀ {t : ℝ}, 0 ≤ t → Real.arctan t ≤ t := fun {t} ht => by
      simpa only [Real.tan_arctan] using
        Real.le_tan (Real.arctan_nonneg.mpr ht) (Real.arctan_lt_pi_div_two t)
    have h1 : |φ| ≤ |cross.im / cross.re| := by
      let t := cross.im / cross.re
      rcases le_or_gt 0 t with h | h
      · simpa [φ, t, abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)] using hup h
      · simpa [φ, t, abs_of_nonpos h.le, abs_of_nonpos (Real.arctan_le_zero.mpr h.le)] using hup (neg_nonneg.mpr h.le)
    have h2 : |cross.im / cross.re| ≤ (epsHiA : ℝ) / (dotLoA : ℝ) := by
      rw [abs_div, abs_of_pos hcre_pos]
      exact (div_le_div_of_nonneg_right hcim_abs hcre_pos.le).trans
        (by
          have := div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg epsHiA) Sa_posR.le) (div_pos hdotR Sa_posR) hcre_ge
          simpa [div_div_div_cancel_right₀ Sa_posR.ne'] using this)
    have h3 : (epsHiA : ℝ) / (dotLoA : ℝ) ≤ (epsSaA : ℝ) / (Sa : ℝ) := by
      have hdcast : (dotLoA.toNat : ℝ) = (dotLoA : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hdot_pos.le
      rw [← hdcast, div_le_div_iff₀ (by rwa [hdcast]) Sa_posR]
      have hdiv := (nat_div_bounds (a := epsHiA * Sa) (b := dotLoA.toNat) (by omega)).2
      rw [div_le_iff₀ (by rwa [hdcast])] at hdiv
      dsimp only [epsSaA]; push_cast at hdiv ⊢; linarith
    exact h1.trans (h2.trans h3)
  -- Combine polar equations
  have hconj : starRingEnd ℂ (w ^ (2 ^ 16)) =
      ((rw0 ^ (2 ^ 16) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((65536 * Real.arctan ((wqr : ℝ) / (wpr : ℝ)) : ℝ) : ℂ))) := by
    rw [hw16_pol, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hprod_eq :
      ((r1 * rw0 ^ (2 ^ 16) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Arxiv.«2607.05739».angleSum 1000 -
        65536 * Real.arctan ((wqr : ℝ) / (wpr : ℝ)) : ℝ) : ℂ)) =
      ((r2 * r4 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) := by
    have hL : (∏ k ∈ Icc (1 : ℕ) 1000, ((k : ℂ) + Complex.I)) * starRingEnd ℂ (w ^ (2 ^ 16)) =
        ((r1 * rw0 ^ (2 ^ 16) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Arxiv.«2607.05739».angleSum 1000 -
          65536 * Real.arctan ((wqr : ℝ) / (wpr : ℝ)) : ℝ) : ℂ)) := by
      rw [hz1, hconj]
      push_cast; rw [sub_eq_add_neg, mul_add, mul_neg, Complex.exp_add]; ring
    have hR : (∏ k ∈ Icc (1 : ℕ) 1000, ((k : ℂ) + Complex.I)) * starRingEnd ℂ (w ^ (2 ^ 16)) =
        ((r2 * r4 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) := by
      calc _ = (r2 : ℂ) * (zP * starRingEnd ℂ (w ^ (2 ^ 16))) * Complex.exp (Complex.I * (θ : ℂ)) := by
              rw [hz2]; ring
        _ = (r2 : ℂ) * ((r4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) := by
              change (r2 : ℂ) * cross * _ = _; rw [hcross_pol]
        _ = ((r2 * r4 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) := by
              push_cast; rw [mul_add, Complex.exp_add]; ring
    exact hL.symm.trans hR
  have hexp_pos : ∃ r : ℝ, 0 < r ∧
      Complex.exp (Complex.I * ((Arxiv.«2607.05739».angleSum 1000 -
        65536 * Real.arctan ((wqr : ℝ) / (wpr : ℝ)) - θ - φ : ℝ) : ℂ)) = (r : ℂ) := by
    have hpos1 : 0 < r1 * rw0 ^ (2 ^ 16) := by positivity
    refine ⟨(r2 * r4) / (r1 * rw0 ^ (2 ^ 16)), by positivity, ?_⟩
    have hne : ((r1 * rw0 ^ (2 ^ 16) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos1.ne'
    have hdiv : Complex.exp (Complex.I * ((Arxiv.«2607.05739».angleSum 1000 -
        65536 * Real.arctan ((wqr : ℝ) / (wpr : ℝ)) : ℝ) : ℂ)) =
        (((r2 * r4) / (r1 * rw0 ^ (2 ^ 16)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) := by
      have := congrArg (· / ((r1 * rw0 ^ (2 ^ 16) : ℝ) : ℂ)) hprod_eq
      simp only [mul_div_cancel_left₀ _ hne] at this
      rw [this]; push_cast; ring
    have hexp_sub : Complex.exp (Complex.I * ((Arxiv.«2607.05739».angleSum 1000 -
        65536 * Real.arctan ((wqr : ℝ) / (wpr : ℝ)) - θ - φ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Arxiv.«2607.05739».angleSum 1000 -
        65536 * Real.arctan ((wqr : ℝ) / (wpr : ℝ)) : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((θ + φ : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; exact congrArg Complex.exp (by push_cast; ring)
    rw [hexp_sub, hdiv, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  obtain ⟨m, hm⟩ := exp_I_pos_real_iff hexp_pos
  obtain ⟨haw_lo, haw_hi⟩ := atanRatBounds_sound (sc := Sa) (p := wqr) (q := wpr) (K := 24) hwpr_pos Sa_pos
  change (awRes.1 : ℝ) / (Sa : ℝ) ≤ _ at haw_lo
  change _ ≤ (awRes.2 : ℝ) / (Sa : ℝ) at haw_hi
  obtain ⟨hpi_lo, hpi_hi⟩ := piA_bounds
  obtain ⟨hcr_lo, hcr_hi⟩ := angleSum_1000_crude
  have haw_crude : (8 / 10 : ℝ) < 65536 * Real.arctan ((wqr : ℝ) / (wpr : ℝ)) ∧
      65536 * Real.arctan ((wqr : ℝ) / (wpr : ℝ)) < (11 / 10 : ℝ) := by
    have h1 : (8 / 10 : ℝ) * (Sa : ℝ) < 65536 * (awRes.1 : ℝ) := by
      have : 8 * Sa < 65536 * awRes.1.toNat * 10 := by decide
      have ha1 : 0 ≤ awRes.1 := by decide
      have hR : ((8 * Sa : ℕ) : ℝ) < ((65536 * awRes.1.toNat * 10 : ℕ) : ℝ) := by exact_mod_cast this
      have hc : (awRes.1.toNat : ℝ) = (awRes.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha1
      push_cast at hR; rw [hc] at hR; linarith
    have h2 : 65536 * (awRes.2 : ℝ) < (11 / 10 : ℝ) * (Sa : ℝ) := by
      have : 65536 * awRes.2.toNat * 10 < 11 * Sa := by decide
      have ha2 : 0 ≤ awRes.2 := by decide
      have hR : ((65536 * awRes.2.toNat * 10 : ℕ) : ℝ) < ((11 * Sa : ℕ) : ℝ) := by exact_mod_cast this
      have hc : (awRes.2.toNat : ℝ) = (awRes.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha2
      push_cast at hR; rw [hc] at hR; linarith
    constructor
    · have hw := (div_le_iff₀ Sa_posR).mp haw_lo; nlinarith only [h1, hw, Sa_posR]
    · have hw := (le_div_iff₀ Sa_posR).mp haw_hi; nlinarith only [h2, hw, Sa_posR]
  have herr_small : (angErrA : ℝ) / (Sa : ℝ) < 1 / 100 := by
    rw [div_lt_div_iff₀ Sa_posR (by norm_num)]
    have : 100 * (10 ^ 10 + epsSaA) < Sa := by decide
    have hR : ((100 * (10 ^ 10 + epsSaA) : ℕ) : ℝ) < (Sa : ℝ) := by exact_mod_cast this
    dsimp only [angErrA]; push_cast at hR ⊢; linarith
  have hθφ_bd : |θ + φ| ≤ (angErrA : ℝ) / (Sa : ℝ) := by
    have hadd : (10 ^ 10 : ℝ) / (Sa : ℝ) + (epsSaA : ℝ) / (Sa : ℝ) = (angErrA : ℝ) / (Sa : ℝ) := by
      dsimp only [angErrA]; push_cast; ring
    exact (abs_add_le θ φ).trans (by linarith [hθ_bd', hφ_bd, hadd])
  have hm_eq : m = 1 := by
    have hlo_m : (5 : ℝ) < (m : ℝ) * (2 * Real.pi) := by
      linarith only [hm, hcr_lo, haw_crude.2, (abs_le.mp hθφ_bd).2, herr_small]
    have hhi_m : (m : ℝ) * (2 * Real.pi) < (75 / 10 : ℝ) := by
      linarith only [hm, hcr_hi, haw_crude.1, (abs_le.mp hθφ_bd).1, herr_small]
    have hpi3 : (3.14 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d4]
    have hpi4 : Real.pi < (3.15 : ℝ) := by linarith only [Real.pi_lt_d4]
    by_contra hne
    rcases le_or_gt m 0 with hm0 | hm2
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      nlinarith only [hlo_m, hpi3, hpi4, this]
    · have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
      nlinarith only [hhi_m, hpi3, hpi4, this]
  rw [hm_eq] at hm
  simp only [Int.cast_one, one_mul] at hm
  dsimp only [angLoA, angHiA]
  push_cast
  constructor <;> linarith only [hm, hpi_lo, hpi_hi, haw_lo, haw_hi, (abs_le.mp hθφ_bd).1, (abs_le.mp hθφ_bd).2,
    show (2 * (piLoA : ℝ) + 65536 * (awRes.1 : ℝ) - (angErrA : ℝ)) / (Sa : ℝ) =
      2 * ((piLoA : ℝ) / (Sa : ℝ)) + 65536 * ((awRes.1 : ℝ) / (Sa : ℝ)) - (angErrA : ℝ) / (Sa : ℝ) by ring,
    show (2 * (piHiA : ℝ) + 65536 * (awRes.2 : ℝ) + (angErrA : ℝ)) / (Sa : ℝ) =
      2 * ((piHiA : ℝ) / (Sa : ℝ)) + 65536 * ((awRes.2 : ℝ) / (Sa : ℝ)) + (angErrA : ℝ) / (Sa : ℝ) by ring]

-- Section 5: Real.log (2001 / 2) certification via 2^16-th root and atanh series

private def rp : ℕ := 1000105417164183968064369516353447177999273294596069815088390779339636933863333621668822339806425217942682990308732800813757169099490692359495911964576641130098262396259127722877196184599708342351
private def r16 : ℕ × ℕ := sqPow2 Sa 16 rp rp
private def tLnA : ℕ := 2001 * (Sa / 2)
private def diffLnA : ℕ := max (Int.natAbs ((tLnA : ℤ) - (r16.1 : ℤ))) (Int.natAbs ((tLnA : ℤ) - (r16.2 : ℤ)))
private def logRemA : ℕ := (diffLnA * Sa) / min tLnA r16.1 + 1
private def atLnRes : ℕ × ℕ := atanhRatBounds Sa (rp - Sa) (rp + Sa) 25
private def lnLoA : ℤ := 2 * 65536 * (atLnRes.1 : ℤ) - (logRemA : ℤ)
private def lnHiA : ℤ := 2 * 65536 * (atLnRes.2 : ℤ) + (logRemA : ℤ)

private lemma abs_log_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log (a / b)| ≤ |a - b| / min a b := by
  have h1 : ∀ {x y : ℝ}, 0 < x → x ≤ y → Real.log (y / x) ≤ (y - x) / x := by
    intro x y hx hxy
    have h := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hx hxy) hx)
    have heq : y / x - 1 = (y - x) / x := by field_simp [hx.ne']
    linarith
  rcases le_or_gt a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (Real.log_nonpos (div_pos ha hb).le ((div_le_one hb).mpr h)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    have hinv : -Real.log (a / b) = Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]; simpa only [neg_sub] using h1 ha h
  · rw [min_eq_right h.le, abs_of_nonneg (Real.log_nonneg ((one_le_div hb).mpr h.le)),
      abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact h1 hb h.le

lemma log_2001_div_2_bounds :
    (lnLoA : ℝ) / (Sa : ℝ) ≤ Real.log (2001 / 2 : ℝ) ∧
    Real.log (2001 / 2 : ℝ) ≤ (lnHiA : ℝ) / (Sa : ℝ) := by
  have hrp_gt : Sa < rp := by decide
  have hmin_pos : 0 < min tLnA r16.1 := by decide
  have hr16_pos : 0 < r16.1 := by decide
  have hSa_even : 2 * (Sa / 2) = Sa := by decide
  let r : ℝ := (rp : ℝ) / (Sa : ℝ)
  have hr_pos : 0 < r := div_pos (by exact_mod_cast (lt_trans Sa_pos hrp_gt)) Sa_posR
  have hr16_bd := sqPow2_sound Sa_pos 16 rp rp (x := r) le_rfl le_rfl
  change (r16.1 : ℝ) / (Sa : ℝ) ≤ r ^ (2 ^ 16) ∧ r ^ (2 ^ 16) ≤ (r16.2 : ℝ) / (Sa : ℝ) at hr16_bd
  have htarget_eq : (2001 / 2 : ℝ) = (tLnA : ℝ) / (Sa : ℝ) := by
    dsimp only [tLnA]
    have hSa2 : (2 : ℝ) * ((Sa / 2 : ℕ) : ℝ) = (Sa : ℝ) := by exact_mod_cast hSa_even
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp [Sa_posR.ne']; linarith
  have hsplit_log : Real.log (2001 / 2 : ℝ) =
      65536 * Real.log r + Real.log ((2001 / 2 : ℝ) / r ^ (2 ^ 16)) := by
    have hr16p : 0 < r ^ (2 ^ 16) := pow_pos hr_pos _
    have hpow_eq : (2 : ℕ) ^ 16 = 65536 := by norm_num
    rw [hpow_eq] at hr16p ⊢
    have h2001_eq : (2001 / 2 : ℝ) = r ^ 65536 * ((2001 / 2 : ℝ) / r ^ 65536) :=
      (mul_div_cancel₀ _ hr16p.ne').symm
    conv_lhs => rw [h2001_eq]
    rw [Real.log_mul hr16p.ne' (div_pos (by norm_num) hr16p).ne', Real.log_pow]
    norm_num
  have hrem_bd : |Real.log ((2001 / 2 : ℝ) / r ^ (2 ^ 16))| ≤ (logRemA : ℝ) / (Sa : ℝ) := by
    have h1 := abs_log_div_le (by norm_num : (0 : ℝ) < 2001 / 2) (pow_pos hr_pos (2 ^ 16))
    have hdiff_le : |(2001 / 2 : ℝ) - r ^ (2 ^ 16)| ≤ (diffLnA : ℝ) / (Sa : ℝ) := by
      rw [htarget_eq]
      have hd1 : (Int.natAbs ((tLnA : ℤ) - (r16.1 : ℤ)) : ℕ) ≤ diffLnA := le_max_left _ _
      have hd2 : (Int.natAbs ((tLnA : ℤ) - (r16.2 : ℤ)) : ℕ) ≤ diffLnA := le_max_right _ _
      have hd1R : |(tLnA : ℝ) - (r16.1 : ℝ)| ≤ (diffLnA : ℝ) := by
        have h := (by exact_mod_cast hd1 : ((Int.natAbs ((tLnA : ℤ) - (r16.1 : ℤ)) : ℕ) : ℝ) ≤ (diffLnA : ℝ))
        rwa [natCast_natAbs_R, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
      have hd2R : |(tLnA : ℝ) - (r16.2 : ℝ)| ≤ (diffLnA : ℝ) := by
        have h := (by exact_mod_cast hd2 : ((Int.natAbs ((tLnA : ℤ) - (r16.2 : ℤ)) : ℕ) : ℝ) ≤ (diffLnA : ℝ))
        rwa [natCast_natAbs_R, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
      rw [abs_le]
      constructor
      · have hlo : -((diffLnA : ℝ) / (Sa : ℝ)) ≤ (tLnA : ℝ) / (Sa : ℝ) - (r16.2 : ℝ) / (Sa : ℝ) := by
          rw [← sub_div, ← neg_div]
          exact div_le_div_of_nonneg_right (abs_le.mp hd2R).1 Sa_posR.le
        linarith [hlo, hr16_bd.2]
      · have hhi : (tLnA : ℝ) / (Sa : ℝ) - (r16.1 : ℝ) / (Sa : ℝ) ≤ (diffLnA : ℝ) / (Sa : ℝ) := by
          rw [← sub_div]
          exact div_le_div_of_nonneg_right (abs_le.mp hd1R).2 Sa_posR.le
        linarith [hhi, hr16_bd.1]
    have hmin_ge : (min tLnA r16.1 : ℝ) / (Sa : ℝ) ≤ min (2001 / 2 : ℝ) (r ^ (2 ^ 16)) := by
      rw [htarget_eq]
      exact le_min ((div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left tLnA r16.1) Sa_posR.le))
        ((div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right tLnA r16.1) Sa_posR.le).trans hr16_bd.1)
    have hminR : (0 : ℝ) < (min tLnA r16.1 : ℝ) := by exact_mod_cast hmin_pos
    have h2 : |(2001 / 2 : ℝ) - r ^ (2 ^ 16)| / min (2001 / 2 : ℝ) (r ^ (2 ^ 16)) ≤
        (diffLnA : ℝ) / (min tLnA r16.1 : ℝ) := by
      have := div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg diffLnA) Sa_posR.le)
        (div_pos hminR Sa_posR) hmin_ge
      have := (div_le_div_of_nonneg_right hdiff_le (lt_min (by norm_num : (0 : ℝ) < 2001 / 2) (pow_pos hr_pos _)).le).trans this
      simpa [div_div_div_cancel_right₀ Sa_posR.ne'] using this
    have h3 : (diffLnA : ℝ) / (min tLnA r16.1 : ℝ) ≤ (logRemA : ℝ) / (Sa : ℝ) := by
      rw [div_le_div_iff₀ hminR Sa_posR]
      have hdiv := (nat_div_bounds (a := diffLnA * Sa) (b := min tLnA r16.1) hmin_pos).2
      rw [Nat.cast_min] at hdiv
      rw [div_le_iff₀ hminR] at hdiv
      dsimp only [logRemA]; rw [Nat.cast_add, Nat.cast_one]
      have hmul : ((diffLnA * Sa : ℕ) : ℝ) = (diffLnA : ℝ) * (Sa : ℝ) := Nat.cast_mul _ _
      rw [hmul, Nat.cast_add, Nat.cast_one] at hdiv; exact hdiv
    exact h1.trans (h2.trans h3)
  -- log r = 2 * atanh((rp - Sa) / (rp + Sa))
  have hpq : rp - Sa < rp + Sa := by have := Sa_pos; omega
  have hat := atanhRatBounds_sound (sc := Sa) (p := rp - Sa) (q := rp + Sa) (K := 25) hpq Sa_pos
  have hlog_eq : Real.log (1 + ((rp - Sa : ℕ) : ℝ) / ((rp + Sa : ℕ) : ℝ)) -
      Real.log (1 - ((rp - Sa : ℕ) : ℝ) / ((rp + Sa : ℕ) : ℝ)) = Real.log r := by
    have hsub : ((rp - Sa : ℕ) : ℝ) = (rp : ℝ) - (Sa : ℝ) := Nat.cast_sub hrp_gt.le
    have hrpR : (0 : ℝ) < (rp : ℝ) := by exact_mod_cast (lt_trans Sa_pos hrp_gt)
    have hsum_pos : (0 : ℝ) < (rp : ℝ) + (Sa : ℝ) := add_pos hrpR Sa_posR
    have h1p : 1 + ((rp - Sa : ℕ) : ℝ) / ((rp + Sa : ℕ) : ℝ) = 2 * (rp : ℝ) / ((rp : ℝ) + (Sa : ℝ)) := by
      rw [hsub, Nat.cast_add]; field_simp [hsum_pos.ne']; ring
    have h1m : 1 - ((rp - Sa : ℕ) : ℝ) / ((rp + Sa : ℕ) : ℝ) = 2 * (Sa : ℝ) / ((rp : ℝ) + (Sa : ℝ)) := by
      rw [hsub, Nat.cast_add]; field_simp [hsum_pos.ne']; ring
    rw [h1p, h1m, Real.log_div (mul_pos two_pos hrpR).ne' hsum_pos.ne',
      Real.log_div (mul_pos two_pos Sa_posR).ne' hsum_pos.ne']
    have hdiv : Real.log (2 * (rp : ℝ)) - Real.log (2 * (Sa : ℝ)) = Real.log r := by
      dsimp only [r]
      rw [← Real.log_div (mul_pos two_pos hrpR).ne' (mul_pos two_pos Sa_posR).ne']
      congr 1; field_simp [Sa_posR.ne']
    linarith
  rw [hlog_eq] at hat
  change (atLnRes.1 : ℝ) / (Sa : ℝ) ≤ Real.log r / 2 ∧ Real.log r / 2 ≤ (atLnRes.2 : ℝ) / (Sa : ℝ) at hat
  dsimp only [lnLoA, lnHiA]
  push_cast
  constructor <;> linarith [hsplit_log, hat.1, hat.2, (abs_le.mp hrem_bd).1, (abs_le.mp hrem_bd).2,
    show (2 * 65536 * (atLnRes.1 : ℝ) - (logRemA : ℝ)) / (Sa : ℝ) =
      2 * 65536 * ((atLnRes.1 : ℝ) / (Sa : ℝ)) - (logRemA : ℝ) / (Sa : ℝ) by ring,
    show (2 * 65536 * (atLnRes.2 : ℝ) + (logRemA : ℝ)) / (Sa : ℝ) =
      2 * 65536 * ((atLnRes.2 : ℝ) / (Sa : ℝ)) + (logRemA : ℝ) / (Sa : ℝ) by ring]

-- Section 6: Exact Binet integral representation for the phase constant tail

private lemma tendsto_exp_neg_mul_pow (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Tendsto (fun s : ℝ => Real.exp (-(a * s)) * s ^ k) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hmul : Tendsto (fun s : ℝ => a * s) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha tendsto_id
  have hcomp := h1.comp hmul
  have hscaled := hcomp.const_mul (a ^ k)⁻¹
  simp only [mul_zero] at hscaled
  refine hscaled.congr fun s => ?_
  dsimp only [Function.comp]
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k ha.ne'), one_mul, mul_comm]

private lemma integrable_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => Real.exp (-(a * s))) (Set.Ioi 0) volume := by
  have h := integrableOn_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)
  refine h.congr_fun (fun s _ => by ring_nf) measurableSet_Ioi

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(a * s)) = 1 / a := by
  have h := integral_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)
  have hcongr : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(a * s)) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-a * s) :=
    setIntegral_congr_fun measurableSet_Ioi (fun s _ => by ring_nf)
  rw [hcongr, h]; simp [div_eq_inv_mul]

private lemma integrable_exp_neg_pow_Ioi {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun s : ℝ => Real.exp (-(a * s)) * s ^ k) (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun s : ℝ => ((k.factorial : ℝ) * (2 / a) ^ k) * Real.exp (-((a / 2) * s)))
      (Set.Ioi 0) volume :=
    (integrable_exp_neg_mul_Ioi (by linarith)).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := le_of_lt hs
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : ((a / 2) * s) ^ k / (k.factorial : ℝ) ≤ Real.exp ((a / 2) * s) :=
    Real.pow_div_factorial_le_exp ((a / 2) * s) (by positivity) k
  have hsk : s ^ k ≤ (k.factorial : ℝ) * (2 / a) ^ k * Real.exp ((a / 2) * s) := by
    rw [div_le_iff₀ (by positivity)] at hpow
    rw [mul_pow] at hpow
    have hpos_a : 0 < (a / 2) ^ k := by positivity
    have h1 : s ^ k ≤ Real.exp ((a / 2) * s) * (k.factorial : ℝ) / (a / 2) ^ k :=
      (le_div_iff₀ hpos_a).mpr (by linarith)
    have h2 : Real.exp ((a / 2) * s) * (k.factorial : ℝ) / (a / 2) ^ k =
        (k.factorial : ℝ) * (2 / a) ^ k * Real.exp ((a / 2) * s) := by
      rw [div_pow, div_pow]; field_simp [ha.ne']
    linarith
  have := mul_le_mul_of_nonneg_left hsk (Real.exp_pos (-(a * s))).le
  calc Real.exp (-(a * s)) * s ^ k
      ≤ Real.exp (-(a * s)) * ((k.factorial : ℝ) * (2 / a) ^ k * Real.exp ((a / 2) * s)) := this
    _ = ((k.factorial : ℝ) * (2 / a) ^ k) * (Real.exp (-(a * s)) * Real.exp ((a / 2) * s)) := by ring
    _ = ((k.factorial : ℝ) * (2 / a) ^ k) * Real.exp (-((a / 2) * s)) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma integral_exp_neg_pow_Ioi {a : ℝ} (ha : 0 < a) :
    ∀ k : ℕ, ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(a * s)) * s ^ k =
      (k.factorial : ℝ) / a ^ (k + 1)
  | 0 => by simpa using integral_exp_neg_mul_Ioi ha
  | k + 1 => by
    let F (s : ℝ) := -(Real.exp (-(a * s)) * s ^ (k + 1)) / a
    let F' (s : ℝ) := Real.exp (-(a * s)) * s ^ (k + 1) -
      ((k + 1 : ℕ) : ℝ) / a * (Real.exp (-(a * s)) * s ^ k)
    have hderiv (s : ℝ) (_hs : s ∈ Set.Ioi (0 : ℝ)) : HasDerivAt F (F' s) s := by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(a * x))) (-a * Real.exp (-(a * s))) s := by
        have := ((hasDerivAt_id s).const_mul a).neg.exp
        refine this.congr_deriv ?_; dsimp only [id, Pi.neg_apply]; ring
      have h2 := hasDerivAt_pow (k + 1) s
      refine ((h1.mul h2).neg.div_const a).congr_deriv ?_
      dsimp only [F']; push_cast; field_simp [ha.ne']; ring
    have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by dsimp [F]; fun_prop
    have htend : Tendsto F atTop (𝓝 0) := by
      dsimp only [F]
      have h := ((tendsto_exp_neg_mul_pow a ha (k + 1)).neg).div_const a
      simpa using h
    have hint1 := integrable_exp_neg_pow_Ioi ha (k + 1)
    have hint2 := (integrable_exp_neg_pow_Ioi ha k).const_mul (((k + 1 : ℕ) : ℝ) / a)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hint1.sub hint2) htend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hsub : ∫ s in Set.Ioi (0 : ℝ), F' s =
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(a * s)) * s ^ (k + 1)) -
        ((k + 1 : ℕ) : ℝ) / a * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(a * s)) * s ^ k := by
      rw [integral_sub hint1 hint2, integral_const_mul]
    rw [hsub, integral_exp_neg_pow_Ioi ha k] at hftc
    have : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(a * s)) * s ^ (k + 1) =
        ((k + 1 : ℕ) : ℝ) / a * ((k.factorial : ℝ) / a ^ (k + 1)) := by linarith
    rw [this, Nat.factorial_succ, pow_succ]; push_cast; field_simp [ha.ne']; ring

private lemma integral_exp_neg_cos_Ioi {t u : ℝ} (ht : 0 < t) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t * s)) * Real.cos (u * s) = t / (t ^ 2 + u ^ 2) := by
  have hden : t ^ 2 + u ^ 2 ≠ 0 := by positivity
  let F (s : ℝ) := Real.exp (-(t * s)) * (u * Real.sin (u * s) - t * Real.cos (u * s)) / (t ^ 2 + u ^ 2)
  have hderiv (s : ℝ) (_hs : s ∈ Set.Ioi (0 : ℝ)) :
      HasDerivAt F (Real.exp (-(t * s)) * Real.cos (u * s)) s := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(t * x))) (-t * Real.exp (-(t * s))) s := by
      refine (((hasDerivAt_id s).const_mul t).neg.exp).congr_deriv ?_; dsimp only [id, Pi.neg_apply]; ring
    have hs' : HasDerivAt (fun x : ℝ => Real.sin (u * x)) (u * Real.cos (u * s)) s := by
      refine (((hasDerivAt_id s).const_mul u).sin).congr_deriv ?_; dsimp only [id]; ring
    have hc' : HasDerivAt (fun x : ℝ => Real.cos (u * x)) (-u * Real.sin (u * s)) s := by
      refine (((hasDerivAt_id s).const_mul u).cos).congr_deriv ?_; dsimp only [id]; ring
    have h2 := (hs'.const_mul u).sub (hc'.const_mul t)
    refine ((h1.mul h2).div_const (t ^ 2 + u ^ 2)).congr_deriv ?_
    dsimp only [Pi.sub_apply]; field_simp [hden]; ring
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by dsimp [F]; fun_prop
  have htend : Tendsto F atTop (𝓝 0) := by
    have hbd (s : ℝ) : ‖F s‖ ≤ ((|u| + |t|) / (t ^ 2 + u ^ 2)) * Real.exp (-(t * s)) := by
      dsimp only [F]
      rw [norm_div, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (by positivity : 0 ≤ t ^ 2 + u ^ 2)]
      have hsc : ‖u * Real.sin (u * s) - t * Real.cos (u * s)‖ ≤ |u| + |t| := by
        calc |u * Real.sin (u * s) - t * Real.cos (u * s)|
            ≤ |u * Real.sin (u * s)| + |t * Real.cos (u * s)| := abs_sub _ _
          _ = |u| * |Real.sin (u * s)| + |t| * |Real.cos (u * s)| := by rw [abs_mul, abs_mul]
          _ ≤ |u| * 1 + |t| * 1 := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
              · exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |u| + |t| := by ring
      have := mul_le_mul_of_nonneg_left hsc (Real.exp_pos (-(t * s))).le
      have hdiv := div_le_div_of_nonneg_right this (by positivity : 0 ≤ t ^ 2 + u ^ 2)
      linarith [show Real.exp (-(t * s)) * (|u| + |t|) / (t ^ 2 + u ^ 2) =
        ((|u| + |t|) / (t ^ 2 + u ^ 2)) * Real.exp (-(t * s)) by ring]
    have h0 : Tendsto (fun s : ℝ => ((|u| + |t|) / (t ^ 2 + u ^ 2)) * Real.exp (-(t * s))) atTop (𝓝 0) := by
      have := (tendsto_exp_neg_mul_pow t ht 0).const_mul ((|u| + |t|) / (t ^ 2 + u ^ 2))
      simpa using this
    exact squeeze_zero_norm hbd h0
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-(t * s)) * Real.cos (u * s)) (Set.Ioi 0) volume := by
    refine (integrable_exp_neg_mul_Ioi ht).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hF0 : F 0 = -t / (t ^ 2 + u ^ 2) := by simp [F]
  rw [hF0, zero_sub, neg_div, neg_neg] at hftc; exact hftc

private noncomputable def gKer (s : ℝ) : ℝ :=
  (2 * Real.sinh (s / 2) - Real.sin s) / (s * (2 * Real.sinh (s / 2)))

private lemma two_sinh_half_ge {s : ℝ} (hs : 0 ≤ s) : s ≤ 2 * Real.sinh (s / 2) := by
  have h := nonneg_seg (b := s / 2) (by linarith) (f := fun x => Real.sinh x - x)
    (g := fun x => Real.cosh x - 1) (by simp)
    (fun x _ => (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x))
    (fun x _ => by linarith [Real.one_le_cosh x])
  linarith

private lemma gKer_bounds {s : ℝ} (hs : 0 < s) : 0 ≤ gKer s ∧ gKer s ≤ 1 := by
  have hsh : s ≤ 2 * Real.sinh (s / 2) := two_sinh_half_ge hs.le
  have hsh_pos : 0 < 2 * Real.sinh (s / 2) := lt_of_lt_of_le hs hsh
  have hden_pos : 0 < s * (2 * Real.sinh (s / 2)) := mul_pos hs hsh_pos
  have hsin_le : Real.sin s ≤ s := Real.sin_le hs.le
  constructor
  · exact div_nonneg (by linarith) hden_pos.le
  · dsimp only [gKer]; rw [div_le_one hden_pos]
    by_cases h2 : 2 ≤ s
    · have := Real.neg_one_le_sin s
      nlinarith
    · by_cases h1 : 1 ≤ s
      · have hpi : s ≤ Real.pi := by linarith [Real.pi_gt_d4]
        have hsin0 : 0 ≤ Real.sin s := Real.sin_nonneg_of_mem_Icc ⟨by linarith, hpi⟩
        nlinarith
      · -- 0 < s < 1: 2 sinh(s/2) <= s + s^3/12 and sin s >= s - s^3/6
        have hsh_hi : 2 * Real.sinh (s / 2) ≤ s + s ^ 3 / 12 := by
          let x := s / 2
          have hx0 : 0 ≤ x := by dsimp [x]; linarith
          have hx1 : x ≤ 1 / 2 := by dsimp [x]; linarith
          have hb1 := Real.exp_bound (x := x) (n := 3) (by rw [abs_of_nonneg hx0]; linarith) (by omega)
          have hb2 := Real.exp_bound (x := -x) (n := 3) (by rw [abs_neg, abs_of_nonneg hx0]; linarith) (by omega)
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb1 hb2
          norm_num at hb1 hb2
          rw [abs_of_nonneg hx0] at hb1
          rw [abs_of_nonneg hx0] at hb2
          have hsh_eq : 2 * Real.sinh x = Real.exp x - Real.exp (-x) := by
            rw [Real.sinh_eq]; ring
          have hhi1 := (abs_le.mp hb1).2
          have hlo2 := (abs_le.mp hb2).1
          have : 2 * Real.sinh x ≤ 2 * x + (4 / 9) * x ^ 3 := by linarith
          have hcube : 2 * x + (4 / 9) * x ^ 3 ≤ s + s ^ 3 / 12 := by
            dsimp [x]; nlinarith [pow_nonneg hs.le 3]
          linarith
        have hsin_lo : s - s ^ 3 / 6 ≤ Real.sin s := by
          have hc : ∀ y ∈ Set.Icc (0 : ℝ) s, 1 - y ^ 2 / 2 ≤ Real.cos y := fun y hy => by
            have := nonneg_seg hy.1 (f := fun z => Real.cos z - (1 - z ^ 2 / 2))
              (g := fun z => z - Real.sin z) (by simp)
              (fun z _ => (Real.hasDerivAt_cos z).sub
                (((hasDerivAt_pow 2 z).div_const 2).const_sub 1) |>.congr_deriv (by ring))
              (fun z hz => by linarith [Real.sin_le hz.1])
            linarith
          have := nonneg_seg hs.le (f := fun z => Real.sin z - (z - z ^ 3 / 6))
            (g := fun z => Real.cos z - (1 - z ^ 2 / 2)) (by simp)
            (fun z _ => (Real.hasDerivAt_sin z).sub
              ((hasDerivAt_id z).sub ((hasDerivAt_pow 3 z).div_const 6)) |>.congr_deriv (by ring))
            (fun z hz => by linarith [hc z hz])
          linarith
        nlinarith [pow_nonneg hs.le 2]

private lemma defect_eq_laplace {t : ℝ} (ht : 1 / 2 < t) :
    Real.log (1 + (1 / t) / 2) - Real.log (1 - (1 / t) / 2) - Real.arctan (1 / t) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t * s)) * ((2 * Real.sinh (s / 2) - Real.sin s) / s) := by
  have ht0 : 0 < t := by linarith
  have hlog_int : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t * s)) * (2 * Real.sinh (s / 2) / s) =
      Real.log (1 + (1 / t) / 2) - Real.log (1 - (1 / t) / 2) := by
    have hinner (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) :
        Real.exp (-(t * s)) * (2 * Real.sinh (s / 2) / s) =
          ∫ u in Set.Ioc (-(1 / 2) : ℝ) (1 / 2), Real.exp (-((t - u) * s)) := by
      have hs0 : (0 : ℝ) < s := hs
      have hint_u : ∫ u in Set.Ioc (-(1 / 2) : ℝ) (1 / 2), Real.exp (u * s) = 2 * Real.sinh (s / 2) / s := by
        rw [← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
        have hderiv (u : ℝ) (_ : u ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2)) :
            HasDerivAt (fun x : ℝ => Real.exp (x * s) / s) (Real.exp (u * s)) u := by
          refine (((hasDerivAt_id u).mul_const s).exp.div_const s).congr_deriv ?_
          dsimp only [id]; field_simp [hs0.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun x : ℝ => Real.exp (x * s)).intervalIntegrable _ _)]
        rw [Real.sinh_eq]; field_simp [hs0.ne']
      rw [← hint_u, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u _; dsimp only; rw [← Real.exp_add]; congr 1; ring
    have hswap_int : Integrable (Function.uncurry fun s u : ℝ => Real.exp (-((t - u) * s)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (1 / 2)))) := by
      have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-((t - 1 / 2) * p.1)))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (1 / 2)))) := by
        exact (integrable_exp_neg_mul_Ioi (by linarith)).comp_fst
          (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (1 / 2)))
      refine hdom.mono' (by fun_prop) ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
      obtain ⟨hs, hu⟩ := hp
      rw [Function.uncurry, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have : (t - 1 / 2) * p.1 ≤ (t - p.2) * p.1 :=
        mul_le_mul_of_nonneg_right (by linarith [hu.2]) (le_of_lt hs)
      linarith
    calc ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t * s)) * (2 * Real.sinh (s / 2) / s)
        = ∫ s in Set.Ioi (0 : ℝ), ∫ u in Set.Ioc (-(1 / 2) : ℝ) (1 / 2), Real.exp (-((t - u) * s)) :=
          setIntegral_congr_fun measurableSet_Ioi hinner
      _ = ∫ u in Set.Ioc (-(1 / 2) : ℝ) (1 / 2), ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((t - u) * s)) :=
          integral_integral_swap hswap_int
      _ = ∫ u in Set.Ioc (-(1 / 2) : ℝ) (1 / 2), 1 / (t - u) :=
          setIntegral_congr_fun measurableSet_Ioc fun u hu =>
            integral_exp_neg_mul_Ioi (by linarith [hu.2])
      _ = Real.log (t + 1 / 2) - Real.log (t - 1 / 2) := by
          rw [← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
          have hderiv (u : ℝ) (hu : u ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2)) :
              HasDerivAt (fun x : ℝ => -Real.log (t - x)) (1 / (t - u)) u := by
            rw [Set.uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hu
            have hne : t - u ≠ 0 := by linarith [hu.2]
            refine (((hasDerivAt_id u).const_sub t).log hne).neg.congr_deriv ?_
            dsimp only [id]; field_simp [hne]
          have hcont : ContinuousOn (fun u : ℝ => 1 / (t - u)) (Set.uIcc (-(1 / 2 : ℝ)) (1 / 2)) := by
            rw [Set.uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
            exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
              fun u hu => by linarith [hu.2]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
          ring_nf
      _ = Real.log (1 + (1 / t) / 2) - Real.log (1 - (1 / t) / 2) := by
          have ha : 1 + (1 / t) / 2 = (t + 1 / 2) / t := by field_simp [ht0.ne']
          have hb : 1 - (1 / t) / 2 = (t - 1 / 2) / t := by field_simp [ht0.ne']
          rw [ha, hb, Real.log_div (by linarith) ht0.ne', Real.log_div (by linarith) ht0.ne']
          ring
  have hsin_int : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t * s)) * (Real.sin s / s) =
      Real.arctan (1 / t) := by
    have hinner (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) :
        Real.exp (-(t * s)) * (Real.sin s / s) =
          ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-(t * s)) * Real.cos (u * s) := by
      have hs0 : (0 : ℝ) < s := hs
      have hint_u : ∫ u in Set.Ioc (0 : ℝ) 1, Real.cos (u * s) = Real.sin s / s := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hderiv (u : ℝ) (_ : u ∈ Set.uIcc (0 : ℝ) 1) :
            HasDerivAt (fun x : ℝ => Real.sin (x * s) / s) (Real.cos (u * s)) u := by
          refine (((hasDerivAt_id u).mul_const s).sin.div_const s).congr_deriv ?_
          dsimp only [id]; field_simp [hs0.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun x : ℝ => Real.cos (x * s)).intervalIntegrable _ _)]
        simp
      rw [← hint_u, ← integral_const_mul]
    have hswap_int : Integrable (Function.uncurry fun s u : ℝ => Real.exp (-(t * s)) * Real.cos (u * s))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-(t * p.1)))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        exact (integrable_exp_neg_mul_Ioi ht0).comp_fst
          (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
      rw [Function.uncurry, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    calc ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t * s)) * (Real.sin s / s)
        = ∫ s in Set.Ioi (0 : ℝ), ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-(t * s)) * Real.cos (u * s) :=
          setIntegral_congr_fun measurableSet_Ioi hinner
      _ = ∫ u in Set.Ioc (0 : ℝ) 1, ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t * s)) * Real.cos (u * s) :=
          integral_integral_swap hswap_int
      _ = ∫ u in Set.Ioc (0 : ℝ) 1, t / (t ^ 2 + u ^ 2) :=
          setIntegral_congr_fun measurableSet_Ioc fun _ _ => integral_exp_neg_cos_Ioi ht0
      _ = Real.arctan (1 / t) := by
          rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          have hderiv (u : ℝ) (_ : u ∈ Set.uIcc (0 : ℝ) 1) :
              HasDerivAt (fun x : ℝ => Real.arctan (x / t)) (t / (t ^ 2 + u ^ 2)) u := by
            refine (((hasDerivAt_id u).div_const t).arctan).congr_deriv ?_
            dsimp only [id]; field_simp [ht0.ne']
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((continuous_const.div (by fun_prop) fun u => by positivity).intervalIntegrable _ _)]
          simp
  have hint_sh : IntegrableOn (fun s : ℝ => Real.exp (-(t * s)) * (2 * Real.sinh (s / 2) / s))
      (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun s : ℝ => Real.exp (-((t - 1 / 2) * s)) + Real.exp (-(t * s)))
        (Set.Ioi 0) volume :=
      (integrable_exp_neg_mul_Ioi (by linarith)).add (integrable_exp_neg_mul_Ioi ht0)
    have hle : ∀ s ∈ Set.Ioi (0 : ℝ),
        ‖Real.exp (-(t * s)) * (2 * Real.sinh (s / 2) / s)‖ ≤
          Real.exp (-((t - 1 / 2) * s)) + Real.exp (-(t * s)) := by
      intro s hs
      have hs0 : 0 < s := hs
      have hsh0 : 0 ≤ 2 * Real.sinh (s / 2) := le_trans hs0.le (two_sinh_half_ge hs0.le)
      rw [Real.norm_of_nonneg (by positivity)]
      have hbound : 2 * Real.sinh (s / 2) / s ≤ Real.exp (s / 2) := by
        rw [div_le_iff₀ hs0, Real.sinh_eq]
        have : Real.exp (s / 2) - Real.exp (-(s / 2)) ≤ s * Real.exp (s / 2) := by
          have h1 : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
          have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (s / 2)).le
          calc Real.exp (s / 2) - Real.exp (-(s / 2))
              = (1 - Real.exp (-s)) * Real.exp (s / 2) := by
                  rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
            _ ≤ s * Real.exp (s / 2) := this
        linarith
      have := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-(t * s))).le
      have hcomb : Real.exp (-(t * s)) * Real.exp (s / 2) = Real.exp (-((t - 1 / 2) * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith [Real.exp_pos (-(t * s))]
    exact hdom.mono' (by fun_prop) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hle s hs)
  have hint_sin : IntegrableOn (fun s : ℝ => Real.exp (-(t * s)) * (Real.sin s / s))
      (Set.Ioi 0) volume := by
    refine (integrable_exp_neg_mul_Ioi ht0).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_div, abs_of_pos hs0]
    have hss : |Real.sin s| / s ≤ 1 := by
      rw [div_le_one hs0]; exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hs0)
    exact mul_le_of_le_one_right (Real.exp_pos _).le hss
  rw [← hlog_int, ← hsin_int, ← integral_sub hint_sh hint_sin]
  apply setIntegral_congr_fun measurableSet_Ioi; intro s _; ring

theorem binet_identity_1000 :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    (∑' r : ℕ, d (1 / (((1000 + r : ℕ) : ℝ) + 1))) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((2001 / 2 : ℝ) * s)) * gKer s := by
  intro d
  let f (r : ℕ) (s : ℝ) : ℝ :=
    Real.exp (-((((1000 + r : ℕ) : ℝ) + 1) * s)) * ((2 * Real.sinh (s / 2) - Real.sin s) / s)
  have hf_nn (r : ℕ) {s : ℝ} (hs : 0 < s) : 0 ≤ f r s := by
    dsimp [f]
    have hsh := two_sinh_half_ge hs.le
    have hsin := Real.sin_le hs.le
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith) hs.le)
  have hf_int (r : ℕ) : IntegrableOn (f r) (Set.Ioi 0) volume := by
    have ht : (1 / 2 : ℝ) < ((1000 + r : ℕ) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (1000 + r : ℕ) := Nat.cast_nonneg _
      linarith
    have hdom : IntegrableOn (fun s : ℝ => Real.exp (-((((1000 + r : ℕ) : ℝ) + 1 / 2) * s)))
        (Set.Ioi 0) volume := integrable_exp_neg_mul_Ioi (by linarith)
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_of_nonneg (hf_nn r hs0)]
    have hg := (gKer_bounds hs0).2
    have hsh_pos : 0 < 2 * Real.sinh (s / 2) := lt_of_lt_of_le hs0 (two_sinh_half_ge hs0.le)
    have h1 : (2 * Real.sinh (s / 2) - Real.sin s) / s ≤ 2 * Real.sinh (s / 2) := by
      rw [div_le_iff₀ hs0]
      have := (div_le_one (mul_pos hs0 hsh_pos)).mp hg; linarith
    have h2 : 2 * Real.sinh (s / 2) ≤ Real.exp (s / 2) := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos (-(s / 2))]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos (-((((1000 + r : ℕ) : ℝ) + 1) * s))).le
    calc f r s ≤ Real.exp (-((((1000 + r : ℕ) : ℝ) + 1) * s)) * Real.exp (s / 2) := h3
      _ = Real.exp (-((((1000 + r : ℕ) : ℝ) + 1 / 2) * s)) := by rw [← Real.exp_add]; congr 1; ring
  have hd_eq (r : ℕ) : d (1 / (((1000 + r : ℕ) : ℝ) + 1)) = ∫ s in Set.Ioi (0 : ℝ), f r s :=
    defect_eq_laplace (by have : (0 : ℝ) ≤ (1000 + r : ℕ) := Nat.cast_nonneg _; linarith)
  have hsum_pt {s : ℝ} (hs : 0 < s) :
      (∑' r : ℕ, ENNReal.ofReal (f r s)) =
        ENNReal.ofReal (Real.exp (-((2001 / 2 : ℝ) * s)) * gKer s) := by
    have hgeom : HasSum (fun r : ℕ => Real.exp (-s) ^ r) (1 - Real.exp (-s))⁻¹ :=
      hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have hts : HasSum (fun r : ℕ => f r s) (Real.exp (-((2001 / 2 : ℝ) * s)) * gKer s) := by
      have hfac := hgeom.mul_left (Real.exp (-(1001 * s)) * ((2 * Real.sinh (s / 2) - Real.sin s) / s))
      have heq_f : ∀ r : ℕ,
          f r s = Real.exp (-(1001 * s)) * ((2 * Real.sinh (s / 2) - Real.sin s) / s) * Real.exp (-s) ^ r := by
        intro r; dsimp only [f]
        rw [← Real.exp_nat_mul]
        have hexp : Real.exp (-(1001 * s)) * Real.exp ((r : ℝ) * -s) =
            Real.exp (-((((1000 + r : ℕ) : ℝ) + 1) * s)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [← hexp]; ring
      have hval : Real.exp (-(1001 * s)) * ((2 * Real.sinh (s / 2) - Real.sin s) / s) * (1 - Real.exp (-s))⁻¹ =
          Real.exp (-((2001 / 2 : ℝ) * s)) * gKer s := by
        have hsh_pos : 0 < 2 * Real.sinh (s / 2) := lt_of_lt_of_le hs (two_sinh_half_ge hs.le)
        have h1me_pos : 0 < 1 - Real.exp (-s) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -s < 0)]
        have hsh_eq : 2 * Real.sinh (s / 2) = Real.exp (s / 2) * (1 - Real.exp (-s)) := by
          rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]
          rw [show s / 2 + -s = -(s / 2) by ring]; ring
        have hexp_eq : Real.exp (-(1001 * s)) = Real.exp (-((2001 / 2 : ℝ) * s)) * Real.exp (-(s / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        dsimp only [gKer]
        rw [hsh_eq, hexp_eq]
        have he1 : Real.exp (-(s / 2)) * Real.exp (s / 2) = 1 := by rw [← Real.exp_add]; simp
        field_simp [hs.ne', h1me_pos.ne', (Real.exp_pos (s / 2)).ne']
        rw [he1]; ring
      rw [hval] at hfac
      exact hfac.congr_fun heq_f
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => hf_nn r hs) hts.summable, hts.tsum_eq]
  have hsum_d : Summable (fun r : ℕ => d (1 / (((1000 + r : ℕ) : ℝ) + 1))) := by
    have h1 := (summable_nat_add_iff (f := fun r : ℕ => d (1 / ((r : ℝ) + 1))) 1000).mpr
      ArctanR1H2R2H2Tail.defect_summable
    exact h1.congr fun r => by simp [Nat.add_comm]
  have hd_nn (r : ℕ) : 0 ≤ d (1 / (((1000 + r : ℕ) : ℝ) + 1)) := by
    rw [hd_eq r]
    exact setIntegral_nonneg measurableSet_Ioi fun s hs => hf_nn r hs
  have hg_cont : ContinuousOn (fun s : ℝ => Real.exp (-((2001 / 2 : ℝ) * s)) * gKer s) (Set.Ioi 0) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_)
    have hs0 : 0 < s := hs
    exact mul_ne_zero hs0.ne' (lt_of_lt_of_le hs0 (two_sinh_half_ge hs0.le)).ne'
  have hg_int : IntegrableOn (fun s : ℝ => Real.exp (-((2001 / 2 : ℝ) * s)) * gKer s)
      (Set.Ioi 0) volume := by
    refine (integrable_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2001 / 2)).mono'
      (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hgb := gKer_bounds hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hgb.1)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hgb.2
  have hlhs : ENNReal.ofReal (∑' r : ℕ, d (1 / (((1000 + r : ℕ) : ℝ) + 1))) =
      ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), Real.exp (-((2001 / 2 : ℝ) * s)) * gKer s) := by
    calc ENNReal.ofReal (∑' r : ℕ, d (1 / (((1000 + r : ℕ) : ℝ) + 1)))
        = ∑' r : ℕ, ENNReal.ofReal (d (1 / (((1000 + r : ℕ) : ℝ) + 1))) :=
          ENNReal.ofReal_tsum_of_nonneg hd_nn hsum_d
      _ = ∑' r : ℕ, ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (f r s) := by
          congr 1; ext r; rw [hd_eq r]
          exact ofReal_integral_eq_lintegral_ofReal (hf_int r)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hf_nn r hs)
      _ = ∫⁻ s in Set.Ioi (0 : ℝ), ∑' r : ℕ, ENNReal.ofReal (f r s) :=
          (lintegral_tsum fun r => (by fun_prop : Measurable (fun s => ENNReal.ofReal (f r s))).aemeasurable).symm
      _ = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((2001 / 2 : ℝ) * s)) * gKer s) := by
          apply setLIntegral_congr_fun measurableSet_Ioi; intro s hs; exact hsum_pt hs
      _ = ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), Real.exp (-((2001 / 2 : ℝ) * s)) * gKer s) :=
          (ofReal_integral_eq_lintegral_ofReal hg_int
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                exact mul_nonneg (Real.exp_pos _).le (gKer_bounds hs).1)).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hd_nn)
    (setIntegral_nonneg measurableSet_Ioi fun s hs => mul_nonneg (Real.exp_pos _).le (gKer_bounds hs).1)).mp hlhs

-- Section 7: Order-36 Binet expansion, exact integer checkDelta/checkCM, and tail bounds

private def cTable : List ℤ := [
  2083333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333,
  -164930555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556,
  7802166005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291005291,
  -273097339340828924162257495590828924162257495590828924162257495590828924162257495590828924162257495590828924162257495590828924162257495590828924162257495590828924162257495590828924162257,
  8055084654205747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955747955748,
  -217459665512127328016878281428545978810529075079339629604179868730133280397830662380926931191481456031720581985132249682514232778783043333307883572433836984101534366084630634895185160,
  5639732688085180214120910769940752304068000717030699394015090664120646483962180611210593573909270558300540663856360505390487753803450452480434843750540399570381933697630346660329024,
  -143973827251908530230134479473103811728150352488976827601166225504849843474182098520722859347197971536595875220213844552468891093229717568341906966245590584214922839261463600087939,
  3655472449216829553420149481815701259944194284922129016231894550213430722099426748277841671664437937938891276691634001549520713651603174403847629603168985913636730428684377255359,
  -92655325415682438124952996885008613210503637128011912547447543010604380885325155709256606459430592871027412799175619201799152845736705289807120716760909958580728176954115561061,
  2347401878471428463534686931394767105719371794407377279996145077933120243620541468672763260019670941050858758861052676653084489505300486221128431492056313489005930089862357945,
  -59463117081856157221014400035832356935000588119639466462301573646427391504214200931367852922996416631384489739473942339462322048641297602550564318894536494452650967478817948,
  1506236019520198702968921686825451334999431516462411901688080169691493831146205910588707962492064737205448766557467634805386929007985179445032010189494852551737560217695107,
  -38153517152842438935131682841377950950509212535931731302702648278526387179376765540463437376455731089899419871449389444351486452609273100876430851920929901799589000858399,
  966440599213181665939793329291064860952363808126841361378797627320037724555225494251437210123491066902467895217410368928592620559457792009177699370068560364759900574328,
  -24480230926804598410129975546357869371831658552665886339362540972865834592810500936419153800350275236314333818221092917922754109634245924416013030794215156127139065888,
  620091522300162942936261785741077400703906498754199347706935313604131103454595266485982381332722861673268050781256911678571462243682739209380905542376260902536707125,
  -15707101935024884519750943953712075864663101799637971766514704796073379851285049353723808796850075404830979388087977163425181751263889053089750873035328052998992736,
  397865541074302532669960117090877809153070929797072787671502285865958315812745852686269452929768739147579034484693521371954302359045939412558595031261140384856303,
  -10078051895398690799320976394430111354829223599543659099346213209888439388560227492863443214609907897741540060253877375354245337834804225619379858940231275062398,
  255280036759296721199435131265364086501610987518364499662383376909091675275707793322316805513785499140025536450353814118111566435946287696369139758189795746694,
  -6466318871473100138563878059859033924885571572985825943978905550038423003958090610097191375859787694003205264838639509446516093546404027381479316318375450811,
  163793770468479725729699731233607259009296342373434729107409673050991596352619915231391100885609234642865742785937446284880652570292904256114656395945528195,
  -4148944674288778612477733720105461160032722836063086546512613521186715935496883366826969666657549625338583574096082077951301185063744933942986703935731607,
  105093996316453128261090492795399413383026412717493086519425836358455927483430522939621075138541788494075739628650078279282109613078901144395396982484889,
  -2662062025122103968590924865448458999294094007133993306048502430636806573577066891495895887856688826509578293988466859936720844760668945136310601364076,
  67430818828675577210164650017919294061217559199483856117159667738501858981200922294754217995828491813217656062964404275477103981443454095865093093527,
  -1708042594423380464684178237077383898694970152324669440965610117296025689529929623711941426783201921246974430512446830414987405810688258675265075767,
  43265224344626716865007727168859611641190130221508041515236688536092768375707078384737333637738542229112435582425684833959631530541300354663013236,
  -1095920935287217371706884336011458154916572112047475050979870226931142092846702482152997622748318078613192851613006335557631807870158796638486253,
  27760001585429684867741325657836908147032794022521618631122857196290292491942084409913260914690625403201847652442826541125355806649158844176064,
  -703169054637227227563666022171987198784239438912746350010061795134658095085675116685746371001982012830528067601695954187922849890102395549110,
  17811480229126885704028854933100509672863584260151879191191809385561937346663360634023159111074510945008883121548802499227871734241883483088,
  -451170064809308409510870777817566654550677855722617061438951803829837329417749572169535637195059838117799146629818917262682172073728802480,
  11428271247617342866598391310028479344035815519028358101948622126989450440530425627607857569688659087620818948396309970740639828959155011,
  -289481492448571348852000746592444528134032163391984962627769411058512358986443513654672093603172911100837172402691367301036120335763429,
  7332651864359928115125295072151406059262067182008698455726197311566684334336099885382218523980395554485275241022260878165329084674620
]

private def cInt (j : ℕ) : ℤ := cTable.getD j 0

private def deltaSumInt (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    let j := k
    let term : ℤ := ((4 ^ (j + 1) * (Nat.factorial (2 * n + 1) / Nat.factorial (2 * n - 2 * j - 1)) : ℕ) : ℤ) * cInt j
    deltaSumInt n k + term

private def checkDeltaOne (n : ℕ) : Bool :=
  let Dn : ℕ := 4 ^ n * Nat.factorial (2 * n + 1)
  let sgn : ℤ := if n % 2 = 0 then 1 else -1
  let lhs : ℤ := (1 - sgn * ((4 ^ n : ℕ) : ℤ)) * (Sc : ℤ) - deltaSumInt n n
  decide (lhs.natAbs ≤ Dn)

private def checkDeltaAll : ℕ → Bool
  | 0 => true
  | k + 1 => checkDeltaOne (k + 1) && checkDeltaAll k

private def cSumInt : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let j := k
    cSumInt k + (cInt j).natAbs * 4 ^ j * (Nat.factorial (2 * M + 3) / Nat.factorial (2 * M + 3 - 2 * j))

private def checkCM : Bool :=
  let lhs := (2 * 4 ^ (M + 1) * Sc + (2 * M + 4) * (2 * M + 5) * cSumInt (M + 1)) * 4 * 2 ^ (2 * M + 4) * Sa
  let rhs := 3 * Sc * 4 ^ (M + 1) * (2 * M + 4) * (2 * M + 5) * 2001 ^ (2 * M + 4) * (2 * 10 ^ 18)
  decide (lhs ≤ rhs)

private def checkCSmall : ℕ → Bool
  | 0 => true
  | k + 1 => decide ((cInt k).natAbs ≤ Sc) && checkCSmall k

private def binetSumLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, _, _, _, _, acc => acc
  | k + 1, j, fact, pow4, denU, acc =>
    let num : ℤ := cInt j * ((fact * pow4 * Sa : ℕ) : ℤ)
    let den : ℕ := Sc * denU
    let acc' :=
      if 0 ≤ num then
        let q : ℤ := (num.toNat / den : ℕ)
        (acc.1 + q, acc.2 + q + 1)
      else
        let q : ℤ := (num.natAbs / den : ℕ)
        (acc.1 - (q + 1), acc.2 - q)
    binetSumLoop k (j + 1) (fact * (2 * j + 2) * (2 * j + 3)) (pow4 * 4) (denU * (2001 * 2001)) acc'

private def binetRaw : ℤ × ℤ := binetSumLoop (M + 1) 0 1 4 (2001 * 2001) (0, 0)
private def binErrA : ℤ := ((3 * 10 ^ 18 : ℕ) : ℤ)
private def binLoA : ℤ := binetRaw.1 - binErrA
private def binHiA : ℤ := binetRaw.2 + binErrA

-- Power series of 2*sinh(s/2)/s and (2*sinh(s/2) - sin s)/s

private noncomputable def bCoeff (k : ℕ) : ℝ :=
  1 / ((4 : ℝ) ^ k * ((2 * k + 1).factorial : ℝ))

private noncomputable def dCoeff (k : ℕ) : ℝ :=
  (1 / (4 : ℝ) ^ k - (-1 : ℝ) ^ k) / ((2 * k + 1).factorial : ℝ)

private lemma pow_two_le_fact : ∀ n : ℕ, 2 ^ (n - 1) ≤ n.factorial
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih := pow_two_le_fact (n + 1)
    rw [show n + 2 - 1 = (n + 1 - 1) + 1 by omega, pow_succ, Nat.factorial_succ]
    have : 2 ≤ n + 2 := by omega
    nlinarith

private lemma tendsto_two_div_fact : Tendsto (fun n : ℕ => (2 : ℝ) / (n.factorial : ℝ)) atTop (𝓝 0) := by
  have hgeom : Tendsto (fun n : ℕ => (4 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using h.const_mul 4
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) hgeom
  cases n with
  | zero => norm_num
  | succ k =>
    have hf : (2 : ℝ) ^ k ≤ ((k + 1).factorial : ℝ) := by
      have := pow_two_le_fact (k + 1)
      exact_mod_cast (by simpa using this : 2 ^ k ≤ (k + 1).factorial)
    calc (2 : ℝ) / ((k + 1).factorial : ℝ)
        ≤ 2 / (2 : ℝ) ^ k := div_le_div_of_nonneg_left (by norm_num) (by positivity) hf
      _ = 4 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ, one_div_pow]; field_simp; ring

private lemma hasSum_exp_real_le_one {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have hsumm : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) := by
    refine Summable.of_norm_bounded
      ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).summable.mul_left 4)
      fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hxp : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    cases n with
    | zero => norm_num
    | succ k =>
      have hf : (2 : ℝ) ^ k ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast (by simpa using pow_two_le_fact (k + 1) : 2 ^ k ≤ (k + 1).factorial)
      calc |x| ^ (k + 1) / ((k + 1).factorial : ℝ)
          ≤ 1 / (2 : ℝ) ^ k := div_le_div₀ zero_le_one hxp (by positivity) hf
        _ ≤ 4 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ, one_div_pow]; field_simp; linarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
  rw [hsumm.hasSum_iff_tendsto_nat, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp tendsto_two_div_fact) ε hε
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hb := Real.exp_bound hx (by omega : 0 < n)
  rw [Real.dist_eq, abs_sub_comm]
  have h1 : |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) ≤ (2 : ℝ) / (n.factorial : ℝ) := by
    have hxp : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    have hrat : (n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ)) ≤ 2 / (n.factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_succ]
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith [show (0 : ℝ) < (n.factorial : ℝ) by positivity]
    exact (mul_le_mul hxp hrat (by positivity) zero_le_one).trans_eq (one_mul _)
  have h2 := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
  linarith

private lemma hasSum_exp_complex_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  have hsumm : Summable (fun n : ℕ => z ^ n / (n.factorial : ℂ)) := by
    refine Summable.of_norm_bounded
      ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).summable.mul_left 4)
      fun n => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hzp : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    cases n with
    | zero => norm_num
    | succ k =>
      have hf : (2 : ℝ) ^ k ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast (by simpa using pow_two_le_fact (k + 1) : 2 ^ k ≤ (k + 1).factorial)
      calc ‖z‖ ^ (k + 1) / ((k + 1).factorial : ℝ)
          ≤ 1 / (2 : ℝ) ^ k := div_le_div₀ zero_le_one hzp (by positivity) hf
        _ ≤ 4 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ, one_div_pow]; field_simp; linarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
  rw [hsumm.hasSum_iff_tendsto_nat, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp tendsto_two_div_fact) ε hε
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hb := Complex.exp_bound hz (by omega : 0 < n)
  rw [dist_eq_norm, norm_sub_rev]
  have h1 : ‖z‖ ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) ≤ (2 : ℝ) / (n.factorial : ℝ) := by
    have hzp : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    have hrat : (n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ)) ≤ 2 / (n.factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_succ]
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith [show (0 : ℝ) < (n.factorial : ℝ) by positivity]
    exact (mul_le_mul hzp hrat (by positivity) zero_le_one).trans_eq (one_mul _)
  have h2 := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
  rw [← div_eq_mul_inv] at hb
  linarith

private lemma hasSum_two_sinh_half_div {s : ℝ} (hs : s ≠ 0) (hs1 : |s| ≤ 1) :
    HasSum (fun k : ℕ => bCoeff k * s ^ (2 * k)) (2 * Real.sinh (s / 2) / s) := by
  have h1 : HasSum (fun n : ℕ => (s / 2) ^ n / (n.factorial : ℝ)) (Real.exp (s / 2)) :=
    hasSum_exp_real_le_one (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have h2 : HasSum (fun n : ℕ => (-(s / 2)) ^ n / (n.factorial : ℝ)) (Real.exp (-(s / 2))) :=
    hasSum_exp_real_le_one (by rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have hsub : HasSum (fun n : ℕ => ((s / 2) ^ n - (-(s / 2)) ^ n) / (n.factorial : ℝ))
      (2 * Real.sinh (s / 2)) := by
    have h := h1.sub h2
    rw [show Real.exp (s / 2) - Real.exp (-(s / 2)) = 2 * Real.sinh (s / 2) by
      rw [Real.sinh_eq]; ring] at h
    exact h.congr_fun fun n => by ring
  have hodd : HasSum (fun k : ℕ => 2 * (s / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
      (2 * Real.sinh (s / 2)) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp only at h; omega
    have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k + 1) →
        ((s / 2) ^ n - (-(s / 2)) ^ n) / (n.factorial : ℝ) = 0 := by
      intro n hn
      have hev : Even n := by
        rw [Nat.even_iff]
        by_contra h
        exact hn ⟨n / 2, by dsimp only; omega⟩
      rw [Even.neg_pow hev, sub_self, zero_div]
    have hcomp := (hinj.hasSum_iff hzero).mpr hsub
    refine hcomp.congr_fun fun k => ?_
    dsimp only [Function.comp]
    have hodd_k : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [Odd.neg_pow hodd_k]; ring
  have hdiv := hodd.div_const s
  refine hdiv.congr_fun fun k => ?_
  dsimp only [bCoeff]
  rw [div_pow, pow_succ, show (2 : ℝ) ^ (2 * k + 1) = (4 : ℝ) ^ k * 2 by
    rw [pow_succ, pow_mul]; norm_num]
  field_simp [hs]

private lemma hasSum_sin_div {s : ℝ} (hs : s ≠ 0) (hs1 : |s| ≤ 1) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) * s ^ (2 * k))
      (Real.sin s / s) := by
  have h : HasSum (fun n : ℕ => (Complex.I * (s : ℂ)) ^ n / (n.factorial : ℂ))
      (Complex.exp (Complex.I * (s : ℂ))) :=
    hasSum_exp_complex_le_one (by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hs1)
  have him : HasSum (fun n : ℕ => ((Complex.I * (s : ℂ)) ^ n / (n.factorial : ℂ)).im) (Real.sin s) := by
    have hmap := Complex.imCLM.hasSum h
    have heq : (Complex.exp (Complex.I * (s : ℂ))).im = Real.sin s := by
      rw [mul_comm, Complex.exp_mul_I, Complex.add_im, Complex.mul_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    simpa [heq] using hmap
  have hodd : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
      (Real.sin s) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp only at h; omega
    have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k + 1) →
        ((Complex.I * (s : ℂ)) ^ n / (n.factorial : ℂ)).im = 0 := by
      intro n hn
      have hev : Even n := by
        rw [Nat.even_iff]; by_contra h; exact hn ⟨n / 2, by dsimp only; omega⟩
      obtain ⟨m, rfl⟩ := hev
      rw [mul_pow, show Complex.I ^ (m + m) = (-1 : ℂ) ^ m by
        rw [← two_mul, pow_mul, Complex.I_sq]]
      norm_cast
    have hcomp := (hinj.hasSum_iff hzero).mpr him
    refine hcomp.congr_fun fun k => ?_
    dsimp only [Function.comp]
    rw [mul_pow, pow_succ Complex.I, pow_succ (s : ℂ),
      show Complex.I ^ (2 * k) = (-1 : ℂ) ^ k by rw [pow_mul, Complex.I_sq],
      show ((-1 : ℂ) ^ k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) by norm_cast,
      show ((s : ℂ) ^ (2 * k)) = (((s ^ (2 * k) : ℝ)) : ℂ) by norm_cast]
    rw [show ((((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I * (((s ^ (2 * k) : ℝ) : ℂ) * (s : ℂ)) /
        ((2 * k + 1).factorial : ℂ)) =
        ((((-1 : ℝ) ^ k * s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) * Complex.I) by
          rw [pow_succ]; push_cast; ring]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hdiv := hodd.div_const s
  refine hdiv.congr_fun fun k => ?_
  rw [pow_succ]; field_simp [hs]

private lemma hasSum_D_series {s : ℝ} (hs : s ≠ 0) (hs1 : |s| ≤ 1) :
    HasSum (fun k : ℕ => dCoeff k * s ^ (2 * k)) ((2 * Real.sinh (s / 2) - Real.sin s) / s) := by
  have h := (hasSum_two_sinh_half_div hs hs1).sub (hasSum_sin_div hs hs1)
  rw [show 2 * Real.sinh (s / 2) / s - Real.sin s / s = (2 * Real.sinh (s / 2) - Real.sin s) / s by ring] at h
  exact h.congr_fun fun k => by dsimp only [bCoeff, dCoeff]; ring

private lemma tsum_tail_bound {a : ℕ → ℝ} {s : ℝ} (hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    {K : ℕ} {C : ℝ} (_hC : 0 ≤ C)
    (hstep : ∀ k : ℕ, |a (K + k)| * s ^ (2 * (K + k)) ≤ C * (1 / 4 : ℝ) ^ k) :
    |∑' k : ℕ, a (K + k) * s ^ (2 * (K + k))| ≤ (4 / 3 : ℝ) * C := by
  have hgeom_s : Summable (fun k : ℕ => C * (1 / 4 : ℝ) ^ k) :=
    (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).summable.mul_left C
  have hgeom_eq : ∑' k : ℕ, C * (1 / 4 : ℝ) ^ k = (4 / 3 : ℝ) * C := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)]
    norm_num; ring
  have hle_k (k : ℕ) : ‖a (K + k) * s ^ (2 * (K + k))‖ ≤ C * (1 / 4 : ℝ) ^ k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
    exact hstep k
  have hsab : Summable (fun k : ℕ => ‖a (K + k) * s ^ (2 * (K + k))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_k hgeom_s
  have h1 : ‖∑' k : ℕ, a (K + k) * s ^ (2 * (K + k))‖ ≤ ∑' k : ℕ, ‖a (K + k) * s ^ (2 * (K + k))‖ :=
    norm_tsum_le_tsum_norm hsab
  have h2 : ∑' k : ℕ, ‖a (K + k) * s ^ (2 * (K + k))‖ ≤ ∑' k : ℕ, C * (1 / 4 : ℝ) ^ k :=
    hsab.tsum_le_tsum hle_k hgeom_s
  rw [← Real.norm_eq_abs]
  exact h1.trans (h2.trans_eq hgeom_eq)

private lemma factorial_tail_ge (n : ℕ) : ∀ k : ℕ, (4 : ℕ) ^ k * Nat.factorial (2 * n + 1) ≤ Nat.factorial (2 * (n + k) + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := factorial_tail_ge n k
    have hstep : 4 * Nat.factorial (2 * (n + k) + 1) ≤ Nat.factorial (2 * (n + (k + 1)) + 1) := by
      rw [show 2 * (n + (k + 1)) + 1 = (2 * (n + k) + 2) + 1 by omega,
          Nat.factorial_succ (2 * (n + k) + 2), Nat.factorial_succ (2 * (n + k) + 1)]
      have : 4 ≤ (2 * (n + k) + 3) * (2 * (n + k) + 2) := by nlinarith
      nlinarith [Nat.factorial_pos (2 * (n + k) + 1)]
    calc 4 ^ (k + 1) * Nat.factorial (2 * n + 1)
        = 4 * (4 ^ k * Nat.factorial (2 * n + 1)) := by rw [pow_succ]; ring
      _ ≤ 4 * Nat.factorial (2 * (n + k) + 1) := Nat.mul_le_mul_left 4 ih
      _ ≤ Nat.factorial (2 * (n + (k + 1)) + 1) := hstep

private lemma bCoeff_tail_bound {K : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |∑' k : ℕ, bCoeff (K + k) * s ^ (2 * (K + k))| ≤
      (4 / 3 : ℝ) * (s ^ (2 * K) / ((4 : ℝ) ^ K * ((2 * K + 1).factorial : ℝ))) := by
  apply tsum_tail_bound hs0 hs1 (by positivity)
  intro k
  have hpow_le : s ^ (2 * (K + k)) ≤ s ^ (2 * K) :=
    pow_le_pow_of_le_one hs0 hs1 (by omega)
  have hb_le : |bCoeff (K + k)| ≤ 1 / ((4 : ℝ) ^ K * ((2 * K + 1).factorial : ℝ)) * (1 / 4 : ℝ) ^ k := by
    dsimp [bCoeff]
    rw [abs_of_pos (by positivity)]
    have hf : (4 : ℝ) ^ k * ((2 * K + 1).factorial : ℝ) ≤ ((2 * (K + k) + 1).factorial : ℝ) := by
      exact_mod_cast factorial_tail_ge K k
    have h4 : (4 : ℝ) ^ K ≤ (4 : ℝ) ^ (K + k) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_div_pow, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul h4 hf (by positivity) (by positivity)
    linarith
  calc |bCoeff (K + k)| * s ^ (2 * (K + k))
      ≤ (1 / ((4 : ℝ) ^ K * ((2 * K + 1).factorial : ℝ)) * (1 / 4 : ℝ) ^ k) * s ^ (2 * K) :=
        mul_le_mul hb_le hpow_le (pow_nonneg hs0 _) (by positivity)
    _ = (s ^ (2 * K) / ((4 : ℝ) ^ K * ((2 * K + 1).factorial : ℝ))) * (1 / 4 : ℝ) ^ k := by ring

private lemma dCoeff_tail_bound {K : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |∑' k : ℕ, dCoeff (K + k) * s ^ (2 * (K + k))| ≤
      (4 / 3 : ℝ) * (2 * s ^ (2 * K) / ((2 * K + 1).factorial : ℝ)) := by
  apply tsum_tail_bound hs0 hs1 (by positivity)
  intro k
  have hpow_le : s ^ (2 * (K + k)) ≤ s ^ (2 * K) := pow_le_pow_of_le_one hs0 hs1 (by omega)
  have hd_le : |dCoeff (K + k)| ≤ 2 / ((2 * K + 1).factorial : ℝ) * (1 / 4 : ℝ) ^ k := by
    dsimp [dCoeff]
    have hfp : (0 : ℝ) < ((2 * (K + k) + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * (K + k) + 1)
    rw [abs_div, abs_of_pos hfp]
    have hnum : |1 / (4 : ℝ) ^ (K + k) - (-1 : ℝ) ^ (K + k)| ≤ 2 := by
      have h1 : |1 / (4 : ℝ) ^ (K + k)| ≤ 1 := by
        rw [abs_of_pos (by positivity)]
        exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
      have h2 : |(-1 : ℝ) ^ (K + k)| = 1 := by simp
      calc |1 / (4 : ℝ) ^ (K + k) - (-1 : ℝ) ^ (K + k)|
          ≤ |1 / (4 : ℝ) ^ (K + k)| + |(-1 : ℝ) ^ (K + k)| := abs_sub _ _
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    have hf : (4 : ℝ) ^ k * ((2 * K + 1).factorial : ℝ) ≤ ((2 * (K + k) + 1).factorial : ℝ) := by
      exact_mod_cast factorial_tail_ge K k
    calc |1 / (4 : ℝ) ^ (K + k) - (-1 : ℝ) ^ (K + k)| / ((2 * (K + k) + 1).factorial : ℝ)
        ≤ 2 / ((2 * (K + k) + 1).factorial : ℝ) := div_le_div_of_nonneg_right hnum hfp.le
      _ ≤ 2 / ((4 : ℝ) ^ k * ((2 * K + 1).factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hf
      _ = 2 / ((2 * K + 1).factorial : ℝ) * (1 / 4 : ℝ) ^ k := by rw [one_div_pow]; ring
  calc |dCoeff (K + k)| * s ^ (2 * (K + k))
      ≤ (2 / ((2 * K + 1).factorial : ℝ) * (1 / 4 : ℝ) ^ k) * s ^ (2 * K) :=
        mul_le_mul hd_le hpow_le (pow_nonneg hs0 _) (by positivity)
    _ = (2 * s ^ (2 * K) / ((2 * K + 1).factorial : ℝ)) * (1 / 4 : ℝ) ^ k := by ring

-- Remainder bound for T_M(s) on (0, 1] and final binet_tail_bounds

private noncomputable def cR (j : ℕ) : ℝ := (cInt j : ℝ) / (Sc : ℝ)

private noncomputable def cMConst : ℝ :=
  (4 / 3 : ℝ) * (2 / ((2 * M + 5).factorial : ℝ) +
    ∑ j ∈ range (M + 1), |cR j| / ((4 : ℝ) ^ (M + 1 - j) * ((2 * M + 3 - 2 * j).factorial : ℝ)))

private lemma deltaSumInt_eq (n : ℕ) :
    ∀ k : ℕ, k ≤ n →
      (deltaSumInt n k : ℝ) / (((4 ^ n * (2 * n + 1).factorial : ℕ) : ℝ) * (Sc : ℝ)) =
        ∑ j ∈ range k, bCoeff (n - 1 - j) * cR j
  | 0, _ => by simp [deltaSumInt]
  | k + 1, hk => by
    rw [deltaSumInt, sum_range_succ, ← deltaSumInt_eq n k (by omega), Int.cast_add, add_div]
    congr 1
    dsimp only [bCoeff, cR]
    have h4eq : (4 : ℝ) ^ n = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (n - 1 - k) := by
      rw [← pow_add]; congr 1; omega
    have hfeq : ((2 * n + 1).factorial : ℝ) =
        (((2 * n + 1).factorial / (2 * (n - 1 - k) + 1).factorial : ℕ) : ℝ) *
        ((2 * (n - 1 - k) + 1).factorial : ℝ) := by
      have hidx : 2 * n - 2 * k - 1 = 2 * (n - 1 - k) + 1 := by omega
      have hdvd : Nat.factorial (2 * (n - 1 - k) + 1) ∣ Nat.factorial (2 * n + 1) :=
        Nat.factorial_dvd_factorial (by omega)
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hf1R : (((2 * n + 1).factorial / (2 * (n - 1 - k) + 1).factorial : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.div_pos (Nat.factorial_le (by omega)) (Nat.factorial_pos _)).ne'
    have hidx : 2 * n - 2 * k - 1 = 2 * (n - 1 - k) + 1 := by omega
    rw [hidx]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Nat.cast_mul (4 ^ n), Nat.cast_pow, Nat.cast_ofNat, h4eq, hfeq]
    field_simp [Sc_posR.ne', hf1R]

private lemma delta_bound_of_check {n : ℕ} (_hn1 : 1 ≤ n) (hchk : checkDeltaOne n = true) :
    |dCoeff n - ∑ j ∈ range n, bCoeff (n - 1 - j) * cR j| ≤ 1 / (Sc : ℝ) := by
  simp only [checkDeltaOne, decide_eq_true_eq] at hchk
  have hDn_pos : 0 < 4 ^ n * (2 * n + 1).factorial :=
    Nat.mul_pos (by positivity) (Nat.factorial_pos _)
  have hDnR : (0 : ℝ) < ((4 ^ n * (2 * n + 1).factorial : ℕ) : ℝ) := by exact_mod_cast hDn_pos
  have hds := deltaSumInt_eq n n le_rfl
  have hd_eq : (((1 - (if n % 2 = 0 then (1 : ℤ) else -1) * ((4 ^ n : ℕ) : ℤ)) * (Sc : ℤ) : ℤ) : ℝ) /
      (((4 ^ n * (2 * n + 1).factorial : ℕ) : ℝ) * (Sc : ℝ)) = dCoeff n := by
    dsimp only [dCoeff]
    have hsgn : (((if n % 2 = 0 then (1 : ℤ) else -1) : ℤ) : ℝ) = (-1 : ℝ) ^ n := by
      by_cases hpar : n % 2 = 0
      · rw [if_pos hpar, Int.cast_one, Even.neg_one_pow (Nat.even_iff.mpr hpar)]
      · rw [if_neg hpar, Int.cast_neg, Int.cast_one,
          Odd.neg_one_pow (Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp hpar))]
    rw [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_mul, hsgn, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [Sc_posR.ne']
  have hlhs_eq :
      |dCoeff n - ∑ j ∈ range n, bCoeff (n - 1 - j) * cR j| =
      |(((1 - (if n % 2 = 0 then (1 : ℤ) else -1) * ((4 ^ n : ℕ) : ℤ)) * (Sc : ℤ) - deltaSumInt n n : ℤ) : ℝ)| /
        (((4 ^ n * (2 * n + 1).factorial : ℕ) : ℝ) * (Sc : ℝ)) := by
    rw [← hd_eq, ← hds, ← sub_div, Int.cast_sub, abs_div, abs_of_pos (mul_pos hDnR Sc_posR)]
  rw [hlhs_eq, div_le_div_iff₀ (mul_pos hDnR Sc_posR) Sc_posR]
  have hchkR : |(((1 - (if n % 2 = 0 then (1 : ℤ) else -1) * ((4 ^ n : ℕ) : ℤ)) * (Sc : ℤ) - deltaSumInt n n : ℤ) : ℝ)| ≤
      ((4 ^ n * (2 * n + 1).factorial : ℕ) : ℝ) := by
    have h := (by exact_mod_cast hchk :
      ((Int.natAbs ((1 - (if n % 2 = 0 then (1 : ℤ) else -1) * ((4 ^ n : ℕ) : ℤ)) * (Sc : ℤ) - deltaSumInt n n) : ℕ) : ℝ) ≤
        ((4 ^ n * (2 * n + 1).factorial : ℕ) : ℝ))
    rwa [natCast_natAbs_R] at h
  nlinarith only [hchkR, Sc_posR]

private lemma checkDeltaAll_get : ∀ {K n : ℕ}, checkDeltaAll K = true → 1 ≤ n → n ≤ K → checkDeltaOne n = true
  | 0, _, _, h1, h2 => by omega
  | K + 1, n, hall, h1, h2 => by
    simp only [checkDeltaAll, Bool.and_eq_true] at hall
    by_cases heq : n = K + 1
    · rw [heq]; exact hall.1
    · exact checkDeltaAll_get hall.2 h1 (by omega)

private lemma checkCSmall_get : ∀ {K j : ℕ}, checkCSmall K = true → j < K → (cInt j).natAbs ≤ Sc
  | 0, _, _, hj => by omega
  | K + 1, j, hall, hj => by
    simp only [checkCSmall, Bool.and_eq_true, decide_eq_true_eq] at hall
    by_cases heq : j = K
    · rw [heq]; exact hall.1
    · exact checkCSmall_get hall.2 (by omega)

private lemma gKer_poly_err {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hdelta : ∀ n : ℕ, 1 ≤ n → n ≤ M + 1 →
      |dCoeff n - ∑ j ∈ range n, bCoeff (n - 1 - j) * cR j| ≤ 1 / (Sc : ℝ)) :
    |gKer s - ∑ j ∈ range (M + 1), cR j * s ^ (2 * j + 1)| ≤
      (∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * s ^ (2 * n - 1)) + cMConst * s ^ (2 * M + 3) := by
  let B := 2 * Real.sinh (s / 2) / s
  let D := (2 * Real.sinh (s / 2) - Real.sin s) / s
  let T := ∑ j ∈ range (M + 1), cR j * s ^ (2 * j + 1)
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]; exact (one_le_div hs0).mpr (two_sinh_half_ge hs0.le)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have hD_eq : s * gKer s * B = D := by
    dsimp [gKer, B, D]
    have hsh_pos : 0 < 2 * Real.sinh (s / 2) := lt_of_lt_of_le hs0 (two_sinh_half_ge hs0.le)
    field_simp [hs0.ne', hsh_pos.ne']
  have hsumB := hasSum_two_sinh_half_div hs0.ne' (by rw [abs_of_pos hs0]; exact hs1)
  have hsumD := hasSum_D_series hs0.ne' (by rw [abs_of_pos hs0]; exact hs1)
  have hD_split : D = (∑ n ∈ Icc 1 (M + 1), dCoeff n * s ^ (2 * n)) +
      ∑' k : ℕ, dCoeff (M + 2 + k) * s ^ (2 * (M + 2 + k)) := by
    have hsp := hsumD.summable.sum_add_tsum_nat_add (M + 2)
    rw [hsumD.tsum_eq] at hsp
    have h0 : dCoeff 0 = 0 := by simp [dCoeff]
    have hfin : ∑ n ∈ range (M + 2), dCoeff n * s ^ (2 * n) =
        ∑ n ∈ Icc 1 (M + 1), dCoeff n * s ^ (2 * n) := by
      rw [show range (M + 2) = insert 0 (Icc 1 (M + 1)) by
        ext n; simp only [mem_range, mem_insert, mem_Icc]; omega, sum_insert (by simp)]
      simp [h0]
    have htail : (∑' k : ℕ, dCoeff (k + (M + 2)) * s ^ (2 * (k + (M + 2)))) =
        ∑' k : ℕ, dCoeff (M + 2 + k) * s ^ (2 * (M + 2 + k)) := by
      congr 1; ext k; rw [Nat.add_comm]
    linarith [hsp, hfin, htail]
  have hB_split (j : ℕ) (hj : j ≤ M) :
      B = (∑ k ∈ range (M + 1 - j), bCoeff k * s ^ (2 * k)) +
          ∑' k : ℕ, bCoeff (M + 1 - j + k) * s ^ (2 * (M + 1 - j + k)) := by
    have hsp := hsumB.summable.sum_add_tsum_nat_add (M + 1 - j)
    rw [hsumB.tsum_eq] at hsp
    have htail : (∑' k : ℕ, bCoeff (k + (M + 1 - j)) * s ^ (2 * (k + (M + 1 - j)))) =
        ∑' k : ℕ, bCoeff (M + 1 - j + k) * s ^ (2 * (M + 1 - j + k)) := by
      congr 1; ext k; rw [Nat.add_comm]
    linarith [hsp, htail]
  have hfin_rearr :
      ∑ j ∈ range (M + 1), ∑ k ∈ range (M + 1 - j), cR j * bCoeff k * s ^ (2 * (j + k + 1)) =
      ∑ n ∈ Icc 1 (M + 1), (∑ j ∈ range n, bCoeff (n - 1 - j) * cR j) * s ^ (2 * n) := by
    have h1 : ∀ j ∈ range (M + 1),
        ∑ k ∈ range (M + 1 - j), cR j * bCoeff k * s ^ (2 * (j + k + 1)) =
        ∑ n ∈ Icc (j + 1) (M + 1), bCoeff (n - 1 - j) * cR j * s ^ (2 * n) := by
      intro j hj
      have hj' : j ≤ M := by have := mem_range.mp hj; omega
      refine Finset.sum_bij (fun k _ => j + k + 1) (fun k hk => by
        have := mem_range.mp hk; simp only [mem_Icc]; omega)
        (fun a _ b _ h => by omega)
        (fun n hn => ⟨n - 1 - j, by simp only [mem_Icc] at hn; simp only [mem_range]; omega, by
          simp only [mem_Icc] at hn; omega⟩)
        (fun k _ => by rw [show j + k + 1 - 1 - j = k by omega]; ring)
    rw [sum_congr rfl h1]
    have hlhs : ∑ j ∈ range (M + 1), ∑ n ∈ Icc (j + 1) (M + 1), bCoeff (n - 1 - j) * cR j * s ^ (2 * n) =
        ∑ j ∈ range (M + 1), ∑ n ∈ Icc 1 (M + 1),
          (if j < n then bCoeff (n - 1 - j) * cR j * s ^ (2 * n) else 0) := by
      apply sum_congr rfl; intro j _
      rw [← sum_filter]
      congr 1; ext n; simp only [mem_Icc, mem_filter]; omega
    rw [hlhs, sum_comm]
    apply sum_congr rfl; intro n hn
    have hn' : n ≤ M + 1 := (mem_Icc.mp hn).2
    rw [← sum_filter, show (range (M + 1)).filter (· < n) = range n by
      ext j; simp only [mem_filter, mem_range]; omega, sum_mul]
  have hdiff_eq :
      s * (gKer s - T) * B =
        (∑ n ∈ Icc 1 (M + 1), (dCoeff n - ∑ j ∈ range n, bCoeff (n - 1 - j) * cR j) * s ^ (2 * n)) +
        (∑' k : ℕ, dCoeff (M + 2 + k) * s ^ (2 * (M + 2 + k))) -
        (∑ j ∈ range (M + 1), cR j * s ^ (2 * j + 2) *
          ∑' k : ℕ, bCoeff (M + 1 - j + k) * s ^ (2 * (M + 1 - j + k))) := by
    have hTB : s * T * B =
        (∑ j ∈ range (M + 1), ∑ k ∈ range (M + 1 - j), cR j * bCoeff k * s ^ (2 * (j + k + 1))) +
        (∑ j ∈ range (M + 1), cR j * s ^ (2 * j + 2) *
          ∑' k : ℕ, bCoeff (M + 1 - j + k) * s ^ (2 * (M + 1 - j + k))) := by
      have : s * T = ∑ j ∈ range (M + 1), cR j * s ^ (2 * j + 2) := by
        dsimp [T]; rw [Finset.mul_sum]; apply sum_congr rfl; intro j _
        rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ]; ring
      rw [this, Finset.sum_mul]
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro j hj
      have hj' : j ≤ M := by have := mem_range.mp hj; omega
      rw [hB_split j hj', mul_add]
      congr 1
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro k _
      rw [show 2 * (j + k + 1) = (2 * j + 2) + 2 * k by omega, pow_add]; ring
    have hsub : s * (gKer s - T) * B = D - s * T * B := by
      linarith [hD_eq]
    rw [hsub, hD_split, hTB, hfin_rearr]
    have hcomb : (∑ n ∈ Icc 1 (M + 1), dCoeff n * s ^ (2 * n)) -
        (∑ n ∈ Icc 1 (M + 1), (∑ j ∈ range n, bCoeff (n - 1 - j) * cR j) * s ^ (2 * n)) =
        ∑ n ∈ Icc 1 (M + 1), (dCoeff n - ∑ j ∈ range n, bCoeff (n - 1 - j) * cR j) * s ^ (2 * n) := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro n _; ring
    linarith [hcomb]
  have hbound_fin : |∑ n ∈ Icc 1 (M + 1), (dCoeff n - ∑ j ∈ range n, bCoeff (n - 1 - j) * cR j) * s ^ (2 * n)| ≤
      s * ∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * s ^ (2 * n - 1) := by
    calc _ ≤ ∑ n ∈ Icc 1 (M + 1), |(dCoeff n - ∑ j ∈ range n, bCoeff (n - 1 - j) * cR j) * s ^ (2 * n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * s ^ (2 * n) := by
          apply sum_le_sum; intro n hn
          rw [abs_mul, abs_of_nonneg (pow_nonneg hs0.le _)]
          exact mul_le_mul_of_nonneg_right (hdelta n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2) (pow_nonneg hs0.le _)
      _ = s * ∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * s ^ (2 * n - 1) := by
          rw [Finset.mul_sum]; apply sum_congr rfl; intro n hn
          have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
          rw [← mul_assoc, mul_comm s (1 / (Sc : ℝ)), mul_assoc, ← pow_succ',
            show (2 * n - 1) + 1 = 2 * n by omega]
  have hbound_Dtail : |∑' k : ℕ, dCoeff (M + 2 + k) * s ^ (2 * (M + 2 + k))| ≤
      s * ((4 / 3 : ℝ) * (2 / ((2 * M + 5).factorial : ℝ)) * s ^ (2 * M + 3)) := by
    have h := dCoeff_tail_bound (K := M + 2) hs0.le hs1
    refine h.trans_eq ?_
    rw [show 2 * (M + 2) + 1 = 2 * M + 5 by omega,
        show 2 * (M + 2) = (2 * M + 3) + 1 by omega, pow_succ]; ring
  have hbound_Btail : |∑ j ∈ range (M + 1), cR j * s ^ (2 * j + 2) *
      ∑' k : ℕ, bCoeff (M + 1 - j + k) * s ^ (2 * (M + 1 - j + k))| ≤
      s * ((4 / 3 : ℝ) * (∑ j ∈ range (M + 1),
        |cR j| / ((4 : ℝ) ^ (M + 1 - j) * ((2 * M + 3 - 2 * j).factorial : ℝ))) * s ^ (2 * M + 3)) := by
    calc _ ≤ ∑ j ∈ range (M + 1), |cR j * s ^ (2 * j + 2) *
            ∑' k : ℕ, bCoeff (M + 1 - j + k) * s ^ (2 * (M + 1 - j + k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range (M + 1), |cR j| * s ^ (2 * j + 2) *
            ((4 / 3 : ℝ) * (s ^ (2 * (M + 1 - j)) /
              ((4 : ℝ) ^ (M + 1 - j) * ((2 * (M + 1 - j) + 1).factorial : ℝ)))) := by
          apply sum_le_sum; intro j _
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs0.le _)]
          exact mul_le_mul_of_nonneg_left (bCoeff_tail_bound (K := M + 1 - j) hs0.le hs1) (by positivity)
      _ = s * ((4 / 3 : ℝ) * (∑ j ∈ range (M + 1),
            |cR j| / ((4 : ℝ) ^ (M + 1 - j) * ((2 * M + 3 - 2 * j).factorial : ℝ))) * s ^ (2 * M + 3)) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          apply sum_congr rfl; intro j hj
          have hj' : j ≤ M := by have := mem_range.mp hj; omega
          have hpow : s ^ (2 * j + 2) * s ^ (2 * (M + 1 - j)) = s * s ^ (2 * M + 3) := by
            rw [← pow_add, ← pow_succ']
            congr 1; omega
          have hidx : 2 * (M + 1 - j) + 1 = 2 * M + 3 - 2 * j := by omega
          rw [hidx]
          calc |cR j| * s ^ (2 * j + 2) *
                ((4 / 3 : ℝ) * (s ^ (2 * (M + 1 - j)) /
                  ((4 : ℝ) ^ (M + 1 - j) * ((2 * M + 3 - 2 * j).factorial : ℝ))))
              = (4 / 3 : ℝ) * (|cR j| / ((4 : ℝ) ^ (M + 1 - j) * ((2 * M + 3 - 2 * j).factorial : ℝ))) *
                (s ^ (2 * j + 2) * s ^ (2 * (M + 1 - j))) := by ring
            _ = s * ((4 / 3 : ℝ) * (|cR j| / ((4 : ℝ) ^ (M + 1 - j) * ((2 * M + 3 - 2 * j).factorial : ℝ))) *
                s ^ (2 * M + 3)) := by rw [hpow]; ring
  have hmul_bd : s * |gKer s - T| ≤
      s * ((∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * s ^ (2 * n - 1)) + cMConst * s ^ (2 * M + 3)) := by
    have h1 : s * |gKer s - T| ≤ |s * (gKer s - T) * B| := by
      rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos hB_pos]
      calc s * |gKer s - T| = s * |gKer s - T| * 1 := (mul_one _).symm
        _ ≤ s * |gKer s - T| * B := mul_le_mul_of_nonneg_left hB_ge1 (mul_nonneg hs0.le (abs_nonneg _))
    have htri : |s * (gKer s - T) * B| ≤
        |∑ n ∈ Icc 1 (M + 1), (dCoeff n - ∑ j ∈ range n, bCoeff (n - 1 - j) * cR j) * s ^ (2 * n)| +
        |∑' k : ℕ, dCoeff (M + 2 + k) * s ^ (2 * (M + 2 + k))| +
        |∑ j ∈ range (M + 1), cR j * s ^ (2 * j + 2) *
          ∑' k : ℕ, bCoeff (M + 1 - j + k) * s ^ (2 * (M + 1 - j + k))| := by
      rw [hdiff_eq]
      let A1 := ∑ n ∈ Icc 1 (M + 1), (dCoeff n - ∑ j ∈ range n, bCoeff (n - 1 - j) * cR j) * s ^ (2 * n)
      let A2 := ∑' k : ℕ, dCoeff (M + 2 + k) * s ^ (2 * (M + 2 + k))
      let A3 := ∑ j ∈ range (M + 1), cR j * s ^ (2 * j + 2) *
        ∑' k : ℕ, bCoeff (M + 1 - j + k) * s ^ (2 * (M + 1 - j + k))
      have hs1' : |A1 + A2 - A3| ≤ |A1 + A2| + |A3| := abs_sub _ _
      have hs2' : |A1 + A2| ≤ |A1| + |A2| := abs_add_le _ _
      linarith
    have hcomb : s * ((4 / 3 : ℝ) * (2 / ((2 * M + 5).factorial : ℝ)) * s ^ (2 * M + 3)) +
        s * ((4 / 3 : ℝ) * (∑ j ∈ range (M + 1),
          |cR j| / ((4 : ℝ) ^ (M + 1 - j) * ((2 * M + 3 - 2 * j).factorial : ℝ))) * s ^ (2 * M + 3)) =
        s * (cMConst * s ^ (2 * M + 3)) := by dsimp [cMConst]; ring
    linarith [h1, htri, hbound_fin, hbound_Dtail, hbound_Btail, hcomb]
  exact le_of_mul_le_mul_left hmul_bd hs0

private lemma cSumInt_eq :
    ∀ k : ℕ, k ≤ M + 1 →
      (cSumInt k : ℝ) / ((Sc * 4 ^ (M + 1) * (2 * M + 3).factorial : ℕ) : ℝ) =
        ∑ j ∈ range k, |cR j| / ((4 : ℝ) ^ (M + 1 - j) * ((2 * M + 3 - 2 * j).factorial : ℝ))
  | 0, _ => by simp [cSumInt]
  | k + 1, hk => by
    rw [cSumInt, sum_range_succ, ← cSumInt_eq k (by omega), Nat.cast_add, add_div]
    congr 1
    dsimp only [cR]
    have h4eq : (4 : ℝ) ^ (M + 1) = (4 : ℝ) ^ k * (4 : ℝ) ^ (M + 1 - k) := by
      rw [← pow_add]; congr 1; omega
    have hfeq : ((2 * M + 3).factorial : ℝ) =
        (((2 * M + 3).factorial / (2 * M + 3 - 2 * k).factorial : ℕ) : ℝ) *
        ((2 * M + 3 - 2 * k).factorial : ℝ) := by
      have hdvd : Nat.factorial (2 * M + 3 - 2 * k) ∣ Nat.factorial (2 * M + 3) :=
        Nat.factorial_dvd_factorial (by omega)
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hne : (((2 * M + 3).factorial / (2 * M + 3 - 2 * k).factorial : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.div_pos (Nat.factorial_le (by omega)) (Nat.factorial_pos _)).ne'
    have habs : |(cInt k : ℝ)| = ((cInt k).natAbs : ℝ) := (natCast_natAbs_R (cInt k)).symm
    push_cast
    rw [abs_div, abs_of_pos Sc_posR, habs, h4eq, hfeq]
    field_simp [Sc_posR.ne', hne]

private lemma cMConst_bound_aux (sc sa m cs : ℕ) (hsc : 0 < sc) (hsa : 0 < sa)
    (hchk : (2 * 4 ^ (m + 1) * sc + (2 * m + 4) * (2 * m + 5) * cs) * 4 * 2 ^ (2 * m + 4) * sa ≤
            3 * sc * 4 ^ (m + 1) * (2 * m + 4) * (2 * m + 5) * 2001 ^ (2 * m + 4) * (2 * 10 ^ 18)) :
    ((4 / 3 : ℝ) * (2 / ((2 * m + 5).factorial : ℝ) +
      (cs : ℝ) / ((sc * 4 ^ (m + 1) * (2 * m + 3).factorial : ℕ) : ℝ))) *
      ((2 * m + 3).factorial : ℝ) / (2001 / 2 : ℝ) ^ (2 * m + 4) ≤
    ((2 * 10 ^ 18 : ℕ) : ℝ) / (sa : ℝ) := by
  have hscR : (0 : ℝ) < (sc : ℝ) := by exact_mod_cast hsc
  have hsaR : (0 : ℝ) < (sa : ℝ) := by exact_mod_cast hsa
  have hfeq : ((2 * m + 5).factorial : ℝ) =
      ((2 * m + 4 : ℕ) : ℝ) * ((2 * m + 5 : ℕ) : ℝ) * ((2 * m + 3).factorial : ℝ) := by
    rw [show 2 * m + 5 = (2 * m + 4) + 1 by omega, Nat.factorial_succ (2 * m + 4),
        show 2 * m + 4 = (2 * m + 3) + 1 by omega, Nat.factorial_succ (2 * m + 3)]
    push_cast; ring
  have hcm_eq : ((4 / 3 : ℝ) * (2 / ((2 * m + 5).factorial : ℝ) +
      (cs : ℝ) / ((sc * 4 ^ (m + 1) * (2 * m + 3).factorial : ℕ) : ℝ))) *
      ((2 * m + 3).factorial : ℝ) =
      (4 * ((2 * 4 ^ (m + 1) * sc + (2 * m + 4) * (2 * m + 5) * cs : ℕ) : ℝ)) /
      (3 * ((sc * 4 ^ (m + 1) * (2 * m + 4) * (2 * m + 5) : ℕ) : ℝ)) := by
    rw [hfeq]; push_cast
    have h4 : (4 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hf3 : ((2 * m + 3).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (2 * m + 3)).ne'
    have hm4 : (2 * (m : ℝ) + 4) ≠ 0 := by positivity
    have hm5 : (2 * (m : ℝ) + 5) ≠ 0 := by positivity
    field_simp [hscR.ne', h4, hf3, hm4, hm5]
  have hden_pos : (0 : ℝ) < 3 * ((sc * 4 ^ (m + 1) * (2 * m + 4) * (2 * m + 5) : ℕ) : ℝ) *
      (2001 / 2 : ℝ) ^ (2 * m + 4) := by
    have hn : 0 < sc * 4 ^ (m + 1) * (2 * m + 4) * (2 * m + 5) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hsc (Nat.pow_pos (by omega))) (by omega)) (by omega)
    exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn)) (pow_pos (by norm_num) _)
  rw [hcm_eq, div_div, div_le_div_iff₀ hden_pos hsaR, div_pow]
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 4) := pow_pos (by norm_num) _
  rw [show 3 * ((sc * 4 ^ (m + 1) * (2 * m + 4) * (2 * m + 5) : ℕ) : ℝ) *
      ((2001 : ℝ) ^ (2 * m + 4) / (2 : ℝ) ^ (2 * m + 4)) =
      (3 * ((sc * 4 ^ (m + 1) * (2 * m + 4) * (2 * m + 5) : ℕ) : ℝ) * (2001 : ℝ) ^ (2 * m + 4)) /
      (2 : ℝ) ^ (2 * m + 4) by ring,
    mul_div_assoc', le_div_iff₀ h2p]
  have hchkR :
      (((2 * 4 ^ (m + 1) * sc + (2 * m + 4) * (2 * m + 5) * cs) * 4 * 2 ^ (2 * m + 4) * sa : ℕ) : ℝ) ≤
      ((3 * sc * 4 ^ (m + 1) * (2 * m + 4) * (2 * m + 5) * 2001 ^ (2 * m + 4) * (2 * 10 ^ 18) : ℕ) : ℝ) := by
    exact_mod_cast hchk
  push_cast at hchkR ⊢
  linarith only [hchkR]

private lemma cMConst_bound (hchk : checkCM = true) :
    cMConst * ((2 * M + 3).factorial : ℝ) / (2001 / 2 : ℝ) ^ (2 * M + 4) ≤
      ((2 * 10 ^ 18 : ℕ) : ℝ) / (Sa : ℝ) := by
  have hchk' := of_decide_eq_true (show decide ((2 * 4 ^ (M + 1) * Sc + (2 * M + 4) * (2 * M + 5) * cSumInt (M + 1)) * 4 * 2 ^ (2 * M + 4) * Sa ≤
      3 * Sc * 4 ^ (M + 1) * (2 * M + 4) * (2 * M + 5) * 2001 ^ (2 * M + 4) * (2 * 10 ^ 18)) = true from hchk)
  have hcs := cSumInt_eq (M + 1) le_rfl
  have hcm : cMConst = (4 / 3 : ℝ) * (2 / ((2 * M + 5).factorial : ℝ) +
      (cSumInt (M + 1) : ℝ) / ((Sc * 4 ^ (M + 1) * (2 * M + 3).factorial : ℕ) : ℝ)) := by
    dsimp only [cMConst]; rw [← hcs]
  rw [hcm]
  exact cMConst_bound_aux Sc Sa M (cSumInt (M + 1)) Sc_pos Sa_pos hchk'

private lemma binetSumLoop_sound :
    ∀ (k j fact pow4 denU : ℕ) (acc : ℤ × ℤ),
      fact = (2 * j + 1).factorial → pow4 = 2 ^ (2 * j + 2) → denU = 2001 ^ (2 * j + 2) →
      (acc.1 : ℝ) ≤ (Sa : ℝ) * ∑ i ∈ range j, cR i * ((2 * i + 1).factorial : ℝ) / (2001 / 2 : ℝ) ^ (2 * i + 2) →
      (Sa : ℝ) * ∑ i ∈ range j, cR i * ((2 * i + 1).factorial : ℝ) / (2001 / 2 : ℝ) ^ (2 * i + 2) ≤ (acc.2 : ℝ) →
      let res := binetSumLoop k j fact pow4 denU acc
      (res.1 : ℝ) / (Sa : ℝ) ≤
        ∑ i ∈ range (j + k), cR i * ((2 * i + 1).factorial : ℝ) / (2001 / 2 : ℝ) ^ (2 * i + 2) ∧
      ∑ i ∈ range (j + k), cR i * ((2 * i + 1).factorial : ℝ) / (2001 / 2 : ℝ) ^ (2 * i + 2) ≤
        (res.2 : ℝ) / (Sa : ℝ)
  | 0, j, _, _, _, acc, _, _, _, hlo, hhi => by
    simp only [binetSumLoop, Nat.add_zero]
    exact ⟨(div_le_iff₀ Sa_posR).mpr (by linarith), (le_div_iff₀ Sa_posR).mpr (by linarith)⟩
  | k + 1, j, fact, pow4, denU, acc, hf, hp, hd, hlo, hhi => by
    have hden_pos : 0 < Sc * denU := by rw [hd]; exact Nat.mul_pos Sc_pos (by positivity)
    have hdenR : (0 : ℝ) < ((Sc * denU : ℕ) : ℝ) := by exact_mod_cast hden_pos
    let num : ℤ := cInt j * ((fact * pow4 * Sa : ℕ) : ℤ)
    have hterm_eq : (num : ℝ) / ((Sc * denU : ℕ) : ℝ) =
        (Sa : ℝ) * (cR j * ((2 * j + 1).factorial : ℝ) / (2001 / 2 : ℝ) ^ (2 * j + 2)) := by
      dsimp only [num, cR]; rw [hf, hp, hd]; push_cast; rw [div_pow]
      field_simp [Sc_posR.ne']
    have hf' : fact * (2 * j + 2) * (2 * j + 3) = (2 * (j + 1) + 1).factorial := by
      rw [hf, show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega,
          Nat.factorial_succ (2 * j + 2), Nat.factorial_succ (2 * j + 1)]; ring
    have hp' : pow4 * 4 = 2 ^ (2 * (j + 1) + 2) := by
      rw [hp, show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega, pow_add]; ring
    have hd' : denU * (2001 * 2001) = 2001 ^ (2 * (j + 1) + 2) := by
      rw [hd, show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega, pow_add]; ring
    dsimp only [binetSumLoop]
    rw [show j + (k + 1) = (j + 1) + k by omega]
    apply binetSumLoop_sound k (j + 1) _ _ _ _ hf' hp' hd'
    · rw [sum_range_succ, mul_add]
      split_ifs with hn
      · have hdb := (nat_div_bounds (a := num.toNat) hden_pos).1
        have hnc : (num.toNat : ℝ) = (num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
        rw [hnc, hterm_eq] at hdb
        dsimp only at hdb ⊢
        rw [Int.cast_add, Int.cast_natCast]; linarith
      · have hdb := (nat_div_bounds (a := num.natAbs) hden_pos).2
        have hnc : (num.natAbs : ℝ) = -(num : ℝ) := by
          have hz : (num.natAbs : ℤ) = -num := by
            rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hn)]
          rw [← Int.cast_natCast (R := ℝ), hz, Int.cast_neg]
        rw [hnc, neg_div, hterm_eq, Nat.cast_add, Nat.cast_one] at hdb
        dsimp only at hdb ⊢
        rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]; linarith
    · rw [sum_range_succ, mul_add]
      split_ifs with hn
      · have hdb := (nat_div_bounds (a := num.toNat) hden_pos).2
        have hnc : (num.toNat : ℝ) = (num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
        rw [hnc, hterm_eq, Nat.cast_add, Nat.cast_one] at hdb
        dsimp only at hdb ⊢
        rw [Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_one]; linarith
      · have hdb := (nat_div_bounds (a := num.natAbs) hden_pos).1
        have hnc : (num.natAbs : ℝ) = -(num : ℝ) := by
          have hz : (num.natAbs : ℤ) = -num := by
            rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hn)]
          rw [← Int.cast_natCast (R := ℝ), hz, Int.cast_neg]
        rw [hnc, neg_div, hterm_eq] at hdb
        dsimp only at hdb ⊢
        rw [Int.cast_sub, Int.cast_natCast]; linarith

private lemma checkDeltaOne_all : checkDeltaAll (M + 1) = true := by
  have h1 : checkDeltaOne 1 = true := by decide
  have h2 : checkDeltaOne 2 = true := by decide
  have h3 : checkDeltaOne 3 = true := by decide
  have h4 : checkDeltaOne 4 = true := by decide
  have h5 : checkDeltaOne 5 = true := by decide
  have h6 : checkDeltaOne 6 = true := by decide
  have h7 : checkDeltaOne 7 = true := by decide
  have h8 : checkDeltaOne 8 = true := by decide
  have h9 : checkDeltaOne 9 = true := by decide
  have h10 : checkDeltaOne 10 = true := by decide
  have h11 : checkDeltaOne 11 = true := by decide
  have h12 : checkDeltaOne 12 = true := by decide
  have h13 : checkDeltaOne 13 = true := by decide
  have h14 : checkDeltaOne 14 = true := by decide
  have h15 : checkDeltaOne 15 = true := by decide
  have h16 : checkDeltaOne 16 = true := by decide
  have h17 : checkDeltaOne 17 = true := by decide
  have h18 : checkDeltaOne 18 = true := by decide
  have h19 : checkDeltaOne 19 = true := by decide
  have h20 : checkDeltaOne 20 = true := by decide
  have h21 : checkDeltaOne 21 = true := by decide
  have h22 : checkDeltaOne 22 = true := by decide
  have h23 : checkDeltaOne 23 = true := by decide
  have h24 : checkDeltaOne 24 = true := by decide
  have h25 : checkDeltaOne 25 = true := by decide
  have h26 : checkDeltaOne 26 = true := by decide
  have h27 : checkDeltaOne 27 = true := by decide
  have h28 : checkDeltaOne 28 = true := by decide
  have h29 : checkDeltaOne 29 = true := by decide
  have h30 : checkDeltaOne 30 = true := by decide
  have h31 : checkDeltaOne 31 = true := by decide
  have h32 : checkDeltaOne 32 = true := by decide
  have h33 : checkDeltaOne 33 = true := by decide
  have h34 : checkDeltaOne 34 = true := by decide
  have h35 : checkDeltaOne 35 = true := by decide
  have h36 : checkDeltaOne 36 = true := by decide
  have h37 : checkDeltaOne 37 = true := by decide
  change checkDeltaAll 37 = true
  simp only [checkDeltaAll, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    h31, h32, h33, h34, h35, h36, h37, Bool.and_self]

lemma binet_tail_bounds :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    (binLoA : ℝ) / (Sa : ℝ) ≤ (∑' r : ℕ, d (1 / (((1000 + r : ℕ) : ℝ) + 1))) ∧
    (∑' r : ℕ, d (1 / (((1000 + r : ℕ) : ℝ) + 1))) ≤ (binHiA : ℝ) / (Sa : ℝ) := by
  intro d
  have hchkD : checkDeltaAll (M + 1) = true := checkDeltaOne_all
  have hchkC : checkCM = true := by decide
  have hchkS : checkCSmall (M + 1) = true := by decide
  have hdelta : ∀ n : ℕ, 1 ≤ n → n ≤ M + 1 →
      |dCoeff n - ∑ j ∈ range n, bCoeff (n - 1 - j) * cR j| ≤ 1 / (Sc : ℝ) :=
    fun n h1 h2 => delta_bound_of_check h1 (checkDeltaAll_get hchkD h1 h2)
  let u : ℝ := 2001 / 2
  have hu : 0 < u := by norm_num [u]
  let T (s : ℝ) : ℝ := ∑ j ∈ range (M + 1), cR j * s ^ (2 * j + 1)
  let E (s : ℝ) : ℝ := (∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * s ^ (2 * n - 1)) + cMConst * s ^ (2 * M + 3)
  have hI_eq : (∑' r : ℕ, d (1 / (((1000 + r : ℕ) : ℝ) + 1))) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * gKer s := binet_identity_1000
  have hT_int_eq : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * T s =
      ∑ j ∈ range (M + 1), cR j * ((2 * j + 1).factorial : ℝ) / u ^ (2 * j + 2) := by
    have hcongr : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * T s =
        ∫ s in Set.Ioi (0 : ℝ), ∑ j ∈ range (M + 1), cR j * (Real.exp (-(u * s)) * s ^ (2 * j + 1)) := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro s _; dsimp [T]; rw [Finset.mul_sum]
      apply sum_congr rfl; intro j _; ring
    rw [hcongr, integral_finsetSum _ fun j _ => (integrable_exp_neg_pow_Ioi hu (2 * j + 1)).const_mul (cR j)]
    apply sum_congr rfl; intro j _
    rw [integral_const_mul, integral_exp_neg_pow_Ioi hu (2 * j + 1)]; ring
  have hE_int_eq : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * E s =
      (∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * ((2 * n - 1).factorial : ℝ) / u ^ (2 * n)) +
      cMConst * ((2 * M + 3).factorial : ℝ) / u ^ (2 * M + 4) := by
    have h1 : IntegrableOn (fun s : ℝ => Real.exp (-(u * s)) *
        ∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * s ^ (2 * n - 1)) (Set.Ioi 0) volume := by
      refine IntegrableOn.congr_fun
        (integrable_finsetSum _ fun n _ => (integrable_exp_neg_pow_Ioi hu (2 * n - 1)).const_mul (1 / (Sc : ℝ)))
        (fun s _ => by rw [Finset.mul_sum]; apply sum_congr rfl; intro n _; ring) measurableSet_Ioi
    have h2 : IntegrableOn (fun s : ℝ => Real.exp (-(u * s)) * (cMConst * s ^ (2 * M + 3))) (Set.Ioi 0) volume :=
      IntegrableOn.congr_fun
        ((integrable_exp_neg_pow_Ioi hu (2 * M + 3)).const_mul cMConst)
        (fun s _ => by ring) measurableSet_Ioi
    have hadd : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * E s =
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * ∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * s ^ (2 * n - 1)) +
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * (cMConst * s ^ (2 * M + 3))) := by
      rw [← integral_add h1 h2]; apply setIntegral_congr_fun measurableSet_Ioi; intro s _; dsimp [E]; ring
    rw [hadd]
    congr 1
    · have hc : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * ∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * s ^ (2 * n - 1) =
          ∫ s in Set.Ioi (0 : ℝ), ∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * (Real.exp (-(u * s)) * s ^ (2 * n - 1)) := by
        apply setIntegral_congr_fun measurableSet_Ioi; intro s _; dsimp only; rw [Finset.mul_sum]; apply sum_congr rfl; intro n _; ring
      rw [hc, integral_finsetSum _ fun n _ => (integrable_exp_neg_pow_Ioi hu (2 * n - 1)).const_mul (1 / (Sc : ℝ))]
      apply sum_congr rfl; intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      rw [integral_const_mul, integral_exp_neg_pow_Ioi hu (2 * n - 1), show (2 * n - 1) + 1 = 2 * n by omega]; ring
    · have hc : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * (cMConst * s ^ (2 * M + 3)) =
          cMConst * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * s ^ (2 * M + 3) := by
        rw [← integral_const_mul]; apply setIntegral_congr_fun measurableSet_Ioi; intro s _; ring
      rw [hc, integral_exp_neg_pow_Ioi hu (2 * M + 3)]; ring
  -- Bound |∫_0^∞ e^(-us) g(s) - ∫_0^∞ e^(-us) T(s)|
  have hg_cont : ContinuousOn (fun s : ℝ => Real.exp (-(u * s)) * gKer s) (Set.Ioi 0) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_)
    have hs0 : 0 < s := hs
    exact mul_ne_zero hs0.ne' (lt_of_lt_of_le hs0 (two_sinh_half_ge hs0.le)).ne'
  have hg_int : IntegrableOn (fun s : ℝ => Real.exp (-(u * s)) * gKer s) (Set.Ioi 0) volume := by
    refine (integrable_exp_neg_mul_Ioi hu).mono' (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hgb := gKer_bounds hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hgb.1)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hgb.2
  have hT_int : IntegrableOn (fun s : ℝ => Real.exp (-(u * s)) * T s) (Set.Ioi 0) volume := by
    refine IntegrableOn.congr_fun
      (integrable_finsetSum _ fun j _ => (integrable_exp_neg_pow_Ioi hu (2 * j + 1)).const_mul (cR j))
      (fun s _ => by dsimp only [T]; rw [Finset.mul_sum]; apply sum_congr rfl; intro j _; ring) measurableSet_Ioi
  have hE_int : IntegrableOn (fun s : ℝ => Real.exp (-(u * s)) * E s) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun s : ℝ => Real.exp (-(u * s)) *
        ∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * s ^ (2 * n - 1)) (Set.Ioi 0) volume :=
      IntegrableOn.congr_fun
        (integrable_finsetSum _ fun n _ => (integrable_exp_neg_pow_Ioi hu (2 * n - 1)).const_mul (1 / (Sc : ℝ)))
        (fun s _ => by rw [Finset.mul_sum]; apply sum_congr rfl; intro n _; ring) measurableSet_Ioi
    have h2 : IntegrableOn (fun s : ℝ => Real.exp (-(u * s)) * (cMConst * s ^ (2 * M + 3))) (Set.Ioi 0) volume :=
      IntegrableOn.congr_fun
        ((integrable_exp_neg_pow_Ioi hu (2 * M + 3)).const_mul cMConst)
        (fun s _ => by ring) measurableSet_Ioi
    exact IntegrableOn.congr_fun (h1.add h2) (fun s _ => by dsimp only [E, Pi.add_apply]; ring) measurableSet_Ioi
  have hsplit_Ioi (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi 0) volume) :
      ∫ s in Set.Ioi (0 : ℝ), f s = (∫ s in Set.Ioc (0 : ℝ) 1, f s) + (∫ s in Set.Ioi (1 : ℝ), f s) := by
    have hu_set : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi_same
    rw [hu_set, setIntegral_union hdisj measurableSet_Ioi
      (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have h_Ioc_bd : |∫ s in Set.Ioc (0 : ℝ) 1, (Real.exp (-(u * s)) * gKer s - Real.exp (-(u * s)) * T s)| ≤
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * E s := by
    calc |∫ s in Set.Ioc (0 : ℝ) 1, (Real.exp (-(u * s)) * gKer s - Real.exp (-(u * s)) * T s)|
        ≤ ∫ s in Set.Ioc (0 : ℝ) 1, |Real.exp (-(u * s)) * gKer s - Real.exp (-(u * s)) * T s| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s : ℝ => Real.exp (-(u * s)) * gKer s - Real.exp (-(u * s)) * T s)
      _ ≤ ∫ s in Set.Ioc (0 : ℝ) 1, Real.exp (-(u * s)) * E s := by
          apply setIntegral_mono_on
            ((hg_int.mono_set Set.Ioc_subset_Ioi_self).sub (hT_int.mono_set Set.Ioc_subset_Ioi_self)).norm
            (hE_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
          intro s hs
          dsimp only [Pi.sub_apply]
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (gKer_poly_err hs.1 hs.2 hdelta) (Real.exp_pos _).le
      _ ≤ ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * E s := by
          apply setIntegral_mono_set hE_int
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            have hE_nn : 0 ≤ E s := add_nonneg
              (sum_nonneg fun n _ => mul_nonneg (by positivity) (pow_nonneg hs.le _))
              (mul_nonneg (by dsimp [cMConst]; positivity) (pow_nonneg hs.le _))
            exact mul_nonneg (Real.exp_pos _).le hE_nn
          · exact Eventually.of_forall Set.Ioc_subset_Ioi_self
  have hexp_tail : ∀ a : ℝ, 0 < a → ∫ s in Set.Ioi (1 : ℝ), Real.exp (-(a * s)) = Real.exp (-a) / a := by
    intro a ha
    have h := integral_exp_mul_Ioi (a := -a) (by linarith) (1 : ℝ)
    have hc : ∫ s in Set.Ioi (1 : ℝ), Real.exp (-(a * s)) = ∫ s in Set.Ioi (1 : ℝ), Real.exp (-a * s) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring_nf
    rw [hc, h]; simp [div_eq_inv_mul]
  have he_999 : ((10 : ℝ)) ^ 333 ≤ Real.exp 999 := by
    have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (5 / 2 : ℝ) ^ 999 ≤ (Real.exp 1) ^ 999 := pow_le_pow_left₀ (by norm_num) h1 999
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2
    have h3 : (10 : ℝ) ^ 333 ≤ (5 / 2 : ℝ) ^ 999 := by
      have : ((10 : ℝ)) ^ 333 ≤ ((5 / 2 : ℝ) ^ 3) ^ 333 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) 333
      rwa [← pow_mul] at this
    exact h3.trans h2
  have hSa_le_10_333 : (Sa : ℝ) ≤ (10 : ℝ) ^ 333 := by
    have h1 : (Sa : ℝ) ≤ ((10 ^ 111 : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast (by decide : Sa ≤ (10 ^ 111) ^ 3)
    rw [Nat.cast_pow, ← pow_mul] at h1
    simpa using h1
  have hC0Sa_le_10_333 : (((M + 1) * (2 * M + 1).factorial : ℕ) : ℝ) * (Sa : ℝ) ≤ (10 : ℝ) ^ 333 := by
    have h1 : (((M + 1) * (2 * M + 1).factorial * Sa : ℕ) : ℝ) ≤ ((10 ^ 111 : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast (by decide : (M + 1) * (2 * M + 1).factorial * Sa ≤ (10 ^ 111) ^ 3)
    rw [Nat.cast_pow, ← pow_mul, Nat.cast_mul] at h1
    simpa using h1
  have hg_tail_bd : |∫ s in Set.Ioi (1 : ℝ), Real.exp (-(u * s)) * gKer s| ≤ 1 / (Sa : ℝ) := by
    have hnn : 0 ≤ ∫ s in Set.Ioi (1 : ℝ), Real.exp (-(u * s)) * gKer s :=
      setIntegral_nonneg measurableSet_Ioi fun s hs => mul_nonneg (Real.exp_pos _).le (gKer_bounds (by linarith [hs.out])).1
    rw [abs_of_nonneg hnn]
    have h1 : ∫ s in Set.Ioi (1 : ℝ), Real.exp (-(u * s)) * gKer s ≤
        ∫ s in Set.Ioi (1 : ℝ), Real.exp (-(u * s)) := by
      apply setIntegral_mono_on (hg_int.mono_set (Set.Ioi_subset_Ioi zero_le_one))
        ((integrable_exp_neg_mul_Ioi hu).mono_set (Set.Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi
      intro s hs; exact mul_le_of_le_one_right (Real.exp_pos _).le (gKer_bounds (by linarith [hs.out])).2
    rw [hexp_tail u hu] at h1
    have h2 : Real.exp (-u) / u ≤ 1 / (Sa : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) Sa_posR]
      have h999 : Real.exp 999 ≤ Real.exp u := Real.exp_le_exp.mpr (by norm_num [u])
      have hu1 : (1 : ℝ) ≤ u := by norm_num [u]
      have hSa_exp : (Sa : ℝ) ≤ Real.exp u := hSa_le_10_333.trans (he_999.trans h999)
      nlinarith only [hSa_exp, hu1, Real.exp_pos u]
    exact h1.trans h2
  have hT_tail_bd : |∫ s in Set.Ioi (1 : ℝ), Real.exp (-(u * s)) * T s| ≤ 1 / (Sa : ℝ) := by
    let C0 : ℝ := ((M + 1) * (2 * M + 1).factorial : ℕ)
    calc |∫ s in Set.Ioi (1 : ℝ), Real.exp (-(u * s)) * T s|
        ≤ ∫ s in Set.Ioi (1 : ℝ), |Real.exp (-(u * s)) * T s| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s : ℝ => Real.exp (-(u * s)) * T s)
      _ ≤ ∫ s in Set.Ioi (1 : ℝ), C0 * Real.exp (-((u - 1) * s)) := by
          have hu_m1 : 0 < u - 1 := by norm_num [u]
          apply setIntegral_mono_on (hT_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)).norm
            (IntegrableOn.mono_set ((integrable_exp_neg_mul_Ioi hu_m1).const_mul C0) (Set.Ioi_subset_Ioi zero_le_one))
            measurableSet_Ioi
          intro s hs
          have hs0 : 0 ≤ s := by linarith [hs.out]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hT_bd : |T s| ≤ C0 * Real.exp s := by
            calc |T s| ≤ ∑ j ∈ range (M + 1), |cR j * s ^ (2 * j + 1)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j ∈ range (M + 1), ((2 * M + 1).factorial : ℝ) * Real.exp s := by
                  apply sum_le_sum; intro j hj
                  have hj' : j ≤ M := by have := mem_range.mp hj; omega
                  rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
                  have hcj : |cR j| ≤ 1 := by
                    dsimp [cR]; rw [abs_div, abs_of_pos Sc_posR, div_le_one Sc_posR]
                    have := checkCSmall_get hchkS (mem_range.mp hj)
                    have hR : ((cInt j).natAbs : ℝ) ≤ (Sc : ℝ) := by exact_mod_cast this
                    rwa [natCast_natAbs_R] at hR
                  have hpow : s ^ (2 * j + 1) ≤ ((2 * j + 1).factorial : ℝ) * Real.exp s := by
                    have := Real.pow_div_factorial_le_exp s hs0 (2 * j + 1)
                    rw [div_le_iff₀ (by positivity)] at this; linarith
                  have hf_le : ((2 * j + 1).factorial : ℝ) ≤ ((2 * M + 1).factorial : ℝ) := by
                    exact_mod_cast Nat.factorial_le (by omega)
                  exact (mul_le_mul hcj (hpow.trans (mul_le_mul_of_nonneg_right hf_le (Real.exp_pos _).le))
                    (pow_nonneg hs0 _) zero_le_one).trans_eq (one_mul _)
              _ = C0 * Real.exp s := by simp [C0]; ring
          have := mul_le_mul_of_nonneg_left hT_bd (Real.exp_pos (-(u * s))).le
          calc Real.exp (-(u * s)) * |T s| ≤ Real.exp (-(u * s)) * (C0 * Real.exp s) := this
            _ = C0 * (Real.exp (-(u * s)) * Real.exp s) := by ring
            _ = C0 * Real.exp (-((u - 1) * s)) := by rw [← Real.exp_add]; congr 2; ring
      _ = C0 * (Real.exp (-(u - 1)) / (u - 1)) := by
          rw [integral_const_mul, hexp_tail (u - 1) (by norm_num [u])]
      _ ≤ 1 / (Sa : ℝ) := by
          rw [Real.exp_neg, inv_eq_one_div, div_div, mul_one_div,
            div_le_div_iff₀ (mul_pos (Real.exp_pos _) (by norm_num [u])) Sa_posR]
          have h999 : Real.exp 999 ≤ Real.exp (u - 1) := Real.exp_le_exp.mpr (by norm_num [u])
          have hu1 : (1 : ℝ) ≤ u - 1 := by norm_num [u]
          have hC0_exp : C0 * (Sa : ℝ) ≤ Real.exp (u - 1) := by
            dsimp only [C0]
            exact hC0Sa_le_10_333.trans (he_999.trans h999)
          nlinarith only [hC0_exp, hu1, Real.exp_pos (u - 1)]
  have hdelta_int_bd : ∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * ((2 * n - 1).factorial : ℝ) / u ^ (2 * n) ≤
      4 / (Sa : ℝ) := by
    have hterm : ∀ n ∈ Icc 1 (M + 1),
        (1 / (Sc : ℝ)) * ((2 * n - 1).factorial : ℝ) / u ^ (2 * n) ≤ 1 / ((Sc : ℝ) * u ^ 2) := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hn2 : n ≤ M + 1 := (mem_Icc.mp hn).2
      have hfu : ((2 * n - 1).factorial : ℝ) ≤ u ^ (2 * n - 2) := by
        have hnat : (2 * n - 1).factorial ≤ 1000 ^ (2 * n - 2) := by
          have : ∀ k : ℕ, k ≤ M + 1 → (2 * k - 1).factorial ≤ 1000 ^ (2 * k - 2) := by
            intro k hk
            induction k with
            | zero => simp
            | succ k ih =>
              cases k with
              | zero => simp
              | succ m =>
                have ih' := ih (by omega)
                rw [show 2 * (m + 2) - 1 = (2 * (m + 1) - 1) + 2 by omega,
                    show 2 * (m + 2) - 2 = (2 * (m + 1) - 2) + 2 by omega,
                    Nat.factorial_succ, Nat.factorial_succ, pow_add]
                have hfac : (2 * (m + 1) + 1) * (2 * (m + 1)) ≤ 1000 ^ 2 := by
                  have hm_le : m ≤ 35 := by dsimp [M] at hk; omega
                  nlinarith only [hm_le]
                calc (2 * (m + 1) - 1 + 1 + 1) * ((2 * (m + 1) - 1 + 1) * (2 * (m + 1) - 1).factorial)
                    = ((2 * (m + 1) + 1) * (2 * (m + 1))) * (2 * (m + 1) - 1).factorial := by
                        have : 2 * (m + 1) - 1 + 1 = 2 * (m + 1) := by omega
                        rw [this]; ring
                  _ ≤ 1000 ^ 2 * 1000 ^ (2 * (m + 1) - 2) := Nat.mul_le_mul hfac ih'
                  _ = 1000 ^ (2 * (m + 1) - 2) * 1000 ^ 2 := by ring
          exact this n hn2
        have h1 : ((2 * n - 1).factorial : ℝ) ≤ (1000 : ℝ) ^ (2 * n - 2) := by exact_mod_cast hnat
        exact h1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num [u]) _)
      rw [show (1 / (Sc : ℝ)) * ((2 * n - 1).factorial : ℝ) / u ^ (2 * n) =
            ((2 * n - 1).factorial : ℝ) / ((Sc : ℝ) * u ^ (2 * n)) by ring,
          div_le_div_iff₀ (mul_pos Sc_posR (pow_pos hu _)) (mul_pos Sc_posR (pow_pos hu _))]
      have hpow : u ^ (2 * n) = u ^ (2 * n - 2) * u ^ 2 := by rw [← pow_add]; exact congrArg (u ^ ·) (by omega)
      rw [hpow, one_mul, show (Sc : ℝ) * (u ^ (2 * n - 2) * u ^ 2) = u ^ (2 * n - 2) * ((Sc : ℝ) * u ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right hfu (mul_pos Sc_posR (pow_pos hu 2)).le
    calc ∑ n ∈ Icc 1 (M + 1), (1 / (Sc : ℝ)) * ((2 * n - 1).factorial : ℝ) / u ^ (2 * n)
        ≤ ∑ _n ∈ Icc 1 (M + 1), 1 / ((Sc : ℝ) * u ^ 2) := sum_le_sum hterm
      _ = ((M + 1 : ℕ) : ℝ) / ((Sc : ℝ) * u ^ 2) := by simp [Nat.card_Icc]; ring
      _ ≤ 4 / (Sa : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos Sc_posR (pow_pos hu 2)) Sa_posR]
          have h1 : (M + 1) * Sa ≤ 4 * (Sc * 1000000) := by decide
          have h1R : ((M + 1 : ℕ) : ℝ) * (Sa : ℝ) ≤ 4 * ((Sc : ℝ) * 1000000) := by exact_mod_cast h1
          have hu2 : (1000000 : ℝ) ≤ u ^ 2 := by norm_num [u]
          nlinarith only [Sc_posR, h1R, hu2]
  have hcm_bd := cMConst_bound hchkC
  let IG : ℝ := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * gKer s
  let IT : ℝ := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u * s)) * T s
  have htotal_err : |IG - IT| ≤ (binErrA : ℝ) / (Sa : ℝ) := by
    have hg_sp : IG =
        (∫ s in Set.Ioc (0 : ℝ) 1, Real.exp (-(u * s)) * gKer s) +
        (∫ s in Set.Ioi (1 : ℝ), Real.exp (-(u * s)) * gKer s) := by
      dsimp only [IG]; exact hsplit_Ioi (fun s => Real.exp (-(u * s)) * gKer s) hg_int
    have hT_sp : IT =
        (∫ s in Set.Ioc (0 : ℝ) 1, Real.exp (-(u * s)) * T s) +
        (∫ s in Set.Ioi (1 : ℝ), Real.exp (-(u * s)) * T s) := by
      dsimp only [IT]; exact hsplit_Ioi (fun s => Real.exp (-(u * s)) * T s) hT_int
    let B1 : ℝ := ∫ s in Set.Ioc (0 : ℝ) 1, (Real.exp (-(u * s)) * gKer s - Real.exp (-(u * s)) * T s)
    let B2 : ℝ := ∫ s in Set.Ioi (1 : ℝ), Real.exp (-(u * s)) * gKer s
    let B3 : ℝ := ∫ s in Set.Ioi (1 : ℝ), Real.exp (-(u * s)) * T s
    have hsub : B1 =
        (∫ s in Set.Ioc (0 : ℝ) 1, Real.exp (-(u * s)) * gKer s) -
        (∫ s in Set.Ioc (0 : ℝ) 1, Real.exp (-(u * s)) * T s) := by
      dsimp only [B1]
      exact integral_sub (hg_int.mono_set Set.Ioc_subset_Ioi_self) (hT_int.mono_set Set.Ioc_subset_Ioi_self)
    have hrearr : IG - IT = B1 + B2 - B3 := by
      linarith [hg_sp, hT_sp, hsub]
    rw [hrearr]
    have htri : |B1 + B2 - B3| ≤ |B1| + |B2| + |B3| := by
      have hs1' : |B1 + B2 - B3| ≤ |B1 + B2| + |B3| := abs_sub _ _
      have hs2' : |B1 + B2| ≤ |B1| + |B2| := abs_add_le _ _
      linarith
    have herr_sum : ((2 * 10 ^ 18 : ℕ) : ℝ) / (Sa : ℝ) + 4 / (Sa : ℝ) + 1 / (Sa : ℝ) + 1 / (Sa : ℝ) ≤
        (binErrA : ℝ) / (Sa : ℝ) := by
      dsimp only [binErrA]; push_cast
      rw [← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) Sa_posR.le
    linarith [htri, h_Ioc_bd, hE_int_eq, hdelta_int_bd, hcm_bd, hg_tail_bd, hT_tail_bd, herr_sum]
  have hsum_bd := binetSumLoop_sound (M + 1) 0 1 4 (2001 * 2001) (0, 0) (by simp) (by norm_num) (by norm_num) (by simp) (by simp)
  change (binetRaw.1 : ℝ) / (Sa : ℝ) ≤ _ ∧ _ ≤ (binetRaw.2 : ℝ) / (Sa : ℝ) at hsum_bd
  simp only [Nat.zero_add] at hsum_bd
  have hT_eq_sum : IT =
      ∑ j ∈ range (M + 1), cR j * ((2 * j + 1).factorial : ℝ) / (2001 / 2 : ℝ) ^ (2 * j + 2) := by
    dsimp only [IT]; exact hT_int_eq
  have hI_eq' : ∑' r : ℕ, d (1 / ((1000 + r : ℕ) + 1 : ℝ)) = IG := hI_eq
  rw [hI_eq']
  dsimp only [binLoA, binHiA]
  push_cast
  have hlo_err : -((binErrA : ℝ) / (Sa : ℝ)) ≤ IG - IT := (abs_le.mp htotal_err).1
  have hhi_err : IG - IT ≤ (binErrA : ℝ) / (Sa : ℝ) := (abs_le.mp htotal_err).2
  have hlo_sum : (binetRaw.1 : ℝ) / (Sa : ℝ) ≤ IT := by
    rw [hT_eq_sum]; exact hsum_bd.1
  have hhi_sum : IT ≤ (binetRaw.2 : ℝ) / (Sa : ℝ) := by
    rw [hT_eq_sum]; exact hsum_bd.2
  constructor
  · rw [sub_div]
    linarith only [hlo_sum, hlo_err]
  · rw [add_div]
    linarith only [hhi_sum, hhi_err]

-- Section 8: Combine c, certify exp(pi) and exp(-c), check k = 57..113, and close H2

private def cLoA : ℤ := angLoA - lnHiA - binHiA
private def cHiA : ℤ := angHiA - lnLoA - binLoA
private def cLo : ℕ := (cLoA / (SaDivS : ℤ)).toNat
private def cHi : ℕ := ((cHiA + (SaDivS : ℤ) - 1) / (SaDivS : ℤ)).toNat

lemma c_bounds :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    (cLo : ℝ) / (S : ℝ) ≤ c ∧ c ≤ (cHi : ℝ) / (S : ℝ) := by
  intro d c
  have heq : c = Arxiv.«2607.05739».angleSum 1000 - Real.log (2001 / 2 : ℝ) -
      ∑' r : ℕ, d (1 / (((1000 + r : ℕ) : ℝ) + 1)) := by
    have h := ArctanR1H2R2H2Tail.angleSum_sub_phaseConst_eq 1000
    dsimp only at h
    have hu : ((1000 : ℕ) : ℝ) + 1 / 2 = 2001 / 2 := by norm_num
    rw [hu] at h
    linarith
  obtain ⟨ha_lo, ha_hi⟩ := angleSum_1000_bounds
  obtain ⟨hl_lo, hl_hi⟩ := log_2001_div_2_bounds
  obtain ⟨hb_lo, hb_hi⟩ := binet_tail_bounds
  dsimp only [d] at heq hb_lo hb_hi
  simp only [Nat.cast_add, Nat.cast_ofNat] at heq hb_lo hb_hi
  have hcA_lo : (cLoA : ℝ) / (Sa : ℝ) ≤ c := by
    rw [heq]; dsimp only [cLoA]; push_cast
    linarith only [ha_lo, hl_hi, hb_hi,
      show ((angLoA : ℝ) - (lnHiA : ℝ) - (binHiA : ℝ)) / (Sa : ℝ) =
        (angLoA : ℝ) / (Sa : ℝ) - (lnHiA : ℝ) / (Sa : ℝ) - (binHiA : ℝ) / (Sa : ℝ) by ring]
  have hcA_hi : c ≤ (cHiA : ℝ) / (Sa : ℝ) := by
    rw [heq]; dsimp only [cHiA]; push_cast
    linarith only [ha_hi, hl_lo, hb_lo,
      show ((angHiA : ℝ) - (lnLoA : ℝ) - (binLoA : ℝ)) / (Sa : ℝ) =
        (angHiA : ℝ) / (Sa : ℝ) - (lnLoA : ℝ) / (Sa : ℝ) - (binLoA : ℝ) / (Sa : ℝ) by ring]
  have hd_pos : 0 < SaDivS := by decide
  have hd_posZ : (0 : ℤ) < (SaDivS : ℤ) := by exact_mod_cast hd_pos
  have hdR : (0 : ℝ) < (SaDivS : ℝ) := by exact_mod_cast hd_pos
  have hcLo_nn : 0 ≤ cLoA := by decide
  have hcHi_nn : 0 ≤ cHiA := by decide
  have hSaR : (Sa : ℝ) = (S : ℝ) * (SaDivS : ℝ) := by exact_mod_cast Sa_eq
  constructor
  · have hcast : (cLo : ℤ) = cLoA / (SaDivS : ℤ) := by
      unfold cLo; exact Int.toNat_of_nonneg (Int.ediv_nonneg hcLo_nn (by exact_mod_cast hd_pos.le))
    have hmul : (cLo : ℤ) * (SaDivS : ℤ) ≤ cLoA := by
      rw [hcast]; exact Int.ediv_mul_le cLoA (by exact_mod_cast hd_pos.ne')
    have h1 : (cLo : ℝ) / (S : ℝ) ≤ (cLoA : ℝ) / (Sa : ℝ) := by
      rw [hSaR, div_le_div_iff₀ S_posR (mul_pos S_posR hdR)]
      have hmulR : (cLo : ℝ) * (SaDivS : ℝ) ≤ (cLoA : ℝ) := by exact_mod_cast hmul
      linarith only [mul_le_mul_of_nonneg_right hmulR S_posR.le]
    exact h1.trans hcA_lo
  · have hcast : (cHi : ℤ) = (cHiA + (SaDivS : ℤ) - 1) / (SaDivS : ℤ) := by
      unfold cHi; exact Int.toNat_of_nonneg (Int.ediv_nonneg (by linarith only [hcHi_nn, hd_posZ]) (by exact_mod_cast hd_pos.le))
    have hmul : cHiA ≤ (cHi : ℤ) * (SaDivS : ℤ) := by
      rw [hcast]
      have h1 := int_ediv_mul_add_emod (cHiA + (SaDivS : ℤ) - 1) (SaDivS : ℤ)
      have h2 := Int.emod_lt_of_pos (cHiA + (SaDivS : ℤ) - 1) hd_posZ
      have h3 : (SaDivS : ℤ) * ((cHiA + (SaDivS : ℤ) - 1) / (SaDivS : ℤ)) =
          ((cHiA + (SaDivS : ℤ) - 1) / (SaDivS : ℤ)) * (SaDivS : ℤ) := Int.mul_comm _ _
      omega
    have h1 : (cHiA : ℝ) / (Sa : ℝ) ≤ (cHi : ℝ) / (S : ℝ) := by
      rw [hSaR, div_le_div_iff₀ (mul_pos S_posR hdR) S_posR]
      have hmulR : (cHiA : ℝ) ≤ (cHi : ℝ) * (SaDivS : ℝ) := by exact_mod_cast hmul
      linarith only [mul_le_mul_of_nonneg_right hmulR S_posR.le]
    exact hcA_hi.trans h1

private def ep0Lo : ℕ := (expRatBounds S piLo (1024 * S) 52).1
private def ep0Hi : ℕ := (expRatBounds S piHi (1024 * S) 52).2
private def epRes : ℕ × ℕ := sqPow2 S 10 ep0Lo ep0Hi
private def ec0Lo : ℕ := (expRatBounds S cLo (1024 * S) 42).1
private def ec0Hi : ℕ := (expRatBounds S cHi (1024 * S) 42).2
private def ecRes : ℕ × ℕ := sqPow2 S 10 ec0Lo ec0Hi
private def encLo : ℕ := (S * S) / ecRes.2
private def encHi : ℕ := (S * S) / ecRes.1 + 1

private lemma exp_pi_bounds :
    (epRes.1 : ℝ) / (S : ℝ) ≤ Real.exp Real.pi ∧
    Real.exp Real.pi ≤ (epRes.2 : ℝ) / (S : ℝ) := by
  have hle : piHi ≤ 1024 * S := by decide
  have hpi_lo_le : piLo ≤ 1024 * S := by decide
  obtain ⟨hpl, hph⟩ := pi_bounds
  have h1 := (expRatBounds_sound (sc := S) (p := piLo) (q := 1024 * S) (K := 52)
    hpi_lo_le (by exact Nat.mul_pos (by decide) S_pos) S_pos (by decide)).1
  have h2 := (expRatBounds_sound (sc := S) (p := piHi) (q := 1024 * S) (K := 52)
    hle (by exact Nat.mul_pos (by decide) S_pos) S_pos (by decide)).2
  have hlo : (ep0Lo : ℝ) / (S : ℝ) ≤ Real.exp (Real.pi / 1024) := by
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    push_cast; rw [show (piLo : ℝ) / (1024 * (S : ℝ)) = ((piLo : ℝ) / (S : ℝ)) / 1024 by ring]
    linarith
  have hhi : Real.exp (Real.pi / 1024) ≤ (ep0Hi : ℝ) / (S : ℝ) := by
    refine (Real.exp_le_exp.mpr ?_).trans h2
    push_cast; rw [show (piHi : ℝ) / (1024 * (S : ℝ)) = ((piHi : ℝ) / (S : ℝ)) / 1024 by ring]
    linarith
  have hsq := sqPow2_sound S_pos 10 ep0Lo ep0Hi (x := Real.exp (Real.pi / 1024)) hlo hhi
  have hpow : (Real.exp (Real.pi / 1024)) ^ (2 ^ 10) = Real.exp Real.pi := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  simpa only [epRes, hpow] using hsq

private lemma exp_neg_c_bounds :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    (encLo : ℝ) / (S : ℝ) ≤ Real.exp (-c) ∧ Real.exp (-c) ≤ (encHi : ℝ) / (S : ℝ) := by
  intro d c
  have hc_hi_le : cHi ≤ 1024 * S := by decide
  have hc_lo_le : cLo ≤ 1024 * S := by decide
  have hec_pos : 0 < ecRes.1 := by decide
  obtain ⟨hcl, hch⟩ := c_bounds
  have h1 := (expRatBounds_sound (sc := S) (p := cLo) (q := 1024 * S) (K := 42)
    hc_lo_le (by exact Nat.mul_pos (by decide) S_pos) S_pos (by decide)).1
  have h2 := (expRatBounds_sound (sc := S) (p := cHi) (q := 1024 * S) (K := 42)
    hc_hi_le (by exact Nat.mul_pos (by decide) S_pos) S_pos (by decide)).2
  have hlo : (ec0Lo : ℝ) / (S : ℝ) ≤ Real.exp (c / 1024) := by
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    push_cast; rw [show (cLo : ℝ) / (1024 * (S : ℝ)) = ((cLo : ℝ) / (S : ℝ)) / 1024 by ring]
    linarith
  have hhi : Real.exp (c / 1024) ≤ (ec0Hi : ℝ) / (S : ℝ) := by
    refine (Real.exp_le_exp.mpr ?_).trans h2
    push_cast; rw [show (cHi : ℝ) / (1024 * (S : ℝ)) = ((cHi : ℝ) / (S : ℝ)) / 1024 by ring]
    linarith
  have hsq := sqPow2_sound S_pos 10 ec0Lo ec0Hi (x := Real.exp (c / 1024)) hlo hhi
  have hpow : (Real.exp (c / 1024)) ^ (2 ^ 10) = Real.exp c := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  rw [hpow] at hsq
  have hec1R : (0 : ℝ) < (ecRes.1 : ℝ) := by exact_mod_cast hec_pos
  have hec2_pos : 0 < ecRes.2 := lt_of_lt_of_le hec_pos (by
    have : (ecRes.1 : ℝ) / (S : ℝ) ≤ (ecRes.2 : ℝ) / (S : ℝ) := hsq.1.trans hsq.2
    have h1 : (ecRes.1 : ℝ) ≤ (ecRes.2 : ℝ) := by
      have := (div_le_div_iff₀ S_posR S_posR).mp this; nlinarith only [this, S_posR]
    exact_mod_cast h1)
  have hec2R : (0 : ℝ) < (ecRes.2 : ℝ) := by exact_mod_cast hec2_pos
  rw [Real.exp_neg, inv_eq_one_div]
  constructor
  · have hdiv := (nat_div_bounds (a := S * S) hec2_pos).1
    have hstep1 : (encLo : ℝ) / (S : ℝ) ≤ (S : ℝ) / (ecRes.2 : ℝ) := by
      rw [div_le_div_iff₀ S_posR hec2R]
      rw [le_div_iff₀ hec2R] at hdiv
      dsimp only [encLo]; push_cast at hdiv ⊢; linarith
    have hstep2 : (S : ℝ) / (ecRes.2 : ℝ) ≤ 1 / Real.exp c := by
      rw [show (S : ℝ) / (ecRes.2 : ℝ) = 1 / ((ecRes.2 : ℝ) / (S : ℝ)) by field_simp [S_posR.ne', hec2R.ne']]
      exact one_div_le_one_div_of_le (Real.exp_pos c) hsq.2
    exact hstep1.trans hstep2
  · have hdiv := (nat_div_bounds (a := S * S) hec_pos).2
    have hstep1 : 1 / Real.exp c ≤ (S : ℝ) / (ecRes.1 : ℝ) := by
      rw [show (S : ℝ) / (ecRes.1 : ℝ) = 1 / ((ecRes.1 : ℝ) / (S : ℝ)) by field_simp [S_posR.ne', hec1R.ne']]
      exact one_div_le_one_div_of_le (div_pos hec1R S_posR) hsq.1
    have hstep2 : (S : ℝ) / (ecRes.1 : ℝ) ≤ (encHi : ℝ) / (S : ℝ) := by
      rw [div_le_div_iff₀ hec1R S_posR]
      rw [div_le_iff₀ hec1R] at hdiv
      dsimp only [encHi]; push_cast at hdiv ⊢; linarith
    exact hstep1.trans hstep2

private def checkOne (lo hi : ℕ) : Bool :=
  let m := lo / S
  decide (m = hi / S) && decide (1000 ≤ m) &&
    (decide (m % 2 = 0) ||
      decide (501 * S ≤ (lo - m * S) * 1000) ||
      decide ((hi - m * S) * 1000 ≤ 499 * S))

private def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, lo, hi =>
    checkOne lo hi && checkRange n (mulLo S lo epRes.1) (mulHi S hi epRes.2)

private lemma checkOne_sound {lo hi : ℕ} {t : ℝ} (hchk : checkOne lo hi = true)
    (hlo : (lo : ℝ) / (S : ℝ) ≤ t) (hhi : t ≤ (hi : ℝ) / (S : ℝ)) :
    let n := ⌊t⌋₊
    Odd n →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3))| < 1 / (n : ℝ) ^ 5 →
    False := by
  simp only [checkOne, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨heq_m, hm1000⟩, hcase⟩ := hchk
  set m := lo / S
  have hlo_ge : (m : ℝ) ≤ (lo : ℝ) / (S : ℝ) := (nat_div_bounds (a := lo) S_pos).1
  have hhi_lt : (hi : ℝ) / (S : ℝ) < (m : ℝ) + 1 := by
    rw [div_lt_iff₀ S_posR]
    have h1 := Nat.div_add_mod hi S
    have h2 := Nat.mod_lt hi S_pos
    rw [← heq_m] at h1
    have : hi < (m + 1) * S := by nlinarith
    exact_mod_cast this
  have hfloor : ⌊t⌋₊ = m :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) (hlo_ge.trans hlo))).mpr ⟨hlo_ge.trans hlo, lt_of_le_of_lt hhi hhi_lt⟩
  intro n hodd hpin
  have hn_eq : n = m := hfloor
  rw [hn_eq] at hodd hpin
  rcases hcase with (heven | hfar_hi) | hfar_lo
  · obtain ⟨q, hq⟩ := hodd; omega
  · have hmR : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1000
    have hsub_ge : (m : ℝ) + 501 / 1000 ≤ t := by
      have h1 : m * S ≤ lo := Nat.div_mul_le_self lo S
      have hR : 501 * (S : ℝ) ≤ ((lo : ℝ) - (m : ℝ) * (S : ℝ)) * 1000 := by
        rw [← Nat.cast_mul, ← Nat.cast_sub h1]; exact_mod_cast hfar_hi
      have h2 : (m : ℝ) + 501 / 1000 ≤ (lo : ℝ) / (S : ℝ) := by
        rw [le_div_iff₀ S_posR]; linarith
      exact h2.trans hlo
    have hsmall1 : 5 / (24 * ((m : ℝ) + 1 / 2)) < 1 / 4000 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsmall2 : (0 : ℝ) ≤ 89 / (1152 * ((m : ℝ) + 1 / 2) ^ 3) := by positivity
    have hsmall3 : 1 / (m : ℝ) ^ 5 < 1 / 4000 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (1000 : ℝ) ^ 5 ≤ (m : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hmR 5
      nlinarith [show (4000 : ℝ) < (1000 : ℝ) ^ 5 by norm_num]
    have := (abs_lt.mp hpin).2; linarith
  · have hmR : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1000
    have hsub_le : t ≤ (m : ℝ) + 499 / 1000 := by
      have h1 : m * S ≤ hi := by rw [heq_m]; exact Nat.div_mul_le_self hi S
      have hR : ((hi : ℝ) - (m : ℝ) * (S : ℝ)) * 1000 ≤ 499 * (S : ℝ) := by
        rw [← Nat.cast_mul, ← Nat.cast_sub h1]; exact_mod_cast hfar_lo
      have h2 : (hi : ℝ) / (S : ℝ) ≤ (m : ℝ) + 499 / 1000 := by
        rw [div_le_iff₀ S_posR]; linarith
      exact hhi.trans h2
    have hsmall1 : (0 : ℝ) ≤ 5 / (24 * ((m : ℝ) + 1 / 2)) := by positivity
    have hsmall2 : 89 / (1152 * ((m : ℝ) + 1 / 2) ^ 3) < 1 / 4000 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (1000 : ℝ) ^ 3 ≤ ((m : ℝ) + 1 / 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      nlinarith [show (89 * 4000 : ℝ) < 1152 * (1000 : ℝ) ^ 3 by norm_num]
    have hsmall3 : 1 / (m : ℝ) ^ 5 < 1 / 4000 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (1000 : ℝ) ^ 5 ≤ (m : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hmR 5
      nlinarith [show (4000 : ℝ) < (1000 : ℝ) ^ 5 by norm_num]
    have := (abs_lt.mp hpin).1; linarith

private lemma checkRange_sound :
    ∀ (n lo hi : ℕ) (t0 : ℝ), 0 ≤ t0 →
      checkRange n lo hi = true →
      (lo : ℝ) / (S : ℝ) ≤ t0 → t0 ≤ (hi : ℝ) / (S : ℝ) →
      ∀ j : ℕ, j < n →
        let t := t0 * (Real.exp Real.pi) ^ j
        let m := ⌊t⌋₊
        Odd m →
        |t - ((m : ℝ) + 1 / 2 + 5 / (24 * ((m : ℝ) + 1 / 2)) -
          89 / (1152 * ((m : ℝ) + 1 / 2) ^ 3))| < 1 / (m : ℝ) ^ 5 →
        False
  | 0, _, _, _, _, _, _, _, j, hj => by omega
  | n + 1, lo, hi, t0, ht0, hchk, hlo, hhi, j, hj => by
    simp only [checkRange, Bool.and_eq_true] at hchk
    obtain ⟨h1, hrest⟩ := hchk
    cases j with
    | zero =>
      simp only [pow_zero, mul_one]
      exact checkOne_sound h1 hlo hhi
    | succ j =>
      obtain ⟨hepl, heph⟩ := exp_pi_bounds
      have hlo' : (mulLo S lo epRes.1 : ℝ) / (S : ℝ) ≤ t0 * Real.exp Real.pi :=
        mulLo_le S_pos hlo hepl
      have hhi' : t0 * Real.exp Real.pi ≤ (mulHi S hi epRes.2 : ℝ) / (S : ℝ) :=
        le_mulHi S_pos ht0 hhi heph
      have hih := checkRange_sound n _ _ (t0 * Real.exp Real.pi) (mul_nonneg ht0 (Real.exp_pos _).le)
        hrest hlo' hhi' j (by omega)
      have hpow : t0 * (Real.exp Real.pi) ^ (j + 1) = (t0 * Real.exp Real.pi) * (Real.exp Real.pi) ^ j := by
        rw [pow_succ']; ring
      simpa only [hpow] using hih

private def p19 : ℕ × ℕ := powNat S epRes.1 epRes.2 19
private def t57Lo_c : ℕ := mulLo S (mulLo S (mulLo S encLo p19.1) p19.1) p19.1
private def t57Hi_c : ℕ := mulHi S (mulHi S (mulHi S encHi p19.2) p19.2) p19.2
private def t76Lo_c : ℕ := mulLo S t57Lo_c p19.1
private def t76Hi_c : ℕ := mulHi S t57Hi_c p19.2
private def t95Lo_c : ℕ := mulLo S t76Lo_c p19.1
private def t95Hi_c : ℕ := mulHi S t76Hi_c p19.2

end ArctanH2Cert

theorem OMA.solution :
    OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R2_H2_R1.H2 := by
  intro k hk57 hk113 t n hodd hpin
  let d : ℝ → ℝ := fun x => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  obtain ⟨hepl, heph⟩ := ArctanH2Cert.exp_pi_bounds
  obtain ⟨hecl, hech⟩ := ArctanH2Cert.exp_neg_c_bounds
  have hp19 := ArctanH2Cert.powNat_sound ArctanH2Cert.S_pos (Real.exp_pos Real.pi).le hepl heph 19
  have h19_pos : 0 ≤ (Real.exp Real.pi) ^ 19 := pow_nonneg (Real.exp_pos Real.pi).le 19
  let t19 := Real.exp (-c) * (Real.exp Real.pi) ^ 19
  let t38 := t19 * (Real.exp Real.pi) ^ 19
  let t57 := t38 * (Real.exp Real.pi) ^ 19
  let t76 := t57 * (Real.exp Real.pi) ^ 19
  let t95 := t76 * (Real.exp Real.pi) ^ 19
  have ht19_lo : (ArctanH2Cert.mulLo ArctanH2Cert.S ArctanH2Cert.encLo ArctanH2Cert.p19.1 : ℝ) / (ArctanH2Cert.S : ℝ) ≤ t19 :=
    ArctanH2Cert.mulLo_le ArctanH2Cert.S_pos hecl hp19.1
  have ht19_hi : t19 ≤ (ArctanH2Cert.mulHi ArctanH2Cert.S ArctanH2Cert.encHi ArctanH2Cert.p19.2 : ℝ) / (ArctanH2Cert.S : ℝ) :=
    ArctanH2Cert.le_mulHi ArctanH2Cert.S_pos (Real.exp_pos _).le hech hp19.2
  have ht38_lo : (ArctanH2Cert.mulLo ArctanH2Cert.S (ArctanH2Cert.mulLo ArctanH2Cert.S ArctanH2Cert.encLo ArctanH2Cert.p19.1) ArctanH2Cert.p19.1 : ℝ) / (ArctanH2Cert.S : ℝ) ≤ t38 :=
    ArctanH2Cert.mulLo_le ArctanH2Cert.S_pos ht19_lo hp19.1
  have ht38_hi : t38 ≤ (ArctanH2Cert.mulHi ArctanH2Cert.S (ArctanH2Cert.mulHi ArctanH2Cert.S ArctanH2Cert.encHi ArctanH2Cert.p19.2) ArctanH2Cert.p19.2 : ℝ) / (ArctanH2Cert.S : ℝ) :=
    ArctanH2Cert.le_mulHi ArctanH2Cert.S_pos (mul_nonneg (Real.exp_pos _).le h19_pos) ht19_hi hp19.2
  have ht57_lo : (ArctanH2Cert.t57Lo_c : ℝ) / (ArctanH2Cert.S : ℝ) ≤ t57 :=
    ArctanH2Cert.mulLo_le ArctanH2Cert.S_pos ht38_lo hp19.1
  have ht57_hi : t57 ≤ (ArctanH2Cert.t57Hi_c : ℝ) / (ArctanH2Cert.S : ℝ) :=
    ArctanH2Cert.le_mulHi ArctanH2Cert.S_pos (mul_nonneg (mul_nonneg (Real.exp_pos _).le h19_pos) h19_pos) ht38_hi hp19.2
  have ht76_lo : (ArctanH2Cert.t76Lo_c : ℝ) / (ArctanH2Cert.S : ℝ) ≤ t76 :=
    ArctanH2Cert.mulLo_le ArctanH2Cert.S_pos ht57_lo hp19.1
  have ht76_hi : t76 ≤ (ArctanH2Cert.t76Hi_c : ℝ) / (ArctanH2Cert.S : ℝ) :=
    ArctanH2Cert.le_mulHi ArctanH2Cert.S_pos (by positivity) ht57_hi hp19.2
  have ht95_lo : (ArctanH2Cert.t95Lo_c : ℝ) / (ArctanH2Cert.S : ℝ) ≤ t95 :=
    ArctanH2Cert.mulLo_le ArctanH2Cert.S_pos ht76_lo hp19.1
  have ht95_hi : t95 ≤ (ArctanH2Cert.t95Hi_c : ℝ) / (ArctanH2Cert.S : ℝ) :=
    ArctanH2Cert.le_mulHi ArctanH2Cert.S_pos (by positivity) ht76_hi hp19.2
  have ht57_eq : t57 = Real.exp (-c) * (Real.exp Real.pi) ^ 57 := by
    dsimp only [t57, t38, t19]
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  have ht76_eq : t76 = Real.exp (-c) * (Real.exp Real.pi) ^ 76 := by
    dsimp only [t76]; rw [ht57_eq, mul_assoc, ← pow_add]
  have ht95_eq : t95 = Real.exp (-c) * (Real.exp Real.pi) ^ 95 := by
    dsimp only [t95]; rw [ht76_eq, mul_assoc, ← pow_add]
  have hmk_eq (m : ℕ) (hm1 : m ≤ k) :
      t = (Real.exp (-c) * (Real.exp Real.pi) ^ m) * (Real.exp Real.pi) ^ (k - m) := by
    dsimp only [t]
    rw [mul_assoc, ← pow_add, show m + (k - m) = k by omega, ← Real.exp_nat_mul, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  by_cases hk76 : k < 76
  · have hchk : ArctanH2Cert.checkRange 19 ArctanH2Cert.t57Lo_c ArctanH2Cert.t57Hi_c = true := by decide +kernel
    have hres := ArctanH2Cert.checkRange_sound 19 ArctanH2Cert.t57Lo_c ArctanH2Cert.t57Hi_c
      t57 (by positivity) hchk ht57_lo ht57_hi (k - 57) (by omega)
    dsimp only at hres
    rw [ht57_eq, ← hmk_eq 57 hk57] at hres
    exact hres hodd hpin
  · by_cases hk95 : k < 95
    · have hchk : ArctanH2Cert.checkRange 19 ArctanH2Cert.t76Lo_c ArctanH2Cert.t76Hi_c = true := by decide +kernel
      have hres := ArctanH2Cert.checkRange_sound 19 ArctanH2Cert.t76Lo_c ArctanH2Cert.t76Hi_c
        t76 (by positivity) hchk ht76_lo ht76_hi (k - 76) (by omega)
      dsimp only at hres
      rw [ht76_eq, ← hmk_eq 76 (by omega)] at hres
      exact hres hodd hpin
    · have hchk : ArctanH2Cert.checkRange 19 ArctanH2Cert.t95Lo_c ArctanH2Cert.t95Hi_c = true := by decide +kernel
      have hres := ArctanH2Cert.checkRange_sound 19 ArctanH2Cert.t95Lo_c ArctanH2Cert.t95Hi_c
        t95 (by positivity) hchk ht95_lo ht95_hi (k - 95) (by omega)
      dsimp only at hres
      rw [ht95_eq, ← hmk_eq 95 (by omega)] at hres
      exact hres hodd hpin
