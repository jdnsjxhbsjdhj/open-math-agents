import OMAReductions.R_OeisA238902_conjecture_2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/82cd023dd9d0b37adfc81255dae6c84998e1e179/proofs/OeisA238902.conjecture_2.R1.H1.lean
-- Credit: @Dolcruz
-- Credit: @rpwr021

/-!
A complete kernel certificate for 5001 <= n <= 6000 in A238902, conjecture (ii).

For every input n in the target interval, a packed witness gives a positive
k <= (n+1)/2 and a triangular root t. A shared table certifies pi(k*n) and
pi(pi(k*n)) using six windows of a bitmask sieve. All 1682 required prime counts
and all 1000 witnesses are checked by the ordinary Lean kernel with decide +kernel.
The unbounded conjecture is not asserted here.

Credit: @Dolcruz and @rpwr021

The certificate architecture and generic proofs come from the merged source above.

Attribution. The sieve (`multMask`, `stepW`, `sieveW`, ...), the SWAR population count
(`dsum`, `swar`, `pc`, ...) and the certified-table checker (`Good`, `chk`, ...) are adapted
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the license notice are written as single quotes because this
repository forbids the double-quote character.) The generic implementation is
adapted from the accepted proofs/oeis-a262999.lean and the complete windowed
A262446 certificate submitted by @Dolcruz in pending PR80358:
https://github.com/lefttosolve2/open-math-agents/pull/80358
(file proofs/OeisA262446.conjecture_1.R1.H1.lean).
This adaptation uses arbitrary sorted prime-count queries encoded in a 23-bit
table, six sieve windows, and 1000 independently generated nested-count witnesses
for 5001 through 6000. The input data are untrusted until the kernel verifies the
complete certificate.
-/

namespace A238902Certificate5001_6000
/-! ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/-! ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- `(q ^ L - 1) / (q - 1) = 1 + q + ... + q ^ (L - 1)`. -/
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit fields,
in closed form. -/
def evenMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

theorem evenMask_succ (w L : ℕ) :
    evenMask w (L + 1) = 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [evenMask, evenMask, geo_succ hq]
    ring
  · simp [evenMask]

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask_succ, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

theorem dsum_swar' {w w2 L L2 : ℕ} (hw : 0 < w) (hw2 : w2 = 2 * w) (hL2 : L2 = 2 * L)
    (x : ℕ) : dsum w2 L (swar w L x) = dsum w L2 x := by
  rw [hw2, hL2, dsum_swar hw]

/-- Population count of the low `32768` bits, by fifteen SWAR steps. -/
def pc (x : ℕ) : ℕ :=
  swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8 (swar 1024 16 (swar 512 32
    (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512 (swar 16 1024 (swar 8 2048
      (swar 4 4096 (swar 2 8192 (swar 1 16384 x)))))))))))))) % 2 ^ 32768

theorem pc_eq_dsum (x : ℕ) : pc x = dsum 1 32768 x := by
  have h : pc x = dsum 32768 1 (swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8
      (swar 1024 16 (swar 512 32 (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512
        (swar 16 1024 (swar 8 2048 (swar 4 4096 (swar 2 8192 (swar 1 16384 x))))))))))))))) := by
    rw [pc, dsum, dsum, add_zero]
  rw [h, dsum_swar' (w := 16384) (w2 := 32768) (L := 1) (L2 := 2) (by norm_num) rfl rfl,
    dsum_swar' (w := 8192) (w2 := 16384) (L := 2) (L2 := 4) (by norm_num) rfl rfl,
    dsum_swar' (w := 4096) (w2 := 8192) (L := 4) (L2 := 8) (by norm_num) rfl rfl,
    dsum_swar' (w := 2048) (w2 := 4096) (L := 8) (L2 := 16) (by norm_num) rfl rfl,
    dsum_swar' (w := 1024) (w2 := 2048) (L := 16) (L2 := 32) (by norm_num) rfl rfl,
    dsum_swar' (w := 512) (w2 := 1024) (L := 32) (L2 := 64) (by norm_num) rfl rfl,
    dsum_swar' (w := 256) (w2 := 512) (L := 64) (L2 := 128) (by norm_num) rfl rfl,
    dsum_swar' (w := 128) (w2 := 256) (L := 128) (L2 := 256) (by norm_num) rfl rfl,
    dsum_swar' (w := 64) (w2 := 128) (L := 256) (L2 := 512) (by norm_num) rfl rfl,
    dsum_swar' (w := 32) (w2 := 64) (L := 512) (L2 := 1024) (by norm_num) rfl rfl,
    dsum_swar' (w := 16) (w2 := 32) (L := 1024) (L2 := 2048) (by norm_num) rfl rfl,
    dsum_swar' (w := 8) (w2 := 16) (L := 2048) (L2 := 4096) (by norm_num) rfl rfl,
    dsum_swar' (w := 4) (w2 := 8) (L := 4096) (L2 := 8192) (by norm_num) rfl rfl,
    dsum_swar' (w := 2) (w2 := 4) (L := 8192) (L2 := 16384) (by norm_num) rfl rfl,
    dsum_swar' (w := 1) (w2 := 2) (L := 16384) (L2 := 32768) (by norm_num) rfl rfl]

theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`, for `len ≤ 32768`. -/
def segCount (B a len : ℕ) : ℕ := pc ((B >>> a) % 2 ^ len)

theorem segCount_eq {len : ℕ} (B a : ℕ) (hlen : len ≤ 32768) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, pc_eq_dsum, dsum_one_eq_count, ← count_lt_and _ hlen]
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

/-! ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-- The list `L` records the number of primes below `f (j + i)` at its index `i`. -/
def Good (f : ℕ → ℕ) (j : ℕ) (L : List ℕ) : Prop :=
  ∀ i < L.length, Nat.count Nat.Prime (f (j + i)) = L.getD i 0

theorem Good.append {f : ℕ → ℕ} {j j' : ℕ} {L1 L2 : List ℕ} (h1 : Good f j L1)
    (h2 : Good f j' L2) (hj : j + L1.length = j') : Good f j (L1 ++ L2) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i < L1.length
  · rw [List.getD_append _ _ _ _ hlt]
    exact h1 i hlt
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have h := h2 (i - L1.length) (by omega)
    rwa [show j' + (i - L1.length) = j + i by omega] at h

theorem Good.count_eq {f : ℕ → ℕ} {j : ℕ} {L : List ℕ} (h : Good f j L) {i c : ℕ}
    (hi : i < L.length) (hc : L.getD i 0 = c) : Nat.count Nat.Prime (f (j + i)) = c :=
  (h i hi).trans hc

/-- Checker for claimed prime counts along `f j, f (j + 1), ...`, starting from the count `c`
below `f j`, using the bitmask `B` of the primes in the window `[lo, lo + S)`. -/
def chk (f : ℕ → ℕ) (B lo S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | j, c, v :: l =>
      (lo ≤ f j && f j ≤ f (j + 1) && f (j + 1) - f j ≤ 32768 && f (j + 1) ≤ lo + S &&
        v == c + segCount B (f j - lo) (f (j + 1) - f j)) && chk f B lo S (j + 1) v l

theorem chk_sound (f : ℕ → ℕ) (B lo S : ℕ)
    (hB : ∀ i < S, B.testBit i = true ↔ (lo + i).Prime) (l : List ℕ) :
    ∀ j c : ℕ, chk f B lo S j c l = true → Nat.count Nat.Prime (f j) = c →
      Good f (j + 1) l := by
  induction l with
  | nil => intro j c _ _ i hi; simp at hi
  | cons v l ih =>
    intro j c hchk hc
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hlo, hmono⟩, hgap⟩, hS⟩, hv⟩, hrest⟩ := hchk
    have hcount : Nat.count Nat.Prime (f (j + 1)) = v := by
      have hsplit : f (j + 1) = f j + (f (j + 1) - f j) := by omega
      rw [hsplit, Nat.count_add, hc, hv, segCount_eq _ _ hgap]
      congr 1
      apply count_congr_lt
      intro i hi
      rw [hB _ (by omega), show lo + (f j - lo + i) = f j + i by omega]
    have hgood := ih (j + 1) v hrest hcount
    intro i hi
    rcases i with _ | i
    · simpa using hcount
    · have h := hgood i (by simpa using hi)
      rw [List.getD_cons_succ, ← h, show j + 1 + (i + 1) = j + 1 + 1 + i by omega]

/-! ## The sieving primes: the primes below `2500` -/

/-- The prime bitmask of `[0, 2500)`, sieved by `2, ..., 49`. -/
def smallSieve : ℕ := sieveW 0 2500 (List.range' 2 48)

theorem testBit_smallSieve {i : ℕ} (hi : i < 2500) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 48, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 2500 → p ∈ List.range' 2 48 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 48, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 2500) _ hall h2, zero_add]


/-- The primes below `2500`. -/
def ds : List ℕ := (List.range 2500).filter (fun p => smallSieve.testBit p)

theorem ds_eq : ds = (List.range 2500).filter (fun p => smallSieve.testBit p) := rfl

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 2500 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `2500 ^ 2`. -/
def NMax : ℕ := 2500 * 2500

theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]


def packedPoints : ℕ := 0x2bf720d78000ae00015a0002b0000558000aa0001520002a0000538000a600014a000290000518000a20001420002800004feb019ed6033bac0673580cdeb019ad60333ac0663580cbeb0196d6032bac0653580c9eb0192d60323ac0643580c7eb018ed6031bac0633580c5eb018ad60313ac0623580c3eb0186d6030bac0613580c1eb018324eb0449d60493ac0925e810001000001fd7bc3f2f787d5ef0f8bde1ed7bc3d2f78795ef0f0bde1dd7bc3b2f78755ef0e8bde1cd7bc392f78715ef0e0bde1c00413780826e0104da0209b00413580826a0104d20209a3758b3eeb166e842cbd08593a10b1f42162e842c3d085840003000005f059ebc0b3d74167ae02cf5b059eb40b3d64167ac818f58031eaf4f7d5a9efaad3df54a7bea74f7d4a9efa8d3df50a7be9f4f7d3e904a752094e9cea9b39d532aa32654e14bad96955b2d27143a4628747c50e8dcdc9179b9228000440000860001080002080004000007f1f14fa3e29ec7c53d8eae797fa4f2f8e9decd83bd88a762028e84051d078739d30271a604df4c09b698135f9146bf19cd49d69a2b9b339408672784ce4c49962a732c37e6582f8cb049993a6d3174da60e9b4bebba97d6f92eece65c5354b8a2716d6122cac2458f98cadf31953e632a7c1a54f7cca8322948645285a3450b4049ea2a937f6d26febe4c918c9674312ce7124f80249ef6493dd3127b83245582482a248c54491338921cb30424e04849ae9093512087e0410e24800000ff51a1fea0a3fd3ec7fa5e8ff4a91fe8e23fd15c7fa1b0faaad1f55423ea9b47d5148faa061ec1be3d83647b0608f60a11ec1223d8140788c48f114d1e228a3c4394788688f10961d69f238d3e471a6a8e34d21c68d438d0c471a050de8df1bd17837a2d46f4508de83e1bd04237a0746f4008de77e1b4fe2369f486d3da8d5ee91abd9034575468ae50d15bd1a2b7634564068ac78d158119a8aa323840624718c48df18116030226c5e2020bc3f11787ba2e11605c21a8b83f31707b62d01e05a0248b402e1680142cffd459fe28b3f9d167ee82cfdbc59fa68b3ef9167de22cfba459f6a8b3ec1167d202cf9f859f318b3e5f167cae2cf94459f1a8b3e29167c062cf724580e88b01c71602a42b14045627f0ac4bf1589542b11d0562370ac45f1588822b0fe4561f38ac3de1517d22a2efc545be8a8b551516922a2d1c545718a8acc149b54293654526b68a4d4d149a982934f45267a0a4cf11499a6293344526488a4c8f1498f62931d45262b09d79e13af2a275cbc4eb9089d71c13ae0e275c144eb7f099d6112bcc225793c4af21895e1112537e24a66c494bb89295012528224a4904948c89290812520a24a4044794c88f28a11e4f223c9444792108f22f11e44a23c8644790708f1f111e3d023c74c478e688f1a511e2fe23c5b4478ad88bc2d11781222f00445de808bbc411773222ede4440fc8881e91103a6212634424c008497d1092e2212594424b08849551092622124ac4249488491f10922c21240440a2f88143510285420508440a0e07de230fbc361f78243eefd87afc30f5f7a1ebe843bf3c877e5b0e95241d2a203a52d074a410e947a1d28e43a51b874a350e332a1c6634372e006e5bf0dcb661b9634372c086e57e0dcad41b959c35b1486b6210d6c2e1ad7bc344e30689c50d13461a2658344c10689710d12621a24a43448e0688e40d11c21a231c3445e8688990d112a19681c32cfe0659fb0cb3ee19677432cd18659970c5b8218b6c8316d1862d770c5aea1844fc3005086009a0c01161801f43003986006d0bad8a175afc2eb5d85d6ad0b580216afac2d5f485abc10b577e1606e42c0d68581a10b02ee1552ec294bc0503b70a076a140ec8281d08503a00a0702140e00281bd8503620a068813717426e2784dc4909b88213707c26e0904dc0f09b81212d59425aac84b551096a7c129064247fb848fc5091f82123e44247c5848da5091b4411a580234a884692d0880b211015c220248440410880541100982201284402308802e11004421ffd843ff5087fe210ffc020ed1841d960800780fece41fd8683d64d07ac7e0f58ec1e10703b843076fb20edf401dbe08397fe072fe20e5f3c1cbe40397b1072f400e5e7c1cbc2039776072ee20e5d5c1cba683974c072e840e15e41ba7c0374f506e9c60dd3741ba6c8374d106aba20d57281aae08355c006ab560d567c1aacd8355990672600cd04c19a058334010667dc0ccfa019845831511062a160c540018a7482f81805f02e0be05417c0082f7f505efe60bdfc417bed82f7d305ef9c0bdf3417bda82f7a905ef0a0bde1017bb202f76105eebe0bdcf417b9d02f71905ee2a0bdbd417b7802e84d05bf160b6ca416d8e82db0805ad200b39781672c82bd7d057ac40af58415eaf82bd41057a400af45415e8202bcff0579ca0af37815e6302bcbd0579600af27015e4682bc7b0578d40af168151e182a0a305411c0a822c150410293a3050f720a1e84143ce828781050f000a1d94143b082875f050eb20a1d24143a082873e050e5a09b9ec1373a826e6d04dcc009b96413727026e4504a21c0944241253e824a77048660090c7811daf023b5304711208e1ec11c3982386d0470c008adf0115bc021fe8043fb2087f3410fd9021f97043ef8087d8410fa3021f31043e56087c6410f88021f01043df2087bd410f74821ee0043db4087b4410f5f820ea8041232082444104828209020411f20823ac104708208d40411a20823241045e8208b70411620822741044c82070c040e1407ff3c0fc4f81f20d03e40607c8080f8e781f1cb03e38a07aa5c0f54481ea7603d4e6076a8c0ed4701da8d03b4f20769dc0ed3201da6103b4960768d40ed0f81d5df039e18073c100e42001c2d90385ae070b540e16001c2bf038552070a680e14901c1860382fa06cff00d64c81ac8903590a06b1d00d63881a02903404a0680900cb49819691032d1a065a000cb3e81967b032cda0659a40cb2d019657032caa06591c0cb2281964103266a0633880c6700186960304be0609400c12681809303012205e81c0ba000170b902e16205c2840b85001709102e11e05c2040b83f01707102e0da05c1840b82e01705102e09605c1040b81d016e1302dc2205b8340b70581686802bd24057a0c0af3a015e6502bcac05791c0af1c015e2902b96e055a100a876814b3c02965a052c780a587814b000295f2052bd80a57a814af10295c4052b840a569814ad1029588052b040a55a814ab102954c052a840a54b814a91029510052a040a53c814a6a0294b60529300a29c014531027f5604fea809fd3813fa5027f4004fe7c09fce013a5202749c04e93009d238138c102716204e2a409c5081389a02712204e22c09c3e01386d0270bc04e13c09c2001383102705204d3b809a758134e80269cc04d37409793812f23025e4404bc780978e012f1902519604a2f409457811f4a023e86047d0408f9e0119c702338c04671408ce00119be0233780466bc08a9681152b022a4204547808a8a811511022a1204541408a820115020229fa0453dc08a78810fb2021f5e04291c08523010a450214880419140831e810639020c600418b408311810621020c2c041854083048105fd020bf80417c4082f78105e5020b0004018407da480f68901ed1003d72407ae280f5be01eb7203d6cc07ad680f5a801eb4203d67407aca80f59201eb1203d61c07abe80f57c01eae203d59807ab280f55b01eab203d54007aa680f17b01e2f403c5dc0765c00ecb601d96003b2bc073e280e7c401cf82039ef8073dd80e7b901cf6c039ecc073d780e7a701cf4a039e8c073cf80e79e01cf36039e60073cb80e79501cf240398680730a80e60f01cc160398100730080e5f901cbee0397b8072f680e5e301cbb2039760072e780e5cd01cb8a039708072dd80e5b701cb620396b0072d380e5a101cb3a039658072c980e58b01cb12039600072bf80e57501cad60395a8072b080e55f01caae039550072a680e32001c63e038c5406f4b00de8f01bd1c037a3406f4580de8a01bd10037a1c06d2800da4d01b49003691406d2000d96d01b2c403655c06ca600d94101b2760356c806ad800d5ae01ab520356a006ad000d59f01ab3a03566806acc00cce20199c00333640666b80ccd60199aa03334c0655980caa901953e032a700654a80ca93019516032a280654080ca780194ee032254061f780c3ec0187d602ffcc05ff900bfee017fd202ff9405ff200bd5b017aa402f52405ea000bd37017a5c02f49405e8e00bd13017a1402f40405e7c00bcef0179cc02f37405e6a00bbc901779002ef1405de200bbc201778002eefc05ddf00bbbd01777802eeec05ddd00bbb401776602de9405bd180b7a0016f3c02de7405bcc80b79601668602cd08059a000af49015e8202bce40579880af29015e4202bc640578880af07015e0c02bc140578200af03015e0402bc040578000aefe01561602ac240536a00a6d3014da4029b40051aa00a3530146a4028bc40517480a2e10145b2028b580516880a2cf014592028b200516080a2ba014572028acc05158809f9301373e026e7804dcc009b96012fac025f5004b9b809730012e52025c8804b8d8097140127ec024fd4049f90093f10127e00241000481e808cc501198602330804660008cbd0119720232d80465a008bd501179e022f24045e1808bbd011776022edc045da008bb101175a022eac045d3008ba501173e022e64045cc00891b0112340224640448b8089140112240216a0041218082420104820209000409b8081310102560204940408f80811901022602043404083807eef00fdda01ee8003dcf807b9d00f0c001e17c03c2d0077ef00efd201df8c03bee8077d700efa201df2c03a7180718700dd1201ba1c03742006e8200d98c01b3040365e006cb700d96401b2b403654006ca300d6ba01ad6c035ad00684400d08401a1040329f80653e00ca76018c300318380630200c5fa018be0031798062ee00c5d2018b900316f80624100c47e0188f402f84005f0600be08017c0c02f80805f0000bdfe01712802e24005b6900b6ca016d8402dae805b5900b6aa016d4402da6805b4900b68a016d0402d9e805b3900b66a016cc402d96805b2900b64a016c8402d8e805b1900b62a016c4402d86805b0900b60a016c0402d7e805af900b5ea016bc402d76805ae900b5ca016b8402d6e805ad900b5aa0165ec02cbc80568f00ad1c01504c02a0900529d00a532014a540294880528d00a512014a140294080527d00a4f20149d40293880526d00a4d2014994028c300518500a304014600028bf80517e00a2fa0145f0028bd804eb3009d64013ac002610804c1f00983a013070024b880496f0092dc011b94023720046e10089060112080224080447f0088fc0111f40223d8044790088ee0111d40223a004472008768010ec4021d70043ab008750010e94021d100439f008738010e64021cb004393008720010e340211380422600844a00feb401fd5003fa7007f4a00fe8401fce803f9b007f3400fe6001fcb003f95007f2800fe4801ea1803d42007a8200f50001de1003bbf00777800eee401ddb003bb300776000eeb401dd5003b3900766e00ecd801d9a803b3400766000ecb801c9180392200724200e48001c8f0036bb006d7400d27401a4d80349a00693000ca340194500328800650e00ca100194100328100650000c9fc0193f00327d0064f800c28c018508030a000613c00c2740184d80309a00613200c25801752802ea400595800b2a401654002ca600594a00b28c01651002ca100553800aa6c0154c80298700530a00a60c014c080297f0052fa00a5ec014bc8029770052ea00a5cc014b880296f0052da00a5ac014b48029670052ca00a58c014b080295f00517a00a2f00136a8026d4004da4009b44013680026cf004d9c0094600128a80251400471e008e38011c680238b004710008e18011c28023840043e20087c0010f70021eb0043d400811c010228020430040840081040101f80203c0040760080e80101c00203700406c0080d40101a001ea1003d40007a7c00f4f001e9c003d36007a6000f4b001d38003a6e006dcc00db8801b700036de006db800db6801b6c00344200688000d0f801a1e00343a00686c00d0c801a1800314e00629800c528018a300314400628400c5000189f00313c005d0400ba000173f002e7c005cf400b9d80173a002e72005ce000b9b801736002e6a005cd000b768016ec002dd6005ba800b748016e8002dce005b9800b728016e4002dc6005b8800b708016e0002dbe005b7800b6e8016dc002c1e00583800b0600160a00297a0052f000a5d8014ba0029720052e0009bd0013790026f0004ddc009bb0013750026e6004dc8009b88013700026de004db80091b80123600246a0048d0009198012320022160044280088480110800220e004418007f7800fee001fda003fb0007f5800eda001db2003b600076b800ed6001bb6003768006ec800dd7001bac0033c000677800cee0019da0033b0005f0800be00017be002f7800576800aec0015d6002ba800574800a3000145e0028b400516000a2b0014540028a400514000a2700144c00289400512000a23001444002524004a400094700128c002514004a20007c9000f90001f1c003e30007c5000f88001bec0037d0006f9000df00014440028800050f000a1c00143400286000305000608000c0c00181000000

def f (i : ℕ) : ℕ := (packedPoints >>> (23 * i)) % 8388608

theorem hc0 : Nat.count Nat.Prime (f 0) = 0 := by decide +kernel

theorem base0 : Good f 0 [0] := by
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  simpa using hc0

set_option maxRecDepth 20000 in
def L0 : List ℕ := [136,136,136,136,210,210,210,210,210,210,276,276,276,276,300,300,300,300,300,300,351,351,351,351,351,351,378,378,378,378,378,378,378,378,378,378,378,378,378,378,406,406,406,406,406,435,435,435,435,465,465,465,465,465,496,496,496,496,496,528,528,528,528,528,561,561,561,561,561,595,595,595,595,595,595,630,630,630,630,630,630,666,666,666,666,666,666,666,666,666,666,666,666,703,703,703,703,703,703,741,741,741,741,769,769,769,769,769,769,770,770,770,770,771,771,771,771,771,771,772,772,780,780,780,780,780,780,780,780,780,780,780,780,780,820,820,820,820,820,820,820,820,820,861,861,861,861,861,861,861,861,903,903,903,903,903,903,903,946,946,990,990,990,990,990,990,990,990,1035,1035,1035,1035,1035,1035,1035,1035,1035,1035,1035,1035,1035,1035,1081,1081,1081,1081,1081,1128,1128,1128,1128,1128,1128,1128,1128,1176,1176,1176,1225,1225,1225,1225,1225,1225,1225,1275,1275,1291,1291,1291,1291,1292,1292,1293,1293,1293,1294,1294,1294,1295,1295,1295,1295,1295,1295,1295,1296,1296,1326,1326,1326,1378,1378,1378,1378,1378,1378,1378,1378,1431,1431,1485,1485,1485,1485,1485,1485,1485,1485,1485,1540,1540,1540,1540,1540,1540,1540,1540,1540,1540,1540,1540,1596,1596,1596,1596,1653,1653,1711,1711,1711,1711,1711,1770,1770,1770,1770,1770,1770,1770,1783,1783,1784,1784,1784,1785,1786,1786,1786,1830,1830,1830,1830,1891,1891,1891,1891,1891,1891,1891,1891,1891,1891,1891,1891,1891,1953,1953,1953,1987,1988,1988,1989,1989,1989,1989,1989,1989,1990,1991,1991,1992,1992,2016,2016,2016,2016,2016,2016,2016,2016,2016,2016,2016,2016,2080,2080,2080,2145,2145,2145,2211,2211,2211,2211,2278,2278,2278,2346,2346,2346,2346,2346,2346,2346,2346,2346,2371,2371,2371,2372,2373,2373,2373,2373,2374,2374,2374,2374,2375,2376,2376,2415,2415,2485,2485,2556,2556,2593,2593,2593,2593,2593,2594,2594,2595,2595,2595,2596,2597,2598,2598,2598,2599,2599,2599,2600,2601,2601,2602,2603,2603,2603,2603,2603,2604,2604,2604,2606,2606,2606,2606,2606,2606,2606,2607,2628,2628,2701,2701,2701,2701,2701,2701,2701,2775,2775,2775,2792,2792,2792,2793,2793,2793,2794,2795,2796,2796,2850,2850,2850,2926,2926,2926,3003,3003,3003,3037,3037,3038,3039,3040,3040,3040,3040,3081,3081,3081,3081,3160,3240,3307,3308,3309,3309,3310,3310,3311,3321,3321,3321,3403,3403,3403,3486,3486,3541,3541,3542,3542,3544,3544,3544,3545,3546,3570,3570,3570,3570,3655,3741,3741,3741,3741,3741,3741,3797,3797,3797,3798,3798,3799,3799,3800,3800,3800,3800,3801,3801,3801,3801,3801,3828,3828,3828,3828,3828,3828,3828,3828,3916,3916,4005,4005,4005,4005,4005,4074,4075,4075,4076,4077,4078,4095,4095,4186,4186,4186,4186,4278,4357,4357,4358,4358,4359,4360,4360,4360,4360,4361,4362,4362,4362,4362,4371,4371,4371,4465,4465,4465,4465,4560,4560,4656,4656,4656,4656,4656,4656,4656,4656,4656,4657,4658,4658,4659,4660,4661,4661,4662,4753,4753,4753,4851,4851,4851,4851,4851,4851,4851,4950,4950,4950,4950,4950,4950,4950,4950,4950,4950,4950,4950,4950,4950,4973,4974,4975,4975,4976,4977,4977,4978,4980,4981,4981,4982,4982,4983,4984,4985,5050,5050,5050,5050,5050,5050,5151,5151,5151,5253,5303,5303,5304,5304,5304,5305,5306,5306,5307,5308,5308,5356,5356,5356,5356,5356,5356,5356,5565,5565,5565,5565,5565,5565,5565,5565,5565,5565,5641,5641,5643,5645,5646,5646,5671,5671,5671,5671,5671,5778,5778,5778,5778,5778,5778,5778,5778,5886,5886,5886,5939,5939,5939,5940,5940,5941,5941,5942,5943,5943,5944,5944,5945,5946,5946,5946,5948,5948,5948,5948,5948,5948,5948,5948,5948,5949,5949,5949,5949,5949,5949,5949,5949,5949,5950,5950,5951,5952,5995,5995,5995,5995,5995,5995,5995,5995,5995,5995,5995,5995,5995,5995,5995,5995,5995,5995,5995,6105,6105,6105,6105,6216,6216,6216,6301,6301,6302,6302,6303,6303,6304,6304,6304,6305,6305,6306,6306,6308,6308,6308,6308,6309,6310,6310,6310,6310,6328,6328,6441,6555,6670,6679,6680,6680,6682,6682,6684,6684,6684,6685,6685,6685,6685,6686,6687,6688,6786,6786,6786,6786,6903,6903,7019,7020,7020,7021,7021,7021,7022,7023,7023,7024,7024,7026,7026,7140,7140,7140,7140,7140,7140,7140,7260,7260,7260,7260,7478,7478,7479,7626,7626,7626,7626,7626,7626,7750,7750,7750,7750,7750,7829,7829,7829,7831,7831,7834,7835,7837,7837,7838,7838,7839,7839,7840,7875,7875,7875,7875,8001,8001,8001,8001,8001,8001,8001,8128,8128,8243,8244,8244,8245,8245,8245,8245,8246,8247,8247,8249,8250,8250,8251,8251,8251,8254,8254,8256,8256,8256,8256,8257,8258,8260,8260,8262,8385,8515,8646,8681,8682,8685,8687,8688,8688,8688,8688,8911,9045,9045,9045,9045,9091,9091,9092,9092,9093,9093,9095,9095,9098,9098,9100,9101,9101,9101,9102,9102,9180,9316,9453,9453,9491,9492,9495,9591,9730,9730,9870,9933,9934,9934,9935,9936,9936,9937,9937,9939,9940,9940,9940,9940,9940,10153,10153,10153,10427,10427,10427,10427,10428,10585,10878,10878,10904,10904,10906,10906,10906,10907,10907,10907,11026,11175,11175,11325,11424,11425,11426,11428,11429,11431,11431,11432,11432,11435,11781,11781,11781,11781,11935,11935,11935,11939,11939,11940,12090,12246,12403,12403,12437,12437,12440,12440,12441,12442,12444,12444,12445,12447,12447,12447,12448,12450,12450,12561,12923,12924,12925,12925,12926,12926,12926,12926,12927,12927,12928,12928,12929,12931,12934,12935,12937,12940,12940,12940,13203,13203,13463,13465,13466,13466,13468,13530,13530,13695,13695,13861,13861,14009,14010,14621,14621,14623,14623,14624,14625,14626,15149,15149,15149,15151,15155,15156,15156,15156,15157,15157,15158,15158,15160,15400,15679,15680,15681,15682,15753,16273,16273,16275,16276,16277,16279,16281,16282,16284,16284,16288,16288,16290,16292,16294,16297,16297,16297,16300,16653,16653,16836,16932,16933,16934,17020,17205,17521,17521,17523,17523,17524,17524,17526,17526,17526,17528,17528,17530,17532,17533,17533,17533,17534,17536,17536,17536,17536,17537,17538,17538,18144,18147,18147,18148,18721,18797,18797,18798,18800,18800,18915,19483,19484,19484,19486,19488,19488,19488,19488,20143,20143,20143,20143,20145,20146,20503,20858,20859,20859,20860,20861,20861,20861,20862,20862,20863,20865,20865,20868,20869,21521,21521,21522,21528,21736,22157,22157,22158,22904,22906,23005,23623,23625,24318,24318,24318,24318,24319,24320,24322,24323,24323,24323,24325,24325,24327,24327,25148,25150,25152,25878,25878,25914,25914,25917,25917,25918,26335,26688,26689,26689,26691,27481,27482,27482,27482,27484,27484,27484,27484,28289,28291,28291,28291,28291,28294,28294,28296,28296,28296,29062,29922,30809,30814,30815,30815,31644,31644,31646,31646,31647,32492,32494,32494,32494,33343,33343,33344,33344,33345,33346,33670,34215,34215,34215,34215,34215,35089,35091,35094,35096,35097,35097,35098,36019,36019,36019,36021,36024,36024,36028,36028,36028,36031,36033,36034,36034,36036,36036,36924,36927,36927,36927,37871,37871,37872,37873,37873,37876,37877,37877,38867,38869,39829,39829,39829,39829,39829,39831,39837,39838,40850,40850,41809,41810,41811,42703,42705,42706,42707,43784,43784,43784,43784,43786,44797,44799,44800,44800,44801,44802,44803,44804,44804,44804,44805,44805,44806,45887,45889,45890,46997,47000,47004,47005,47007,47010,47012,48050,48051,48051,48057,48058,48059,48060,48060,48061,48061,48062,48063,48065,48067,48068,48071,48072,49123,49123,49123,49124,49124,49128,49128,49133,49137,49138,50154,50154,50155,50158,51348,52434,52436,52437,52438,52438,52440,52447,52449,54679,54681,54681,54684,54684,54686,54686,54687,54687,54695,54696,54696,54701,54703,54705,55871,55871,55876,55876,55876,55879,55884,55887,56966,56966,56967,56969,56970,56972,56972,56973,56974,56981,56981,58132,58142,58143,59281,59284,59286,59287,59290,59290,59290,59290,59293,59294,59298,59300,59302,59302,59302,59310,59314,59314,59317,59320,59322,59325,59328,59331,59332,60590,60591,60597,60599,61814,61817,61818,63111,63112,64328,64328,65632,66943,68163,68163,68163,68164,68164,68165,68166,69550,69553,70913,70915,70916,72110,72123,72125,72125,72127,72132,72133,72133,72134,73531,73536,73538,73545,73545,73545,75907,77592,77595,77597,77601,77602,77606,79068,79077,79079,79082,79085,79085,80454,80459,80461,80465,80465,81819,81822,81823,81828,81830,81833,81834,81834,82025]

set_option maxRecDepth 20000 in
def L1 : List ℕ := [83248,83255,84724,84725,84728,86252,87683,89270,91662,92263,93706,93708,93712,93714,95231,95231,96774,98448,98450,99989,101599,101601,103220,105526,106531,106532,106536,108843,111180,111611,113937,115068,115077,116799,118531,118539,120286,122582,124874,125554,125557,125576,125590,127428,127434,127438,129182,131022,132873,132875,134823,137113,139390,141675,142199,142203,144487,146258,146269,148253,148271,150134,150140,152381,154624,155611]

set_option maxRecDepth 20000 in
def L2 : List ℕ := [157880,160144,162373,164598,166849,168866,171080,172994,175230,177463,179476,181701,183896,183901,185999,188231,188298,190515,190540,192766,194982,197217,199403,201614,203828,206084,208261,209034,211230,211247,213440,215642,217851,220019,222214,224405,226549]

set_option maxRecDepth 20000 in
def L3 : List ℕ := [228754,230776,232992,235153,237332,239507,241677,243778,245966,246285,248435,250570,252695,254872,257035,259251,261385,262203,264380,266554,268702,270863,273052,275189,277373,279536,281678,283796,285992,288148,290306,292406,294578,295947]

set_option maxRecDepth 20000 in
def L4 : List ℕ := [298101,298401,298404,300543,302646,304152,306257,308415,310539,312736,314881,317021,319126,321277,323422,325557,327677,329819,331963,334071,336193,338322,340455,342635,344742,346892,349038,351143,353254,355370,357499,359617,361726,363840,364195]

set_option maxRecDepth 20000 in
def L5 : List ℕ := [366338,368456,370564,372663,374778,376903,379014,381113,383218,385311,387408,389513,391581,393710,395817,397630]

def T5 : List ℕ := L5

def T4 : List ℕ := L4 ++ T5

def T3 : List ℕ := L3 ++ T4

def T2 : List ℕ := L2 ++ T3

def T1 : List ℕ := L1 ++ T2

def T0 : List ℕ := L0 ++ T1

def table : List ℕ := 0 :: T0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem good_table : Good f 0 table := by
  have ck0 : chk f (sieveW 0 1048576 ds) 0 1048576 0 0 L0 = true := by decide +kernel
  have g0 : Good f 1 L0 :=
    chk_sound f _ 0 1048576 (testBit_sieveW_ds (by norm_num [NMax])) L0 0 0 ck0
      hc0
  have ck1 : chk f (sieveW 1048576 1048576 ds) 1048576 1048576 1493 82025 L1 = true := by decide +kernel
  have g1 : Good f 1494 L1 :=
    chk_sound f _ 1048576 1048576 (testBit_sieveW_ds (by norm_num [NMax])) L1 1493 82025 ck1
      (g0.count_eq (i := 1492) (by decide +kernel) (by decide +kernel))
  have ck2 : chk f (sieveW 2097152 1048576 ds) 2097152 1048576 1559 155611 L2 = true := by decide +kernel
  have g2 : Good f 1560 L2 :=
    chk_sound f _ 2097152 1048576 (testBit_sieveW_ds (by norm_num [NMax])) L2 1559 155611 ck2
      (g1.count_eq (i := 65) (by decide +kernel) (by decide +kernel))
  have ck3 : chk f (sieveW 3145728 1048576 ds) 3145728 1048576 1596 226549 L3 = true := by decide +kernel
  have g3 : Good f 1597 L3 :=
    chk_sound f _ 3145728 1048576 (testBit_sieveW_ds (by norm_num [NMax])) L3 1596 226549 ck3
      (g2.count_eq (i := 36) (by decide +kernel) (by decide +kernel))
  have ck4 : chk f (sieveW 4194304 1048576 ds) 4194304 1048576 1630 295947 L4 = true := by decide +kernel
  have g4 : Good f 1631 L4 :=
    chk_sound f _ 4194304 1048576 (testBit_sieveW_ds (by norm_num [NMax])) L4 1630 295947 ck4
      (g3.count_eq (i := 33) (by decide +kernel) (by decide +kernel))
  have ck5 : chk f (sieveW 5242880 519745 ds) 5242880 519745 1665 364195 L5 = true := by decide +kernel
  have g5 : Good f 1666 L5 :=
    chk_sound f _ 5242880 519745 (testBit_sieveW_ds (by norm_num [NMax])) L5 1665 364195 ck5
      (g4.count_eq (i := 34) (by decide +kernel) (by decide +kernel))
  have gt5 : Good f 1666 T5 := g5
  have gt4 : Good f 1631 T4 := Good.append g4 gt5 (by decide +kernel)
  have gt3 : Good f 1597 T3 := Good.append g3 gt4 (by decide +kernel)
  have gt2 : Good f 1560 T2 := Good.append g2 gt3 (by decide +kernel)
  have gt1 : Good f 1494 T1 := Good.append g1 gt2 (by decide +kernel)
  have gt0 : Good f 1 T0 := Good.append g0 gt1 (by decide +kernel)
  exact Good.append base0 gt0 rfl

set_option maxRecDepth 20000 in
theorem table_length : table.length = 1682 := by decide +kernel

def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, p => p % 2 ^ w :: unpack w n (p >>> w)

theorem unpack_getD (w n : ℕ) : ∀ p i : ℕ, i < n →
    (unpack w n p).getD i 0 = (p >>> (w * i)) % 2 ^ w := by
  induction n with
  | zero => intro p i hi; omega
  | succ n ih =>
    intro p i hi
    cases i with
    | zero => simp [unpack]
    | succ i =>
      rw [unpack, List.getD_cons_succ, ih (p >>> w) i (by omega)]
      rw [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm (w * i) w]

def packedCounts : ℕ := 0x3089f60a29c03dd7e676f8c4de950bc23f763cae85cdc886b808f6dfead7dbda784b3e9165c0ac751d8d40b09fd5f306ba3dd6c2aac7cd56e9ea9b754b0ca854d4e9ae98f3d2992a4283463de885dd085b9fffb3ded677af4e6fd9bd2d359766700cc5a097a172d2fe5628ca41893c6d257fe46d248da1918eb2102e3f59476368dc05196522e94454948989d10fc21dbec32f5855390883e0ccf4113a81179000edfe84bf4b37d816f8e61ed8bbd2ca794e6f0835e0673b8427601ae9e4dcf8a3969171c40e15e1bec9374f56d92ad9019adb9b52fb694b4d07019c97b391e66114cb615928231c346271cc2bad8130af9a65e1fcba1317419adf8a5be8eb5a3d672eace5858b8aaf4515a9baac7e54784a712149d128bc1505ec9e91538c8268b84bfb697001299ea4a7c494ec90cbd218ea3b5d476a48d19d15bda2b77452d6881f90bcca0ea740e1681c24ffe71f89e3e39c7c728f8e21ea963d5107a9d4f5391e7ca3bdac75778e7859cf033907e70614e0be1bd11367f66c930d4959a028340486808cce1b19334319c26337cc34a98092301205e818b9ff973ff2dc245b840b70616e0a2d0ce59838ae5b156832a1d852be0a57a94af428a6e514c0a03493faa27f544fea49fd313fa427f3e4fe789fcd93a51274a24e9349d2593a46269da4d3b49a75134e7269ca4d370979312f2225e424bc74978d92f182510647d248fa491f4923e8447d008f9d919c62338a467148ce2119bf2337a466f48cdd919ae22a084540c8a8090fb121f5c42918852290a44214884290c852190a4320afe401807da40fb481ed103da1c78bd0f1791e2ec3b2dc765a8ecaf1d95c39f1073e18e7c01cf7a39ee873dc0e7b51cf6439ec873d70e7a61cf4c39e9873d20e7a21cf3c39e7473cd0e79a1cf3439e6873cb8e7961cf2839e44718f8e31e1c62837a546f4a8de8e1bd1a37a306f460de8a1bd1237a1c6f430de861b49e369306d238da441b488369106d1f8da3f1ab62356bc6ad68d5a81ab503569c6acf8d59f1ab3c356786ace0d59c1ab32356646acb8cce1199be33360666b0ccd6199aa3335066690c894187dc30fac61f50c3ea17fe42ffc45ff68bfe817fd02ff905ff20bfe317fc62ff8c5de40bbc7177882ef0c5de08bbbf1777c2eef45dde8bbbc177782eeec5ddd0bbb9177662eecc5dd90b7a416f442de7c5bce8b79c16f302de5459a10b3411667e2bc1857828af0515e082bc1057820af0315e042bc0457800af0015dfe2bbf455850ab08156102ac2055840a6d314da429b4453678a353146a428d444fc909f921373c26e744dcb89b951372a26e544dca89b9512faa25f4c49fa893f5127e824fc449f8893f0127de24fbc481f8903f1207e240f0466208cc41198423308466088cbf11978232f0465e08cb811970232d4465988cb31196622468448c88919112302245844898891110b4e2169c42d3885a710b4e20e184121082411048020900411f8823f0fddc1fbb83f7707eec0f73e1ee783dcf07b9c0f7381e17c3c2f8785e0f0b21d38838c306e880dd101ba20374306e860dd061ba0c374186e830dd021ad7035ae06b5c0d6b81ad6835ad06b5a0d6b21a10c3420868410d08019b7c329f0653d0ca7a194e8329d065160ca2c18900311f0623c0be0e17c1c2f8285f050be0617c0c2f8185f020be0017bfc2f7f05efe0bdfc17bf82e2485c470b3ba165e82cbc0568e0ad1a15a342a74054180a824150442a08851850a3081460428c08517f0a2fc145f828be8517d0a2fa145f028bd8517b0a2f41405c275904eb109d5e13abc275784eaf0984013080261004c200983c13070260e04c1b093c6125c024b80496e092da125b42490846e408dc611b8c23700448208904112042240044800890011200223f0447d088fa111f4223e0447a088f0111e0223b04476088ec111d0223a04473088e6111c4223884335084f8108982112842240838810434208683fac07f520fea41fd483fa607f480fe881fd003fa007f380fe701fcd03f9907f2e0fe541fca03f9307f220fe441ec483d4207a820f5001e9f83c28076700ecd81d9b03b350766a0ecd01d9a03b34076660ecbc1d9683b2d0765a0e4881c90839200723e0e47c1c8e8391d06d740dae41b128362506afe0d5fc1a6d034da069380d2681a4d034990692e0ce4c19c98328c065180ca301944832870650c0ca0c194083280065000c9fc193f8327e064fc0c9f8193f0327d064fa0c9f0193d83111061440c28818500309f0613e0c27c184e8309c061380c268184c83098061300c254184a83073060e60bf58179d02ea405d460ba8c174f82e9f05d3e0b814170282e0505c0a0b2ac165402ca80594e0b29c165282ca4059440b284165002c3d0574e0ae9c158902a9b055360aa6c154d02a9a055340aa60154c02a7e054fc0a564145e028bb051760a2ec145d827a904f5209ea4136a026d404da809b50136a026d304da209b441368026d004d9e09b381367026cd04d1c0980813010257704a2e094501289824ed049da0919011ee0238e0471c08e3411c68238d0471808e2811c5023870470e08e1411c2823840470808e0c11c182355046aa08d5411aa822cf043e0087c010f8021f0043de087b410f5021e90438c0850c106082046040880811010210204104080081001020020400407c080f8101d8203b04076080e8101d020390406e080dc101b020350406a080d4101a8203404068080cc0fe001fc003e8207d040fa081f4103e8207d040fa081ec303d8607b0c0f6181ea003d3e07a7c0f4f01e9e03d3a07a740f4d81e9a03d2e07a5c0f4a81e9503d2a079180f2301e4603c8c079180ee501dca03b94077280ee501dca03a6e074d80e9b01c5c038b8071700e2e01be4037c806f900df201be4037c806f900db901b72036e006dc00db781b6f036dc06db40db681b6d036d806db00db581af7035ee06a080d4101a8203504068800d0f81a1e0343a068740d0e81a1d03438068700d0e01a1a03434068600d0c01a170341c0666c0c94818b803170062980c53018a60314c062940c52018a403148062900c51018a203142062840c50018a0031400627c0c4f8189e0313c062740c4e8184803090061200bec817d902fb205f640bb58176b02ed605dac0bb58176b02ed605dac0bb58176b02ed605dac0bb58176b02ed605dac0bb58176b02ed605d000b9f8173e02e7c05cf40b9e8173d02e7a05cf40b9e8173d02e7a05cf40b9e0173c02e7805cf00b9e0173c02e7805cf00b9e0173a02e7405ce80b9c8173802e7005cdc0b9b8173602e6a05cd40b9a0173402e6605ccc0b99816fe02dfc05bf80b490169202d2405a480b490169202d2405a480b138162702c4e0589c0b138160e02c1c058340b058160902c12056f40ade815bd02b7a056f40ade815bd02b7a056f40ade814ec029d8053b00a76014ec029d8053b00a5e014bc02976052e80a5d014b902970052e00a5c014b70296e052140a0f8141f0283e04ee809dd013ba0277404ee809dd01379026f004ddc09bb01376026ea04dd409ba01372026e204dc409b80136f026de04db809b681356026ac04d5809ab01356026ac04d5809ab01356026ac04d5809ab01356026ac04bcc0979812f3025e604bcc0979812f30252204a440948812360246a048d4091a0123302464048c809188123002460048c009180123002460048c0091801230023a00474008b881171022e2045c4088981113022260442808850110a022140442408840110802210044200883811060220c044140882810b6020b404168082d0105a01ffe03ffc07f700fed01fd803fac07f580fea01f4a03e9407d280fa501f4a03d3007a600ef401de803bd0077a00ef401de803bd0077a00ed901db203b64076c80ed901db003b60076c00ed801dae03b5c076b00ed601daa03b54076a80e9d01d3a03a74074e80e9d01d3a0391c06f900df201be4037c806ed00dd901bb00376006ec00dd601bac0375406ea80d9e01b3c0352c06a580d4b019f2033e4067c80cef019dc033b8067680ced019d8033ac065400c580181203024060480c09017c002f8005f000be0017be02f7805ee80bdd0177602eec05dd80b6e016dc02db8059100b220164402bb0057600aeb015d402ba4057480ae9015d002ba0057400ad7015ae02b5c054680a8d0151a02a34054680a8d0151a02910052200a2f0145c028b8051700a2e0145c028b8051700a2c01458028b0051580a2b01456028ac051580a2a01452028a4051400a270144e0289c051300a260144c02894051200a23014460288c051100a220144202884051080a2101442027f004fe009b50136a025bc04b780948012900251c04a3009460128c0251804a2809450128a0251404a200943012860250c04950092a01254024a804950092a01254024a80495008e6011cc023980451808a3011460228c043080861010c20208004100082000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000f9001f2003e3807c700f8c01f1403e2807c500f8a01f1403e2807c400f8801f0c03d0807a100f4201d8c03b18076300ec601d8c03b18076300ec601d8c03b18076300ec601d8c03930072600e4c01c98037d006fa00df401be4037c006f800df001bdc037b806ea00dd401ba80375006ea00dd401ba80357806af00d5e01abc03578067500cea018f0031e0063c00c780181003020060400c080181003020060400c080181003020060400c080173402e6805cd00b9a0173402e6805cd00b9a0173402cb8059700ac40158802b10056200ac40158802b10056200a5c014b802970051000a200143c02878050f00a1e0143c02878050f00a1c0143802870050d00a1a0143402860050c00a160142c02858050b009f6013ec0264804c900992013240264804c90099201260024c00498008d0011a0023400468008d0011a002340046800872010e4021c80439008720102c02058040b008160102c02058040b008160102c02058040b008160102c0205803de007bc00f7801ef003de007bc00f7801ef003b20076400e1c01c3803870070e00e1c01c380387006ba00d7401ae8035d006ba00d7401ae8035d0066800cd0019a003340066800cd0019a003340066800c3001860030c0061800c3001860030c0061800c3001860030c0061800c300182003040060600c0c0181803030060600c0c0181003020060400c080180803010060200c04018080301005ca00b940172802e50057e00afc015f802bf0057e00afc014d0029a0053400a68014d0029a0053400a68014d0029a0053400a68013b00276004ec009d8013b00276004a60094c012980253004a60094c01188023100462008c40118802100042000840010800210003e0007c000f8001f0003e00074400e8801d1003a20074400d9801b300366006cc00cb001960032c0065800cb0017a002f4005e800bd0017a002f4005e800bd0017a002f4005e800bd0017a002f40057c00af8015f002be0057c00af8012c00258004b000960012c0025800450008a0011400228003480069000d2001a4003480069000880011000220004400000

def countValue (i : ℕ) : ℕ := (packedCounts >>> (19 * i)) % 524288

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem table_packed : table = unpack 19 1682 packedCounts := by decide +kernel

theorem count_lookup (i : ℕ) (hi : i < 1682) :
    Nat.count Nat.Prime (f i) = countValue i := by
  have h := good_table i (by rw [table_length]; exact hi)
  rw [zero_add, table_packed, unpack_getD 19 1682 packedCounts i hi] at h
  exact h

def packedWitnesses : ℕ := 0xe504aa066402d0007c033e05c600a8004101550465002300410153046200230077032805af0098005201d904ca003e004801a20491002d006d02da058b007b006d02d80588007b006d02d40582007b006d02d0057b007b005c021c05080052007f035805d600b200460177048b002a003d0132043c001e003d01310439001e003d01300438001e002e00bb037f000f002e00bb037e000f002e00bb037d000f002e00bb037c000f002e00ba037b000f002e00b9037a000f002e00b80379000f002e00b70378000f004e01cb04be0037004e01c904b90037004e01c804b70037005b02180504005000670283054e006c00b7043f062601aa007d034f05ca00ac0060023a051f005b006002350517005b00200040020000060020004001ff00060020004001fe00060020004001fd00060020004001fc00060020003f01fa00060020003f01f800060020003e01f600060020003d01f400060020003c01f300060020003c01f200060022004a02260007002200490224000700220049022200070022004802210007002200470220000700220046021e00070057020404ea00480057020304e700480057020104e40048005601ed04de0046005601eb04dc00460064026e054100650045017504860029006d02d1057c007c00400151045f002200400150045d002200b6043e062501a70086038305e200cc003c01240427001d0080036d05d800b7004f01cc04c10039004c01bb04ad003400a6040d06140154009303b805f600ff006b02a5057500770047017a048e002c00470179048d002c004901a9049f002f004901a7049b002f004901a30495002f00a404090610014b008e03af05ef00eb0063025b053c0063003b01180423001c003b01170421001c003b01160420001c003b0115041e001c003b0113041a001c003b01120417001c005101d704c5003d009d03dc0607012b0074031405a30091002a009e0325000c002a009d0323000c002a009c0321000c002a009b031f000c002a0099031b000c002a00980319000c00420159046c0025004201570469002500c20467063501ee0080036f05da00b80060023a051e005c003a01110416001b003a010e0413001b003a010d0410001b002f00c303930010002f00c203920010002f00c203900010002f00c0038e0010002f00bf038c0010002f00be038a0010002f00bd03880010002f00bc03860010003f0147044d00210027008502cd000a0027008402cb000a0027008302c9000a0027008302c7000a0027008302c5000a0027008302c4000a0027008302c3000a0027008202c1000a0027008202bf000a0027008202bd000a0027008202bb000a0027008202b9000a0027008102b7000a0027008002b5000a0027007f02b3000a0027007e02b1000a0027007d02b0000a0027007c02af000a0027007b02ad000a0027007a02ab000a0027007a02a9000a0057020704ee0049001000040079000100100004007800010010000300770001001000030076000100100003007500010010000300740001001000030073000100100003007200010010000200710001001000020070000100100002006f000100100002006e000100100001006d000100100001006c000100100001006b000100100001006a000100100001006900010010000100680001001b002801a00004001b0027019f0004001b0027019e0004001b0027019d0004001b0027019c0004001b0027019b0004001b0027019a0004001b002701990004001b002601980004001b002601970004001b002601960004001b002501950004001b002501940004001b002501930004001b002501920004001b002501910004001b002401900004001b0023018f0004001b0023018e0004001b0022018d0004001b0021018c0004001b0021018b0004001b0021018a0004001b002001890004001b002001880004001b002001870004001b001f01860004001b001e01850004001b001d01840004001b001d01830004001b001d01820004001b001c01810004001b001c01800004001b001b017f0004001b001b017e0004001b001b017d0004001b001b017c0004001b001b017b000400ca0476063e0228006702880554006f006702860552006f0043015c047500270043015a04700027005201d804c80040006a0299056500770063025805390065004901a8049c0030004901a404960030006d02d3057f007f0037010603ff0018003600fa03eb0017003600f803e80017003600f803e60017003600f603e40017003600f403e10017003500f003d700160037010003f80018003700ff03f60018003700fe03f40018003700fe03f10018003700fc03ee0018003d012e0435001f003d012d0433001f003d012c0431001f003400ef03ce0015003400ee03cd0015003400ed03cb0015003400ec03c90015003100cd03ab0012003100cc03a80012003100cb03a60012003100ca03a40012003100c803a10012001800140143000300180014014200030018001301410003001800130140000300180012013f000300180011013e000300180011013d000300180011013c000300180011013b000300180011013a00030018001101390003001800100138000300180010013700030018000f0136000300250061027e000900250060027c00090025005f027a00090025005f027900090025005e027800090067028505510070005b021a05060053005b021805000053005f02320514005c006f02e605970086008e03b005f000f200420159046f002600420158046b002600b10429061f0199004b01b804a80034004b01b704a60034006302530532006600630250052e0066007e035205ce00b60044016404830029004401630481002900440161047e002900440160047c00290044015e04790029003c01230426001e00650274054a006b006b02a20572007b006b029f056e007b007d034d05c800b300a40408060f01560077032b05b3009f0077032805ae009f0077032605ac009f0089039705e700df005e0230050f005a005101d604c4003f0075031705a70099007c033c05c400b0006c02a70578007e005d022b050a0058003f014f045b0022003f014d04580022003f014b045400220028008f02fe000b0028008f02fc000b0028008e02fa000b0028008d02f8000b0028008d02f6000b0028008c02f4000b0028008b02f2000b0028008a02f0000b0028008a02ef000b0028008902ee000b0028008802ec000b0028008702ea000b002c00a1033f000e00670285055000710087039505e400d8009d03db06060136007d035005cb00b4005501ea04da0047005601ee04df0049005401e804d400450076031c05a9009d00b90444062a01ca009b03d90604012d0077032a05b100a00077032705ad00a0009403c105f7010e007c033e05c700b1005f02320513005d0063025605370067003a01100415001c003a010e0412001c0061024505230062004d01bf04b30038004d01bd04af0038004901a9049e0031004901a7049a0031004901a304940031007e035405d000b800a6040c0613016300730303059f0094006c02a80579007f006c02a60577007f009903d2060001250078033005b900a40078032e05b600a4006e02e50596008500410155046600250041015304630025003e013504420021003e013304400021006d02d905890082004a01ac04a20033004a01aa04a000330062024b05290065004e01cb04bf003a004e01c904b9003a0064026f0543006a0043015a047100280077032c05b400a10077032905b000a1005d022c050b0059008e03ae05ee00f600670287055300720060023a051d00600060023405160060009c03da060501340089039805e800e2002d00b60374000f002d00b50373000f002d00b50372000f002d00b40371000f002d00b30370000f002d00b2036c000f002d00b1036b000f002d00b00369000f002d00b00367000f002d00af0365000f002d00ad0363000f002d00ac0361000f002d00ab035f000f002d00ab035d000f002d00aa035c000f002d00aa035b000f002d00a9035a000f0057020404eb004c005001cd04c2003e0057020104e4004c005f02330515005e005201da04cb0042005201d804c7004200710301059d008f006d02e105920083006d02dd058e0083005301db04cc004400660276054c0070005601ef04e0004a005501ea04db00480039010c040f001b007e035505d100ba005b021905050055009503c205f80116005401e604d10046006a029a0566007b006a02990564007b0085038005df00d4009a03d50603012d009e03ec0608014000d00489064602650062024d052b0066003d0131043a0020003d0130043800200023005102440008002300500243000800230050024200080023004f024100080023004e024000080023004d023f00080023004d023e00080023004c023d0008006b02a40574007e006b02a0056f007e0060023b052100610060023605180061003801090405001a009a03d30601012e002900970312000c002900950310000c00290094030e000c00290094030c000c00290093030a000c002900930309000c002900920308000c002900910306000c002900900304000c006d02e005910084006d02dc058d008400630259053a0069006302540533006900630250052f0069005c021c050900580059020d04fa00510069028d055d00790069028a055700790087039505e500dd00a5040b061201650078033005b800a7006a029d056b007c005f02320511005f004901a8049d0032004901a504970032004e01cb04c0003b001d003101c70005001d003101c60005001d003101c50005001d003101c40005001d003001c30005001d002f01c20005001d002e01c10005001d002e01c00005002600640293000a003700fe03f30019003700fd03f00019003600fa03ea0018003600f803e70018003600f703e50018003600f503e20018003600f303df0018003600f203dd0018002f00c303930011002f00c203910011002f00c1038f0011002f00c0038d0011002f00bf038b0011002f00be03890011002f00bd03870011002f00bc03850011005e022f050e005d003500f003d600170060023c0522006200600237051a0062005401e704d2004700e304a4066102fc004501760487002c004b01b904a90036004b01b804a70036004b01b704a500360069028f0560007a0069028c055b007a0063025c053d006a006302570538006a002100450215000700210044021400070021004302130007002100420212000700210042021100070021004102100007003b0114041b001e003400ef03ce0016003400ee03cc0016003400ed03ca0016003400eb03c80016003400ea03c70016003400e903c60016003400e803c50016007b033605be00b3005f023205120060006b02a505760080001f003b01e50006001f003a01e40006001f003901e30006001f003901e20006001f003901e10006001f003801e00006001f003801df0006001f003701de0006001f003701dd00060062024c052a00680062024905270068006d02dd058e0086006d02da058a0086006d02d805860086006d02d3058100860058020a04f400500074031405a4009c003300e703c00015003000c6039b0012003000c403990012003300e503ba0015004d01bf04b4003a004d01be04b0003a0057020104e5004e0069028f055f007b0069028c055a007b006902890555007b003200cf03b50014003200ce03b30014003200ce03b1001400a20402060d015b00650275054b00700086038205e100dd0063025a053b006b006302550535006b003100cd03ad0013003100cd03aa0013003100cb03a70013003100ca03a50013003100c803a200130044015e0478002b005501ea04db004a005501ea04d8004a006b02a105700081006b029e056c0081005101d704c60042005101d504c30042005201d904c9004400670284054f007600420159046d00280042015604680028004901a604980033004901a304920033006d02d90589008700400151045e0025002a009e0324000d002a009d0322000d002a009c0320000d002a009a031d000d002a0099031a000d009903d005fe01310062024e052c00690062024a0528006900b40436062201c100720302059e009700b80443062801d9007c033a05c200b90059020e04fb0053006902900561007c0069028d055c007c0069028a0556007c006a029c056a007f003d0131043b0021003d013004380021003d012f04370021003d012e04340021003d012d04320021003d012b04300021003d0129042e0021003d0127042c0021003d0126042a002100660276054c00740060023b052000640058020a04f30051005b021805020058006302540534006c002b00a00333000e002b009f0332000e002b009f0331000e0076031e05ab00a50057020604ed004f0039010b040e001c0057020304e8004f0057020104e3004f00670282054d0077006d02d3057e0088006d02cf057a0088010304d60691042800af0424061d01a700b6043d062401d0004c01ba04ab00390078032e05b600ac007f035905d700c5006402720547006f0064026f0544006f0086038405e300e000d6048f064e02a9005601f004e2004d003f014e045a0024003f014d04560024003f014b04520024003f014904500024003f0148044f0024003f0147044c0024003f0146044a0024003f014504480024003f014404460024007b033805c000b7007b033405bc00b70043015b0474002a0074031305a2009f006f02e70598008f006e02e40595008c003801090406001b003801070403001b005401e604d00049004e01ca04bc003d0024005d026c00090024005c026b00090024005b026a00090024005a026900090024005a026800090024005902670009002400590266000900240058026500090024005702640009002400560263000900240056026200090024005502610009002400540260000900240054025f000900240053025e000900240052025d0009008a039c05e900f2005b021b05070059005b021805020059007b033905c100b8007b033505bd00b800700300059b00930058020a04f50052007e035705d400c30077032b05b200aa00610246052400680064026d053e0070005d022d050c005e004901a9049f0034004901a704990034004901a3049300340027008602ce000b0027008402cc000b0027008302ca000b0027008302c8000b0027008302c6000b0027008302c4000b0027008302c2000b0027008202c0000b0027008202be000b0027008202bc000b0027008202ba000b0027008102b8000b0027008102b6000b0027007f02b4000b0027007e02b2000b0027007d02b0000b0027007c02ae000b0027007b02ac000b0027007a02aa000b002c00a7034a000f002c00a60348000f002c00a50346000f002c00a40345000f002c00a30344000f002c00a20343000f002c00a20342000f002c00a10341000f002c00a10340000f005501ea04d7004c0074031305a100a10080036e05d900cc00470179048d0031009103b605f3011300a5040a0611017600c104610633021e004c01bb04ac003a0078032d05b500af0059020f04fc00550059020b04f700550069028e055e007f0014000a00e400020014000a00e300020014000900e200020014000900e100020014000900e000020014000900df00020014000900de00020014000900dd00020014000900dc00020014000800db00020014000800da00020014000800d900020014000700d800020014000700d700020014000700d600020014000600d500020014000600d400020014000500d300020014000500d200020014000500d100020014000500d00002002d00b1036a0010002d00b003680010002d00af03660010002d00ae03640010002d00ad03620010002d00ab03600010002d00ab035e0010001a001a01740004001a001a01730004001a001901720004001a001801710004001a001801700004001a0018016f0004001a0018016e0004001a0017016d0004001a0017016c0004001a0017016b0004001a0017016a0004001a001601690004001a001501680004001a001501670004001a00150166000400600236051900670088039605e600ee00a20401060c0169005601ef04e1004f0043015a0472002b00640270054500720064026d053f0072006b029e056d0086006d02d60584008c006d02d2057d008c00710301059c0099005e022e050d0062006102470525006a003f014f045c0025003f014d04570025003f014b04530025003f014904500025003f0148044e0025003f0147044b0025003f014604490025003f014504470025003f014404450025005b02180501005b007c033d05c500c00041015404640028005d022b050a0060003300e703be0016003300e603bc0016002f00c3039400120028008f02fd000c0028008f02fb000c0028008d02f9000c0028008d02f7000c0028008c02f5000c0028008b02f3000c0028008a02f1000c0028008a02ef000c0028008902ed000c0028008802eb000c0028008702e9000c004401620480002d00440160047d002d0044015f047a002d006d02de058f008d005a021604fe0059006b02a205710087006b029e056d00870057020704ef0052003200ce03b40015003200ce03b20015004d01bf04b5003d004d01be04b1003d00cf04880644028c0082037605dc00d8003c012504280021003c012204250021004e01ca04bd003f004e01c904b8003f0022004b022a00080022004b022900080022004b022800080022004b0227000800220049022500080022004902230008002200480221000800220047021f000800220046021d0008003000c5039a0013003100cd03ac0014003100cd03a90014003100cb03a60014003100c903a30014003100c703a00014003e0134044100240038010a0407001c003801080404001c006a029b056900850059020c04f800570069029105620082005b02180503005c0069028b05590082005501ea04d9004e006d02d70585008e002500630281000a002500630280000a00250062027f000a00250061027d000a0025005f027b000a0025005f0279000a0025005e0277000a009903d105ff0141003b011704220020003b011604200020003b0115041d0020003b011204190020007e035605d200ca005401e904d5004c006f02e8059900950058020904f200550076031d05aa00ad00600239051c0069005301dc04ce004a005a021704ff005a006e02e305940092007c033b05c300c300e304a3066003330074031605a600a6008b039d05ea0100002900960311000d00290094030f000d00290094030d000d00290093030b000d002900930309000d002900920307000d002900910305000d003701060400001b0037010603fe001b0037010503fd001b0037010403fc001b0037010303fb001b0037010203fa001b0037010103f9001b0037010003f7001b003700ff03f5001b003700fe03f2001b003700fd03ef001b003700fb03ed001b008b039e05eb01010078033005ba00b5004c01bc04ae003c00630252053100720063024f052d0072003a010f0414001f003a010d0411001f004d01bf04b6003e004d01be04b2003e0059020d04f900580074031505a500a7004e01c904bb0040007d034e05c900c800460178048c00310064026d05400075003600f903e9001a003600f803e6001a003600f603e3001a003600f303e0001a003600f203de001a003d012a042f0023003d0128042d0023003d0126042b0023009603c405fa0136007002ff059a009a003f014d04590026003f014c04550026003f014a04510026001e003601d40006001e003501d30006001e003501d20006001e003401d10006001e003401d00006001e003301cf0006001e003201ce00060020003f01fb00070020003f01f900070020003e01f700070020003d01f500070020003c01f300070020003c01f100070074031305a000a80081037505db00d9005301dc04cd004b0057020804f00054003500f103d800190017000e012100030017000e012000030017000e011f00030017000d011e00030017000c011d00030017000c011c00030017000c011b00030017000b011a00030017000b01190003007b033705bf00c2004801a104900035005d022b050a00630078032f05b700b7009903cf05fd0147006d02df05900091006d02db058c009100420159046e002b00420157046a002b006a029a05670088006c02a80579008e0059020f04fd00590059020b04f6005900690292056300850045017504850030005601eb04dc00520065027305490079009503c305f90134004a01ab04a10039001c002d01b60005001c002d01b50005001c002c01b40005001c002b01b30005001c002a01b20005001c002a01b10005001c002a01b00005001c002901af0005001c002901ae0005001c002901ad0005003400ed03cb0018002600670298000b002600670297000b002600660296000b002600650295000b002600640294000b004e01c904ba004100630255053600740063025105300074007e035705d300cf007e035105cd00cf004001520460002800400150045d0028006d02d805870092006d02d30580009200640271054600770064026e05420077006a029a05680089005401e704d3004e0083037705dd00e40057020804f100550057020504ec00550057020404e900550057020204e600550069028b055800860075031805a800ae005301dc04cf004c0043015a0473002d007d035005cc00cc006502730548007a006e02e205930096009a03d40602015000460177048a003200600238051b006c007e035305cf00d00086038105e000f1009303b705f5012d003b011704220021003b0116041f0021003b0115041c0021003b0112041800210062024805260072008c039f05ec010c003300e703bf0017003300e603bd0017003300e603bb0017003300e503b90017005601ec04dd0053006d02d505830093005101d604c40048004401650484002f004401630482002f00440161047f002f00440160047b002f0044015d0477002f005e023105100067006b02a30573008d002c00a8034c0010002c00a7034b0010002c00a603490010002c00a503470010

def witnessField (n j : ℕ) : ℕ :=
  (packedWitnesses >>> (64 * (n - 5001) + 16 * j)) % 65536

def kVal (n : ℕ) : ℕ := witnessField n 0
def iVal (n : ℕ) : ℕ := witnessField n 1
def jVal (n : ℕ) : ℕ := witnessField n 2
def tVal (n : ℕ) : ℕ := witnessField n 3

def checkWitness (n : ℕ) : Bool :=
  decide (0 < kVal n ∧ kVal n ≤ (n + 1) / 2 ∧
    iVal n < 1682 ∧ jVal n < 1682 ∧
    f (iVal n) = kVal n * n + 1 ∧
    f (jVal n) = countValue (iVal n) + 1 ∧
    countValue (jVal n) = Nat.triangular (tVal n))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem witness_checked (n : ℕ) (hlo : 5000 < n) (hN : n ≤ 6000) : checkWitness n = true := by
  have checked00 : (List.range' 5001 50).all checkWitness = true := by decide +kernel
  have checked01 : (List.range' 5051 50).all checkWitness = true := by decide +kernel
  have checked02 : (List.range' 5101 50).all checkWitness = true := by decide +kernel
  have checked03 : (List.range' 5151 50).all checkWitness = true := by decide +kernel
  have checked04 : (List.range' 5201 50).all checkWitness = true := by decide +kernel
  have checked05 : (List.range' 5251 50).all checkWitness = true := by decide +kernel
  have checked06 : (List.range' 5301 50).all checkWitness = true := by decide +kernel
  have checked07 : (List.range' 5351 50).all checkWitness = true := by decide +kernel
  have checked08 : (List.range' 5401 50).all checkWitness = true := by decide +kernel
  have checked09 : (List.range' 5451 50).all checkWitness = true := by decide +kernel
  have checked10 : (List.range' 5501 50).all checkWitness = true := by decide +kernel
  have checked11 : (List.range' 5551 50).all checkWitness = true := by decide +kernel
  have checked12 : (List.range' 5601 50).all checkWitness = true := by decide +kernel
  have checked13 : (List.range' 5651 50).all checkWitness = true := by decide +kernel
  have checked14 : (List.range' 5701 50).all checkWitness = true := by decide +kernel
  have checked15 : (List.range' 5751 50).all checkWitness = true := by decide +kernel
  have checked16 : (List.range' 5801 50).all checkWitness = true := by decide +kernel
  have checked17 : (List.range' 5851 50).all checkWitness = true := by decide +kernel
  have checked18 : (List.range' 5901 50).all checkWitness = true := by decide +kernel
  have checked19 : (List.range' 5951 50).all checkWitness = true := by decide +kernel
  have hi : (n - 5001) / 50 ≤ 19 := by omega
  generalize hq : (n - 5001) / 50 = q at hi
  interval_cases q
  · exact List.all_eq_true.mp checked00 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked01 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked02 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked03 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked04 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked05 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked06 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked07 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked08 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked09 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked10 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked11 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked12 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked13 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked14 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked15 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked16 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked17 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked18 n (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.mp checked19 n (by rw [List.mem_range'_1]; omega)

theorem finite_case (n : ℕ) (hlo : 5000 < n) (hN : n ≤ 6000) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
      (Nat.primeCounting (Nat.primeCounting (k * n))).IsTriangular := by
  have hc : checkWitness n = true := witness_checked n hlo hN
  have h : 0 < kVal n ∧ kVal n ≤ (n + 1) / 2 ∧
      iVal n < 1682 ∧ jVal n < 1682 ∧
      f (iVal n) = kVal n * n + 1 ∧
      f (jVal n) = countValue (iVal n) + 1 ∧
      countValue (jVal n) = Nat.triangular (tVal n) := of_decide_eq_true hc
  obtain ⟨hk, hkb, hi, hj, hfi, hfj, ht⟩ := h
  have hfirst : Nat.primeCounting (kVal n * n) = countValue (iVal n) := by
    change Nat.count Nat.Prime (kVal n * n + 1) = _
    rw [← hfi]
    exact count_lookup (iVal n) hi
  have hsecond : Nat.primeCounting (countValue (iVal n)) = countValue (jVal n) := by
    change Nat.count Nat.Prime (countValue (iVal n) + 1) = _
    rw [← hfj]
    exact count_lookup (jVal n) hj
  refine ⟨kVal n, hk, hkb, tVal n, ?_⟩
  rw [hfirst, hsecond]
  exact ht

end A238902Certificate5001_6000

theorem OMA.solution : OMA.R_OeisA238902_conjecture_2_R1_H2_R1.H1 :=
  A238902Certificate5001_6000.finite_case
