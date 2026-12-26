import OMAReductions.R_oeis_a358692_R1_H3_R1

-- Step oeis-a358692.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a358692.R1.H3.R1
-- Credit: @mkahugu
-- H1 := ∀ j : ℕ, j < 8192-97 → g 97 (j+1) ≤ 2
-- Method: a bitwise Eratosthenes sieve over [0, 180504) built from repeated-doubling
-- masks for the 82 primes < 425 (using trial-division completeness adapted from
-- @mkahugu's earlier proofs) yields `primeMask` with `primeMask.testBit n ↔ n.Prime`.
-- Scanning all odd positions in a single balanced binary-split
-- tree pins the 16,384 primes up to 180,503 via `Nat.nth_count` and packs the 8,191
-- first-row differences `g 1 (j + 1) = s (j + 2) - s (j + 1) < 128` into 8-bit lanes.
-- Then 96 parallel SWAR absolute-difference steps compute row 97 in a single packed
-- natural, and one bitwise AND check verifies every lane `j < 8095` satisfies `≤ 2`.

namespace OMA.OeisA358692R1H3R1H1

-- ============ PART 1: BITWISE PRIME SIEVE ============

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && td n fuel (d + 1))

def isPr (n : ℕ) : Bool := 2 ≤ n && td n n 2

theorem td_complete {n : ℕ} (hp : n.Prime) : ∀ fuel d, 2 ≤ d → td n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨fun h0 => ?_, ih (d + 1) (by omega)⟩
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · subst h; nlinarith

theorem isPr_of_prime {n : ℕ} (hp : n.Prime) : isPr n = true := by
  simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421]

theorem smallPrimes_ge_two : ∀ p ∈ smallPrimes, 2 ≤ p := by decide +kernel

theorem smallPrimes_complete_bool : ∀ q < 425, isPr q = true → q ∈ smallPrimes := by
  decide +kernel

theorem smallPrimes_complete {q : ℕ} (hq : q < 425) (hp : q.Prime) : q ∈ smallPrimes :=
  smallPrimes_complete_bool q hq (isPr_of_prime hp)

def repBound (N p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let x := repBound N p k
    let s := p * 2 ^ k
    if s < N then (x + (x <<< s)) % (2 ^ N) else x

def multMask (N p : ℕ) : ℕ := ((repBound N p 18) <<< (p * p)) % (2 ^ N)

def sieveComp (N : ℕ) : List ℕ → ℕ
  | [] => 3
  | p :: ps => multMask N p ||| sieveComp N ps

def primeMask : ℕ := (2 ^ 180504 - 1) ^^^ (sieveComp 180504 smallPrimes)

theorem testBit_add_shiftLeft {x y s : ℕ} (hx : x < 2 ^ s) (n : ℕ) :
    (x + (y <<< s)).testBit n = if n < s then x.testBit n else y.testBit (n - s) := by
  rw [Nat.shiftLeft_eq]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hns : n < s
  · rw [if_pos hns]
    have hpow : 2 ^ s = 2 ^ n * 2 ^ (s - n) := by rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hns)]
    have hmul : y * 2 ^ s = (y * 2 ^ (s - n)) * 2 ^ n := by rw [hpow]; ring
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n)]
    have heven : 2 ∣ 2 ^ (s - n) := by
      have h1 : 1 ≤ s - n := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' h1
      rw [hr, Nat.pow_succ]; exact dvd_mul_left 2 _
    obtain ⟨t, ht⟩ := dvd_mul_of_dvd_right heven y
    rw [ht]
    simp [Nat.add_mul_mod_self_left]
  · rw [if_neg hns]
    have hle : s ≤ n := by omega
    have hpow : 2 ^ n = 2 ^ s * 2 ^ (n - s) := by rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
      Nat.div_eq_of_lt hx, Nat.zero_add]

theorem repBound_spec {N p : ℕ} (hp : 1 ≤ p) : ∀ k,
    repBound N p k < 2 ^ (p * 2 ^ k) ∧
    ∀ n < N, (repBound N p k).testBit n = decide (n < p * 2 ^ k ∧ p ∣ n)
  | 0 => by
    constructor
    · simp only [repBound, Nat.pow_zero, Nat.mul_one]
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    · intro n _
      simp only [repBound, Nat.pow_zero, Nat.mul_one]
      cases n with
      | zero =>
        have h0 : 0 < p := by omega
        simp [h0]
      | succ m =>
        have h1 : ¬ (m + 1 < p ∧ p ∣ m + 1) := by
          rintro ⟨hlt, hd⟩
          have := Nat.le_of_dvd (Nat.succ_pos m) hd
          omega
        have htb : (1 : ℕ).testBit (m + 1) = false := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have h2 : 2 ≤ 2 ^ (m + 1) := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.div_eq_of_lt (by omega)]
          rfl
        simp [h1, htb]
  | k + 1 => by
    obtain ⟨hx, ht⟩ := repBound_spec hp k
    set x := repBound N p k
    set s := p * 2 ^ k
    have h2s : p * 2 ^ (k + 1) = 2 * s := by rw [Nat.pow_succ]; ring
    simp only [repBound]
    by_cases hs : s < N
    · rw [if_pos hs]
      constructor
      · rw [h2s]
        have hle : x + (x <<< s) < 2 ^ (2 * s) := by
          rw [Nat.shiftLeft_eq, Nat.two_mul, Nat.pow_add]
          have hx1 : x + 1 ≤ 2 ^ s := hx
          nlinarith [Nat.two_pow_pos s]
        exact lt_of_le_of_lt (Nat.mod_le _ _) hle
      · intro n hn
        rw [Nat.testBit_mod_two_pow, decide_eq_true hn, Bool.true_and, testBit_add_shiftLeft hx, h2s]
        by_cases hns : n < s
        · rw [if_pos hns, ht n hn]
          have h2 : n < 2 * s := by omega
          simp [hns, h2]
        · rw [if_neg hns, ht (n - s) (by omega)]
          have hps : p ∣ s := dvd_mul_right p (2 ^ k)
          have hsn : s ≤ n := by omega
          have hdvd : p ∣ n - s ↔ p ∣ n := Nat.dvd_sub_iff_left hsn hps
          have hlt : n - s < s ↔ n < 2 * s := by omega
          simp [hdvd, hlt]
    · rw [if_neg hs]
      constructor
      · rw [h2s]
        exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      · intro n hn
        rw [ht n hn, h2s]
        have h1 : n < s := by omega
        have h2 : n < 2 * s := by omega
        simp [h1, h2]

theorem multMask_testBit {N p n : ℕ} (hp : 1 ≤ p) (hN : N ≤ 2 ^ 18) (hn : n < N) :
    (multMask N p).testBit n = decide (p * p ≤ n ∧ p ∣ n) := by
  rw [multMask, Nat.testBit_mod_two_pow, decide_eq_true hn, Bool.true_and, Nat.testBit_shiftLeft]
  by_cases hle : p * p ≤ n
  · rw [decide_eq_true hle, Bool.true_and, (repBound_spec hp 18).2 (n - p * p) (by omega)]
    have hlt : n - p * p < p * 2 ^ 18 := by
      have : 1 * 2 ^ 18 ≤ p * 2 ^ 18 := Nat.mul_le_mul_right _ hp
      omega
    have hdvd : p ∣ n - p * p ↔ p ∣ n := Nat.dvd_sub_iff_left hle (dvd_mul_left p p)
    simp only [hle, true_and, hlt, hdvd]
  · simp [hle]

theorem sieveComp_testBit {N : ℕ} (hN : N ≤ 2 ^ 18) : ∀ (ps : List ℕ), (∀ p ∈ ps, 1 ≤ p) →
    ∀ n < N, (sieveComp N ps).testBit n = true ↔ n < 2 ∨ ∃ p ∈ ps, p * p ≤ n ∧ p ∣ n
  | [], _, n, _ => by
    simp only [sieveComp, List.not_mem_nil, false_and, exists_false, or_false]
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have : (3 : ℕ).testBit (m + 2) = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h4 : 4 ≤ 2 ^ (m + 2) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega)]
        rfl
      simp [this]
  | p :: ps, hps, n, hn => by
    simp only [sieveComp, Nat.testBit_or, Bool.or_eq_true]
    rw [multMask_testBit (hps p (List.mem_cons_self ..)) hN hn, decide_eq_true_eq,
      sieveComp_testBit hN ps (fun q hq => hps q (List.mem_cons_of_mem p hq)) n hn]
    constructor
    · rintro (h | h | ⟨q, hq, hqq⟩)
      · exact Or.inr ⟨p, List.mem_cons_self .., h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hqq⟩
    · rintro (h | ⟨q, hq, hqq⟩)
      · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl hqq
        · exact Or.inr (Or.inr ⟨q, hq, hqq⟩)

theorem primeMask_testBit {n : ℕ} (hn : n < 180504) :
    primeMask.testBit n = true ↔ n.Prime := by
  have hs := sieveComp_testBit (by norm_num : 180504 ≤ 2 ^ 18) smallPrimes
    (fun p hp => le_trans (by decide) (smallPrimes_ge_two p hp)) n hn
  have hcomp : (sieveComp 180504 smallPrimes).testBit n = true ↔ ¬ n.Prime := by
    rw [hs]
    constructor
    · rintro (h2 | ⟨p, hp, hpp, hd⟩)
      · intro hpr; have := hpr.two_le; omega
      · intro hpr
        have hp2 := smallPrimes_ge_two p hp
        rcases hpr.eq_one_or_self_of_dvd p hd with h1 | hself
        · omega
        · nlinarith
    · intro hnp
      by_cases h2 : n < 2
      · exact Or.inl h2
      · have hsq : n.minFac * n.minFac ≤ n := by
          simpa only [sq] using Nat.minFac_sq_le_self (by omega) hnp
        refine Or.inr ⟨n.minFac, ?_, hsq, Nat.minFac_dvd n⟩
        have hlt425 : n.minFac < 425 := by nlinarith
        exact smallPrimes_complete hlt425 (Nat.minFac_prime (by omega))
  rw [primeMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true hn, Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  rw [hcomp, not_not]

-- ============ PART 2: 8-BIT LANE PRIMITIVES & SWAR ============

def lane (x i : ℕ) : ℕ := (x >>> (8 * i)) % 256

theorem lane_lt (x i : ℕ) : lane x i < 256 := Nat.mod_lt _ (by decide)

theorem lane_zero (x : ℕ) : lane x 0 = x % 256 := by simp [lane]

theorem lane_succ (x i : ℕ) : lane x (i + 1) = lane (x / 256) i := by
  simp only [lane, Nat.shiftRight_eq_div_pow]
  rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, Nat.div_div_eq_div_mul,
    show (2 : ℕ) ^ 8 = 256 by decide]

theorem lane_testBit (x i k : ℕ) :
    (lane x i).testBit k = if k < 8 then x.testBit (8 * i + k) else false := by
  rw [lane, show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hk : k < 8 <;> simp [hk]

theorem lane_land (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, lane_testBit]
  by_cases hk : k < 8 <;> simp [hk]

theorem lane_shiftRight8 (x i : ℕ) : lane (x >>> 8) i = lane x (i + 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [lane_testBit, Nat.testBit_shiftRight]
  by_cases hk : k < 8 <;> simp [hk, show 8 + (8 * i + k) = 8 * (i + 1) + k by omega]

theorem lane_and_mask (x n i : ℕ) :
    lane (x &&& (2 ^ (8 * n) - 1)) i = if i < n then lane x i else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [lane_testBit, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · rw [if_pos hi, lane_testBit]
    by_cases hk : k < 8
    · rw [if_pos hk, if_pos hk, decide_eq_true (by omega), Bool.and_true]
    · rw [if_neg hk, if_neg hk]
  · rw [if_neg hi, Nat.zero_testBit]
    by_cases hk : k < 8
    · rw [if_pos hk, decide_eq_false (by omega), Bool.and_false]
    · rw [if_neg hk]

theorem lane_add_shiftLeft {a b n : ℕ} (ha : a < 2 ^ (8 * n)) (i : ℕ) :
    lane (a + (b <<< (8 * n))) i = if i < n then lane a i else lane b (i - n) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [lane_testBit, testBit_add_shiftLeft ha]
  by_cases hi : i < n
  · rw [if_pos hi, lane_testBit]
    by_cases hk : k < 8
    · rw [if_pos hk, if_pos hk, if_pos (by omega)]
    · rw [if_neg hk, if_neg hk]
  · rw [if_neg hi, lane_testBit]
    by_cases hk : k < 8
    · rw [if_pos hk, if_pos hk, if_neg (by omega), show 8 * i + k - 8 * n = 8 * (i - n) + k by omega]
    · rw [if_neg hk, if_neg hk]

theorem lane_eq_zero_of_lt {x n i : ℕ} (hx : x < 2 ^ (8 * n)) (hi : n ≤ i) :
    lane x i = 0 := by
  simp only [lane, Nat.shiftRight_eq_div_pow]
  have hle : 2 ^ (8 * n) ≤ 2 ^ (8 * i) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

theorem lane_shiftRight7_of_high {x : ℕ} (hx : ∀ j, lane x j = 0 ∨ lane x j = 128) (i : ℕ) :
    lane (x >>> 7) i = lane x i >>> 7 := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [lane_testBit, Nat.testBit_shiftRight]
  by_cases hk : k < 8
  · simp only [hk, ↓reduceIte]
    cases k with
    | zero =>
      simp [show 7 + 8 * i = 8 * i + 7 by omega]
    | succ m =>
      have hm7 : m < 7 := by omega
      have h8 : ¬ (7 + (m + 1) < 8) := by omega
      simp only [h8, ↓reduceIte]
      have hidx : 7 + (8 * i + (m + 1)) = 8 * (i + 1) + m := by omega
      rw [hidx]
      have hbit := lane_testBit x (i + 1) m
      rw [if_pos (by omega)] at hbit
      rw [← hbit]
      rcases hx (i + 1) with h0 | h128
      · simp [h0]
      · rw [h128]
        have : ∀ r < 7, (128 : ℕ).testBit r = false := by decide
        exact this m hm7
  · simp only [hk, ↓reduceIte]
    have h8 : ¬ (7 + k < 8) := by omega
    simp [h8]

theorem lane_add_of_lt : ∀ (i a b : ℕ), (∀ j, lane a j + lane b j < 256) →
    lane (a + b) i = lane a i + lane b i
  | 0, a, b, h => by
    have h0 := h 0
    simp only [lane_zero] at h0 ⊢
    omega
  | i + 1, a, b, h => by
    have h0 := h 0
    simp only [lane_zero] at h0
    have hdiv : (a + b) / 256 = a / 256 + b / 256 := by omega
    rw [lane_succ, lane_succ, lane_succ, hdiv]
    exact lane_add_of_lt i (a / 256) (b / 256) (fun j => by simpa only [lane_succ] using h (j + 1))

theorem lane_sub_of_le (b : ℕ) : ∀ (a : ℕ), (∀ j, lane b j ≤ lane a j) →
    b ≤ a ∧ ∀ i, lane (a - b) i = lane a i - lane b i := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a h
    by_cases hb : b = 0
    · subst hb
      exact ⟨Nat.zero_le _, fun i => by simp [lane]⟩
    · have hbdiv : b / 256 < b := Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)
      obtain ⟨hle_div, hsub_div⟩ := ih (b / 256) hbdiv (a / 256)
        (fun j => by simpa only [lane_succ] using h (j + 1))
      have h0 : b % 256 ≤ a % 256 := by simpa only [lane_zero] using h 0
      have hle : b ≤ a := by omega
      have hsub_eq : a - b = 256 * (a / 256 - b / 256) + (a % 256 - b % 256) := by omega
      refine ⟨hle, fun i => ?_⟩
      cases i with
      | zero =>
        simp only [lane_zero]
        omega
      | succ j =>
        rw [lane_succ, lane_succ, lane_succ,
          show (a - b) / 256 = a / 256 - b / 256 by omega]
        exact hsub_div j

def laneOnes (n : ℕ) : ℕ := (2 ^ (8 * n) - 1) / 255

theorem laneOnes_mul (n : ℕ) : 255 * laneOnes n = 2 ^ (8 * n) - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ (8 * n) := Nat.two_pow_pos (8 * n)
    have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add, show (2 : ℕ) ^ 8 = 256 by decide]
      ring
    have heq : 2 ^ (8 * (n + 1)) - 1 = 255 * (256 * laneOnes n + 1) := by omega
    rw [laneOnes, heq, Nat.mul_div_right _ (by decide)]

theorem laneOnes_succ (n : ℕ) : laneOnes (n + 1) = 256 * laneOnes n + 1 := by
  have h1 := laneOnes_mul (n + 1)
  have h0 := laneOnes_mul n
  have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
    rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add, show (2 : ℕ) ^ 8 = 256 by decide]
    ring
  have hpos : 1 ≤ 2 ^ (8 * n) := Nat.two_pow_pos (8 * n)
  omega

theorem lane_mul_laneOnes {c : ℕ} (hc : c < 256) : ∀ (n i : ℕ),
    lane (c * laneOnes n) i = if i < n then c else 0
  | 0, i => by simp [laneOnes, lane]
  | n + 1, i => by
    rw [laneOnes_succ, Nat.mul_add, Nat.mul_one, show c * (256 * laneOnes n) = 256 * (c * laneOnes n) by ring]
    cases i with
    | zero =>
      simp only [lane_zero, Nat.zero_lt_succ, ↓reduceIte]
      omega
    | succ j =>
      rw [lane_succ, show (256 * (c * laneOnes n) + c) / 256 = c * laneOnes n by omega,
        lane_mul_laneOnes hc n j]
      by_cases hj : j < n <;> simp [hj]

def swarStep (len : ℕ) (x : ℕ) : ℕ :=
  let n := len - 1
  let maskN := (2 ^ (8 * n)) - 1
  let a := x &&& maskN
  let b := x >>> 8
  let h := 128 * laneOnes n
  let d := (h + b) - a
  let sp := d &&& h
  let sn := h - sp
  let mp := sp - (sp >>> 7)
  let mn := sn - (sn >>> 7)
  (d &&& mp) + (sn - (d &&& mn))

def swarIter : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, len, x => swarIter k (len - 1) (swarStep len x)

theorem byte_and_128 : ∀ x < 256, (x &&& 128) = if 128 ≤ x then 128 else 0 := by decide +kernel
theorem byte_and_127 : ∀ x < 256, (x &&& 127) = x % 128 := by decide +kernel
theorem byte_and_253_le_two : ∀ x < 256, x &&& 253 = 0 → x ≤ 2 := by decide +kernel

theorem swar_lane_arith {a b : ℕ} (ha : a < 128) (hb : b < 128) :
    let d := 128 + b - a
    let sp := d &&& 128
    let sn := 128 - sp
    let mp := sp - (sp >>> 7)
    let mn := sn - (sn >>> 7)
    (d &&& mp) + (sn - (d &&& mn)) = Int.natAbs ((b : ℤ) - (a : ℤ)) ∧
    Int.natAbs ((b : ℤ) - (a : ℤ)) < 128 := by
  have hd_lt : 128 + b - a < 256 := by omega
  dsimp only
  rw [byte_and_128 _ hd_lt]
  by_cases hle : a ≤ b
  · have hge : 128 ≤ 128 + b - a := by omega
    rw [if_pos hge]
    have hshift : (128 : ℕ) >>> 7 = 1 := by decide
    simp only [hshift, Nat.sub_self, Nat.zero_shiftRight, Nat.and_zero]
    rw [show 128 - 1 = 127 by decide, byte_and_127 _ hd_lt]
    omega
  · have hlt : ¬ (128 ≤ 128 + b - a) := by omega
    rw [if_neg hlt]
    have hshift : (128 : ℕ) >>> 7 = 1 := by decide
    simp only [hshift, Nat.zero_shiftRight, Nat.sub_zero, Nat.and_zero, Nat.zero_add]
    rw [show 128 - 1 = 127 by decide, byte_and_127 _ hd_lt]
    omega

theorem swarStep_spec {len x : ℕ} (hx_lt : ∀ j < len, lane x j < 128)
    (hx_hi : ∀ j, len ≤ j → lane x j = 0) :
    (∀ j < len - 1, lane (swarStep len x) j = Int.natAbs ((lane x (j + 1) : ℤ) - (lane x j : ℤ)) ∧
      lane (swarStep len x) j < 128) ∧
    (∀ j, len - 1 ≤ j → lane (swarStep len x) j = 0) := by
  set n := len - 1
  set maskN := 2 ^ (8 * n) - 1
  set a := x &&& maskN
  set b := x >>> 8
  set h := 128 * laneOnes n
  set d := (h + b) - a
  set sp := d &&& h
  set sn := h - sp
  set mp := sp - (sp >>> 7)
  set mn := sn - (sn >>> 7)
  have hla : ∀ j, lane a j = if j < n then lane x j else 0 := fun j => lane_and_mask x n j
  have hlb : ∀ j, lane b j = lane x (j + 1) := fun j => lane_shiftRight8 x j
  have hlb_hi : ∀ j, n ≤ j → lane b j = 0 := fun j hj => by rw [hlb]; exact hx_hi (j + 1) (by omega)
  have hlb_lt : ∀ j, lane b j < 128 := fun j => by
    by_cases hj : j < n
    · rw [hlb]; exact hx_lt (j + 1) (by omega)
    · rw [hlb_hi j (by omega)]; decide
  have hlh : ∀ j, lane h j = if j < n then 128 else 0 := fun j => lane_mul_laneOnes (by decide) n j
  have hlhb : ∀ j, lane (h + b) j = lane h j + lane b j := fun j =>
    lane_add_of_lt j h b (fun k => by have := hlh k; have := hlb_lt k; split_ifs at * <;> omega)
  have hld : ∀ j, lane d j = lane h j + lane b j - lane a j := by
    have hsub := (lane_sub_of_le a (h + b) (fun k => by
      rw [hlhb k, hlh k, hla k]; split_ifs with hk
      · have := hx_lt k (by omega); omega
      · omega)).2
    intro j; rw [hsub j, hlhb j]
  have hlsp : ∀ j, lane sp j = lane d j &&& lane h j := fun j => lane_land d h j
  have hlsp_vals : ∀ j, lane sp j = 0 ∨ lane sp j = 128 := by
    intro j; rw [hlsp j, hlh j]
    split_ifs
    · rw [byte_and_128 _ (lane_lt d j)]; split_ifs <;> simp
    · simp
  have hlsn : ∀ j, lane sn j = lane h j - lane sp j :=
    (lane_sub_of_le sp h (fun k => by
      rw [hlsp k, hlh k]; split_ifs
      · rw [byte_and_128 _ (lane_lt d k)]; split_ifs <;> omega
      · simp)).2
  have hlsn_vals : ∀ j, lane sn j = 0 ∨ lane sn j = 128 := by
    intro j; rw [hlsn j, hlh j]
    rcases hlsp_vals j with h0 | h128 <;> split_ifs <;> omega
  have hlmp : ∀ j, lane mp j = lane sp j - (lane sp j >>> 7) := by
    have hsub := (lane_sub_of_le (sp >>> 7) sp (fun k => by
      rw [lane_shiftRight7_of_high hlsp_vals k]
      rcases hlsp_vals k with h0 | h128
      · rw [h0]; decide
      · rw [h128]; decide)).2
    intro j; rw [hsub j, lane_shiftRight7_of_high hlsp_vals j]
  have hlmn : ∀ j, lane mn j = lane sn j - (lane sn j >>> 7) := by
    have hsub := (lane_sub_of_le (sn >>> 7) sn (fun k => by
      rw [lane_shiftRight7_of_high hlsn_vals k]
      rcases hlsn_vals k with h0 | h128
      · rw [h0]; decide
      · rw [h128]; decide)).2
    intro j; rw [hsub j, lane_shiftRight7_of_high hlsn_vals j]
  have hldmp : ∀ j, lane (d &&& mp) j = lane d j &&& lane mp j := fun j => lane_land d mp j
  have hldmn : ∀ j, lane (d &&& mn) j = lane d j &&& lane mn j := fun j => lane_land d mn j
  have hlneg : ∀ j, lane (sn - (d &&& mn)) j = lane sn j - (lane d j &&& lane mn j) := by
    have hsub := (lane_sub_of_le (d &&& mn) sn (fun k => by
      rw [hldmn k, hlmn k]
      rcases hlsn_vals k with h0 | h128
      · rw [h0]; simp
      · rw [h128, show (128 : ℕ) - (128 >>> 7) = 127 by decide, byte_and_127 _ (lane_lt d k)]
        omega)).2
    intro j; rw [hsub j, hldmn j]
  have hlres : ∀ j, lane (swarStep len x) j =
      (lane d j &&& lane mp j) + (lane sn j - (lane d j &&& lane mn j)) := by
    have hadd := fun j => lane_add_of_lt j (d &&& mp) (sn - (d &&& mn)) (fun k => by
      rw [hldmp k, hlneg k, hlmp k, hlmn k, hlsn k, hlh k]
      by_cases hk : k < n
      · rw [if_pos hk]
        rcases hlsp_vals k with h0 | h128
        · rw [h0]; simp; omega
        · rw [h128, show (128 : ℕ) - (128 >>> 7) = 127 by decide, byte_and_127 _ (lane_lt d k)]
          simp; omega
      · rw [if_neg hk]
        have hsp0 : lane sp k = 0 := by rw [hlsp k, hlh k, if_neg hk]; simp
        simp [hsp0])
    intro j
    show lane ((d &&& mp) + (sn - (d &&& mn))) j = _
    rw [hadd j, hldmp j, hlneg j]
  constructor
  · intro j hj
    rw [hlres j, hlmp j, hlmn j, hlsn j, hlsp j, hld j, hlh j, if_pos hj, hla j, if_pos hj, hlb j]
    obtain ⟨heq, hlt⟩ := swar_lane_arith (hx_lt j (by omega)) (hx_lt (j + 1) (by omega))
    exact ⟨heq, heq ▸ hlt⟩
  · intro j hj
    have hnot : ¬ j < n := by omega
    rw [hlres j, hlmp j, hlmn j, hlsn j, hlsp j, hld j, hlh j, if_neg hnot]
    simp

theorem badMask_sound {x n : ℕ} (h : x &&& (253 * laneOnes n) = 0) :
    ∀ j < n, lane x j ≤ 2 := by
  intro j hj
  have h0 : lane (x &&& (253 * laneOnes n)) j = 0 := by rw [h]; simp [lane]
  rw [lane_land, lane_mul_laneOnes (by decide), if_pos hj] at h0
  exact byte_and_253_le_two (lane x j) (lane_lt x j) h0

-- ============ PART 3: ODD-PRIME SCANNER SOUNDNESS ============

def scanOddLeaf (base : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | 0, _, cnt, prev, acc, nd => (cnt, prev, acc, nd)
  | m + 1, mask, cnt, prev, acc, nd =>
    if mask == 0 then (cnt, prev, acc, nd)
    else
      let bit := mask &&& 1
      let mask2 := mask >>> 2
      if bit == 1 then
        if cnt &&& 1 == 1 then
          if cnt == 1 then
            scanOddLeaf (base + 2) m mask2 (cnt + 1) base acc nd
          else
            let diff := base - prev
            if diff < 128 then
              scanOddLeaf (base + 2) m mask2 (cnt + 1) base (acc + (diff <<< (8 * nd))) (nd + 1)
            else
              (0, 0, 0, 0)
        else
          scanOddLeaf (base + 2) m mask2 (cnt + 1) prev acc nd
      else
        scanOddLeaf (base + 2) m mask2 cnt prev acc nd

def scanOddTree : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | 0, base, m, mask, cnt, prev => scanOddLeaf base m mask cnt prev 0 0
  | d + 1, base, m, mask, cnt, prev =>
    if mask == 0 then (cnt, prev, 0, 0)
    else
      let half := m / 2
      let lo := mask % (2 ^ (2 * half))
      let hi := mask >>> (2 * half)
      let (c1, p1, a1, n1) := scanOddTree d base half lo cnt prev
      if c1 == 0 then (0, 0, 0, 0)
      else
        let (c2, p2, a2, n2) := scanOddTree d (base + 2 * half) (m - half) hi c1 p1
        (c2, p2, a1 + (a2 <<< (8 * n1)), n1 + n2)

theorem not_prime_of_even_ge_four {n : ℕ} (h4 : 4 ≤ n) (he : n % 2 = 0) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega

theorem count_add_two_odd {base : ℕ} (h3 : 3 ≤ base) (hodd : base % 2 = 1) :
    Nat.count Nat.Prime (base + 2) = Nat.count Nat.Prime base + if base.Prime then 1 else 0 := by
  rw [show base + 2 = (base + 1) + 1 by omega, Nat.count_succ, Nat.count_succ]
  have hnp : ¬ (base + 1).Prime := not_prime_of_even_ge_four (by omega) (by omega)
  simp [hnp]

theorem count_add_two_mul_of_no_primes {base : ℕ} (h3 : 3 ≤ base) (hodd : base % 2 = 1) :
    ∀ m, (∀ k < m, ¬ (base + 2 * k).Prime) →
      Nat.count Nat.Prime (base + 2 * m) = Nat.count Nat.Prime base
  | 0, _ => by simp
  | m + 1, h => by
    rw [show base + 2 * (m + 1) = (base + 2 * m) + 2 by omega,
      count_add_two_odd (by omega) (by omega)]
    have hnp : ¬ (base + 2 * m).Prime := h m (Nat.lt_succ_self m)
    rw [if_neg hnp, Nat.add_zero]
    exact count_add_two_mul_of_no_primes h3 hodd m (fun k hk => h k (by omega))

theorem count_three : Nat.count Nat.Prime 3 = 1 := by
  rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]
  simp [Nat.prime_two, Nat.not_prime_zero, Nat.not_prime_one]

theorem count_ge_one_of_ge_three {base : ℕ} (h3 : 3 ≤ base) : 1 ≤ Nat.count Nat.Prime base := by
  have h := Nat.count_monotone Nat.Prime h3
  rw [count_three] at h
  exact h

theorem and_one_eq_one_iff_testBit_zero (n : ℕ) : (n &&& 1) = 1 ↔ n.testBit 0 = true := by
  simp [Nat.and_one_is_mod, Nat.testBit_zero]

theorem add_shiftLeft_lt {a b s t : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ t) :
    a + (b <<< s) < 2 ^ (s + t) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  have hb1 : b + 1 ≤ 2 ^ t := hb
  nlinarith [Nat.two_pow_pos s]

theorem scanOddLeaf_sound : ∀ (m base mask cnt prev acc nd off : ℕ),
    3 ≤ base → base % 2 = 1 →
    (∀ k < m, mask.testBit (2 * k) = true ↔ (base + 2 * k).Prime) →
    cnt = Nat.count Nat.Prime base →
    (2 ≤ cnt → prev = Nat.nth Nat.Prime (2 * (cnt / 2) - 1)) →
    acc < 2 ^ (8 * nd) →
    off + nd = cnt / 2 - 1 →
    (∀ j < nd, lane acc j < 128 ∧
      lane acc j = Nat.nth Nat.Prime (2 * (off + j) + 3) - Nat.nth Nat.Prime (2 * (off + j) + 1)) →
    let r := scanOddLeaf base m mask cnt prev acc nd
    r.1 ≠ 0 →
    r.1 = Nat.count Nat.Prime (base + 2 * m) ∧
    (2 ≤ r.1 → r.2.1 = Nat.nth Nat.Prime (2 * (r.1 / 2) - 1)) ∧
    r.2.2.1 < 2 ^ (8 * r.2.2.2) ∧
    off + r.2.2.2 = r.1 / 2 - 1 ∧
    (∀ j < r.2.2.2, lane r.2.2.1 j < 128 ∧
      lane r.2.2.1 j = Nat.nth Nat.Prime (2 * (off + j) + 3) - Nat.nth Nat.Prime (2 * (off + j) + 1))
  | 0, base, mask, cnt, prev, acc, nd, off, _, _, _, hcnt, hprev, hacc_lt, hoff, hacc, _ => by
    simp only [scanOddLeaf, Nat.mul_zero, Nat.add_zero]
    exact ⟨hcnt, hprev, hacc_lt, hoff, hacc⟩
  | m + 1, base, mask, cnt, prev, acc, nd, off, h3, hodd, hmask, hcnt, hprev, hacc_lt, hoff, hacc, hr0 => by
    simp only [scanOddLeaf] at hr0 ⊢
    by_cases hmz : mask = 0
    · simp only [hmz, beq_self_eq_true, ↓reduceIte] at hr0 ⊢
      have hnp : ∀ k < m + 1, ¬ (base + 2 * k).Prime := fun k hk => by
        rw [← hmask k hk, hmz]; simp
      rw [count_add_two_mul_of_no_primes h3 hodd (m + 1) hnp]
      exact ⟨hcnt, hprev, hacc_lt, hoff, hacc⟩
    · have hmz_b : (mask == 0) = false := beq_false_of_ne hmz
      simp only [hmz_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
      have hmask2 : ∀ k < m, (mask >>> 2).testBit (2 * k) = true ↔ (base + 2 + 2 * k).Prime := by
        intro k hk
        rw [Nat.testBit_shiftRight, show 2 + 2 * k = 2 * (k + 1) by omega,
          hmask (k + 1) (by omega), show base + 2 + 2 * k = base + 2 * (k + 1) by omega]
      have hbit0 : (mask &&& 1 = 1) ↔ base.Prime := by
        rw [and_one_eq_one_iff_testBit_zero]
        simpa using hmask 0 (Nat.zero_lt_succ m)
      have hcnt1 : 1 ≤ cnt := by rw [hcnt]; exact count_ge_one_of_ge_three h3
      have hbase_step : base + 2 * (m + 1) = (base + 2) + 2 * m := by omega
      by_cases hbit : mask &&& 1 = 1
      · have hbit_b : ((mask &&& 1) == 1) = true := beq_iff_eq.mpr hbit
        simp only [hbit_b, ↓reduceIte] at hr0 ⊢
        have hpr : base.Prime := hbit0.mp hbit
        have hcnt' : cnt + 1 = Nat.count Nat.Prime (base + 2) := by
          rw [count_add_two_odd h3 hodd, if_pos hpr, hcnt]
        have hnth : Nat.nth Nat.Prime cnt = base := by
          rw [hcnt, Nat.nth_count hpr]
        by_cases hcodd : cnt &&& 1 = 1
        · have hcodd_b : ((cnt &&& 1) == 1) = true := beq_iff_eq.mpr hcodd
          simp only [hcodd_b, ↓reduceIte] at hr0 ⊢
          have hcm : cnt % 2 = 1 := by rwa [Nat.and_one_is_mod] at hcodd
          by_cases hc1 : cnt = 1
          · have hc1_b : (cnt == 1) = true := beq_iff_eq.mpr hc1
            simp only [hc1_b, ↓reduceIte] at hr0 ⊢
            rw [hbase_step]
            apply scanOddLeaf_sound m (base + 2) (mask >>> 2) (cnt + 1) base acc nd off
              (by omega) (by omega) hmask2 hcnt'
            · intro _
              rw [hc1] at hnth ⊢
              exact hnth.symm
            · exact hacc_lt
            · omega
            · exact hacc
            · exact hr0
          · have hc1_b : (cnt == 1) = false := beq_false_of_ne hc1
            simp only [hc1_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
            by_cases hdiff : base - prev < 128
            · simp only [hdiff, ↓reduceIte] at hr0 ⊢
              rw [hbase_step]
              have hacc_lt' : acc + ((base - prev) <<< (8 * nd)) < 2 ^ (8 * (nd + 1)) := by
                rw [show 8 * (nd + 1) = 8 * nd + 8 by omega]
                exact add_shiftLeft_lt hacc_lt (by omega)
              apply scanOddLeaf_sound m (base + 2) (mask >>> 2) (cnt + 1) base
                (acc + ((base - prev) <<< (8 * nd))) (nd + 1) off
                (by omega) (by omega) hmask2 hcnt'
              · intro _
                have hidx : 2 * ((cnt + 1) / 2) - 1 = cnt := by omega
                rw [hidx, hnth]
              · exact hacc_lt'
              · omega
              · intro j hj
                rw [lane_add_shiftLeft hacc_lt j]
                by_cases hjn : j < nd
                · rw [if_pos hjn]; exact hacc j hjn
                · rw [if_neg hjn]
                  have hjnd : j = nd := by omega
                  rw [hjnd, Nat.sub_self, lane_zero, Nat.mod_eq_of_lt (by omega)]
                  refine ⟨hdiff, ?_⟩
                  have hp_eq : prev = Nat.nth Nat.Prime (2 * (off + nd) + 1) := by
                    have h2 : 2 ≤ cnt := by omega
                    rw [hprev h2]
                    congr 1; omega
                  have hb_eq : base = Nat.nth Nat.Prime (2 * (off + nd) + 3) := by
                    rw [← hnth]
                    congr 1; omega
                  rw [hp_eq, hb_eq]
              · exact hr0
            · simp only [hdiff, ↓reduceIte] at hr0
              exact (hr0 rfl).elim
        · have hcodd_b : ((cnt &&& 1) == 1) = false := beq_false_of_ne hcodd
          simp only [hcodd_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
          have hcm : cnt % 2 = 0 := by
            rw [Nat.and_one_is_mod] at hcodd; omega
          rw [hbase_step]
          apply scanOddLeaf_sound m (base + 2) (mask >>> 2) (cnt + 1) prev acc nd off
            (by omega) (by omega) hmask2 hcnt'
          · intro _
            have h2 : 2 ≤ cnt := by omega
            have hdiv : (cnt + 1) / 2 = cnt / 2 := by omega
            rw [hdiv]; exact hprev h2
          · exact hacc_lt
          · omega
          · exact hacc
          · exact hr0
      · have hbit_b : ((mask &&& 1) == 1) = false := beq_false_of_ne hbit
        simp only [hbit_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
        have hnp : ¬ base.Prime := fun hp => hbit (hbit0.mpr hp)
        have hcnt' : cnt = Nat.count Nat.Prime (base + 2) := by
          rw [count_add_two_odd h3 hodd, if_neg hnp, Nat.add_zero, hcnt]
        rw [hbase_step]
        exact scanOddLeaf_sound m (base + 2) (mask >>> 2) cnt prev acc nd off
          (by omega) (by omega) hmask2 hcnt' hprev hacc_lt hoff hacc hr0

theorem scanOddTree_sound : ∀ (d base m mask cnt prev : ℕ),
    3 ≤ base → base % 2 = 1 →
    (∀ k < m, mask.testBit (2 * k) = true ↔ (base + 2 * k).Prime) →
    cnt = Nat.count Nat.Prime base →
    (2 ≤ cnt → prev = Nat.nth Nat.Prime (2 * (cnt / 2) - 1)) →
    let r := scanOddTree d base m mask cnt prev
    r.1 ≠ 0 →
    r.1 = Nat.count Nat.Prime (base + 2 * m) ∧
    (2 ≤ r.1 → r.2.1 = Nat.nth Nat.Prime (2 * (r.1 / 2) - 1)) ∧
    r.2.2.1 < 2 ^ (8 * r.2.2.2) ∧
    (cnt / 2 - 1) + r.2.2.2 = r.1 / 2 - 1 ∧
    (∀ j < r.2.2.2, lane r.2.2.1 j < 128 ∧
      lane r.2.2.1 j = Nat.nth Nat.Prime (2 * ((cnt / 2 - 1) + j) + 3) -
        Nat.nth Nat.Prime (2 * ((cnt / 2 - 1) + j) + 1))
  | 0, base, m, mask, cnt, prev, h3, hodd, hmask, hcnt, hprev, hr0 => by
    exact scanOddLeaf_sound m base mask cnt prev 0 0 (cnt / 2 - 1)
      h3 hodd hmask hcnt hprev (by decide) (by omega) (fun j hj => by omega) hr0
  | d + 1, base, m, mask, cnt, prev, h3, hodd, hmask, hcnt, hprev, hr0 => by
    simp only [scanOddTree] at hr0 ⊢
    by_cases hmz : mask = 0
    · simp only [hmz, beq_self_eq_true, ↓reduceIte] at hr0 ⊢
      have hnp : ∀ k < m, ¬ (base + 2 * k).Prime := fun k hk => by
        rw [← hmask k hk, hmz]; simp
      rw [count_add_two_mul_of_no_primes h3 hodd m hnp]
      exact ⟨hcnt, hprev, by decide, by omega, fun j hj => by omega⟩
    · have hmz_b : (mask == 0) = false := beq_false_of_ne hmz
      simp only [hmz_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
      set half := m / 2
      set lo := mask % (2 ^ (2 * half))
      set hi := mask >>> (2 * half)
      have hlo : ∀ k < half, lo.testBit (2 * k) = true ↔ (base + 2 * k).Prime := by
        intro k hk
        rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
        exact hmask k (by omega)
      have hhi : ∀ k < m - half, hi.testBit (2 * k) = true ↔ (base + 2 * half + 2 * k).Prime := by
        intro k hk
        rw [Nat.testBit_shiftRight, show 2 * half + 2 * k = 2 * (half + k) by omega,
          hmask (half + k) (by omega), show base + 2 * half + 2 * k = base + 2 * (half + k) by omega]
      generalize hr1 : scanOddTree d base half lo cnt prev = r1 at hr0 ⊢
      obtain ⟨c1, p1, a1, n1⟩ := r1
      by_cases hc1z : c1 = 0
      · have hc1z_b : (c1 == 0) = true := beq_iff_eq.mpr hc1z
        simp only [hc1z_b, ↓reduceIte] at hr0
        exact (hr0 rfl).elim
      · have hc1z_b : (c1 == 0) = false := beq_false_of_ne hc1z
        simp only [hc1z_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
        have hspec1 := scanOddTree_sound d base half lo cnt prev h3 hodd hlo hcnt hprev
        rw [hr1] at hspec1
        simp only at hspec1
        obtain ⟨hc1, hp1, ha1, hn1, hl1⟩ := hspec1 hc1z
        generalize hr2 : scanOddTree d (base + 2 * half) (m - half) hi c1 p1 = r2 at hr0 ⊢
        obtain ⟨c2, p2, a2, n2⟩ := r2
        have hspec2 := scanOddTree_sound d (base + 2 * half) (m - half) hi c1 p1
          (by omega) (by omega) hhi hc1 hp1
        rw [hr2] at hspec2
        simp only at hspec2 hr0 ⊢
        obtain ⟨hc2, hp2, ha2, hn2, hl2⟩ := hspec2 hr0
        have hhalf : half ≤ m := Nat.div_le_self m 2
        refine ⟨?_, hp2, ?_, ?_, ?_⟩
        · rw [hc2]; congr 1; omega
        · rw [show 8 * (n1 + n2) = 8 * n1 + 8 * n2 by omega]
          exact add_shiftLeft_lt ha1 ha2
        · omega
        · intro j hj
          rw [lane_add_shiftLeft ha1 j]
          by_cases hjn : j < n1
          · rw [if_pos hjn]; exact hl1 j hjn
          · rw [if_neg hjn]
            have h2 := hl2 (j - n1) (by omega)
            have hidx : (c1 / 2 - 1) + (j - n1) = (cnt / 2 - 1) + j := by omega
            simpa only [hidx] using h2

def Row1Seg (off len x : ℕ) : Prop :=
  x < 2 ^ (8 * len) ∧
  ∀ j < len, lane x j < 128 ∧
    lane x j = Nat.nth Nat.Prime (2 * (off + j) + 3) - Nat.nth Nat.Prime (2 * (off + j) + 1)

theorem row1_eq_g {x : ℕ} (hx : Row1Seg 0 8191 x) :
    (∀ j < 8191, (lane x j : ℤ) = OMA.S_oeis_a358692.g 1 (j + 1) ∧ lane x j < 128) ∧
    (∀ j, 8191 ≤ j → lane x j = 0) := by
  refine ⟨fun j hj => ?_, fun j hj => lane_eq_zero_of_lt hx.1 hj⟩
  obtain ⟨hlt, heq⟩ := hx.2 j hj
  simp only [Nat.zero_add] at heq
  refine ⟨?_, hlt⟩
  rw [heq]
  have hs1 : OMA.S_oeis_a358692.s (j + 1) = (Nat.nth Nat.Prime (2 * j + 1) : ℤ) := by
    simp only [OMA.S_oeis_a358692.s, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 2
  have hs2 : OMA.S_oeis_a358692.s (j + 2) = (Nat.nth Nat.Prime (2 * j + 3) : ℤ) := by
    simp only [OMA.S_oeis_a358692.s, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    congr 2
  have hmono : Nat.nth Nat.Prime (2 * j + 1) < Nat.nth Nat.Prime (2 * j + 3) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  change ((Nat.nth Nat.Prime (2 * j + 3) - Nat.nth Nat.Prime (2 * j + 1) : ℕ) : ℤ) =
    |OMA.S_oeis_a358692.s (j + 2) - OMA.S_oeis_a358692.s (j + 1)|
  rw [hs1, hs2, Nat.cast_sub (le_of_lt hmono), abs_of_nonneg (by omega)]

theorem swarIter_eq_g : ∀ (k r len x : ℕ),
    (∀ j < len, (lane x j : ℤ) = OMA.S_oeis_a358692.g (r + 1) (j + 1) ∧ lane x j < 128) →
    (∀ j, len ≤ j → lane x j = 0) →
    ∀ j < len - k, (lane (swarIter k len x) j : ℤ) = OMA.S_oeis_a358692.g (r + k + 1) (j + 1)
  | 0, r, len, x, hx, _, j, hj => by
    simpa [swarIter] using (hx j (by omega)).1
  | k + 1, r, len, x, hx, hhi, j, hj => by
    obtain ⟨hstep, hstep_hi⟩ := swarStep_spec (fun i hi => (hx i hi).2) hhi
    have hstep_g : ∀ i < len - 1,
        (lane (swarStep len x) i : ℤ) = OMA.S_oeis_a358692.g (r + 1 + 1) (i + 1) ∧
        lane (swarStep len x) i < 128 := by
      intro i hi
      obtain ⟨heq, hlt⟩ := hstep i hi
      refine ⟨?_, hlt⟩
      rw [heq]
      have h0 := (hx i (by omega)).1
      have h1 := (hx (i + 1) (by omega)).1
      change (Int.natAbs ((lane x (i + 1) : ℤ) - (lane x i : ℤ)) : ℤ) =
        |OMA.S_oeis_a358692.g (r + 1) (i + 2) - OMA.S_oeis_a358692.g (r + 1) (i + 1)|
      rw [h0, h1, Int.natCast_natAbs]
    have hres := swarIter_eq_g k (r + 1) (len - 1) (swarStep len x) hstep_g hstep_hi j (by omega)
    rw [swarIter, hres]
    congr 1; omega

-- The scan starts just after the prime 2. Its last tested odd number is
-- 3 + 2 * 90250 = 180503. A zero count signals a failed lane-width check.
def scanned := scanOddTree 11 3 90251 (primeMask >>> 3) 1 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem verified : scanned.1 ≠ 0 ∧ scanned.2.2.2 = 8191 ∧
    swarIter 96 8191 scanned.2.2.1 &&& (253 * laneOnes 8095) = 0 := by
  decide +kernel

theorem row1_seg : Row1Seg 0 8191 scanned.2.2.1 := by
  have mask : ∀ k < 90251, (primeMask >>> 3).testBit (2 * k) = true ↔
      (3 + 2 * k).Prime := by
    intro k hk
    rw [Nat.testBit_shiftRight]
    exact primeMask_testBit (by omega)
  have spec := scanOddTree_sound 11 3 90251 (primeMask >>> 3) 1 0
    (by decide) (by decide) mask count_three.symm (by omega) verified.1
  rw [← verified.2.1]
  unfold scanned
  exact ⟨spec.2.2.1, spec.2.2.2.2⟩

theorem solution_aux : OMA.R_oeis_a358692_R1_H3_R1.H1 := by
  intro j hj
  obtain ⟨hr1, hr1_hi⟩ := row1_eq_g row1_seg
  have h97 := swarIter_eq_g 96 0 8191 scanned.2.2.1 hr1 hr1_hi j (by omega)
  have hle := badMask_sound verified.2.2 j (by omega)
  have hcast : (lane (swarIter 96 8191 scanned.2.2.1) j : ℤ) ≤ 2 := by exact_mod_cast hle
  simpa only [Nat.zero_add] using h97 ▸ hcast

end OMA.OeisA358692R1H3R1H1

theorem OMA.solution : OMA.R_oeis_a358692_R1_H3_R1.H1 := by
  exact OMA.OeisA358692R1H3R1H1.solution_aux

