import OMAReductions.R_oeis_a237260_R1_H2_R1

/-!
# Proof of `oeis-a237260.R1.H2.R1.H1`

We prove that `a 3001 < √(6 * 3001) * log (3 * 3001)` by exhibiting the witness `m = 6`:
- `prime 6 = 13` and `prime 13 = 41`, so `prime (prime 6) + 2 = 43` is prime;
- `prime 2995 = 27407`, verified via a geometric-series Eratosthenes sieve bitmask up to `27410`
  together with a 4-stage SWAR parallel popcount modulo `2^16 - 1`;
- `27407 + 2 = 27409` is also prime by the same sieve;
- hence `a 3001 ≤ 6 < 100 * 1 ≤ √(6 * 3001) * log (3 * 3001)`.
-/

namespace OMA.P_oeis_a237260_R1_H2_R1_H1

open OMA.S_oeis_a237260

private def geomMask (step count : ℕ) : ℕ :=
  ((1 <<< (step * count)) - 1) / ((1 <<< step) - 1)

private def baseSum (w : ℕ) (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, f j * 2 ^ (w * j)

private def swarMask (w m : ℕ) : ℕ :=
  ((1 <<< w) - 1) * geomMask (2 * w) m

private def swarStep (w m x : ℕ) : ℕ :=
  (x &&& swarMask w m) + ((x >>> w) &&& swarMask w m)

private def sieveMask (N B : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun j acc =>
      let d := j + 2
      acc ||| (geomMask d (N / d - 1) <<< (2 * d))) B

private def primeMask (M N B : ℕ) : ℕ :=
  let R := ((1 <<< M) - 1) <<< 2
  R ^^^ ((sieveMask N B) &&& R)

private def swarPopcount (K x : ℕ) : ℕ :=
  let x1 := swarStep 1 (8 * K) x
  let x2 := swarStep 2 (4 * K) x1
  let x3 := swarStep 4 (2 * K) x2
  let x4 := swarStep 8 K x3
  x4 % 65535

private lemma testBit_eq_false_of_lt_two_pow {x w j : ℕ} (hx : x < 2 ^ w) (hj : w ≤ j) :
    x.testBit j = false := by
  have hlt : x < 2 ^ j := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
  simp

private lemma testBit_two_pow_sub_one (w r : ℕ) :
    (2 ^ w - 1).testBit r = decide (r < w) := by
  by_cases hr : r < w
  · simp only [hr, decide_true]
    have hdiv : (2 ^ w - 1) / 2 ^ r = 2 ^ (w - r) - 1 := by
      have hmul : 2 ^ w = 2 ^ r * 2 ^ (w - r) := by
        rw [← pow_add, Nat.add_sub_of_le hr.le]
      have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
      have hle : 2 ^ r ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hr.le
      have heq : 2 ^ w - 1 = 2 ^ r * (2 ^ (w - r) - 1) + (2 ^ r - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← hmul]
        omega
      rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : 2 ^ r - 1 < 2 ^ r), add_zero]
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    have h2 : 2 ≤ 2 ^ (w - r) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (w - r) := Nat.pow_le_pow_right (by decide) (by omega)
    have heven : 2 ∣ 2 ^ (w - r) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w - r ≠ 0)
      rw [hk, pow_succ']
      exact dvd_mul_right 2 _
    obtain ⟨m, hm⟩ := heven
    rw [hm]
    have : (2 * m - 1) % 2 = 1 := by omega
    simp [this]
  · simp only [hr, decide_false]
    have hlt : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) (by decide)
    exact testBit_eq_false_of_lt_two_pow hlt (by omega)

private lemma baseSum_lt {w : ℕ} {f : ℕ → ℕ} {N : ℕ} (hf : ∀ j < N, f j < 2 ^ w) :
    baseSum w f N < 2 ^ (w * N) := by
  induction N with
  | zero => simp [baseSum]
  | succ N ih =>
    unfold baseSum at ih ⊢
    rw [Finset.sum_range_succ]
    have hprev := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hlast : f N + 1 ≤ 2 ^ w := hf N (Nat.lt_succ_self N)
    calc
      (∑ j ∈ Finset.range N, f j * 2 ^ (w * j)) + f N * 2 ^ (w * N)
        < 2 ^ (w * N) + f N * 2 ^ (w * N) := Nat.add_lt_add_right hprev _
      _ = (f N + 1) * 2 ^ (w * N) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * N) := Nat.mul_le_mul_right _ hlast
      _ = 2 ^ (w * (N + 1)) := by rw [← pow_add, mul_add, mul_one, add_comm]

private lemma testBit_baseSum {w : ℕ} (hw : 0 < w) {f : ℕ → ℕ} {N : ℕ}
    (hf : ∀ j < N, f j < 2 ^ w) (i : ℕ) :
    (baseSum w f N).testBit i = if i / w < N then (f (i / w)).testBit (i % w) else false := by
  induction N with
  | zero => simp [baseSum]
  | succ N ih =>
    have hprev_lt : baseSum w f N < 2 ^ (w * N) :=
      baseSum_lt (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hstep : baseSum w f (N + 1) = 2 ^ (w * N) * f N + baseSum w f N := by
      unfold baseSum
      rw [Finset.sum_range_succ, add_comm, mul_comm]
    rw [hstep, Nat.testBit_two_pow_mul_add (f N) hprev_lt]
    by_cases hlt : i < w * N
    · rw [if_pos hlt]
      have hq : i / w < N := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [mul_comm] using hlt)
      rw [ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)), if_pos hq, if_pos (Nat.lt_succ_of_lt hq)]
    · rw [if_neg hlt]
      have hge : w * N ≤ i := Nat.le_of_not_lt hlt
      have hqge : N ≤ i / w := (Nat.le_div_iff_mul_le hw).mpr (by simpa [mul_comm] using hge)
      by_cases hq : i / w < N + 1
      · rw [if_pos hq]
        have hqeq : i / w = N := by omega
        have hrem : i - w * N = i % w := by
          have hdm := Nat.div_add_mod i w
          rw [hqeq] at hdm
          omega
        rw [hqeq, hrem]
      · rw [if_neg hq]
        have hqgt : N + 1 ≤ i / w := Nat.le_of_not_lt hq
        have hsub : w ≤ i - w * N := by
          have hdm := Nat.div_add_mod i w
          have hmul : w * (N + 1) ≤ w * (i / w) := Nat.mul_le_mul_left w hqgt
          rw [Nat.mul_add, mul_one] at hmul
          omega
        exact testBit_eq_false_of_lt_two_pow (hf N (Nat.lt_succ_self N)) hsub

private lemma geomMask_mul_add_one (step count : ℕ) :
    (2 ^ step - 1) * baseSum step (fun _ => 1) count + 1 = 2 ^ (step * count) := by
  induction count with
  | zero => simp [baseSum]
  | succ k ih =>
    unfold baseSum at ih ⊢
    rw [Finset.sum_range_succ, one_mul, mul_add]
    have h1 : 1 ≤ 2 ^ step := Nat.one_le_two_pow
    have h2 : (2 ^ step - 1) * 2 ^ (step * k) + 2 ^ (step * k) = 2 ^ (step * (k + 1)) := by
      have h3 : (2 ^ step - 1 + 1) * 2 ^ (step * k) = 2 ^ (step * (k + 1)) := by
        rw [Nat.sub_add_cancel h1, ← pow_add, show step + step * k = step * (k + 1) by ring]
      linarith
    omega

private lemma geomMask_eq_baseSum {step : ℕ} (hs : 0 < step) (count : ℕ) :
    geomMask step count = baseSum step (fun _ => 1) count := by
  unfold geomMask
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  have hmul := geomMask_mul_add_one step count
  have hpos : 0 < 2 ^ step - 1 := by
    have : 2 ≤ 2 ^ step := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ step := Nat.pow_le_pow_right (by decide) hs
    omega
  have hsub : 2 ^ (step * count) - 1 = (2 ^ step - 1) * baseSum step (fun _ => 1) count := by
    omega
  rw [hsub, Nat.mul_div_cancel_left _ hpos]

private lemma swarMask_eq_baseSum {w : ℕ} (hw : 0 < w) (m : ℕ) :
    swarMask w m = baseSum (2 * w) (fun _ => 2 ^ w - 1) m := by
  unfold swarMask
  rw [Nat.one_shiftLeft, geomMask_eq_baseSum (by omega : 0 < 2 * w)]
  unfold baseSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma mod_two_mul_eq (w i : ℕ) :
    i % (2 * w) = w * ((i / w) % 2) + i % w := by
  have h1 := Nat.div_add_mod i (2 * w)
  have h2 := Nat.div_add_mod i w
  have h3 := Nat.div_add_mod (i / w) 2
  have hdiv : i / (2 * w) = (i / w) / 2 := by
    rw [mul_comm 2 w, Nat.div_div_eq_div_mul]
  have hmul : w * (i / w) = 2 * w * (i / (2 * w)) + w * ((i / w) % 2) := by
    rw [hdiv]
    calc
      w * (i / w) = w * (2 * (i / w / 2) + i / w % 2) := by rw [h3]
      _ = 2 * w * (i / w / 2) + w * (i / w % 2) := by ring
  omega

private lemma swarMask_testBit {w : ℕ} (hw : 0 < w) (m i : ℕ) :
    (swarMask w m).testBit i = decide (i / w < 2 * m ∧ (i / w) % 2 = 0) := by
  rw [swarMask_eq_baseSum hw, testBit_baseSum (by omega : 0 < 2 * w)
    (fun _ _ => by
      have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      have : 0 < 2 ^ w := Nat.two_pow_pos w
      omega)]
  have hdiv : i / (2 * w) = (i / w) / 2 := by
    rw [mul_comm 2 w, Nat.div_div_eq_div_mul]
  have hmod := mod_two_mul_eq w i
  have hrem_lt : i % w < w := Nat.mod_lt i hw
  by_cases hlt : i / (2 * w) < m
  · rw [if_pos hlt, testBit_two_pow_sub_one]
    have hlt2 : i / w < 2 * m := by omega
    by_cases hev : (i / w) % 2 = 0
    · rw [hev, mul_zero, zero_add] at hmod
      simp [hlt2, hev, hmod, hrem_lt]
    · have hodd : (i / w) % 2 = 1 := by omega
      rw [hodd, mul_one] at hmod
      have hnot : ¬ i % (2 * w) < w := by omega
      simp [hlt2, hev, hnot]
  · rw [if_neg hlt]
    have hnot : ¬ (i / w < 2 * m ∧ (i / w) % 2 = 0) := by omega
    simp [hnot]

private lemma swarStep_eq {w : ℕ} (hw : 0 < w) {m : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < 2 * m, f j < 2 ^ w) :
    swarStep w m (baseSum w f (2 * m)) =
      baseSum (2 * w) (fun k => f (2 * k) + f (2 * k + 1)) m := by
  have hf_even : ∀ k < m, f (2 * k) < 2 ^ (2 * w) := fun k hk =>
    lt_of_lt_of_le (hf (2 * k) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hf_odd : ∀ k < m, f (2 * k + 1) < 2 ^ (2 * w) := fun k hk =>
    lt_of_lt_of_le (hf (2 * k + 1) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : (baseSum w f (2 * m)) &&& swarMask w m = baseSum (2 * w) (fun k => f (2 * k)) m := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_baseSum hw hf, swarMask_testBit hw,
      testBit_baseSum (by omega : 0 < 2 * w) hf_even]
    have hdiv : i / (2 * w) = (i / w) / 2 := by
      rw [mul_comm 2 w, Nat.div_div_eq_div_mul]
    have hmod := mod_two_mul_eq w i
    by_cases hlt : i / (2 * w) < m
    · rw [if_pos hlt]
      have hlt2 : i / w < 2 * m := by omega
      rw [if_pos hlt2]
      by_cases hev : (i / w) % 2 = 0
      · rw [hev, mul_zero, zero_add] at hmod
        have heq : 2 * (i / (2 * w)) = i / w := by omega
        simp [hlt2, hev, heq, hmod]
      · have hodd : (i / w) % 2 = 1 := by omega
        rw [hodd, mul_one] at hmod
        have hmod_ge : w ≤ i % (2 * w) := by omega
        simp [hlt2, hev, testBit_eq_false_of_lt_two_pow (hf (2 * (i / (2 * w))) (by omega)) hmod_ge]
    · rw [if_neg hlt]
      have hnot : ¬ (i / w < 2 * m ∧ (i / w) % 2 = 0) := by omega
      simp [hnot]
  have h2 : ((baseSum w f (2 * m)) >>> w) &&& swarMask w m =
      baseSum (2 * w) (fun k => f (2 * k + 1)) m := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_baseSum hw hf, swarMask_testBit hw,
      testBit_baseSum (by omega : 0 < 2 * w) hf_odd]
    have hshift_div : (w + i) / w = i / w + 1 := by
      rw [Nat.add_div_left i hw, add_comm]
    have hshift_mod : (w + i) % w = i % w := Nat.add_mod_left w i
    have hdiv : i / (2 * w) = (i / w) / 2 := by
      rw [mul_comm 2 w, Nat.div_div_eq_div_mul]
    have hmod := mod_two_mul_eq w i
    by_cases hlt : i / (2 * w) < m
    · rw [if_pos hlt]
      have hlt2 : i / w < 2 * m := by omega
      by_cases hev : (i / w) % 2 = 0
      · rw [hev, mul_zero, zero_add] at hmod
        have hlt3 : (w + i) / w < 2 * m := by omega
        have heq : 2 * (i / (2 * w)) + 1 = (w + i) / w := by omega
        have hrem : i % (2 * w) = (w + i) % w := by omega
        simp [hlt2, hev, hlt3, heq, hrem]
      · have hodd : (i / w) % 2 = 1 := by omega
        rw [hodd, mul_one] at hmod
        have hmod_ge : w ≤ i % (2 * w) := by omega
        simp [hlt2, hev,
          testBit_eq_false_of_lt_two_pow (hf (2 * (i / (2 * w)) + 1) (by omega)) hmod_ge]
    · rw [if_neg hlt]
      have hnot : ¬ (i / w < 2 * m ∧ (i / w) % 2 = 0) := by omega
      simp [hnot]
  unfold swarStep
  rw [h1, h2]
  unfold baseSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma sum_range_two_mul (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) = ∑ j ∈ Finset.range (2 * m), f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

private lemma baseSum_modEq {w : ℕ} (f : ℕ → ℕ) (N : ℕ) :
    baseSum w f N ≡ ∑ j ∈ Finset.range N, f j [MOD (2 ^ w - 1)] := by
  have hbase : 2 ^ w ≡ 1 [MOD (2 ^ w - 1)] := by
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    rw [Nat.ModEq]
    have h2 : 2 ^ w = (2 ^ w - 1) + 1 := (Nat.sub_add_cancel h1).symm
    conv_lhs => arg 1; rw [h2]
    rw [Nat.add_mod_left]
  induction N with
  | zero => simp [baseSum, Nat.ModEq]
  | succ N ih =>
    unfold baseSum at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine ih.add ?_
    have hpow : 2 ^ (w * N) ≡ 1 [MOD (2 ^ w - 1)] := by
      rw [pow_mul]
      simpa using hbase.pow N
    simpa using hpow.mul_left (f N)

private lemma swarPopcount_eq (K : ℕ) (hK : 16 * K < 65535) (f : ℕ → ℕ)
    (hf : ∀ j < 16 * K, f j ≤ 1) :
    swarPopcount K (baseSum 1 f (16 * K)) = ∑ j ∈ Finset.range (16 * K), f j := by
  let f1 := fun k => f (2 * k) + f (2 * k + 1)
  let f2 := fun k => f1 (2 * k) + f1 (2 * k + 1)
  let f3 := fun k => f2 (2 * k) + f2 (2 * k + 1)
  let f4 := fun k => f3 (2 * k) + f3 (2 * k + 1)
  have hf0 : ∀ j < 2 * (8 * K), f j < 2 ^ 1 := fun j hj => by
    have := hf j (by omega); omega
  have hf1_le : ∀ j < 2 * (4 * K), f1 j ≤ 2 := fun j hj => by
    have h1 := hf (2 * j) (by omega)
    have h2 := hf (2 * j + 1) (by omega)
    dsimp [f1]; omega
  have hf1 : ∀ j < 2 * (4 * K), f1 j < 2 ^ 2 := fun j hj => by
    have := hf1_le j hj; omega
  have hf2_le : ∀ j < 2 * (2 * K), f2 j ≤ 4 := fun j hj => by
    have h1 := hf1_le (2 * j) (by omega)
    have h2 := hf1_le (2 * j + 1) (by omega)
    dsimp [f2]; omega
  have hf2 : ∀ j < 2 * (2 * K), f2 j < 2 ^ 4 := fun j hj => by
    have := hf2_le j hj; omega
  have hf3_le : ∀ j < 2 * K, f3 j ≤ 8 := fun j hj => by
    have h1 := hf2_le (2 * j) (by omega)
    have h2 := hf2_le (2 * j + 1) (by omega)
    dsimp [f3]; omega
  have hf3 : ∀ j < 2 * K, f3 j < 2 ^ 8 := fun j hj => by
    have := hf3_le j hj; omega
  have hs1 : swarStep 1 (8 * K) (baseSum 1 f (16 * K)) = baseSum 2 f1 (8 * K) := by
    rw [show 16 * K = 2 * (8 * K) by ring]
    simpa [f1] using swarStep_eq (w := 1) (by decide) (m := 8 * K) hf0
  have hs2 : swarStep 2 (4 * K) (baseSum 2 f1 (8 * K)) = baseSum 4 f2 (4 * K) := by
    rw [show 8 * K = 2 * (4 * K) by ring]
    simpa [f2] using swarStep_eq (w := 2) (by decide) (m := 4 * K) hf1
  have hs3 : swarStep 4 (2 * K) (baseSum 4 f2 (4 * K)) = baseSum 8 f3 (2 * K) := by
    rw [show 4 * K = 2 * (2 * K) by ring]
    simpa [f3] using swarStep_eq (w := 4) (by decide) (m := 2 * K) hf2
  have hs4 : swarStep 8 K (baseSum 8 f3 (2 * K)) = baseSum 16 f4 K := by
    simpa [f4] using swarStep_eq (w := 8) (by decide) (m := K) hf3
  have hsum : ∑ k ∈ Finset.range K, f4 k = ∑ j ∈ Finset.range (16 * K), f j := by
    calc
      ∑ k ∈ Finset.range K, f4 k = ∑ k ∈ Finset.range (2 * K), f3 k :=
        sum_range_two_mul f3 K
      _ = ∑ k ∈ Finset.range (4 * K), f2 k := by
        rw [show 4 * K = 2 * (2 * K) by ring]; exact sum_range_two_mul f2 (2 * K)
      _ = ∑ k ∈ Finset.range (8 * K), f1 k := by
        rw [show 8 * K = 2 * (4 * K) by ring]; exact sum_range_two_mul f1 (4 * K)
      _ = ∑ j ∈ Finset.range (16 * K), f j := by
        rw [show 16 * K = 2 * (8 * K) by ring]; exact sum_range_two_mul f (8 * K)
  have hlt : ∑ j ∈ Finset.range (16 * K), f j < 65535 := by
    have hle : ∑ j ∈ Finset.range (16 * K), f j ≤ ∑ _j ∈ Finset.range (16 * K), 1 :=
      Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.mp hj)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
    omega
  unfold swarPopcount
  dsimp only
  rw [hs1, hs2, hs3, hs4]
  have hmod := baseSum_modEq (w := 16) f4 K
  rw [show 2 ^ 16 - 1 = 65535 by decide] at hmod
  rw [hmod, hsum, Nat.mod_eq_of_lt hlt]

private lemma testBit_sieveMask_iff (N B t : ℕ) :
    (sieveMask N B).testBit t = true ↔
      ∃ j < B, ∃ c, 2 ≤ c ∧ c ≤ N / (j + 2) ∧ t = (j + 2) * c := by
  induction B with
  | zero => simp [sieveMask]
  | succ B ih =>
    change (sieveMask N B ||| (geomMask (B + 2) (N / (B + 2) - 1) <<< (2 * (B + 2)))).testBit t =
      true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    have hgeom : (geomMask (B + 2) (N / (B + 2) - 1)).testBit (t - 2 * (B + 2)) = true ↔
        ∃ k < N / (B + 2) - 1, t - 2 * (B + 2) = (B + 2) * k := by
      rw [geomMask_eq_baseSum (by omega : 0 < B + 2),
        testBit_baseSum (by omega : 0 < B + 2) (fun _ _ => by
          have : 2 ≤ 2 ^ (B + 2) := by
            calc
              2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (B + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega)]
      constructor
      · intro h
        split_ifs at h with hlt
        have hmod0 : (t - 2 * (B + 2)) % (B + 2) = 0 :=
          Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
        refine ⟨(t - 2 * (B + 2)) / (B + 2), hlt, ?_⟩
        have hdm := Nat.div_add_mod (t - 2 * (B + 2)) (B + 2)
        omega
      · rintro ⟨k, hk, heq⟩
        rw [heq, Nat.mul_div_cancel_left k (by omega), Nat.mul_mod_right, if_pos hk]
        rfl
    rw [hgeom]
    constructor
    · rintro (⟨j, hj, c, hc1, hc2, rfl⟩ | ⟨hge, k, hk, heq⟩)
      · exact ⟨j, Nat.lt_succ_of_lt hj, c, hc1, hc2, rfl⟩
      · refine ⟨B, Nat.lt_succ_self B, k + 2, by omega, by omega, ?_⟩
        rw [mul_add]
        omega
    · rintro ⟨j, hj, c, hc1, hc2, rfl⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
      · exact Or.inl ⟨j, hjlt, c, hc1, hc2, rfl⟩
      · refine Or.inr ⟨by nlinarith, c - 2, by omega, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega

private lemma sieveMask_false_iff_prime {N B t : ℕ} (ht2 : 2 ≤ t) (htN : t ≤ N)
    (htB : t < (B + 2) ^ 2) :
    (sieveMask N B).testBit t = false ↔ t.Prime := by
  constructor
  · intro hfalse
    by_contra hnp
    have hmin_dvd : t.minFac ∣ t := Nat.minFac_dvd t
    have hmin_prime : t.minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_sq : t.minFac ^ 2 ≤ t := Nat.minFac_sq_le_self (by omega) hnp
    have hmin_ge : 2 ≤ t.minFac := hmin_prime.two_le
    have hmin_lt : t.minFac < B + 2 := by nlinarith
    obtain ⟨c, hc⟩ := hmin_dvd
    have hc_ge : 2 ≤ c := by
      by_contra hlt
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl
      · omega
      · rw [mul_one] at hc
        exact hnp (hc ▸ hmin_prime)
    have hc_le : c ≤ N / t.minFac := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [mul_comm, ← hc]; exact htN)
    have htrue : (sieveMask N B).testBit t = true :=
      (testBit_sieveMask_iff N B t).mpr
        ⟨t.minFac - 2, by omega, c, hc_ge, by simpa [Nat.sub_add_cancel hmin_ge] using hc_le,
          by simpa [Nat.sub_add_cancel hmin_ge] using hc⟩
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  · intro hp
    cases hb : (sieveMask N B).testBit t with
    | false => rfl
    | true =>
      obtain ⟨j, _, c, hc1, _, hteq⟩ := (testBit_sieveMask_iff N B t).mp hb
      have hdvd : j + 2 ∣ t := ⟨c, hteq⟩
      rcases hp.eq_one_or_self_of_dvd (j + 2) hdvd with h1 | hself
      · omega
      · nlinarith

private lemma primeMask_eq_baseSum {M N B L : ℕ} (hMN : M + 2 ≤ N)
    (hMB : M + 2 < (B + 2) ^ 2) (hML : M + 2 ≤ L) :
    primeMask M N B = baseSum 1 (fun i => if i < M + 2 ∧ i.Prime then 1 else 0) L := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_baseSum (w := 1) (by decide) (fun _ _ => by split_ifs <;> decide)]
  unfold primeMask
  simp only [Nat.div_one, Nat.mod_one, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.one_shiftLeft]
  by_cases hi2 : 2 ≤ i
  · by_cases hi_lt : i < M + 2
    · have hR : (decide (2 ≤ i) && (2 ^ M - 1).testBit (i - 2)) = true := by
        rw [testBit_two_pow_sub_one]
        simp [hi2, show i - 2 < M by omega]
      rw [hR, Bool.and_true, Bool.true_xor]
      have hltL : i < L := lt_of_lt_of_le hi_lt hML
      rw [if_pos hltL]
      have hs := sieveMask_false_iff_prime (N := N) (B := B) (t := i) hi2 (by omega) (by omega)
      cases hb : (sieveMask N B).testBit i with
      | false =>
        have hp : i.Prime := hs.mp hb
        simp [hi_lt, hp]
      | true =>
        have hnp : ¬ i.Prime := fun hp => by rw [hs.mpr hp] at hb; exact Bool.false_ne_true hb
        simp [hi_lt, hnp]
    · have hR : (decide (2 ≤ i) && (2 ^ M - 1).testBit (i - 2)) = false := by
        rw [testBit_two_pow_sub_one]
        have : ¬ i - 2 < M := by omega
        simp [this]
      rw [hR, Bool.and_false, Bool.false_xor]
      split_ifs with h1 h2
      · exact absurd h2.1 hi_lt
      · rfl
      · rfl
  · have hR : (decide (2 ≤ i) && (2 ^ M - 1).testBit (i - 2)) = false := by
      simp [hi2]
    rw [hR, Bool.and_false, Bool.false_xor]
    have hnp : ¬ i.Prime := fun hp => hi2 hp.two_le
    split_ifs with h1 h2
    · exact absurd h2.2 hnp
    · rfl
    · rfl

private lemma count_prime_of_swar {M N B K c : ℕ} (hK : 16 * K < 65535) (hMN : M + 2 ≤ N)
    (hMB : M + 2 < (B + 2) ^ 2) (hML : M + 2 ≤ 16 * K)
    (hval : swarPopcount K (primeMask M N B) = c) :
    Nat.count Nat.Prime (M + 2) = c := by
  have hpop := swarPopcount_eq K hK (fun i => if i < M + 2 ∧ i.Prime then 1 else 0)
    (fun _ _ => by split_ifs <;> decide)
  rw [← primeMask_eq_baseSum hMN hMB hML, hval] at hpop
  rw [Nat.count_eq_card_filter_range, Finset.card_filter]
  have hsplit : ∑ j ∈ Finset.range (16 * K), (if j < M + 2 ∧ j.Prime then 1 else 0) =
      ∑ j ∈ Finset.range (M + 2), (if j.Prime then 1 else 0) := by
    rw [← Finset.sum_subset (Finset.range_mono hML)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.mem_range.mp hj]
    · intro j _ hjnot
      have : ¬ j < M + 2 := by simpa [Finset.mem_range] using hjnot
      simp [this]
  omega

private lemma sieve_27407 : (sieveMask 27410 166).testBit 27407 = false := by
  dsimp only [sieveMask, geomMask]
  decide +kernel

private lemma sieve_27409 : (sieveMask 27410 166).testBit 27409 = false := by
  dsimp only [sieveMask, geomMask]
  decide +kernel

private lemma swar_primeMask_val : swarPopcount 1713 (primeMask 27405 27410 166) = 2994 := by
  dsimp only [swarPopcount, swarStep, swarMask, primeMask, sieveMask, geomMask]
  decide +kernel

private lemma prime_27407 : Nat.Prime 27407 :=
  (sieveMask_false_iff_prime (N := 27410) (B := 166) (t := 27407) (by decide) (by decide)
    (by decide)).mp sieve_27407

private lemma prime_27409 : Nat.Prime 27409 :=
  (sieveMask_false_iff_prime (N := 27410) (B := 166) (t := 27409) (by decide) (by decide)
    (by decide)).mp sieve_27409

private lemma count_prime_27407 : Nat.count Nat.Prime 27407 = 2994 :=
  count_prime_of_swar (M := 27405) (N := 27410) (B := 166) (K := 1713) (c := 2994)
    (by decide) (by decide) (by decide) (by decide) swar_primeMask_val

private lemma prime_6_eq : prime 6 = 13 := by
  unfold prime
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  simpa [hc] using Nat.nth_count (by decide : Nat.Prime 13)

private lemma prime_13_eq : prime 13 = 41 := by
  unfold prime
  have hc : Nat.count Nat.Prime 41 = 12 := by decide
  simpa [hc] using Nat.nth_count (by decide : Nat.Prime 41)

private lemma prime_2995_eq : prime 2995 = 27407 := by
  unfold prime
  have hc : Nat.count Nat.Prime 27407 = 2994 := count_prime_27407
  simpa [hc] using Nat.nth_count prime_27407

private lemma a_3001_le_6 : a 3001 ≤ 6 := by
  unfold a
  apply Nat.sInf_le
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [prime_6_eq, prime_13_eq]
    decide
  · rw [show 3001 - 6 = 2995 by decide, prime_2995_eq]
    exact prime_27409

end OMA.P_oeis_a237260_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a237260_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  have ha : (OMA.S_oeis_a237260.a 3001 : ℝ) ≤ 6 := by
    exact_mod_cast OMA.P_oeis_a237260_R1_H2_R1_H1.a_3001_le_6
  have hsqrt : (100 : ℝ) ≤ Real.sqrt (6 * (3001 : ℕ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
  have hlog : (1 : ℝ) ≤ Real.log (3 * (3001 : ℕ)) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    norm_num at *
    linarith
  have hprod : (100 : ℝ) * 1 ≤ Real.sqrt (6 * (3001 : ℕ)) * Real.log (3 * (3001 : ℕ)) :=
    mul_le_mul hsqrt hlog (by norm_num) (Real.sqrt_nonneg _)
  linarith
