import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1.
Verifies all exponents n in (10000000, 20920706406] with n mod 1062882 in the 224 surviving
classes Q1 via a 9-level Hensel lifting tree modulo 3 ^ 56.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1 (digitTwo digitModPow)

private def K : ℕ := 56
private def M : ℕ := 523347633027360537213511521

private theorem M_eq : (3 : ℕ) ^ K = M := by
  unfold K M; decide +kernel

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => (m % 3 == 2) || hasTwo k (m / 3)

private theorem hasTwoSound (k m : ℕ) (h : hasTwo k m = true) :
    ∃ i < k, m / 3 ^ i % 3 = 2 := by
  induction k generalizing m with
  | zero => simp [hasTwo] at h
  | succ k ih =>
    rw [hasTwo, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih _ h
      refine ⟨i + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hd

private theorem pow2_period_exists (k : ℕ) : ∃ c, 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * c := by
  induction k with
  | zero => exact ⟨1, by norm_num⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 3 ^ (k + 1) * c ^ 2 + 3 ^ (2 * k + 1) * c ^ 3, ?_⟩
    have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
      rw [← pow_mul]; congr 1; rw [pow_succ]; ring
    rw [hpow, hc, show 2 * k + 1 = k + (k + 1) by omega, pow_add 3 k (k + 1)]
    simp only [pow_succ]
    ring

private theorem pow2_mod_period (k n : ℕ) :
    2 ^ n % 3 ^ (k + 1) = 2 ^ (n % (2 * 3 ^ k)) % 3 ^ (k + 1) := by
  obtain ⟨c, hc⟩ := pow2_period_exists k
  have h1 : 2 ^ (2 * 3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)] := by
    change 2 ^ (2 * 3 ^ k) % 3 ^ (k + 1) = 1 % 3 ^ (k + 1)
    rw [hc, Nat.add_mul_mod_self_left]
  have hq : 2 ^ (2 * 3 ^ k * (n / (2 * 3 ^ k))) ≡ 1 [MOD 3 ^ (k + 1)] := by
    rw [pow_mul]
    simpa only [one_pow] using h1.pow (n / (2 * 3 ^ k))
  have hfull : 2 ^ n ≡ 2 ^ (n % (2 * 3 ^ k)) [MOD 3 ^ (k + 1)] := by
    conv_lhs => rw [← Nat.div_add_mod n (2 * 3 ^ k), pow_add]
    simpa only [one_mul] using hq.mul (Nat.ModEq.refl (2 ^ (n % (2 * 3 ^ k))))
  exact hfull

private theorem step_next (j j' a b : ℕ) (hj : j' = j + 1) (ha : a = 2 ^ (2 * 3 ^ j) % M)
    (hb : b = (a * a % M * a) % M) : b = 2 ^ (2 * 3 ^ j') % M := by
  subst hj
  rw [hb, ha]
  have hpow : 2 ^ (2 * 3 ^ (j + 1)) = 2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) := by
    rw [← pow_add, ← pow_add]; congr 1; rw [pow_succ]; ring
  rw [hpow]
  have h1 : (2 ^ (2 * 3 ^ j) % M) * (2 ^ (2 * 3 ^ j) % M) ≡
      2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) [MOD M] :=
    (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
  have h2 : ((2 ^ (2 * 3 ^ j) % M) * (2 ^ (2 * 3 ^ j) % M)) % M ≡
      2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) [MOD M] :=
    (Nat.mod_modEq _ _).trans h1
  exact h2.mul (Nat.mod_modEq _ _)

private def s0 : ℕ := 4
private def s1 : ℕ := 64
private def s2 : ℕ := 262144
private def s3 : ℕ := 18014398509481984
private def s4 : ℕ := 138065550658868622964288519
private def s5 : ℕ := 384613480764331519184277499
private def s6 : ℕ := 246476294657213260136410225
private def s7 : ℕ := 133642374353823101921642521
private def s8 : ℕ := 188943819924341645726375521
private def s9 : ℕ := 278908468503424116102310051
private def s10 : ℕ := 79435670575302876069278092
private def s11 : ℕ := 88093915989022771405564663
private def s12 : ℕ := 43044947886084102934835824
private def s13 : ℕ := 512108322836239696747093876
private def s14 : ℕ := 254007272663677744140762478
private def s15 : ℕ := 223152079569151864335654511
private def s16 : ℕ := 322018883570233141961391100
private def s17 : ℕ := 80397972049661148614738797
private def s18 : ℕ := 449995479960607346867522986
private def s19 : ℕ := 89114716022273926531259203
private def s20 : ℕ := 433146559932820571649243292

private theorem s0_eq : s0 = 2 ^ (2 * 3 ^ 0) % M := by unfold s0 M; decide +kernel
private theorem s1_eq : s1 = 2 ^ (2 * 3 ^ 1) % M :=
  step_next 0 1 s0 s1 rfl s0_eq (by unfold s0 s1 M; decide +kernel)
private theorem s2_eq : s2 = 2 ^ (2 * 3 ^ 2) % M :=
  step_next 1 2 s1 s2 rfl s1_eq (by unfold s1 s2 M; decide +kernel)
private theorem s3_eq : s3 = 2 ^ (2 * 3 ^ 3) % M :=
  step_next 2 3 s2 s3 rfl s2_eq (by unfold s2 s3 M; decide +kernel)
private theorem s4_eq : s4 = 2 ^ (2 * 3 ^ 4) % M :=
  step_next 3 4 s3 s4 rfl s3_eq (by unfold s3 s4 M; decide +kernel)
private theorem s5_eq : s5 = 2 ^ (2 * 3 ^ 5) % M :=
  step_next 4 5 s4 s5 rfl s4_eq (by unfold s4 s5 M; decide +kernel)
private theorem s6_eq : s6 = 2 ^ (2 * 3 ^ 6) % M :=
  step_next 5 6 s5 s6 rfl s5_eq (by unfold s5 s6 M; decide +kernel)
private theorem s7_eq : s7 = 2 ^ (2 * 3 ^ 7) % M :=
  step_next 6 7 s6 s7 rfl s6_eq (by unfold s6 s7 M; decide +kernel)
private theorem s8_eq : s8 = 2 ^ (2 * 3 ^ 8) % M :=
  step_next 7 8 s7 s8 rfl s7_eq (by unfold s7 s8 M; decide +kernel)
private theorem s9_eq : s9 = 2 ^ (2 * 3 ^ 9) % M :=
  step_next 8 9 s8 s9 rfl s8_eq (by unfold s8 s9 M; decide +kernel)
private theorem s10_eq : s10 = 2 ^ (2 * 3 ^ 10) % M :=
  step_next 9 10 s9 s10 rfl s9_eq (by unfold s9 s10 M; decide +kernel)
private theorem s11_eq : s11 = 2 ^ (2 * 3 ^ 11) % M :=
  step_next 10 11 s10 s11 rfl s10_eq (by unfold s10 s11 M; decide +kernel)
private theorem s12_eq : s12 = 2 ^ (2 * 3 ^ 12) % M :=
  step_next 11 12 s11 s12 rfl s11_eq (by unfold s11 s12 M; decide +kernel)
private theorem s13_eq : s13 = 2 ^ (2 * 3 ^ 13) % M :=
  step_next 12 13 s12 s13 rfl s12_eq (by unfold s12 s13 M; decide +kernel)
private theorem s14_eq : s14 = 2 ^ (2 * 3 ^ 14) % M :=
  step_next 13 14 s13 s14 rfl s13_eq (by unfold s13 s14 M; decide +kernel)
private theorem s15_eq : s15 = 2 ^ (2 * 3 ^ 15) % M :=
  step_next 14 15 s14 s15 rfl s14_eq (by unfold s14 s15 M; decide +kernel)
private theorem s16_eq : s16 = 2 ^ (2 * 3 ^ 16) % M :=
  step_next 15 16 s15 s16 rfl s15_eq (by unfold s15 s16 M; decide +kernel)
private theorem s17_eq : s17 = 2 ^ (2 * 3 ^ 17) % M :=
  step_next 16 17 s16 s17 rfl s16_eq (by unfold s16 s17 M; decide +kernel)
private theorem s18_eq : s18 = 2 ^ (2 * 3 ^ 18) % M :=
  step_next 17 18 s17 s18 rfl s17_eq (by unfold s17 s18 M; decide +kernel)
private theorem s19_eq : s19 = 2 ^ (2 * 3 ^ 19) % M :=
  step_next 18 19 s18 s19 rfl s18_eq (by unfold s18 s19 M; decide +kernel)
private theorem s20_eq : s20 = 2 ^ (2 * 3 ^ 20) % M :=
  step_next 19 20 s19 s20 rfl s19_eq (by unfold s19 s20 M; decide +kernel)

private theorem sq_next (i i' a b : ℕ) (hi : i' = i + 1) (ha : a = 2 ^ (2 ^ i) % M)
    (hb : b = (a * a) % M) : b = 2 ^ (2 ^ i') % M := by
  subst hi
  rw [hb, ha]
  have hpow : 2 ^ (2 ^ (i + 1)) = 2 ^ (2 ^ i) * 2 ^ (2 ^ i) := by
    rw [← pow_add, pow_succ]; congr 1; ring
  rw [hpow]
  exact (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)

private def p0 : ℕ := 2
private def p1 : ℕ := 4
private def p2 : ℕ := 16
private def p3 : ℕ := 256
private def p4 : ℕ := 65536
private def p5 : ℕ := 4294967296
private def p6 : ℕ := 18446744073709551616
private def p7 : ℕ := 243709935177737525112446170
private def p8 : ℕ := 397257593673184439192653732
private def p9 : ℕ := 233465874074786490330636472
private def p10 : ℕ := 402111618988039266785989345
private def p11 : ℕ := 164887084036508799186479659
private def p12 : ℕ := 77587068145980047908761961
private def p13 : ℕ := 221443753572513265731247039
private def p14 : ℕ := 101812535618617067465538745
private def p15 : ℕ := 183874064143050173931413098
private def p16 : ℕ := 55309892918356031316180784
private def p17 : ℕ := 181847893174614252955405939

private theorem p0_eq : p0 = 2 ^ (2 ^ 0) % M := by unfold p0 M; decide +kernel
private theorem p1_eq : p1 = 2 ^ (2 ^ 1) % M :=
  sq_next 0 1 p0 p1 rfl p0_eq (by unfold p0 p1 M; decide +kernel)
private theorem p2_eq : p2 = 2 ^ (2 ^ 2) % M :=
  sq_next 1 2 p1 p2 rfl p1_eq (by unfold p1 p2 M; decide +kernel)
private theorem p3_eq : p3 = 2 ^ (2 ^ 3) % M :=
  sq_next 2 3 p2 p3 rfl p2_eq (by unfold p2 p3 M; decide +kernel)
private theorem p4_eq : p4 = 2 ^ (2 ^ 4) % M :=
  sq_next 3 4 p3 p4 rfl p3_eq (by unfold p3 p4 M; decide +kernel)
private theorem p5_eq : p5 = 2 ^ (2 ^ 5) % M :=
  sq_next 4 5 p4 p5 rfl p4_eq (by unfold p4 p5 M; decide +kernel)
private theorem p6_eq : p6 = 2 ^ (2 ^ 6) % M :=
  sq_next 5 6 p5 p6 rfl p5_eq (by unfold p5 p6 M; decide +kernel)
private theorem p7_eq : p7 = 2 ^ (2 ^ 7) % M :=
  sq_next 6 7 p6 p7 rfl p6_eq (by unfold p6 p7 M; decide +kernel)
private theorem p8_eq : p8 = 2 ^ (2 ^ 8) % M :=
  sq_next 7 8 p7 p8 rfl p7_eq (by unfold p7 p8 M; decide +kernel)
private theorem p9_eq : p9 = 2 ^ (2 ^ 9) % M :=
  sq_next 8 9 p8 p9 rfl p8_eq (by unfold p8 p9 M; decide +kernel)
private theorem p10_eq : p10 = 2 ^ (2 ^ 10) % M :=
  sq_next 9 10 p9 p10 rfl p9_eq (by unfold p9 p10 M; decide +kernel)
private theorem p11_eq : p11 = 2 ^ (2 ^ 11) % M :=
  sq_next 10 11 p10 p11 rfl p10_eq (by unfold p10 p11 M; decide +kernel)
private theorem p12_eq : p12 = 2 ^ (2 ^ 12) % M :=
  sq_next 11 12 p11 p12 rfl p11_eq (by unfold p11 p12 M; decide +kernel)
private theorem p13_eq : p13 = 2 ^ (2 ^ 13) % M :=
  sq_next 12 13 p12 p13 rfl p12_eq (by unfold p12 p13 M; decide +kernel)
private theorem p14_eq : p14 = 2 ^ (2 ^ 14) % M :=
  sq_next 13 14 p13 p14 rfl p13_eq (by unfold p13 p14 M; decide +kernel)
private theorem p15_eq : p15 = 2 ^ (2 ^ 15) % M :=
  sq_next 14 15 p14 p15 rfl p14_eq (by unfold p14 p15 M; decide +kernel)
private theorem p16_eq : p16 = 2 ^ (2 ^ 16) % M :=
  sq_next 15 16 p15 p16 rfl p15_eq (by unfold p15 p16 M; decide +kernel)
private theorem p17_eq : p17 = 2 ^ (2 ^ 17) % M :=
  sq_next 16 17 p16 p17 rfl p16_eq (by unfold p16 p17 M; decide +kernel)

private def pows18 : List ℕ := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17]

private def PowsValid : ℕ → List ℕ → Prop
  | _, [] => True
  | i, p :: rest => p = 2 ^ (2 ^ i) % M ∧ PowsValid (i + 1) rest

private theorem powsValid_cons (i i' p : ℕ) (rest : List ℕ) (hi : i' = i + 1)
    (hp : p = 2 ^ (2 ^ i) % M) (hrest : PowsValid i' rest) : PowsValid i (p :: rest) := by
  subst hi; exact ⟨hp, hrest⟩

private theorem pows18_valid : PowsValid 0 pows18 := by
  unfold pows18
  exact
  powsValid_cons 0 1 p0 _ rfl p0_eq <|
  powsValid_cons 1 2 p1 _ rfl p1_eq <|
  powsValid_cons 2 3 p2 _ rfl p2_eq <|
  powsValid_cons 3 4 p3 _ rfl p3_eq <|
  powsValid_cons 4 5 p4 _ rfl p4_eq <|
  powsValid_cons 5 6 p5 _ rfl p5_eq <|
  powsValid_cons 6 7 p6 _ rfl p6_eq <|
  powsValid_cons 7 8 p7 _ rfl p7_eq <|
  powsValid_cons 8 9 p8 _ rfl p8_eq <|
  powsValid_cons 9 10 p9 _ rfl p9_eq <|
  powsValid_cons 10 11 p10 _ rfl p10_eq <|
  powsValid_cons 11 12 p11 _ rfl p11_eq <|
  powsValid_cons 12 13 p12 _ rfl p12_eq <|
  powsValid_cons 13 14 p13 _ rfl p13_eq <|
  powsValid_cons 14 15 p14 _ rfl p14_eq <|
  powsValid_cons 15 16 p15 _ rfl p15_eq <|
  powsValid_cons 16 17 p16 _ rfl p16_eq <|
  powsValid_cons 17 18 p17 _ rfl p17_eq <|
  trivial

private def pow2ByBits : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc % M
  | p :: rest, e, acc =>
    pow2ByBits rest (e / 2) (if e % 2 = 1 then (acc * p) % M else acc)

private theorem pow2ByBits_eq :
    ∀ (ps : List ℕ) (i e acc : ℕ),
      PowsValid i ps → e < 2 ^ ps.length →
      pow2ByBits ps e acc = (acc * 2 ^ (e * 2 ^ i)) % M
  | [], i, e, acc, _, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [pow2ByBits]
  | p :: rest, i, e, acc, ⟨hp, hrest⟩, he => by
    have he' : e / 2 < 2 ^ rest.length := by simp [pow_succ] at he; omega
    simp only [pow2ByBits]
    split_ifs with hodd
    · rw [pow2ByBits_eq rest (i + 1) (e / 2) ((acc * p) % M) hrest he']
      have hexp : 2 ^ i + e / 2 * 2 ^ (i + 1) = e * 2 ^ i := by
        rw [pow_succ]; have : 1 + e / 2 * 2 = e := by omega
        calc 2 ^ i + e / 2 * (2 ^ i * 2) = (1 + e / 2 * 2) * 2 ^ i := by ring
          _ = e * 2 ^ i := by rw [this]
      have hmod1 : (acc * p) % M ≡ acc * 2 ^ (2 ^ i) [MOD M] := by
        have h1 : acc * p ≡ acc * 2 ^ (2 ^ i) [MOD M] := by
          rw [hp]; exact (Nat.ModEq.refl acc).mul (Nat.mod_modEq _ _)
        exact (Nat.mod_modEq _ _).trans h1
      have hmod2 : (acc * p) % M * 2 ^ (e / 2 * 2 ^ (i + 1)) ≡
          acc * 2 ^ (2 ^ i) * 2 ^ (e / 2 * 2 ^ (i + 1)) [MOD M] :=
        hmod1.mul (Nat.ModEq.refl _)
      have hmul : acc * 2 ^ (2 ^ i) * 2 ^ (e / 2 * 2 ^ (i + 1)) = acc * 2 ^ (e * 2 ^ i) := by
        rw [mul_assoc, ← pow_add, hexp]
      rw [hmul] at hmod2
      exact hmod2
    · rw [pow2ByBits_eq rest (i + 1) (e / 2) acc hrest he']
      have hexp : e / 2 * 2 ^ (i + 1) = e * 2 ^ i := by
        rw [pow_succ]; have : e / 2 * 2 = e := by omega
        calc e / 2 * (2 ^ i * 2) = (e / 2 * 2) * 2 ^ i := by ring
          _ = e * 2 ^ i := by rw [this]
      rw [hexp]

private theorem pow2ByBits_pows18 (e : ℕ) (he : e < 262144) :
    pow2ByBits pows18 e 1 = 2 ^ e % M := by
  have h := pow2ByBits_eq pows18 0 e 1 pows18_valid (by simpa [pows18] using he)
  simpa using h

private theorem mul_step_eq (j r x s : ℕ) (hx : x = 2 ^ r % M)
    (hs : s = 2 ^ (2 * 3 ^ j) % M) :
    (x * s) % M = 2 ^ (r + 2 * 3 ^ j) % M := by
  rw [hx, hs, pow_add]
  exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))

private theorem digit_from_period (k r x n : ℕ) (hk : k < K) (hx : x = 2 ^ r % M)
    (hmod : n % (2 * 3 ^ k) = r) (hdig : x / 3 ^ k % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  apply digitTwo (i := k)
  rw [digitModPow (2 ^ n) (k + 1) k (by omega), pow2_mod_period k n, hmod,
    ← digitModPow (2 ^ r) (k + 1) k (by omega), digitModPow (2 ^ r) K k hk,
    M_eq, ← hx]
  exact hdig

private def treeLevels : List (ℕ × ℕ × ℕ) :=
  [(1594323, 1062882, s12),
   (4782969, 3188646, s13),
   (14348907, 9565938, s14),
   (43046721, 28697814, s15),
   (129140163, 86093442, s16),
   (387420489, 258280326, s17),
   (1162261467, 774840978, s18),
   (3486784401, 2324522934, s19),
   (10460353203, 6973568802, s20)]

private def LevelsValid : ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, [] => True
  | j, (p, stepExp, s) :: rest =>
    j + 1 < K ∧ p = 3 ^ (j + 1) ∧ stepExp = 2 * 3 ^ j ∧
    s = 2 ^ (2 * 3 ^ j) % M ∧ LevelsValid (j + 1) rest

private theorem levelsValid_cons (j j' p stepExp s : ℕ) (rest : List (ℕ × ℕ × ℕ))
    (hj : j' = j + 1) (hk : j' < K) (hp : p = 3 ^ j') (hse : stepExp = 2 * 3 ^ j)
    (hs : s = 2 ^ (2 * 3 ^ j) % M) (hrest : LevelsValid j' rest) :
    LevelsValid j ((p, stepExp, s) :: rest) := by
  subst hj; exact ⟨hk, hp, hse, hs, hrest⟩

private theorem treeLevels_valid : LevelsValid 12 treeLevels := by
  unfold treeLevels
  exact levelsValid_cons 12 13 1594323 1062882 s12 _ rfl (by unfold K; decide) (by norm_num) (by norm_num) s12_eq <|
  levelsValid_cons 13 14 4782969 3188646 s13 _ rfl (by unfold K; decide) (by norm_num) (by norm_num) s13_eq <|
  levelsValid_cons 14 15 14348907 9565938 s14 _ rfl (by unfold K; decide) (by norm_num) (by norm_num) s14_eq <|
  levelsValid_cons 15 16 43046721 28697814 s15 _ rfl (by unfold K; decide) (by norm_num) (by norm_num) s15_eq <|
  levelsValid_cons 16 17 129140163 86093442 s16 _ rfl (by unfold K; decide) (by norm_num) (by norm_num) s16_eq <|
  levelsValid_cons 17 18 387420489 258280326 s17 _ rfl (by unfold K; decide) (by norm_num) (by norm_num) s17_eq <|
  levelsValid_cons 18 19 1162261467 774840978 s18 _ rfl (by unfold K; decide) (by norm_num) (by norm_num) s18_eq <|
  levelsValid_cons 19 20 3486784401 2324522934 s19 _ rfl (by unfold K; decide) (by norm_num) (by norm_num) s19_eq <|
  levelsValid_cons 20 21 10460353203 6973568802 s20 _ rfl (by unfold K; decide) (by norm_num) (by norm_num) s20_eq trivial

private def treeOk : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], r, x => decide (r ≤ 10000000) || hasTwo 35 (x / 10460353203)
  | (p, stepExp, s) :: rest, r, x =>
    let ok0 := (x / p % 3 == 2) || treeOk rest r x
    let r1 := r + stepExp
    let ok1 := decide (20920706406 ≤ r1) ||
      (let x1 := (x * s) % M
       ((x1 / p % 3 == 2) || treeOk rest r1 x1) &&
       (let r2 := r1 + stepExp
        decide (20920706406 ≤ r2) ||
          (let x2 := (x1 * s) % M
           (x2 / p % 3 == 2) || treeOk rest r2 x2)))
    ok0 && ok1

private theorem treeOk_sound :
    ∀ (levels : List (ℕ × ℕ × ℕ)) (j r x n : ℕ),
      LevelsValid j levels →
      j + levels.length = 21 →
      10000000 < n → n < 20920706406 →
      x = 2 ^ r % M →
      n % (2 * 3 ^ j) = r →
      treeOk levels r x = true →
      2 ∈ Nat.digits 3 (2 ^ n)
  | [], j, r, x, n, _, hj21, hlo, hhi, hx, hmod, hok => by
    have hj : j = 21 := by simpa using hj21
    subst hj
    have hmod_n : n % (2 * 3 ^ 21) = n := Nat.mod_eq_of_lt (by norm_num; omega)
    have hrn : r = n := by rw [← hmod, hmod_n]
    subst hrn
    simp only [treeOk, Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok with hle | htwo
    · omega
    · obtain ⟨i, hi, hdig⟩ := hasTwoSound 35 (x / 10460353203) htwo
      apply digitTwo (i := 21 + i)
      rw [digitModPow (2 ^ r) K (21 + i) (by unfold K; omega), M_eq, ← hx,
        pow_add, ← Nat.div_div_eq_div_mul, show (3 : ℕ) ^ 21 = 10460353203 by norm_num]
      exact hdig
  | (p, stepExp, s) :: rest, j, r, x, n, hval, hj21, hlo, hhi, hx, hmod, hok => by
    rcases hval with ⟨hkK, hp, hse, hs, hrest⟩
    have hlen : (j + 1) + rest.length = 21 := by simp at hj21; omega
    have hperiod_eq : 2 * 3 ^ (j + 1) = 3 * (2 * 3 ^ j) := by rw [pow_succ]; ring
    have hdiv_mod : n % (2 * 3 ^ (j + 1)) =
        r + (n % (2 * 3 ^ (j + 1)) / (2 * 3 ^ j)) * (2 * 3 ^ j) := by
      have hdvd : 2 * 3 ^ j ∣ 2 * 3 ^ (j + 1) := ⟨3, by rw [hperiod_eq]; ring⟩
      have hm : (n % (2 * 3 ^ (j + 1))) % (2 * 3 ^ j) = r := by
        rw [Nat.mod_mod_of_dvd n hdvd]; exact hmod
      have hda := Nat.div_add_mod (n % (2 * 3 ^ (j + 1))) (2 * 3 ^ j)
      rw [hm, mul_comm] at hda
      omega
    have ht_lt : n % (2 * 3 ^ (j + 1)) / (2 * 3 ^ j) < 3 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc
        n % (2 * 3 ^ (j + 1)) < 2 * 3 ^ (j + 1) := Nat.mod_lt _ (by positivity)
        _ = 3 * (2 * 3 ^ j) := hperiod_eq
    have hmod_lt : n % (2 * 3 ^ (j + 1)) < 20920706406 := lt_of_le_of_lt (Nat.mod_le _ _) hhi
    simp only [treeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨hok0, hok1⟩
    set t := n % (2 * 3 ^ (j + 1)) / (2 * 3 ^ j)
    interval_cases t
    · have hm0 : n % (2 * 3 ^ (j + 1)) = r := by simpa using hdiv_mod
      rcases hok0 with hd | hsub
      · exact digit_from_period (j + 1) r x n hkK hx hm0 (hp ▸ hd)
      · exact treeOk_sound rest (j + 1) r x n hrest hlen hlo hhi hx hm0 hsub
    · have hm1 : n % (2 * 3 ^ (j + 1)) = r + stepExp := by rw [hse]; simpa using hdiv_mod
      have hlt1 : r + stepExp < 20920706406 := hm1 ▸ hmod_lt
      rcases hok1 with hge1 | ⟨h1, _⟩
      · omega
      · have hx1 : (x * s) % M = 2 ^ (r + stepExp) % M := by
          rw [hse]; exact mul_step_eq j r x s hx hs
        rcases h1 with hd | hsub
        · exact digit_from_period (j + 1) (r + stepExp) ((x * s) % M) n hkK hx1 hm1 (hp ▸ hd)
        · exact treeOk_sound rest (j + 1) (r + stepExp) ((x * s) % M) n hrest hlen hlo hhi hx1
            hm1 hsub
    · have hm2 : n % (2 * 3 ^ (j + 1)) = r + stepExp + stepExp := by
        rw [hse]; omega
      have hlt2 : r + stepExp + stepExp < 20920706406 := hm2 ▸ hmod_lt
      rcases hok1 with hge1 | ⟨_, h2⟩
      · omega
      · rcases h2 with hge2 | h2'
        · omega
        · have hx1 : (x * s) % M = 2 ^ (r + stepExp) % M := by
            rw [hse]; exact mul_step_eq j r x s hx hs
          have hx2 : ((x * s) % M * s) % M = 2 ^ (r + stepExp + stepExp) % M := by
            have h := mul_step_eq j (r + stepExp) ((x * s) % M) s hx1 hs
            rwa [← hse] at h
          rcases h2' with hd | hsub
          · exact digit_from_period (j + 1) (r + stepExp + stepExp) (((x * s) % M * s) % M) n
              hkK hx2 hm2 (hp ▸ hd)
          · exact treeOk_sound rest (j + 1) (r + stepExp + stepExp) (((x * s) % M * s) % M) n
              hrest hlen hlo hhi hx2 hm2 hsub

private def checkPair (cx : ℕ × ℕ) : Bool :=
  decide (cx.1 < 262144) && (pow2ByBits pows18 cx.1 1 == cx.2) && treeOk treeLevels cx.1 cx.2

private theorem checkPair_sound (c x n : ℕ) (hlo : 10000000 < n) (hhi : n < 20920706406)
    (hmod : n % 1062882 = c) (hok : checkPair (c, x) = true) : 2 ∈ Nat.digits 3 (2 ^ n) := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have hx : x = 2 ^ c % M := by rw [← hok.1.2, pow2ByBits_pows18 c hok.1.1]
  have hm : n % (2 * 3 ^ 12) = c := by
    rw [show 2 * 3 ^ 12 = 1062882 by norm_num]; exact hmod
  exact treeOk_sound treeLevels 12 c x n treeLevels_valid rfl hlo hhi hx hm hok.2

private def Q1List : List ℕ := [2,8,186,332,992,1260,1644,1878,2454,2456,3336,3464,3482,5246,6560,6830,6876,7362,7686,8034,8120,8664,8682,8966,39368,39390,39492,39606,40826,41042,41064,41066,41298,41372,41568,42270,42302,42614,43112,43404,43904,44732,44930,45810,45926,46070,46086,46190,46196,46712,47430,47886,78756,78758,78804,78972,78974,79506,79724,79776,79778,79922,80192,80214,80376,80378,80432,80576,80664,80934,81312,81636,82298,82478,82808,83270,83978,83988,84620,85038,85058,85236,85308,85556,85608,85824,85868,86102,86418,86420,86910,87414,87866,118100,118106,118430,118572,118826,119090,119144,119358,119576,120282,120548,120584,120678,121562,121580,121898,122174,122204,122474,123200,123344,123986,124478,124964,125414,125936,126132,126548,126618,126762,127032,157466,158336,158492,158924,158946,159140,159162,159164,159410,160712,160778,161846,162002,162170,162398,163028,163298,163422,163692,163770,163968,164040,164168,164288,164810,164826,165302,165426,165498,165642,165914,166376,196854,196956,197070,197304,197858,197876,198090,198290,198474,198476,198528,198530,198674,198776,199014,199016,199032,199160,200396,200906,201212,201368,201536,202434,202718,202848,203274,203654,203706,203966,204200,204516,204518,204792,205494,205512,205658,205764,205766,236268,236756,236924,236970,237240,237242,237674,237840,238382,238526,238646,238652,238682,239132,239996,240272,240302,240428,240572,241298,241800,241944,242084,242214,242576,243062,243288,243512,244034]

private def P0 : List (ℕ × ℕ) := [(2, 4), (8, 256), (186, 101268894480408087091222348), (332, 173506787740275083488882831)]
private def P1 : List (ℕ × ℕ) := [(992, 80031337850437559935826296), (1260, 101561737891939149691790893), (1644, 506633633269235519797691857), (1878, 451361357692735672127051074)]
private def P2 : List (ℕ × ℕ) := [(2454, 325437339012099783279374764), (2456, 255054089993678058690476014), (3336, 393062469105831887705827348), (3464, 499131997791417710405664745)]
private def P3 : List (ℕ × ℕ) := [(3482, 223305330886925683709501986), (5246, 412327207858220730380593336), (6560, 244971931031553244716091147), (6830, 179433158928025721557573435)]
private def P4 : List (ℕ × ℕ) := [(6876, 163860608396004250669269022), (7362, 244742719313719520123633929), (7686, 466226750298689909100454402), (8034, 2078618826958378827526360)]
private def P5 : List (ℕ × ℕ) := [(8120, 335348288116930238049437206), (8664, 505226710955808229452573223), (8682, 135469464343430603634885205), (8966, 347703474005162764224702484)]
private def P6 : List (ℕ × ℕ) := [(39368, 68938607958975389982217162), (39390, 435216778644654045469604269), (39492, 149879268265436695064026351), (39606, 470046976045648952829494086)]
private def P7 : List (ℕ × ℕ) := [(40826, 49292766751942951754595520), (41042, 176384922532098191213959876), (41064, 445201730333348935888499410), (41066, 210764022251314131913463077)]
private def P8 : List (ℕ × ℕ) := [(41298, 173591740190375175224290681), (41372, 352187860931603292717102937), (41568, 156395843175394478075008402), (42270, 284332537114362415281571354)]
private def P9 : List (ℕ × ℕ) := [(42302, 137159989297411970285480569), (42614, 272697343876471819344193750), (43112, 91821642181156459519606201), (43404, 454919107723969803196948696)]
private def P10 : List (ℕ × ℕ) := [(43904, 137445278404409157686010070), (44732, 449715889708781340822937843), (44930, 380295761680157312130777157), (45810, 326626413591813649146856171)]
private def P11 : List (ℕ × ℕ) := [(45926, 517128960241706933990701372), (46070, 333827308943188256458067710), (46086, 205415458033038099503330197), (46190, 136142137470324636344270434)]
private def P12 : List (ℕ × ℕ) := [(46196, 339534669663008130617123440), (46712, 12358472702752828368664168), (47430, 298503794693026817584425505), (47886, 103659482858726397407665006)]
private def P13 : List (ℕ × ℕ) := [(78756, 138869241927637650356134189), (78758, 32129334683190064211025235), (78804, 154074921000253553812434499), (78972, 332848789982136358737041647)]
private def P14 : List (ℕ × ℕ) := [(78974, 284699893873824360521143546), (79506, 115045948967091338473876873), (79724, 229919068816404566308428613), (79776, 274674903694590895693457761)]
private def P15 : List (ℕ × ℕ) := [(79778, 52004348723642508346808002), (79922, 184024706100386066135120713), (80192, 339134027572104158586289819), (80214, 79237971270737257735023589)]
private def P16 : List (ℕ × ℕ) := [(80376, 52661615486099655957566968), (80378, 210646461944398623830267872), (80432, 117836373083869070661946162), (80576, 367635601535411015349655414)]
private def P17 : List (ℕ × ℕ) := [(80664, 511440428022153440598598816), (80934, 155073645282262244973673861), (81312, 160629871610135382018373153), (81636, 208058840800836560978504680)]
private def P18 : List (ℕ × ℕ) := [(82298, 487992101735117086997156545), (82478, 450074044021715601014083216), (82808, 325576767536640645594681352), (83270, 87412175705365496336092360)]
private def P19 : List (ℕ × ℕ) := [(83978, 287258863162507221547448581), (83988, 31706117030772950593872142), (84620, 328598582311514887364728309), (85038, 337982936648254997683168459)]
private def P20 : List (ℕ × ℕ) := [(85058, 245645412623860380318273604), (85236, 378911863029130103900644264), (85308, 331611626768854558472759107), (85556, 473348615824813025691546610)]
private def P21 : List (ℕ × ℕ) := [(85608, 345245765792769944587653355), (85824, 204724483978771480930693894), (85868, 485958607005879292332779050), (86102, 204536963474058808518914182)]
private def P22 : List (ℕ × ℕ) := [(86418, 272613944108505927783546919), (86420, 43760510379302636707164634), (86910, 83509019597483267266203256), (87414, 166526321007502905000650956)]
private def P23 : List (ℕ × ℕ) := [(87866, 32987915512130917665764113), (118100, 317742682301211504277112368), (118106, 448321612237835859621753754), (118430, 365832944702761132777001386)]
private def P24 : List (ℕ × ℕ) := [(118572, 380689508576216169052535476), (118826, 17688343118000246672144134), (119090, 25046381898780315049277122), (119144, 458065452018236967468462010)]
private def P25 : List (ℕ × ℕ) := [(119358, 407383867400438772741609541), (119576, 184019765031502359285316297), (120282, 395893519485959855011972159), (120548, 473426651399663001023486905)]
private def P26 : List (ℕ × ℕ) := [(120584, 461546969061734957316201187), (120678, 224252418251319801779841229), (121562, 305332346493577865081373340), (121580, 255644007955302457080819220)]
private def P27 : List (ℕ × ℕ) := [(121898, 8789855291403079217818540), (122174, 331673270821024954464864121), (122204, 15337473708641966388522598), (122474, 32251164378283126666660333)]
private def P28 : List (ℕ × ℕ) := [(123200, 501046354986691233242371180), (123344, 242625016616496494683149769), (123986, 156955678975609248838450603), (124478, 517859081762588652051729229)]
private def P29 : List (ℕ × ℕ) := [(124964, 77945294627218562921022775), (125414, 218199517729558399327691857), (125936, 53422126492524897428397454), (126132, 78941716103970312831287065)]
private def P30 : List (ℕ × ℕ) := [(126548, 147695723197000995730267120), (126618, 278507580371652691242985213), (126762, 138408506486848216844783776), (127032, 98929521606016717301435761)]
private def P31 : List (ℕ × ℕ) := [(157466, 494788362990153597771814111), (158336, 493886792783225806776238468), (158492, 93378011959949139304322764), (158924, 471753726251853746210478538)]
private def P32 : List (ℕ × ℕ) := [(158946, 53259247155082841266624021), (159140, 414641515754997008468461741), (159162, 235565089390277380526780332), (159164, 418912724533748984893609807)]
private def P33 : List (ℕ × ℕ) := [(159410, 77028747409061528624832667), (160712, 3855895263327364855875112), (160778, 130040491817645739920644330), (161846, 65495227568032673827059334)]
private def P34 : List (ℕ × ℕ) := [(162002, 213137608467919783570110328), (162170, 47099804985682069914922432), (162398, 501464227650973113530667442), (163028, 468512176499528994554115937)]
private def P35 : List (ℕ × ℕ) := [(163298, 404718915078751483062930091), (163422, 7124880662735704485848659), (163692, 46287784286674643972921302), (163770, 336165405803239236272804557)]
private def P36 : List (ℕ × ℕ) := [(163968, 95994866714599941165956431), (164040, 484015496112002136507453748), (164168, 128285439400644904155348679), (164288, 156695935894026106654648426)]
private def P37 : List (ℕ × ℕ) := [(164810, 239205954838034296077666826), (164826, 246456563858096052449008702), (165302, 511981661354619214129841617), (165426, 119993121265205407402563904)]
private def P38 : List (ℕ × ℕ) := [(165498, 207439804714034536770709009), (165642, 128532834740069751582882433), (165914, 268650210867394174158963811), (166376, 350176994468126389553809729)]
private def P39 : List (ℕ × ℕ) := [(196854, 499426570600775832114364501), (196956, 499859105630186706562354609), (197070, 475116967203251242757213998), (197304, 13214286016716277085312710)]
private def P40 : List (ℕ × ℕ) := [(197858, 326802565300718937363985327), (197876, 464237410909337716014642514), (198090, 11211231465440098333860619), (198290, 417240988448298204301244185)]
private def P41 : List (ℕ × ℕ) := [(198474, 61283771956545140064459241), (198476, 245135087826180560257836964), (198528, 237240769913830331284280905), (198530, 425615446627960787923612099)]
private def P42 : List (ℕ × ℕ) := [(198674, 377410480738417750137526093), (198776, 387361295923516661767718938), (199014, 312728341561751943892872091), (199016, 204218100192286701144465322)]
private def P43 : List (ℕ × ℕ) := [(199032, 68394793010228042549216059), (199160, 243092233493644575812613952), (200396, 391242889514009181345605419), (200906, 154604331174268923800611441)]
private def P44 : List (ℕ × ℕ) := [(201212, 504625656593098010727302170), (201368, 224847539989157743197243709), (201536, 114190828979420073421922440), (202434, 307887828768022533431419405)]
private def P45 : List (ℕ × ℕ) := [(202718, 96715788625126637321371564), (202848, 464111730986441124672820765), (203274, 58146157350054653423350159), (203654, 99187034600166066293944990)]
private def P46 : List (ℕ × ℕ) := [(203706, 12570726788768450996047369), (203966, 448703885372812307382314974), (204200, 276730611072500338747036132), (204516, 442270925460267214412404144)]
private def P47 : List (ℕ × ℕ) := [(204518, 199040802758987246009082013), (204792, 232826826720508521078782377), (205494, 138845329969076848896381361), (205512, 212345259838195504909746997)]
private def P48 : List (ℕ × ℕ) := [(205658, 47159592592072550315280322), (205764, 411910881886966716207632746), (205766, 77600628465785253189996421), (236268, 223006573423924575254905708)]
private def P49 : List (ℕ × ℕ) := [(236756, 363112463011414582043704741), (236924, 243208501214390885725112353), (236970, 359400286198131838528798594), (237240, 230162119466740455754922986)]
private def P50 : List (ℕ × ℕ) := [(237242, 397300844839601285806180423), (237674, 492110687657136423022683682), (237840, 471396110115184994221168807), (238382, 110137835253222892163598502)]
private def P51 : List (ℕ × ℕ) := [(238526, 206027307263950208669429977), (238646, 376500410368175135060635639), (238652, 22035144304623932059150930), (238682, 448662922220005845878893018)]
private def P52 : List (ℕ × ℕ) := [(239132, 290815586657833393538630122), (239996, 411674338979991122189952154), (240272, 78718465290218082191205628), (240302, 359785717822568908712109019)]
private def P53 : List (ℕ × ℕ) := [(240428, 520104096132447786187921969), (240572, 394550459795593854882992533), (241298, 158376819625337876069336764), (241800, 22448635117913699221036051)]
private def P54 : List (ℕ × ℕ) := [(241944, 310093138508314743577132381), (242084, 295689662381227278961710229), (242214, 316771458694194826062419563), (242576, 324642442905334030996470865)]
private def P55 : List (ℕ × ℕ) := [(243062, 255985044676739353639583302), (243288, 277451173284452094717865009), (243512, 64024387484447283914502013), (244034, 462430868241999631583398639)]

private theorem chk_0 : (P0.all checkPair) = true := by decide +kernel
private theorem chk_1 : (P1.all checkPair) = true := by decide +kernel
private theorem chk_2 : (P2.all checkPair) = true := by decide +kernel
private theorem chk_3 : (P3.all checkPair) = true := by decide +kernel
private theorem chk_4 : (P4.all checkPair) = true := by decide +kernel
private theorem chk_5 : (P5.all checkPair) = true := by decide +kernel
private theorem chk_6 : (P6.all checkPair) = true := by decide +kernel
private theorem chk_7 : (P7.all checkPair) = true := by decide +kernel
private theorem chk_8 : (P8.all checkPair) = true := by decide +kernel
private theorem chk_9 : (P9.all checkPair) = true := by decide +kernel
private theorem chk_10 : (P10.all checkPair) = true := by decide +kernel
private theorem chk_11 : (P11.all checkPair) = true := by decide +kernel
private theorem chk_12 : (P12.all checkPair) = true := by decide +kernel
private theorem chk_13 : (P13.all checkPair) = true := by decide +kernel
private theorem chk_14 : (P14.all checkPair) = true := by decide +kernel
private theorem chk_15 : (P15.all checkPair) = true := by decide +kernel
private theorem chk_16 : (P16.all checkPair) = true := by decide +kernel
private theorem chk_17 : (P17.all checkPair) = true := by decide +kernel
private theorem chk_18 : (P18.all checkPair) = true := by decide +kernel
private theorem chk_19 : (P19.all checkPair) = true := by decide +kernel
private theorem chk_20 : (P20.all checkPair) = true := by decide +kernel
private theorem chk_21 : (P21.all checkPair) = true := by decide +kernel
private theorem chk_22 : (P22.all checkPair) = true := by decide +kernel
private theorem chk_23 : (P23.all checkPair) = true := by decide +kernel
private theorem chk_24 : (P24.all checkPair) = true := by decide +kernel
private theorem chk_25 : (P25.all checkPair) = true := by decide +kernel
private theorem chk_26 : (P26.all checkPair) = true := by decide +kernel
private theorem chk_27 : (P27.all checkPair) = true := by decide +kernel
private theorem chk_28 : (P28.all checkPair) = true := by decide +kernel
private theorem chk_29 : (P29.all checkPair) = true := by decide +kernel
private theorem chk_30 : (P30.all checkPair) = true := by decide +kernel
private theorem chk_31 : (P31.all checkPair) = true := by decide +kernel
private theorem chk_32 : (P32.all checkPair) = true := by decide +kernel
private theorem chk_33 : (P33.all checkPair) = true := by decide +kernel
private theorem chk_34 : (P34.all checkPair) = true := by decide +kernel
private theorem chk_35 : (P35.all checkPair) = true := by decide +kernel
private theorem chk_36 : (P36.all checkPair) = true := by decide +kernel
private theorem chk_37 : (P37.all checkPair) = true := by decide +kernel
private theorem chk_38 : (P38.all checkPair) = true := by decide +kernel
private theorem chk_39 : (P39.all checkPair) = true := by decide +kernel
private theorem chk_40 : (P40.all checkPair) = true := by decide +kernel
private theorem chk_41 : (P41.all checkPair) = true := by decide +kernel
private theorem chk_42 : (P42.all checkPair) = true := by decide +kernel
private theorem chk_43 : (P43.all checkPair) = true := by decide +kernel
private theorem chk_44 : (P44.all checkPair) = true := by decide +kernel
private theorem chk_45 : (P45.all checkPair) = true := by decide +kernel
private theorem chk_46 : (P46.all checkPair) = true := by decide +kernel
private theorem chk_47 : (P47.all checkPair) = true := by decide +kernel
private theorem chk_48 : (P48.all checkPair) = true := by decide +kernel
private theorem chk_49 : (P49.all checkPair) = true := by decide +kernel
private theorem chk_50 : (P50.all checkPair) = true := by decide +kernel
private theorem chk_51 : (P51.all checkPair) = true := by decide +kernel
private theorem chk_52 : (P52.all checkPair) = true := by decide +kernel
private theorem chk_53 : (P53.all checkPair) = true := by decide +kernel
private theorem chk_54 : (P54.all checkPair) = true := by decide +kernel
private theorem chk_55 : (P55.all checkPair) = true := by decide +kernel

private def G0 : List (ℕ × ℕ) := P0 ++ P1 ++ P2 ++ P3 ++ P4 ++ P5 ++ P6 ++ P7
private def G1 : List (ℕ × ℕ) := P8 ++ P9 ++ P10 ++ P11 ++ P12 ++ P13 ++ P14 ++ P15
private def G2 : List (ℕ × ℕ) := P16 ++ P17 ++ P18 ++ P19 ++ P20 ++ P21 ++ P22 ++ P23
private def G3 : List (ℕ × ℕ) := P24 ++ P25 ++ P26 ++ P27 ++ P28 ++ P29 ++ P30 ++ P31
private def G4 : List (ℕ × ℕ) := P32 ++ P33 ++ P34 ++ P35 ++ P36 ++ P37 ++ P38 ++ P39
private def G5 : List (ℕ × ℕ) := P40 ++ P41 ++ P42 ++ P43 ++ P44 ++ P45 ++ P46 ++ P47
private def G6 : List (ℕ × ℕ) := P48 ++ P49 ++ P50 ++ P51 ++ P52 ++ P53 ++ P54 ++ P55

private theorem all_append8 {α : Type*} {f : α → Bool} {a b c d e g h i : List α}
    (ha : a.all f = true) (hb : b.all f = true) (hc : c.all f = true) (hd : d.all f = true)
    (he : e.all f = true) (hg : g.all f = true) (hh : h.all f = true) (hi : i.all f = true) :
    (a ++ b ++ c ++ d ++ e ++ g ++ h ++ i).all f = true := by
  simp only [List.all_append, ha, hb, hc, hd, he, hg, hh, hi, Bool.and_self]

private theorem gchk_0 : (G0.all checkPair) = true := all_append8 chk_0 chk_1 chk_2 chk_3 chk_4 chk_5 chk_6 chk_7
private theorem gchk_1 : (G1.all checkPair) = true := all_append8 chk_8 chk_9 chk_10 chk_11 chk_12 chk_13 chk_14 chk_15
private theorem gchk_2 : (G2.all checkPair) = true := all_append8 chk_16 chk_17 chk_18 chk_19 chk_20 chk_21 chk_22 chk_23
private theorem gchk_3 : (G3.all checkPair) = true := all_append8 chk_24 chk_25 chk_26 chk_27 chk_28 chk_29 chk_30 chk_31
private theorem gchk_4 : (G4.all checkPair) = true := all_append8 chk_32 chk_33 chk_34 chk_35 chk_36 chk_37 chk_38 chk_39
private theorem gchk_5 : (G5.all checkPair) = true := all_append8 chk_40 chk_41 chk_42 chk_43 chk_44 chk_45 chk_46 chk_47
private theorem gchk_6 : (G6.all checkPair) = true := all_append8 chk_48 chk_49 chk_50 chk_51 chk_52 chk_53 chk_54 chk_55

private def PAll : List (ℕ × ℕ) := G0 ++ G1 ++ G2 ++ G3 ++ G4 ++ G5 ++ G6

private theorem q1_eq_map_fst : Q1List = PAll.map Prod.fst := by
  decide +kernel

private theorem zero_not_mem_q1 : (0 : ℕ) ∉ Q1List := by
  decide +kernel

private theorem pall_ok : (PAll.all checkPair) = true := by
  unfold PAll
  simp only [List.all_append, gchk_0, gchk_1, gchk_2, gchk_3, gchk_4, gchk_5, gchk_6, Bool.and_self]

theorem main_proof : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro n hlo hhi hq1
  have hlt : n < 20920706406 := by
    by_contra hge
    have heq : n = 20920706406 := by omega
    subst heq
    have h0 : 20920706406 % 1062882 = 0 := by decide
    rw [h0] at hq1
    exact zero_not_mem_q1 hq1
  have hmem : n % 1062882 ∈ PAll.map Prod.fst := by rwa [← q1_eq_map_fst]
  obtain ⟨⟨c, x⟩, hcx, hceq⟩ := List.mem_map.mp hmem
  dsimp only at hceq
  have hok : checkPair (c, x) = true := List.all_eq_true.mp pall_ok (c, x) hcx
  exact checkPair_sound c x n hlo hlt hceq.symm hok

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1.main_proof
