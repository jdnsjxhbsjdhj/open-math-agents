import OMAReductions.R_oeis_a236673_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a236673.R1.H2.R1 at k = 10015. The finite window 10005 < k <= 10015 is certified from the last 60 decimal digits of 3^k. -/

namespace OMA.R_oeis_a236673_R1_H2_R1_H2_R1

private def M : ℕ := 10 ^ 60

private lemma sq_mod {e r : ℕ} (h : (3 : ℕ) ^ e % M = r) :
    (3 : ℕ) ^ (2 * e) % M = (r * r) % M := by
  rw [mul_comm 2 e, pow_mul, Nat.pow_mod, h, sq]

private lemma mul3_mod {e r : ℕ} (h : (3 : ℕ) ^ e % M = r) :
    (3 : ℕ) ^ (e + 1) % M = (r * 3) % M := by
  rw [pow_succ, Nat.mul_mod, h, show (3 : ℕ) % M = 3 by norm_num [M]]

private lemma digit_mem : ∀ (i X : ℕ), 10 ^ i ≤ X → (X / 10 ^ i) % 10 ∈ Nat.digits 10 X
  | 0, X, hX => by
      rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < X)]
      simp
  | i + 1, X, hX => by
      have hpos : 0 < X := lt_of_lt_of_le (by positivity) hX
      rw [Nat.digits_def' (by decide : 1 < 10) hpos]
      apply List.mem_cons_of_mem
      have hdiv : 10 ^ i ≤ X / 10 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by simpa [pow_succ] using hX)
      have heq : (X / 10 ^ (i + 1)) % 10 = ((X / 10) / 10 ^ i) % 10 := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [heq]
      exact digit_mem i (X / 10) hdiv

private lemma digit_from_mod60 {X R i d : ℕ} (hmod : X % M = R) (hi : i < 60)
    (hge : 10 ^ 60 ≤ X) (hd : (R / 10 ^ i) % 10 = d) : d ∈ Nat.digits 10 X := by
  have hsplit : 10 ^ 60 = 10 ^ i * (10 * 10 ^ (59 - i)) := by
    rw [← mul_assoc, ← pow_succ, ← pow_add, show i + 1 + (59 - i) = 60 by omega]
  set Q := X / 10 ^ 60
  have hX : X = R + 10 ^ i * (10 * (10 ^ (59 - i) * Q)) := by
    have hdiv := Nat.mod_add_div X (10 ^ 60)
    have hmod' : X % 10 ^ 60 = R := hmod
    rw [hmod'] at hdiv
    calc
      X = R + 10 ^ 60 * Q := hdiv.symm
      _ = R + 10 ^ i * (10 * 10 ^ (59 - i)) * Q := by rw [hsplit]
      _ = R + 10 ^ i * (10 * (10 ^ (59 - i) * Q)) := by ring
  have hdiv_eq : X / 10 ^ i = R / 10 ^ i + 10 * (10 ^ (59 - i) * Q) := by
    conv_lhs => rw [hX]
    exact Nat.add_mul_div_left R _ (by positivity : 0 < 10 ^ i)
  have hmod10 : (X / 10 ^ i) % 10 = d := by
    rw [hdiv_eq, Nat.add_mul_mod_self_left, hd]
  have hpow : 10 ^ i ≤ X := le_trans (Nat.pow_le_pow_right (by decide) hi.le) hge
  rw [← hmod10]
  exact digit_mem i X hpow

private lemma mod_pow3_10001 : (3 : ℕ) ^ 10001 % M = 557546606436244599678986656390892987651724494315619656600003 := by
  have e0 : (3 : ℕ) ^ 0 % M = 1 := by norm_num [M]
  have e1 : (3 : ℕ) ^ 1 % M = 3 := by rw [show (1 : ℕ) = 0 + 1 by norm_num, mul3_mod e0]; norm_num [M]
  have e2 : (3 : ℕ) ^ 2 % M = 9 := by rw [show (2 : ℕ) = 2 * 1 by norm_num, sq_mod e1]; norm_num [M]
  have e3 : (3 : ℕ) ^ 4 % M = 81 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, sq_mod e2]; norm_num [M]
  have e4 : (3 : ℕ) ^ 8 % M = 6561 := by rw [show (8 : ℕ) = 2 * 4 by norm_num, sq_mod e3]; norm_num [M]
  have e5 : (3 : ℕ) ^ 9 % M = 19683 := by rw [show (9 : ℕ) = 8 + 1 by norm_num, mul3_mod e4]; norm_num [M]
  have e6 : (3 : ℕ) ^ 18 % M = 387420489 := by rw [show (18 : ℕ) = 2 * 9 by norm_num, sq_mod e5]; norm_num [M]
  have e7 : (3 : ℕ) ^ 19 % M = 1162261467 := by rw [show (19 : ℕ) = 18 + 1 by norm_num, mul3_mod e6]; norm_num [M]
  have e8 : (3 : ℕ) ^ 38 % M = 1350851717672992089 := by rw [show (38 : ℕ) = 2 * 19 by norm_num, sq_mod e7]; norm_num [M]
  have e9 : (3 : ℕ) ^ 39 % M = 4052555153018976267 := by rw [show (39 : ℕ) = 38 + 1 by norm_num, mul3_mod e8]; norm_num [M]
  have e10 : (3 : ℕ) ^ 78 % M = 16423203268260658146231467800709255289 := by rw [show (78 : ℕ) = 2 * 39 by norm_num, sq_mod e9]; norm_num [M]
  have e11 : (3 : ℕ) ^ 156 % M = 563262106870407286853611938890184108047911269431464974473521 := by rw [show (156 : ℕ) = 2 * 78 by norm_num, sq_mod e10]; norm_num [M]
  have e12 : (3 : ℕ) ^ 312 % M = 359585486700313225701595838552106856020213734128131130137441 := by rw [show (312 : ℕ) = 2 * 156 by norm_num, sq_mod e11]; norm_num [M]
  have e13 : (3 : ℕ) ^ 624 % M = 467435539737555193301020337569970844818139685841295550028481 := by rw [show (624 : ℕ) = 2 * 312 by norm_num, sq_mod e12]; norm_num [M]
  have e14 : (3 : ℕ) ^ 625 % M = 402306619212665579903061012709912534454419057523886650085443 := by rw [show (625 : ℕ) = 624 + 1 by norm_num, mul3_mod e13]; norm_num [M]
  have e15 : (3 : ℕ) ^ 1250 % M = 480930727580387739038519385717573013177112249394079200506249 := by rw [show (1250 : ℕ) = 2 * 625 by norm_num, sq_mod e14]; norm_num [M]
  have e16 : (3 : ℕ) ^ 2500 % M = 242648878241756809221694960948643339814159646402097888050001 := by rw [show (2500 : ℕ) = 2 * 1250 by norm_num, sq_mod e15]; norm_num [M]
  have e17 : (3 : ℕ) ^ 5000 % M = 980398188591375023783468711359732633600493563136998276100001 := by rw [show (5000 : ℕ) = 2 * 2500 by norm_num, sq_mod e16]; norm_num [M]
  have e18 : (3 : ℕ) ^ 10000 % M = 519182202145414866559662218796964329217241498105206552200001 := by rw [show (10000 : ℕ) = 2 * 5000 by norm_num, sq_mod e17]; norm_num [M]
  have e19 : (3 : ℕ) ^ 10001 % M = 557546606436244599678986656390892987651724494315619656600003 := by rw [show (10001 : ℕ) = 10000 + 1 by norm_num, mul3_mod e18]; norm_num [M]
  exact e19

private lemma mod_pow3_10002 : (3 : ℕ) ^ 10002 % M = 672639819308733799036959969172678962955173482946858969800009 := by
  rw [show (10002 : ℕ) = 10001 + 1 by norm_num, mul3_mod mod_pow3_10001]; norm_num [M]

private lemma mod_pow3_10003 : (3 : ℕ) ^ 10003 % M = 17919457926201397110879907518036888865520448840576909400027 := by
  rw [show (10003 : ℕ) = 10002 + 1 by norm_num, mul3_mod mod_pow3_10002]; norm_num [M]

private lemma mod_pow3_10004 : (3 : ℕ) ^ 10004 % M = 53758373778604191332639722554110666596561346521730728200081 := by
  rw [show (10004 : ℕ) = 10003 + 1 by norm_num, mul3_mod mod_pow3_10003]; norm_num [M]

private lemma mod_pow3_10005 : (3 : ℕ) ^ 10005 % M = 161275121335812573997919167662331999789684039565192184600243 := by
  rw [show (10005 : ℕ) = 10004 + 1 by norm_num, mul3_mod mod_pow3_10004]; norm_num [M]

private lemma mod_pow3_10006 : (3 : ℕ) ^ 10006 % M = 483825364007437721993757502986995999369052118695576553800729 := by
  rw [show (10006 : ℕ) = 10005 + 1 by norm_num, mul3_mod mod_pow3_10005]; norm_num [M]

private lemma mod_pow3_10007 : (3 : ℕ) ^ 10007 % M = 451476092022313165981272508960987998107156356086729661402187 := by
  rw [show (10007 : ℕ) = 10006 + 1 by norm_num, mul3_mod mod_pow3_10006]; norm_num [M]

private lemma mod_pow3_10008 : (3 : ℕ) ^ 10008 % M = 354428276066939497943817526882963994321469068260188984206561 := by
  rw [show (10008 : ℕ) = 10007 + 1 by norm_num, mul3_mod mod_pow3_10007]; norm_num [M]

private lemma mod_pow3_10009 : (3 : ℕ) ^ 10009 % M = 63284828200818493831452580648891982964407204780566952619683 := by
  rw [show (10009 : ℕ) = 10008 + 1 by norm_num, mul3_mod mod_pow3_10008]; norm_num [M]

private lemma mod_pow3_10010 : (3 : ℕ) ^ 10010 % M = 189854484602455481494357741946675948893221614341700857859049 := by
  rw [show (10010 : ℕ) = 10009 + 1 by norm_num, mul3_mod mod_pow3_10009]; norm_num [M]

private lemma mod_pow3_10011 : (3 : ℕ) ^ 10011 % M = 569563453807366444483073225840027846679664843025102573577147 := by
  rw [show (10011 : ℕ) = 10010 + 1 by norm_num, mul3_mod mod_pow3_10010]; norm_num [M]

private lemma mod_pow3_10012 : (3 : ℕ) ^ 10012 % M = 708690361422099333449219677520083540038994529075307720731441 := by
  rw [show (10012 : ℕ) = 10011 + 1 by norm_num, mul3_mod mod_pow3_10011]; norm_num [M]

private lemma mod_pow3_10013 : (3 : ℕ) ^ 10013 % M = 126071084266298000347659032560250620116983587225923162194323 := by
  rw [show (10013 : ℕ) = 10012 + 1 by norm_num, mul3_mod mod_pow3_10012]; norm_num [M]

private lemma mod_pow3_10014 : (3 : ℕ) ^ 10014 % M = 378213252798894001042977097680751860350950761677769486582969 := by
  rw [show (10014 : ℕ) = 10013 + 1 by norm_num, mul3_mod mod_pow3_10013]; norm_num [M]

private lemma mod_pow3_10015 : (3 : ℕ) ^ 10015 % M = 134639758396682003128931293042255581052852285033308459748907 := by
  rw [show (10015 : ℕ) = 10014 + 1 by norm_num, mul3_mod mod_pow3_10014]; norm_num [M]

def H1 : Prop := ∀ k : ℕ, 10005 < k → k ≤ 10015 → OMA.S_oeis_a236673.IsPandigitalPow3 k

def H2 : Prop := ∀ k : ℕ, 10015 < k → OMA.S_oeis_a236673.IsPandigitalPow3 k

theorem H1_holds : H1 := by
  have h126 : 10 ^ 60 ≤ 3 ^ 126 := by norm_num
  intro k hklo hkhi
  interval_cases k
  · intro d hd
    have hge : 10 ^ 60 ≤ 3 ^ 10006 := le_trans h126 (Nat.pow_le_pow_right (by decide) (by decide))
    interval_cases d
    · exact digit_from_mod60 mod_pow3_10006 (i := 3) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10006 (i := 16) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10006 (i := 1) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10006 (i := 6) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10006 (i := 47) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10006 (i := 7) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10006 (i := 9) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10006 (i := 2) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10006 (i := 5) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10006 (i := 0) (by decide) hge (by decide)
  · intro d hd
    have hge : 10 ^ 60 ≤ 3 ^ 10007 := le_trans h126 (Nat.pow_le_pow_right (by decide) (by decide))
    interval_cases d
    · exact digit_from_mod60 mod_pow3_10007 (i := 4) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10007 (i := 2) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10007 (i := 3) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10007 (i := 17) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10007 (i := 5) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10007 (i := 16) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10007 (i := 7) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10007 (i := 0) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10007 (i := 1) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10007 (i := 9) (by decide) hge (by decide)
  · intro d hd
    have hge : 10 ^ 60 ≤ 3 ^ 10008 := le_trans h126 (Nat.pow_le_pow_right (by decide) (by decide))
    interval_cases d
    · exact digit_from_mod60 mod_pow3_10008 (i := 4) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10008 (i := 0) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10008 (i := 5) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10008 (i := 23) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10008 (i := 6) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10008 (i := 2) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10008 (i := 1) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10008 (i := 36) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10008 (i := 7) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10008 (i := 8) (by decide) hge (by decide)
  · intro d hd
    have hge : 10 ^ 60 ≤ 3 ^ 10009 := le_trans h126 (Nat.pow_le_pow_right (by decide) (by decide))
    interval_cases d
    · exact digit_from_mod60 mod_pow3_10009 (i := 12) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10009 (i := 4) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10009 (i := 6) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10009 (i := 0) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10009 (i := 15) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10009 (i := 7) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10009 (i := 2) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10009 (i := 14) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10009 (i := 1) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10009 (i := 3) (by decide) hge (by decide)
  · intro d hd
    have hge : 10 ^ 60 ≤ 3 ^ 10010 := le_trans h126 (Nat.pow_le_pow_right (by decide) (by decide))
    interval_cases d
    · exact digit_from_mod60 mod_pow3_10010 (i := 2) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10010 (i := 12) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10010 (i := 19) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10010 (i := 14) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10010 (i := 1) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10010 (i := 4) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10010 (i := 17) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10010 (i := 6) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10010 (i := 5) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10010 (i := 0) (by decide) hge (by decide)
  · intro d hd
    have hge : 10 ^ 60 ≤ 3 ^ 10011 := le_trans h126 (Nat.pow_le_pow_right (by decide) (by decide))
    interval_cases d
    · exact digit_from_mod60 mod_pow3_10011 (i := 10) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10011 (i := 2) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10011 (i := 9) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10011 (i := 6) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10011 (i := 1) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10011 (i := 5) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10011 (i := 19) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10011 (i := 0) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10011 (i := 17) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10011 (i := 21) (by decide) hge (by decide)
  · intro d hd
    have hge : 10 ^ 60 ≤ 3 ^ 10012 := le_trans h126 (Nat.pow_le_pow_right (by decide) (by decide))
    interval_cases d
    · exact digit_from_mod60 mod_pow3_10012 (i := 6) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10012 (i := 0) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10012 (i := 7) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10012 (i := 4) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10012 (i := 1) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10012 (i := 12) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10012 (i := 35) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10012 (i := 5) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10012 (i := 21) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10012 (i := 15) (by decide) hge (by decide)
  · intro d hd
    have hge : 10 ^ 60 ≤ 3 ^ 10013 := le_trans h126 (Nat.pow_le_pow_right (by decide) (by decide))
    interval_cases d
    · exact digit_from_mod60 mod_pow3_10013 (i := 24) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10013 (i := 5) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10013 (i := 1) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10013 (i := 0) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10013 (i := 3) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10013 (i := 12) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10013 (i := 7) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10013 (i := 15) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10013 (i := 16) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10013 (i := 4) (by decide) hge (by decide)
  · intro d hd
    have hge : 10 ^ 60 ≤ 3 ^ 10014 := le_trans h126 (Nat.pow_le_pow_right (by decide) (by decide))
    interval_cases d
    · exact digit_from_mod60 mod_pow3_10014 (i := 18) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10014 (i := 15) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10014 (i := 3) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10014 (i := 23) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10014 (i := 8) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10014 (i := 5) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10014 (i := 1) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10014 (i := 11) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10014 (i := 4) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10014 (i := 0) (by decide) hge (by decide)
  · intro d hd
    have hge : 10 ^ 60 ≤ 3 ^ 10015 := le_trans h126 (Nat.pow_le_pow_right (by decide) (by decide))
    interval_cases d
    · exact digit_from_mod60 mod_pow3_10015 (i := 1) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10015 (i := 24) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10015 (i := 17) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10015 (i := 11) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10015 (i := 4) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10015 (i := 7) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10015 (i := 47) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10015 (i := 0) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10015 (i := 3) (by decide) hge (by decide)
    · exact digit_from_mod60 mod_pow3_10015 (i := 2) (by decide) hge (by decide)

theorem main : H1 → H2 → OMA.R_oeis_a236673_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 10015
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a236673_R1_H2_R1_H2_R1
