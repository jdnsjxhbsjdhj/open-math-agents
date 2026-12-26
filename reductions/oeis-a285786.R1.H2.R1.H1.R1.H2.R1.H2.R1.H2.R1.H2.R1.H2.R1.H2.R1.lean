import OMAReductions.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a285786.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_1051 : ∃ p : ℕ, Nat.Prime p ∧ 1051 * (1051 + 1) < p ∧ p < (1051 + 1) ^ 2 :=
  ⟨1105661, (lucas_prime 1105661 2 [2, 2, 5, 59, 937] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ p : ℕ, Nat.Prime p ∧ 1052 * (1052 + 1) < p ∧ p < (1052 + 1) ^ 2 :=
  ⟨1107763, (lucas_prime 1107763 2 [2, 3, 184627] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ p : ℕ, Nat.Prime p ∧ 1053 * (1053 + 1) < p ∧ p < (1053 + 1) ^ 2 :=
  ⟨1109869, (lucas_prime 1109869 2 [2, 2, 3, 92489] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ p : ℕ, Nat.Prime p ∧ 1054 * (1054 + 1) < p ∧ p < (1054 + 1) ^ 2 :=
  ⟨1111991, (lucas_prime 1111991 11 [2, 5, 11, 11, 919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ p : ℕ, Nat.Prime p ∧ 1055 * (1055 + 1) < p ∧ p < (1055 + 1) ^ 2 :=
  ⟨1114111, (lucas_prime 1114111 3 [2, 3, 3, 5, 12379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ p : ℕ, Nat.Prime p ∧ 1056 * (1056 + 1) < p ∧ p < (1056 + 1) ^ 2 :=
  ⟨1116209, (lucas_prime 1116209 3 [2, 2, 2, 2, 69763] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ p : ℕ, Nat.Prime p ∧ 1057 * (1057 + 1) < p ∧ p < (1057 + 1) ^ 2 :=
  ⟨1118309, (lucas_prime 1118309 2 [2, 2, 279577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ p : ℕ, Nat.Prime p ∧ 1058 * (1058 + 1) < p ∧ p < (1058 + 1) ^ 2 :=
  ⟨1120423, (lucas_prime 1120423 3 [2, 3, 23, 23, 353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ p : ℕ, Nat.Prime p ∧ 1059 * (1059 + 1) < p ∧ p < (1059 + 1) ^ 2 :=
  ⟨1122551, (lucas_prime 1122551 17 [2, 5, 5, 11, 13, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ p : ℕ, Nat.Prime p ∧ 1060 * (1060 + 1) < p ∧ p < (1060 + 1) ^ 2 :=
  ⟨1124681, (lucas_prime 1124681 3 [2, 2, 2, 5, 31, 907] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ p : ℕ, Nat.Prime p ∧ 1061 * (1061 + 1) < p ∧ p < (1061 + 1) ^ 2 :=
  ⟨1126787, (lucas_prime 1126787 2 [2, 383, 1471] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ p : ℕ, Nat.Prime p ∧ 1062 * (1062 + 1) < p ∧ p < (1062 + 1) ^ 2 :=
  ⟨1128917, (lucas_prime 1128917 2 [2, 2, 282229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ p : ℕ, Nat.Prime p ∧ 1063 * (1063 + 1) < p ∧ p < (1063 + 1) ^ 2 :=
  ⟨1131047, (lucas_prime 1131047 5 [2, 7, 80789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ p : ℕ, Nat.Prime p ∧ 1064 * (1064 + 1) < p ∧ p < (1064 + 1) ^ 2 :=
  ⟨1133173, (lucas_prime 1133173 2 [2, 2, 3, 3, 31477] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ p : ℕ, Nat.Prime p ∧ 1065 * (1065 + 1) < p ∧ p < (1065 + 1) ^ 2 :=
  ⟨1135291, (lucas_prime 1135291 2 [2, 3, 5, 13, 41, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ p : ℕ, Nat.Prime p ∧ 1066 * (1066 + 1) < p ∧ p < (1066 + 1) ^ 2 :=
  ⟨1137427, (lucas_prime 1137427 2 [2, 3, 293, 647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ p : ℕ, Nat.Prime p ∧ 1067 * (1067 + 1) < p ∧ p < (1067 + 1) ^ 2 :=
  ⟨1139557, (lucas_prime 1139557 5 [2, 2, 3, 11, 89, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ p : ℕ, Nat.Prime p ∧ 1068 * (1068 + 1) < p ∧ p < (1068 + 1) ^ 2 :=
  ⟨1141717, (lucas_prime 1141717 2 [2, 2, 3, 95143] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ p : ℕ, Nat.Prime p ∧ 1069 * (1069 + 1) < p ∧ p < (1069 + 1) ^ 2 :=
  ⟨1143851, (lucas_prime 1143851 2 [2, 5, 5, 22877] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ p : ℕ, Nat.Prime p ∧ 1070 * (1070 + 1) < p ∧ p < (1070 + 1) ^ 2 :=
  ⟨1145971, (lucas_prime 1145971 2 [2, 3, 3, 5, 7, 17, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ p : ℕ, Nat.Prime p ∧ 1071 * (1071 + 1) < p ∧ p < (1071 + 1) ^ 2 :=
  ⟨1148167, (lucas_prime 1148167 3 [2, 3, 3, 227, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ p : ℕ, Nat.Prime p ∧ 1072 * (1072 + 1) < p ∧ p < (1072 + 1) ^ 2 :=
  ⟨1150301, (lucas_prime 1150301 2 [2, 2, 5, 5, 11503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ p : ℕ, Nat.Prime p ∧ 1073 * (1073 + 1) < p ∧ p < (1073 + 1) ^ 2 :=
  ⟨1152419, (lucas_prime 1152419 2 [2, 233, 2473] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ p : ℕ, Nat.Prime p ∧ 1074 * (1074 + 1) < p ∧ p < (1074 + 1) ^ 2 :=
  ⟨1154551, (lucas_prime 1154551 3 [2, 3, 5, 5, 43, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ p : ℕ, Nat.Prime p ∧ 1075 * (1075 + 1) < p ∧ p < (1075 + 1) ^ 2 :=
  ⟨1156709, (lucas_prime 1156709 2 [2, 2, 7, 109, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ p : ℕ, Nat.Prime p ∧ 1076 * (1076 + 1) < p ∧ p < (1076 + 1) ^ 2 :=
  ⟨1158863, (lucas_prime 1158863 5 [2, 71, 8161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ p : ℕ, Nat.Prime p ∧ 1077 * (1077 + 1) < p ∧ p < (1077 + 1) ^ 2 :=
  ⟨1161007, (lucas_prime 1161007 3 [2, 3, 7, 7, 11, 359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ p : ℕ, Nat.Prime p ∧ 1078 * (1078 + 1) < p ∧ p < (1078 + 1) ^ 2 :=
  ⟨1163167, (lucas_prime 1163167 3 [2, 3, 193861] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ p : ℕ, Nat.Prime p ∧ 1079 * (1079 + 1) < p ∧ p < (1079 + 1) ^ 2 :=
  ⟨1165349, (lucas_prime 1165349 2 [2, 2, 291337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ p : ℕ, Nat.Prime p ∧ 1080 * (1080 + 1) < p ∧ p < (1080 + 1) ^ 2 :=
  ⟨1167539, (lucas_prime 1167539 2 [2, 583769] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ p : ℕ, Nat.Prime p ∧ 1081 * (1081 + 1) < p ∧ p < (1081 + 1) ^ 2 :=
  ⟨1169647, (lucas_prime 1169647 5 [2, 3, 151, 1291] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ p : ℕ, Nat.Prime p ∧ 1082 * (1082 + 1) < p ∧ p < (1082 + 1) ^ 2 :=
  ⟨1171811, (lucas_prime 1171811 2 [2, 5, 17, 61, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ p : ℕ, Nat.Prime p ∧ 1083 * (1083 + 1) < p ∧ p < (1083 + 1) ^ 2 :=
  ⟨1173979, (lucas_prime 1173979 2 [2, 3, 3, 13, 29, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ p : ℕ, Nat.Prime p ∧ 1084 * (1084 + 1) < p ∧ p < (1084 + 1) ^ 2 :=
  ⟨1176163, (lucas_prime 1176163 3 [2, 3, 13, 17, 887] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ p : ℕ, Nat.Prime p ∧ 1085 * (1085 + 1) < p ∧ p < (1085 + 1) ^ 2 :=
  ⟨1178347, (lucas_prime 1178347 2 [2, 3, 13, 15107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ p : ℕ, Nat.Prime p ∧ 1086 * (1086 + 1) < p ∧ p < (1086 + 1) ^ 2 :=
  ⟨1180493, (lucas_prime 1180493 2 [2, 2, 295123] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ p : ℕ, Nat.Prime p ∧ 1087 * (1087 + 1) < p ∧ p < (1087 + 1) ^ 2 :=
  ⟨1182659, (lucas_prime 1182659 2 [2, 113, 5233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ p : ℕ, Nat.Prime p ∧ 1088 * (1088 + 1) < p ∧ p < (1088 + 1) ^ 2 :=
  ⟨1184837, (lucas_prime 1184837 2 [2, 2, 139, 2131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ p : ℕ, Nat.Prime p ∧ 1089 * (1089 + 1) < p ∧ p < (1089 + 1) ^ 2 :=
  ⟨1187023, (lucas_prime 1187023 5 [2, 3, 197837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ p : ℕ, Nat.Prime p ∧ 1090 * (1090 + 1) < p ∧ p < (1090 + 1) ^ 2 :=
  ⟨1189193, (lucas_prime 1189193 3 [2, 2, 2, 23, 23, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ p : ℕ, Nat.Prime p ∧ 1091 * (1091 + 1) < p ∧ p < (1091 + 1) ^ 2 :=
  ⟨1191373, (lucas_prime 1191373 6 [2, 2, 3, 7, 13, 1091] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ p : ℕ, Nat.Prime p ∧ 1092 * (1092 + 1) < p ∧ p < (1092 + 1) ^ 2 :=
  ⟨1193557, (lucas_prime 1193557 6 [2, 2, 3, 7, 13, 1093] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ p : ℕ, Nat.Prime p ∧ 1093 * (1093 + 1) < p ∧ p < (1093 + 1) ^ 2 :=
  ⟨1195751, (lucas_prime 1195751 7 [2, 5, 5, 5, 4783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ p : ℕ, Nat.Prime p ∧ 1094 * (1094 + 1) < p ∧ p < (1094 + 1) ^ 2 :=
  ⟨1197941, (lucas_prime 1197941 2 [2, 2, 5, 89, 673] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ p : ℕ, Nat.Prime p ∧ 1095 * (1095 + 1) < p ∧ p < (1095 + 1) ^ 2 :=
  ⟨1200139, (lucas_prime 1200139 10 [2, 3, 200023] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ p : ℕ, Nat.Prime p ∧ 1096 * (1096 + 1) < p ∧ p < (1096 + 1) ^ 2 :=
  ⟨1202317, (lucas_prime 1202317 2 [2, 2, 3, 100193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ p : ℕ, Nat.Prime p ∧ 1097 * (1097 + 1) < p ∧ p < (1097 + 1) ^ 2 :=
  ⟨1204507, (lucas_prime 1204507 5 [2, 3, 3, 61, 1097] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ p : ℕ, Nat.Prime p ∧ 1098 * (1098 + 1) < p ∧ p < (1098 + 1) ^ 2 :=
  ⟨1206703, (lucas_prime 1206703 7 [2, 3, 3, 7, 61, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ p : ℕ, Nat.Prime p ∧ 1099 * (1099 + 1) < p ∧ p < (1099 + 1) ^ 2 :=
  ⟨1208927, (lucas_prime 1208927 5 [2, 23, 41, 641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ p : ℕ, Nat.Prime p ∧ 1100 * (1100 + 1) < p ∧ p < (1100 + 1) ^ 2 :=
  ⟨1211141, (lucas_prime 1211141 2 [2, 2, 5, 7, 41, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ p : ℕ, Nat.Prime p ∧ 1101 * (1101 + 1) < p ∧ p < (1101 + 1) ^ 2 :=
  ⟨1213327, (lucas_prime 1213327 11 [2, 3, 3, 3, 22469] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ p : ℕ, Nat.Prime p ∧ 1102 * (1102 + 1) < p ∧ p < (1102 + 1) ^ 2 :=
  ⟨1215509, (lucas_prime 1215509 2 [2, 2, 7, 43411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ p : ℕ, Nat.Prime p ∧ 1103 * (1103 + 1) < p ∧ p < (1103 + 1) ^ 2 :=
  ⟨1217719, (lucas_prime 1217719 3 [2, 3, 3, 67651] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ p : ℕ, Nat.Prime p ∧ 1104 * (1104 + 1) < p ∧ p < (1104 + 1) ^ 2 :=
  ⟨1219931, (lucas_prime 1219931 2 [2, 5, 121993] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ p : ℕ, Nat.Prime p ∧ 1105 * (1105 + 1) < p ∧ p < (1105 + 1) ^ 2 :=
  ⟨1222157, (lucas_prime 1222157 2 [2, 2, 13, 19, 1237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ p : ℕ, Nat.Prime p ∧ 1106 * (1106 + 1) < p ∧ p < (1106 + 1) ^ 2 :=
  ⟨1224347, (lucas_prime 1224347 2 [2, 612173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ p : ℕ, Nat.Prime p ∧ 1107 * (1107 + 1) < p ∧ p < (1107 + 1) ^ 2 :=
  ⟨1226557, (lucas_prime 1226557 2 [2, 2, 3, 3, 3, 41, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ p : ℕ, Nat.Prime p ∧ 1108 * (1108 + 1) < p ∧ p < (1108 + 1) ^ 2 :=
  ⟨1228783, (lucas_prime 1228783 3 [2, 3, 204797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ p : ℕ, Nat.Prime p ∧ 1109 * (1109 + 1) < p ∧ p < (1109 + 1) ^ 2 :=
  ⟨1230997, (lucas_prime 1230997 2 [2, 2, 3, 13, 13, 607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ p : ℕ, Nat.Prime p ∧ 1110 * (1110 + 1) < p ∧ p < (1110 + 1) ^ 2 :=
  ⟨1233241, (lucas_prime 1233241 37 [2, 2, 2, 3, 5, 43, 239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ p : ℕ, Nat.Prime p ∧ 1111 * (1111 + 1) < p ∧ p < (1111 + 1) ^ 2 :=
  ⟨1235447, (lucas_prime 1235447 5 [2, 617723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ p : ℕ, Nat.Prime p ∧ 1112 * (1112 + 1) < p ∧ p < (1112 + 1) ^ 2 :=
  ⟨1237661, (lucas_prime 1237661 2 [2, 2, 5, 19, 3257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ p : ℕ, Nat.Prime p ∧ 1113 * (1113 + 1) < p ∧ p < (1113 + 1) ^ 2 :=
  ⟨1239893, (lucas_prime 1239893 2 [2, 2, 401, 773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ p : ℕ, Nat.Prime p ∧ 1114 * (1114 + 1) < p ∧ p < (1114 + 1) ^ 2 :=
  ⟨1242119, (lucas_prime 1242119 7 [2, 621059] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ p : ℕ, Nat.Prime p ∧ 1115 * (1115 + 1) < p ∧ p < (1115 + 1) ^ 2 :=
  ⟨1244357, (lucas_prime 1244357 2 [2, 2, 113, 2753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ p : ℕ, Nat.Prime p ∧ 1116 * (1116 + 1) < p ∧ p < (1116 + 1) ^ 2 :=
  ⟨1246573, (lucas_prime 1246573 5 [2, 2, 3, 3, 31, 1117] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ p : ℕ, Nat.Prime p ∧ 1117 * (1117 + 1) < p ∧ p < (1117 + 1) ^ 2 :=
  ⟨1248809, (lucas_prime 1248809 3 [2, 2, 2, 11, 23, 617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ p : ℕ, Nat.Prime p ∧ 1118 * (1118 + 1) < p ∧ p < (1118 + 1) ^ 2 :=
  ⟨1251043, (lucas_prime 1251043 2 [2, 3, 13, 43, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ p : ℕ, Nat.Prime p ∧ 1119 * (1119 + 1) < p ∧ p < (1119 + 1) ^ 2 :=
  ⟨1253323, (lucas_prime 1253323 2 [2, 3, 3, 7, 7, 7, 7, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ p : ℕ, Nat.Prime p ∧ 1120 * (1120 + 1) < p ∧ p < (1120 + 1) ^ 2 :=
  ⟨1255549, (lucas_prime 1255549 6 [2, 2, 3, 7, 14947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ p : ℕ, Nat.Prime p ∧ 1121 * (1121 + 1) < p ∧ p < (1121 + 1) ^ 2 :=
  ⟨1257787, (lucas_prime 1257787 3 [2, 3, 3, 69877] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ p : ℕ, Nat.Prime p ∧ 1122 * (1122 + 1) < p ∧ p < (1122 + 1) ^ 2 :=
  ⟨1260011, (lucas_prime 1260011 2 [2, 5, 126001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ p : ℕ, Nat.Prime p ∧ 1123 * (1123 + 1) < p ∧ p < (1123 + 1) ^ 2 :=
  ⟨1262269, (lucas_prime 1262269 6 [2, 2, 3, 3, 7, 5009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ p : ℕ, Nat.Prime p ∧ 1124 * (1124 + 1) < p ∧ p < (1124 + 1) ^ 2 :=
  ⟨1264537, (lucas_prime 1264537 5 [2, 2, 2, 3, 3, 7, 13, 193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ p : ℕ, Nat.Prime p ∧ 1125 * (1125 + 1) < p ∧ p < (1125 + 1) ^ 2 :=
  ⟨1266751, (lucas_prime 1266751 12 [2, 3, 3, 5, 5, 5, 563] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ p : ℕ, Nat.Prime p ∧ 1126 * (1126 + 1) < p ∧ p < (1126 + 1) ^ 2 :=
  ⟨1269007, (lucas_prime 1269007 3 [2, 3, 211501] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ p : ℕ, Nat.Prime p ∧ 1127 * (1127 + 1) < p ∧ p < (1127 + 1) ^ 2 :=
  ⟨1271293, (lucas_prime 1271293 2 [2, 2, 3, 11, 9631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ p : ℕ, Nat.Prime p ∧ 1128 * (1128 + 1) < p ∧ p < (1128 + 1) ^ 2 :=
  ⟨1273541, (lucas_prime 1273541 2 [2, 2, 5, 37, 1721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ p : ℕ, Nat.Prime p ∧ 1129 * (1129 + 1) < p ∧ p < (1129 + 1) ^ 2 :=
  ⟨1275779, (lucas_prime 1275779 2 [2, 7, 91127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ p : ℕ, Nat.Prime p ∧ 1130 * (1130 + 1) < p ∧ p < (1130 + 1) ^ 2 :=
  ⟨1278031, (lucas_prime 1278031 6 [2, 3, 5, 13, 29, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ p : ℕ, Nat.Prime p ∧ 1131 * (1131 + 1) < p ∧ p < (1131 + 1) ^ 2 :=
  ⟨1280297, (lucas_prime 1280297 3 [2, 2, 2, 19, 8423] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ p : ℕ, Nat.Prime p ∧ 1132 * (1132 + 1) < p ∧ p < (1132 + 1) ^ 2 :=
  ⟨1282571, (lucas_prime 1282571 2 [2, 5, 128257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ p : ℕ, Nat.Prime p ∧ 1133 * (1133 + 1) < p ∧ p < (1133 + 1) ^ 2 :=
  ⟨1284823, (lucas_prime 1284823 5 [2, 3, 3, 3, 3, 7, 11, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ p : ℕ, Nat.Prime p ∧ 1134 * (1134 + 1) < p ∧ p < (1134 + 1) ^ 2 :=
  ⟨1287101, (lucas_prime 1287101 2 [2, 2, 5, 5, 61, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ p : ℕ, Nat.Prime p ∧ 1135 * (1135 + 1) < p ∧ p < (1135 + 1) ^ 2 :=
  ⟨1289363, (lucas_prime 1289363 2 [2, 337, 1913] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ p : ℕ, Nat.Prime p ∧ 1136 * (1136 + 1) < p ∧ p < (1136 + 1) ^ 2 :=
  ⟨1291637, (lucas_prime 1291637 2 [2, 2, 137, 2357] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ p : ℕ, Nat.Prime p ∧ 1137 * (1137 + 1) < p ∧ p < (1137 + 1) ^ 2 :=
  ⟨1293917, (lucas_prime 1293917 2 [2, 2, 13, 149, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ p : ℕ, Nat.Prime p ∧ 1138 * (1138 + 1) < p ∧ p < (1138 + 1) ^ 2 :=
  ⟨1296187, (lucas_prime 1296187 3 [2, 3, 349, 619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ p : ℕ, Nat.Prime p ∧ 1139 * (1139 + 1) < p ∧ p < (1139 + 1) ^ 2 :=
  ⟨1298467, (lucas_prime 1298467 2 [2, 3, 3, 13, 31, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ p : ℕ, Nat.Prime p ∧ 1140 * (1140 + 1) < p ∧ p < (1140 + 1) ^ 2 :=
  ⟨1300751, (lucas_prime 1300751 11 [2, 5, 5, 5, 11, 11, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ p : ℕ, Nat.Prime p ∧ 1141 * (1141 + 1) < p ∧ p < (1141 + 1) ^ 2 :=
  ⟨1303031, (lucas_prime 1303031 7 [2, 5, 130303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ p : ℕ, Nat.Prime p ∧ 1142 * (1142 + 1) < p ∧ p < (1142 + 1) ^ 2 :=
  ⟨1305307, (lucas_prime 1305307 2 [2, 3, 3, 127, 571] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ p : ℕ, Nat.Prime p ∧ 1143 * (1143 + 1) < p ∧ p < (1143 + 1) ^ 2 :=
  ⟨1307627, (lucas_prime 1307627 2 [2, 421, 1553] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ p : ℕ, Nat.Prime p ∧ 1144 * (1144 + 1) < p ∧ p < (1144 + 1) ^ 2 :=
  ⟨1309883, (lucas_prime 1309883 2 [2, 7, 93563] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ p : ℕ, Nat.Prime p ∧ 1145 * (1145 + 1) < p ∧ p < (1145 + 1) ^ 2 :=
  ⟨1312177, (lucas_prime 1312177 5 [2, 2, 2, 2, 3, 27337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ p : ℕ, Nat.Prime p ∧ 1146 * (1146 + 1) < p ∧ p < (1146 + 1) ^ 2 :=
  ⟨1314463, (lucas_prime 1314463 3 [2, 3, 31, 37, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ p : ℕ, Nat.Prime p ∧ 1147 * (1147 + 1) < p ∧ p < (1147 + 1) ^ 2 :=
  ⟨1316761, (lucas_prime 1316761 14 [2, 2, 2, 3, 5, 10973] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ p : ℕ, Nat.Prime p ∧ 1148 * (1148 + 1) < p ∧ p < (1148 + 1) ^ 2 :=
  ⟨1319053, (lucas_prime 1319053 2 [2, 2, 3, 7, 41, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ p : ℕ, Nat.Prime p ∧ 1149 * (1149 + 1) < p ∧ p < (1149 + 1) ^ 2 :=
  ⟨1321351, (lucas_prime 1321351 3 [2, 3, 5, 5, 23, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ p : ℕ, Nat.Prime p ∧ 1150 * (1150 + 1) < p ∧ p < (1150 + 1) ^ 2 :=
  ⟨1323659, (lucas_prime 1323659 2 [2, 7, 94547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ p : ℕ, Nat.Prime p ∧ 1151 * (1151 + 1) < p ∧ p < (1151 + 1) ^ 2 :=
  ⟨1325959, (lucas_prime 1325959 3 [2, 3, 223, 991] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ p : ℕ, Nat.Prime p ∧ 1152 * (1152 + 1) < p ∧ p < (1152 + 1) ^ 2 :=
  ⟨1328269, (lucas_prime 1328269 2 [2, 2, 3, 71, 1559] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ p : ℕ, Nat.Prime p ∧ 1153 * (1153 + 1) < p ∧ p < (1153 + 1) ^ 2 :=
  ⟨1330577, (lucas_prime 1330577 3 [2, 2, 2, 2, 13, 6397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ p : ℕ, Nat.Prime p ∧ 1154 * (1154 + 1) < p ∧ p < (1154 + 1) ^ 2 :=
  ⟨1332893, (lucas_prime 1332893 2 [2, 2, 11, 30293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ p : ℕ, Nat.Prime p ∧ 1155 * (1155 + 1) < p ∧ p < (1155 + 1) ^ 2 :=
  ⟨1335199, (lucas_prime 1335199 3 [2, 3, 222533] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ p : ℕ, Nat.Prime p ∧ 1156 * (1156 + 1) < p ∧ p < (1156 + 1) ^ 2 :=
  ⟨1337507, (lucas_prime 1337507 2 [2, 73, 9161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ p : ℕ, Nat.Prime p ∧ 1157 * (1157 + 1) < p ∧ p < (1157 + 1) ^ 2 :=
  ⟨1339813, (lucas_prime 1339813 2 [2, 2, 3, 3, 37217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ p : ℕ, Nat.Prime p ∧ 1158 * (1158 + 1) < p ∧ p < (1158 + 1) ^ 2 :=
  ⟨1342139, (lucas_prime 1342139 2 [2, 7, 37, 2591] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ p : ℕ, Nat.Prime p ∧ 1159 * (1159 + 1) < p ∧ p < (1159 + 1) ^ 2 :=
  ⟨1344457, (lucas_prime 1344457 5 [2, 2, 2, 3, 3, 71, 263] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ p : ℕ, Nat.Prime p ∧ 1160 * (1160 + 1) < p ∧ p < (1160 + 1) ^ 2 :=
  ⟨1346773, (lucas_prime 1346773 11 [2, 2, 3, 7, 16033] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ p : ℕ, Nat.Prime p ∧ 1161 * (1161 + 1) < p ∧ p < (1161 + 1) ^ 2 :=
  ⟨1349087, (lucas_prime 1349087 5 [2, 17, 39679] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ p : ℕ, Nat.Prime p ∧ 1162 * (1162 + 1) < p ∧ p < (1162 + 1) ^ 2 :=
  ⟨1351417, (lucas_prime 1351417 5 [2, 2, 2, 3, 11, 5119] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ p : ℕ, Nat.Prime p ∧ 1163 * (1163 + 1) < p ∧ p < (1163 + 1) ^ 2 :=
  ⟨1353733, (lucas_prime 1353733 5 [2, 2, 3, 97, 1163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ p : ℕ, Nat.Prime p ∧ 1164 * (1164 + 1) < p ∧ p < (1164 + 1) ^ 2 :=
  ⟨1356067, (lucas_prime 1356067 2 [2, 3, 3, 75337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ p : ℕ, Nat.Prime p ∧ 1165 * (1165 + 1) < p ∧ p < (1165 + 1) ^ 2 :=
  ⟨1358393, (lucas_prime 1358393 3 [2, 2, 2, 7, 127, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ p : ℕ, Nat.Prime p ∧ 1166 * (1166 + 1) < p ∧ p < (1166 + 1) ^ 2 :=
  ⟨1360729, (lucas_prime 1360729 7 [2, 2, 2, 3, 3, 18899] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ p : ℕ, Nat.Prime p ∧ 1167 * (1167 + 1) < p ∧ p < (1167 + 1) ^ 2 :=
  ⟨1363069, (lucas_prime 1363069 10 [2, 2, 3, 3, 3, 3, 7, 601] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ p : ℕ, Nat.Prime p ∧ 1168 * (1168 + 1) < p ∧ p < (1168 + 1) ^ 2 :=
  ⟨1365431, (lucas_prime 1365431 7 [2, 5, 11, 12413] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ p : ℕ, Nat.Prime p ∧ 1169 * (1169 + 1) < p ∧ p < (1169 + 1) ^ 2 :=
  ⟨1367749, (lucas_prime 1367749 2 [2, 2, 3, 3, 37993] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ p : ℕ, Nat.Prime p ∧ 1170 * (1170 + 1) < p ∧ p < (1170 + 1) ^ 2 :=
  ⟨1370077, (lucas_prime 1370077 2 [2, 2, 3, 29, 31, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ p : ℕ, Nat.Prime p ∧ 1171 * (1171 + 1) < p ∧ p < (1171 + 1) ^ 2 :=
  ⟨1372417, (lucas_prime 1372417 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 1787] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ p : ℕ, Nat.Prime p ∧ 1172 * (1172 + 1) < p ∧ p < (1172 + 1) ^ 2 :=
  ⟨1374761, (lucas_prime 1374761 3 [2, 2, 2, 5, 34369] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ p : ℕ, Nat.Prime p ∧ 1173 * (1173 + 1) < p ∧ p < (1173 + 1) ^ 2 :=
  ⟨1377107, (lucas_prime 1377107 2 [2, 109, 6317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ p : ℕ, Nat.Prime p ∧ 1174 * (1174 + 1) < p ∧ p < (1174 + 1) ^ 2 :=
  ⟨1379461, (lucas_prime 1379461 11 [2, 2, 3, 5, 83, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ p : ℕ, Nat.Prime p ∧ 1175 * (1175 + 1) < p ∧ p < (1175 + 1) ^ 2 :=
  ⟨1381819, (lucas_prime 1381819 2 [2, 3, 230303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ p : ℕ, Nat.Prime p ∧ 1176 * (1176 + 1) < p ∧ p < (1176 + 1) ^ 2 :=
  ⟨1384171, (lucas_prime 1384171 10 [2, 3, 5, 29, 37, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ p : ℕ, Nat.Prime p ∧ 1177 * (1177 + 1) < p ∧ p < (1177 + 1) ^ 2 :=
  ⟨1386551, (lucas_prime 1386551 11 [2, 5, 5, 11, 2521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ p : ℕ, Nat.Prime p ∧ 1178 * (1178 + 1) < p ∧ p < (1178 + 1) ^ 2 :=
  ⟨1388873, (lucas_prime 1388873 3 [2, 2, 2, 127, 1367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ p : ℕ, Nat.Prime p ∧ 1179 * (1179 + 1) < p ∧ p < (1179 + 1) ^ 2 :=
  ⟨1391233, (lucas_prime 1391233 5 [2, 2, 2, 2, 2, 2, 2, 3, 3623] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ p : ℕ, Nat.Prime p ∧ 1180 * (1180 + 1) < p ∧ p < (1180 + 1) ^ 2 :=
  ⟨1393589, (lucas_prime 1393589 2 [2, 2, 7, 71, 701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ p : ℕ, Nat.Prime p ∧ 1181 * (1181 + 1) < p ∧ p < (1181 + 1) ^ 2 :=
  ⟨1395943, (lucas_prime 1395943 3 [2, 3, 197, 1181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ p : ℕ, Nat.Prime p ∧ 1182 * (1182 + 1) < p ∧ p < (1182 + 1) ^ 2 :=
  ⟨1398307, (lucas_prime 1398307 3 [2, 3, 7, 13, 13, 197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ p : ℕ, Nat.Prime p ∧ 1183 * (1183 + 1) < p ∧ p < (1183 + 1) ^ 2 :=
  ⟨1400687, (lucas_prime 1400687 5 [2, 7, 100049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ p : ℕ, Nat.Prime p ∧ 1184 * (1184 + 1) < p ∧ p < (1184 + 1) ^ 2 :=
  ⟨1403057, (lucas_prime 1403057 3 [2, 2, 2, 2, 87691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ p : ℕ, Nat.Prime p ∧ 1185 * (1185 + 1) < p ∧ p < (1185 + 1) ^ 2 :=
  ⟨1405421, (lucas_prime 1405421 2 [2, 2, 5, 70271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ p : ℕ, Nat.Prime p ∧ 1186 * (1186 + 1) < p ∧ p < (1186 + 1) ^ 2 :=
  ⟨1407793, (lucas_prime 1407793 17 [2, 2, 2, 2, 3, 139, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ p : ℕ, Nat.Prime p ∧ 1187 * (1187 + 1) < p ∧ p < (1187 + 1) ^ 2 :=
  ⟨1410163, (lucas_prime 1410163 2 [2, 3, 13, 101, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ p : ℕ, Nat.Prime p ∧ 1188 * (1188 + 1) < p ∧ p < (1188 + 1) ^ 2 :=
  ⟨1412539, (lucas_prime 1412539 2 [2, 3, 47, 5009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ p : ℕ, Nat.Prime p ∧ 1189 * (1189 + 1) < p ∧ p < (1189 + 1) ^ 2 :=
  ⟨1414913, (lucas_prime 1414913 3 [2, 2, 2, 2, 2, 2, 2, 2, 5527] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ p : ℕ, Nat.Prime p ∧ 1190 * (1190 + 1) < p ∧ p < (1190 + 1) ^ 2 :=
  ⟨1417301, (lucas_prime 1417301 3 [2, 2, 5, 5, 14173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ p : ℕ, Nat.Prime p ∧ 1191 * (1191 + 1) < p ∧ p < (1191 + 1) ^ 2 :=
  ⟨1419673, (lucas_prime 1419673 5 [2, 2, 2, 3, 149, 397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ p : ℕ, Nat.Prime p ∧ 1192 * (1192 + 1) < p ∧ p < (1192 + 1) ^ 2 :=
  ⟨1422061, (lucas_prime 1422061 17 [2, 2, 3, 5, 137, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ p : ℕ, Nat.Prime p ∧ 1193 * (1193 + 1) < p ∧ p < (1193 + 1) ^ 2 :=
  ⟨1424443, (lucas_prime 1424443 3 [2, 3, 199, 1193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ p : ℕ, Nat.Prime p ∧ 1194 * (1194 + 1) < p ∧ p < (1194 + 1) ^ 2 :=
  ⟨1426847, (lucas_prime 1426847 5 [2, 491, 1453] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ p : ℕ, Nat.Prime p ∧ 1195 * (1195 + 1) < p ∧ p < (1195 + 1) ^ 2 :=
  ⟨1429231, (lucas_prime 1429231 3 [2, 3, 5, 11, 61, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ p : ℕ, Nat.Prime p ∧ 1196 * (1196 + 1) < p ∧ p < (1196 + 1) ^ 2 :=
  ⟨1431613, (lucas_prime 1431613 2 [2, 2, 3, 3, 7, 13, 19, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ p : ℕ, Nat.Prime p ∧ 1197 * (1197 + 1) < p ∧ p < (1197 + 1) ^ 2 :=
  ⟨1434011, (lucas_prime 1434011 10 [2, 5, 143401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ p : ℕ, Nat.Prime p ∧ 1198 * (1198 + 1) < p ∧ p < (1198 + 1) ^ 2 :=
  ⟨1436411, (lucas_prime 1436411 6 [2, 5, 379, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ p : ℕ, Nat.Prime p ∧ 1199 * (1199 + 1) < p ∧ p < (1199 + 1) ^ 2 :=
  ⟨1438817, (lucas_prime 1438817 3 [2, 2, 2, 2, 2, 44963] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ p : ℕ, Nat.Prime p ∧ 1200 * (1200 + 1) < p ∧ p < (1200 + 1) ^ 2 :=
  ⟨1441201, (lucas_prime 1441201 7 [2, 2, 2, 2, 3, 5, 5, 1201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_1051_1075 (k : ℕ) (hlo : 1051 ≤ k) (hhi : k ≤ 1075) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
private theorem block_1076_1100 (k : ℕ) (hlo : 1076 ≤ k) (hhi : k ≤ 1100) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
private theorem block_1101_1125 (k : ℕ) (hlo : 1101 ≤ k) (hhi : k ≤ 1125) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
private theorem block_1126_1150 (k : ℕ) (hlo : 1126 ≤ k) (hhi : k ≤ 1150) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
private theorem block_1151_1175 (k : ℕ) (hlo : 1151 ≤ k) (hhi : k ≤ 1175) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
private theorem block_1176_1200 (k : ℕ) (hlo : 1176 ≤ k) (hhi : k ≤ 1200) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200

private theorem of_range (k : ℕ) (hlo : 1051 ≤ k) (hN : k ≤ 1200) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 1076 with h1076 | h1076
  · exact block_1051_1075 k hlo (Nat.lt_succ_iff.mp h1076) h0
  rcases Nat.lt_or_ge k 1101 with h1101 | h1101
  · exact block_1076_1100 k h1076 (Nat.lt_succ_iff.mp h1101) h0
  rcases Nat.lt_or_ge k 1126 with h1126 | h1126
  · exact block_1101_1125 k h1101 (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge k 1151 with h1151 | h1151
  · exact block_1126_1150 k h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge k 1176 with h1176 | h1176
  · exact block_1151_1175 k h1151 (Nat.lt_succ_iff.mp h1176) h0
  exact block_1176_1200 k h1176 hN h0

def H1 : Prop := ∀ k : ℕ, 1050 < k → k ≤ 1200 → (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 1200 < k → (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 1051 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 1200
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
