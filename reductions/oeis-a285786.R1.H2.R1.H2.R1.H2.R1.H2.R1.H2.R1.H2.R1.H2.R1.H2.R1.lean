import OMAReductions.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a285786.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_1051 : ∃ p : ℕ, Nat.Prime p ∧ (1051 + 1) ^ 2 < p ∧ p < (1051 + 1) * (1051 + 2) :=
  ⟨1106741, (lucas_prime 1106741 2 [2, 2, 5, 55337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ p : ℕ, Nat.Prime p ∧ (1052 + 1) ^ 2 < p ∧ p < (1052 + 1) * (1052 + 2) :=
  ⟨1108817, (lucas_prime 1108817 3 [2, 2, 2, 2, 37, 1873] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ p : ℕ, Nat.Prime p ∧ (1053 + 1) ^ 2 < p ∧ p < (1053 + 1) * (1053 + 2) :=
  ⟨1110917, (lucas_prime 1110917 3 [2, 2, 17, 17, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ p : ℕ, Nat.Prime p ∧ (1054 + 1) ^ 2 < p ∧ p < (1054 + 1) * (1054 + 2) :=
  ⟨1113029, (lucas_prime 1113029 3 [2, 2, 7, 127, 313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ p : ℕ, Nat.Prime p ∧ (1055 + 1) ^ 2 < p ∧ p < (1055 + 1) * (1055 + 2) :=
  ⟨1115189, (lucas_prime 1115189 2 [2, 2, 83, 3359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ p : ℕ, Nat.Prime p ∧ (1056 + 1) ^ 2 < p ∧ p < (1056 + 1) * (1056 + 2) :=
  ⟨1117253, (lucas_prime 1117253 2 [2, 2, 37, 7549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ p : ℕ, Nat.Prime p ∧ (1057 + 1) ^ 2 < p ∧ p < (1057 + 1) * (1057 + 2) :=
  ⟨1119389, (lucas_prime 1119389 2 [2, 2, 279847] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ p : ℕ, Nat.Prime p ∧ (1058 + 1) ^ 2 < p ∧ p < (1058 + 1) * (1058 + 2) :=
  ⟨1121509, (lucas_prime 1121509 10 [2, 2, 3, 3, 31153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ p : ℕ, Nat.Prime p ∧ (1059 + 1) ^ 2 < p ∧ p < (1059 + 1) * (1059 + 2) :=
  ⟨1123601, (lucas_prime 1123601 3 [2, 2, 2, 2, 5, 5, 53, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ p : ℕ, Nat.Prime p ∧ (1060 + 1) ^ 2 < p ∧ p < (1060 + 1) * (1060 + 2) :=
  ⟨1125739, (lucas_prime 1125739 2 [2, 3, 3, 3, 3, 6949] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ p : ℕ, Nat.Prime p ∧ (1061 + 1) ^ 2 < p ∧ p < (1061 + 1) * (1061 + 2) :=
  ⟨1127849, (lucas_prime 1127849 3 [2, 2, 2, 17, 8293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ p : ℕ, Nat.Prime p ∧ (1062 + 1) ^ 2 < p ∧ p < (1062 + 1) * (1062 + 2) :=
  ⟨1129991, (lucas_prime 1129991 11 [2, 5, 17, 17, 17, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ p : ℕ, Nat.Prime p ∧ (1063 + 1) ^ 2 < p ∧ p < (1063 + 1) * (1063 + 2) :=
  ⟨1132123, (lucas_prime 1132123 3 [2, 3, 188687] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ p : ℕ, Nat.Prime p ∧ (1064 + 1) ^ 2 < p ∧ p < (1064 + 1) * (1064 + 2) :=
  ⟨1134239, (lucas_prime 1134239 13 [2, 7, 81017] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ p : ℕ, Nat.Prime p ∧ (1065 + 1) ^ 2 < p ∧ p < (1065 + 1) * (1065 + 2) :=
  ⟨1136357, (lucas_prime 1136357 2 [2, 2, 13, 13, 41, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ p : ℕ, Nat.Prime p ∧ (1066 + 1) ^ 2 < p ∧ p < (1066 + 1) * (1066 + 2) :=
  ⟨1138519, (lucas_prime 1138519 3 [2, 3, 3, 19, 3329] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ p : ℕ, Nat.Prime p ∧ (1067 + 1) ^ 2 < p ∧ p < (1067 + 1) * (1067 + 2) :=
  ⟨1140637, (lucas_prime 1140637 2 [2, 2, 3, 7, 37, 367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ p : ℕ, Nat.Prime p ∧ (1068 + 1) ^ 2 < p ∧ p < (1068 + 1) * (1068 + 2) :=
  ⟨1142773, (lucas_prime 1142773 2 [2, 2, 3, 95231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ p : ℕ, Nat.Prime p ∧ (1069 + 1) ^ 2 < p ∧ p < (1069 + 1) * (1069 + 2) :=
  ⟨1144901, (lucas_prime 1144901 2 [2, 2, 5, 5, 107, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ p : ℕ, Nat.Prime p ∧ (1070 + 1) ^ 2 < p ∧ p < (1070 + 1) * (1070 + 2) :=
  ⟨1147043, (lucas_prime 1147043 2 [2, 13, 157, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ p : ℕ, Nat.Prime p ∧ (1071 + 1) ^ 2 < p ∧ p < (1071 + 1) * (1071 + 2) :=
  ⟨1149191, (lucas_prime 1149191 7 [2, 5, 7, 16417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ p : ℕ, Nat.Prime p ∧ (1072 + 1) ^ 2 < p ∧ p < (1072 + 1) * (1072 + 2) :=
  ⟨1151333, (lucas_prime 1151333 3 [2, 2, 7, 13, 3163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ p : ℕ, Nat.Prime p ∧ (1073 + 1) ^ 2 < p ∧ p < (1073 + 1) * (1073 + 2) :=
  ⟨1153483, (lucas_prime 1153483 2 [2, 3, 11, 17477] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ p : ℕ, Nat.Prime p ∧ (1074 + 1) ^ 2 < p ∧ p < (1074 + 1) * (1074 + 2) :=
  ⟨1155629, (lucas_prime 1155629 2 [2, 2, 288907] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ p : ℕ, Nat.Prime p ∧ (1075 + 1) ^ 2 < p ∧ p < (1075 + 1) * (1075 + 2) :=
  ⟨1157791, (lucas_prime 1157791 6 [2, 3, 5, 38593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ p : ℕ, Nat.Prime p ∧ (1076 + 1) ^ 2 < p ∧ p < (1076 + 1) * (1076 + 2) :=
  ⟨1159967, (lucas_prime 1159967 5 [2, 579983] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ p : ℕ, Nat.Prime p ∧ (1077 + 1) ^ 2 < p ∧ p < (1077 + 1) * (1077 + 2) :=
  ⟨1162093, (lucas_prime 1162093 5 [2, 2, 3, 113, 857] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ p : ℕ, Nat.Prime p ∧ (1078 + 1) ^ 2 < p ∧ p < (1078 + 1) * (1078 + 2) :=
  ⟨1164253, (lucas_prime 1164253 2 [2, 2, 3, 97021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ p : ℕ, Nat.Prime p ∧ (1079 + 1) ^ 2 < p ∧ p < (1079 + 1) * (1079 + 2) :=
  ⟨1166401, (lucas_prime 1166401 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ p : ℕ, Nat.Prime p ∧ (1080 + 1) ^ 2 < p ∧ p < (1080 + 1) * (1080 + 2) :=
  ⟨1168619, (lucas_prime 1168619 2 [2, 11, 11, 11, 439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ p : ℕ, Nat.Prime p ∧ (1081 + 1) ^ 2 < p ∧ p < (1081 + 1) * (1081 + 2) :=
  ⟨1170727, (lucas_prime 1170727 3 [2, 3, 195121] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ p : ℕ, Nat.Prime p ∧ (1082 + 1) ^ 2 < p ∧ p < (1082 + 1) * (1082 + 2) :=
  ⟨1172893, (lucas_prime 1172893 2 [2, 2, 3, 7, 13963] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ p : ℕ, Nat.Prime p ∧ (1083 + 1) ^ 2 < p ∧ p < (1083 + 1) * (1083 + 2) :=
  ⟨1175071, (lucas_prime 1175071 6 [2, 3, 5, 13, 23, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ p : ℕ, Nat.Prime p ∧ (1084 + 1) ^ 2 < p ∧ p < (1084 + 1) * (1084 + 2) :=
  ⟨1177237, (lucas_prime 1177237 2 [2, 2, 3, 3, 53, 617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ p : ℕ, Nat.Prime p ∧ (1085 + 1) ^ 2 < p ∧ p < (1085 + 1) * (1085 + 2) :=
  ⟨1179403, (lucas_prime 1179403 3 [2, 3, 7, 28081] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ p : ℕ, Nat.Prime p ∧ (1086 + 1) ^ 2 < p ∧ p < (1086 + 1) * (1086 + 2) :=
  ⟨1181573, (lucas_prime 1181573 2 [2, 2, 7, 19, 2221] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ p : ℕ, Nat.Prime p ∧ (1087 + 1) ^ 2 < p ∧ p < (1087 + 1) * (1087 + 2) :=
  ⟨1183753, (lucas_prime 1183753 15 [2, 2, 2, 3, 3, 41, 401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ p : ℕ, Nat.Prime p ∧ (1088 + 1) ^ 2 < p ∧ p < (1088 + 1) * (1088 + 2) :=
  ⟨1185929, (lucas_prime 1185929 3 [2, 2, 2, 53, 2797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ p : ℕ, Nat.Prime p ∧ (1089 + 1) ^ 2 < p ∧ p < (1089 + 1) * (1089 + 2) :=
  ⟨1188149, (lucas_prime 1188149 2 [2, 2, 13, 73, 313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ p : ℕ, Nat.Prime p ∧ (1090 + 1) ^ 2 < p ∧ p < (1090 + 1) * (1090 + 2) :=
  ⟨1190291, (lucas_prime 1190291 2 [2, 5, 37, 3217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ p : ℕ, Nat.Prime p ∧ (1091 + 1) ^ 2 < p ∧ p < (1091 + 1) * (1091 + 2) :=
  ⟨1192469, (lucas_prime 1192469 2 [2, 2, 241, 1237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ p : ℕ, Nat.Prime p ∧ (1092 + 1) ^ 2 < p ∧ p < (1092 + 1) * (1092 + 2) :=
  ⟨1194659, (lucas_prime 1194659 2 [2, 17, 41, 857] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ p : ℕ, Nat.Prime p ∧ (1093 + 1) ^ 2 < p ∧ p < (1093 + 1) * (1093 + 2) :=
  ⟨1196837, (lucas_prime 1196837 2 [2, 2, 547, 547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ p : ℕ, Nat.Prime p ∧ (1094 + 1) ^ 2 < p ∧ p < (1094 + 1) * (1094 + 2) :=
  ⟨1199039, (lucas_prime 1199039 7 [2, 599519] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ p : ℕ, Nat.Prime p ∧ (1095 + 1) ^ 2 < p ∧ p < (1095 + 1) * (1095 + 2) :=
  ⟨1201217, (lucas_prime 1201217 3 [2, 2, 2, 2, 2, 2, 137, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ p : ℕ, Nat.Prime p ∧ (1096 + 1) ^ 2 < p ∧ p < (1096 + 1) * (1096 + 2) :=
  ⟨1203421, (lucas_prime 1203421 6 [2, 2, 3, 5, 31, 647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ p : ℕ, Nat.Prime p ∧ (1097 + 1) ^ 2 < p ∧ p < (1097 + 1) * (1097 + 2) :=
  ⟨1205609, (lucas_prime 1205609 3 [2, 2, 2, 37, 4073] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ p : ℕ, Nat.Prime p ∧ (1098 + 1) ^ 2 < p ∧ p < (1098 + 1) * (1098 + 2) :=
  ⟨1207841, (lucas_prime 1207841 3 [2, 2, 2, 2, 2, 5, 7549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ p : ℕ, Nat.Prime p ∧ (1099 + 1) ^ 2 < p ∧ p < (1099 + 1) * (1099 + 2) :=
  ⟨1210003, (lucas_prime 1210003 2 [2, 3, 201667] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ p : ℕ, Nat.Prime p ∧ (1100 + 1) ^ 2 < p ∧ p < (1100 + 1) * (1100 + 2) :=
  ⟨1212221, (lucas_prime 1212221 3 [2, 2, 5, 60611] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ p : ℕ, Nat.Prime p ∧ (1101 + 1) ^ 2 < p ∧ p < (1101 + 1) * (1101 + 2) :=
  ⟨1214407, (lucas_prime 1214407 3 [2, 3, 3, 3, 43, 523] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ p : ℕ, Nat.Prime p ∧ (1102 + 1) ^ 2 < p ∧ p < (1102 + 1) * (1102 + 2) :=
  ⟨1216619, (lucas_prime 1216619 2 [2, 13, 73, 641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ p : ℕ, Nat.Prime p ∧ (1103 + 1) ^ 2 < p ∧ p < (1103 + 1) * (1103 + 2) :=
  ⟨1218821, (lucas_prime 1218821 2 [2, 2, 5, 149, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ p : ℕ, Nat.Prime p ∧ (1104 + 1) ^ 2 < p ∧ p < (1104 + 1) * (1104 + 2) :=
  ⟨1221029, (lucas_prime 1221029 2 [2, 2, 31, 43, 229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ p : ℕ, Nat.Prime p ∧ (1105 + 1) ^ 2 < p ∧ p < (1105 + 1) * (1105 + 2) :=
  ⟨1223237, (lucas_prime 1223237 2 [2, 2, 7, 7, 79, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ p : ℕ, Nat.Prime p ∧ (1106 + 1) ^ 2 < p ∧ p < (1106 + 1) * (1106 + 2) :=
  ⟨1225459, (lucas_prime 1225459 2 [2, 3, 3, 13, 5237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ p : ℕ, Nat.Prime p ∧ (1107 + 1) ^ 2 < p ∧ p < (1107 + 1) * (1107 + 2) :=
  ⟨1227683, (lucas_prime 1227683 2 [2, 613841] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ p : ℕ, Nat.Prime p ∧ (1108 + 1) ^ 2 < p ∧ p < (1108 + 1) * (1108 + 2) :=
  ⟨1229897, (lucas_prime 1229897 3 [2, 2, 2, 47, 3271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ p : ℕ, Nat.Prime p ∧ (1109 + 1) ^ 2 < p ∧ p < (1109 + 1) * (1109 + 2) :=
  ⟨1232171, (lucas_prime 1232171 2 [2, 5, 123217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ p : ℕ, Nat.Prime p ∧ (1110 + 1) ^ 2 < p ∧ p < (1110 + 1) * (1110 + 2) :=
  ⟨1234333, (lucas_prime 1234333 2 [2, 2, 3, 3, 3, 11, 1039] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ p : ℕ, Nat.Prime p ∧ (1111 + 1) ^ 2 < p ∧ p < (1111 + 1) * (1111 + 2) :=
  ⟨1236553, (lucas_prime 1236553 5 [2, 2, 2, 3, 67, 769] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ p : ℕ, Nat.Prime p ∧ (1112 + 1) ^ 2 < p ∧ p < (1112 + 1) * (1112 + 2) :=
  ⟨1238771, (lucas_prime 1238771 2 [2, 5, 13, 13, 733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ p : ℕ, Nat.Prime p ∧ (1113 + 1) ^ 2 < p ∧ p < (1113 + 1) * (1113 + 2) :=
  ⟨1240999, (lucas_prime 1240999 3 [2, 3, 11, 18803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ p : ℕ, Nat.Prime p ∧ (1114 + 1) ^ 2 < p ∧ p < (1114 + 1) * (1114 + 2) :=
  ⟨1243271, (lucas_prime 1243271 7 [2, 5, 7, 17761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ p : ℕ, Nat.Prime p ∧ (1115 + 1) ^ 2 < p ∧ p < (1115 + 1) * (1115 + 2) :=
  ⟨1245479, (lucas_prime 1245479 7 [2, 13, 47903] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ p : ℕ, Nat.Prime p ∧ (1116 + 1) ^ 2 < p ∧ p < (1116 + 1) * (1116 + 2) :=
  ⟨1247693, (lucas_prime 1247693 2 [2, 2, 19, 16417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ p : ℕ, Nat.Prime p ∧ (1117 + 1) ^ 2 < p ∧ p < (1117 + 1) * (1117 + 2) :=
  ⟨1249939, (lucas_prime 1249939 2 [2, 3, 3, 3, 79, 293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ p : ℕ, Nat.Prime p ∧ (1118 + 1) ^ 2 < p ∧ p < (1118 + 1) * (1118 + 2) :=
  ⟨1252177, (lucas_prime 1252177 5 [2, 2, 2, 2, 3, 19, 1373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ p : ℕ, Nat.Prime p ∧ (1119 + 1) ^ 2 < p ∧ p < (1119 + 1) * (1119 + 2) :=
  ⟨1254427, (lucas_prime 1254427 3 [2, 3, 209071] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ p : ℕ, Nat.Prime p ∧ (1120 + 1) ^ 2 < p ∧ p < (1120 + 1) * (1120 + 2) :=
  ⟨1256659, (lucas_prime 1256659 2 [2, 3, 13, 16111] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ p : ℕ, Nat.Prime p ∧ (1121 + 1) ^ 2 < p ∧ p < (1121 + 1) * (1121 + 2) :=
  ⟨1258889, (lucas_prime 1258889 3 [2, 2, 2, 37, 4253] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ p : ℕ, Nat.Prime p ∧ (1122 + 1) ^ 2 < p ∧ p < (1122 + 1) * (1122 + 2) :=
  ⟨1261133, (lucas_prime 1261133 2 [2, 2, 103, 3061] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ p : ℕ, Nat.Prime p ∧ (1123 + 1) ^ 2 < p ∧ p < (1123 + 1) * (1123 + 2) :=
  ⟨1263377, (lucas_prime 1263377 3 [2, 2, 2, 2, 281, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ p : ℕ, Nat.Prime p ∧ (1124 + 1) ^ 2 < p ∧ p < (1124 + 1) * (1124 + 2) :=
  ⟨1265639, (lucas_prime 1265639 7 [2, 11, 57529] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ p : ℕ, Nat.Prime p ∧ (1125 + 1) ^ 2 < p ∧ p < (1125 + 1) * (1125 + 2) :=
  ⟨1267883, (lucas_prime 1267883 2 [2, 7, 11, 8233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ p : ℕ, Nat.Prime p ∧ (1126 + 1) ^ 2 < p ∧ p < (1126 + 1) * (1126 + 2) :=
  ⟨1270141, (lucas_prime 1270141 2 [2, 2, 3, 5, 21169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ p : ℕ, Nat.Prime p ∧ (1127 + 1) ^ 2 < p ∧ p < (1127 + 1) * (1127 + 2) :=
  ⟨1272409, (lucas_prime 1272409 7 [2, 2, 2, 3, 53017] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ p : ℕ, Nat.Prime p ∧ (1128 + 1) ^ 2 < p ∧ p < (1128 + 1) * (1128 + 2) :=
  ⟨1274671, (lucas_prime 1274671 3 [2, 3, 3, 3, 5, 4721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ p : ℕ, Nat.Prime p ∧ (1129 + 1) ^ 2 < p ∧ p < (1129 + 1) * (1129 + 2) :=
  ⟨1276903, (lucas_prime 1276903 3 [2, 3, 3, 11, 6449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ p : ℕ, Nat.Prime p ∧ (1130 + 1) ^ 2 < p ∧ p < (1130 + 1) * (1130 + 2) :=
  ⟨1279163, (lucas_prime 1279163 2 [2, 173, 3697] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ p : ℕ, Nat.Prime p ∧ (1131 + 1) ^ 2 < p ∧ p < (1131 + 1) * (1131 + 2) :=
  ⟨1281431, (lucas_prime 1281431 13 [2, 5, 127, 1009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ p : ℕ, Nat.Prime p ∧ (1132 + 1) ^ 2 < p ∧ p < (1132 + 1) * (1132 + 2) :=
  ⟨1283701, (lucas_prime 1283701 2 [2, 2, 3, 5, 5, 11, 389] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ p : ℕ, Nat.Prime p ∧ (1133 + 1) ^ 2 < p ∧ p < (1133 + 1) * (1133 + 2) :=
  ⟨1285969, (lucas_prime 1285969 7 [2, 2, 2, 2, 3, 73, 367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ p : ℕ, Nat.Prime p ∧ (1134 + 1) ^ 2 < p ∧ p < (1134 + 1) * (1134 + 2) :=
  ⟨1288247, (lucas_prime 1288247 5 [2, 644123] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ p : ℕ, Nat.Prime p ∧ (1135 + 1) ^ 2 < p ∧ p < (1135 + 1) * (1135 + 2) :=
  ⟨1290503, (lucas_prime 1290503 5 [2, 271, 2381] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ p : ℕ, Nat.Prime p ∧ (1136 + 1) ^ 2 < p ∧ p < (1136 + 1) * (1136 + 2) :=
  ⟨1292783, (lucas_prime 1292783 5 [2, 17, 47, 809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ p : ℕ, Nat.Prime p ∧ (1137 + 1) ^ 2 < p ∧ p < (1137 + 1) * (1137 + 2) :=
  ⟨1295051, (lucas_prime 1295051 2 [2, 5, 5, 59, 439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ p : ℕ, Nat.Prime p ∧ (1138 + 1) ^ 2 < p ∧ p < (1138 + 1) * (1138 + 2) :=
  ⟨1297333, (lucas_prime 1297333 2 [2, 2, 3, 3, 36037] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ p : ℕ, Nat.Prime p ∧ (1139 + 1) ^ 2 < p ∧ p < (1139 + 1) * (1139 + 2) :=
  ⟨1299601, (lucas_prime 1299601 11 [2, 2, 2, 2, 3, 3, 5, 5, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ p : ℕ, Nat.Prime p ∧ (1140 + 1) ^ 2 < p ∧ p < (1140 + 1) * (1140 + 2) :=
  ⟨1301887, (lucas_prime 1301887 3 [2, 3, 3, 3, 24109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ p : ℕ, Nat.Prime p ∧ (1141 + 1) ^ 2 < p ∧ p < (1141 + 1) * (1141 + 2) :=
  ⟨1304167, (lucas_prime 1304167 5 [2, 3, 217361] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ p : ℕ, Nat.Prime p ∧ (1142 + 1) ^ 2 < p ∧ p < (1142 + 1) * (1142 + 2) :=
  ⟨1306451, (lucas_prime 1306451 2 [2, 5, 5, 17, 29, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ p : ℕ, Nat.Prime p ∧ (1143 + 1) ^ 2 < p ∧ p < (1143 + 1) * (1143 + 2) :=
  ⟨1308737, (lucas_prime 1308737 3 [2, 2, 2, 2, 2, 2, 11, 11, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ p : ℕ, Nat.Prime p ∧ (1144 + 1) ^ 2 < p ∧ p < (1144 + 1) * (1144 + 2) :=
  ⟨1311029, (lucas_prime 1311029 2 [2, 2, 327757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ p : ℕ, Nat.Prime p ∧ (1145 + 1) ^ 2 < p ∧ p < (1145 + 1) * (1145 + 2) :=
  ⟨1313317, (lucas_prime 1313317 2 [2, 2, 3, 3, 191, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ p : ℕ, Nat.Prime p ∧ (1146 + 1) ^ 2 < p ∧ p < (1146 + 1) * (1146 + 2) :=
  ⟨1315621, (lucas_prime 1315621 2 [2, 2, 3, 3, 5, 7309] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ p : ℕ, Nat.Prime p ∧ (1147 + 1) ^ 2 < p ∧ p < (1147 + 1) * (1147 + 2) :=
  ⟨1317917, (lucas_prime 1317917 2 [2, 2, 19, 17341] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ p : ℕ, Nat.Prime p ∧ (1148 + 1) ^ 2 < p ∧ p < (1148 + 1) * (1148 + 2) :=
  ⟨1320211, (lucas_prime 1320211 10 [2, 3, 3, 5, 14669] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ p : ℕ, Nat.Prime p ∧ (1149 + 1) ^ 2 < p ∧ p < (1149 + 1) * (1149 + 2) :=
  ⟨1322501, (lucas_prime 1322501 2 [2, 2, 5, 5, 5, 5, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ p : ℕ, Nat.Prime p ∧ (1150 + 1) ^ 2 < p ∧ p < (1150 + 1) * (1150 + 2) :=
  ⟨1324819, (lucas_prime 1324819 10 [2, 3, 3, 11, 6691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ p : ℕ, Nat.Prime p ∧ (1151 + 1) ^ 2 < p ∧ p < (1151 + 1) * (1151 + 2) :=
  ⟨1327111, (lucas_prime 1327111 3 [2, 3, 5, 31, 1427] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ p : ℕ, Nat.Prime p ∧ (1152 + 1) ^ 2 < p ∧ p < (1152 + 1) * (1152 + 2) :=
  ⟨1329437, (lucas_prime 1329437 2 [2, 2, 127, 2617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ p : ℕ, Nat.Prime p ∧ (1153 + 1) ^ 2 < p ∧ p < (1153 + 1) * (1153 + 2) :=
  ⟨1331719, (lucas_prime 1331719 3 [2, 3, 221953] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ p : ℕ, Nat.Prime p ∧ (1154 + 1) ^ 2 < p ∧ p < (1154 + 1) * (1154 + 2) :=
  ⟨1334057, (lucas_prime 1334057 3 [2, 2, 2, 103, 1619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ p : ℕ, Nat.Prime p ∧ (1155 + 1) ^ 2 < p ∧ p < (1155 + 1) * (1155 + 2) :=
  ⟨1336337, (lucas_prime 1336337 3 [2, 2, 2, 2, 17, 17, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ p : ℕ, Nat.Prime p ∧ (1156 + 1) ^ 2 < p ∧ p < (1156 + 1) * (1156 + 2) :=
  ⟨1338653, (lucas_prime 1338653 2 [2, 2, 7, 47809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ p : ℕ, Nat.Prime p ∧ (1157 + 1) ^ 2 < p ∧ p < (1157 + 1) * (1157 + 2) :=
  ⟨1340981, (lucas_prime 1340981 2 [2, 2, 5, 67049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ p : ℕ, Nat.Prime p ∧ (1158 + 1) ^ 2 < p ∧ p < (1158 + 1) * (1158 + 2) :=
  ⟨1343299, (lucas_prime 1343299 11 [2, 3, 11, 20353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ p : ℕ, Nat.Prime p ∧ (1159 + 1) ^ 2 < p ∧ p < (1159 + 1) * (1159 + 2) :=
  ⟨1345621, (lucas_prime 1345621 6 [2, 2, 3, 5, 41, 547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ p : ℕ, Nat.Prime p ∧ (1160 + 1) ^ 2 < p ∧ p < (1160 + 1) * (1160 + 2) :=
  ⟨1347937, (lucas_prime 1347937 7 [2, 2, 2, 2, 2, 3, 19, 739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ p : ℕ, Nat.Prime p ∧ (1161 + 1) ^ 2 < p ∧ p < (1161 + 1) * (1161 + 2) :=
  ⟨1350247, (lucas_prime 1350247 6 [2, 3, 139, 1619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ p : ℕ, Nat.Prime p ∧ (1162 + 1) ^ 2 < p ∧ p < (1162 + 1) * (1162 + 2) :=
  ⟨1352597, (lucas_prime 1352597 3 [2, 2, 7, 7, 67, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ p : ℕ, Nat.Prime p ∧ (1163 + 1) ^ 2 < p ∧ p < (1163 + 1) * (1163 + 2) :=
  ⟨1354901, (lucas_prime 1354901 3 [2, 2, 5, 5, 17, 797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ p : ℕ, Nat.Prime p ∧ (1164 + 1) ^ 2 < p ∧ p < (1164 + 1) * (1164 + 2) :=
  ⟨1357333, (lucas_prime 1357333 6 [2, 2, 3, 113111] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ p : ℕ, Nat.Prime p ∧ (1165 + 1) ^ 2 < p ∧ p < (1165 + 1) * (1165 + 2) :=
  ⟨1359563, (lucas_prime 1359563 2 [2, 679781] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ p : ℕ, Nat.Prime p ∧ (1166 + 1) ^ 2 < p ∧ p < (1166 + 1) * (1166 + 2) :=
  ⟨1361903, (lucas_prime 1361903 5 [2, 683, 997] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ p : ℕ, Nat.Prime p ∧ (1167 + 1) ^ 2 < p ∧ p < (1167 + 1) * (1167 + 2) :=
  ⟨1364239, (lucas_prime 1364239 3 [2, 3, 3, 19, 3989] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ p : ℕ, Nat.Prime p ∧ (1168 + 1) ^ 2 < p ∧ p < (1168 + 1) * (1168 + 2) :=
  ⟨1366577, (lucas_prime 1366577 3 [2, 2, 2, 2, 85411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ p : ℕ, Nat.Prime p ∧ (1169 + 1) ^ 2 < p ∧ p < (1169 + 1) * (1169 + 2) :=
  ⟨1368907, (lucas_prime 1368907 3 [2, 3, 7, 11, 2963] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ p : ℕ, Nat.Prime p ∧ (1170 + 1) ^ 2 < p ∧ p < (1170 + 1) * (1170 + 2) :=
  ⟨1371259, (lucas_prime 1371259 3 [2, 3, 3, 7, 10883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ p : ℕ, Nat.Prime p ∧ (1171 + 1) ^ 2 < p ∧ p < (1171 + 1) * (1171 + 2) :=
  ⟨1373591, (lucas_prime 1373591 7 [2, 5, 137359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ p : ℕ, Nat.Prime p ∧ (1172 + 1) ^ 2 < p ∧ p < (1172 + 1) * (1172 + 2) :=
  ⟨1375937, (lucas_prime 1375937 3 [2, 2, 2, 2, 2, 2, 21499] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ p : ℕ, Nat.Prime p ∧ (1173 + 1) ^ 2 < p ∧ p < (1173 + 1) * (1173 + 2) :=
  ⟨1378277, (lucas_prime 1378277 2 [2, 2, 587, 587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ p : ℕ, Nat.Prime p ∧ (1174 + 1) ^ 2 < p ∧ p < (1174 + 1) * (1174 + 2) :=
  ⟨1380629, (lucas_prime 1380629 2 [2, 2, 547, 631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ p : ℕ, Nat.Prime p ∧ (1175 + 1) ^ 2 < p ∧ p < (1175 + 1) * (1175 + 2) :=
  ⟨1382977, (lucas_prime 1382977 17 [2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ p : ℕ, Nat.Prime p ∧ (1176 + 1) ^ 2 < p ∧ p < (1176 + 1) * (1176 + 2) :=
  ⟨1385333, (lucas_prime 1385333 2 [2, 2, 13, 26641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ p : ℕ, Nat.Prime p ∧ (1177 + 1) ^ 2 < p ∧ p < (1177 + 1) * (1177 + 2) :=
  ⟨1387691, (lucas_prime 1387691 2 [2, 5, 151, 919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ p : ℕ, Nat.Prime p ∧ (1178 + 1) ^ 2 < p ∧ p < (1178 + 1) * (1178 + 2) :=
  ⟨1390043, (lucas_prime 1390043 2 [2, 695021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ p : ℕ, Nat.Prime p ∧ (1179 + 1) ^ 2 < p ∧ p < (1179 + 1) * (1179 + 2) :=
  ⟨1392407, (lucas_prime 1392407 5 [2, 29, 24007] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ p : ℕ, Nat.Prime p ∧ (1180 + 1) ^ 2 < p ∧ p < (1180 + 1) * (1180 + 2) :=
  ⟨1394777, (lucas_prime 1394777 3 [2, 2, 2, 174347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ p : ℕ, Nat.Prime p ∧ (1181 + 1) ^ 2 < p ∧ p < (1181 + 1) * (1181 + 2) :=
  ⟨1397131, (lucas_prime 1397131 2 [2, 3, 5, 7, 6653] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ p : ℕ, Nat.Prime p ∧ (1182 + 1) ^ 2 < p ∧ p < (1182 + 1) * (1182 + 2) :=
  ⟨1399493, (lucas_prime 1399493 2 [2, 2, 181, 1933] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ p : ℕ, Nat.Prime p ∧ (1183 + 1) ^ 2 < p ∧ p < (1183 + 1) * (1183 + 2) :=
  ⟨1401857, (lucas_prime 1401857 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ p : ℕ, Nat.Prime p ∧ (1184 + 1) ^ 2 < p ∧ p < (1184 + 1) * (1184 + 2) :=
  ⟨1404229, (lucas_prime 1404229 2 [2, 2, 3, 7, 73, 229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ p : ℕ, Nat.Prime p ∧ (1185 + 1) ^ 2 < p ∧ p < (1185 + 1) * (1185 + 2) :=
  ⟨1406609, (lucas_prime 1406609 11 [2, 2, 2, 2, 7, 19, 661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ p : ℕ, Nat.Prime p ∧ (1186 + 1) ^ 2 < p ∧ p < (1186 + 1) * (1186 + 2) :=
  ⟨1408987, (lucas_prime 1408987 2 [2, 3, 3, 78277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ p : ℕ, Nat.Prime p ∧ (1187 + 1) ^ 2 < p ∧ p < (1187 + 1) * (1187 + 2) :=
  ⟨1411369, (lucas_prime 1411369 17 [2, 2, 2, 3, 7, 31, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ p : ℕ, Nat.Prime p ∧ (1188 + 1) ^ 2 < p ∧ p < (1188 + 1) * (1188 + 2) :=
  ⟨1413749, (lucas_prime 1413749 2 [2, 2, 7, 7, 7213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ p : ℕ, Nat.Prime p ∧ (1189 + 1) ^ 2 < p ∧ p < (1189 + 1) * (1189 + 2) :=
  ⟨1416109, (lucas_prime 1416109 2 [2, 2, 3, 19, 6211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ p : ℕ, Nat.Prime p ∧ (1190 + 1) ^ 2 < p ∧ p < (1190 + 1) * (1190 + 2) :=
  ⟨1418491, (lucas_prime 1418491 2 [2, 3, 3, 5, 15761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ p : ℕ, Nat.Prime p ∧ (1191 + 1) ^ 2 < p ∧ p < (1191 + 1) * (1191 + 2) :=
  ⟨1420879, (lucas_prime 1420879 3 [2, 3, 236813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ p : ℕ, Nat.Prime p ∧ (1192 + 1) ^ 2 < p ∧ p < (1192 + 1) * (1192 + 2) :=
  ⟨1423259, (lucas_prime 1423259 2 [2, 711629] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ p : ℕ, Nat.Prime p ∧ (1193 + 1) ^ 2 < p ∧ p < (1193 + 1) * (1193 + 2) :=
  ⟨1425649, (lucas_prime 1425649 17 [2, 2, 2, 2, 3, 7, 4243] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ p : ℕ, Nat.Prime p ∧ (1194 + 1) ^ 2 < p ∧ p < (1194 + 1) * (1194 + 2) :=
  ⟨1428029, (lucas_prime 1428029 2 [2, 2, 7, 51001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ p : ℕ, Nat.Prime p ∧ (1195 + 1) ^ 2 < p ∧ p < (1195 + 1) * (1195 + 2) :=
  ⟨1430419, (lucas_prime 1430419 2 [2, 3, 11, 21673] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ p : ℕ, Nat.Prime p ∧ (1196 + 1) ^ 2 < p ∧ p < (1196 + 1) * (1196 + 2) :=
  ⟨1432813, (lucas_prime 1432813 2 [2, 2, 3, 139, 859] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ p : ℕ, Nat.Prime p ∧ (1197 + 1) ^ 2 < p ∧ p < (1197 + 1) * (1197 + 2) :=
  ⟨1435219, (lucas_prime 1435219 2 [2, 3, 251, 953] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ p : ℕ, Nat.Prime p ∧ (1198 + 1) ^ 2 < p ∧ p < (1198 + 1) * (1198 + 2) :=
  ⟨1437607, (lucas_prime 1437607 3 [2, 3, 3, 79867] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ p : ℕ, Nat.Prime p ∧ (1199 + 1) ^ 2 < p ∧ p < (1199 + 1) * (1199 + 2) :=
  ⟨1440011, (lucas_prime 1440011 6 [2, 5, 11, 13, 19, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ p : ℕ, Nat.Prime p ∧ (1200 + 1) ^ 2 < p ∧ p < (1200 + 1) * (1200 + 2) :=
  ⟨1442411, (lucas_prime 1442411 2 [2, 5, 144241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_1051_1075 (k : ℕ) (hlo : 1051 ≤ k) (hhi : k ≤ 1075) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_1076_1100 (k : ℕ) (hlo : 1076 ≤ k) (hhi : k ≤ 1100) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_1101_1125 (k : ℕ) (hlo : 1101 ≤ k) (hhi : k ≤ 1125) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_1126_1150 (k : ℕ) (hlo : 1126 ≤ k) (hhi : k ≤ 1150) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_1151_1175 (k : ℕ) (hlo : 1151 ≤ k) (hhi : k ≤ 1175) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_1176_1200 (k : ℕ) (hlo : 1176 ≤ k) (hhi : k ≤ 1200) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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

private theorem of_range (k : ℕ) (hlo : 1051 ≤ k) (hN : k ≤ 1200) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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

def H1 : Prop := ∀ k : ℕ, 1050 < k → k ≤ 1200 → (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

def H2 : Prop := ∀ k : ℕ, 1200 < k → (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 1051 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 1200
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
