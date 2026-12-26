import OMAReductions.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a309121.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at j = 1270 (cases in [1121, 1270]). -/

namespace OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_1121 : ∃ p : ℕ, Nat.Prime p ∧ (1121 ^ 2 + 3 * 1121 - 2) / 2 ≤ p ∧ p ≤ 1121 * (1121 + 5) / 2 :=
  ⟨630017, (lucas_prime 630017 3 [2, 2, 2, 2, 2, 2, 2, 2, 23, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ p : ℕ, Nat.Prime p ∧ (1122 ^ 2 + 3 * 1122 - 2) / 2 ≤ p ∧ p ≤ 1122 * (1122 + 5) / 2 :=
  ⟨631133, (lucas_prime 631133 2 [2, 2, 83, 1901] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ p : ℕ, Nat.Prime p ∧ (1123 ^ 2 + 3 * 1123 - 2) / 2 ≤ p ∧ p ≤ 1123 * (1123 + 5) / 2 :=
  ⟨632251, (lucas_prime 632251 2 [2, 3, 3, 5, 5, 5, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ p : ℕ, Nat.Prime p ∧ (1124 ^ 2 + 3 * 1124 - 2) / 2 ≤ p ∧ p ≤ 1124 * (1124 + 5) / 2 :=
  ⟨633377, (lucas_prime 633377 3 [2, 2, 2, 2, 2, 19793] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ p : ℕ, Nat.Prime p ∧ (1125 ^ 2 + 3 * 1125 - 2) / 2 ≤ p ∧ p ≤ 1125 * (1125 + 5) / 2 :=
  ⟨634499, (lucas_prime 634499 2 [2, 281, 1129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ p : ℕ, Nat.Prime p ∧ (1126 ^ 2 + 3 * 1126 - 2) / 2 ≤ p ∧ p ≤ 1126 * (1126 + 5) / 2 :=
  ⟨635639, (lucas_prime 635639 7 [2, 89, 3571] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ p : ℕ, Nat.Prime p ∧ (1127 ^ 2 + 3 * 1127 - 2) / 2 ≤ p ∧ p ≤ 1127 * (1127 + 5) / 2 :=
  ⟨636761, (lucas_prime 636761 3 [2, 2, 2, 5, 15919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ p : ℕ, Nat.Prime p ∧ (1128 ^ 2 + 3 * 1128 - 2) / 2 ≤ p ∧ p ≤ 1128 * (1128 + 5) / 2 :=
  ⟨637883, (lucas_prime 637883 2 [2, 7, 7, 23, 283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ p : ℕ, Nat.Prime p ∧ (1129 ^ 2 + 3 * 1129 - 2) / 2 ≤ p ∧ p ≤ 1129 * (1129 + 5) / 2 :=
  ⟨639043, (lucas_prime 639043 2 [2, 3, 73, 1459] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ p : ℕ, Nat.Prime p ∧ (1130 ^ 2 + 3 * 1130 - 2) / 2 ≤ p ∧ p ≤ 1130 * (1130 + 5) / 2 :=
  ⟨640151, (lucas_prime 640151 7 [2, 5, 5, 7, 31, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ p : ℕ, Nat.Prime p ∧ (1131 ^ 2 + 3 * 1131 - 2) / 2 ≤ p ∧ p ≤ 1131 * (1131 + 5) / 2 :=
  ⟨641279, (lucas_prime 641279 11 [2, 11, 103, 283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ p : ℕ, Nat.Prime p ∧ (1132 ^ 2 + 3 * 1132 - 2) / 2 ≤ p ∧ p ≤ 1132 * (1132 + 5) / 2 :=
  ⟨642419, (lucas_prime 642419 6 [2, 7, 45887] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ p : ℕ, Nat.Prime p ∧ (1133 ^ 2 + 3 * 1133 - 2) / 2 ≤ p ∧ p ≤ 1133 * (1133 + 5) / 2 :=
  ⟨643547, (lucas_prime 643547 2 [2, 233, 1381] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ p : ℕ, Nat.Prime p ∧ (1134 ^ 2 + 3 * 1134 - 2) / 2 ≤ p ∧ p ≤ 1134 * (1134 + 5) / 2 :=
  ⟨644687, (lucas_prime 644687 5 [2, 7, 46049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ p : ℕ, Nat.Prime p ∧ (1135 ^ 2 + 3 * 1135 - 2) / 2 ≤ p ∧ p ≤ 1135 * (1135 + 5) / 2 :=
  ⟨645833, (lucas_prime 645833 3 [2, 2, 2, 11, 41, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ p : ℕ, Nat.Prime p ∧ (1136 ^ 2 + 3 * 1136 - 2) / 2 ≤ p ∧ p ≤ 1136 * (1136 + 5) / 2 :=
  ⟨646957, (lucas_prime 646957 5 [2, 2, 3, 3, 17971] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ p : ℕ, Nat.Prime p ∧ (1137 ^ 2 + 3 * 1137 - 2) / 2 ≤ p ∧ p ≤ 1137 * (1137 + 5) / 2 :=
  ⟨648097, (lucas_prime 648097 5 [2, 2, 2, 2, 2, 3, 43, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ p : ℕ, Nat.Prime p ∧ (1138 ^ 2 + 3 * 1138 - 2) / 2 ≤ p ∧ p ≤ 1138 * (1138 + 5) / 2 :=
  ⟨649261, (lucas_prime 649261 11 [2, 2, 3, 3, 5, 3607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ p : ℕ, Nat.Prime p ∧ (1139 ^ 2 + 3 * 1139 - 2) / 2 ≤ p ∧ p ≤ 1139 * (1139 + 5) / 2 :=
  ⟨650387, (lucas_prime 650387 5 [2, 11, 17, 37, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ p : ℕ, Nat.Prime p ∧ (1140 ^ 2 + 3 * 1140 - 2) / 2 ≤ p ∧ p ≤ 1140 * (1140 + 5) / 2 :=
  ⟨651509, (lucas_prime 651509 2 [2, 2, 11, 13, 17, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ p : ℕ, Nat.Prime p ∧ (1141 ^ 2 + 3 * 1141 - 2) / 2 ≤ p ∧ p ≤ 1141 * (1141 + 5) / 2 :=
  ⟨652651, (lucas_prime 652651 2 [2, 3, 5, 5, 19, 229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ p : ℕ, Nat.Prime p ∧ (1142 ^ 2 + 3 * 1142 - 2) / 2 ≤ p ∧ p ≤ 1142 * (1142 + 5) / 2 :=
  ⟨653797, (lucas_prime 653797 2 [2, 2, 3, 3, 11, 13, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ p : ℕ, Nat.Prime p ∧ (1143 ^ 2 + 3 * 1143 - 2) / 2 ≤ p ∧ p ≤ 1143 * (1143 + 5) / 2 :=
  ⟨654943, (lucas_prime 654943 5 [2, 3, 17, 6421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ p : ℕ, Nat.Prime p ∧ (1144 ^ 2 + 3 * 1144 - 2) / 2 ≤ p ∧ p ≤ 1144 * (1144 + 5) / 2 :=
  ⟨656113, (lucas_prime 656113 5 [2, 2, 2, 2, 3, 13669] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ p : ℕ, Nat.Prime p ∧ (1145 ^ 2 + 3 * 1145 - 2) / 2 ≤ p ∧ p ≤ 1145 * (1145 + 5) / 2 :=
  ⟨657233, (lucas_prime 657233 3 [2, 2, 2, 2, 41077] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ p : ℕ, Nat.Prime p ∧ (1146 ^ 2 + 3 * 1146 - 2) / 2 ≤ p ∧ p ≤ 1146 * (1146 + 5) / 2 :=
  ⟨658379, (lucas_prime 658379 2 [2, 7, 31, 37, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ p : ℕ, Nat.Prime p ∧ (1147 ^ 2 + 3 * 1147 - 2) / 2 ≤ p ∧ p ≤ 1147 * (1147 + 5) / 2 :=
  ⟨659531, (lucas_prime 659531 2 [2, 5, 101, 653] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ p : ℕ, Nat.Prime p ∧ (1148 ^ 2 + 3 * 1148 - 2) / 2 ≤ p ∧ p ≤ 1148 * (1148 + 5) / 2 :=
  ⟨660683, (lucas_prime 660683 2 [2, 11, 59, 509] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ p : ℕ, Nat.Prime p ∧ (1149 ^ 2 + 3 * 1149 - 2) / 2 ≤ p ∧ p ≤ 1149 * (1149 + 5) / 2 :=
  ⟨661823, (lucas_prime 661823 7 [2, 7, 41, 1153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ p : ℕ, Nat.Prime p ∧ (1150 ^ 2 + 3 * 1150 - 2) / 2 ≤ p ∧ p ≤ 1150 * (1150 + 5) / 2 :=
  ⟨662999, (lucas_prime 662999 14 [2, 7, 23, 29, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ p : ℕ, Nat.Prime p ∧ (1151 ^ 2 + 3 * 1151 - 2) / 2 ≤ p ∧ p ≤ 1151 * (1151 + 5) / 2 :=
  ⟨664133, (lucas_prime 664133 3 [2, 2, 7, 23719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ p : ℕ, Nat.Prime p ∧ (1152 ^ 2 + 3 * 1152 - 2) / 2 ≤ p ∧ p ≤ 1152 * (1152 + 5) / 2 :=
  ⟨665279, (lucas_prime 665279 23 [2, 17, 17, 1151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ p : ℕ, Nat.Prime p ∧ (1153 ^ 2 + 3 * 1153 - 2) / 2 ≤ p ∧ p ≤ 1153 * (1153 + 5) / 2 :=
  ⟨666433, (lucas_prime 666433 5 [2, 2, 2, 2, 2, 2, 3, 3, 13, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ p : ℕ, Nat.Prime p ∧ (1154 ^ 2 + 3 * 1154 - 2) / 2 ≤ p ∧ p ≤ 1154 * (1154 + 5) / 2 :=
  ⟨667631, (lucas_prime 667631 17 [2, 5, 66763] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ p : ℕ, Nat.Prime p ∧ (1155 ^ 2 + 3 * 1155 - 2) / 2 ≤ p ∧ p ≤ 1155 * (1155 + 5) / 2 :=
  ⟨668747, (lucas_prime 668747 2 [2, 13, 17, 17, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ p : ℕ, Nat.Prime p ∧ (1156 ^ 2 + 3 * 1156 - 2) / 2 ≤ p ∧ p ≤ 1156 * (1156 + 5) / 2 :=
  ⟨669901, (lucas_prime 669901 2 [2, 2, 3, 5, 5, 7, 11, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ p : ℕ, Nat.Prime p ∧ (1157 ^ 2 + 3 * 1157 - 2) / 2 ≤ p ∧ p ≤ 1157 * (1157 + 5) / 2 :=
  ⟨671059, (lucas_prime 671059 10 [2, 3, 3, 3, 17, 17, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ p : ℕ, Nat.Prime p ∧ (1158 ^ 2 + 3 * 1158 - 2) / 2 ≤ p ∧ p ≤ 1158 * (1158 + 5) / 2 :=
  ⟨672223, (lucas_prime 672223 6 [2, 3, 199, 563] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ p : ℕ, Nat.Prime p ∧ (1159 ^ 2 + 3 * 1159 - 2) / 2 ≤ p ∧ p ≤ 1159 * (1159 + 5) / 2 :=
  ⟨673381, (lucas_prime 673381 2 [2, 2, 3, 3, 3, 5, 29, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ p : ℕ, Nat.Prime p ∧ (1160 ^ 2 + 3 * 1160 - 2) / 2 ≤ p ∧ p ≤ 1160 * (1160 + 5) / 2 :=
  ⟨674551, (lucas_prime 674551 6 [2, 3, 3, 5, 5, 1499] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ p : ℕ, Nat.Prime p ∧ (1161 ^ 2 + 3 * 1161 - 2) / 2 ≤ p ∧ p ≤ 1161 * (1161 + 5) / 2 :=
  ⟨675713, (lucas_prime 675713 3 [2, 2, 2, 2, 2, 2, 2, 5279] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ p : ℕ, Nat.Prime p ∧ (1162 ^ 2 + 3 * 1162 - 2) / 2 ≤ p ∧ p ≤ 1162 * (1162 + 5) / 2 :=
  ⟨676883, (lucas_prime 676883 2 [2, 107, 3163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ p : ℕ, Nat.Prime p ∧ (1163 ^ 2 + 3 * 1163 - 2) / 2 ≤ p ∧ p ≤ 1163 * (1163 + 5) / 2 :=
  ⟨678037, (lucas_prime 678037 2 [2, 2, 3, 56503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ p : ℕ, Nat.Prime p ∧ (1164 ^ 2 + 3 * 1164 - 2) / 2 ≤ p ∧ p ≤ 1164 * (1164 + 5) / 2 :=
  ⟨679207, (lucas_prime 679207 3 [2, 3, 11, 41, 251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ p : ℕ, Nat.Prime p ∧ (1165 ^ 2 + 3 * 1165 - 2) / 2 ≤ p ∧ p ≤ 1165 * (1165 + 5) / 2 :=
  ⟨680377, (lucas_prime 680377 7 [2, 2, 2, 3, 28349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ p : ℕ, Nat.Prime p ∧ (1166 ^ 2 + 3 * 1166 - 2) / 2 ≤ p ∧ p ≤ 1166 * (1166 + 5) / 2 :=
  ⟨681539, (lucas_prime 681539 2 [2, 11, 13, 2383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ p : ℕ, Nat.Prime p ∧ (1167 ^ 2 + 3 * 1167 - 2) / 2 ≤ p ∧ p ≤ 1167 * (1167 + 5) / 2 :=
  ⟨682697, (lucas_prime 682697 3 [2, 2, 2, 7, 73, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ p : ℕ, Nat.Prime p ∧ (1168 ^ 2 + 3 * 1168 - 2) / 2 ≤ p ∧ p ≤ 1168 * (1168 + 5) / 2 :=
  ⟨683863, (lucas_prime 683863 3 [2, 3, 293, 389] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ p : ℕ, Nat.Prime p ∧ (1169 ^ 2 + 3 * 1169 - 2) / 2 ≤ p ∧ p ≤ 1169 * (1169 + 5) / 2 :=
  ⟨685039, (lucas_prime 685039 6 [2, 3, 29, 31, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ p : ℕ, Nat.Prime p ∧ (1170 ^ 2 + 3 * 1170 - 2) / 2 ≤ p ∧ p ≤ 1170 * (1170 + 5) / 2 :=
  ⟨686209, (lucas_prime 686209 7 [2, 2, 2, 2, 2, 2, 2, 3, 1787] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ p : ℕ, Nat.Prime p ∧ (1171 ^ 2 + 3 * 1171 - 2) / 2 ≤ p ∧ p ≤ 1171 * (1171 + 5) / 2 :=
  ⟨687383, (lucas_prime 687383 5 [2, 19, 18089] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ p : ℕ, Nat.Prime p ∧ (1172 ^ 2 + 3 * 1172 - 2) / 2 ≤ p ∧ p ≤ 1172 * (1172 + 5) / 2 :=
  ⟨688561, (lucas_prime 688561 7 [2, 2, 2, 2, 3, 5, 19, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ p : ℕ, Nat.Prime p ∧ (1173 ^ 2 + 3 * 1173 - 2) / 2 ≤ p ∧ p ≤ 1173 * (1173 + 5) / 2 :=
  ⟨689723, (lucas_prime 689723 5 [2, 11, 107, 293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ p : ℕ, Nat.Prime p ∧ (1174 ^ 2 + 3 * 1174 - 2) / 2 ≤ p ∧ p ≤ 1174 * (1174 + 5) / 2 :=
  ⟨690919, (lucas_prime 690919 3 [2, 3, 115153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ p : ℕ, Nat.Prime p ∧ (1175 ^ 2 + 3 * 1175 - 2) / 2 ≤ p ∧ p ≤ 1175 * (1175 + 5) / 2 :=
  ⟨692089, (lucas_prime 692089 7 [2, 2, 2, 3, 28837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ p : ℕ, Nat.Prime p ∧ (1176 ^ 2 + 3 * 1176 - 2) / 2 ≤ p ∧ p ≤ 1176 * (1176 + 5) / 2 :=
  ⟨693257, (lucas_prime 693257 3 [2, 2, 2, 193, 449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ p : ℕ, Nat.Prime p ∧ (1177 ^ 2 + 3 * 1177 - 2) / 2 ≤ p ∧ p ≤ 1177 * (1177 + 5) / 2 :=
  ⟨694457, (lucas_prime 694457 3 [2, 2, 2, 7, 12401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ p : ℕ, Nat.Prime p ∧ (1178 ^ 2 + 3 * 1178 - 2) / 2 ≤ p ∧ p ≤ 1178 * (1178 + 5) / 2 :=
  ⟨695621, (lucas_prime 695621 2 [2, 2, 5, 34781] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ p : ℕ, Nat.Prime p ∧ (1179 ^ 2 + 3 * 1179 - 2) / 2 ≤ p ∧ p ≤ 1179 * (1179 + 5) / 2 :=
  ⟨696793, (lucas_prime 696793 5 [2, 2, 2, 3, 29033] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ p : ℕ, Nat.Prime p ∧ (1180 ^ 2 + 3 * 1180 - 2) / 2 ≤ p ∧ p ≤ 1180 * (1180 + 5) / 2 :=
  ⟨697973, (lucas_prime 697973 2 [2, 2, 11, 29, 547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ p : ℕ, Nat.Prime p ∧ (1181 ^ 2 + 3 * 1181 - 2) / 2 ≤ p ∧ p ≤ 1181 * (1181 + 5) / 2 :=
  ⟨699151, (lucas_prime 699151 6 [2, 3, 5, 5, 59, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ p : ℕ, Nat.Prime p ∧ (1182 ^ 2 + 3 * 1182 - 2) / 2 ≤ p ∧ p ≤ 1182 * (1182 + 5) / 2 :=
  ⟨700339, (lucas_prime 700339 2 [2, 3, 151, 773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ p : ℕ, Nat.Prime p ∧ (1183 ^ 2 + 3 * 1183 - 2) / 2 ≤ p ∧ p ≤ 1183 * (1183 + 5) / 2 :=
  ⟨701527, (lucas_prime 701527 3 [2, 3, 7, 16703] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ p : ℕ, Nat.Prime p ∧ (1184 ^ 2 + 3 * 1184 - 2) / 2 ≤ p ∧ p ≤ 1184 * (1184 + 5) / 2 :=
  ⟨702707, (lucas_prime 702707 2 [2, 43, 8171] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ p : ℕ, Nat.Prime p ∧ (1185 ^ 2 + 3 * 1185 - 2) / 2 ≤ p ∧ p ≤ 1185 * (1185 + 5) / 2 :=
  ⟨703897, (lucas_prime 703897 5 [2, 2, 2, 3, 139, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ p : ℕ, Nat.Prime p ∧ (1186 ^ 2 + 3 * 1186 - 2) / 2 ≤ p ∧ p ≤ 1186 * (1186 + 5) / 2 :=
  ⟨705079, (lucas_prime 705079 3 [2, 3, 3, 3, 11, 1187] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ p : ℕ, Nat.Prime p ∧ (1187 ^ 2 + 3 * 1187 - 2) / 2 ≤ p ∧ p ≤ 1187 * (1187 + 5) / 2 :=
  ⟨706267, (lucas_prime 706267 3 [2, 3, 3, 3, 11, 29, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ p : ℕ, Nat.Prime p ∧ (1188 ^ 2 + 3 * 1188 - 2) / 2 ≤ p ∧ p ≤ 1188 * (1188 + 5) / 2 :=
  ⟨707459, (lucas_prime 707459 2 [2, 277, 1277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ p : ℕ, Nat.Prime p ∧ (1189 ^ 2 + 3 * 1189 - 2) / 2 ≤ p ∧ p ≤ 1189 * (1189 + 5) / 2 :=
  ⟨708647, (lucas_prime 708647 5 [2, 354323] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ p : ℕ, Nat.Prime p ∧ (1190 ^ 2 + 3 * 1190 - 2) / 2 ≤ p ∧ p ≤ 1190 * (1190 + 5) / 2 :=
  ⟨709843, (lucas_prime 709843 5 [2, 3, 7, 16901] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ p : ℕ, Nat.Prime p ∧ (1191 ^ 2 + 3 * 1191 - 2) / 2 ≤ p ∧ p ≤ 1191 * (1191 + 5) / 2 :=
  ⟨711041, (lucas_prime 711041 3 [2, 2, 2, 2, 2, 2, 2, 5, 11, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ p : ℕ, Nat.Prime p ∧ (1192 ^ 2 + 3 * 1192 - 2) / 2 ≤ p ∧ p ≤ 1192 * (1192 + 5) / 2 :=
  ⟨712219, (lucas_prime 712219 2 [2, 3, 13, 23, 397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ p : ℕ, Nat.Prime p ∧ (1193 ^ 2 + 3 * 1193 - 2) / 2 ≤ p ∧ p ≤ 1193 * (1193 + 5) / 2 :=
  ⟨713417, (lucas_prime 713417 3 [2, 2, 2, 11, 11, 11, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ p : ℕ, Nat.Prime p ∧ (1194 ^ 2 + 3 * 1194 - 2) / 2 ≤ p ∧ p ≤ 1194 * (1194 + 5) / 2 :=
  ⟨714619, (lucas_prime 714619 2 [2, 3, 3, 29, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ p : ℕ, Nat.Prime p ∧ (1195 ^ 2 + 3 * 1195 - 2) / 2 ≤ p ∧ p ≤ 1195 * (1195 + 5) / 2 :=
  ⟨715811, (lucas_prime 715811 2 [2, 5, 47, 1523] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ p : ℕ, Nat.Prime p ∧ (1196 ^ 2 + 3 * 1196 - 2) / 2 ≤ p ∧ p ≤ 1196 * (1196 + 5) / 2 :=
  ⟨717001, (lucas_prime 717001 7 [2, 2, 2, 3, 5, 5, 5, 239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ p : ℕ, Nat.Prime p ∧ (1197 ^ 2 + 3 * 1197 - 2) / 2 ≤ p ∧ p ≤ 1197 * (1197 + 5) / 2 :=
  ⟨718241, (lucas_prime 718241 3 [2, 2, 2, 2, 2, 5, 67, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ p : ℕ, Nat.Prime p ∧ (1198 ^ 2 + 3 * 1198 - 2) / 2 ≤ p ∧ p ≤ 1198 * (1198 + 5) / 2 :=
  ⟨719413, (lucas_prime 719413 2 [2, 2, 3, 59951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ p : ℕ, Nat.Prime p ∧ (1199 ^ 2 + 3 * 1199 - 2) / 2 ≤ p ∧ p ≤ 1199 * (1199 + 5) / 2 :=
  ⟨720607, (lucas_prime 720607 3 [2, 3, 83, 1447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ p : ℕ, Nat.Prime p ∧ (1200 ^ 2 + 3 * 1200 - 2) / 2 ≤ p ∧ p ≤ 1200 * (1200 + 5) / 2 :=
  ⟨721843, (lucas_prime 721843 2 [2, 3, 11, 10937] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ p : ℕ, Nat.Prime p ∧ (1201 ^ 2 + 3 * 1201 - 2) / 2 ≤ p ∧ p ≤ 1201 * (1201 + 5) / 2 :=
  ⟨723029, (lucas_prime 723029 2 [2, 2, 23, 29, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ p : ℕ, Nat.Prime p ∧ (1202 ^ 2 + 3 * 1202 - 2) / 2 ≤ p ∧ p ≤ 1202 * (1202 + 5) / 2 :=
  ⟨724211, (lucas_prime 724211 2 [2, 5, 72421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ p : ℕ, Nat.Prime p ∧ (1203 ^ 2 + 3 * 1203 - 2) / 2 ≤ p ∧ p ≤ 1203 * (1203 + 5) / 2 :=
  ⟨725423, (lucas_prime 725423 5 [2, 37, 9803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ p : ℕ, Nat.Prime p ∧ (1204 ^ 2 + 3 * 1204 - 2) / 2 ≤ p ∧ p ≤ 1204 * (1204 + 5) / 2 :=
  ⟨726619, (lucas_prime 726619 3 [2, 3, 347, 349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ p : ℕ, Nat.Prime p ∧ (1205 ^ 2 + 3 * 1205 - 2) / 2 ≤ p ∧ p ≤ 1205 * (1205 + 5) / 2 :=
  ⟨727823, (lucas_prime 727823 5 [2, 363911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ p : ℕ, Nat.Prime p ∧ (1206 ^ 2 + 3 * 1206 - 2) / 2 ≤ p ∧ p ≤ 1206 * (1206 + 5) / 2 :=
  ⟨729037, (lucas_prime 729037 5 [2, 2, 3, 3, 7, 11, 263] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ p : ℕ, Nat.Prime p ∧ (1207 ^ 2 + 3 * 1207 - 2) / 2 ≤ p ∧ p ≤ 1207 * (1207 + 5) / 2 :=
  ⟨730237, (lucas_prime 730237 2 [2, 2, 3, 13, 31, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ p : ℕ, Nat.Prime p ∧ (1208 ^ 2 + 3 * 1208 - 2) / 2 ≤ p ∧ p ≤ 1208 * (1208 + 5) / 2 :=
  ⟨731447, (lucas_prime 731447 5 [2, 23, 15901] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ p : ℕ, Nat.Prime p ∧ (1209 ^ 2 + 3 * 1209 - 2) / 2 ≤ p ∧ p ≤ 1209 * (1209 + 5) / 2 :=
  ⟨732653, (lucas_prime 732653 2 [2, 2, 151, 1213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ p : ℕ, Nat.Prime p ∧ (1210 ^ 2 + 3 * 1210 - 2) / 2 ≤ p ∧ p ≤ 1210 * (1210 + 5) / 2 :=
  ⟨733867, (lucas_prime 733867 2 [2, 3, 7, 101, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ p : ℕ, Nat.Prime p ∧ (1211 ^ 2 + 3 * 1211 - 2) / 2 ≤ p ∧ p ≤ 1211 * (1211 + 5) / 2 :=
  ⟨735083, (lucas_prime 735083 2 [2, 367541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ p : ℕ, Nat.Prime p ∧ (1212 ^ 2 + 3 * 1212 - 2) / 2 ≤ p ∧ p ≤ 1212 * (1212 + 5) / 2 :=
  ⟨736357, (lucas_prime 736357 5 [2, 2, 3, 61363] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ p : ℕ, Nat.Prime p ∧ (1213 ^ 2 + 3 * 1213 - 2) / 2 ≤ p ∧ p ≤ 1213 * (1213 + 5) / 2 :=
  ⟨737507, (lucas_prime 737507 2 [2, 7, 11, 4789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ p : ℕ, Nat.Prime p ∧ (1214 ^ 2 + 3 * 1214 - 2) / 2 ≤ p ∧ p ≤ 1214 * (1214 + 5) / 2 :=
  ⟨738721, (lucas_prime 738721 23 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ p : ℕ, Nat.Prime p ∧ (1215 ^ 2 + 3 * 1215 - 2) / 2 ≤ p ∧ p ≤ 1215 * (1215 + 5) / 2 :=
  ⟨739943, (lucas_prime 739943 10 [2, 7, 17, 3109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ p : ℕ, Nat.Prime p ∧ (1216 ^ 2 + 3 * 1216 - 2) / 2 ≤ p ∧ p ≤ 1216 * (1216 + 5) / 2 :=
  ⟨741163, (lucas_prime 741163 2 [2, 3, 123527] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ p : ℕ, Nat.Prime p ∧ (1217 ^ 2 + 3 * 1217 - 2) / 2 ≤ p ∧ p ≤ 1217 * (1217 + 5) / 2 :=
  ⟨742369, (lucas_prime 742369 7 [2, 2, 2, 2, 2, 3, 11, 19, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ p : ℕ, Nat.Prime p ∧ (1218 ^ 2 + 3 * 1218 - 2) / 2 ≤ p ∧ p ≤ 1218 * (1218 + 5) / 2 :=
  ⟨743591, (lucas_prime 743591 14 [2, 5, 23, 53, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ p : ℕ, Nat.Prime p ∧ (1219 ^ 2 + 3 * 1219 - 2) / 2 ≤ p ∧ p ≤ 1219 * (1219 + 5) / 2 :=
  ⟨744811, (lucas_prime 744811 10 [2, 3, 5, 11, 37, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ p : ℕ, Nat.Prime p ∧ (1220 ^ 2 + 3 * 1220 - 2) / 2 ≤ p ∧ p ≤ 1220 * (1220 + 5) / 2 :=
  ⟨746033, (lucas_prime 746033 6 [2, 2, 2, 2, 7, 6661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ p : ℕ, Nat.Prime p ∧ (1221 ^ 2 + 3 * 1221 - 2) / 2 ≤ p ∧ p ≤ 1221 * (1221 + 5) / 2 :=
  ⟨747259, (lucas_prime 747259 2 [2, 3, 124543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ p : ℕ, Nat.Prime p ∧ (1222 ^ 2 + 3 * 1222 - 2) / 2 ≤ p ∧ p ≤ 1222 * (1222 + 5) / 2 :=
  ⟨748481, (lucas_prime 748481 3 [2, 2, 2, 2, 2, 2, 5, 2339] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ p : ℕ, Nat.Prime p ∧ (1223 ^ 2 + 3 * 1223 - 2) / 2 ≤ p ∧ p ≤ 1223 * (1223 + 5) / 2 :=
  ⟨749701, (lucas_prime 749701 2 [2, 2, 3, 3, 5, 5, 7, 7, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ p : ℕ, Nat.Prime p ∧ (1224 ^ 2 + 3 * 1224 - 2) / 2 ≤ p ∧ p ≤ 1224 * (1224 + 5) / 2 :=
  ⟨750929, (lucas_prime 750929 3 [2, 2, 2, 2, 46933] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ p : ℕ, Nat.Prime p ∧ (1225 ^ 2 + 3 * 1225 - 2) / 2 ≤ p ∧ p ≤ 1225 * (1225 + 5) / 2 :=
  ⟨752149, (lucas_prime 752149 2 [2, 2, 3, 3, 17, 1229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ p : ℕ, Nat.Prime p ∧ (1226 ^ 2 + 3 * 1226 - 2) / 2 ≤ p ∧ p ≤ 1226 * (1226 + 5) / 2 :=
  ⟨753383, (lucas_prime 753383 5 [2, 7, 53813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ p : ℕ, Nat.Prime p ∧ (1227 ^ 2 + 3 * 1227 - 2) / 2 ≤ p ∧ p ≤ 1227 * (1227 + 5) / 2 :=
  ⟨754627, (lucas_prime 754627 17 [2, 3, 173, 727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ p : ℕ, Nat.Prime p ∧ (1228 ^ 2 + 3 * 1228 - 2) / 2 ≤ p ∧ p ≤ 1228 * (1228 + 5) / 2 :=
  ⟨755861, (lucas_prime 755861 2 [2, 2, 5, 7, 5399] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ p : ℕ, Nat.Prime p ∧ (1229 ^ 2 + 3 * 1229 - 2) / 2 ≤ p ∧ p ≤ 1229 * (1229 + 5) / 2 :=
  ⟨757063, (lucas_prime 757063 3 [2, 3, 3, 137, 307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ p : ℕ, Nat.Prime p ∧ (1230 ^ 2 + 3 * 1230 - 2) / 2 ≤ p ∧ p ≤ 1230 * (1230 + 5) / 2 :=
  ⟨758299, (lucas_prime 758299 2 [2, 3, 47, 2689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ p : ℕ, Nat.Prime p ∧ (1231 ^ 2 + 3 * 1231 - 2) / 2 ≤ p ∧ p ≤ 1231 * (1231 + 5) / 2 :=
  ⟨759547, (lucas_prime 759547 2 [2, 3, 3, 42197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ p : ℕ, Nat.Prime p ∧ (1232 ^ 2 + 3 * 1232 - 2) / 2 ≤ p ∧ p ≤ 1232 * (1232 + 5) / 2 :=
  ⟨760759, (lucas_prime 760759 3 [2, 3, 103, 1231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ p : ℕ, Nat.Prime p ∧ (1233 ^ 2 + 3 * 1233 - 2) / 2 ≤ p ∧ p ≤ 1233 * (1233 + 5) / 2 :=
  ⟨761993, (lucas_prime 761993 3 [2, 2, 2, 7, 11, 1237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ p : ℕ, Nat.Prime p ∧ (1234 ^ 2 + 3 * 1234 - 2) / 2 ≤ p ∧ p ≤ 1234 * (1234 + 5) / 2 :=
  ⟨763237, (lucas_prime 763237 2 [2, 2, 3, 3, 3, 37, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ p : ℕ, Nat.Prime p ∧ (1235 ^ 2 + 3 * 1235 - 2) / 2 ≤ p ∧ p ≤ 1235 * (1235 + 5) / 2 :=
  ⟨764471, (lucas_prime 764471 7 [2, 5, 7, 67, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ p : ℕ, Nat.Prime p ∧ (1236 ^ 2 + 3 * 1236 - 2) / 2 ≤ p ∧ p ≤ 1236 * (1236 + 5) / 2 :=
  ⟨765707, (lucas_prime 765707 2 [2, 349, 1097] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ p : ℕ, Nat.Prime p ∧ (1237 ^ 2 + 3 * 1237 - 2) / 2 ≤ p ∧ p ≤ 1237 * (1237 + 5) / 2 :=
  ⟨766939, (lucas_prime 766939 3 [2, 3, 17, 73, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ p : ℕ, Nat.Prime p ∧ (1238 ^ 2 + 3 * 1238 - 2) / 2 ≤ p ∧ p ≤ 1238 * (1238 + 5) / 2 :=
  ⟨768191, (lucas_prime 768191 7 [2, 5, 76819] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ p : ℕ, Nat.Prime p ∧ (1239 ^ 2 + 3 * 1239 - 2) / 2 ≤ p ∧ p ≤ 1239 * (1239 + 5) / 2 :=
  ⟨769421, (lucas_prime 769421 2 [2, 2, 5, 17, 31, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ p : ℕ, Nat.Prime p ∧ (1240 ^ 2 + 3 * 1240 - 2) / 2 ≤ p ∧ p ≤ 1240 * (1240 + 5) / 2 :=
  ⟨770663, (lucas_prime 770663 5 [2, 385331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ p : ℕ, Nat.Prime p ∧ (1241 ^ 2 + 3 * 1241 - 2) / 2 ≤ p ∧ p ≤ 1241 * (1241 + 5) / 2 :=
  ⟨771917, (lucas_prime 771917 2 [2, 2, 192979] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ p : ℕ, Nat.Prime p ∧ (1242 ^ 2 + 3 * 1242 - 2) / 2 ≤ p ∧ p ≤ 1242 * (1242 + 5) / 2 :=
  ⟨773147, (lucas_prime 773147 2 [2, 11, 113, 311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ p : ℕ, Nat.Prime p ∧ (1243 ^ 2 + 3 * 1243 - 2) / 2 ≤ p ∧ p ≤ 1243 * (1243 + 5) / 2 :=
  ⟨774427, (lucas_prime 774427 3 [2, 3, 337, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ p : ℕ, Nat.Prime p ∧ (1244 ^ 2 + 3 * 1244 - 2) / 2 ≤ p ∧ p ≤ 1244 * (1244 + 5) / 2 :=
  ⟨775633, (lucas_prime 775633 5 [2, 2, 2, 2, 3, 11, 13, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ p : ℕ, Nat.Prime p ∧ (1245 ^ 2 + 3 * 1245 - 2) / 2 ≤ p ∧ p ≤ 1245 * (1245 + 5) / 2 :=
  ⟨776879, (lucas_prime 776879 11 [2, 311, 1249] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ p : ℕ, Nat.Prime p ∧ (1246 ^ 2 + 3 * 1246 - 2) / 2 ≤ p ∧ p ≤ 1246 * (1246 + 5) / 2 :=
  ⟨778153, (lucas_prime 778153 5 [2, 2, 2, 3, 32423] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ p : ℕ, Nat.Prime p ∧ (1247 ^ 2 + 3 * 1247 - 2) / 2 ≤ p ∧ p ≤ 1247 * (1247 + 5) / 2 :=
  ⟨779377, (lucas_prime 779377 5 [2, 2, 2, 2, 3, 13, 1249] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ p : ℕ, Nat.Prime p ∧ (1248 ^ 2 + 3 * 1248 - 2) / 2 ≤ p ∧ p ≤ 1248 * (1248 + 5) / 2 :=
  ⟨780631, (lucas_prime 780631 3 [2, 3, 5, 26021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ p : ℕ, Nat.Prime p ∧ (1249 ^ 2 + 3 * 1249 - 2) / 2 ≤ p ∧ p ≤ 1249 * (1249 + 5) / 2 :=
  ⟨781883, (lucas_prime 781883 5 [2, 31, 12611] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ p : ℕ, Nat.Prime p ∧ (1250 ^ 2 + 3 * 1250 - 2) / 2 ≤ p ∧ p ≤ 1250 * (1250 + 5) / 2 :=
  ⟨783131, (lucas_prime 783131 2 [2, 5, 71, 1103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ p : ℕ, Nat.Prime p ∧ (1251 ^ 2 + 3 * 1251 - 2) / 2 ≤ p ∧ p ≤ 1251 * (1251 + 5) / 2 :=
  ⟨784379, (lucas_prime 784379 2 [2, 7, 179, 313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ p : ℕ, Nat.Prime p ∧ (1252 ^ 2 + 3 * 1252 - 2) / 2 ≤ p ∧ p ≤ 1252 * (1252 + 5) / 2 :=
  ⟨785641, (lucas_prime 785641 11 [2, 2, 2, 3, 5, 6547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ p : ℕ, Nat.Prime p ∧ (1253 ^ 2 + 3 * 1253 - 2) / 2 ≤ p ∧ p ≤ 1253 * (1253 + 5) / 2 :=
  ⟨786887, (lucas_prime 786887 5 [2, 29, 13567] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ p : ℕ, Nat.Prime p ∧ (1254 ^ 2 + 3 * 1254 - 2) / 2 ≤ p ∧ p ≤ 1254 * (1254 + 5) / 2 :=
  ⟨788153, (lucas_prime 788153 3 [2, 2, 2, 98519] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ p : ℕ, Nat.Prime p ∧ (1255 ^ 2 + 3 * 1255 - 2) / 2 ≤ p ∧ p ≤ 1255 * (1255 + 5) / 2 :=
  ⟨789407, (lucas_prime 789407 5 [2, 23, 131, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ p : ℕ, Nat.Prime p ∧ (1256 ^ 2 + 3 * 1256 - 2) / 2 ≤ p ∧ p ≤ 1256 * (1256 + 5) / 2 :=
  ⟨790651, (lucas_prime 790651 2 [2, 3, 3, 5, 5, 7, 251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ p : ℕ, Nat.Prime p ∧ (1257 ^ 2 + 3 * 1257 - 2) / 2 ≤ p ∧ p ≤ 1257 * (1257 + 5) / 2 :=
  ⟨791909, (lucas_prime 791909 2 [2, 2, 13, 97, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ p : ℕ, Nat.Prime p ∧ (1258 ^ 2 + 3 * 1258 - 2) / 2 ≤ p ∧ p ≤ 1258 * (1258 + 5) / 2 :=
  ⟨793181, (lucas_prime 793181 2 [2, 2, 5, 39659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ p : ℕ, Nat.Prime p ∧ (1259 ^ 2 + 3 * 1259 - 2) / 2 ≤ p ∧ p ≤ 1259 * (1259 + 5) / 2 :=
  ⟨794449, (lucas_prime 794449 7 [2, 2, 2, 2, 3, 3, 3, 3, 613] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ p : ℕ, Nat.Prime p ∧ (1260 ^ 2 + 3 * 1260 - 2) / 2 ≤ p ∧ p ≤ 1260 * (1260 + 5) / 2 :=
  ⟨795703, (lucas_prime 795703 3 [2, 3, 17, 29, 269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ p : ℕ, Nat.Prime p ∧ (1261 ^ 2 + 3 * 1261 - 2) / 2 ≤ p ∧ p ≤ 1261 * (1261 + 5) / 2 :=
  ⟨796951, (lucas_prime 796951 3 [2, 3, 3, 5, 5, 7, 11, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ p : ℕ, Nat.Prime p ∧ (1262 ^ 2 + 3 * 1262 - 2) / 2 ≤ p ∧ p ≤ 1262 * (1262 + 5) / 2 :=
  ⟨798221, (lucas_prime 798221 2 [2, 2, 5, 107, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ p : ℕ, Nat.Prime p ∧ (1263 ^ 2 + 3 * 1263 - 2) / 2 ≤ p ∧ p ≤ 1263 * (1263 + 5) / 2 :=
  ⟨799481, (lucas_prime 799481 3 [2, 2, 2, 5, 11, 23, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ p : ℕ, Nat.Prime p ∧ (1264 ^ 2 + 3 * 1264 - 2) / 2 ≤ p ∧ p ≤ 1264 * (1264 + 5) / 2 :=
  ⟨800743, (lucas_prime 800743 5 [2, 3, 317, 421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ p : ℕ, Nat.Prime p ∧ (1265 ^ 2 + 3 * 1265 - 2) / 2 ≤ p ∧ p ≤ 1265 * (1265 + 5) / 2 :=
  ⟨802019, (lucas_prime 802019 2 [2, 7, 57287] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ p : ℕ, Nat.Prime p ∧ (1266 ^ 2 + 3 * 1266 - 2) / 2 ≤ p ∧ p ≤ 1266 * (1266 + 5) / 2 :=
  ⟨803287, (lucas_prime 803287 3 [2, 3, 3, 11, 4057] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ p : ℕ, Nat.Prime p ∧ (1267 ^ 2 + 3 * 1267 - 2) / 2 ≤ p ∧ p ≤ 1267 * (1267 + 5) / 2 :=
  ⟨804553, (lucas_prime 804553 15 [2, 2, 2, 3, 7, 4789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ p : ℕ, Nat.Prime p ∧ (1268 ^ 2 + 3 * 1268 - 2) / 2 ≤ p ∧ p ≤ 1268 * (1268 + 5) / 2 :=
  ⟨805843, (lucas_prime 805843 2 [2, 3, 3, 3, 14923] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ p : ℕ, Nat.Prime p ∧ (1269 ^ 2 + 3 * 1269 - 2) / 2 ≤ p ∧ p ≤ 1269 * (1269 + 5) / 2 :=
  ⟨807083, (lucas_prime 807083 2 [2, 19, 67, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ p : ℕ, Nat.Prime p ∧ (1270 ^ 2 + 3 * 1270 - 2) / 2 ≤ p ∧ p ≤ 1270 * (1270 + 5) / 2 :=
  ⟨808361, (lucas_prime 808361 12 [2, 2, 2, 5, 7, 2887] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_1121_1145 (j : ℕ) (hlo : 1121 ≤ j) (hhi : j ≤ 1145) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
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
private theorem block_1146_1170 (j : ℕ) (hlo : 1146 ≤ j) (hhi : j ≤ 1170) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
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
private theorem block_1171_1195 (j : ℕ) (hlo : 1171 ≤ j) (hhi : j ≤ 1195) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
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
private theorem block_1196_1220 (j : ℕ) (hlo : 1196 ≤ j) (hhi : j ≤ 1220) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220
private theorem block_1221_1245 (j : ℕ) (hlo : 1221 ≤ j) (hhi : j ≤ 1245) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
private theorem block_1246_1270 (j : ℕ) (hlo : 1246 ≤ j) (hhi : j ≤ 1270) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270

private theorem of_range (j : ℕ) (hlo : 1121 ≤ j) (hN : j ≤ 1270) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  rcases Nat.lt_or_ge j 1146 with h1146 | h1146
  · exact block_1121_1145 j hlo (Nat.lt_succ_iff.mp h1146)
  rcases Nat.lt_or_ge j 1171 with h1171 | h1171
  · exact block_1146_1170 j h1146 (Nat.lt_succ_iff.mp h1171)
  rcases Nat.lt_or_ge j 1196 with h1196 | h1196
  · exact block_1171_1195 j h1171 (Nat.lt_succ_iff.mp h1196)
  rcases Nat.lt_or_ge j 1221 with h1221 | h1221
  · exact block_1196_1220 j h1196 (Nat.lt_succ_iff.mp h1221)
  rcases Nat.lt_or_ge j 1246 with h1246 | h1246
  · exact block_1221_1245 j h1221 (Nat.lt_succ_iff.mp h1246)
  exact block_1246_1270 j h1246 hN

def H1 : Prop := ∀ j : ℕ, 1120 < j → j ≤ 1270 → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

def H2 : Prop := ∀ j : ℕ, 1270 < j → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

theorem H1_holds : H1 := by
  intro j hlo hhi
  have hl : 1121 ≤ j := by omega
  exact of_range j hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 1270
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
