import OMAReductions.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_1101 : ∃ a b : ℕ, (6 * 1101 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1101 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1102 : ∃ a b : ℕ, (6 * 1102 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1102 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1103 : ∃ a b : ℕ, (6 * 1103 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1103 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1104 : ∃ a b : ℕ, (6 * 1104 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1104 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1105 : ∃ a b : ℕ, (6 * 1105 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1105 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1106 : ∃ a b : ℕ, (6 * 1106 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1106 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, Or.inl (by norm_num)⟩
private theorem exists_1107 : ∃ a b : ℕ, (6 * 1107 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1107 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1108 : ∃ a b : ℕ, (6 * 1108 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1108 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1109 : ∃ a b : ℕ, (6 * 1109 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1109 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_1110 : ∃ a b : ℕ, (6 * 1110 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1110 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1111 : ∃ a b : ℕ, (6 * 1111 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1111 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1112 : ∃ a b : ℕ, (6 * 1112 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1112 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1113 : ∃ a b : ℕ, (6 * 1113 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1113 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1114 : ∃ a b : ℕ, (6 * 1114 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1114 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1115 : ∃ a b : ℕ, (6 * 1115 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1115 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1116 : ∃ a b : ℕ, (6 * 1116 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1116 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1117 : ∃ a b : ℕ, (6 * 1117 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1117 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1118 : ∃ a b : ℕ, (6 * 1118 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1118 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1119 : ∃ a b : ℕ, (6 * 1119 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1119 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1120 : ∃ a b : ℕ, (6 * 1120 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1120 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1121 : ∃ a b : ℕ, (6 * 1121 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1121 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1122 : ∃ a b : ℕ, (6 * 1122 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1122 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1123 : ∃ a b : ℕ, (6 * 1123 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1123 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1124 : ∃ a b : ℕ, (6 * 1124 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1124 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1125 : ∃ a b : ℕ, (6 * 1125 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1125 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1126 : ∃ a b : ℕ, (6 * 1126 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1126 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_1127 : ∃ a b : ℕ, (6 * 1127 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1127 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1128 : ∃ a b : ℕ, (6 * 1128 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1128 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1129 : ∃ a b : ℕ, (6 * 1129 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1129 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1130 : ∃ a b : ℕ, (6 * 1130 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1130 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_1131 : ∃ a b : ℕ, (6 * 1131 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1131 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1132 : ∃ a b : ℕ, (6 * 1132 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1132 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1133 : ∃ a b : ℕ, (6 * 1133 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1133 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1134 : ∃ a b : ℕ, (6 * 1134 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1134 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1135 : ∃ a b : ℕ, (6 * 1135 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1135 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1136 : ∃ a b : ℕ, (6 * 1136 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1136 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1137 : ∃ a b : ℕ, (6 * 1137 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1137 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, Or.inr (by norm_num)⟩
private theorem exists_1138 : ∃ a b : ℕ, (6 * 1138 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1138 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1139 : ∃ a b : ℕ, (6 * 1139 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1139 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1140 : ∃ a b : ℕ, (6 * 1140 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1140 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1141 : ∃ a b : ℕ, (6 * 1141 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1141 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1142 : ∃ a b : ℕ, (6 * 1142 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1142 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1143 : ∃ a b : ℕ, (6 * 1143 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1143 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1144 : ∃ a b : ℕ, (6 * 1144 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1144 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1145 : ∃ a b : ℕ, (6 * 1145 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1145 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1146 : ∃ a b : ℕ, (6 * 1146 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1146 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1147 : ∃ a b : ℕ, (6 * 1147 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1147 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1148 : ∃ a b : ℕ, (6 * 1148 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1148 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1149 : ∃ a b : ℕ, (6 * 1149 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1149 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1150 : ∃ a b : ℕ, (6 * 1150 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1150 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, Or.inr (by norm_num)⟩
private theorem exists_1151 : ∃ a b : ℕ, (6 * 1151 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1151 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1152 : ∃ a b : ℕ, (6 * 1152 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1152 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1153 : ∃ a b : ℕ, (6 * 1153 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1153 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1154 : ∃ a b : ℕ, (6 * 1154 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1154 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1155 : ∃ a b : ℕ, (6 * 1155 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1155 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1156 : ∃ a b : ℕ, (6 * 1156 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1156 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1157 : ∃ a b : ℕ, (6 * 1157 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1157 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1158 : ∃ a b : ℕ, (6 * 1158 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1158 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_1159 : ∃ a b : ℕ, (6 * 1159 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1159 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1160 : ∃ a b : ℕ, (6 * 1160 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1160 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1161 : ∃ a b : ℕ, (6 * 1161 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1161 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1162 : ∃ a b : ℕ, (6 * 1162 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1162 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1163 : ∃ a b : ℕ, (6 * 1163 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1163 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1164 : ∃ a b : ℕ, (6 * 1164 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1164 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1165 : ∃ a b : ℕ, (6 * 1165 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1165 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1166 : ∃ a b : ℕ, (6 * 1166 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1166 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1167 : ∃ a b : ℕ, (6 * 1167 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1167 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1168 : ∃ a b : ℕ, (6 * 1168 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1168 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1169 : ∃ a b : ℕ, (6 * 1169 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1169 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1170 : ∃ a b : ℕ, (6 * 1170 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1170 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1171 : ∃ a b : ℕ, (6 * 1171 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1171 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1172 : ∃ a b : ℕ, (6 * 1172 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1172 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1173 : ∃ a b : ℕ, (6 * 1173 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1173 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1174 : ∃ a b : ℕ, (6 * 1174 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1174 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1175 : ∃ a b : ℕ, (6 * 1175 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1175 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1176 : ∃ a b : ℕ, (6 * 1176 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1176 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1177 : ∃ a b : ℕ, (6 * 1177 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1177 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1178 : ∃ a b : ℕ, (6 * 1178 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1178 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1179 : ∃ a b : ℕ, (6 * 1179 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1179 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1180 : ∃ a b : ℕ, (6 * 1180 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1180 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1181 : ∃ a b : ℕ, (6 * 1181 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1181 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1182 : ∃ a b : ℕ, (6 * 1182 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1182 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1183 : ∃ a b : ℕ, (6 * 1183 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1183 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, Or.inr (by norm_num)⟩
private theorem exists_1184 : ∃ a b : ℕ, (6 * 1184 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1184 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1185 : ∃ a b : ℕ, (6 * 1185 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1185 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1186 : ∃ a b : ℕ, (6 * 1186 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1186 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1187 : ∃ a b : ℕ, (6 * 1187 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1187 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1188 : ∃ a b : ℕ, (6 * 1188 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1188 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1189 : ∃ a b : ℕ, (6 * 1189 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1189 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1190 : ∃ a b : ℕ, (6 * 1190 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1190 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1191 : ∃ a b : ℕ, (6 * 1191 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1191 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1192 : ∃ a b : ℕ, (6 * 1192 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1192 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_1193 : ∃ a b : ℕ, (6 * 1193 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1193 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1194 : ∃ a b : ℕ, (6 * 1194 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1194 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1195 : ∃ a b : ℕ, (6 * 1195 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1195 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1196 : ∃ a b : ℕ, (6 * 1196 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1196 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1197 : ∃ a b : ℕ, (6 * 1197 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1197 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1198 : ∃ a b : ℕ, (6 * 1198 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1198 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1199 : ∃ a b : ℕ, (6 * 1199 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1199 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1200 : ∃ a b : ℕ, (6 * 1200 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1200 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1201 : ∃ a b : ℕ, (6 * 1201 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1201 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1202 : ∃ a b : ℕ, (6 * 1202 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1202 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1203 : ∃ a b : ℕ, (6 * 1203 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1203 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1204 : ∃ a b : ℕ, (6 * 1204 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1204 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1205 : ∃ a b : ℕ, (6 * 1205 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1205 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1206 : ∃ a b : ℕ, (6 * 1206 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1206 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1207 : ∃ a b : ℕ, (6 * 1207 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1207 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1208 : ∃ a b : ℕ, (6 * 1208 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1208 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1209 : ∃ a b : ℕ, (6 * 1209 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1209 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1210 : ∃ a b : ℕ, (6 * 1210 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1210 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1211 : ∃ a b : ℕ, (6 * 1211 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1211 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1212 : ∃ a b : ℕ, (6 * 1212 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1212 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1213 : ∃ a b : ℕ, (6 * 1213 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1213 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1214 : ∃ a b : ℕ, (6 * 1214 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1214 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_1215 : ∃ a b : ℕ, (6 * 1215 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1215 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1216 : ∃ a b : ℕ, (6 * 1216 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1216 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1217 : ∃ a b : ℕ, (6 * 1217 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1217 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1218 : ∃ a b : ℕ, (6 * 1218 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1218 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1219 : ∃ a b : ℕ, (6 * 1219 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1219 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1220 : ∃ a b : ℕ, (6 * 1220 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1220 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1221 : ∃ a b : ℕ, (6 * 1221 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1221 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1222 : ∃ a b : ℕ, (6 * 1222 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1222 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1223 : ∃ a b : ℕ, (6 * 1223 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1223 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1224 : ∃ a b : ℕ, (6 * 1224 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1224 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1225 : ∃ a b : ℕ, (6 * 1225 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1225 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, Or.inr (by norm_num)⟩
private theorem exists_1226 : ∃ a b : ℕ, (6 * 1226 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1226 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1227 : ∃ a b : ℕ, (6 * 1227 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1227 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1228 : ∃ a b : ℕ, (6 * 1228 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1228 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_1229 : ∃ a b : ℕ, (6 * 1229 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1229 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1230 : ∃ a b : ℕ, (6 * 1230 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1230 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1231 : ∃ a b : ℕ, (6 * 1231 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1231 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, Or.inr (by norm_num)⟩
private theorem exists_1232 : ∃ a b : ℕ, (6 * 1232 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1232 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_1233 : ∃ a b : ℕ, (6 * 1233 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1233 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1234 : ∃ a b : ℕ, (6 * 1234 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1234 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1235 : ∃ a b : ℕ, (6 * 1235 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1235 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, Or.inl (by norm_num)⟩
private theorem exists_1236 : ∃ a b : ℕ, (6 * 1236 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1236 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1237 : ∃ a b : ℕ, (6 * 1237 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1237 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1238 : ∃ a b : ℕ, (6 * 1238 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1238 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1239 : ∃ a b : ℕ, (6 * 1239 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1239 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_1240 : ∃ a b : ℕ, (6 * 1240 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1240 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1241 : ∃ a b : ℕ, (6 * 1241 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1241 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1242 : ∃ a b : ℕ, (6 * 1242 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1242 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, Or.inl (by norm_num)⟩
private theorem exists_1243 : ∃ a b : ℕ, (6 * 1243 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1243 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1244 : ∃ a b : ℕ, (6 * 1244 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1244 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1245 : ∃ a b : ℕ, (6 * 1245 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1245 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1246 : ∃ a b : ℕ, (6 * 1246 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1246 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1247 : ∃ a b : ℕ, (6 * 1247 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1247 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1248 : ∃ a b : ℕ, (6 * 1248 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1248 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1249 : ∃ a b : ℕ, (6 * 1249 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1249 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1250 : ∃ a b : ℕ, (6 * 1250 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1250 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩

private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250

private theorem of_range (n : ℕ) (hlo : 1101 ≤ n) (hN : n ≤ 1250) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n hlo (Nat.lt_succ_iff.mp h1126)
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151)
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176)
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201)
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226)
  exact block_1226_1250 n h1226 hN

def H1 : Prop := ∀ n : ℕ, 1100 < n → n ≤ 1250 → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 1250 < n → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1101 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1250
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
