import OMAReductions.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_951 : ∃ a b : ℕ, (6 * 951 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 951 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_952 : ∃ a b : ℕ, (6 * 952 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 952 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_953 : ∃ a b : ℕ, (6 * 953 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 953 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_954 : ∃ a b : ℕ, (6 * 954 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 954 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_955 : ∃ a b : ℕ, (6 * 955 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 955 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_956 : ∃ a b : ℕ, (6 * 956 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 956 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_957 : ∃ a b : ℕ, (6 * 957 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 957 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_958 : ∃ a b : ℕ, (6 * 958 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 958 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_959 : ∃ a b : ℕ, (6 * 959 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 959 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_960 : ∃ a b : ℕ, (6 * 960 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 960 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_961 : ∃ a b : ℕ, (6 * 961 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 961 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_962 : ∃ a b : ℕ, (6 * 962 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 962 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_963 : ∃ a b : ℕ, (6 * 963 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 963 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, Or.inl (by norm_num)⟩
private theorem exists_964 : ∃ a b : ℕ, (6 * 964 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 964 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_965 : ∃ a b : ℕ, (6 * 965 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 965 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_966 : ∃ a b : ℕ, (6 * 966 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 966 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_967 : ∃ a b : ℕ, (6 * 967 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 967 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_968 : ∃ a b : ℕ, (6 * 968 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 968 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_969 : ∃ a b : ℕ, (6 * 969 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 969 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_970 : ∃ a b : ℕ, (6 * 970 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 970 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_971 : ∃ a b : ℕ, (6 * 971 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 971 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_972 : ∃ a b : ℕ, (6 * 972 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 972 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_973 : ∃ a b : ℕ, (6 * 973 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 973 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_974 : ∃ a b : ℕ, (6 * 974 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 974 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_975 : ∃ a b : ℕ, (6 * 975 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 975 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_976 : ∃ a b : ℕ, (6 * 976 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 976 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_977 : ∃ a b : ℕ, (6 * 977 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 977 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_978 : ∃ a b : ℕ, (6 * 978 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 978 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_979 : ∃ a b : ℕ, (6 * 979 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 979 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_980 : ∃ a b : ℕ, (6 * 980 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 980 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_981 : ∃ a b : ℕ, (6 * 981 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 981 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_982 : ∃ a b : ℕ, (6 * 982 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 982 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_983 : ∃ a b : ℕ, (6 * 983 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 983 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_984 : ∃ a b : ℕ, (6 * 984 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 984 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_985 : ∃ a b : ℕ, (6 * 985 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 985 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_986 : ∃ a b : ℕ, (6 * 986 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 986 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_987 : ∃ a b : ℕ, (6 * 987 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 987 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_988 : ∃ a b : ℕ, (6 * 988 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 988 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_989 : ∃ a b : ℕ, (6 * 989 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 989 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_990 : ∃ a b : ℕ, (6 * 990 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 990 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_991 : ∃ a b : ℕ, (6 * 991 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 991 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_992 : ∃ a b : ℕ, (6 * 992 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 992 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_993 : ∃ a b : ℕ, (6 * 993 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 993 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_994 : ∃ a b : ℕ, (6 * 994 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 994 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_995 : ∃ a b : ℕ, (6 * 995 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 995 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_996 : ∃ a b : ℕ, (6 * 996 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 996 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_997 : ∃ a b : ℕ, (6 * 997 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 997 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, Or.inl (by norm_num)⟩
private theorem exists_998 : ∃ a b : ℕ, (6 * 998 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 998 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_999 : ∃ a b : ℕ, (6 * 999 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 999 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1000 : ∃ a b : ℕ, (6 * 1000 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1000 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1001 : ∃ a b : ℕ, (6 * 1001 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1001 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1002 : ∃ a b : ℕ, (6 * 1002 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1002 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1003 : ∃ a b : ℕ, (6 * 1003 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1003 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1004 : ∃ a b : ℕ, (6 * 1004 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1004 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1005 : ∃ a b : ℕ, (6 * 1005 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1005 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_1006 : ∃ a b : ℕ, (6 * 1006 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1006 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1007 : ∃ a b : ℕ, (6 * 1007 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1007 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1008 : ∃ a b : ℕ, (6 * 1008 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1008 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1009 : ∃ a b : ℕ, (6 * 1009 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1009 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1010 : ∃ a b : ℕ, (6 * 1010 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1010 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1011 : ∃ a b : ℕ, (6 * 1011 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1011 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1012 : ∃ a b : ℕ, (6 * 1012 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1012 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1013 : ∃ a b : ℕ, (6 * 1013 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1013 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1014 : ∃ a b : ℕ, (6 * 1014 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1014 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1015 : ∃ a b : ℕ, (6 * 1015 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1015 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1016 : ∃ a b : ℕ, (6 * 1016 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1016 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1017 : ∃ a b : ℕ, (6 * 1017 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1017 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1018 : ∃ a b : ℕ, (6 * 1018 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1018 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1019 : ∃ a b : ℕ, (6 * 1019 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1019 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1020 : ∃ a b : ℕ, (6 * 1020 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1020 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1021 : ∃ a b : ℕ, (6 * 1021 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1021 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1022 : ∃ a b : ℕ, (6 * 1022 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1022 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1023 : ∃ a b : ℕ, (6 * 1023 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1023 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1024 : ∃ a b : ℕ, (6 * 1024 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1024 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1025 : ∃ a b : ℕ, (6 * 1025 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1025 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1026 : ∃ a b : ℕ, (6 * 1026 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1026 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1027 : ∃ a b : ℕ, (6 * 1027 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1027 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1028 : ∃ a b : ℕ, (6 * 1028 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1028 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1029 : ∃ a b : ℕ, (6 * 1029 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1029 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1030 : ∃ a b : ℕ, (6 * 1030 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1030 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1031 : ∃ a b : ℕ, (6 * 1031 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1031 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1032 : ∃ a b : ℕ, (6 * 1032 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1032 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_1033 : ∃ a b : ℕ, (6 * 1033 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1033 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1034 : ∃ a b : ℕ, (6 * 1034 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1034 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1035 : ∃ a b : ℕ, (6 * 1035 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1035 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1036 : ∃ a b : ℕ, (6 * 1036 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1036 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1037 : ∃ a b : ℕ, (6 * 1037 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1037 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1038 : ∃ a b : ℕ, (6 * 1038 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1038 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1039 : ∃ a b : ℕ, (6 * 1039 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1039 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1040 : ∃ a b : ℕ, (6 * 1040 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1040 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1041 : ∃ a b : ℕ, (6 * 1041 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1041 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1042 : ∃ a b : ℕ, (6 * 1042 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1042 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1043 : ∃ a b : ℕ, (6 * 1043 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1043 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1044 : ∃ a b : ℕ, (6 * 1044 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1044 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1045 : ∃ a b : ℕ, (6 * 1045 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1045 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1046 : ∃ a b : ℕ, (6 * 1046 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1046 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1047 : ∃ a b : ℕ, (6 * 1047 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1047 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1048 : ∃ a b : ℕ, (6 * 1048 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1048 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1049 : ∃ a b : ℕ, (6 * 1049 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1049 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1050 : ∃ a b : ℕ, (6 * 1050 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1050 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1051 : ∃ a b : ℕ, (6 * 1051 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1051 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1052 : ∃ a b : ℕ, (6 * 1052 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1052 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1053 : ∃ a b : ℕ, (6 * 1053 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1053 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1054 : ∃ a b : ℕ, (6 * 1054 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1054 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1055 : ∃ a b : ℕ, (6 * 1055 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1055 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1056 : ∃ a b : ℕ, (6 * 1056 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1056 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1057 : ∃ a b : ℕ, (6 * 1057 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1057 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1058 : ∃ a b : ℕ, (6 * 1058 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1058 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1059 : ∃ a b : ℕ, (6 * 1059 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1059 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1060 : ∃ a b : ℕ, (6 * 1060 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1060 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1061 : ∃ a b : ℕ, (6 * 1061 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1061 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1062 : ∃ a b : ℕ, (6 * 1062 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1062 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1063 : ∃ a b : ℕ, (6 * 1063 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1063 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1064 : ∃ a b : ℕ, (6 * 1064 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1064 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1065 : ∃ a b : ℕ, (6 * 1065 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1065 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1066 : ∃ a b : ℕ, (6 * 1066 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1066 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1067 : ∃ a b : ℕ, (6 * 1067 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1067 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1068 : ∃ a b : ℕ, (6 * 1068 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1068 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1069 : ∃ a b : ℕ, (6 * 1069 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1069 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1070 : ∃ a b : ℕ, (6 * 1070 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1070 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_1071 : ∃ a b : ℕ, (6 * 1071 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1071 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1072 : ∃ a b : ℕ, (6 * 1072 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1072 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1073 : ∃ a b : ℕ, (6 * 1073 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1073 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1074 : ∃ a b : ℕ, (6 * 1074 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1074 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_1075 : ∃ a b : ℕ, (6 * 1075 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1075 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_1076 : ∃ a b : ℕ, (6 * 1076 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1076 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1077 : ∃ a b : ℕ, (6 * 1077 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1077 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1078 : ∃ a b : ℕ, (6 * 1078 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1078 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_1079 : ∃ a b : ℕ, (6 * 1079 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1079 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1080 : ∃ a b : ℕ, (6 * 1080 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1080 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1081 : ∃ a b : ℕ, (6 * 1081 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1081 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1082 : ∃ a b : ℕ, (6 * 1082 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1082 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1083 : ∃ a b : ℕ, (6 * 1083 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1083 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1084 : ∃ a b : ℕ, (6 * 1084 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1084 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1085 : ∃ a b : ℕ, (6 * 1085 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1085 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, Or.inr (by norm_num)⟩
private theorem exists_1086 : ∃ a b : ℕ, (6 * 1086 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1086 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1087 : ∃ a b : ℕ, (6 * 1087 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1087 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_1088 : ∃ a b : ℕ, (6 * 1088 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1088 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1089 : ∃ a b : ℕ, (6 * 1089 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1089 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1090 : ∃ a b : ℕ, (6 * 1090 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1090 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1091 : ∃ a b : ℕ, (6 * 1091 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1091 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_1092 : ∃ a b : ℕ, (6 * 1092 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1092 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1093 : ∃ a b : ℕ, (6 * 1093 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1093 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1094 : ∃ a b : ℕ, (6 * 1094 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1094 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_1095 : ∃ a b : ℕ, (6 * 1095 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1095 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1096 : ∃ a b : ℕ, (6 * 1096 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1096 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1097 : ∃ a b : ℕ, (6 * 1097 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1097 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_1098 : ∃ a b : ℕ, (6 * 1098 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1098 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_1099 : ∃ a b : ℕ, (6 * 1099 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1099 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_1100 : ∃ a b : ℕ, (6 * 1100 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 1100 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩

private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_951
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_976
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980
  · exact exists_981
  · exact exists_982
  · exact exists_983
  · exact exists_984
  · exact exists_985
  · exact exists_986
  · exact exists_987
  · exact exists_988
  · exact exists_989
  · exact exists_990
  · exact exists_991
  · exact exists_992
  · exact exists_993
  · exact exists_994
  · exact exists_995
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 951 ≤ n) (hN : n ≤ 1100) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n hlo (Nat.lt_succ_iff.mp h976)
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001)
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026)
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051)
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076)
  exact block_1076_1100 n h1076 hN

def H1 : Prop := ∀ n : ℕ, 950 < n → n ≤ 1100 → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 1100 < n → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 951 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1100
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
