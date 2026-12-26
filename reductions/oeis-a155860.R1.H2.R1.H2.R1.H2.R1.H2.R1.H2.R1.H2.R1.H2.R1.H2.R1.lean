import OMAReductions.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_951 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 951 + 1) : ∃ a b : ℕ, (6 * 951 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_952 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 952 + 1) : ∃ a b : ℕ, (6 * 952 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_953 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 953 + 1) : ∃ a b : ℕ, (6 * 953 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_954 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 954 + 1) : ∃ a b : ℕ, (6 * 954 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_955 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 955 + 1) : ∃ a b : ℕ, (6 * 955 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_956 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 956 + 1) : ∃ a b : ℕ, (6 * 956 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_957 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 957 + 1) : ∃ a b : ℕ, (6 * 957 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_958 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 958 + 1) : ∃ a b : ℕ, (6 * 958 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_959 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 959 + 1) : ∃ a b : ℕ, (6 * 959 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_960 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 960 + 1) : ∃ a b : ℕ, (6 * 960 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_961 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 961 + 1) : ∃ a b : ℕ, (6 * 961 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_962 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 962 + 1) : ∃ a b : ℕ, (6 * 962 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, (by norm_num)⟩
private theorem exists_963 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 963 + 1) : ∃ a b : ℕ, (6 * 963 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, (by norm_num)⟩
private theorem exists_964 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 964 + 1) : ∃ a b : ℕ, (6 * 964 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_965 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 965 + 1) : ∃ a b : ℕ, (6 * 965 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_966 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 966 + 1) : ∃ a b : ℕ, (6 * 966 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_967 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 967 + 1) : ∃ a b : ℕ, (6 * 967 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, (by norm_num)⟩
private theorem exists_968 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 968 + 1) : ∃ a b : ℕ, (6 * 968 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_969 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 969 + 1) : ∃ a b : ℕ, (6 * 969 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_970 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 970 + 1) : ∃ a b : ℕ, (6 * 970 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_971 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 971 + 1) : ∃ a b : ℕ, (6 * 971 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_972 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 972 + 1) : ∃ a b : ℕ, (6 * 972 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_973 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 973 + 1) : ∃ a b : ℕ, (6 * 973 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_974 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 974 + 1) : ∃ a b : ℕ, (6 * 974 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_975 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 975 + 1) : ∃ a b : ℕ, (6 * 975 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_976 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 976 + 1) : ∃ a b : ℕ, (6 * 976 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_977 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 977 + 1) : ∃ a b : ℕ, (6 * 977 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_978 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 978 + 1) : ∃ a b : ℕ, (6 * 978 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_979 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 979 + 1) : ∃ a b : ℕ, (6 * 979 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_980 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 980 + 1) : ∃ a b : ℕ, (6 * 980 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_981 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 981 + 1) : ∃ a b : ℕ, (6 * 981 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_982 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 982 + 1) : ∃ a b : ℕ, (6 * 982 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_983 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 983 + 1) : ∃ a b : ℕ, (6 * 983 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_984 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 984 + 1) : ∃ a b : ℕ, (6 * 984 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_985 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 985 + 1) : ∃ a b : ℕ, (6 * 985 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_986 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 986 + 1) : ∃ a b : ℕ, (6 * 986 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_987 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 987 + 1) : ∃ a b : ℕ, (6 * 987 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_988 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 988 + 1) : ∃ a b : ℕ, (6 * 988 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_989 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 989 + 1) : ∃ a b : ℕ, (6 * 989 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_990 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 990 + 1) : ∃ a b : ℕ, (6 * 990 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_991 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 991 + 1) : ∃ a b : ℕ, (6 * 991 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_992 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 992 + 1) : ∃ a b : ℕ, (6 * 992 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_993 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 993 + 1) : ∃ a b : ℕ, (6 * 993 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_994 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 994 + 1) : ∃ a b : ℕ, (6 * 994 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_995 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 995 + 1) : ∃ a b : ℕ, (6 * 995 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 9, (by norm_num)⟩
private theorem exists_996 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 996 + 1) : ∃ a b : ℕ, (6 * 996 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_997 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 997 + 1) : ∃ a b : ℕ, (6 * 997 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 9, (by norm_num)⟩
private theorem exists_998 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 998 + 1) : ∃ a b : ℕ, (6 * 998 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_999 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 999 + 1) : ∃ a b : ℕ, (6 * 999 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1000 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1000 + 1) : ∃ a b : ℕ, (6 * 1000 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1001 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1001 + 1) : ∃ a b : ℕ, (6 * 1001 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1002 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1002 + 1) : ∃ a b : ℕ, (6 * 1002 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1003 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1003 + 1) : ∃ a b : ℕ, (6 * 1003 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1004 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1004 + 1) : ∃ a b : ℕ, (6 * 1004 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1005 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1005 + 1) : ∃ a b : ℕ, (6 * 1005 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_1006 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1006 + 1) : ∃ a b : ℕ, (6 * 1006 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1007 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1007 + 1) : ∃ a b : ℕ, (6 * 1007 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1008 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1008 + 1) : ∃ a b : ℕ, (6 * 1008 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_1009 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1009 + 1) : ∃ a b : ℕ, (6 * 1009 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1010 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1010 + 1) : ∃ a b : ℕ, (6 * 1010 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1011 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1011 + 1) : ∃ a b : ℕ, (6 * 1011 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1012 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1012 + 1) : ∃ a b : ℕ, (6 * 1012 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1013 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1013 + 1) : ∃ a b : ℕ, (6 * 1013 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1014 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1014 + 1) : ∃ a b : ℕ, (6 * 1014 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_1015 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1015 + 1) : ∃ a b : ℕ, (6 * 1015 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_1016 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1016 + 1) : ∃ a b : ℕ, (6 * 1016 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1017 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1017 + 1) : ∃ a b : ℕ, (6 * 1017 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1018 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1018 + 1) : ∃ a b : ℕ, (6 * 1018 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1019 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1019 + 1) : ∃ a b : ℕ, (6 * 1019 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1020 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1020 + 1) : ∃ a b : ℕ, (6 * 1020 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1021 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1021 + 1) : ∃ a b : ℕ, (6 * 1021 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1022 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1022 + 1) : ∃ a b : ℕ, (6 * 1022 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_1023 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1023 + 1) : ∃ a b : ℕ, (6 * 1023 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1024 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1024 + 1) : ∃ a b : ℕ, (6 * 1024 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1025 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1025 + 1) : ∃ a b : ℕ, (6 * 1025 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1026 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1026 + 1) : ∃ a b : ℕ, (6 * 1026 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1027 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1027 + 1) : ∃ a b : ℕ, (6 * 1027 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_1028 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1028 + 1) : ∃ a b : ℕ, (6 * 1028 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1029 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1029 + 1) : ∃ a b : ℕ, (6 * 1029 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_1030 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1030 + 1) : ∃ a b : ℕ, (6 * 1030 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1031 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1031 + 1) : ∃ a b : ℕ, (6 * 1031 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1032 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1032 + 1) : ∃ a b : ℕ, (6 * 1032 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_1033 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1033 + 1) : ∃ a b : ℕ, (6 * 1033 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1034 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1034 + 1) : ∃ a b : ℕ, (6 * 1034 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1035 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1035 + 1) : ∃ a b : ℕ, (6 * 1035 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1036 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1036 + 1) : ∃ a b : ℕ, (6 * 1036 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1037 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1037 + 1) : ∃ a b : ℕ, (6 * 1037 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1038 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1038 + 1) : ∃ a b : ℕ, (6 * 1038 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1039 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1039 + 1) : ∃ a b : ℕ, (6 * 1039 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1040 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1040 + 1) : ∃ a b : ℕ, (6 * 1040 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_1041 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1041 + 1) : ∃ a b : ℕ, (6 * 1041 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1042 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1042 + 1) : ∃ a b : ℕ, (6 * 1042 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_1043 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1043 + 1) : ∃ a b : ℕ, (6 * 1043 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 8, (by norm_num)⟩
private theorem exists_1044 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1044 + 1) : ∃ a b : ℕ, (6 * 1044 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1045 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1045 + 1) : ∃ a b : ℕ, (6 * 1045 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1046 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1046 + 1) : ∃ a b : ℕ, (6 * 1046 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1047 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1047 + 1) : ∃ a b : ℕ, (6 * 1047 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1048 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1048 + 1) : ∃ a b : ℕ, (6 * 1048 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1049 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1049 + 1) : ∃ a b : ℕ, (6 * 1049 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1050 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1050 + 1) : ∃ a b : ℕ, (6 * 1050 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1051 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1051 + 1) : ∃ a b : ℕ, (6 * 1051 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1052 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1052 + 1) : ∃ a b : ℕ, (6 * 1052 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1053 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1053 + 1) : ∃ a b : ℕ, (6 * 1053 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1054 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1054 + 1) : ∃ a b : ℕ, (6 * 1054 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1055 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1055 + 1) : ∃ a b : ℕ, (6 * 1055 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1056 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1056 + 1) : ∃ a b : ℕ, (6 * 1056 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1057 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1057 + 1) : ∃ a b : ℕ, (6 * 1057 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1058 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1058 + 1) : ∃ a b : ℕ, (6 * 1058 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1059 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1059 + 1) : ∃ a b : ℕ, (6 * 1059 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1060 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1060 + 1) : ∃ a b : ℕ, (6 * 1060 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1061 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1061 + 1) : ∃ a b : ℕ, (6 * 1061 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1062 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1062 + 1) : ∃ a b : ℕ, (6 * 1062 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1063 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1063 + 1) : ∃ a b : ℕ, (6 * 1063 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1064 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1064 + 1) : ∃ a b : ℕ, (6 * 1064 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1065 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1065 + 1) : ∃ a b : ℕ, (6 * 1065 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_1066 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1066 + 1) : ∃ a b : ℕ, (6 * 1066 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1067 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1067 + 1) : ∃ a b : ℕ, (6 * 1067 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1068 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1068 + 1) : ∃ a b : ℕ, (6 * 1068 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_1069 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1069 + 1) : ∃ a b : ℕ, (6 * 1069 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1070 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1070 + 1) : ∃ a b : ℕ, (6 * 1070 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_1071 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1071 + 1) : ∃ a b : ℕ, (6 * 1071 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_1072 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1072 + 1) : ∃ a b : ℕ, (6 * 1072 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, (by norm_num)⟩
private theorem exists_1073 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1073 + 1) : ∃ a b : ℕ, (6 * 1073 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_1074 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1074 + 1) : ∃ a b : ℕ, (6 * 1074 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 9, (by norm_num)⟩
private theorem exists_1075 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1075 + 1) : ∃ a b : ℕ, (6 * 1075 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_1076 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1076 + 1) : ∃ a b : ℕ, (6 * 1076 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1077 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1077 + 1) : ∃ a b : ℕ, (6 * 1077 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1078 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1078 + 1) : ∃ a b : ℕ, (6 * 1078 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 8, (by norm_num)⟩
private theorem exists_1079 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1079 + 1) : ∃ a b : ℕ, (6 * 1079 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1080 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1080 + 1) : ∃ a b : ℕ, (6 * 1080 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1081 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1081 + 1) : ∃ a b : ℕ, (6 * 1081 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1082 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1082 + 1) : ∃ a b : ℕ, (6 * 1082 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_1083 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1083 + 1) : ∃ a b : ℕ, (6 * 1083 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1084 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1084 + 1) : ∃ a b : ℕ, (6 * 1084 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1085 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1085 + 1) : ∃ a b : ℕ, (6 * 1085 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_1086 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1086 + 1) : ∃ a b : ℕ, (6 * 1086 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1087 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1087 + 1) : ∃ a b : ℕ, (6 * 1087 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_1088 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1088 + 1) : ∃ a b : ℕ, (6 * 1088 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1089 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1089 + 1) : ∃ a b : ℕ, (6 * 1089 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1090 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1090 + 1) : ∃ a b : ℕ, (6 * 1090 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_1091 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1091 + 1) : ∃ a b : ℕ, (6 * 1091 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_1092 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1092 + 1) : ∃ a b : ℕ, (6 * 1092 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_1093 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1093 + 1) : ∃ a b : ℕ, (6 * 1093 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1094 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1094 + 1) : ∃ a b : ℕ, (6 * 1094 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1095 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1095 + 1) : ∃ a b : ℕ, (6 * 1095 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1096 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1096 + 1) : ∃ a b : ℕ, (6 * 1096 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1097 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1097 + 1) : ∃ a b : ℕ, (6 * 1097 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1098 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1098 + 1) : ∃ a b : ℕ, (6 * 1098 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_1099 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1099 + 1) : ∃ a b : ℕ, (6 * 1099 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_1100 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 1100 + 1) : ∃ a b : ℕ, (6 * 1100 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩

private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0
  · exact exists_1021 h0
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
  · exact exists_1046 h0
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0
  · exact exists_1055 h0
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
  · exact exists_1059 h0
  · exact exists_1060 h0
  · exact exists_1061 h0
  · exact exists_1062 h0
  · exact exists_1063 h0
  · exact exists_1064 h0
  · exact exists_1065 h0
  · exact exists_1066 h0
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0
  · exact exists_1084 h0
  · exact exists_1085 h0
  · exact exists_1086 h0
  · exact exists_1087 h0
  · exact exists_1088 h0
  · exact exists_1089 h0
  · exact exists_1090 h0
  · exact exists_1091 h0
  · exact exists_1092 h0
  · exact exists_1093 h0
  · exact exists_1094 h0
  · exact exists_1095 h0
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0

private theorem of_range (n : ℕ) (hlo : 951 ≤ n) (hN : n ≤ 1100) (h0 : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n hlo (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) h0
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) h0
  exact block_1076_1100 n h1076 hN h0

def H1 : Prop := ∀ n : ℕ, 950 < n → n ≤ 1100 → (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) → ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 1100 < n → (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) → ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 951 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1100
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a155860_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
