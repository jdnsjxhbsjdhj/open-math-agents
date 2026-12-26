import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083382.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1130 (cases in [981, 1130]). -/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_981 : ∃ p : ℕ, p.Prime ∧ (981 - 1) * 981 < p ∧ p < 981 * 981 :=
  ⟨961393, (lucas_prime 961393 5 [2, 2, 2, 2, 3, 20029] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_982 : ∃ p : ℕ, p.Prime ∧ (982 - 1) * 982 < p ∧ p < 982 * 982 :=
  ⟨963343, (lucas_prime 963343 5 [2, 3, 3, 109, 491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_983 : ∃ p : ℕ, p.Prime ∧ (983 - 1) * 983 < p ∧ p < 983 * 983 :=
  ⟨965317, (lucas_prime 965317 6 [2, 2, 3, 11, 71, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_984 : ∃ p : ℕ, p.Prime ∧ (984 - 1) * 984 < p ∧ p < 984 * 984 :=
  ⟨967289, (lucas_prime 967289 13 [2, 2, 2, 7, 23, 751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_985 : ∃ p : ℕ, p.Prime ∧ (985 - 1) * 985 < p ∧ p < 985 * 985 :=
  ⟨969253, (lucas_prime 969253 2 [2, 2, 3, 37, 37, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_986 : ∃ p : ℕ, p.Prime ∧ (986 - 1) * 986 < p ∧ p < 986 * 986 :=
  ⟨971237, (lucas_prime 971237 2 [2, 2, 7, 34687] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_987 : ∃ p : ℕ, p.Prime ∧ (987 - 1) * 987 < p ∧ p < 987 * 987 :=
  ⟨973187, (lucas_prime 973187 2 [2, 53, 9181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_988 : ∃ p : ℕ, p.Prime ∧ (988 - 1) * 988 < p ∧ p < 988 * 988 :=
  ⟨975157, (lucas_prime 975157 2 [2, 2, 3, 7, 13, 19, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_989 : ∃ p : ℕ, p.Prime ∧ (989 - 1) * 989 < p ∧ p < 989 * 989 :=
  ⟨977147, (lucas_prime 977147 2 [2, 488573] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_990 : ∃ p : ℕ, p.Prime ∧ (990 - 1) * 990 < p ∧ p < 990 * 990 :=
  ⟨979117, (lucas_prime 979117 2 [2, 2, 3, 139, 587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_991 : ∃ p : ℕ, p.Prime ∧ (991 - 1) * 991 < p ∧ p < 991 * 991 :=
  ⟨981091, (lucas_prime 981091 14 [2, 3, 3, 5, 11, 991] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_992 : ∃ p : ℕ, p.Prime ∧ (992 - 1) * 992 < p ∧ p < 992 * 992 :=
  ⟨983083, (lucas_prime 983083 3 [2, 3, 163847] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_993 : ∃ p : ℕ, p.Prime ∧ (993 - 1) * 993 < p ∧ p < 993 * 993 :=
  ⟨985057, (lucas_prime 985057 5 [2, 2, 2, 2, 2, 3, 31, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_994 : ∃ p : ℕ, p.Prime ∧ (994 - 1) * 994 < p ∧ p < 994 * 994 :=
  ⟨987043, (lucas_prime 987043 2 [2, 3, 7, 71, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_995 : ∃ p : ℕ, p.Prime ∧ (995 - 1) * 995 < p ∧ p < 995 * 995 :=
  ⟨989059, (lucas_prime 989059 2 [2, 3, 7, 23549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_996 : ∃ p : ℕ, p.Prime ∧ (996 - 1) * 996 < p ∧ p < 996 * 996 :=
  ⟨991027, (lucas_prime 991027 2 [2, 3, 3, 55057] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_997 : ∃ p : ℕ, p.Prime ∧ (997 - 1) * 997 < p ∧ p < 997 * 997 :=
  ⟨993037, (lucas_prime 993037 5 [2, 2, 3, 11, 7523] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_998 : ∃ p : ℕ, p.Prime ∧ (998 - 1) * 998 < p ∧ p < 998 * 998 :=
  ⟨995009, (lucas_prime 995009 3 [2, 2, 2, 2, 2, 2, 7, 2221] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_999 : ∃ p : ℕ, p.Prime ∧ (999 - 1) * 999 < p ∧ p < 999 * 999 :=
  ⟨997013, (lucas_prime 997013 2 [2, 2, 249253] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ p : ℕ, p.Prime ∧ (1000 - 1) * 1000 < p ∧ p < 1000 * 1000 :=
  ⟨999007, (lucas_prime 999007 3 [2, 3, 31, 41, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1001 : ∃ p : ℕ, p.Prime ∧ (1001 - 1) * 1001 < p ∧ p < 1001 * 1001 :=
  ⟨1001003, (lucas_prime 1001003 2 [2, 500501] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ p : ℕ, p.Prime ∧ (1002 - 1) * 1002 < p ∧ p < 1002 * 1002 :=
  ⟨1003003, (lucas_prime 1003003 7 [2, 3, 7, 11, 13, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ p : ℕ, p.Prime ∧ (1003 - 1) * 1003 < p ∧ p < 1003 * 1003 :=
  ⟨1005007, (lucas_prime 1005007 3 [2, 3, 17, 59, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ p : ℕ, p.Prime ∧ (1004 - 1) * 1004 < p ∧ p < 1004 * 1004 :=
  ⟨1007021, (lucas_prime 1007021 12 [2, 2, 5, 7, 7193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ p : ℕ, p.Prime ∧ (1005 - 1) * 1005 < p ∧ p < 1005 * 1005 :=
  ⟨1009037, (lucas_prime 1009037 5 [2, 2, 7, 36037] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ p : ℕ, p.Prime ∧ (1006 - 1) * 1006 < p ∧ p < 1006 * 1006 :=
  ⟨1011037, (lucas_prime 1011037 2 [2, 2, 3, 13, 6481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ p : ℕ, p.Prime ∧ (1007 - 1) * 1007 < p ∧ p < 1007 * 1007 :=
  ⟨1013053, (lucas_prime 1013053 5 [2, 2, 3, 84421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ p : ℕ, p.Prime ∧ (1008 - 1) * 1008 < p ∧ p < 1008 * 1008 :=
  ⟨1015057, (lucas_prime 1015057 5 [2, 2, 2, 2, 3, 3, 7, 19, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ p : ℕ, p.Prime ∧ (1009 - 1) * 1009 < p ∧ p < 1009 * 1009 :=
  ⟨1017077, (lucas_prime 1017077 2 [2, 2, 17, 14957] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ p : ℕ, p.Prime ∧ (1010 - 1) * 1010 < p ∧ p < 1010 * 1010 :=
  ⟨1019093, (lucas_prime 1019093 2 [2, 2, 254773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ p : ℕ, p.Prime ∧ (1011 - 1) * 1011 < p ∧ p < 1011 * 1011 :=
  ⟨1021123, (lucas_prime 1021123 2 [2, 3, 3, 17, 47, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ p : ℕ, p.Prime ∧ (1012 - 1) * 1012 < p ∧ p < 1012 * 1012 :=
  ⟨1023133, (lucas_prime 1023133 2 [2, 2, 3, 11, 23, 337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ p : ℕ, p.Prime ∧ (1013 - 1) * 1013 < p ∧ p < 1013 * 1013 :=
  ⟨1025161, (lucas_prime 1025161 13 [2, 2, 2, 3, 5, 8543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ p : ℕ, p.Prime ∧ (1014 - 1) * 1014 < p ∧ p < 1014 * 1014 :=
  ⟨1027189, (lucas_prime 1027189 2 [2, 2, 3, 3, 3, 9511] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ p : ℕ, p.Prime ∧ (1015 - 1) * 1015 < p ∧ p < 1015 * 1015 :=
  ⟨1029247, (lucas_prime 1029247 3 [2, 3, 171541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ p : ℕ, p.Prime ∧ (1016 - 1) * 1016 < p ∧ p < 1016 * 1016 :=
  ⟨1031267, (lucas_prime 1031267 2 [2, 61, 79, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ p : ℕ, p.Prime ∧ (1017 - 1) * 1017 < p ∧ p < 1017 * 1017 :=
  ⟨1033273, (lucas_prime 1033273 10 [2, 2, 2, 3, 3, 113, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ p : ℕ, p.Prime ∧ (1018 - 1) * 1018 < p ∧ p < 1018 * 1018 :=
  ⟨1035313, (lucas_prime 1035313 7 [2, 2, 2, 2, 3, 21569] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ p : ℕ, p.Prime ∧ (1019 - 1) * 1019 < p ∧ p < 1019 * 1019 :=
  ⟨1037347, (lucas_prime 1037347 2 [2, 3, 23, 7517] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ p : ℕ, p.Prime ∧ (1020 - 1) * 1020 < p ∧ p < 1020 * 1020 :=
  ⟨1039387, (lucas_prime 1039387 2 [2, 3, 211, 821] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ p : ℕ, p.Prime ∧ (1021 - 1) * 1021 < p ∧ p < 1021 * 1021 :=
  ⟨1041421, (lucas_prime 1041421 11 [2, 2, 3, 5, 17, 1021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ p : ℕ, p.Prime ∧ (1022 - 1) * 1022 < p ∧ p < 1022 * 1022 :=
  ⟨1043467, (lucas_prime 1043467 2 [2, 3, 61, 2851] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ p : ℕ, p.Prime ∧ (1023 - 1) * 1023 < p ∧ p < 1023 * 1023 :=
  ⟨1045507, (lucas_prime 1045507 5 [2, 3, 7, 11, 31, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ p : ℕ, p.Prime ∧ (1024 - 1) * 1024 < p ∧ p < 1024 * 1024 :=
  ⟨1047559, (lucas_prime 1047559 3 [2, 3, 23, 7591] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ p : ℕ, p.Prime ∧ (1025 - 1) * 1025 < p ∧ p < 1025 * 1025 :=
  ⟨1049603, (lucas_prime 1049603 2 [2, 524801] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ p : ℕ, p.Prime ∧ (1026 - 1) * 1026 < p ∧ p < 1026 * 1026 :=
  ⟨1051663, (lucas_prime 1051663 3 [2, 3, 175277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ p : ℕ, p.Prime ∧ (1027 - 1) * 1027 < p ∧ p < 1027 * 1027 :=
  ⟨1053707, (lucas_prime 1053707 2 [2, 526853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ p : ℕ, p.Prime ∧ (1028 - 1) * 1028 < p ∧ p < 1028 * 1028 :=
  ⟨1055771, (lucas_prime 1055771 2 [2, 5, 71, 1487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ p : ℕ, p.Prime ∧ (1029 - 1) * 1029 < p ∧ p < 1029 * 1029 :=
  ⟨1057831, (lucas_prime 1057831 11 [2, 3, 5, 37, 953] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ p : ℕ, p.Prime ∧ (1030 - 1) * 1030 < p ∧ p < 1030 * 1030 :=
  ⟨1059871, (lucas_prime 1059871 3 [2, 3, 5, 7, 7, 7, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ p : ℕ, p.Prime ∧ (1031 - 1) * 1031 < p ∧ p < 1031 * 1031 :=
  ⟨1061959, (lucas_prime 1061959 3 [2, 3, 379, 467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ p : ℕ, p.Prime ∧ (1032 - 1) * 1032 < p ∧ p < 1032 * 1032 :=
  ⟨1063999, (lucas_prime 1063999 3 [2, 3, 3, 13, 4547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ p : ℕ, p.Prime ∧ (1033 - 1) * 1033 < p ∧ p < 1033 * 1033 :=
  ⟨1066063, (lucas_prime 1066063 3 [2, 3, 177677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ p : ℕ, p.Prime ∧ (1034 - 1) * 1034 < p ∧ p < 1034 * 1034 :=
  ⟨1068131, (lucas_prime 1068131 2 [2, 5, 7, 15259] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ p : ℕ, p.Prime ∧ (1035 - 1) * 1035 < p ∧ p < 1035 * 1035 :=
  ⟨1070197, (lucas_prime 1070197 2 [2, 2, 3, 101, 883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ p : ℕ, p.Prime ∧ (1036 - 1) * 1036 < p ∧ p < 1036 * 1036 :=
  ⟨1072301, (lucas_prime 1072301 2 [2, 2, 5, 5, 10723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ p : ℕ, p.Prime ∧ (1037 - 1) * 1037 < p ∧ p < 1037 * 1037 :=
  ⟨1074343, (lucas_prime 1074343 5 [2, 3, 179057] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ p : ℕ, p.Prime ∧ (1038 - 1) * 1038 < p ∧ p < 1038 * 1038 :=
  ⟨1076417, (lucas_prime 1076417 3 [2, 2, 2, 2, 2, 2, 11, 11, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ p : ℕ, p.Prime ∧ (1039 - 1) * 1039 < p ∧ p < 1039 * 1039 :=
  ⟨1078489, (lucas_prime 1078489 7 [2, 2, 2, 3, 3, 3, 4993] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ p : ℕ, p.Prime ∧ (1040 - 1) * 1040 < p ∧ p < 1040 * 1040 :=
  ⟨1080589, (lucas_prime 1080589 2 [2, 2, 3, 17, 5297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ p : ℕ, p.Prime ∧ (1041 - 1) * 1041 < p ∧ p < 1041 * 1041 :=
  ⟨1082647, (lucas_prime 1082647 3 [2, 3, 3, 3, 3, 41, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ p : ℕ, p.Prime ∧ (1042 - 1) * 1042 < p ∧ p < 1042 * 1042 :=
  ⟨1084723, (lucas_prime 1084723 2 [2, 3, 347, 521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ p : ℕ, p.Prime ∧ (1043 - 1) * 1043 < p ∧ p < 1043 * 1043 :=
  ⟨1086809, (lucas_prime 1086809 3 [2, 2, 2, 135851] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ p : ℕ, p.Prime ∧ (1044 - 1) * 1044 < p ∧ p < 1044 * 1044 :=
  ⟨1088903, (lucas_prime 1088903 5 [2, 544451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ p : ℕ, p.Prime ∧ (1045 - 1) * 1045 < p ∧ p < 1045 * 1045 :=
  ⟨1090997, (lucas_prime 1090997 2 [2, 2, 43, 6343] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ p : ℕ, p.Prime ∧ (1046 - 1) * 1046 < p ∧ p < 1046 * 1046 :=
  ⟨1093087, (lucas_prime 1093087 6 [2, 3, 3, 60727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ p : ℕ, p.Prime ∧ (1047 - 1) * 1047 < p ∧ p < 1047 * 1047 :=
  ⟨1095169, (lucas_prime 1095169 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ p : ℕ, p.Prime ∧ (1048 - 1) * 1048 < p ∧ p < 1048 * 1048 :=
  ⟨1097267, (lucas_prime 1097267 2 [2, 139, 3947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ p : ℕ, p.Prime ∧ (1049 - 1) * 1049 < p ∧ p < 1049 * 1049 :=
  ⟨1099363, (lucas_prime 1099363 5 [2, 3, 11, 16657] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ p : ℕ, p.Prime ∧ (1050 - 1) * 1050 < p ∧ p < 1050 * 1050 :=
  ⟨1101467, (lucas_prime 1101467 2 [2, 550733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ p : ℕ, p.Prime ∧ (1051 - 1) * 1051 < p ∧ p < 1051 * 1051 :=
  ⟨1103561, (lucas_prime 1103561 3 [2, 2, 2, 5, 47, 587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ p : ℕ, p.Prime ∧ (1052 - 1) * 1052 < p ∧ p < 1052 * 1052 :=
  ⟨1105661, (lucas_prime 1105661 2 [2, 2, 5, 59, 937] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ p : ℕ, p.Prime ∧ (1053 - 1) * 1053 < p ∧ p < 1053 * 1053 :=
  ⟨1107763, (lucas_prime 1107763 2 [2, 3, 184627] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ p : ℕ, p.Prime ∧ (1054 - 1) * 1054 < p ∧ p < 1054 * 1054 :=
  ⟨1109869, (lucas_prime 1109869 2 [2, 2, 3, 92489] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ p : ℕ, p.Prime ∧ (1055 - 1) * 1055 < p ∧ p < 1055 * 1055 :=
  ⟨1111991, (lucas_prime 1111991 11 [2, 5, 11, 11, 919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ p : ℕ, p.Prime ∧ (1056 - 1) * 1056 < p ∧ p < 1056 * 1056 :=
  ⟨1114111, (lucas_prime 1114111 3 [2, 3, 3, 5, 12379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ p : ℕ, p.Prime ∧ (1057 - 1) * 1057 < p ∧ p < 1057 * 1057 :=
  ⟨1116209, (lucas_prime 1116209 3 [2, 2, 2, 2, 69763] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ p : ℕ, p.Prime ∧ (1058 - 1) * 1058 < p ∧ p < 1058 * 1058 :=
  ⟨1118309, (lucas_prime 1118309 2 [2, 2, 279577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ p : ℕ, p.Prime ∧ (1059 - 1) * 1059 < p ∧ p < 1059 * 1059 :=
  ⟨1120423, (lucas_prime 1120423 3 [2, 3, 23, 23, 353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ p : ℕ, p.Prime ∧ (1060 - 1) * 1060 < p ∧ p < 1060 * 1060 :=
  ⟨1122551, (lucas_prime 1122551 17 [2, 5, 5, 11, 13, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ p : ℕ, p.Prime ∧ (1061 - 1) * 1061 < p ∧ p < 1061 * 1061 :=
  ⟨1124681, (lucas_prime 1124681 3 [2, 2, 2, 5, 31, 907] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ p : ℕ, p.Prime ∧ (1062 - 1) * 1062 < p ∧ p < 1062 * 1062 :=
  ⟨1126787, (lucas_prime 1126787 2 [2, 383, 1471] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ p : ℕ, p.Prime ∧ (1063 - 1) * 1063 < p ∧ p < 1063 * 1063 :=
  ⟨1128917, (lucas_prime 1128917 2 [2, 2, 282229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ p : ℕ, p.Prime ∧ (1064 - 1) * 1064 < p ∧ p < 1064 * 1064 :=
  ⟨1131047, (lucas_prime 1131047 5 [2, 7, 80789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ p : ℕ, p.Prime ∧ (1065 - 1) * 1065 < p ∧ p < 1065 * 1065 :=
  ⟨1133173, (lucas_prime 1133173 2 [2, 2, 3, 3, 31477] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ p : ℕ, p.Prime ∧ (1066 - 1) * 1066 < p ∧ p < 1066 * 1066 :=
  ⟨1135291, (lucas_prime 1135291 2 [2, 3, 5, 13, 41, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ p : ℕ, p.Prime ∧ (1067 - 1) * 1067 < p ∧ p < 1067 * 1067 :=
  ⟨1137427, (lucas_prime 1137427 2 [2, 3, 293, 647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ p : ℕ, p.Prime ∧ (1068 - 1) * 1068 < p ∧ p < 1068 * 1068 :=
  ⟨1139557, (lucas_prime 1139557 5 [2, 2, 3, 11, 89, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ p : ℕ, p.Prime ∧ (1069 - 1) * 1069 < p ∧ p < 1069 * 1069 :=
  ⟨1141717, (lucas_prime 1141717 2 [2, 2, 3, 95143] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ p : ℕ, p.Prime ∧ (1070 - 1) * 1070 < p ∧ p < 1070 * 1070 :=
  ⟨1143851, (lucas_prime 1143851 2 [2, 5, 5, 22877] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ p : ℕ, p.Prime ∧ (1071 - 1) * 1071 < p ∧ p < 1071 * 1071 :=
  ⟨1145971, (lucas_prime 1145971 2 [2, 3, 3, 5, 7, 17, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ p : ℕ, p.Prime ∧ (1072 - 1) * 1072 < p ∧ p < 1072 * 1072 :=
  ⟨1148167, (lucas_prime 1148167 3 [2, 3, 3, 227, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ p : ℕ, p.Prime ∧ (1073 - 1) * 1073 < p ∧ p < 1073 * 1073 :=
  ⟨1150301, (lucas_prime 1150301 2 [2, 2, 5, 5, 11503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ p : ℕ, p.Prime ∧ (1074 - 1) * 1074 < p ∧ p < 1074 * 1074 :=
  ⟨1152419, (lucas_prime 1152419 2 [2, 233, 2473] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ p : ℕ, p.Prime ∧ (1075 - 1) * 1075 < p ∧ p < 1075 * 1075 :=
  ⟨1154551, (lucas_prime 1154551 3 [2, 3, 5, 5, 43, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ p : ℕ, p.Prime ∧ (1076 - 1) * 1076 < p ∧ p < 1076 * 1076 :=
  ⟨1156709, (lucas_prime 1156709 2 [2, 2, 7, 109, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ p : ℕ, p.Prime ∧ (1077 - 1) * 1077 < p ∧ p < 1077 * 1077 :=
  ⟨1158863, (lucas_prime 1158863 5 [2, 71, 8161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ p : ℕ, p.Prime ∧ (1078 - 1) * 1078 < p ∧ p < 1078 * 1078 :=
  ⟨1161007, (lucas_prime 1161007 3 [2, 3, 7, 7, 11, 359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ p : ℕ, p.Prime ∧ (1079 - 1) * 1079 < p ∧ p < 1079 * 1079 :=
  ⟨1163167, (lucas_prime 1163167 3 [2, 3, 193861] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ p : ℕ, p.Prime ∧ (1080 - 1) * 1080 < p ∧ p < 1080 * 1080 :=
  ⟨1165349, (lucas_prime 1165349 2 [2, 2, 291337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ p : ℕ, p.Prime ∧ (1081 - 1) * 1081 < p ∧ p < 1081 * 1081 :=
  ⟨1167539, (lucas_prime 1167539 2 [2, 583769] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ p : ℕ, p.Prime ∧ (1082 - 1) * 1082 < p ∧ p < 1082 * 1082 :=
  ⟨1169647, (lucas_prime 1169647 5 [2, 3, 151, 1291] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ p : ℕ, p.Prime ∧ (1083 - 1) * 1083 < p ∧ p < 1083 * 1083 :=
  ⟨1171811, (lucas_prime 1171811 2 [2, 5, 17, 61, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ p : ℕ, p.Prime ∧ (1084 - 1) * 1084 < p ∧ p < 1084 * 1084 :=
  ⟨1173979, (lucas_prime 1173979 2 [2, 3, 3, 13, 29, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ p : ℕ, p.Prime ∧ (1085 - 1) * 1085 < p ∧ p < 1085 * 1085 :=
  ⟨1176163, (lucas_prime 1176163 3 [2, 3, 13, 17, 887] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ p : ℕ, p.Prime ∧ (1086 - 1) * 1086 < p ∧ p < 1086 * 1086 :=
  ⟨1178347, (lucas_prime 1178347 2 [2, 3, 13, 15107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ p : ℕ, p.Prime ∧ (1087 - 1) * 1087 < p ∧ p < 1087 * 1087 :=
  ⟨1180493, (lucas_prime 1180493 2 [2, 2, 295123] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ p : ℕ, p.Prime ∧ (1088 - 1) * 1088 < p ∧ p < 1088 * 1088 :=
  ⟨1182659, (lucas_prime 1182659 2 [2, 113, 5233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ p : ℕ, p.Prime ∧ (1089 - 1) * 1089 < p ∧ p < 1089 * 1089 :=
  ⟨1184837, (lucas_prime 1184837 2 [2, 2, 139, 2131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ p : ℕ, p.Prime ∧ (1090 - 1) * 1090 < p ∧ p < 1090 * 1090 :=
  ⟨1187023, (lucas_prime 1187023 5 [2, 3, 197837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ p : ℕ, p.Prime ∧ (1091 - 1) * 1091 < p ∧ p < 1091 * 1091 :=
  ⟨1189193, (lucas_prime 1189193 3 [2, 2, 2, 23, 23, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ p : ℕ, p.Prime ∧ (1092 - 1) * 1092 < p ∧ p < 1092 * 1092 :=
  ⟨1191373, (lucas_prime 1191373 6 [2, 2, 3, 7, 13, 1091] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ p : ℕ, p.Prime ∧ (1093 - 1) * 1093 < p ∧ p < 1093 * 1093 :=
  ⟨1193557, (lucas_prime 1193557 6 [2, 2, 3, 7, 13, 1093] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ p : ℕ, p.Prime ∧ (1094 - 1) * 1094 < p ∧ p < 1094 * 1094 :=
  ⟨1195751, (lucas_prime 1195751 7 [2, 5, 5, 5, 4783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ p : ℕ, p.Prime ∧ (1095 - 1) * 1095 < p ∧ p < 1095 * 1095 :=
  ⟨1197941, (lucas_prime 1197941 2 [2, 2, 5, 89, 673] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ p : ℕ, p.Prime ∧ (1096 - 1) * 1096 < p ∧ p < 1096 * 1096 :=
  ⟨1200139, (lucas_prime 1200139 10 [2, 3, 200023] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ p : ℕ, p.Prime ∧ (1097 - 1) * 1097 < p ∧ p < 1097 * 1097 :=
  ⟨1202317, (lucas_prime 1202317 2 [2, 2, 3, 100193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ p : ℕ, p.Prime ∧ (1098 - 1) * 1098 < p ∧ p < 1098 * 1098 :=
  ⟨1204507, (lucas_prime 1204507 5 [2, 3, 3, 61, 1097] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ p : ℕ, p.Prime ∧ (1099 - 1) * 1099 < p ∧ p < 1099 * 1099 :=
  ⟨1206703, (lucas_prime 1206703 7 [2, 3, 3, 7, 61, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ p : ℕ, p.Prime ∧ (1100 - 1) * 1100 < p ∧ p < 1100 * 1100 :=
  ⟨1208927, (lucas_prime 1208927 5 [2, 23, 41, 641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ p : ℕ, p.Prime ∧ (1101 - 1) * 1101 < p ∧ p < 1101 * 1101 :=
  ⟨1211141, (lucas_prime 1211141 2 [2, 2, 5, 7, 41, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ p : ℕ, p.Prime ∧ (1102 - 1) * 1102 < p ∧ p < 1102 * 1102 :=
  ⟨1213327, (lucas_prime 1213327 11 [2, 3, 3, 3, 22469] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ p : ℕ, p.Prime ∧ (1103 - 1) * 1103 < p ∧ p < 1103 * 1103 :=
  ⟨1215509, (lucas_prime 1215509 2 [2, 2, 7, 43411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ p : ℕ, p.Prime ∧ (1104 - 1) * 1104 < p ∧ p < 1104 * 1104 :=
  ⟨1217719, (lucas_prime 1217719 3 [2, 3, 3, 67651] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ p : ℕ, p.Prime ∧ (1105 - 1) * 1105 < p ∧ p < 1105 * 1105 :=
  ⟨1219931, (lucas_prime 1219931 2 [2, 5, 121993] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ p : ℕ, p.Prime ∧ (1106 - 1) * 1106 < p ∧ p < 1106 * 1106 :=
  ⟨1222157, (lucas_prime 1222157 2 [2, 2, 13, 19, 1237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ p : ℕ, p.Prime ∧ (1107 - 1) * 1107 < p ∧ p < 1107 * 1107 :=
  ⟨1224347, (lucas_prime 1224347 2 [2, 612173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ p : ℕ, p.Prime ∧ (1108 - 1) * 1108 < p ∧ p < 1108 * 1108 :=
  ⟨1226557, (lucas_prime 1226557 2 [2, 2, 3, 3, 3, 41, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ p : ℕ, p.Prime ∧ (1109 - 1) * 1109 < p ∧ p < 1109 * 1109 :=
  ⟨1228783, (lucas_prime 1228783 3 [2, 3, 204797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ p : ℕ, p.Prime ∧ (1110 - 1) * 1110 < p ∧ p < 1110 * 1110 :=
  ⟨1230997, (lucas_prime 1230997 2 [2, 2, 3, 13, 13, 607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ p : ℕ, p.Prime ∧ (1111 - 1) * 1111 < p ∧ p < 1111 * 1111 :=
  ⟨1233241, (lucas_prime 1233241 37 [2, 2, 2, 3, 5, 43, 239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ p : ℕ, p.Prime ∧ (1112 - 1) * 1112 < p ∧ p < 1112 * 1112 :=
  ⟨1235447, (lucas_prime 1235447 5 [2, 617723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ p : ℕ, p.Prime ∧ (1113 - 1) * 1113 < p ∧ p < 1113 * 1113 :=
  ⟨1237661, (lucas_prime 1237661 2 [2, 2, 5, 19, 3257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ p : ℕ, p.Prime ∧ (1114 - 1) * 1114 < p ∧ p < 1114 * 1114 :=
  ⟨1239893, (lucas_prime 1239893 2 [2, 2, 401, 773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ p : ℕ, p.Prime ∧ (1115 - 1) * 1115 < p ∧ p < 1115 * 1115 :=
  ⟨1242119, (lucas_prime 1242119 7 [2, 621059] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ p : ℕ, p.Prime ∧ (1116 - 1) * 1116 < p ∧ p < 1116 * 1116 :=
  ⟨1244357, (lucas_prime 1244357 2 [2, 2, 113, 2753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ p : ℕ, p.Prime ∧ (1117 - 1) * 1117 < p ∧ p < 1117 * 1117 :=
  ⟨1246573, (lucas_prime 1246573 5 [2, 2, 3, 3, 31, 1117] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ p : ℕ, p.Prime ∧ (1118 - 1) * 1118 < p ∧ p < 1118 * 1118 :=
  ⟨1248809, (lucas_prime 1248809 3 [2, 2, 2, 11, 23, 617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ p : ℕ, p.Prime ∧ (1119 - 1) * 1119 < p ∧ p < 1119 * 1119 :=
  ⟨1251043, (lucas_prime 1251043 2 [2, 3, 13, 43, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ p : ℕ, p.Prime ∧ (1120 - 1) * 1120 < p ∧ p < 1120 * 1120 :=
  ⟨1253323, (lucas_prime 1253323 2 [2, 3, 3, 7, 7, 7, 7, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ p : ℕ, p.Prime ∧ (1121 - 1) * 1121 < p ∧ p < 1121 * 1121 :=
  ⟨1255549, (lucas_prime 1255549 6 [2, 2, 3, 7, 14947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ p : ℕ, p.Prime ∧ (1122 - 1) * 1122 < p ∧ p < 1122 * 1122 :=
  ⟨1257787, (lucas_prime 1257787 3 [2, 3, 3, 69877] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ p : ℕ, p.Prime ∧ (1123 - 1) * 1123 < p ∧ p < 1123 * 1123 :=
  ⟨1260011, (lucas_prime 1260011 2 [2, 5, 126001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ p : ℕ, p.Prime ∧ (1124 - 1) * 1124 < p ∧ p < 1124 * 1124 :=
  ⟨1262269, (lucas_prime 1262269 6 [2, 2, 3, 3, 7, 5009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ p : ℕ, p.Prime ∧ (1125 - 1) * 1125 < p ∧ p < 1125 * 1125 :=
  ⟨1264537, (lucas_prime 1264537 5 [2, 2, 2, 3, 3, 7, 13, 193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ p : ℕ, p.Prime ∧ (1126 - 1) * 1126 < p ∧ p < 1126 * 1126 :=
  ⟨1266751, (lucas_prime 1266751 12 [2, 3, 3, 5, 5, 5, 563] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ p : ℕ, p.Prime ∧ (1127 - 1) * 1127 < p ∧ p < 1127 * 1127 :=
  ⟨1269007, (lucas_prime 1269007 3 [2, 3, 211501] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ p : ℕ, p.Prime ∧ (1128 - 1) * 1128 < p ∧ p < 1128 * 1128 :=
  ⟨1271293, (lucas_prime 1271293 2 [2, 2, 3, 11, 9631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ p : ℕ, p.Prime ∧ (1129 - 1) * 1129 < p ∧ p < 1129 * 1129 :=
  ⟨1273541, (lucas_prime 1273541 2 [2, 2, 5, 37, 1721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ p : ℕ, p.Prime ∧ (1130 - 1) * 1130 < p ∧ p < 1130 * 1130 :=
  ⟨1275779, (lucas_prime 1275779 2 [2, 7, 91127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_981_1005 (m : ℕ) (hlo : 981 ≤ m) (hhi : m ≤ 1005) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
private theorem block_1006_1030 (m : ℕ) (hlo : 1006 ≤ m) (hhi : m ≤ 1030) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
private theorem block_1031_1055 (m : ℕ) (hlo : 1031 ≤ m) (hhi : m ≤ 1055) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
private theorem block_1056_1080 (m : ℕ) (hlo : 1056 ≤ m) (hhi : m ≤ 1080) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
private theorem block_1081_1105 (m : ℕ) (hlo : 1081 ≤ m) (hhi : m ≤ 1105) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
private theorem block_1106_1130 (m : ℕ) (hlo : 1106 ≤ m) (hhi : m ≤ 1130) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130

private theorem of_range (m : ℕ) (hlo : 981 ≤ m) (hN : m ≤ 1130) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  rcases Nat.lt_or_ge m 1006 with h1006 | h1006
  · exact block_981_1005 m hlo (Nat.lt_succ_iff.mp h1006)
  rcases Nat.lt_or_ge m 1031 with h1031 | h1031
  · exact block_1006_1030 m h1006 (Nat.lt_succ_iff.mp h1031)
  rcases Nat.lt_or_ge m 1056 with h1056 | h1056
  · exact block_1031_1055 m h1031 (Nat.lt_succ_iff.mp h1056)
  rcases Nat.lt_or_ge m 1081 with h1081 | h1081
  · exact block_1056_1080 m h1056 (Nat.lt_succ_iff.mp h1081)
  rcases Nat.lt_or_ge m 1106 with h1106 | h1106
  · exact block_1081_1105 m h1081 (Nat.lt_succ_iff.mp h1106)
  exact block_1106_1130 m h1106 hN

def H1 : Prop := ∀ m : ℕ, 980 < m → m ≤ 1130 → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

def H2 : Prop := ∀ m : ℕ, 1130 < m → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 981 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 1130
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
