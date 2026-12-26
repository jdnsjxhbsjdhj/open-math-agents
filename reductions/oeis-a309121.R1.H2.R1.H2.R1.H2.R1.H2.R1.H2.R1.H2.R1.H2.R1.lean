import OMAReductions.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a309121.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at j = 1120 (cases in [971, 1120]). -/

namespace OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_971 : ∃ p : ℕ, Nat.Prime p ∧ (971 ^ 2 + 3 * 971 - 2) / 2 ≤ p ∧ p ≤ 971 * (971 + 5) / 2 :=
  ⟨472883, (lucas_prime 472883 2 [2, 101, 2341] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_972 : ∃ p : ℕ, Nat.Prime p ∧ (972 ^ 2 + 3 * 972 - 2) / 2 ≤ p ∧ p ≤ 972 * (972 + 5) / 2 :=
  ⟨473857, (lucas_prime 473857 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_973 : ∃ p : ℕ, Nat.Prime p ∧ (973 ^ 2 + 3 * 973 - 2) / 2 ≤ p ∧ p ≤ 973 * (973 + 5) / 2 :=
  ⟨474839, (lucas_prime 474839 14 [2, 7, 13, 2609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_974 : ∃ p : ℕ, Nat.Prime p ∧ (974 ^ 2 + 3 * 974 - 2) / 2 ≤ p ∧ p ≤ 974 * (974 + 5) / 2 :=
  ⟨475807, (lucas_prime 475807 3 [2, 3, 79301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_975 : ∃ p : ℕ, Nat.Prime p ∧ (975 ^ 2 + 3 * 975 - 2) / 2 ≤ p ∧ p ≤ 975 * (975 + 5) / 2 :=
  ⟨476783, (lucas_prime 476783 5 [2, 17, 37, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_976 : ∃ p : ℕ, Nat.Prime p ∧ (976 ^ 2 + 3 * 976 - 2) / 2 ≤ p ∧ p ≤ 976 * (976 + 5) / 2 :=
  ⟨477767, (lucas_prime 477767 5 [2, 238883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_977 : ∃ p : ℕ, Nat.Prime p ∧ (977 ^ 2 + 3 * 977 - 2) / 2 ≤ p ∧ p ≤ 977 * (977 + 5) / 2 :=
  ⟨478729, (lucas_prime 478729 23 [2, 2, 2, 3, 3, 61, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_978 : ∃ p : ℕ, Nat.Prime p ∧ (978 ^ 2 + 3 * 978 - 2) / 2 ≤ p ∧ p ≤ 978 * (978 + 5) / 2 :=
  ⟨479749, (lucas_prime 479749 2 [2, 2, 3, 39979] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_979 : ∃ p : ℕ, Nat.Prime p ∧ (979 ^ 2 + 3 * 979 - 2) / 2 ≤ p ∧ p ≤ 979 * (979 + 5) / 2 :=
  ⟨480707, (lucas_prime 480707 2 [2, 240353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_980 : ∃ p : ℕ, Nat.Prime p ∧ (980 ^ 2 + 3 * 980 - 2) / 2 ≤ p ∧ p ≤ 980 * (980 + 5) / 2 :=
  ⟨481673, (lucas_prime 481673 3 [2, 2, 2, 60209] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_981 : ∃ p : ℕ, Nat.Prime p ∧ (981 ^ 2 + 3 * 981 - 2) / 2 ≤ p ∧ p ≤ 981 * (981 + 5) / 2 :=
  ⟨482659, (lucas_prime 482659 2 [2, 3, 11, 71, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_982 : ∃ p : ℕ, Nat.Prime p ∧ (982 ^ 2 + 3 * 982 - 2) / 2 ≤ p ∧ p ≤ 982 * (982 + 5) / 2 :=
  ⟨483643, (lucas_prime 483643 2 [2, 3, 3, 97, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_983 : ∃ p : ℕ, Nat.Prime p ∧ (983 ^ 2 + 3 * 983 - 2) / 2 ≤ p ∧ p ≤ 983 * (983 + 5) / 2 :=
  ⟨484621, (lucas_prime 484621 6 [2, 2, 3, 5, 41, 197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_984 : ∃ p : ℕ, Nat.Prime p ∧ (984 ^ 2 + 3 * 984 - 2) / 2 ≤ p ∧ p ≤ 984 * (984 + 5) / 2 :=
  ⟨485603, (lucas_prime 485603 2 [2, 13, 19, 983] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_985 : ∃ p : ℕ, Nat.Prime p ∧ (985 ^ 2 + 3 * 985 - 2) / 2 ≤ p ∧ p ≤ 985 * (985 + 5) / 2 :=
  ⟨486589, (lucas_prime 486589 2 [2, 2, 3, 23, 41, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_986 : ∃ p : ℕ, Nat.Prime p ∧ (986 ^ 2 + 3 * 986 - 2) / 2 ≤ p ∧ p ≤ 986 * (986 + 5) / 2 :=
  ⟨487589, (lucas_prime 487589 2 [2, 2, 79, 1543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_987 : ∃ p : ℕ, Nat.Prime p ∧ (987 ^ 2 + 3 * 987 - 2) / 2 ≤ p ∧ p ≤ 987 * (987 + 5) / 2 :=
  ⟨488567, (lucas_prime 488567 5 [2, 13, 19, 23, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_988 : ∃ p : ℕ, Nat.Prime p ∧ (988 ^ 2 + 3 * 988 - 2) / 2 ≤ p ∧ p ≤ 988 * (988 + 5) / 2 :=
  ⟨489553, (lucas_prime 489553 5 [2, 2, 2, 2, 3, 7, 31, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_989 : ∃ p : ℕ, Nat.Prime p ∧ (989 ^ 2 + 3 * 989 - 2) / 2 ≤ p ∧ p ≤ 989 * (989 + 5) / 2 :=
  ⟨490543, (lucas_prime 490543 3 [2, 3, 13, 19, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_990 : ∃ p : ℕ, Nat.Prime p ∧ (990 ^ 2 + 3 * 990 - 2) / 2 ≤ p ∧ p ≤ 990 * (990 + 5) / 2 :=
  ⟨491537, (lucas_prime 491537 3 [2, 2, 2, 2, 31, 991] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_991 : ∃ p : ℕ, Nat.Prime p ∧ (991 ^ 2 + 3 * 991 - 2) / 2 ≤ p ∧ p ≤ 991 * (991 + 5) / 2 :=
  ⟨492551, (lucas_prime 492551 11 [2, 5, 5, 9851] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_992 : ∃ p : ℕ, Nat.Prime p ∧ (992 ^ 2 + 3 * 992 - 2) / 2 ≤ p ∧ p ≤ 992 * (992 + 5) / 2 :=
  ⟨493523, (lucas_prime 493523 5 [2, 29, 67, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_993 : ∃ p : ℕ, Nat.Prime p ∧ (993 ^ 2 + 3 * 993 - 2) / 2 ≤ p ∧ p ≤ 993 * (993 + 5) / 2 :=
  ⟨494519, (lucas_prime 494519 7 [2, 247259] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_994 : ∃ p : ℕ, Nat.Prime p ∧ (994 ^ 2 + 3 * 994 - 2) / 2 ≤ p ∧ p ≤ 994 * (994 + 5) / 2 :=
  ⟨495511, (lucas_prime 495511 3 [2, 3, 5, 83, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_995 : ∃ p : ℕ, Nat.Prime p ∧ (995 ^ 2 + 3 * 995 - 2) / 2 ≤ p ∧ p ≤ 995 * (995 + 5) / 2 :=
  ⟨496511, (lucas_prime 496511 7 [2, 5, 7, 41, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_996 : ∃ p : ℕ, Nat.Prime p ∧ (996 ^ 2 + 3 * 996 - 2) / 2 ≤ p ∧ p ≤ 996 * (996 + 5) / 2 :=
  ⟨497501, (lucas_prime 497501 2 [2, 2, 5, 5, 5, 5, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_997 : ∃ p : ℕ, Nat.Prime p ∧ (997 ^ 2 + 3 * 997 - 2) / 2 ≤ p ∧ p ≤ 997 * (997 + 5) / 2 :=
  ⟨498521, (lucas_prime 498521 3 [2, 2, 2, 5, 11, 11, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_998 : ∃ p : ℕ, Nat.Prime p ∧ (998 ^ 2 + 3 * 998 - 2) / 2 ≤ p ∧ p ≤ 998 * (998 + 5) / 2 :=
  ⟨499507, (lucas_prime 499507 3 [2, 3, 7, 7, 1699] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_999 : ∃ p : ℕ, Nat.Prime p ∧ (999 ^ 2 + 3 * 999 - 2) / 2 ≤ p ∧ p ≤ 999 * (999 + 5) / 2 :=
  ⟨500501, (lucas_prime 500501 14 [2, 2, 5, 5, 5, 7, 11, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ p : ℕ, Nat.Prime p ∧ (1000 ^ 2 + 3 * 1000 - 2) / 2 ≤ p ∧ p ≤ 1000 * (1000 + 5) / 2 :=
  ⟨501503, (lucas_prime 501503 5 [2, 250751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1001 : ∃ p : ℕ, Nat.Prime p ∧ (1001 ^ 2 + 3 * 1001 - 2) / 2 ≤ p ∧ p ≤ 1001 * (1001 + 5) / 2 :=
  ⟨502501, (lucas_prime 502501 6 [2, 2, 3, 5, 5, 5, 5, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ p : ℕ, Nat.Prime p ∧ (1002 ^ 2 + 3 * 1002 - 2) / 2 ≤ p ∧ p ≤ 1002 * (1002 + 5) / 2 :=
  ⟨503543, (lucas_prime 503543 5 [2, 13, 107, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ p : ℕ, Nat.Prime p ∧ (1003 ^ 2 + 3 * 1003 - 2) / 2 ≤ p ∧ p ≤ 1003 * (1003 + 5) / 2 :=
  ⟨504521, (lucas_prime 504521 6 [2, 2, 2, 5, 12613] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ p : ℕ, Nat.Prime p ∧ (1004 ^ 2 + 3 * 1004 - 2) / 2 ≤ p ∧ p ≤ 1004 * (1004 + 5) / 2 :=
  ⟨505513, (lucas_prime 505513 10 [2, 2, 2, 3, 3, 7, 17, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ p : ℕ, Nat.Prime p ∧ (1005 ^ 2 + 3 * 1005 - 2) / 2 ≤ p ∧ p ≤ 1005 * (1005 + 5) / 2 :=
  ⟨506531, (lucas_prime 506531 2 [2, 5, 37, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ p : ℕ, Nat.Prime p ∧ (1006 ^ 2 + 3 * 1006 - 2) / 2 ≤ p ∧ p ≤ 1006 * (1006 + 5) / 2 :=
  ⟨507557, (lucas_prime 507557 2 [2, 2, 7, 18127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ p : ℕ, Nat.Prime p ∧ (1007 ^ 2 + 3 * 1007 - 2) / 2 ≤ p ∧ p ≤ 1007 * (1007 + 5) / 2 :=
  ⟨508549, (lucas_prime 508549 2 [2, 2, 3, 42379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ p : ℕ, Nat.Prime p ∧ (1008 ^ 2 + 3 * 1008 - 2) / 2 ≤ p ∧ p ≤ 1008 * (1008 + 5) / 2 :=
  ⟨509543, (lucas_prime 509543 5 [2, 11, 19, 23, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ p : ℕ, Nat.Prime p ∧ (1009 ^ 2 + 3 * 1009 - 2) / 2 ≤ p ∧ p ≤ 1009 * (1009 + 5) / 2 :=
  ⟨510553, (lucas_prime 510553 5 [2, 2, 2, 3, 3, 7, 1013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ p : ℕ, Nat.Prime p ∧ (1010 ^ 2 + 3 * 1010 - 2) / 2 ≤ p ∧ p ≤ 1010 * (1010 + 5) / 2 :=
  ⟨511573, (lucas_prime 511573 2 [2, 2, 3, 89, 479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ p : ℕ, Nat.Prime p ∧ (1011 ^ 2 + 3 * 1011 - 2) / 2 ≤ p ∧ p ≤ 1011 * (1011 + 5) / 2 :=
  ⟨512579, (lucas_prime 512579 2 [2, 11, 23, 1013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ p : ℕ, Nat.Prime p ∧ (1012 ^ 2 + 3 * 1012 - 2) / 2 ≤ p ∧ p ≤ 1012 * (1012 + 5) / 2 :=
  ⟨513593, (lucas_prime 513593 3 [2, 2, 2, 43, 1493] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ p : ℕ, Nat.Prime p ∧ (1013 ^ 2 + 3 * 1013 - 2) / 2 ≤ p ∧ p ≤ 1013 * (1013 + 5) / 2 :=
  ⟨514621, (lucas_prime 514621 2 [2, 2, 3, 3, 3, 5, 953] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ p : ℕ, Nat.Prime p ∧ (1014 ^ 2 + 3 * 1014 - 2) / 2 ≤ p ∧ p ≤ 1014 * (1014 + 5) / 2 :=
  ⟨515621, (lucas_prime 515621 2 [2, 2, 5, 7, 29, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ p : ℕ, Nat.Prime p ∧ (1015 ^ 2 + 3 * 1015 - 2) / 2 ≤ p ∧ p ≤ 1015 * (1015 + 5) / 2 :=
  ⟨516643, (lucas_prime 516643 2 [2, 3, 7, 12301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ p : ℕ, Nat.Prime p ∧ (1016 ^ 2 + 3 * 1016 - 2) / 2 ≤ p ∧ p ≤ 1016 * (1016 + 5) / 2 :=
  ⟨517711, (lucas_prime 517711 15 [2, 3, 5, 17257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ p : ℕ, Nat.Prime p ∧ (1017 ^ 2 + 3 * 1017 - 2) / 2 ≤ p ∧ p ≤ 1017 * (1017 + 5) / 2 :=
  ⟨518689, (lucas_prime 518689 7 [2, 2, 2, 2, 2, 3, 3, 1801] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ p : ℕ, Nat.Prime p ∧ (1018 ^ 2 + 3 * 1018 - 2) / 2 ≤ p ∧ p ≤ 1018 * (1018 + 5) / 2 :=
  ⟨519691, (lucas_prime 519691 3 [2, 3, 5, 17, 1019] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ p : ℕ, Nat.Prime p ∧ (1019 ^ 2 + 3 * 1019 - 2) / 2 ≤ p ∧ p ≤ 1019 * (1019 + 5) / 2 :=
  ⟨520717, (lucas_prime 520717 2 [2, 2, 3, 7, 6199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ p : ℕ, Nat.Prime p ∧ (1020 ^ 2 + 3 * 1020 - 2) / 2 ≤ p ∧ p ≤ 1020 * (1020 + 5) / 2 :=
  ⟨521743, (lucas_prime 521743 3 [2, 3, 13, 6689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ p : ℕ, Nat.Prime p ∧ (1021 ^ 2 + 3 * 1021 - 2) / 2 ≤ p ∧ p ≤ 1021 * (1021 + 5) / 2 :=
  ⟨522757, (lucas_prime 522757 2 [2, 2, 3, 3, 13, 1117] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ p : ℕ, Nat.Prime p ∧ (1022 ^ 2 + 3 * 1022 - 2) / 2 ≤ p ∧ p ≤ 1022 * (1022 + 5) / 2 :=
  ⟨523777, (lucas_prime 523777 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ p : ℕ, Nat.Prime p ∧ (1023 ^ 2 + 3 * 1023 - 2) / 2 ≤ p ∧ p ≤ 1023 * (1023 + 5) / 2 :=
  ⟨524801, (lucas_prime 524801 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ p : ℕ, Nat.Prime p ∧ (1024 ^ 2 + 3 * 1024 - 2) / 2 ≤ p ∧ p ≤ 1024 * (1024 + 5) / 2 :=
  ⟨525839, (lucas_prime 525839 13 [2, 163, 1613] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ p : ℕ, Nat.Prime p ∧ (1025 ^ 2 + 3 * 1025 - 2) / 2 ≤ p ∧ p ≤ 1025 * (1025 + 5) / 2 :=
  ⟨526853, (lucas_prime 526853 2 [2, 2, 131713] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ p : ℕ, Nat.Prime p ∧ (1026 ^ 2 + 3 * 1026 - 2) / 2 ≤ p ∧ p ≤ 1026 * (1026 + 5) / 2 :=
  ⟨527881, (lucas_prime 527881 11 [2, 2, 2, 3, 5, 53, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ p : ℕ, Nat.Prime p ∧ (1027 ^ 2 + 3 * 1027 - 2) / 2 ≤ p ∧ p ≤ 1027 * (1027 + 5) / 2 :=
  ⟨528911, (lucas_prime 528911 13 [2, 5, 227, 233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ p : ℕ, Nat.Prime p ∧ (1028 ^ 2 + 3 * 1028 - 2) / 2 ≤ p ∧ p ≤ 1028 * (1028 + 5) / 2 :=
  ⟨529933, (lucas_prime 529933 2 [2, 2, 3, 13, 43, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ p : ℕ, Nat.Prime p ∧ (1029 ^ 2 + 3 * 1029 - 2) / 2 ≤ p ∧ p ≤ 1029 * (1029 + 5) / 2 :=
  ⟨530969, (lucas_prime 530969 3 [2, 2, 2, 31, 2141] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ p : ℕ, Nat.Prime p ∧ (1030 ^ 2 + 3 * 1030 - 2) / 2 ≤ p ∧ p ≤ 1030 * (1030 + 5) / 2 :=
  ⟨531997, (lucas_prime 531997 2 [2, 2, 3, 43, 1031] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ p : ℕ, Nat.Prime p ∧ (1031 ^ 2 + 3 * 1031 - 2) / 2 ≤ p ∧ p ≤ 1031 * (1031 + 5) / 2 :=
  ⟨533033, (lucas_prime 533033 3 [2, 2, 2, 66629] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ p : ℕ, Nat.Prime p ∧ (1032 ^ 2 + 3 * 1032 - 2) / 2 ≤ p ∧ p ≤ 1032 * (1032 + 5) / 2 :=
  ⟨534059, (lucas_prime 534059 2 [2, 7, 37, 1031] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ p : ℕ, Nat.Prime p ∧ (1033 ^ 2 + 3 * 1033 - 2) / 2 ≤ p ∧ p ≤ 1033 * (1033 + 5) / 2 :=
  ⟨535099, (lucas_prime 535099 3 [2, 3, 101, 883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ p : ℕ, Nat.Prime p ∧ (1034 ^ 2 + 3 * 1034 - 2) / 2 ≤ p ∧ p ≤ 1034 * (1034 + 5) / 2 :=
  ⟨536141, (lucas_prime 536141 3 [2, 2, 5, 11, 2437] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ p : ℕ, Nat.Prime p ∧ (1035 ^ 2 + 3 * 1035 - 2) / 2 ≤ p ∧ p ≤ 1035 * (1035 + 5) / 2 :=
  ⟨537169, (lucas_prime 537169 7 [2, 2, 2, 2, 3, 19, 19, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ p : ℕ, Nat.Prime p ∧ (1036 ^ 2 + 3 * 1036 - 2) / 2 ≤ p ∧ p ≤ 1036 * (1036 + 5) / 2 :=
  ⟨538201, (lucas_prime 538201 7 [2, 2, 2, 3, 3, 5, 5, 13, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ p : ℕ, Nat.Prime p ∧ (1037 ^ 2 + 3 * 1037 - 2) / 2 ≤ p ∧ p ≤ 1037 * (1037 + 5) / 2 :=
  ⟨539261, (lucas_prime 539261 2 [2, 2, 5, 59, 457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ p : ℕ, Nat.Prime p ∧ (1038 ^ 2 + 3 * 1038 - 2) / 2 ≤ p ∧ p ≤ 1038 * (1038 + 5) / 2 :=
  ⟨540283, (lucas_prime 540283 2 [2, 3, 53, 1699] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ p : ℕ, Nat.Prime p ∧ (1039 ^ 2 + 3 * 1039 - 2) / 2 ≤ p ∧ p ≤ 1039 * (1039 + 5) / 2 :=
  ⟨541339, (lucas_prime 541339 7 [2, 3, 7, 12889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ p : ℕ, Nat.Prime p ∧ (1040 ^ 2 + 3 * 1040 - 2) / 2 ≤ p ∧ p ≤ 1040 * (1040 + 5) / 2 :=
  ⟨542371, (lucas_prime 542371 3 [2, 3, 5, 101, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ p : ℕ, Nat.Prime p ∧ (1041 ^ 2 + 3 * 1041 - 2) / 2 ≤ p ∧ p ≤ 1041 * (1041 + 5) / 2 :=
  ⟨543407, (lucas_prime 543407 5 [2, 271703] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ p : ℕ, Nat.Prime p ∧ (1042 ^ 2 + 3 * 1042 - 2) / 2 ≤ p ∧ p ≤ 1042 * (1042 + 5) / 2 :=
  ⟨544451, (lucas_prime 544451 2 [2, 5, 5, 10889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ p : ℕ, Nat.Prime p ∧ (1043 ^ 2 + 3 * 1043 - 2) / 2 ≤ p ∧ p ≤ 1043 * (1043 + 5) / 2 :=
  ⟨545497, (lucas_prime 545497 11 [2, 2, 2, 3, 7, 17, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ p : ℕ, Nat.Prime p ∧ (1044 ^ 2 + 3 * 1044 - 2) / 2 ≤ p ∧ p ≤ 1044 * (1044 + 5) / 2 :=
  ⟨546547, (lucas_prime 546547 2 [2, 3, 7, 7, 11, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ p : ℕ, Nat.Prime p ∧ (1045 ^ 2 + 3 * 1045 - 2) / 2 ≤ p ∧ p ≤ 1045 * (1045 + 5) / 2 :=
  ⟨547583, (lucas_prime 547583 5 [2, 7, 39113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ p : ℕ, Nat.Prime p ∧ (1046 ^ 2 + 3 * 1046 - 2) / 2 ≤ p ∧ p ≤ 1046 * (1046 + 5) / 2 :=
  ⟨548629, (lucas_prime 548629 2 [2, 2, 3, 131, 349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ p : ℕ, Nat.Prime p ∧ (1047 ^ 2 + 3 * 1047 - 2) / 2 ≤ p ∧ p ≤ 1047 * (1047 + 5) / 2 :=
  ⟨549683, (lucas_prime 549683 2 [2, 7, 7, 71, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ p : ℕ, Nat.Prime p ∧ (1048 ^ 2 + 3 * 1048 - 2) / 2 ≤ p ∧ p ≤ 1048 * (1048 + 5) / 2 :=
  ⟨550733, (lucas_prime 550733 2 [2, 2, 7, 13, 17, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ p : ℕ, Nat.Prime p ∧ (1049 ^ 2 + 3 * 1049 - 2) / 2 ≤ p ∧ p ≤ 1049 * (1049 + 5) / 2 :=
  ⟨551773, (lucas_prime 551773 2 [2, 2, 3, 3, 3, 3, 13, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ p : ℕ, Nat.Prime p ∧ (1050 ^ 2 + 3 * 1050 - 2) / 2 ≤ p ∧ p ≤ 1050 * (1050 + 5) / 2 :=
  ⟨552833, (lucas_prime 552833 3 [2, 2, 2, 2, 2, 2, 2, 7, 617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ p : ℕ, Nat.Prime p ∧ (1051 ^ 2 + 3 * 1051 - 2) / 2 ≤ p ∧ p ≤ 1051 * (1051 + 5) / 2 :=
  ⟨553897, (lucas_prime 553897 15 [2, 2, 2, 3, 3, 7, 7, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ p : ℕ, Nat.Prime p ∧ (1052 ^ 2 + 3 * 1052 - 2) / 2 ≤ p ∧ p ≤ 1052 * (1052 + 5) / 2 :=
  ⟨554951, (lucas_prime 554951 11 [2, 5, 5, 11, 1009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ p : ℕ, Nat.Prime p ∧ (1053 ^ 2 + 3 * 1053 - 2) / 2 ≤ p ∧ p ≤ 1053 * (1053 + 5) / 2 :=
  ⟨556007, (lucas_prime 556007 7 [2, 11, 127, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ p : ℕ, Nat.Prime p ∧ (1054 ^ 2 + 3 * 1054 - 2) / 2 ≤ p ∧ p ≤ 1054 * (1054 + 5) / 2 :=
  ⟨557041, (lucas_prime 557041 37 [2, 2, 2, 2, 3, 5, 11, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ p : ℕ, Nat.Prime p ∧ (1055 ^ 2 + 3 * 1055 - 2) / 2 ≤ p ∧ p ≤ 1055 * (1055 + 5) / 2 :=
  ⟨558109, (lucas_prime 558109 2 [2, 2, 3, 3, 37, 419] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ p : ℕ, Nat.Prime p ∧ (1056 ^ 2 + 3 * 1056 - 2) / 2 ≤ p ∧ p ≤ 1056 * (1056 + 5) / 2 :=
  ⟨559157, (lucas_prime 559157 2 [2, 2, 13, 10753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ p : ℕ, Nat.Prime p ∧ (1057 ^ 2 + 3 * 1057 - 2) / 2 ≤ p ∧ p ≤ 1057 * (1057 + 5) / 2 :=
  ⟨560213, (lucas_prime 560213 2 [2, 2, 140053] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ p : ℕ, Nat.Prime p ∧ (1058 ^ 2 + 3 * 1058 - 2) / 2 ≤ p ∧ p ≤ 1058 * (1058 + 5) / 2 :=
  ⟨561277, (lucas_prime 561277 5 [2, 2, 3, 3, 3, 5197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ p : ℕ, Nat.Prime p ∧ (1059 ^ 2 + 3 * 1059 - 2) / 2 ≤ p ∧ p ≤ 1059 * (1059 + 5) / 2 :=
  ⟨562333, (lucas_prime 562333 5 [2, 2, 3, 46861] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ p : ℕ, Nat.Prime p ∧ (1060 ^ 2 + 3 * 1060 - 2) / 2 ≤ p ∧ p ≤ 1060 * (1060 + 5) / 2 :=
  ⟨563401, (lucas_prime 563401 7 [2, 2, 2, 3, 3, 5, 5, 313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ p : ℕ, Nat.Prime p ∧ (1061 ^ 2 + 3 * 1061 - 2) / 2 ≤ p ∧ p ≤ 1061 * (1061 + 5) / 2 :=
  ⟨564457, (lucas_prime 564457 5 [2, 2, 2, 3, 29, 811] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ p : ℕ, Nat.Prime p ∧ (1062 ^ 2 + 3 * 1062 - 2) / 2 ≤ p ∧ p ≤ 1062 * (1062 + 5) / 2 :=
  ⟨565517, (lucas_prime 565517 2 [2, 2, 7, 19, 1063] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ p : ℕ, Nat.Prime p ∧ (1063 ^ 2 + 3 * 1063 - 2) / 2 ≤ p ∧ p ≤ 1063 * (1063 + 5) / 2 :=
  ⟨566617, (lucas_prime 566617 5 [2, 2, 2, 3, 23609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ p : ℕ, Nat.Prime p ∧ (1064 ^ 2 + 3 * 1064 - 2) / 2 ≤ p ∧ p ≤ 1064 * (1064 + 5) / 2 :=
  ⟨567649, (lucas_prime 567649 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ p : ℕ, Nat.Prime p ∧ (1065 ^ 2 + 3 * 1065 - 2) / 2 ≤ p ∧ p ≤ 1065 * (1065 + 5) / 2 :=
  ⟨568709, (lucas_prime 568709 2 [2, 2, 7, 19, 1069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ p : ℕ, Nat.Prime p ∧ (1066 ^ 2 + 3 * 1066 - 2) / 2 ≤ p ∧ p ≤ 1066 * (1066 + 5) / 2 :=
  ⟨569797, (lucas_prime 569797 2 [2, 2, 3, 103, 461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ p : ℕ, Nat.Prime p ∧ (1067 ^ 2 + 3 * 1067 - 2) / 2 ≤ p ∧ p ≤ 1067 * (1067 + 5) / 2 :=
  ⟨570851, (lucas_prime 570851 6 [2, 5, 5, 7, 7, 233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ p : ℕ, Nat.Prime p ∧ (1068 ^ 2 + 3 * 1068 - 2) / 2 ≤ p ∧ p ≤ 1068 * (1068 + 5) / 2 :=
  ⟨571933, (lucas_prime 571933 2 [2, 2, 3, 3, 15887] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ p : ℕ, Nat.Prime p ∧ (1069 ^ 2 + 3 * 1069 - 2) / 2 ≤ p ∧ p ≤ 1069 * (1069 + 5) / 2 :=
  ⟨572993, (lucas_prime 572993 3 [2, 2, 2, 2, 2, 2, 7, 1279] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ p : ℕ, Nat.Prime p ∧ (1070 ^ 2 + 3 * 1070 - 2) / 2 ≤ p ∧ p ≤ 1070 * (1070 + 5) / 2 :=
  ⟨574061, (lucas_prime 574061 2 [2, 2, 5, 28703] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ p : ℕ, Nat.Prime p ∧ (1071 ^ 2 + 3 * 1071 - 2) / 2 ≤ p ∧ p ≤ 1071 * (1071 + 5) / 2 :=
  ⟨575129, (lucas_prime 575129 3 [2, 2, 2, 29, 37, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ p : ℕ, Nat.Prime p ∧ (1072 ^ 2 + 3 * 1072 - 2) / 2 ≤ p ∧ p ≤ 1072 * (1072 + 5) / 2 :=
  ⟨576203, (lucas_prime 576203 2 [2, 11, 11, 2381] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ p : ℕ, Nat.Prime p ∧ (1073 ^ 2 + 3 * 1073 - 2) / 2 ≤ p ∧ p ≤ 1073 * (1073 + 5) / 2 :=
  ⟨577279, (lucas_prime 577279 6 [2, 3, 3, 13, 2467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ p : ℕ, Nat.Prime p ∧ (1074 ^ 2 + 3 * 1074 - 2) / 2 ≤ p ∧ p ≤ 1074 * (1074 + 5) / 2 :=
  ⟨578353, (lucas_prime 578353 5 [2, 2, 2, 2, 3, 12049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ p : ℕ, Nat.Prime p ∧ (1075 ^ 2 + 3 * 1075 - 2) / 2 ≤ p ∧ p ≤ 1075 * (1075 + 5) / 2 :=
  ⟨579427, (lucas_prime 579427 2 [2, 3, 269, 359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ p : ℕ, Nat.Prime p ∧ (1076 ^ 2 + 3 * 1076 - 2) / 2 ≤ p ∧ p ≤ 1076 * (1076 + 5) / 2 :=
  ⟨580513, (lucas_prime 580513 10 [2, 2, 2, 2, 2, 3, 6047] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ p : ℕ, Nat.Prime p ∧ (1077 ^ 2 + 3 * 1077 - 2) / 2 ≤ p ∧ p ≤ 1077 * (1077 + 5) / 2 :=
  ⟨581597, (lucas_prime 581597 2 [2, 2, 145399] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ p : ℕ, Nat.Prime p ∧ (1078 ^ 2 + 3 * 1078 - 2) / 2 ≤ p ∧ p ≤ 1078 * (1078 + 5) / 2 :=
  ⟨582677, (lucas_prime 582677 2 [2, 2, 31, 37, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ p : ℕ, Nat.Prime p ∧ (1079 ^ 2 + 3 * 1079 - 2) / 2 ≤ p ∧ p ≤ 1079 * (1079 + 5) / 2 :=
  ⟨583753, (lucas_prime 583753 10 [2, 2, 2, 3, 13, 1871] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ p : ℕ, Nat.Prime p ∧ (1080 ^ 2 + 3 * 1080 - 2) / 2 ≤ p ∧ p ≤ 1080 * (1080 + 5) / 2 :=
  ⟨584849, (lucas_prime 584849 3 [2, 2, 2, 2, 11, 3323] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ p : ℕ, Nat.Prime p ∧ (1081 ^ 2 + 3 * 1081 - 2) / 2 ≤ p ∧ p ≤ 1081 * (1081 + 5) / 2 :=
  ⟨585911, (lucas_prime 585911 14 [2, 5, 13, 4507] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ p : ℕ, Nat.Prime p ∧ (1082 ^ 2 + 3 * 1082 - 2) / 2 ≤ p ∧ p ≤ 1082 * (1082 + 5) / 2 :=
  ⟨587017, (lucas_prime 587017 5 [2, 2, 2, 3, 3, 31, 263] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ p : ℕ, Nat.Prime p ∧ (1083 ^ 2 + 3 * 1083 - 2) / 2 ≤ p ∧ p ≤ 1083 * (1083 + 5) / 2 :=
  ⟨588073, (lucas_prime 588073 5 [2, 2, 2, 3, 107, 229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ p : ℕ, Nat.Prime p ∧ (1084 ^ 2 + 3 * 1084 - 2) / 2 ≤ p ∧ p ≤ 1084 * (1084 + 5) / 2 :=
  ⟨589159, (lucas_prime 589159 3 [2, 3, 3, 71, 461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ p : ℕ, Nat.Prime p ∧ (1085 ^ 2 + 3 * 1085 - 2) / 2 ≤ p ∧ p ≤ 1085 * (1085 + 5) / 2 :=
  ⟨590243, (lucas_prime 590243 2 [2, 421, 701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ p : ℕ, Nat.Prime p ∧ (1086 ^ 2 + 3 * 1086 - 2) / 2 ≤ p ∧ p ≤ 1086 * (1086 + 5) / 2 :=
  ⟨591341, (lucas_prime 591341 2 [2, 2, 5, 29567] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ p : ℕ, Nat.Prime p ∧ (1087 ^ 2 + 3 * 1087 - 2) / 2 ≤ p ∧ p ≤ 1087 * (1087 + 5) / 2 :=
  ⟨592429, (lucas_prime 592429 6 [2, 2, 3, 49369] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ p : ℕ, Nat.Prime p ∧ (1088 ^ 2 + 3 * 1088 - 2) / 2 ≤ p ∧ p ≤ 1088 * (1088 + 5) / 2 :=
  ⟨593507, (lucas_prime 593507 2 [2, 296753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ p : ℕ, Nat.Prime p ∧ (1089 ^ 2 + 3 * 1089 - 2) / 2 ≤ p ∧ p ≤ 1089 * (1089 + 5) / 2 :=
  ⟨594617, (lucas_prime 594617 3 [2, 2, 2, 11, 29, 233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ p : ℕ, Nat.Prime p ∧ (1090 ^ 2 + 3 * 1090 - 2) / 2 ≤ p ∧ p ≤ 1090 * (1090 + 5) / 2 :=
  ⟨595687, (lucas_prime 595687 3 [2, 3, 7, 13, 1091] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ p : ℕ, Nat.Prime p ∧ (1091 ^ 2 + 3 * 1091 - 2) / 2 ≤ p ∧ p ≤ 1091 * (1091 + 5) / 2 :=
  ⟨596779, (lucas_prime 596779 2 [2, 3, 7, 13, 1093] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ p : ℕ, Nat.Prime p ∧ (1092 ^ 2 + 3 * 1092 - 2) / 2 ≤ p ∧ p ≤ 1092 * (1092 + 5) / 2 :=
  ⟨597869, (lucas_prime 597869 2 [2, 2, 137, 1091] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ p : ℕ, Nat.Prime p ∧ (1093 ^ 2 + 3 * 1093 - 2) / 2 ≤ p ∧ p ≤ 1093 * (1093 + 5) / 2 :=
  ⟨598963, (lucas_prime 598963 7 [2, 3, 7, 13, 1097] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ p : ℕ, Nat.Prime p ∧ (1094 ^ 2 + 3 * 1094 - 2) / 2 ≤ p ∧ p ≤ 1094 * (1094 + 5) / 2 :=
  ⟨600071, (lucas_prime 600071 17 [2, 5, 23, 2609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ p : ℕ, Nat.Prime p ∧ (1095 ^ 2 + 3 * 1095 - 2) / 2 ≤ p ∧ p ≤ 1095 * (1095 + 5) / 2 :=
  ⟨601187, (lucas_prime 601187 2 [2, 300593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ p : ℕ, Nat.Prime p ∧ (1096 ^ 2 + 3 * 1096 - 2) / 2 ≤ p ∧ p ≤ 1096 * (1096 + 5) / 2 :=
  ⟨602257, (lucas_prime 602257 5 [2, 2, 2, 2, 3, 12547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ p : ℕ, Nat.Prime p ∧ (1097 ^ 2 + 3 * 1097 - 2) / 2 ≤ p ∧ p ≤ 1097 * (1097 + 5) / 2 :=
  ⟨603349, (lucas_prime 603349 2 [2, 2, 3, 137, 367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ p : ℕ, Nat.Prime p ∧ (1098 ^ 2 + 3 * 1098 - 2) / 2 ≤ p ∧ p ≤ 1098 * (1098 + 5) / 2 :=
  ⟨604477, (lucas_prime 604477 2 [2, 2, 3, 3, 3, 29, 193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ p : ℕ, Nat.Prime p ∧ (1099 ^ 2 + 3 * 1099 - 2) / 2 ≤ p ∧ p ≤ 1099 * (1099 + 5) / 2 :=
  ⟨605551, (lucas_prime 605551 3 [2, 3, 5, 5, 11, 367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ p : ℕ, Nat.Prime p ∧ (1100 ^ 2 + 3 * 1100 - 2) / 2 ≤ p ∧ p ≤ 1100 * (1100 + 5) / 2 :=
  ⟨606649, (lucas_prime 606649 22 [2, 2, 2, 3, 7, 23, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ p : ℕ, Nat.Prime p ∧ (1101 ^ 2 + 3 * 1101 - 2) / 2 ≤ p ∧ p ≤ 1101 * (1101 + 5) / 2 :=
  ⟨607769, (lucas_prime 607769 3 [2, 2, 2, 7, 10853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ p : ℕ, Nat.Prime p ∧ (1102 ^ 2 + 3 * 1102 - 2) / 2 ≤ p ∧ p ≤ 1102 * (1102 + 5) / 2 :=
  ⟨608857, (lucas_prime 608857 5 [2, 2, 2, 3, 23, 1103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ p : ℕ, Nat.Prime p ∧ (1103 ^ 2 + 3 * 1103 - 2) / 2 ≤ p ∧ p ≤ 1103 * (1103 + 5) / 2 :=
  ⟨609979, (lucas_prime 609979 3 [2, 3, 101663] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ p : ℕ, Nat.Prime p ∧ (1104 ^ 2 + 3 * 1104 - 2) / 2 ≤ p ∧ p ≤ 1104 * (1104 + 5) / 2 :=
  ⟨611069, (lucas_prime 611069 2 [2, 2, 152767] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ p : ℕ, Nat.Prime p ∧ (1105 ^ 2 + 3 * 1105 - 2) / 2 ≤ p ∧ p ≤ 1105 * (1105 + 5) / 2 :=
  ⟨612169, (lucas_prime 612169 7 [2, 2, 2, 3, 23, 1109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ p : ℕ, Nat.Prime p ∧ (1106 ^ 2 + 3 * 1106 - 2) / 2 ≤ p ∧ p ≤ 1106 * (1106 + 5) / 2 :=
  ⟨613279, (lucas_prime 613279 3 [2, 3, 3, 3, 41, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ p : ℕ, Nat.Prime p ∧ (1107 ^ 2 + 3 * 1107 - 2) / 2 ≤ p ∧ p ≤ 1107 * (1107 + 5) / 2 :=
  ⟨614387, (lucas_prime 614387 2 [2, 277, 1109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ p : ℕ, Nat.Prime p ∧ (1108 ^ 2 + 3 * 1108 - 2) / 2 ≤ p ∧ p ≤ 1108 * (1108 + 5) / 2 :=
  ⟨615493, (lucas_prime 615493 2 [2, 2, 3, 3, 3, 41, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ p : ℕ, Nat.Prime p ∧ (1109 ^ 2 + 3 * 1109 - 2) / 2 ≤ p ∧ p ≤ 1109 * (1109 + 5) / 2 :=
  ⟨616639, (lucas_prime 616639 3 [2, 3, 11, 9343] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ p : ℕ, Nat.Prime p ∧ (1110 ^ 2 + 3 * 1110 - 2) / 2 ≤ p ∧ p ≤ 1110 * (1110 + 5) / 2 :=
  ⟨617717, (lucas_prime 617717 3 [2, 2, 11, 101, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ p : ℕ, Nat.Prime p ∧ (1111 ^ 2 + 3 * 1111 - 2) / 2 ≤ p ∧ p ≤ 1111 * (1111 + 5) / 2 :=
  ⟨618833, (lucas_prime 618833 3 [2, 2, 2, 2, 38677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ p : ℕ, Nat.Prime p ∧ (1112 ^ 2 + 3 * 1112 - 2) / 2 ≤ p ∧ p ≤ 1112 * (1112 + 5) / 2 :=
  ⟨619967, (lucas_prime 619967 5 [2, 239, 1297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ p : ℕ, Nat.Prime p ∧ (1113 ^ 2 + 3 * 1113 - 2) / 2 ≤ p ∧ p ≤ 1113 * (1113 + 5) / 2 :=
  ⟨621059, (lucas_prime 621059 2 [2, 47, 6607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ p : ℕ, Nat.Prime p ∧ (1114 ^ 2 + 3 * 1114 - 2) / 2 ≤ p ∧ p ≤ 1114 * (1114 + 5) / 2 :=
  ⟨622177, (lucas_prime 622177 11 [2, 2, 2, 2, 2, 3, 6481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ p : ℕ, Nat.Prime p ∧ (1115 ^ 2 + 3 * 1115 - 2) / 2 ≤ p ∧ p ≤ 1115 * (1115 + 5) / 2 :=
  ⟨623291, (lucas_prime 623291 2 [2, 5, 157, 397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ p : ℕ, Nat.Prime p ∧ (1116 ^ 2 + 3 * 1116 - 2) / 2 ≤ p ∧ p ≤ 1116 * (1116 + 5) / 2 :=
  ⟨624401, (lucas_prime 624401 3 [2, 2, 2, 2, 5, 5, 7, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ p : ℕ, Nat.Prime p ∧ (1117 ^ 2 + 3 * 1117 - 2) / 2 ≤ p ∧ p ≤ 1117 * (1117 + 5) / 2 :=
  ⟨625529, (lucas_prime 625529 3 [2, 2, 2, 78191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ p : ℕ, Nat.Prime p ∧ (1118 ^ 2 + 3 * 1118 - 2) / 2 ≤ p ∧ p ≤ 1118 * (1118 + 5) / 2 :=
  ⟨626663, (lucas_prime 626663 5 [2, 313331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ p : ℕ, Nat.Prime p ∧ (1119 ^ 2 + 3 * 1119 - 2) / 2 ≤ p ∧ p ≤ 1119 * (1119 + 5) / 2 :=
  ⟨627773, (lucas_prime 627773 2 [2, 2, 156943] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ p : ℕ, Nat.Prime p ∧ (1120 ^ 2 + 3 * 1120 - 2) / 2 ≤ p ∧ p ≤ 1120 * (1120 + 5) / 2 :=
  ⟨628909, (lucas_prime 628909 2 [2, 2, 3, 7, 7487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_971_995 (j : ℕ) (hlo : 971 ≤ j) (hhi : j ≤ 995) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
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
private theorem block_996_1020 (j : ℕ) (hlo : 996 ≤ j) (hhi : j ≤ 1020) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem block_1021_1045 (j : ℕ) (hlo : 1021 ≤ j) (hhi : j ≤ 1045) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem block_1046_1070 (j : ℕ) (hlo : 1046 ≤ j) (hhi : j ≤ 1070) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem block_1071_1095 (j : ℕ) (hlo : 1071 ≤ j) (hhi : j ≤ 1095) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem block_1096_1120 (j : ℕ) (hlo : 1096 ≤ j) (hhi : j ≤ 1120) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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

private theorem of_range (j : ℕ) (hlo : 971 ≤ j) (hN : j ≤ 1120) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  rcases Nat.lt_or_ge j 996 with h996 | h996
  · exact block_971_995 j hlo (Nat.lt_succ_iff.mp h996)
  rcases Nat.lt_or_ge j 1021 with h1021 | h1021
  · exact block_996_1020 j h996 (Nat.lt_succ_iff.mp h1021)
  rcases Nat.lt_or_ge j 1046 with h1046 | h1046
  · exact block_1021_1045 j h1021 (Nat.lt_succ_iff.mp h1046)
  rcases Nat.lt_or_ge j 1071 with h1071 | h1071
  · exact block_1046_1070 j h1046 (Nat.lt_succ_iff.mp h1071)
  rcases Nat.lt_or_ge j 1096 with h1096 | h1096
  · exact block_1071_1095 j h1071 (Nat.lt_succ_iff.mp h1096)
  exact block_1096_1120 j h1096 hN

def H1 : Prop := ∀ j : ℕ, 970 < j → j ≤ 1120 → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

def H2 : Prop := ∀ j : ℕ, 1120 < j → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

theorem H1_holds : H1 := by
  intro j hlo hhi
  have hl : 971 ≤ j := by omega
  exact of_range j hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 1120
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
