import OMAReductions.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a285786.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_901 : ∃ p : ℕ, Nat.Prime p ∧ 901 * (901 + 1) < p ∧ p < (901 + 1) ^ 2 :=
  ⟨812711, (lucas_prime 812711 7 [2, 5, 67, 1213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_902 : ∃ p : ℕ, Nat.Prime p ∧ 902 * (902 + 1) < p ∧ p < (902 + 1) ^ 2 :=
  ⟨814531, (lucas_prime 814531 3 [2, 3, 5, 19, 1429] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_903 : ∃ p : ℕ, Nat.Prime p ∧ 903 * (903 + 1) < p ∧ p < (903 + 1) ^ 2 :=
  ⟨816317, (lucas_prime 816317 2 [2, 2, 19, 23, 467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_904 : ∃ p : ℕ, Nat.Prime p ∧ 904 * (904 + 1) < p ∧ p < (904 + 1) ^ 2 :=
  ⟨818123, (lucas_prime 818123 2 [2, 107, 3823] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_905 : ∃ p : ℕ, Nat.Prime p ∧ 905 * (905 + 1) < p ∧ p < (905 + 1) ^ 2 :=
  ⟨819937, (lucas_prime 819937 5 [2, 2, 2, 2, 2, 3, 3, 3, 13, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_906 : ∃ p : ℕ, Nat.Prime p ∧ 906 * (906 + 1) < p ∧ p < (906 + 1) ^ 2 :=
  ⟨821747, (lucas_prime 821747 2 [2, 17, 24169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_907 : ∃ p : ℕ, Nat.Prime p ∧ 907 * (907 + 1) < p ∧ p < (907 + 1) ^ 2 :=
  ⟨823573, (lucas_prime 823573 2 [2, 2, 3, 3, 22877] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_908 : ∃ p : ℕ, Nat.Prime p ∧ 908 * (908 + 1) < p ∧ p < (908 + 1) ^ 2 :=
  ⟨825389, (lucas_prime 825389 2 [2, 2, 206347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_909 : ∃ p : ℕ, Nat.Prime p ∧ 909 * (909 + 1) < p ∧ p < (909 + 1) ^ 2 :=
  ⟨827213, (lucas_prime 827213 2 [2, 2, 206803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_910 : ∃ p : ℕ, Nat.Prime p ∧ 910 * (910 + 1) < p ∧ p < (910 + 1) ^ 2 :=
  ⟨829013, (lucas_prime 829013 2 [2, 2, 23, 9011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_911 : ∃ p : ℕ, Nat.Prime p ∧ 911 * (911 + 1) < p ∧ p < (911 + 1) ^ 2 :=
  ⟨830833, (lucas_prime 830833 15 [2, 2, 2, 2, 3, 19, 911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_912 : ∃ p : ℕ, Nat.Prime p ∧ 912 * (912 + 1) < p ∧ p < (912 + 1) ^ 2 :=
  ⟨832673, (lucas_prime 832673 3 [2, 2, 2, 2, 2, 26021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_913 : ∃ p : ℕ, Nat.Prime p ∧ 913 * (913 + 1) < p ∧ p < (913 + 1) ^ 2 :=
  ⟨834487, (lucas_prime 834487 3 [2, 3, 23, 6047] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_914 : ∃ p : ℕ, Nat.Prime p ∧ 914 * (914 + 1) < p ∧ p < (914 + 1) ^ 2 :=
  ⟨836317, (lucas_prime 836317 2 [2, 2, 3, 3, 13, 1787] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_915 : ∃ p : ℕ, Nat.Prime p ∧ 915 * (915 + 1) < p ∧ p < (915 + 1) ^ 2 :=
  ⟨838141, (lucas_prime 838141 2 [2, 2, 3, 5, 61, 229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_916 : ∃ p : ℕ, Nat.Prime p ∧ 916 * (916 + 1) < p ∧ p < (916 + 1) ^ 2 :=
  ⟨839981, (lucas_prime 839981 3 [2, 2, 5, 41999] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_917 : ∃ p : ℕ, Nat.Prime p ∧ 917 * (917 + 1) < p ∧ p < (917 + 1) ^ 2 :=
  ⟨841849, (lucas_prime 841849 22 [2, 2, 2, 3, 7, 5011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_918 : ∃ p : ℕ, Nat.Prime p ∧ 918 * (918 + 1) < p ∧ p < (918 + 1) ^ 2 :=
  ⟨843643, (lucas_prime 843643 13 [2, 3, 3, 3, 17, 919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_919 : ∃ p : ℕ, Nat.Prime p ∧ 919 * (919 + 1) < p ∧ p < (919 + 1) ^ 2 :=
  ⟨845489, (lucas_prime 845489 3 [2, 2, 2, 2, 7, 7549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_920 : ∃ p : ℕ, Nat.Prime p ∧ 920 * (920 + 1) < p ∧ p < (920 + 1) ^ 2 :=
  ⟨847321, (lucas_prime 847321 7 [2, 2, 2, 3, 5, 23, 307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_921 : ∃ p : ℕ, Nat.Prime p ∧ 921 * (921 + 1) < p ∧ p < (921 + 1) ^ 2 :=
  ⟨849179, (lucas_prime 849179 2 [2, 11, 11, 11, 11, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_922 : ∃ p : ℕ, Nat.Prime p ∧ 922 * (922 + 1) < p ∧ p < (922 + 1) ^ 2 :=
  ⟨851009, (lucas_prime 851009 3 [2, 2, 2, 2, 2, 2, 13297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_923 : ∃ p : ℕ, Nat.Prime p ∧ 923 * (923 + 1) < p ∧ p < (923 + 1) ^ 2 :=
  ⟨852857, (lucas_prime 852857 3 [2, 2, 2, 17, 6271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_924 : ∃ p : ℕ, Nat.Prime p ∧ 924 * (924 + 1) < p ∧ p < (924 + 1) ^ 2 :=
  ⟨854713, (lucas_prime 854713 5 [2, 2, 2, 3, 3, 3, 3, 1319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_925 : ∃ p : ℕ, Nat.Prime p ∧ 925 * (925 + 1) < p ∧ p < (925 + 1) ^ 2 :=
  ⟨856553, (lucas_prime 856553 3 [2, 2, 2, 107069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_926 : ∃ p : ℕ, Nat.Prime p ∧ 926 * (926 + 1) < p ∧ p < (926 + 1) ^ 2 :=
  ⟨858427, (lucas_prime 858427 5 [2, 3, 173, 827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_927 : ∃ p : ℕ, Nat.Prime p ∧ 927 * (927 + 1) < p ∧ p < (927 + 1) ^ 2 :=
  ⟨860257, (lucas_prime 860257 5 [2, 2, 2, 2, 2, 3, 3, 29, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_928 : ∃ p : ℕ, Nat.Prime p ∧ 928 * (928 + 1) < p ∧ p < (928 + 1) ^ 2 :=
  ⟨862117, (lucas_prime 862117 14 [2, 2, 3, 71843] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_929 : ∃ p : ℕ, Nat.Prime p ∧ 929 * (929 + 1) < p ∧ p < (929 + 1) ^ 2 :=
  ⟨863983, (lucas_prime 863983 3 [2, 3, 3, 7, 6857] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_930 : ∃ p : ℕ, Nat.Prime p ∧ 930 * (930 + 1) < p ∧ p < (930 + 1) ^ 2 :=
  ⟨865847, (lucas_prime 865847 5 [2, 432923] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_931 : ∃ p : ℕ, Nat.Prime p ∧ 931 * (931 + 1) < p ∧ p < (931 + 1) ^ 2 :=
  ⟨867701, (lucas_prime 867701 2 [2, 2, 5, 5, 8677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_932 : ∃ p : ℕ, Nat.Prime p ∧ 932 * (932 + 1) < p ∧ p < (932 + 1) ^ 2 :=
  ⟨869563, (lucas_prime 869563 2 [2, 3, 3, 3, 16103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_933 : ∃ p : ℕ, Nat.Prime p ∧ 933 * (933 + 1) < p ∧ p < (933 + 1) ^ 2 :=
  ⟨871439, (lucas_prime 871439 7 [2, 43, 10133] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_934 : ∃ p : ℕ, Nat.Prime p ∧ 934 * (934 + 1) < p ∧ p < (934 + 1) ^ 2 :=
  ⟨873293, (lucas_prime 873293 2 [2, 2, 7, 31189] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_935 : ∃ p : ℕ, Nat.Prime p ∧ 935 * (935 + 1) < p ∧ p < (935 + 1) ^ 2 :=
  ⟨875183, (lucas_prime 875183 7 [2, 7, 11, 5683] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_936 : ∃ p : ℕ, Nat.Prime p ∧ 936 * (936 + 1) < p ∧ p < (936 + 1) ^ 2 :=
  ⟨877043, (lucas_prime 877043 2 [2, 438521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_937 : ∃ p : ℕ, Nat.Prime p ∧ 937 * (937 + 1) < p ∧ p < (937 + 1) ^ 2 :=
  ⟨878929, (lucas_prime 878929 19 [2, 2, 2, 2, 3, 18311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_938 : ∃ p : ℕ, Nat.Prime p ∧ 938 * (938 + 1) < p ∧ p < (938 + 1) ^ 2 :=
  ⟨880793, (lucas_prime 880793 3 [2, 2, 2, 11, 10009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_939 : ∃ p : ℕ, Nat.Prime p ∧ 939 * (939 + 1) < p ∧ p < (939 + 1) ^ 2 :=
  ⟨882697, (lucas_prime 882697 11 [2, 2, 2, 3, 36779] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_940 : ∃ p : ℕ, Nat.Prime p ∧ 940 * (940 + 1) < p ∧ p < (940 + 1) ^ 2 :=
  ⟨884573, (lucas_prime 884573 2 [2, 2, 13, 17011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_941 : ∃ p : ℕ, Nat.Prime p ∧ 941 * (941 + 1) < p ∧ p < (941 + 1) ^ 2 :=
  ⟨886427, (lucas_prime 886427 2 [2, 19, 23327] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_942 : ∃ p : ℕ, Nat.Prime p ∧ 942 * (942 + 1) < p ∧ p < (942 + 1) ^ 2 :=
  ⟨888313, (lucas_prime 888313 7 [2, 2, 2, 3, 37013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_943 : ∃ p : ℕ, Nat.Prime p ∧ 943 * (943 + 1) < p ∧ p < (943 + 1) ^ 2 :=
  ⟨890221, (lucas_prime 890221 7 [2, 2, 3, 5, 37, 401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_944 : ∃ p : ℕ, Nat.Prime p ∧ 944 * (944 + 1) < p ∧ p < (944 + 1) ^ 2 :=
  ⟨892091, (lucas_prime 892091 2 [2, 5, 89209] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_945 : ∃ p : ℕ, Nat.Prime p ∧ 945 * (945 + 1) < p ∧ p < (945 + 1) ^ 2 :=
  ⟨893989, (lucas_prime 893989 6 [2, 2, 3, 3, 19, 1307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_946 : ∃ p : ℕ, Nat.Prime p ∧ 946 * (946 + 1) < p ∧ p < (946 + 1) ^ 2 :=
  ⟨895879, (lucas_prime 895879 3 [2, 3, 3, 71, 701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_947 : ∃ p : ℕ, Nat.Prime p ∧ 947 * (947 + 1) < p ∧ p < (947 + 1) ^ 2 :=
  ⟨897779, (lucas_prime 897779 2 [2, 7, 7, 9161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_948 : ∃ p : ℕ, Nat.Prime p ∧ 948 * (948 + 1) < p ∧ p < (948 + 1) ^ 2 :=
  ⟨899659, (lucas_prime 899659 2 [2, 3, 3, 151, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_949 : ∃ p : ℕ, Nat.Prime p ∧ 949 * (949 + 1) < p ∧ p < (949 + 1) ^ 2 :=
  ⟨901567, (lucas_prime 901567 5 [2, 3, 3, 50087] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_950 : ∃ p : ℕ, Nat.Prime p ∧ 950 * (950 + 1) < p ∧ p < (950 + 1) ^ 2 :=
  ⟨903451, (lucas_prime 903451 2 [2, 3, 5, 5, 19, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_951 : ∃ p : ℕ, Nat.Prime p ∧ 951 * (951 + 1) < p ∧ p < (951 + 1) ^ 2 :=
  ⟨905381, (lucas_prime 905381 2 [2, 2, 5, 7, 29, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_952 : ∃ p : ℕ, Nat.Prime p ∧ 952 * (952 + 1) < p ∧ p < (952 + 1) ^ 2 :=
  ⟨907259, (lucas_prime 907259 2 [2, 11, 11, 23, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_953 : ∃ p : ℕ, Nat.Prime p ∧ 953 * (953 + 1) < p ∧ p < (953 + 1) ^ 2 :=
  ⟨909173, (lucas_prime 909173 2 [2, 2, 11, 20663] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_954 : ∃ p : ℕ, Nat.Prime p ∧ 954 * (954 + 1) < p ∧ p < (954 + 1) ^ 2 :=
  ⟨911077, (lucas_prime 911077 5 [2, 2, 3, 23, 3301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_955 : ∃ p : ℕ, Nat.Prime p ∧ 955 * (955 + 1) < p ∧ p < (955 + 1) ^ 2 :=
  ⟨912991, (lucas_prime 912991 6 [2, 3, 5, 13, 2341] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_956 : ∃ p : ℕ, Nat.Prime p ∧ 956 * (956 + 1) < p ∧ p < (956 + 1) ^ 2 :=
  ⟨914897, (lucas_prime 914897 3 [2, 2, 2, 2, 211, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_957 : ∃ p : ℕ, Nat.Prime p ∧ 957 * (957 + 1) < p ∧ p < (957 + 1) ^ 2 :=
  ⟨916831, (lucas_prime 916831 6 [2, 3, 3, 5, 61, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_958 : ∃ p : ℕ, Nat.Prime p ∧ 958 * (958 + 1) < p ∧ p < (958 + 1) ^ 2 :=
  ⟨918733, (lucas_prime 918733 2 [2, 2, 3, 76561] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_959 : ∃ p : ℕ, Nat.Prime p ∧ 959 * (959 + 1) < p ∧ p < (959 + 1) ^ 2 :=
  ⟨920641, (lucas_prime 920641 23 [2, 2, 2, 2, 2, 2, 3, 5, 7, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_960 : ∃ p : ℕ, Nat.Prime p ∧ 960 * (960 + 1) < p ∧ p < (960 + 1) ^ 2 :=
  ⟨922561, (lucas_prime 922561 7 [2, 2, 2, 2, 2, 2, 3, 5, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_961 : ∃ p : ℕ, Nat.Prime p ∧ 961 * (961 + 1) < p ∧ p < (961 + 1) ^ 2 :=
  ⟨924493, (lucas_prime 924493 5 [2, 2, 3, 77041] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_962 : ∃ p : ℕ, Nat.Prime p ∧ 962 * (962 + 1) < p ∧ p < (962 + 1) ^ 2 :=
  ⟨926411, (lucas_prime 926411 2 [2, 5, 92641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_963 : ∃ p : ℕ, Nat.Prime p ∧ 963 * (963 + 1) < p ∧ p < (963 + 1) ^ 2 :=
  ⟨928337, (lucas_prime 928337 3 [2, 2, 2, 2, 17, 3413] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_964 : ∃ p : ℕ, Nat.Prime p ∧ 964 * (964 + 1) < p ∧ p < (964 + 1) ^ 2 :=
  ⟨930269, (lucas_prime 930269 2 [2, 2, 232567] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_965 : ∃ p : ℕ, Nat.Prime p ∧ 965 * (965 + 1) < p ∧ p < (965 + 1) ^ 2 :=
  ⟨932203, (lucas_prime 932203 5 [2, 3, 3, 3, 61, 283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_966 : ∃ p : ℕ, Nat.Prime p ∧ 966 * (966 + 1) < p ∧ p < (966 + 1) ^ 2 :=
  ⟨934127, (lucas_prime 934127 5 [2, 467063] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_967 : ∃ p : ℕ, Nat.Prime p ∧ 967 * (967 + 1) < p ∧ p < (967 + 1) ^ 2 :=
  ⟨936097, (lucas_prime 936097 5 [2, 2, 2, 2, 2, 3, 7, 7, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_968 : ∃ p : ℕ, Nat.Prime p ∧ 968 * (968 + 1) < p ∧ p < (968 + 1) ^ 2 :=
  ⟨938017, (lucas_prime 938017 5 [2, 2, 2, 2, 2, 3, 3, 3257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_969 : ∃ p : ℕ, Nat.Prime p ∧ 969 * (969 + 1) < p ∧ p < (969 + 1) ^ 2 :=
  ⟨939931, (lucas_prime 939931 3 [2, 3, 5, 17, 19, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_970 : ∃ p : ℕ, Nat.Prime p ∧ 970 * (970 + 1) < p ∧ p < (970 + 1) ^ 2 :=
  ⟨941879, (lucas_prime 941879 7 [2, 7, 7, 7, 1373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_971 : ∃ p : ℕ, Nat.Prime p ∧ 971 * (971 + 1) < p ∧ p < (971 + 1) ^ 2 :=
  ⟨943819, (lucas_prime 943819 2 [2, 3, 157303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_972 : ∃ p : ℕ, Nat.Prime p ∧ 972 * (972 + 1) < p ∧ p < (972 + 1) ^ 2 :=
  ⟨945767, (lucas_prime 945767 5 [2, 472883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_973 : ∃ p : ℕ, Nat.Prime p ∧ 973 * (973 + 1) < p ∧ p < (973 + 1) ^ 2 :=
  ⟨947707, (lucas_prime 947707 2 [2, 3, 157951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_974 : ∃ p : ℕ, Nat.Prime p ∧ 974 * (974 + 1) < p ∧ p < (974 + 1) ^ 2 :=
  ⟨949651, (lucas_prime 949651 2 [2, 3, 5, 5, 13, 487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_975 : ∃ p : ℕ, Nat.Prime p ∧ 975 * (975 + 1) < p ∧ p < (975 + 1) ^ 2 :=
  ⟨951623, (lucas_prime 951623 5 [2, 7, 101, 673] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_976 : ∃ p : ℕ, Nat.Prime p ∧ 976 * (976 + 1) < p ∧ p < (976 + 1) ^ 2 :=
  ⟨953567, (lucas_prime 953567 5 [2, 476783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_977 : ∃ p : ℕ, Nat.Prime p ∧ 977 * (977 + 1) < p ∧ p < (977 + 1) ^ 2 :=
  ⟨955511, (lucas_prime 955511 7 [2, 5, 19, 47, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_978 : ∃ p : ℕ, Nat.Prime p ∧ 978 * (978 + 1) < p ∧ p < (978 + 1) ^ 2 :=
  ⟨957499, (lucas_prime 957499 2 [2, 3, 53, 3011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_979 : ∃ p : ℕ, Nat.Prime p ∧ 979 * (979 + 1) < p ∧ p < (979 + 1) ^ 2 :=
  ⟨959449, (lucas_prime 959449 11 [2, 2, 2, 3, 7, 5711] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_980 : ∃ p : ℕ, Nat.Prime p ∧ 980 * (980 + 1) < p ∧ p < (980 + 1) ^ 2 :=
  ⟨961393, (lucas_prime 961393 5 [2, 2, 2, 2, 3, 20029] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_981 : ∃ p : ℕ, Nat.Prime p ∧ 981 * (981 + 1) < p ∧ p < (981 + 1) ^ 2 :=
  ⟨963343, (lucas_prime 963343 5 [2, 3, 3, 109, 491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_982 : ∃ p : ℕ, Nat.Prime p ∧ 982 * (982 + 1) < p ∧ p < (982 + 1) ^ 2 :=
  ⟨965317, (lucas_prime 965317 6 [2, 2, 3, 11, 71, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_983 : ∃ p : ℕ, Nat.Prime p ∧ 983 * (983 + 1) < p ∧ p < (983 + 1) ^ 2 :=
  ⟨967289, (lucas_prime 967289 13 [2, 2, 2, 7, 23, 751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_984 : ∃ p : ℕ, Nat.Prime p ∧ 984 * (984 + 1) < p ∧ p < (984 + 1) ^ 2 :=
  ⟨969253, (lucas_prime 969253 2 [2, 2, 3, 37, 37, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_985 : ∃ p : ℕ, Nat.Prime p ∧ 985 * (985 + 1) < p ∧ p < (985 + 1) ^ 2 :=
  ⟨971237, (lucas_prime 971237 2 [2, 2, 7, 34687] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_986 : ∃ p : ℕ, Nat.Prime p ∧ 986 * (986 + 1) < p ∧ p < (986 + 1) ^ 2 :=
  ⟨973187, (lucas_prime 973187 2 [2, 53, 9181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_987 : ∃ p : ℕ, Nat.Prime p ∧ 987 * (987 + 1) < p ∧ p < (987 + 1) ^ 2 :=
  ⟨975157, (lucas_prime 975157 2 [2, 2, 3, 7, 13, 19, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_988 : ∃ p : ℕ, Nat.Prime p ∧ 988 * (988 + 1) < p ∧ p < (988 + 1) ^ 2 :=
  ⟨977147, (lucas_prime 977147 2 [2, 488573] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_989 : ∃ p : ℕ, Nat.Prime p ∧ 989 * (989 + 1) < p ∧ p < (989 + 1) ^ 2 :=
  ⟨979117, (lucas_prime 979117 2 [2, 2, 3, 139, 587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_990 : ∃ p : ℕ, Nat.Prime p ∧ 990 * (990 + 1) < p ∧ p < (990 + 1) ^ 2 :=
  ⟨981091, (lucas_prime 981091 14 [2, 3, 3, 5, 11, 991] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_991 : ∃ p : ℕ, Nat.Prime p ∧ 991 * (991 + 1) < p ∧ p < (991 + 1) ^ 2 :=
  ⟨983083, (lucas_prime 983083 3 [2, 3, 163847] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_992 : ∃ p : ℕ, Nat.Prime p ∧ 992 * (992 + 1) < p ∧ p < (992 + 1) ^ 2 :=
  ⟨985057, (lucas_prime 985057 5 [2, 2, 2, 2, 2, 3, 31, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_993 : ∃ p : ℕ, Nat.Prime p ∧ 993 * (993 + 1) < p ∧ p < (993 + 1) ^ 2 :=
  ⟨987043, (lucas_prime 987043 2 [2, 3, 7, 71, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_994 : ∃ p : ℕ, Nat.Prime p ∧ 994 * (994 + 1) < p ∧ p < (994 + 1) ^ 2 :=
  ⟨989059, (lucas_prime 989059 2 [2, 3, 7, 23549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_995 : ∃ p : ℕ, Nat.Prime p ∧ 995 * (995 + 1) < p ∧ p < (995 + 1) ^ 2 :=
  ⟨991027, (lucas_prime 991027 2 [2, 3, 3, 55057] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_996 : ∃ p : ℕ, Nat.Prime p ∧ 996 * (996 + 1) < p ∧ p < (996 + 1) ^ 2 :=
  ⟨993037, (lucas_prime 993037 5 [2, 2, 3, 11, 7523] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_997 : ∃ p : ℕ, Nat.Prime p ∧ 997 * (997 + 1) < p ∧ p < (997 + 1) ^ 2 :=
  ⟨995009, (lucas_prime 995009 3 [2, 2, 2, 2, 2, 2, 7, 2221] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_998 : ∃ p : ℕ, Nat.Prime p ∧ 998 * (998 + 1) < p ∧ p < (998 + 1) ^ 2 :=
  ⟨997013, (lucas_prime 997013 2 [2, 2, 249253] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_999 : ∃ p : ℕ, Nat.Prime p ∧ 999 * (999 + 1) < p ∧ p < (999 + 1) ^ 2 :=
  ⟨999007, (lucas_prime 999007 3 [2, 3, 31, 41, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ p : ℕ, Nat.Prime p ∧ 1000 * (1000 + 1) < p ∧ p < (1000 + 1) ^ 2 :=
  ⟨1001003, (lucas_prime 1001003 2 [2, 500501] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1001 : ∃ p : ℕ, Nat.Prime p ∧ 1001 * (1001 + 1) < p ∧ p < (1001 + 1) ^ 2 :=
  ⟨1003003, (lucas_prime 1003003 7 [2, 3, 7, 11, 13, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ p : ℕ, Nat.Prime p ∧ 1002 * (1002 + 1) < p ∧ p < (1002 + 1) ^ 2 :=
  ⟨1005007, (lucas_prime 1005007 3 [2, 3, 17, 59, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ p : ℕ, Nat.Prime p ∧ 1003 * (1003 + 1) < p ∧ p < (1003 + 1) ^ 2 :=
  ⟨1007021, (lucas_prime 1007021 12 [2, 2, 5, 7, 7193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ p : ℕ, Nat.Prime p ∧ 1004 * (1004 + 1) < p ∧ p < (1004 + 1) ^ 2 :=
  ⟨1009037, (lucas_prime 1009037 5 [2, 2, 7, 36037] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ p : ℕ, Nat.Prime p ∧ 1005 * (1005 + 1) < p ∧ p < (1005 + 1) ^ 2 :=
  ⟨1011037, (lucas_prime 1011037 2 [2, 2, 3, 13, 6481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ p : ℕ, Nat.Prime p ∧ 1006 * (1006 + 1) < p ∧ p < (1006 + 1) ^ 2 :=
  ⟨1013053, (lucas_prime 1013053 5 [2, 2, 3, 84421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ p : ℕ, Nat.Prime p ∧ 1007 * (1007 + 1) < p ∧ p < (1007 + 1) ^ 2 :=
  ⟨1015057, (lucas_prime 1015057 5 [2, 2, 2, 2, 3, 3, 7, 19, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ p : ℕ, Nat.Prime p ∧ 1008 * (1008 + 1) < p ∧ p < (1008 + 1) ^ 2 :=
  ⟨1017077, (lucas_prime 1017077 2 [2, 2, 17, 14957] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ p : ℕ, Nat.Prime p ∧ 1009 * (1009 + 1) < p ∧ p < (1009 + 1) ^ 2 :=
  ⟨1019093, (lucas_prime 1019093 2 [2, 2, 254773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ p : ℕ, Nat.Prime p ∧ 1010 * (1010 + 1) < p ∧ p < (1010 + 1) ^ 2 :=
  ⟨1021123, (lucas_prime 1021123 2 [2, 3, 3, 17, 47, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ p : ℕ, Nat.Prime p ∧ 1011 * (1011 + 1) < p ∧ p < (1011 + 1) ^ 2 :=
  ⟨1023133, (lucas_prime 1023133 2 [2, 2, 3, 11, 23, 337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ p : ℕ, Nat.Prime p ∧ 1012 * (1012 + 1) < p ∧ p < (1012 + 1) ^ 2 :=
  ⟨1025161, (lucas_prime 1025161 13 [2, 2, 2, 3, 5, 8543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ p : ℕ, Nat.Prime p ∧ 1013 * (1013 + 1) < p ∧ p < (1013 + 1) ^ 2 :=
  ⟨1027189, (lucas_prime 1027189 2 [2, 2, 3, 3, 3, 9511] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ p : ℕ, Nat.Prime p ∧ 1014 * (1014 + 1) < p ∧ p < (1014 + 1) ^ 2 :=
  ⟨1029247, (lucas_prime 1029247 3 [2, 3, 171541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ p : ℕ, Nat.Prime p ∧ 1015 * (1015 + 1) < p ∧ p < (1015 + 1) ^ 2 :=
  ⟨1031267, (lucas_prime 1031267 2 [2, 61, 79, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ p : ℕ, Nat.Prime p ∧ 1016 * (1016 + 1) < p ∧ p < (1016 + 1) ^ 2 :=
  ⟨1033273, (lucas_prime 1033273 10 [2, 2, 2, 3, 3, 113, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ p : ℕ, Nat.Prime p ∧ 1017 * (1017 + 1) < p ∧ p < (1017 + 1) ^ 2 :=
  ⟨1035313, (lucas_prime 1035313 7 [2, 2, 2, 2, 3, 21569] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ p : ℕ, Nat.Prime p ∧ 1018 * (1018 + 1) < p ∧ p < (1018 + 1) ^ 2 :=
  ⟨1037347, (lucas_prime 1037347 2 [2, 3, 23, 7517] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ p : ℕ, Nat.Prime p ∧ 1019 * (1019 + 1) < p ∧ p < (1019 + 1) ^ 2 :=
  ⟨1039387, (lucas_prime 1039387 2 [2, 3, 211, 821] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ p : ℕ, Nat.Prime p ∧ 1020 * (1020 + 1) < p ∧ p < (1020 + 1) ^ 2 :=
  ⟨1041421, (lucas_prime 1041421 11 [2, 2, 3, 5, 17, 1021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ p : ℕ, Nat.Prime p ∧ 1021 * (1021 + 1) < p ∧ p < (1021 + 1) ^ 2 :=
  ⟨1043467, (lucas_prime 1043467 2 [2, 3, 61, 2851] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ p : ℕ, Nat.Prime p ∧ 1022 * (1022 + 1) < p ∧ p < (1022 + 1) ^ 2 :=
  ⟨1045507, (lucas_prime 1045507 5 [2, 3, 7, 11, 31, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ p : ℕ, Nat.Prime p ∧ 1023 * (1023 + 1) < p ∧ p < (1023 + 1) ^ 2 :=
  ⟨1047559, (lucas_prime 1047559 3 [2, 3, 23, 7591] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ p : ℕ, Nat.Prime p ∧ 1024 * (1024 + 1) < p ∧ p < (1024 + 1) ^ 2 :=
  ⟨1049603, (lucas_prime 1049603 2 [2, 524801] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ p : ℕ, Nat.Prime p ∧ 1025 * (1025 + 1) < p ∧ p < (1025 + 1) ^ 2 :=
  ⟨1051663, (lucas_prime 1051663 3 [2, 3, 175277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ p : ℕ, Nat.Prime p ∧ 1026 * (1026 + 1) < p ∧ p < (1026 + 1) ^ 2 :=
  ⟨1053707, (lucas_prime 1053707 2 [2, 526853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ p : ℕ, Nat.Prime p ∧ 1027 * (1027 + 1) < p ∧ p < (1027 + 1) ^ 2 :=
  ⟨1055771, (lucas_prime 1055771 2 [2, 5, 71, 1487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ p : ℕ, Nat.Prime p ∧ 1028 * (1028 + 1) < p ∧ p < (1028 + 1) ^ 2 :=
  ⟨1057831, (lucas_prime 1057831 11 [2, 3, 5, 37, 953] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ p : ℕ, Nat.Prime p ∧ 1029 * (1029 + 1) < p ∧ p < (1029 + 1) ^ 2 :=
  ⟨1059871, (lucas_prime 1059871 3 [2, 3, 5, 7, 7, 7, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ p : ℕ, Nat.Prime p ∧ 1030 * (1030 + 1) < p ∧ p < (1030 + 1) ^ 2 :=
  ⟨1061959, (lucas_prime 1061959 3 [2, 3, 379, 467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ p : ℕ, Nat.Prime p ∧ 1031 * (1031 + 1) < p ∧ p < (1031 + 1) ^ 2 :=
  ⟨1063999, (lucas_prime 1063999 3 [2, 3, 3, 13, 4547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ p : ℕ, Nat.Prime p ∧ 1032 * (1032 + 1) < p ∧ p < (1032 + 1) ^ 2 :=
  ⟨1066063, (lucas_prime 1066063 3 [2, 3, 177677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ p : ℕ, Nat.Prime p ∧ 1033 * (1033 + 1) < p ∧ p < (1033 + 1) ^ 2 :=
  ⟨1068131, (lucas_prime 1068131 2 [2, 5, 7, 15259] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ p : ℕ, Nat.Prime p ∧ 1034 * (1034 + 1) < p ∧ p < (1034 + 1) ^ 2 :=
  ⟨1070197, (lucas_prime 1070197 2 [2, 2, 3, 101, 883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ p : ℕ, Nat.Prime p ∧ 1035 * (1035 + 1) < p ∧ p < (1035 + 1) ^ 2 :=
  ⟨1072301, (lucas_prime 1072301 2 [2, 2, 5, 5, 10723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ p : ℕ, Nat.Prime p ∧ 1036 * (1036 + 1) < p ∧ p < (1036 + 1) ^ 2 :=
  ⟨1074343, (lucas_prime 1074343 5 [2, 3, 179057] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ p : ℕ, Nat.Prime p ∧ 1037 * (1037 + 1) < p ∧ p < (1037 + 1) ^ 2 :=
  ⟨1076417, (lucas_prime 1076417 3 [2, 2, 2, 2, 2, 2, 11, 11, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ p : ℕ, Nat.Prime p ∧ 1038 * (1038 + 1) < p ∧ p < (1038 + 1) ^ 2 :=
  ⟨1078489, (lucas_prime 1078489 7 [2, 2, 2, 3, 3, 3, 4993] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ p : ℕ, Nat.Prime p ∧ 1039 * (1039 + 1) < p ∧ p < (1039 + 1) ^ 2 :=
  ⟨1080589, (lucas_prime 1080589 2 [2, 2, 3, 17, 5297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ p : ℕ, Nat.Prime p ∧ 1040 * (1040 + 1) < p ∧ p < (1040 + 1) ^ 2 :=
  ⟨1082647, (lucas_prime 1082647 3 [2, 3, 3, 3, 3, 41, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ p : ℕ, Nat.Prime p ∧ 1041 * (1041 + 1) < p ∧ p < (1041 + 1) ^ 2 :=
  ⟨1084723, (lucas_prime 1084723 2 [2, 3, 347, 521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ p : ℕ, Nat.Prime p ∧ 1042 * (1042 + 1) < p ∧ p < (1042 + 1) ^ 2 :=
  ⟨1086809, (lucas_prime 1086809 3 [2, 2, 2, 135851] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ p : ℕ, Nat.Prime p ∧ 1043 * (1043 + 1) < p ∧ p < (1043 + 1) ^ 2 :=
  ⟨1088903, (lucas_prime 1088903 5 [2, 544451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ p : ℕ, Nat.Prime p ∧ 1044 * (1044 + 1) < p ∧ p < (1044 + 1) ^ 2 :=
  ⟨1090997, (lucas_prime 1090997 2 [2, 2, 43, 6343] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ p : ℕ, Nat.Prime p ∧ 1045 * (1045 + 1) < p ∧ p < (1045 + 1) ^ 2 :=
  ⟨1093087, (lucas_prime 1093087 6 [2, 3, 3, 60727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ p : ℕ, Nat.Prime p ∧ 1046 * (1046 + 1) < p ∧ p < (1046 + 1) ^ 2 :=
  ⟨1095169, (lucas_prime 1095169 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ p : ℕ, Nat.Prime p ∧ 1047 * (1047 + 1) < p ∧ p < (1047 + 1) ^ 2 :=
  ⟨1097267, (lucas_prime 1097267 2 [2, 139, 3947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ p : ℕ, Nat.Prime p ∧ 1048 * (1048 + 1) < p ∧ p < (1048 + 1) ^ 2 :=
  ⟨1099363, (lucas_prime 1099363 5 [2, 3, 11, 16657] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ p : ℕ, Nat.Prime p ∧ 1049 * (1049 + 1) < p ∧ p < (1049 + 1) ^ 2 :=
  ⟨1101467, (lucas_prime 1101467 2 [2, 550733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ p : ℕ, Nat.Prime p ∧ 1050 * (1050 + 1) < p ∧ p < (1050 + 1) ^ 2 :=
  ⟨1103561, (lucas_prime 1103561 3 [2, 2, 2, 5, 47, 587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_901_925 (k : ℕ) (hlo : 901 ≤ k) (hhi : k ≤ 925) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
private theorem block_926_950 (k : ℕ) (hlo : 926 ≤ k) (hhi : k ≤ 950) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
private theorem block_951_975 (k : ℕ) (hlo : 951 ≤ k) (hhi : k ≤ 975) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
private theorem block_976_1000 (k : ℕ) (hlo : 976 ≤ k) (hhi : k ≤ 1000) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
private theorem block_1001_1025 (k : ℕ) (hlo : 1001 ≤ k) (hhi : k ≤ 1025) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
private theorem block_1026_1050 (k : ℕ) (hlo : 1026 ≤ k) (hhi : k ≤ 1050) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 901 ≤ k) (hN : k ≤ 1050) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 926 with h926 | h926
  · exact block_901_925 k hlo (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge k 951 with h951 | h951
  · exact block_926_950 k h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge k 976 with h976 | h976
  · exact block_951_975 k h951 (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge k 1001 with h1001 | h1001
  · exact block_976_1000 k h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge k 1026 with h1026 | h1026
  · exact block_1001_1025 k h1001 (Nat.lt_succ_iff.mp h1026) h0
  exact block_1026_1050 k h1026 hN h0

def H1 : Prop := ∀ k : ℕ, 900 < k → k ≤ 1050 → (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 1050 < k → (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 901 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 1050
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
