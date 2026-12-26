import OMAReductions.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a285786.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_901 : ∃ p : ℕ, Nat.Prime p ∧ (901 + 1) ^ 2 < p ∧ p < (901 + 1) * (901 + 2) :=
  ⟨813613, (lucas_prime 813613 2 [2, 2, 3, 67801] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_902 : ∃ p : ℕ, Nat.Prime p ∧ (902 + 1) ^ 2 < p ∧ p < (902 + 1) * (902 + 2) :=
  ⟨815411, (lucas_prime 815411 2 [2, 5, 73, 1117] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_903 : ∃ p : ℕ, Nat.Prime p ∧ (903 + 1) ^ 2 < p ∧ p < (903 + 1) * (903 + 2) :=
  ⟨817237, (lucas_prime 817237 2 [2, 2, 3, 3, 3, 7, 23, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_904 : ∃ p : ℕ, Nat.Prime p ∧ (904 + 1) ^ 2 < p ∧ p < (904 + 1) * (904 + 2) :=
  ⟨819029, (lucas_prime 819029 3 [2, 2, 7, 29251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_905 : ∃ p : ℕ, Nat.Prime p ∧ (905 + 1) ^ 2 < p ∧ p < (905 + 1) * (905 + 2) :=
  ⟨820837, (lucas_prime 820837 5 [2, 2, 3, 3, 151, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_906 : ∃ p : ℕ, Nat.Prime p ∧ (906 + 1) ^ 2 < p ∧ p < (906 + 1) * (906 + 2) :=
  ⟨822667, (lucas_prime 822667 17 [2, 3, 13, 53, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_907 : ∃ p : ℕ, Nat.Prime p ∧ (907 + 1) ^ 2 < p ∧ p < (907 + 1) * (907 + 2) :=
  ⟨824477, (lucas_prime 824477 2 [2, 2, 31, 61, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_908 : ∃ p : ℕ, Nat.Prime p ∧ (908 + 1) ^ 2 < p ∧ p < (908 + 1) * (908 + 2) :=
  ⟨826283, (lucas_prime 826283 2 [2, 413141] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_909 : ∃ p : ℕ, Nat.Prime p ∧ (909 + 1) ^ 2 < p ∧ p < (909 + 1) * (909 + 2) :=
  ⟨828101, (lucas_prime 828101 2 [2, 2, 5, 5, 7, 7, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_910 : ∃ p : ℕ, Nat.Prime p ∧ (910 + 1) ^ 2 < p ∧ p < (910 + 1) * (910 + 2) :=
  ⟨829949, (lucas_prime 829949 2 [2, 2, 7, 29641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_911 : ∃ p : ℕ, Nat.Prime p ∧ (911 + 1) ^ 2 < p ∧ p < (911 + 1) * (911 + 2) :=
  ⟨831751, (lucas_prime 831751 3 [2, 3, 5, 5, 5, 1109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_912 : ∃ p : ℕ, Nat.Prime p ∧ (912 + 1) ^ 2 < p ∧ p < (912 + 1) * (912 + 2) :=
  ⟨833593, (lucas_prime 833593 7 [2, 2, 2, 3, 47, 739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_913 : ∃ p : ℕ, Nat.Prime p ∧ (913 + 1) ^ 2 < p ∧ p < (913 + 1) * (913 + 2) :=
  ⟨835399, (lucas_prime 835399 3 [2, 3, 3, 46411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_914 : ∃ p : ℕ, Nat.Prime p ∧ (914 + 1) ^ 2 < p ∧ p < (914 + 1) * (914 + 2) :=
  ⟨837257, (lucas_prime 837257 3 [2, 2, 2, 7, 14951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_915 : ∃ p : ℕ, Nat.Prime p ∧ (915 + 1) ^ 2 < p ∧ p < (915 + 1) * (915 + 2) :=
  ⟨839071, (lucas_prime 839071 3 [2, 3, 3, 5, 9323] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_916 : ∃ p : ℕ, Nat.Prime p ∧ (916 + 1) ^ 2 < p ∧ p < (916 + 1) * (916 + 2) :=
  ⟨840907, (lucas_prime 840907 3 [2, 3, 3, 11, 31, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_917 : ∃ p : ℕ, Nat.Prime p ∧ (917 + 1) ^ 2 < p ∧ p < (917 + 1) * (917 + 2) :=
  ⟨842729, (lucas_prime 842729 3 [2, 2, 2, 105341] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_918 : ∃ p : ℕ, Nat.Prime p ∧ (918 + 1) ^ 2 < p ∧ p < (918 + 1) * (918 + 2) :=
  ⟨844601, (lucas_prime 844601 6 [2, 2, 2, 5, 5, 41, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_919 : ∃ p : ℕ, Nat.Prime p ∧ (919 + 1) ^ 2 < p ∧ p < (919 + 1) * (919 + 2) :=
  ⟨846401, (lucas_prime 846401 6 [2, 2, 2, 2, 2, 2, 5, 5, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_920 : ∃ p : ℕ, Nat.Prime p ∧ (920 + 1) ^ 2 < p ∧ p < (920 + 1) * (920 + 2) :=
  ⟨848251, (lucas_prime 848251 2 [2, 3, 3, 5, 5, 5, 13, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_921 : ∃ p : ℕ, Nat.Prime p ∧ (921 + 1) ^ 2 < p ∧ p < (921 + 1) * (921 + 2) :=
  ⟨850093, (lucas_prime 850093 2 [2, 2, 3, 70841] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_922 : ∃ p : ℕ, Nat.Prime p ∧ (922 + 1) ^ 2 < p ∧ p < (922 + 1) * (922 + 2) :=
  ⟨851953, (lucas_prime 851953 5 [2, 2, 2, 2, 3, 17749] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_923 : ∃ p : ℕ, Nat.Prime p ∧ (923 + 1) ^ 2 < p ∧ p < (923 + 1) * (923 + 2) :=
  ⟨853793, (lucas_prime 853793 3 [2, 2, 2, 2, 2, 26681] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_924 : ∃ p : ℕ, Nat.Prime p ∧ (924 + 1) ^ 2 < p ∧ p < (924 + 1) * (924 + 2) :=
  ⟨855641, (lucas_prime 855641 3 [2, 2, 2, 5, 21391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_925 : ∃ p : ℕ, Nat.Prime p ∧ (925 + 1) ^ 2 < p ∧ p < (925 + 1) * (925 + 2) :=
  ⟨857513, (lucas_prime 857513 3 [2, 2, 2, 37, 2897] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_926 : ∃ p : ℕ, Nat.Prime p ∧ (926 + 1) ^ 2 < p ∧ p < (926 + 1) * (926 + 2) :=
  ⟨859361, (lucas_prime 859361 3 [2, 2, 2, 2, 2, 5, 41, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_927 : ∃ p : ℕ, Nat.Prime p ∧ (927 + 1) ^ 2 < p ∧ p < (927 + 1) * (927 + 2) :=
  ⟨861191, (lucas_prime 861191 7 [2, 5, 11, 7829] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_928 : ∃ p : ℕ, Nat.Prime p ∧ (928 + 1) ^ 2 < p ∧ p < (928 + 1) * (928 + 2) :=
  ⟨863047, (lucas_prime 863047 3 [2, 3, 3, 47947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_929 : ∃ p : ℕ, Nat.Prime p ∧ (929 + 1) ^ 2 < p ∧ p < (929 + 1) * (929 + 2) :=
  ⟨864901, (lucas_prime 864901 2 [2, 2, 3, 3, 5, 5, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_930 : ∃ p : ℕ, Nat.Prime p ∧ (930 + 1) ^ 2 < p ∧ p < (930 + 1) * (930 + 2) :=
  ⟨866777, (lucas_prime 866777 3 [2, 2, 2, 108347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_931 : ∃ p : ℕ, Nat.Prime p ∧ (931 + 1) ^ 2 < p ∧ p < (931 + 1) * (931 + 2) :=
  ⟨868639, (lucas_prime 868639 3 [2, 3, 144773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_932 : ∃ p : ℕ, Nat.Prime p ∧ (932 + 1) ^ 2 < p ∧ p < (932 + 1) * (932 + 2) :=
  ⟨870491, (lucas_prime 870491 2 [2, 5, 87049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_933 : ∃ p : ℕ, Nat.Prime p ∧ (933 + 1) ^ 2 < p ∧ p < (933 + 1) * (933 + 2) :=
  ⟨872369, (lucas_prime 872369 3 [2, 2, 2, 2, 7, 7789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_934 : ∃ p : ℕ, Nat.Prime p ∧ (934 + 1) ^ 2 < p ∧ p < (934 + 1) * (934 + 2) :=
  ⟨874229, (lucas_prime 874229 2 [2, 2, 19, 11503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_935 : ∃ p : ℕ, Nat.Prime p ∧ (935 + 1) ^ 2 < p ∧ p < (935 + 1) * (935 + 2) :=
  ⟨876097, (lucas_prime 876097 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_936 : ∃ p : ℕ, Nat.Prime p ∧ (936 + 1) ^ 2 < p ∧ p < (936 + 1) * (936 + 2) :=
  ⟨877997, (lucas_prime 877997 2 [2, 2, 7, 31357] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_937 : ∃ p : ℕ, Nat.Prime p ∧ (937 + 1) ^ 2 < p ∧ p < (937 + 1) * (937 + 2) :=
  ⟨879859, (lucas_prime 879859 2 [2, 3, 3, 7, 6983] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_938 : ∃ p : ℕ, Nat.Prime p ∧ (938 + 1) ^ 2 < p ∧ p < (938 + 1) * (938 + 2) :=
  ⟨881729, (lucas_prime 881729 3 [2, 2, 2, 2, 2, 2, 23, 599] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_939 : ∃ p : ℕ, Nat.Prime p ∧ (939 + 1) ^ 2 < p ∧ p < (939 + 1) * (939 + 2) :=
  ⟨883613, (lucas_prime 883613 2 [2, 2, 220903] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_940 : ∃ p : ℕ, Nat.Prime p ∧ (940 + 1) ^ 2 < p ∧ p < (940 + 1) * (940 + 2) :=
  ⟨885487, (lucas_prime 885487 5 [2, 3, 7, 29, 727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_941 : ∃ p : ℕ, Nat.Prime p ∧ (941 + 1) ^ 2 < p ∧ p < (941 + 1) * (941 + 2) :=
  ⟨887377, (lucas_prime 887377 5 [2, 2, 2, 2, 3, 7, 19, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_942 : ∃ p : ℕ, Nat.Prime p ∧ (942 + 1) ^ 2 < p ∧ p < (942 + 1) * (942 + 2) :=
  ⟨889261, (lucas_prime 889261 6 [2, 2, 3, 5, 14821] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_943 : ∃ p : ℕ, Nat.Prime p ∧ (943 + 1) ^ 2 < p ∧ p < (943 + 1) * (943 + 2) :=
  ⟨891151, (lucas_prime 891151 14 [2, 3, 5, 5, 13, 457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_944 : ∃ p : ℕ, Nat.Prime p ∧ (944 + 1) ^ 2 < p ∧ p < (944 + 1) * (944 + 2) :=
  ⟨893029, (lucas_prime 893029 2 [2, 2, 3, 74419] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_945 : ∃ p : ℕ, Nat.Prime p ∧ (945 + 1) ^ 2 < p ∧ p < (945 + 1) * (945 + 2) :=
  ⟨894917, (lucas_prime 894917 2 [2, 2, 11, 11, 43, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_946 : ∃ p : ℕ, Nat.Prime p ∧ (946 + 1) ^ 2 < p ∧ p < (946 + 1) * (946 + 2) :=
  ⟨896837, (lucas_prime 896837 2 [2, 2, 224209] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_947 : ∃ p : ℕ, Nat.Prime p ∧ (947 + 1) ^ 2 < p ∧ p < (947 + 1) * (947 + 2) :=
  ⟨898717, (lucas_prime 898717 5 [2, 2, 3, 7, 13, 823] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_948 : ∃ p : ℕ, Nat.Prime p ∧ (948 + 1) ^ 2 < p ∧ p < (948 + 1) * (948 + 2) :=
  ⟨900607, (lucas_prime 900607 3 [2, 3, 7, 41, 523] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_949 : ∃ p : ℕ, Nat.Prime p ∧ (949 + 1) ^ 2 < p ∧ p < (949 + 1) * (949 + 2) :=
  ⟨902501, (lucas_prime 902501 2 [2, 2, 5, 5, 5, 5, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_950 : ∃ p : ℕ, Nat.Prime p ∧ (950 + 1) ^ 2 < p ∧ p < (950 + 1) * (950 + 2) :=
  ⟨904441, (lucas_prime 904441 7 [2, 2, 2, 3, 5, 7537] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_951 : ∃ p : ℕ, Nat.Prime p ∧ (951 + 1) ^ 2 < p ∧ p < (951 + 1) * (951 + 2) :=
  ⟨906313, (lucas_prime 906313 15 [2, 2, 2, 3, 11, 3433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_952 : ∃ p : ℕ, Nat.Prime p ∧ (952 + 1) ^ 2 < p ∧ p < (952 + 1) * (952 + 2) :=
  ⟨908213, (lucas_prime 908213 2 [2, 2, 227053] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_953 : ∃ p : ℕ, Nat.Prime p ∧ (953 + 1) ^ 2 < p ∧ p < (953 + 1) * (953 + 2) :=
  ⟨910121, (lucas_prime 910121 3 [2, 2, 2, 5, 61, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_954 : ∃ p : ℕ, Nat.Prime p ∧ (954 + 1) ^ 2 < p ∧ p < (954 + 1) * (954 + 2) :=
  ⟨912031, (lucas_prime 912031 6 [2, 3, 5, 7, 43, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_955 : ∃ p : ℕ, Nat.Prime p ∧ (955 + 1) ^ 2 < p ∧ p < (955 + 1) * (955 + 2) :=
  ⟨913943, (lucas_prime 913943 5 [2, 31, 14741] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_956 : ∃ p : ℕ, Nat.Prime p ∧ (956 + 1) ^ 2 < p ∧ p < (956 + 1) * (956 + 2) :=
  ⟨915851, (lucas_prime 915851 2 [2, 5, 5, 13, 1409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_957 : ∃ p : ℕ, Nat.Prime p ∧ (957 + 1) ^ 2 < p ∧ p < (957 + 1) * (957 + 2) :=
  ⟨917767, (lucas_prime 917767 3 [2, 3, 3, 67, 761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_958 : ∃ p : ℕ, Nat.Prime p ∧ (958 + 1) ^ 2 < p ∧ p < (958 + 1) * (958 + 2) :=
  ⟨919691, (lucas_prime 919691 2 [2, 5, 91969] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_959 : ∃ p : ℕ, Nat.Prime p ∧ (959 + 1) ^ 2 < p ∧ p < (959 + 1) * (959 + 2) :=
  ⟨921601, (lucas_prime 921601 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_960 : ∃ p : ℕ, Nat.Prime p ∧ (960 + 1) ^ 2 < p ∧ p < (960 + 1) * (960 + 2) :=
  ⟨923539, (lucas_prime 923539 2 [2, 3, 7, 11, 1999] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_961 : ∃ p : ℕ, Nat.Prime p ∧ (961 + 1) ^ 2 < p ∧ p < (961 + 1) * (961 + 2) :=
  ⟨925447, (lucas_prime 925447 5 [2, 3, 17, 43, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_962 : ∃ p : ℕ, Nat.Prime p ∧ (962 + 1) ^ 2 < p ∧ p < (962 + 1) * (962 + 2) :=
  ⟨927373, (lucas_prime 927373 2 [2, 2, 3, 109, 709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_963 : ∃ p : ℕ, Nat.Prime p ∧ (963 + 1) ^ 2 < p ∧ p < (963 + 1) * (963 + 2) :=
  ⟨929303, (lucas_prime 929303 5 [2, 11, 53, 797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_964 : ∃ p : ℕ, Nat.Prime p ∧ (964 + 1) ^ 2 < p ∧ p < (964 + 1) * (964 + 2) :=
  ⟨931237, (lucas_prime 931237 2 [2, 2, 3, 71, 1093] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_965 : ∃ p : ℕ, Nat.Prime p ∧ (965 + 1) ^ 2 < p ∧ p < (965 + 1) * (965 + 2) :=
  ⟨933157, (lucas_prime 933157 17 [2, 2, 3, 3, 7, 7, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_966 : ∃ p : ℕ, Nat.Prime p ∧ (966 + 1) ^ 2 < p ∧ p < (966 + 1) * (966 + 2) :=
  ⟨935093, (lucas_prime 935093 2 [2, 2, 157, 1489] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_967 : ∃ p : ℕ, Nat.Prime p ∧ (967 + 1) ^ 2 < p ∧ p < (967 + 1) * (967 + 2) :=
  ⟨937031, (lucas_prime 937031 7 [2, 5, 93703] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_968 : ∃ p : ℕ, Nat.Prime p ∧ (968 + 1) ^ 2 < p ∧ p < (968 + 1) * (968 + 2) :=
  ⟨938963, (lucas_prime 938963 2 [2, 29, 16189] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_969 : ∃ p : ℕ, Nat.Prime p ∧ (969 + 1) ^ 2 < p ∧ p < (969 + 1) * (969 + 2) :=
  ⟨940903, (lucas_prime 940903 3 [2, 3, 156817] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_970 : ∃ p : ℕ, Nat.Prime p ∧ (970 + 1) ^ 2 < p ∧ p < (970 + 1) * (970 + 2) :=
  ⟨942847, (lucas_prime 942847 3 [2, 3, 157141] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_971 : ∃ p : ℕ, Nat.Prime p ∧ (971 + 1) ^ 2 < p ∧ p < (971 + 1) * (971 + 2) :=
  ⟨944803, (lucas_prime 944803 2 [2, 3, 3, 52489] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_972 : ∃ p : ℕ, Nat.Prime p ∧ (972 + 1) ^ 2 < p ∧ p < (972 + 1) * (972 + 2) :=
  ⟨946733, (lucas_prime 946733 2 [2, 2, 19, 12457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_973 : ∃ p : ℕ, Nat.Prime p ∧ (973 + 1) ^ 2 < p ∧ p < (973 + 1) * (973 + 2) :=
  ⟨948707, (lucas_prime 948707 2 [2, 11, 29, 1487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_974 : ∃ p : ℕ, Nat.Prime p ∧ (974 + 1) ^ 2 < p ∧ p < (974 + 1) * (974 + 2) :=
  ⟨950633, (lucas_prime 950633 3 [2, 2, 2, 331, 359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_975 : ∃ p : ℕ, Nat.Prime p ∧ (975 + 1) ^ 2 < p ∧ p < (975 + 1) * (975 + 2) :=
  ⟨952583, (lucas_prime 952583 5 [2, 79, 6029] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_976 : ∃ p : ℕ, Nat.Prime p ∧ (976 + 1) ^ 2 < p ∧ p < (976 + 1) * (976 + 2) :=
  ⟨954539, (lucas_prime 954539 2 [2, 13, 36713] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_977 : ∃ p : ℕ, Nat.Prime p ∧ (977 + 1) ^ 2 < p ∧ p < (977 + 1) * (977 + 2) :=
  ⟨956503, (lucas_prime 956503 3 [2, 3, 3, 3, 17713] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_978 : ∃ p : ℕ, Nat.Prime p ∧ (978 + 1) ^ 2 < p ∧ p < (978 + 1) * (978 + 2) :=
  ⟨958459, (lucas_prime 958459 2 [2, 3, 31, 5153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_979 : ∃ p : ℕ, Nat.Prime p ∧ (979 + 1) ^ 2 < p ∧ p < (979 + 1) * (979 + 2) :=
  ⟨960419, (lucas_prime 960419 2 [2, 480209] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_980 : ∃ p : ℕ, Nat.Prime p ∧ (980 + 1) ^ 2 < p ∧ p < (980 + 1) * (980 + 2) :=
  ⟨962363, (lucas_prime 962363 2 [2, 481181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_981 : ∃ p : ℕ, Nat.Prime p ∧ (981 + 1) ^ 2 < p ∧ p < (981 + 1) * (981 + 2) :=
  ⟨964333, (lucas_prime 964333 2 [2, 2, 3, 3, 3, 8929] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_982 : ∃ p : ℕ, Nat.Prime p ∧ (982 + 1) ^ 2 < p ∧ p < (982 + 1) * (982 + 2) :=
  ⟨966293, (lucas_prime 966293 2 [2, 2, 37, 6529] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_983 : ∃ p : ℕ, Nat.Prime p ∧ (983 + 1) ^ 2 < p ∧ p < (983 + 1) * (983 + 2) :=
  ⟨968263, (lucas_prime 968263 5 [2, 3, 161377] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_984 : ∃ p : ℕ, Nat.Prime p ∧ (984 + 1) ^ 2 < p ∧ p < (984 + 1) * (984 + 2) :=
  ⟨970231, (lucas_prime 970231 3 [2, 3, 5, 32341] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_985 : ∃ p : ℕ, Nat.Prime p ∧ (985 + 1) ^ 2 < p ∧ p < (985 + 1) * (985 + 2) :=
  ⟨972197, (lucas_prime 972197 3 [2, 2, 17, 17, 29, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_986 : ∃ p : ℕ, Nat.Prime p ∧ (986 + 1) ^ 2 < p ∧ p < (986 + 1) * (986 + 2) :=
  ⟨974177, (lucas_prime 974177 5 [2, 2, 2, 2, 2, 7, 4349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_987 : ∃ p : ℕ, Nat.Prime p ∧ (987 + 1) ^ 2 < p ∧ p < (987 + 1) * (987 + 2) :=
  ⟨976147, (lucas_prime 976147 2 [2, 3, 162691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_988 : ∃ p : ℕ, Nat.Prime p ∧ (988 + 1) ^ 2 < p ∧ p < (988 + 1) * (988 + 2) :=
  ⟨978149, (lucas_prime 978149 2 [2, 2, 97, 2521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_989 : ∃ p : ℕ, Nat.Prime p ∧ (989 + 1) ^ 2 < p ∧ p < (989 + 1) * (989 + 2) :=
  ⟨980107, (lucas_prime 980107 3 [2, 3, 163351] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_990 : ∃ p : ℕ, Nat.Prime p ∧ (990 + 1) ^ 2 < p ∧ p < (990 + 1) * (990 + 2) :=
  ⟨982087, (lucas_prime 982087 5 [2, 3, 7, 67, 349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_991 : ∃ p : ℕ, Nat.Prime p ∧ (991 + 1) ^ 2 < p ∧ p < (991 + 1) * (991 + 2) :=
  ⟨984083, (lucas_prime 984083 2 [2, 11, 41, 1091] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_992 : ∃ p : ℕ, Nat.Prime p ∧ (992 + 1) ^ 2 < p ∧ p < (992 + 1) * (992 + 2) :=
  ⟨986053, (lucas_prime 986053 2 [2, 2, 3, 82171] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_993 : ∃ p : ℕ, Nat.Prime p ∧ (993 + 1) ^ 2 < p ∧ p < (993 + 1) * (993 + 2) :=
  ⟨988051, (lucas_prime 988051 10 [2, 3, 5, 5, 7, 941] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_994 : ∃ p : ℕ, Nat.Prime p ∧ (994 + 1) ^ 2 < p ∧ p < (994 + 1) * (994 + 2) :=
  ⟨990037, (lucas_prime 990037 2 [2, 2, 3, 3, 3, 89, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_995 : ∃ p : ℕ, Nat.Prime p ∧ (995 + 1) ^ 2 < p ∧ p < (995 + 1) * (995 + 2) :=
  ⟨992021, (lucas_prime 992021 2 [2, 2, 5, 193, 257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_996 : ∃ p : ℕ, Nat.Prime p ∧ (996 + 1) ^ 2 < p ∧ p < (996 + 1) * (996 + 2) :=
  ⟨994013, (lucas_prime 994013 2 [2, 2, 67, 3709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_997 : ∃ p : ℕ, Nat.Prime p ∧ (997 + 1) ^ 2 < p ∧ p < (997 + 1) * (997 + 2) :=
  ⟨996011, (lucas_prime 996011 2 [2, 5, 103, 967] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_998 : ∃ p : ℕ, Nat.Prime p ∧ (998 + 1) ^ 2 < p ∧ p < (998 + 1) * (998 + 2) :=
  ⟨998009, (lucas_prime 998009 3 [2, 2, 2, 11, 11, 1031] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_999 : ∃ p : ℕ, Nat.Prime p ∧ (999 + 1) ^ 2 < p ∧ p < (999 + 1) * (999 + 2) :=
  ⟨1000003, (lucas_prime 1000003 2 [2, 3, 166667] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ p : ℕ, Nat.Prime p ∧ (1000 + 1) ^ 2 < p ∧ p < (1000 + 1) * (1000 + 2) :=
  ⟨1002017, (lucas_prime 1002017 3 [2, 2, 2, 2, 2, 173, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1001 : ∃ p : ℕ, Nat.Prime p ∧ (1001 + 1) ^ 2 < p ∧ p < (1001 + 1) * (1001 + 2) :=
  ⟨1004027, (lucas_prime 1004027 2 [2, 502013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ p : ℕ, Nat.Prime p ∧ (1002 + 1) ^ 2 < p ∧ p < (1002 + 1) * (1002 + 2) :=
  ⟨1006021, (lucas_prime 1006021 2 [2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ p : ℕ, Nat.Prime p ∧ (1003 + 1) ^ 2 < p ∧ p < (1003 + 1) * (1003 + 2) :=
  ⟨1008017, (lucas_prime 1008017 3 [2, 2, 2, 2, 251, 251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ p : ℕ, Nat.Prime p ∧ (1004 + 1) ^ 2 < p ∧ p < (1004 + 1) * (1004 + 2) :=
  ⟨1010033, (lucas_prime 1010033 3 [2, 2, 2, 2, 63127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ p : ℕ, Nat.Prime p ∧ (1005 + 1) ^ 2 < p ∧ p < (1005 + 1) * (1005 + 2) :=
  ⟨1012043, (lucas_prime 1012043 2 [2, 29, 17449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ p : ℕ, Nat.Prime p ∧ (1006 + 1) ^ 2 < p ∧ p < (1006 + 1) * (1006 + 2) :=
  ⟨1014061, (lucas_prime 1014061 2 [2, 2, 3, 5, 16901] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ p : ℕ, Nat.Prime p ∧ (1007 + 1) ^ 2 < p ∧ p < (1007 + 1) * (1007 + 2) :=
  ⟨1016069, (lucas_prime 1016069 2 [2, 2, 389, 653] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ p : ℕ, Nat.Prime p ∧ (1008 + 1) ^ 2 < p ∧ p < (1008 + 1) * (1008 + 2) :=
  ⟨1018091, (lucas_prime 1018091 6 [2, 5, 61, 1669] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ p : ℕ, Nat.Prime p ∧ (1009 + 1) ^ 2 < p ∧ p < (1009 + 1) * (1009 + 2) :=
  ⟨1020101, (lucas_prime 1020101 2 [2, 2, 5, 5, 101, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ p : ℕ, Nat.Prime p ∧ (1010 + 1) ^ 2 < p ∧ p < (1010 + 1) * (1010 + 2) :=
  ⟨1022123, (lucas_prime 1022123 2 [2, 511061] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ p : ℕ, Nat.Prime p ∧ (1011 + 1) ^ 2 < p ∧ p < (1011 + 1) * (1011 + 2) :=
  ⟨1024151, (lucas_prime 1024151 7 [2, 5, 5, 20483] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ p : ℕ, Nat.Prime p ∧ (1012 + 1) ^ 2 < p ∧ p < (1012 + 1) * (1012 + 2) :=
  ⟨1026197, (lucas_prime 1026197 2 [2, 2, 151, 1699] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ p : ℕ, Nat.Prime p ∧ (1013 + 1) ^ 2 < p ∧ p < (1013 + 1) * (1013 + 2) :=
  ⟨1028201, (lucas_prime 1028201 3 [2, 2, 2, 5, 5, 53, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ p : ℕ, Nat.Prime p ∧ (1014 + 1) ^ 2 < p ∧ p < (1014 + 1) * (1014 + 2) :=
  ⟨1030241, (lucas_prime 1030241 15 [2, 2, 2, 2, 2, 5, 47, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ p : ℕ, Nat.Prime p ∧ (1015 + 1) ^ 2 < p ∧ p < (1015 + 1) * (1015 + 2) :=
  ⟨1032259, (lucas_prime 1032259 2 [2, 3, 43, 4001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ p : ℕ, Nat.Prime p ∧ (1016 + 1) ^ 2 < p ∧ p < (1016 + 1) * (1016 + 2) :=
  ⟨1034309, (lucas_prime 1034309 2 [2, 2, 11, 11, 2137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ p : ℕ, Nat.Prime p ∧ (1017 + 1) ^ 2 < p ∧ p < (1017 + 1) * (1017 + 2) :=
  ⟨1036327, (lucas_prime 1036327 5 [2, 3, 172721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ p : ℕ, Nat.Prime p ∧ (1018 + 1) ^ 2 < p ∧ p < (1018 + 1) * (1018 + 2) :=
  ⟨1038383, (lucas_prime 1038383 5 [2, 199, 2609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ p : ℕ, Nat.Prime p ∧ (1019 + 1) ^ 2 < p ∧ p < (1019 + 1) * (1019 + 2) :=
  ⟨1040407, (lucas_prime 1040407 3 [2, 3, 59, 2939] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ p : ℕ, Nat.Prime p ∧ (1020 + 1) ^ 2 < p ∧ p < (1020 + 1) * (1020 + 2) :=
  ⟨1042451, (lucas_prime 1042451 2 [2, 5, 5, 20849] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ p : ℕ, Nat.Prime p ∧ (1021 + 1) ^ 2 < p ∧ p < (1021 + 1) * (1021 + 2) :=
  ⟨1044509, (lucas_prime 1044509 2 [2, 2, 261127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ p : ℕ, Nat.Prime p ∧ (1022 + 1) ^ 2 < p ∧ p < (1022 + 1) * (1022 + 2) :=
  ⟨1046557, (lucas_prime 1046557 2 [2, 2, 3, 3, 7, 4153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ p : ℕ, Nat.Prime p ∧ (1023 + 1) ^ 2 < p ∧ p < (1023 + 1) * (1023 + 2) :=
  ⟨1048583, (lucas_prime 1048583 5 [2, 29, 101, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ p : ℕ, Nat.Prime p ∧ (1024 + 1) ^ 2 < p ∧ p < (1024 + 1) * (1024 + 2) :=
  ⟨1050631, (lucas_prime 1050631 15 [2, 3, 5, 7, 5003] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ p : ℕ, Nat.Prime p ∧ (1025 + 1) ^ 2 < p ∧ p < (1025 + 1) * (1025 + 2) :=
  ⟨1052693, (lucas_prime 1052693 2 [2, 2, 89, 2957] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ p : ℕ, Nat.Prime p ∧ (1026 + 1) ^ 2 < p ∧ p < (1026 + 1) * (1026 + 2) :=
  ⟨1054733, (lucas_prime 1054733 3 [2, 2, 7, 139, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ p : ℕ, Nat.Prime p ∧ (1027 + 1) ^ 2 < p ∧ p < (1027 + 1) * (1027 + 2) :=
  ⟨1056793, (lucas_prime 1056793 5 [2, 2, 2, 3, 11, 4003] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ p : ℕ, Nat.Prime p ∧ (1028 + 1) ^ 2 < p ∧ p < (1028 + 1) * (1028 + 2) :=
  ⟨1058861, (lucas_prime 1058861 2 [2, 2, 5, 11, 4813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ p : ℕ, Nat.Prime p ∧ (1029 + 1) ^ 2 < p ∧ p < (1029 + 1) * (1029 + 2) :=
  ⟨1060937, (lucas_prime 1060937 3 [2, 2, 2, 17, 29, 269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ p : ℕ, Nat.Prime p ∧ (1030 + 1) ^ 2 < p ∧ p < (1030 + 1) * (1030 + 2) :=
  ⟨1062977, (lucas_prime 1062977 3 [2, 2, 2, 2, 2, 2, 17, 977] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ p : ℕ, Nat.Prime p ∧ (1031 + 1) ^ 2 < p ∧ p < (1031 + 1) * (1031 + 2) :=
  ⟨1065037, (lucas_prime 1065037 2 [2, 2, 3, 7, 31, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ p : ℕ, Nat.Prime p ∧ (1032 + 1) ^ 2 < p ∧ p < (1032 + 1) * (1032 + 2) :=
  ⟨1067137, (lucas_prime 1067137 10 [2, 2, 2, 2, 2, 2, 2, 3, 7, 397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ p : ℕ, Nat.Prime p ∧ (1033 + 1) ^ 2 < p ∧ p < (1033 + 1) * (1033 + 2) :=
  ⟨1069171, (lucas_prime 1069171 2 [2, 3, 5, 157, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ p : ℕ, Nat.Prime p ∧ (1034 + 1) ^ 2 < p ∧ p < (1034 + 1) * (1034 + 2) :=
  ⟨1071227, (lucas_prime 1071227 2 [2, 13, 41201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ p : ℕ, Nat.Prime p ∧ (1035 + 1) ^ 2 < p ∧ p < (1035 + 1) * (1035 + 2) :=
  ⟨1073297, (lucas_prime 1073297 3 [2, 2, 2, 2, 7, 7, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ p : ℕ, Nat.Prime p ∧ (1036 + 1) ^ 2 < p ∧ p < (1036 + 1) * (1036 + 2) :=
  ⟨1075391, (lucas_prime 1075391 7 [2, 5, 31, 3469] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ p : ℕ, Nat.Prime p ∧ (1037 + 1) ^ 2 < p ∧ p < (1037 + 1) * (1037 + 2) :=
  ⟨1077449, (lucas_prime 1077449 3 [2, 2, 2, 134681] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ p : ℕ, Nat.Prime p ∧ (1038 + 1) ^ 2 < p ∧ p < (1038 + 1) * (1038 + 2) :=
  ⟨1079527, (lucas_prime 1079527 3 [2, 3, 7, 25703] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ p : ℕ, Nat.Prime p ∧ (1039 + 1) ^ 2 < p ∧ p < (1039 + 1) * (1039 + 2) :=
  ⟨1081631, (lucas_prime 1081631 11 [2, 5, 11, 9833] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ p : ℕ, Nat.Prime p ∧ (1040 + 1) ^ 2 < p ∧ p < (1040 + 1) * (1040 + 2) :=
  ⟨1083689, (lucas_prime 1083689 3 [2, 2, 2, 135461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ p : ℕ, Nat.Prime p ∧ (1041 + 1) ^ 2 < p ∧ p < (1041 + 1) * (1041 + 2) :=
  ⟨1085767, (lucas_prime 1085767 3 [2, 3, 11, 16451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ p : ℕ, Nat.Prime p ∧ (1042 + 1) ^ 2 < p ∧ p < (1042 + 1) * (1042 + 2) :=
  ⟨1087861, (lucas_prime 1087861 2 [2, 2, 3, 5, 18131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ p : ℕ, Nat.Prime p ∧ (1043 + 1) ^ 2 < p ∧ p < (1043 + 1) * (1043 + 2) :=
  ⟨1089941, (lucas_prime 1089941 2 [2, 2, 5, 54497] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ p : ℕ, Nat.Prime p ∧ (1044 + 1) ^ 2 < p ∧ p < (1044 + 1) * (1044 + 2) :=
  ⟨1092041, (lucas_prime 1092041 3 [2, 2, 2, 5, 23, 1187] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ p : ℕ, Nat.Prime p ∧ (1045 + 1) ^ 2 < p ∧ p < (1045 + 1) * (1045 + 2) :=
  ⟨1094123, (lucas_prime 1094123 2 [2, 547061] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ p : ℕ, Nat.Prime p ∧ (1046 + 1) ^ 2 < p ∧ p < (1046 + 1) * (1046 + 2) :=
  ⟨1096219, (lucas_prime 1096219 2 [2, 3, 3, 60901] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ p : ℕ, Nat.Prime p ∧ (1047 + 1) ^ 2 < p ∧ p < (1047 + 1) * (1047 + 2) :=
  ⟨1098311, (lucas_prime 1098311 7 [2, 5, 109831] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ p : ℕ, Nat.Prime p ∧ (1048 + 1) ^ 2 < p ∧ p < (1048 + 1) * (1048 + 2) :=
  ⟨1100419, (lucas_prime 1100419 2 [2, 3, 11, 16673] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ p : ℕ, Nat.Prime p ∧ (1049 + 1) ^ 2 < p ∧ p < (1049 + 1) * (1049 + 2) :=
  ⟨1102523, (lucas_prime 1102523 2 [2, 29, 19009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ p : ℕ, Nat.Prime p ∧ (1050 + 1) ^ 2 < p ∧ p < (1050 + 1) * (1050 + 2) :=
  ⟨1104613, (lucas_prime 1104613 2 [2, 2, 3, 92051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_901_925 (k : ℕ) (hlo : 901 ≤ k) (hhi : k ≤ 925) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_926_950 (k : ℕ) (hlo : 926 ≤ k) (hhi : k ≤ 950) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_951_975 (k : ℕ) (hlo : 951 ≤ k) (hhi : k ≤ 975) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_976_1000 (k : ℕ) (hlo : 976 ≤ k) (hhi : k ≤ 1000) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_1001_1025 (k : ℕ) (hlo : 1001 ≤ k) (hhi : k ≤ 1025) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_1026_1050 (k : ℕ) (hlo : 1026 ≤ k) (hhi : k ≤ 1050) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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

private theorem of_range (k : ℕ) (hlo : 901 ≤ k) (hN : k ≤ 1050) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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

def H1 : Prop := ∀ k : ℕ, 900 < k → k ≤ 1050 → (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

def H2 : Prop := ∀ k : ℕ, 1050 < k → (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 901 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 1050
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
