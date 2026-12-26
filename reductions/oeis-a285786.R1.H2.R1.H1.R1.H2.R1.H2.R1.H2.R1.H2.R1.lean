import OMAReductions.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a285786.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at k = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_751 : ∃ p : ℕ, Nat.Prime p ∧ 751 * (751 + 1) < p ∧ p < (751 + 1) ^ 2 :=
  ⟨564761, (lucas_prime 564761 3 [2, 2, 2, 5, 7, 2017] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_752 : ∃ p : ℕ, Nat.Prime p ∧ 752 * (752 + 1) < p ∧ p < (752 + 1) ^ 2 :=
  ⟨566273, (lucas_prime 566273 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_753 : ∃ p : ℕ, Nat.Prime p ∧ 753 * (753 + 1) < p ∧ p < (753 + 1) ^ 2 :=
  ⟨567767, (lucas_prime 567767 5 [2, 17, 16699] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_754 : ∃ p : ℕ, Nat.Prime p ∧ 754 * (754 + 1) < p ∧ p < (754 + 1) ^ 2 :=
  ⟨569321, (lucas_prime 569321 3 [2, 2, 2, 5, 43, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_755 : ∃ p : ℕ, Nat.Prime p ∧ 755 * (755 + 1) < p ∧ p < (755 + 1) ^ 2 :=
  ⟨570781, (lucas_prime 570781 17 [2, 2, 3, 3, 3, 5, 7, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_756 : ∃ p : ℕ, Nat.Prime p ∧ 756 * (756 + 1) < p ∧ p < (756 + 1) ^ 2 :=
  ⟨572303, (lucas_prime 572303 5 [2, 61, 4691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_757 : ∃ p : ℕ, Nat.Prime p ∧ 757 * (757 + 1) < p ∧ p < (757 + 1) ^ 2 :=
  ⟨573809, (lucas_prime 573809 3 [2, 2, 2, 2, 35863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_758 : ∃ p : ℕ, Nat.Prime p ∧ 758 * (758 + 1) < p ∧ p < (758 + 1) ^ 2 :=
  ⟨575359, (lucas_prime 575359 3 [2, 3, 7, 7, 19, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_759 : ∃ p : ℕ, Nat.Prime p ∧ 759 * (759 + 1) < p ∧ p < (759 + 1) ^ 2 :=
  ⟨576881, (lucas_prime 576881 3 [2, 2, 2, 2, 5, 7211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_760 : ∃ p : ℕ, Nat.Prime p ∧ 760 * (760 + 1) < p ∧ p < (760 + 1) ^ 2 :=
  ⟨578363, (lucas_prime 578363 2 [2, 289181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_761 : ∃ p : ℕ, Nat.Prime p ∧ 761 * (761 + 1) < p ∧ p < (761 + 1) ^ 2 :=
  ⟨579883, (lucas_prime 579883 3 [2, 3, 127, 761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_762 : ∃ p : ℕ, Nat.Prime p ∧ 762 * (762 + 1) < p ∧ p < (762 + 1) ^ 2 :=
  ⟨581407, (lucas_prime 581407 3 [2, 3, 7, 109, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_763 : ∃ p : ℕ, Nat.Prime p ∧ 763 * (763 + 1) < p ∧ p < (763 + 1) ^ 2 :=
  ⟨582937, (lucas_prime 582937 5 [2, 2, 2, 3, 107, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_764 : ∃ p : ℕ, Nat.Prime p ∧ 764 * (764 + 1) < p ∧ p < (764 + 1) ^ 2 :=
  ⟨584471, (lucas_prime 584471 17 [2, 5, 211, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_765 : ∃ p : ℕ, Nat.Prime p ∧ 765 * (765 + 1) < p ∧ p < (765 + 1) ^ 2 :=
  ⟨585997, (lucas_prime 585997 2 [2, 2, 3, 47, 1039] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_766 : ∃ p : ℕ, Nat.Prime p ∧ 766 * (766 + 1) < p ∧ p < (766 + 1) ^ 2 :=
  ⟨587527, (lucas_prime 587527 3 [2, 3, 181, 541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_767 : ∃ p : ℕ, Nat.Prime p ∧ 767 * (767 + 1) < p ∧ p < (767 + 1) ^ 2 :=
  ⟨589063, (lucas_prime 589063 3 [2, 3, 31, 3167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_768 : ∃ p : ℕ, Nat.Prime p ∧ 768 * (768 + 1) < p ∧ p < (768 + 1) ^ 2 :=
  ⟨590593, (lucas_prime 590593 15 [2, 2, 2, 2, 2, 2, 2, 2, 3, 769] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_769 : ∃ p : ℕ, Nat.Prime p ∧ 769 * (769 + 1) < p ∧ p < (769 + 1) ^ 2 :=
  ⟨592133, (lucas_prime 592133 2 [2, 2, 179, 827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_770 : ∃ p : ℕ, Nat.Prime p ∧ 770 * (770 + 1) < p ∧ p < (770 + 1) ^ 2 :=
  ⟨593689, (lucas_prime 593689 7 [2, 2, 2, 3, 29, 853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_771 : ∃ p : ℕ, Nat.Prime p ∧ 771 * (771 + 1) < p ∧ p < (771 + 1) ^ 2 :=
  ⟨595229, (lucas_prime 595229 2 [2, 2, 67, 2221] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_772 : ∃ p : ℕ, Nat.Prime p ∧ 772 * (772 + 1) < p ∧ p < (772 + 1) ^ 2 :=
  ⟨596767, (lucas_prime 596767 3 [2, 3, 79, 1259] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_773 : ∃ p : ℕ, Nat.Prime p ∧ 773 * (773 + 1) < p ∧ p < (773 + 1) ^ 2 :=
  ⟨598303, (lucas_prime 598303 5 [2, 3, 3, 43, 773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_774 : ∃ p : ℕ, Nat.Prime p ∧ 774 * (774 + 1) < p ∧ p < (774 + 1) ^ 2 :=
  ⟨599857, (lucas_prime 599857 5 [2, 2, 2, 2, 3, 12497] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_775 : ∃ p : ℕ, Nat.Prime p ∧ 775 * (775 + 1) < p ∧ p < (775 + 1) ^ 2 :=
  ⟨601411, (lucas_prime 601411 2 [2, 3, 5, 20047] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_776 : ∃ p : ℕ, Nat.Prime p ∧ 776 * (776 + 1) < p ∧ p < (776 + 1) ^ 2 :=
  ⟨602971, (lucas_prime 602971 10 [2, 3, 5, 101, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_777 : ∃ p : ℕ, Nat.Prime p ∧ 777 * (777 + 1) < p ∧ p < (777 + 1) ^ 2 :=
  ⟨604517, (lucas_prime 604517 2 [2, 2, 11, 11, 1249] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_778 : ∃ p : ℕ, Nat.Prime p ∧ 778 * (778 + 1) < p ∧ p < (778 + 1) ^ 2 :=
  ⟨606077, (lucas_prime 606077 2 [2, 2, 277, 547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_779 : ∃ p : ℕ, Nat.Prime p ∧ 779 * (779 + 1) < p ∧ p < (779 + 1) ^ 2 :=
  ⟨607627, (lucas_prime 607627 2 [2, 3, 3, 33757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_780 : ∃ p : ℕ, Nat.Prime p ∧ 780 * (780 + 1) < p ∧ p < (780 + 1) ^ 2 :=
  ⟨609199, (lucas_prime 609199 6 [2, 3, 101533] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_781 : ∃ p : ℕ, Nat.Prime p ∧ 781 * (781 + 1) < p ∧ p < (781 + 1) ^ 2 :=
  ⟨610763, (lucas_prime 610763 2 [2, 31, 9851] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_782 : ∃ p : ℕ, Nat.Prime p ∧ 782 * (782 + 1) < p ∧ p < (782 + 1) ^ 2 :=
  ⟨612307, (lucas_prime 612307 2 [2, 3, 3, 3, 17, 23, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_783 : ∃ p : ℕ, Nat.Prime p ∧ 783 * (783 + 1) < p ∧ p < (783 + 1) ^ 2 :=
  ⟨613883, (lucas_prime 613883 2 [2, 306941] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_784 : ∃ p : ℕ, Nat.Prime p ∧ 784 * (784 + 1) < p ∧ p < (784 + 1) ^ 2 :=
  ⟨615449, (lucas_prime 615449 3 [2, 2, 2, 19, 4049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_785 : ∃ p : ℕ, Nat.Prime p ∧ 785 * (785 + 1) < p ∧ p < (785 + 1) ^ 2 :=
  ⟨617011, (lucas_prime 617011 10 [2, 3, 5, 131, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_786 : ∃ p : ℕ, Nat.Prime p ∧ 786 * (786 + 1) < p ∧ p < (786 + 1) ^ 2 :=
  ⟨618587, (lucas_prime 618587 2 [2, 309293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_787 : ∃ p : ℕ, Nat.Prime p ∧ 787 * (787 + 1) < p ∧ p < (787 + 1) ^ 2 :=
  ⟨620159, (lucas_prime 620159 13 [2, 7, 11, 4027] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_788 : ∃ p : ℕ, Nat.Prime p ∧ 788 * (788 + 1) < p ∧ p < (788 + 1) ^ 2 :=
  ⟨621739, (lucas_prime 621739 2 [2, 3, 3, 13, 2657] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_789 : ∃ p : ℕ, Nat.Prime p ∧ 789 * (789 + 1) < p ∧ p < (789 + 1) ^ 2 :=
  ⟨623321, (lucas_prime 623321 3 [2, 2, 2, 5, 15583] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_790 : ∃ p : ℕ, Nat.Prime p ∧ 790 * (790 + 1) < p ∧ p < (790 + 1) ^ 2 :=
  ⟨624917, (lucas_prime 624917 2 [2, 2, 156229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_791 : ∃ p : ℕ, Nat.Prime p ∧ 791 * (791 + 1) < p ∧ p < (791 + 1) ^ 2 :=
  ⟨626477, (lucas_prime 626477 2 [2, 2, 156619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_792 : ∃ p : ℕ, Nat.Prime p ∧ 792 * (792 + 1) < p ∧ p < (792 + 1) ^ 2 :=
  ⟨628057, (lucas_prime 628057 5 [2, 2, 2, 3, 3, 11, 13, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_793 : ∃ p : ℕ, Nat.Prime p ∧ 793 * (793 + 1) < p ∧ p < (793 + 1) ^ 2 :=
  ⟨629653, (lucas_prime 629653 2 [2, 2, 3, 137, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_794 : ∃ p : ℕ, Nat.Prime p ∧ 794 * (794 + 1) < p ∧ p < (794 + 1) ^ 2 :=
  ⟨631247, (lucas_prime 631247 5 [2, 7, 11, 4099] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_795 : ∃ p : ℕ, Nat.Prime p ∧ 795 * (795 + 1) < p ∧ p < (795 + 1) ^ 2 :=
  ⟨632839, (lucas_prime 632839 3 [2, 3, 29, 3637] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_796 : ∃ p : ℕ, Nat.Prime p ∧ 796 * (796 + 1) < p ∧ p < (796 + 1) ^ 2 :=
  ⟨634421, (lucas_prime 634421 2 [2, 2, 5, 31721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_797 : ∃ p : ℕ, Nat.Prime p ∧ 797 * (797 + 1) < p ∧ p < (797 + 1) ^ 2 :=
  ⟨636017, (lucas_prime 636017 3 [2, 2, 2, 2, 127, 313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_798 : ∃ p : ℕ, Nat.Prime p ∧ 798 * (798 + 1) < p ∧ p < (798 + 1) ^ 2 :=
  ⟨637603, (lucas_prime 637603 3 [2, 3, 7, 17, 19, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_799 : ∃ p : ℕ, Nat.Prime p ∧ 799 * (799 + 1) < p ∧ p < (799 + 1) ^ 2 :=
  ⟨639211, (lucas_prime 639211 12 [2, 3, 5, 11, 13, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_800 : ∃ p : ℕ, Nat.Prime p ∧ 800 * (800 + 1) < p ∧ p < (800 + 1) ^ 2 :=
  ⟨640837, (lucas_prime 640837 6 [2, 2, 3, 3, 7, 2543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_801 : ∃ p : ℕ, Nat.Prime p ∧ 801 * (801 + 1) < p ∧ p < (801 + 1) ^ 2 :=
  ⟨642403, (lucas_prime 642403 2 [2, 3, 3, 89, 401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_802 : ∃ p : ℕ, Nat.Prime p ∧ 802 * (802 + 1) < p ∧ p < (802 + 1) ^ 2 :=
  ⟨644009, (lucas_prime 644009 3 [2, 2, 2, 79, 1019] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_803 : ∃ p : ℕ, Nat.Prime p ∧ 803 * (803 + 1) < p ∧ p < (803 + 1) ^ 2 :=
  ⟨645629, (lucas_prime 645629 2 [2, 2, 161407] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_804 : ∃ p : ℕ, Nat.Prime p ∧ 804 * (804 + 1) < p ∧ p < (804 + 1) ^ 2 :=
  ⟨647261, (lucas_prime 647261 2 [2, 2, 5, 32363] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_805 : ∃ p : ℕ, Nat.Prime p ∧ 805 * (805 + 1) < p ∧ p < (805 + 1) ^ 2 :=
  ⟨648841, (lucas_prime 648841 13 [2, 2, 2, 3, 5, 5407] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_806 : ∃ p : ℕ, Nat.Prime p ∧ 806 * (806 + 1) < p ∧ p < (806 + 1) ^ 2 :=
  ⟨650449, (lucas_prime 650449 17 [2, 2, 2, 2, 3, 3, 4517] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_807 : ∃ p : ℕ, Nat.Prime p ∧ 807 * (807 + 1) < p ∧ p < (807 + 1) ^ 2 :=
  ⟨652063, (lucas_prime 652063 3 [2, 3, 108677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_808 : ∃ p : ℕ, Nat.Prime p ∧ 808 * (808 + 1) < p ∧ p < (808 + 1) ^ 2 :=
  ⟨653687, (lucas_prime 653687 5 [2, 11, 43, 691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_809 : ∃ p : ℕ, Nat.Prime p ∧ 809 * (809 + 1) < p ∧ p < (809 + 1) ^ 2 :=
  ⟨655301, (lucas_prime 655301 2 [2, 2, 5, 5, 6553] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_810 : ∃ p : ℕ, Nat.Prime p ∧ 810 * (810 + 1) < p ∧ p < (810 + 1) ^ 2 :=
  ⟨656917, (lucas_prime 656917 2 [2, 2, 3, 13, 4211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_811 : ∃ p : ℕ, Nat.Prime p ∧ 811 * (811 + 1) < p ∧ p < (811 + 1) ^ 2 :=
  ⟨658547, (lucas_prime 658547 2 [2, 7, 17, 2767] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_812 : ∃ p : ℕ, Nat.Prime p ∧ 812 * (812 + 1) < p ∧ p < (812 + 1) ^ 2 :=
  ⟨660157, (lucas_prime 660157 2 [2, 2, 3, 7, 29, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_813 : ∃ p : ℕ, Nat.Prime p ∧ 813 * (813 + 1) < p ∧ p < (813 + 1) ^ 2 :=
  ⟨661823, (lucas_prime 661823 7 [2, 7, 41, 1153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_814 : ∃ p : ℕ, Nat.Prime p ∧ 814 * (814 + 1) < p ∧ p < (814 + 1) ^ 2 :=
  ⟨663437, (lucas_prime 663437 2 [2, 2, 61, 2719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_815 : ∃ p : ℕ, Nat.Prime p ∧ 815 * (815 + 1) < p ∧ p < (815 + 1) ^ 2 :=
  ⟨665047, (lucas_prime 665047 3 [2, 3, 3, 36947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_816 : ∃ p : ℕ, Nat.Prime p ∧ 816 * (816 + 1) < p ∧ p < (816 + 1) ^ 2 :=
  ⟨666683, (lucas_prime 666683 2 [2, 333341] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_817 : ∃ p : ℕ, Nat.Prime p ∧ 817 * (817 + 1) < p ∧ p < (817 + 1) ^ 2 :=
  ⟨668347, (lucas_prime 668347 2 [2, 3, 7, 15913] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_818 : ∃ p : ℕ, Nat.Prime p ∧ 818 * (818 + 1) < p ∧ p < (818 + 1) ^ 2 :=
  ⟨669943, (lucas_prime 669943 6 [2, 3, 3, 7, 13, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_819 : ∃ p : ℕ, Nat.Prime p ∧ 819 * (819 + 1) < p ∧ p < (819 + 1) ^ 2 :=
  ⟨671581, (lucas_prime 671581 2 [2, 2, 3, 3, 5, 7, 13, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_820 : ∃ p : ℕ, Nat.Prime p ∧ 820 * (820 + 1) < p ∧ p < (820 + 1) ^ 2 :=
  ⟨673223, (lucas_prime 673223 5 [2, 11, 71, 431] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_821 : ∃ p : ℕ, Nat.Prime p ∧ 821 * (821 + 1) < p ∧ p < (821 + 1) ^ 2 :=
  ⟨674867, (lucas_prime 674867 2 [2, 17, 23, 863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_822 : ∃ p : ℕ, Nat.Prime p ∧ 822 * (822 + 1) < p ∧ p < (822 + 1) ^ 2 :=
  ⟨676523, (lucas_prime 676523 2 [2, 7, 11, 23, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_823 : ∃ p : ℕ, Nat.Prime p ∧ 823 * (823 + 1) < p ∧ p < (823 + 1) ^ 2 :=
  ⟨678157, (lucas_prime 678157 2 [2, 2, 3, 31, 1823] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_824 : ∃ p : ℕ, Nat.Prime p ∧ 824 * (824 + 1) < p ∧ p < (824 + 1) ^ 2 :=
  ⟨679807, (lucas_prime 679807 3 [2, 3, 3, 3, 12589] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_825 : ∃ p : ℕ, Nat.Prime p ∧ 825 * (825 + 1) < p ∧ p < (825 + 1) ^ 2 :=
  ⟨681451, (lucas_prime 681451 2 [2, 3, 5, 5, 7, 11, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_826 : ∃ p : ℕ, Nat.Prime p ∧ 826 * (826 + 1) < p ∧ p < (826 + 1) ^ 2 :=
  ⟨683119, (lucas_prime 683119 13 [2, 3, 3, 37951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_827 : ∃ p : ℕ, Nat.Prime p ∧ 827 * (827 + 1) < p ∧ p < (827 + 1) ^ 2 :=
  ⟨684757, (lucas_prime 684757 5 [2, 2, 3, 3, 23, 827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_828 : ∃ p : ℕ, Nat.Prime p ∧ 828 * (828 + 1) < p ∧ p < (828 + 1) ^ 2 :=
  ⟨686417, (lucas_prime 686417 3 [2, 2, 2, 2, 42901] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_829 : ∃ p : ℕ, Nat.Prime p ∧ 829 * (829 + 1) < p ∧ p < (829 + 1) ^ 2 :=
  ⟨688073, (lucas_prime 688073 5 [2, 2, 2, 7, 11, 1117] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_830 : ∃ p : ℕ, Nat.Prime p ∧ 830 * (830 + 1) < p ∧ p < (830 + 1) ^ 2 :=
  ⟨689761, (lucas_prime 689761 11 [2, 2, 2, 2, 2, 3, 3, 5, 479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_831 : ∃ p : ℕ, Nat.Prime p ∧ 831 * (831 + 1) < p ∧ p < (831 + 1) ^ 2 :=
  ⟨691399, (lucas_prime 691399 3 [2, 3, 3, 71, 541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_832 : ∃ p : ℕ, Nat.Prime p ∧ 832 * (832 + 1) < p ∧ p < (832 + 1) ^ 2 :=
  ⟨693061, (lucas_prime 693061 2 [2, 2, 3, 5, 11551] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_833 : ∃ p : ℕ, Nat.Prime p ∧ 833 * (833 + 1) < p ∧ p < (833 + 1) ^ 2 :=
  ⟨694747, (lucas_prime 694747 2 [2, 3, 3, 13, 2969] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_834 : ∃ p : ℕ, Nat.Prime p ∧ 834 * (834 + 1) < p ∧ p < (834 + 1) ^ 2 :=
  ⟨696403, (lucas_prime 696403 3 [2, 3, 3, 7, 5527] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_835 : ∃ p : ℕ, Nat.Prime p ∧ 835 * (835 + 1) < p ∧ p < (835 + 1) ^ 2 :=
  ⟨698077, (lucas_prime 698077 2 [2, 2, 3, 3, 19391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_836 : ∃ p : ℕ, Nat.Prime p ∧ 836 * (836 + 1) < p ∧ p < (836 + 1) ^ 2 :=
  ⟨699733, (lucas_prime 699733 2 [2, 2, 3, 3, 3, 11, 19, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_837 : ∃ p : ℕ, Nat.Prime p ∧ 837 * (837 + 1) < p ∧ p < (837 + 1) ^ 2 :=
  ⟨701413, (lucas_prime 701413 2 [2, 2, 3, 58451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_838 : ∃ p : ℕ, Nat.Prime p ∧ 838 * (838 + 1) < p ∧ p < (838 + 1) ^ 2 :=
  ⟨703117, (lucas_prime 703117 2 [2, 2, 3, 3, 19531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_839 : ∃ p : ℕ, Nat.Prime p ∧ 839 * (839 + 1) < p ∧ p < (839 + 1) ^ 2 :=
  ⟨704761, (lucas_prime 704761 19 [2, 2, 2, 3, 5, 7, 839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_840 : ∃ p : ℕ, Nat.Prime p ∧ 840 * (840 + 1) < p ∧ p < (840 + 1) ^ 2 :=
  ⟨706463, (lucas_prime 706463 5 [2, 373, 947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_841 : ∃ p : ℕ, Nat.Prime p ∧ 841 * (841 + 1) < p ∧ p < (841 + 1) ^ 2 :=
  ⟨708131, (lucas_prime 708131 2 [2, 5, 19, 3727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_842 : ∃ p : ℕ, Nat.Prime p ∧ 842 * (842 + 1) < p ∧ p < (842 + 1) ^ 2 :=
  ⟨709817, (lucas_prime 709817 3 [2, 2, 2, 83, 1069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_843 : ∃ p : ℕ, Nat.Prime p ∧ 843 * (843 + 1) < p ∧ p < (843 + 1) ^ 2 :=
  ⟨711497, (lucas_prime 711497 3 [2, 2, 2, 88937] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_844 : ∃ p : ℕ, Nat.Prime p ∧ 844 * (844 + 1) < p ∧ p < (844 + 1) ^ 2 :=
  ⟨713183, (lucas_prime 713183 5 [2, 356591] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_845 : ∃ p : ℕ, Nat.Prime p ∧ 845 * (845 + 1) < p ∧ p < (845 + 1) ^ 2 :=
  ⟨714881, (lucas_prime 714881 6 [2, 2, 2, 2, 2, 2, 2, 5, 1117] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_846 : ∃ p : ℕ, Nat.Prime p ∧ 846 * (846 + 1) < p ∧ p < (846 + 1) ^ 2 :=
  ⟨716563, (lucas_prime 716563 7 [2, 3, 3, 7, 11, 11, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_847 : ∃ p : ℕ, Nat.Prime p ∧ 847 * (847 + 1) < p ∧ p < (847 + 1) ^ 2 :=
  ⟨718259, (lucas_prime 718259 2 [2, 359129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_848 : ∃ p : ℕ, Nat.Prime p ∧ 848 * (848 + 1) < p ∧ p < (848 + 1) ^ 2 :=
  ⟨719959, (lucas_prime 719959 3 [2, 3, 119993] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_849 : ∃ p : ℕ, Nat.Prime p ∧ 849 * (849 + 1) < p ∧ p < (849 + 1) ^ 2 :=
  ⟨721661, (lucas_prime 721661 2 [2, 2, 5, 36083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_850 : ∃ p : ℕ, Nat.Prime p ∧ 850 * (850 + 1) < p ∧ p < (850 + 1) ^ 2 :=
  ⟨723353, (lucas_prime 723353 3 [2, 2, 2, 7, 12917] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_851 : ∃ p : ℕ, Nat.Prime p ∧ 851 * (851 + 1) < p ∧ p < (851 + 1) ^ 2 :=
  ⟨725057, (lucas_prime 725057 3 [2, 2, 2, 2, 2, 2, 11329] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_852 : ∃ p : ℕ, Nat.Prime p ∧ 852 * (852 + 1) < p ∧ p < (852 + 1) ^ 2 :=
  ⟨726779, (lucas_prime 726779 2 [2, 13, 27953] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_853 : ∃ p : ℕ, Nat.Prime p ∧ 853 * (853 + 1) < p ∧ p < (853 + 1) ^ 2 :=
  ⟨728471, (lucas_prime 728471 7 [2, 5, 97, 751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_854 : ∃ p : ℕ, Nat.Prime p ∧ 854 * (854 + 1) < p ∧ p < (854 + 1) ^ 2 :=
  ⟨730187, (lucas_prime 730187 2 [2, 331, 1103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_855 : ∃ p : ℕ, Nat.Prime p ∧ 855 * (855 + 1) < p ∧ p < (855 + 1) ^ 2 :=
  ⟨731881, (lucas_prime 731881 7 [2, 2, 2, 3, 3, 5, 19, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_856 : ∃ p : ℕ, Nat.Prime p ∧ 856 * (856 + 1) < p ∧ p < (856 + 1) ^ 2 :=
  ⟨733619, (lucas_prime 733619 2 [2, 17, 21577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_857 : ∃ p : ℕ, Nat.Prime p ∧ 857 * (857 + 1) < p ∧ p < (857 + 1) ^ 2 :=
  ⟨735307, (lucas_prime 735307 5 [2, 3, 11, 13, 857] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_858 : ∃ p : ℕ, Nat.Prime p ∧ 858 * (858 + 1) < p ∧ p < (858 + 1) ^ 2 :=
  ⟨737039, (lucas_prime 737039 7 [2, 401, 919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_859 : ∃ p : ℕ, Nat.Prime p ∧ 859 * (859 + 1) < p ∧ p < (859 + 1) ^ 2 :=
  ⟨738743, (lucas_prime 738743 5 [2, 37, 67, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_860 : ∃ p : ℕ, Nat.Prime p ∧ 860 * (860 + 1) < p ∧ p < (860 + 1) ^ 2 :=
  ⟨740461, (lucas_prime 740461 2 [2, 2, 3, 5, 7, 41, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_861 : ∃ p : ℕ, Nat.Prime p ∧ 861 * (861 + 1) < p ∧ p < (861 + 1) ^ 2 :=
  ⟨742193, (lucas_prime 742193 3 [2, 2, 2, 2, 11, 4217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_862 : ∃ p : ℕ, Nat.Prime p ∧ 862 * (862 + 1) < p ∧ p < (862 + 1) ^ 2 :=
  ⟨743917, (lucas_prime 743917 2 [2, 2, 3, 47, 1319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_863 : ∃ p : ℕ, Nat.Prime p ∧ 863 * (863 + 1) < p ∧ p < (863 + 1) ^ 2 :=
  ⟨745649, (lucas_prime 745649 3 [2, 2, 2, 2, 29, 1607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_864 : ∃ p : ℕ, Nat.Prime p ∧ 864 * (864 + 1) < p ∧ p < (864 + 1) ^ 2 :=
  ⟨747361, (lucas_prime 747361 7 [2, 2, 2, 2, 2, 3, 3, 3, 5, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_865 : ∃ p : ℕ, Nat.Prime p ∧ 865 * (865 + 1) < p ∧ p < (865 + 1) ^ 2 :=
  ⟨749093, (lucas_prime 749093 2 [2, 2, 187273] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_866 : ∃ p : ℕ, Nat.Prime p ∧ 866 * (866 + 1) < p ∧ p < (866 + 1) ^ 2 :=
  ⟨750829, (lucas_prime 750829 2 [2, 2, 3, 13, 4813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_867 : ∃ p : ℕ, Nat.Prime p ∧ 867 * (867 + 1) < p ∧ p < (867 + 1) ^ 2 :=
  ⟨752569, (lucas_prime 752569 7 [2, 2, 2, 3, 31357] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_868 : ∃ p : ℕ, Nat.Prime p ∧ 868 * (868 + 1) < p ∧ p < (868 + 1) ^ 2 :=
  ⟨754297, (lucas_prime 754297 10 [2, 2, 2, 3, 53, 593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_869 : ∃ p : ℕ, Nat.Prime p ∧ 869 * (869 + 1) < p ∧ p < (869 + 1) ^ 2 :=
  ⟨756043, (lucas_prime 756043 2 [2, 3, 7, 47, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_870 : ∃ p : ℕ, Nat.Prime p ∧ 870 * (870 + 1) < p ∧ p < (870 + 1) ^ 2 :=
  ⟨757793, (lucas_prime 757793 6 [2, 2, 2, 2, 2, 7, 17, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_871 : ∃ p : ℕ, Nat.Prime p ∧ 871 * (871 + 1) < p ∧ p < (871 + 1) ^ 2 :=
  ⟨759523, (lucas_prime 759523 2 [2, 3, 103, 1229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_872 : ∃ p : ℕ, Nat.Prime p ∧ 872 * (872 + 1) < p ∧ p < (872 + 1) ^ 2 :=
  ⟨761261, (lucas_prime 761261 3 [2, 2, 5, 17, 2239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_873 : ∃ p : ℕ, Nat.Prime p ∧ 873 * (873 + 1) < p ∧ p < (873 + 1) ^ 2 :=
  ⟨763013, (lucas_prime 763013 2 [2, 2, 190753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_874 : ∃ p : ℕ, Nat.Prime p ∧ 874 * (874 + 1) < p ∧ p < (874 + 1) ^ 2 :=
  ⟨764783, (lucas_prime 764783 5 [2, 382391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_875 : ∃ p : ℕ, Nat.Prime p ∧ 875 * (875 + 1) < p ∧ p < (875 + 1) ^ 2 :=
  ⟨766501, (lucas_prime 766501 6 [2, 2, 3, 5, 5, 5, 7, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_876 : ∃ p : ℕ, Nat.Prime p ∧ 876 * (876 + 1) < p ∧ p < (876 + 1) ^ 2 :=
  ⟨768259, (lucas_prime 768259 2 [2, 3, 3, 3, 41, 347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_877 : ∃ p : ℕ, Nat.Prime p ∧ 877 * (877 + 1) < p ∧ p < (877 + 1) ^ 2 :=
  ⟨770027, (lucas_prime 770027 2 [2, 385013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_878 : ∃ p : ℕ, Nat.Prime p ∧ 878 * (878 + 1) < p ∧ p < (878 + 1) ^ 2 :=
  ⟨771763, (lucas_prime 771763 2 [2, 3, 293, 439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_879 : ∃ p : ℕ, Nat.Prime p ∧ 879 * (879 + 1) < p ∧ p < (879 + 1) ^ 2 :=
  ⟨773533, (lucas_prime 773533 5 [2, 2, 3, 3, 21487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_880 : ∃ p : ℕ, Nat.Prime p ∧ 880 * (880 + 1) < p ∧ p < (880 + 1) ^ 2 :=
  ⟨775309, (lucas_prime 775309 10 [2, 2, 3, 64609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_881 : ∃ p : ℕ, Nat.Prime p ∧ 881 * (881 + 1) < p ∧ p < (881 + 1) ^ 2 :=
  ⟨777071, (lucas_prime 777071 7 [2, 5, 7, 17, 653] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_882 : ∃ p : ℕ, Nat.Prime p ∧ 882 * (882 + 1) < p ∧ p < (882 + 1) ^ 2 :=
  ⟨778819, (lucas_prime 778819 2 [2, 3, 129803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_883 : ∃ p : ℕ, Nat.Prime p ∧ 883 * (883 + 1) < p ∧ p < (883 + 1) ^ 2 :=
  ⟨780583, (lucas_prime 780583 11 [2, 3, 11, 11827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_884 : ∃ p : ℕ, Nat.Prime p ∧ 884 * (884 + 1) < p ∧ p < (884 + 1) ^ 2 :=
  ⟨782371, (lucas_prime 782371 7 [2, 3, 3, 5, 8693] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_885 : ∃ p : ℕ, Nat.Prime p ∧ 885 * (885 + 1) < p ∧ p < (885 + 1) ^ 2 :=
  ⟨784117, (lucas_prime 784117 2 [2, 2, 3, 3, 23, 947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_886 : ∃ p : ℕ, Nat.Prime p ∧ 886 * (886 + 1) < p ∧ p < (886 + 1) ^ 2 :=
  ⟨785903, (lucas_prime 785903 5 [2, 13, 167, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_887 : ∃ p : ℕ, Nat.Prime p ∧ 887 * (887 + 1) < p ∧ p < (887 + 1) ^ 2 :=
  ⟨787667, (lucas_prime 787667 2 [2, 11, 35803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_888 : ∃ p : ℕ, Nat.Prime p ∧ 888 * (888 + 1) < p ∧ p < (888 + 1) ^ 2 :=
  ⟨789443, (lucas_prime 789443 2 [2, 394721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_889 : ∃ p : ℕ, Nat.Prime p ∧ 889 * (889 + 1) < p ∧ p < (889 + 1) ^ 2 :=
  ⟨791227, (lucas_prime 791227 2 [2, 3, 3, 113, 389] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_890 : ∃ p : ℕ, Nat.Prime p ∧ 890 * (890 + 1) < p ∧ p < (890 + 1) ^ 2 :=
  ⟨792991, (lucas_prime 792991 6 [2, 3, 3, 3, 3, 5, 11, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_891 : ∃ p : ℕ, Nat.Prime p ∧ 891 * (891 + 1) < p ∧ p < (891 + 1) ^ 2 :=
  ⟨794779, (lucas_prime 794779 2 [2, 3, 31, 4273] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_892 : ∃ p : ℕ, Nat.Prime p ∧ 892 * (892 + 1) < p ∧ p < (892 + 1) ^ 2 :=
  ⟨796561, (lucas_prime 796561 7 [2, 2, 2, 2, 3, 5, 3319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_893 : ∃ p : ℕ, Nat.Prime p ∧ 893 * (893 + 1) < p ∧ p < (893 + 1) ^ 2 :=
  ⟨798373, (lucas_prime 798373 2 [2, 2, 3, 3, 67, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_894 : ∃ p : ℕ, Nat.Prime p ∧ 894 * (894 + 1) < p ∧ p < (894 + 1) ^ 2 :=
  ⟨800131, (lucas_prime 800131 3 [2, 3, 5, 149, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_895 : ∃ p : ℕ, Nat.Prime p ∧ 895 * (895 + 1) < p ∧ p < (895 + 1) ^ 2 :=
  ⟨801947, (lucas_prime 801947 2 [2, 83, 4831] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_896 : ∃ p : ℕ, Nat.Prime p ∧ 896 * (896 + 1) < p ∧ p < (896 + 1) ^ 2 :=
  ⟨803717, (lucas_prime 803717 2 [2, 2, 200929] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_897 : ∃ p : ℕ, Nat.Prime p ∧ 897 * (897 + 1) < p ∧ p < (897 + 1) ^ 2 :=
  ⟨805507, (lucas_prime 805507 2 [2, 3, 13, 23, 449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_898 : ∃ p : ℕ, Nat.Prime p ∧ 898 * (898 + 1) < p ∧ p < (898 + 1) ^ 2 :=
  ⟨807337, (lucas_prime 807337 5 [2, 2, 2, 3, 3, 11213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_899 : ∃ p : ℕ, Nat.Prime p ∧ 899 * (899 + 1) < p ∧ p < (899 + 1) ^ 2 :=
  ⟨809101, (lucas_prime 809101 7 [2, 2, 3, 3, 5, 5, 29, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_900 : ∃ p : ℕ, Nat.Prime p ∧ 900 * (900 + 1) < p ∧ p < (900 + 1) ^ 2 :=
  ⟨810907, (lucas_prime 810907 2 [2, 3, 135151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_751_775 (k : ℕ) (hlo : 751 ≤ k) (hhi : k ≤ 775) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (k : ℕ) (hlo : 776 ≤ k) (hhi : k ≤ 800) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
private theorem block_801_825 (k : ℕ) (hlo : 801 ≤ k) (hhi : k ≤ 825) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
private theorem block_826_850 (k : ℕ) (hlo : 826 ≤ k) (hhi : k ≤ 850) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
private theorem block_851_875 (k : ℕ) (hlo : 851 ≤ k) (hhi : k ≤ 875) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (k : ℕ) (hlo : 876 ≤ k) (hhi : k ≤ 900) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900

private theorem of_range (k : ℕ) (hlo : 751 ≤ k) (hN : k ≤ 900) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 776 with h776 | h776
  · exact block_751_775 k hlo (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge k 801 with h801 | h801
  · exact block_776_800 k h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge k 826 with h826 | h826
  · exact block_801_825 k h801 (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge k 851 with h851 | h851
  · exact block_826_850 k h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge k 876 with h876 | h876
  · exact block_851_875 k h851 (Nat.lt_succ_iff.mp h876) h0
  exact block_876_900 k h876 hN h0

def H1 : Prop := ∀ k : ℕ, 750 < k → k ≤ 900 → (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 900 < k → (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 751 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 900
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
