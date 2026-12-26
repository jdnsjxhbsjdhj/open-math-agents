import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083382.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 980 (cases in [831, 980]). -/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_831 : ∃ p : ℕ, p.Prime ∧ (831 - 1) * 831 < p ∧ p < 831 * 831 :=
  ⟨689761, (lucas_prime 689761 11 [2, 2, 2, 2, 2, 3, 3, 5, 479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_832 : ∃ p : ℕ, p.Prime ∧ (832 - 1) * 832 < p ∧ p < 832 * 832 :=
  ⟨691399, (lucas_prime 691399 3 [2, 3, 3, 71, 541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_833 : ∃ p : ℕ, p.Prime ∧ (833 - 1) * 833 < p ∧ p < 833 * 833 :=
  ⟨693061, (lucas_prime 693061 2 [2, 2, 3, 5, 11551] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_834 : ∃ p : ℕ, p.Prime ∧ (834 - 1) * 834 < p ∧ p < 834 * 834 :=
  ⟨694747, (lucas_prime 694747 2 [2, 3, 3, 13, 2969] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_835 : ∃ p : ℕ, p.Prime ∧ (835 - 1) * 835 < p ∧ p < 835 * 835 :=
  ⟨696403, (lucas_prime 696403 3 [2, 3, 3, 7, 5527] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_836 : ∃ p : ℕ, p.Prime ∧ (836 - 1) * 836 < p ∧ p < 836 * 836 :=
  ⟨698077, (lucas_prime 698077 2 [2, 2, 3, 3, 19391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_837 : ∃ p : ℕ, p.Prime ∧ (837 - 1) * 837 < p ∧ p < 837 * 837 :=
  ⟨699733, (lucas_prime 699733 2 [2, 2, 3, 3, 3, 11, 19, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_838 : ∃ p : ℕ, p.Prime ∧ (838 - 1) * 838 < p ∧ p < 838 * 838 :=
  ⟨701413, (lucas_prime 701413 2 [2, 2, 3, 58451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_839 : ∃ p : ℕ, p.Prime ∧ (839 - 1) * 839 < p ∧ p < 839 * 839 :=
  ⟨703117, (lucas_prime 703117 2 [2, 2, 3, 3, 19531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_840 : ∃ p : ℕ, p.Prime ∧ (840 - 1) * 840 < p ∧ p < 840 * 840 :=
  ⟨704761, (lucas_prime 704761 19 [2, 2, 2, 3, 5, 7, 839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_841 : ∃ p : ℕ, p.Prime ∧ (841 - 1) * 841 < p ∧ p < 841 * 841 :=
  ⟨706463, (lucas_prime 706463 5 [2, 373, 947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_842 : ∃ p : ℕ, p.Prime ∧ (842 - 1) * 842 < p ∧ p < 842 * 842 :=
  ⟨708131, (lucas_prime 708131 2 [2, 5, 19, 3727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_843 : ∃ p : ℕ, p.Prime ∧ (843 - 1) * 843 < p ∧ p < 843 * 843 :=
  ⟨709817, (lucas_prime 709817 3 [2, 2, 2, 83, 1069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_844 : ∃ p : ℕ, p.Prime ∧ (844 - 1) * 844 < p ∧ p < 844 * 844 :=
  ⟨711497, (lucas_prime 711497 3 [2, 2, 2, 88937] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_845 : ∃ p : ℕ, p.Prime ∧ (845 - 1) * 845 < p ∧ p < 845 * 845 :=
  ⟨713183, (lucas_prime 713183 5 [2, 356591] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_846 : ∃ p : ℕ, p.Prime ∧ (846 - 1) * 846 < p ∧ p < 846 * 846 :=
  ⟨714881, (lucas_prime 714881 6 [2, 2, 2, 2, 2, 2, 2, 5, 1117] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_847 : ∃ p : ℕ, p.Prime ∧ (847 - 1) * 847 < p ∧ p < 847 * 847 :=
  ⟨716563, (lucas_prime 716563 7 [2, 3, 3, 7, 11, 11, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_848 : ∃ p : ℕ, p.Prime ∧ (848 - 1) * 848 < p ∧ p < 848 * 848 :=
  ⟨718259, (lucas_prime 718259 2 [2, 359129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_849 : ∃ p : ℕ, p.Prime ∧ (849 - 1) * 849 < p ∧ p < 849 * 849 :=
  ⟨719959, (lucas_prime 719959 3 [2, 3, 119993] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_850 : ∃ p : ℕ, p.Prime ∧ (850 - 1) * 850 < p ∧ p < 850 * 850 :=
  ⟨721661, (lucas_prime 721661 2 [2, 2, 5, 36083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_851 : ∃ p : ℕ, p.Prime ∧ (851 - 1) * 851 < p ∧ p < 851 * 851 :=
  ⟨723353, (lucas_prime 723353 3 [2, 2, 2, 7, 12917] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_852 : ∃ p : ℕ, p.Prime ∧ (852 - 1) * 852 < p ∧ p < 852 * 852 :=
  ⟨725057, (lucas_prime 725057 3 [2, 2, 2, 2, 2, 2, 11329] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_853 : ∃ p : ℕ, p.Prime ∧ (853 - 1) * 853 < p ∧ p < 853 * 853 :=
  ⟨726779, (lucas_prime 726779 2 [2, 13, 27953] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_854 : ∃ p : ℕ, p.Prime ∧ (854 - 1) * 854 < p ∧ p < 854 * 854 :=
  ⟨728471, (lucas_prime 728471 7 [2, 5, 97, 751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_855 : ∃ p : ℕ, p.Prime ∧ (855 - 1) * 855 < p ∧ p < 855 * 855 :=
  ⟨730187, (lucas_prime 730187 2 [2, 331, 1103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_856 : ∃ p : ℕ, p.Prime ∧ (856 - 1) * 856 < p ∧ p < 856 * 856 :=
  ⟨731881, (lucas_prime 731881 7 [2, 2, 2, 3, 3, 5, 19, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_857 : ∃ p : ℕ, p.Prime ∧ (857 - 1) * 857 < p ∧ p < 857 * 857 :=
  ⟨733619, (lucas_prime 733619 2 [2, 17, 21577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_858 : ∃ p : ℕ, p.Prime ∧ (858 - 1) * 858 < p ∧ p < 858 * 858 :=
  ⟨735307, (lucas_prime 735307 5 [2, 3, 11, 13, 857] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_859 : ∃ p : ℕ, p.Prime ∧ (859 - 1) * 859 < p ∧ p < 859 * 859 :=
  ⟨737039, (lucas_prime 737039 7 [2, 401, 919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_860 : ∃ p : ℕ, p.Prime ∧ (860 - 1) * 860 < p ∧ p < 860 * 860 :=
  ⟨738743, (lucas_prime 738743 5 [2, 37, 67, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_861 : ∃ p : ℕ, p.Prime ∧ (861 - 1) * 861 < p ∧ p < 861 * 861 :=
  ⟨740461, (lucas_prime 740461 2 [2, 2, 3, 5, 7, 41, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_862 : ∃ p : ℕ, p.Prime ∧ (862 - 1) * 862 < p ∧ p < 862 * 862 :=
  ⟨742193, (lucas_prime 742193 3 [2, 2, 2, 2, 11, 4217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_863 : ∃ p : ℕ, p.Prime ∧ (863 - 1) * 863 < p ∧ p < 863 * 863 :=
  ⟨743917, (lucas_prime 743917 2 [2, 2, 3, 47, 1319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_864 : ∃ p : ℕ, p.Prime ∧ (864 - 1) * 864 < p ∧ p < 864 * 864 :=
  ⟨745649, (lucas_prime 745649 3 [2, 2, 2, 2, 29, 1607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_865 : ∃ p : ℕ, p.Prime ∧ (865 - 1) * 865 < p ∧ p < 865 * 865 :=
  ⟨747361, (lucas_prime 747361 7 [2, 2, 2, 2, 2, 3, 3, 3, 5, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_866 : ∃ p : ℕ, p.Prime ∧ (866 - 1) * 866 < p ∧ p < 866 * 866 :=
  ⟨749093, (lucas_prime 749093 2 [2, 2, 187273] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_867 : ∃ p : ℕ, p.Prime ∧ (867 - 1) * 867 < p ∧ p < 867 * 867 :=
  ⟨750829, (lucas_prime 750829 2 [2, 2, 3, 13, 4813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_868 : ∃ p : ℕ, p.Prime ∧ (868 - 1) * 868 < p ∧ p < 868 * 868 :=
  ⟨752569, (lucas_prime 752569 7 [2, 2, 2, 3, 31357] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_869 : ∃ p : ℕ, p.Prime ∧ (869 - 1) * 869 < p ∧ p < 869 * 869 :=
  ⟨754297, (lucas_prime 754297 10 [2, 2, 2, 3, 53, 593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_870 : ∃ p : ℕ, p.Prime ∧ (870 - 1) * 870 < p ∧ p < 870 * 870 :=
  ⟨756043, (lucas_prime 756043 2 [2, 3, 7, 47, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_871 : ∃ p : ℕ, p.Prime ∧ (871 - 1) * 871 < p ∧ p < 871 * 871 :=
  ⟨757793, (lucas_prime 757793 6 [2, 2, 2, 2, 2, 7, 17, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_872 : ∃ p : ℕ, p.Prime ∧ (872 - 1) * 872 < p ∧ p < 872 * 872 :=
  ⟨759523, (lucas_prime 759523 2 [2, 3, 103, 1229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_873 : ∃ p : ℕ, p.Prime ∧ (873 - 1) * 873 < p ∧ p < 873 * 873 :=
  ⟨761261, (lucas_prime 761261 3 [2, 2, 5, 17, 2239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_874 : ∃ p : ℕ, p.Prime ∧ (874 - 1) * 874 < p ∧ p < 874 * 874 :=
  ⟨763013, (lucas_prime 763013 2 [2, 2, 190753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_875 : ∃ p : ℕ, p.Prime ∧ (875 - 1) * 875 < p ∧ p < 875 * 875 :=
  ⟨764783, (lucas_prime 764783 5 [2, 382391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_876 : ∃ p : ℕ, p.Prime ∧ (876 - 1) * 876 < p ∧ p < 876 * 876 :=
  ⟨766501, (lucas_prime 766501 6 [2, 2, 3, 5, 5, 5, 7, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_877 : ∃ p : ℕ, p.Prime ∧ (877 - 1) * 877 < p ∧ p < 877 * 877 :=
  ⟨768259, (lucas_prime 768259 2 [2, 3, 3, 3, 41, 347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_878 : ∃ p : ℕ, p.Prime ∧ (878 - 1) * 878 < p ∧ p < 878 * 878 :=
  ⟨770027, (lucas_prime 770027 2 [2, 385013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_879 : ∃ p : ℕ, p.Prime ∧ (879 - 1) * 879 < p ∧ p < 879 * 879 :=
  ⟨771763, (lucas_prime 771763 2 [2, 3, 293, 439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_880 : ∃ p : ℕ, p.Prime ∧ (880 - 1) * 880 < p ∧ p < 880 * 880 :=
  ⟨773533, (lucas_prime 773533 5 [2, 2, 3, 3, 21487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_881 : ∃ p : ℕ, p.Prime ∧ (881 - 1) * 881 < p ∧ p < 881 * 881 :=
  ⟨775309, (lucas_prime 775309 10 [2, 2, 3, 64609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_882 : ∃ p : ℕ, p.Prime ∧ (882 - 1) * 882 < p ∧ p < 882 * 882 :=
  ⟨777071, (lucas_prime 777071 7 [2, 5, 7, 17, 653] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_883 : ∃ p : ℕ, p.Prime ∧ (883 - 1) * 883 < p ∧ p < 883 * 883 :=
  ⟨778819, (lucas_prime 778819 2 [2, 3, 129803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_884 : ∃ p : ℕ, p.Prime ∧ (884 - 1) * 884 < p ∧ p < 884 * 884 :=
  ⟨780583, (lucas_prime 780583 11 [2, 3, 11, 11827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_885 : ∃ p : ℕ, p.Prime ∧ (885 - 1) * 885 < p ∧ p < 885 * 885 :=
  ⟨782371, (lucas_prime 782371 7 [2, 3, 3, 5, 8693] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_886 : ∃ p : ℕ, p.Prime ∧ (886 - 1) * 886 < p ∧ p < 886 * 886 :=
  ⟨784117, (lucas_prime 784117 2 [2, 2, 3, 3, 23, 947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_887 : ∃ p : ℕ, p.Prime ∧ (887 - 1) * 887 < p ∧ p < 887 * 887 :=
  ⟨785903, (lucas_prime 785903 5 [2, 13, 167, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_888 : ∃ p : ℕ, p.Prime ∧ (888 - 1) * 888 < p ∧ p < 888 * 888 :=
  ⟨787667, (lucas_prime 787667 2 [2, 11, 35803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_889 : ∃ p : ℕ, p.Prime ∧ (889 - 1) * 889 < p ∧ p < 889 * 889 :=
  ⟨789443, (lucas_prime 789443 2 [2, 394721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_890 : ∃ p : ℕ, p.Prime ∧ (890 - 1) * 890 < p ∧ p < 890 * 890 :=
  ⟨791227, (lucas_prime 791227 2 [2, 3, 3, 113, 389] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_891 : ∃ p : ℕ, p.Prime ∧ (891 - 1) * 891 < p ∧ p < 891 * 891 :=
  ⟨792991, (lucas_prime 792991 6 [2, 3, 3, 3, 3, 5, 11, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_892 : ∃ p : ℕ, p.Prime ∧ (892 - 1) * 892 < p ∧ p < 892 * 892 :=
  ⟨794779, (lucas_prime 794779 2 [2, 3, 31, 4273] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_893 : ∃ p : ℕ, p.Prime ∧ (893 - 1) * 893 < p ∧ p < 893 * 893 :=
  ⟨796561, (lucas_prime 796561 7 [2, 2, 2, 2, 3, 5, 3319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_894 : ∃ p : ℕ, p.Prime ∧ (894 - 1) * 894 < p ∧ p < 894 * 894 :=
  ⟨798373, (lucas_prime 798373 2 [2, 2, 3, 3, 67, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_895 : ∃ p : ℕ, p.Prime ∧ (895 - 1) * 895 < p ∧ p < 895 * 895 :=
  ⟨800131, (lucas_prime 800131 3 [2, 3, 5, 149, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_896 : ∃ p : ℕ, p.Prime ∧ (896 - 1) * 896 < p ∧ p < 896 * 896 :=
  ⟨801947, (lucas_prime 801947 2 [2, 83, 4831] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_897 : ∃ p : ℕ, p.Prime ∧ (897 - 1) * 897 < p ∧ p < 897 * 897 :=
  ⟨803717, (lucas_prime 803717 2 [2, 2, 200929] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_898 : ∃ p : ℕ, p.Prime ∧ (898 - 1) * 898 < p ∧ p < 898 * 898 :=
  ⟨805507, (lucas_prime 805507 2 [2, 3, 13, 23, 449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_899 : ∃ p : ℕ, p.Prime ∧ (899 - 1) * 899 < p ∧ p < 899 * 899 :=
  ⟨807337, (lucas_prime 807337 5 [2, 2, 2, 3, 3, 11213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_900 : ∃ p : ℕ, p.Prime ∧ (900 - 1) * 900 < p ∧ p < 900 * 900 :=
  ⟨809101, (lucas_prime 809101 7 [2, 2, 3, 3, 5, 5, 29, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_901 : ∃ p : ℕ, p.Prime ∧ (901 - 1) * 901 < p ∧ p < 901 * 901 :=
  ⟨810907, (lucas_prime 810907 2 [2, 3, 135151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_902 : ∃ p : ℕ, p.Prime ∧ (902 - 1) * 902 < p ∧ p < 902 * 902 :=
  ⟨812711, (lucas_prime 812711 7 [2, 5, 67, 1213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_903 : ∃ p : ℕ, p.Prime ∧ (903 - 1) * 903 < p ∧ p < 903 * 903 :=
  ⟨814531, (lucas_prime 814531 3 [2, 3, 5, 19, 1429] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_904 : ∃ p : ℕ, p.Prime ∧ (904 - 1) * 904 < p ∧ p < 904 * 904 :=
  ⟨816317, (lucas_prime 816317 2 [2, 2, 19, 23, 467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_905 : ∃ p : ℕ, p.Prime ∧ (905 - 1) * 905 < p ∧ p < 905 * 905 :=
  ⟨818123, (lucas_prime 818123 2 [2, 107, 3823] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_906 : ∃ p : ℕ, p.Prime ∧ (906 - 1) * 906 < p ∧ p < 906 * 906 :=
  ⟨819937, (lucas_prime 819937 5 [2, 2, 2, 2, 2, 3, 3, 3, 13, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_907 : ∃ p : ℕ, p.Prime ∧ (907 - 1) * 907 < p ∧ p < 907 * 907 :=
  ⟨821747, (lucas_prime 821747 2 [2, 17, 24169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_908 : ∃ p : ℕ, p.Prime ∧ (908 - 1) * 908 < p ∧ p < 908 * 908 :=
  ⟨823573, (lucas_prime 823573 2 [2, 2, 3, 3, 22877] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_909 : ∃ p : ℕ, p.Prime ∧ (909 - 1) * 909 < p ∧ p < 909 * 909 :=
  ⟨825389, (lucas_prime 825389 2 [2, 2, 206347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_910 : ∃ p : ℕ, p.Prime ∧ (910 - 1) * 910 < p ∧ p < 910 * 910 :=
  ⟨827213, (lucas_prime 827213 2 [2, 2, 206803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_911 : ∃ p : ℕ, p.Prime ∧ (911 - 1) * 911 < p ∧ p < 911 * 911 :=
  ⟨829013, (lucas_prime 829013 2 [2, 2, 23, 9011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_912 : ∃ p : ℕ, p.Prime ∧ (912 - 1) * 912 < p ∧ p < 912 * 912 :=
  ⟨830833, (lucas_prime 830833 15 [2, 2, 2, 2, 3, 19, 911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_913 : ∃ p : ℕ, p.Prime ∧ (913 - 1) * 913 < p ∧ p < 913 * 913 :=
  ⟨832673, (lucas_prime 832673 3 [2, 2, 2, 2, 2, 26021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_914 : ∃ p : ℕ, p.Prime ∧ (914 - 1) * 914 < p ∧ p < 914 * 914 :=
  ⟨834487, (lucas_prime 834487 3 [2, 3, 23, 6047] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_915 : ∃ p : ℕ, p.Prime ∧ (915 - 1) * 915 < p ∧ p < 915 * 915 :=
  ⟨836317, (lucas_prime 836317 2 [2, 2, 3, 3, 13, 1787] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_916 : ∃ p : ℕ, p.Prime ∧ (916 - 1) * 916 < p ∧ p < 916 * 916 :=
  ⟨838141, (lucas_prime 838141 2 [2, 2, 3, 5, 61, 229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_917 : ∃ p : ℕ, p.Prime ∧ (917 - 1) * 917 < p ∧ p < 917 * 917 :=
  ⟨839981, (lucas_prime 839981 3 [2, 2, 5, 41999] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_918 : ∃ p : ℕ, p.Prime ∧ (918 - 1) * 918 < p ∧ p < 918 * 918 :=
  ⟨841849, (lucas_prime 841849 22 [2, 2, 2, 3, 7, 5011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_919 : ∃ p : ℕ, p.Prime ∧ (919 - 1) * 919 < p ∧ p < 919 * 919 :=
  ⟨843643, (lucas_prime 843643 13 [2, 3, 3, 3, 17, 919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_920 : ∃ p : ℕ, p.Prime ∧ (920 - 1) * 920 < p ∧ p < 920 * 920 :=
  ⟨845489, (lucas_prime 845489 3 [2, 2, 2, 2, 7, 7549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_921 : ∃ p : ℕ, p.Prime ∧ (921 - 1) * 921 < p ∧ p < 921 * 921 :=
  ⟨847321, (lucas_prime 847321 7 [2, 2, 2, 3, 5, 23, 307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_922 : ∃ p : ℕ, p.Prime ∧ (922 - 1) * 922 < p ∧ p < 922 * 922 :=
  ⟨849179, (lucas_prime 849179 2 [2, 11, 11, 11, 11, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_923 : ∃ p : ℕ, p.Prime ∧ (923 - 1) * 923 < p ∧ p < 923 * 923 :=
  ⟨851009, (lucas_prime 851009 3 [2, 2, 2, 2, 2, 2, 13297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_924 : ∃ p : ℕ, p.Prime ∧ (924 - 1) * 924 < p ∧ p < 924 * 924 :=
  ⟨852857, (lucas_prime 852857 3 [2, 2, 2, 17, 6271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_925 : ∃ p : ℕ, p.Prime ∧ (925 - 1) * 925 < p ∧ p < 925 * 925 :=
  ⟨854713, (lucas_prime 854713 5 [2, 2, 2, 3, 3, 3, 3, 1319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_926 : ∃ p : ℕ, p.Prime ∧ (926 - 1) * 926 < p ∧ p < 926 * 926 :=
  ⟨856553, (lucas_prime 856553 3 [2, 2, 2, 107069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_927 : ∃ p : ℕ, p.Prime ∧ (927 - 1) * 927 < p ∧ p < 927 * 927 :=
  ⟨858427, (lucas_prime 858427 5 [2, 3, 173, 827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_928 : ∃ p : ℕ, p.Prime ∧ (928 - 1) * 928 < p ∧ p < 928 * 928 :=
  ⟨860257, (lucas_prime 860257 5 [2, 2, 2, 2, 2, 3, 3, 29, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_929 : ∃ p : ℕ, p.Prime ∧ (929 - 1) * 929 < p ∧ p < 929 * 929 :=
  ⟨862117, (lucas_prime 862117 14 [2, 2, 3, 71843] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_930 : ∃ p : ℕ, p.Prime ∧ (930 - 1) * 930 < p ∧ p < 930 * 930 :=
  ⟨863983, (lucas_prime 863983 3 [2, 3, 3, 7, 6857] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_931 : ∃ p : ℕ, p.Prime ∧ (931 - 1) * 931 < p ∧ p < 931 * 931 :=
  ⟨865847, (lucas_prime 865847 5 [2, 432923] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_932 : ∃ p : ℕ, p.Prime ∧ (932 - 1) * 932 < p ∧ p < 932 * 932 :=
  ⟨867701, (lucas_prime 867701 2 [2, 2, 5, 5, 8677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_933 : ∃ p : ℕ, p.Prime ∧ (933 - 1) * 933 < p ∧ p < 933 * 933 :=
  ⟨869563, (lucas_prime 869563 2 [2, 3, 3, 3, 16103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_934 : ∃ p : ℕ, p.Prime ∧ (934 - 1) * 934 < p ∧ p < 934 * 934 :=
  ⟨871439, (lucas_prime 871439 7 [2, 43, 10133] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_935 : ∃ p : ℕ, p.Prime ∧ (935 - 1) * 935 < p ∧ p < 935 * 935 :=
  ⟨873293, (lucas_prime 873293 2 [2, 2, 7, 31189] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_936 : ∃ p : ℕ, p.Prime ∧ (936 - 1) * 936 < p ∧ p < 936 * 936 :=
  ⟨875183, (lucas_prime 875183 7 [2, 7, 11, 5683] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_937 : ∃ p : ℕ, p.Prime ∧ (937 - 1) * 937 < p ∧ p < 937 * 937 :=
  ⟨877043, (lucas_prime 877043 2 [2, 438521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_938 : ∃ p : ℕ, p.Prime ∧ (938 - 1) * 938 < p ∧ p < 938 * 938 :=
  ⟨878929, (lucas_prime 878929 19 [2, 2, 2, 2, 3, 18311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_939 : ∃ p : ℕ, p.Prime ∧ (939 - 1) * 939 < p ∧ p < 939 * 939 :=
  ⟨880793, (lucas_prime 880793 3 [2, 2, 2, 11, 10009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_940 : ∃ p : ℕ, p.Prime ∧ (940 - 1) * 940 < p ∧ p < 940 * 940 :=
  ⟨882697, (lucas_prime 882697 11 [2, 2, 2, 3, 36779] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_941 : ∃ p : ℕ, p.Prime ∧ (941 - 1) * 941 < p ∧ p < 941 * 941 :=
  ⟨884573, (lucas_prime 884573 2 [2, 2, 13, 17011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_942 : ∃ p : ℕ, p.Prime ∧ (942 - 1) * 942 < p ∧ p < 942 * 942 :=
  ⟨886427, (lucas_prime 886427 2 [2, 19, 23327] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_943 : ∃ p : ℕ, p.Prime ∧ (943 - 1) * 943 < p ∧ p < 943 * 943 :=
  ⟨888313, (lucas_prime 888313 7 [2, 2, 2, 3, 37013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_944 : ∃ p : ℕ, p.Prime ∧ (944 - 1) * 944 < p ∧ p < 944 * 944 :=
  ⟨890221, (lucas_prime 890221 7 [2, 2, 3, 5, 37, 401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_945 : ∃ p : ℕ, p.Prime ∧ (945 - 1) * 945 < p ∧ p < 945 * 945 :=
  ⟨892091, (lucas_prime 892091 2 [2, 5, 89209] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_946 : ∃ p : ℕ, p.Prime ∧ (946 - 1) * 946 < p ∧ p < 946 * 946 :=
  ⟨893989, (lucas_prime 893989 6 [2, 2, 3, 3, 19, 1307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_947 : ∃ p : ℕ, p.Prime ∧ (947 - 1) * 947 < p ∧ p < 947 * 947 :=
  ⟨895879, (lucas_prime 895879 3 [2, 3, 3, 71, 701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_948 : ∃ p : ℕ, p.Prime ∧ (948 - 1) * 948 < p ∧ p < 948 * 948 :=
  ⟨897779, (lucas_prime 897779 2 [2, 7, 7, 9161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_949 : ∃ p : ℕ, p.Prime ∧ (949 - 1) * 949 < p ∧ p < 949 * 949 :=
  ⟨899659, (lucas_prime 899659 2 [2, 3, 3, 151, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_950 : ∃ p : ℕ, p.Prime ∧ (950 - 1) * 950 < p ∧ p < 950 * 950 :=
  ⟨901567, (lucas_prime 901567 5 [2, 3, 3, 50087] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_951 : ∃ p : ℕ, p.Prime ∧ (951 - 1) * 951 < p ∧ p < 951 * 951 :=
  ⟨903451, (lucas_prime 903451 2 [2, 3, 5, 5, 19, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_952 : ∃ p : ℕ, p.Prime ∧ (952 - 1) * 952 < p ∧ p < 952 * 952 :=
  ⟨905381, (lucas_prime 905381 2 [2, 2, 5, 7, 29, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_953 : ∃ p : ℕ, p.Prime ∧ (953 - 1) * 953 < p ∧ p < 953 * 953 :=
  ⟨907259, (lucas_prime 907259 2 [2, 11, 11, 23, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_954 : ∃ p : ℕ, p.Prime ∧ (954 - 1) * 954 < p ∧ p < 954 * 954 :=
  ⟨909173, (lucas_prime 909173 2 [2, 2, 11, 20663] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_955 : ∃ p : ℕ, p.Prime ∧ (955 - 1) * 955 < p ∧ p < 955 * 955 :=
  ⟨911077, (lucas_prime 911077 5 [2, 2, 3, 23, 3301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_956 : ∃ p : ℕ, p.Prime ∧ (956 - 1) * 956 < p ∧ p < 956 * 956 :=
  ⟨912991, (lucas_prime 912991 6 [2, 3, 5, 13, 2341] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_957 : ∃ p : ℕ, p.Prime ∧ (957 - 1) * 957 < p ∧ p < 957 * 957 :=
  ⟨914897, (lucas_prime 914897 3 [2, 2, 2, 2, 211, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_958 : ∃ p : ℕ, p.Prime ∧ (958 - 1) * 958 < p ∧ p < 958 * 958 :=
  ⟨916831, (lucas_prime 916831 6 [2, 3, 3, 5, 61, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_959 : ∃ p : ℕ, p.Prime ∧ (959 - 1) * 959 < p ∧ p < 959 * 959 :=
  ⟨918733, (lucas_prime 918733 2 [2, 2, 3, 76561] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_960 : ∃ p : ℕ, p.Prime ∧ (960 - 1) * 960 < p ∧ p < 960 * 960 :=
  ⟨920641, (lucas_prime 920641 23 [2, 2, 2, 2, 2, 2, 3, 5, 7, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_961 : ∃ p : ℕ, p.Prime ∧ (961 - 1) * 961 < p ∧ p < 961 * 961 :=
  ⟨922561, (lucas_prime 922561 7 [2, 2, 2, 2, 2, 2, 3, 5, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_962 : ∃ p : ℕ, p.Prime ∧ (962 - 1) * 962 < p ∧ p < 962 * 962 :=
  ⟨924493, (lucas_prime 924493 5 [2, 2, 3, 77041] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_963 : ∃ p : ℕ, p.Prime ∧ (963 - 1) * 963 < p ∧ p < 963 * 963 :=
  ⟨926411, (lucas_prime 926411 2 [2, 5, 92641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_964 : ∃ p : ℕ, p.Prime ∧ (964 - 1) * 964 < p ∧ p < 964 * 964 :=
  ⟨928337, (lucas_prime 928337 3 [2, 2, 2, 2, 17, 3413] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_965 : ∃ p : ℕ, p.Prime ∧ (965 - 1) * 965 < p ∧ p < 965 * 965 :=
  ⟨930269, (lucas_prime 930269 2 [2, 2, 232567] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_966 : ∃ p : ℕ, p.Prime ∧ (966 - 1) * 966 < p ∧ p < 966 * 966 :=
  ⟨932203, (lucas_prime 932203 5 [2, 3, 3, 3, 61, 283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_967 : ∃ p : ℕ, p.Prime ∧ (967 - 1) * 967 < p ∧ p < 967 * 967 :=
  ⟨934127, (lucas_prime 934127 5 [2, 467063] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_968 : ∃ p : ℕ, p.Prime ∧ (968 - 1) * 968 < p ∧ p < 968 * 968 :=
  ⟨936097, (lucas_prime 936097 5 [2, 2, 2, 2, 2, 3, 7, 7, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_969 : ∃ p : ℕ, p.Prime ∧ (969 - 1) * 969 < p ∧ p < 969 * 969 :=
  ⟨938017, (lucas_prime 938017 5 [2, 2, 2, 2, 2, 3, 3, 3257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_970 : ∃ p : ℕ, p.Prime ∧ (970 - 1) * 970 < p ∧ p < 970 * 970 :=
  ⟨939931, (lucas_prime 939931 3 [2, 3, 5, 17, 19, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_971 : ∃ p : ℕ, p.Prime ∧ (971 - 1) * 971 < p ∧ p < 971 * 971 :=
  ⟨941879, (lucas_prime 941879 7 [2, 7, 7, 7, 1373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_972 : ∃ p : ℕ, p.Prime ∧ (972 - 1) * 972 < p ∧ p < 972 * 972 :=
  ⟨943819, (lucas_prime 943819 2 [2, 3, 157303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_973 : ∃ p : ℕ, p.Prime ∧ (973 - 1) * 973 < p ∧ p < 973 * 973 :=
  ⟨945767, (lucas_prime 945767 5 [2, 472883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_974 : ∃ p : ℕ, p.Prime ∧ (974 - 1) * 974 < p ∧ p < 974 * 974 :=
  ⟨947707, (lucas_prime 947707 2 [2, 3, 157951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_975 : ∃ p : ℕ, p.Prime ∧ (975 - 1) * 975 < p ∧ p < 975 * 975 :=
  ⟨949651, (lucas_prime 949651 2 [2, 3, 5, 5, 13, 487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_976 : ∃ p : ℕ, p.Prime ∧ (976 - 1) * 976 < p ∧ p < 976 * 976 :=
  ⟨951623, (lucas_prime 951623 5 [2, 7, 101, 673] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_977 : ∃ p : ℕ, p.Prime ∧ (977 - 1) * 977 < p ∧ p < 977 * 977 :=
  ⟨953567, (lucas_prime 953567 5 [2, 476783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_978 : ∃ p : ℕ, p.Prime ∧ (978 - 1) * 978 < p ∧ p < 978 * 978 :=
  ⟨955511, (lucas_prime 955511 7 [2, 5, 19, 47, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_979 : ∃ p : ℕ, p.Prime ∧ (979 - 1) * 979 < p ∧ p < 979 * 979 :=
  ⟨957499, (lucas_prime 957499 2 [2, 3, 53, 3011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_980 : ∃ p : ℕ, p.Prime ∧ (980 - 1) * 980 < p ∧ p < 980 * 980 :=
  ⟨959449, (lucas_prime 959449 11 [2, 2, 2, 3, 7, 5711] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_831_855 (m : ℕ) (hlo : 831 ≤ m) (hhi : m ≤ 855) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
private theorem block_856_880 (m : ℕ) (hlo : 856 ≤ m) (hhi : m ≤ 880) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
private theorem block_881_905 (m : ℕ) (hlo : 881 ≤ m) (hhi : m ≤ 905) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
private theorem block_906_930 (m : ℕ) (hlo : 906 ≤ m) (hhi : m ≤ 930) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
private theorem block_931_955 (m : ℕ) (hlo : 931 ≤ m) (hhi : m ≤ 955) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_951
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
private theorem block_956_980 (m : ℕ) (hlo : 956 ≤ m) (hhi : m ≤ 980) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_976
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980

private theorem of_range (m : ℕ) (hlo : 831 ≤ m) (hN : m ≤ 980) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  rcases Nat.lt_or_ge m 856 with h856 | h856
  · exact block_831_855 m hlo (Nat.lt_succ_iff.mp h856)
  rcases Nat.lt_or_ge m 881 with h881 | h881
  · exact block_856_880 m h856 (Nat.lt_succ_iff.mp h881)
  rcases Nat.lt_or_ge m 906 with h906 | h906
  · exact block_881_905 m h881 (Nat.lt_succ_iff.mp h906)
  rcases Nat.lt_or_ge m 931 with h931 | h931
  · exact block_906_930 m h906 (Nat.lt_succ_iff.mp h931)
  rcases Nat.lt_or_ge m 956 with h956 | h956
  · exact block_931_955 m h931 (Nat.lt_succ_iff.mp h956)
  exact block_956_980 m h956 hN

def H1 : Prop := ∀ m : ℕ, 830 < m → m ≤ 980 → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

def H2 : Prop := ∀ m : ℕ, 980 < m → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 831 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 980
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
