import OMAReductions.R_oeis_a212275_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a212275.R1.H1.R1.H2.R1.H2.R1 at c = 850 (cases in [701, 850]). -/

namespace OMA.R_oeis_a212275_R1_H1_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_701 (hc : 701 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 701 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_702 (hc : 702 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 702 ^ 2 * t ^ 2 + 1) :=
  ⟨6, by norm_num, (lucas_prime 70963777 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_703 (hc : 703 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 703 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_704 (hc : 704 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 704 ^ 2 * t ^ 2 + 1) :=
  ⟨12, by norm_num, (lucas_prime 285474817 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_705 (hc : 705 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 705 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_706 (hc : 706 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 706 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 7974977 3 [2, 2, 2, 2, 2, 2, 353, 353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_707 (hc : 707 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 707 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_708 (hc : 708 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 708 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2005057 5 [2, 2, 2, 2, 2, 2, 3, 3, 59, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_709 (hc : 709 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 709 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_710 (hc : 710 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 710 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2016401 3 [2, 2, 2, 2, 5, 5, 71, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_711 (hc : 711 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 711 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_712 (hc : 712 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 712 ^ 2 * t ^ 2 + 1) :=
  ⟨9, by norm_num, (lucas_prime 164249857 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 89, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_713 (hc : 713 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 713 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_714 (hc : 714 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 714 ^ 2 * t ^ 2 + 1) :=
  ⟨12, by norm_num, (lucas_prime 293642497 13 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 7, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_715 (hc : 715 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 715 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_716 (hc : 716 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 716 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 8202497 3 [2, 2, 2, 2, 2, 2, 2, 2, 179, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_717 (hc : 717 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 717 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_718 (hc : 718 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 718 ^ 2 * t ^ 2 + 1) :=
  ⟨11, by norm_num, (lucas_prime 249513617 3 [2, 2, 2, 2, 11, 11, 359, 359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_719 (hc : 719 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 719 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_720 (hc : 720 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 720 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2073601 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_721 (hc : 721 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 721 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_722 (hc : 722 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 722 ^ 2 * t ^ 2 + 1) :=
  ⟨19, by norm_num, (lucas_prime 752734097 3 [2, 2, 2, 2, 19, 19, 19, 19, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_723 (hc : 723 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 723 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_724 (hc : 724 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 724 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 8386817 3 [2, 2, 2, 2, 2, 2, 2, 2, 181, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_725 (hc : 725 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 725 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_726 (hc : 726 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 726 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 52707601 26 [2, 2, 2, 2, 3, 3, 5, 5, 11, 11, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_727 (hc : 727 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 727 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_728 (hc : 728 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 728 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2119937 5 [2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_729 (hc : 729 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 729 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_730 (hc : 730 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 730 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2131601 3 [2, 2, 2, 2, 5, 5, 73, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_731 (hc : 731 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 731 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_732 (hc : 732 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 732 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 34292737 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 61, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_733 (hc : 733 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 733 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_734 (hc : 734 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 734 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 19395217 5 [2, 2, 2, 2, 3, 3, 367, 367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_735 (hc : 735 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 735 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_736 (hc : 736 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 736 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 8667137 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_737 (hc : 737 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 737 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_738 (hc : 738 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 738 ^ 2 * t ^ 2 + 1) :=
  ⟨9, by norm_num, (lucas_prime 176464657 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 41, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_739 (hc : 739 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 739 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_740 (hc : 740 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 740 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 8761601 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_741 (hc : 741 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 741 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_742 (hc : 742 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 742 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 55056401 3 [2, 2, 2, 2, 5, 5, 7, 7, 53, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_743 (hc : 743 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 743 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_744 (hc : 744 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 744 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, (lucas_prime 108493057 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_745 (hc : 745 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 745 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_746 (hc : 746 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 746 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 55651601 3 [2, 2, 2, 2, 5, 5, 373, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_747 (hc : 747 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 747 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_748 (hc : 748 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 748 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 35808257 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_749 (hc : 749 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 749 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_750 (hc : 750 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 750 ^ 2 * t ^ 2 + 1) :=
  ⟨6, by norm_num, (lucas_prime 81000001 14 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_751 (hc : 751 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 751 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_752 (hc : 752 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 752 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2262017 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 47, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_753 (hc : 753 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 753 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_754 (hc : 754 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 754 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 9096257 3 [2, 2, 2, 2, 2, 2, 13, 13, 29, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_755 (hc : 755 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 755 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_756 (hc : 756 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 756 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 146313217 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_757 (hc : 757 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 757 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_758 (hc : 758 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 758 ^ 2 * t ^ 2 + 1) :=
  ⟨11, by norm_num, (lucas_prime 278088977 3 [2, 2, 2, 2, 11, 11, 379, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_759 (hc : 759 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 759 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_760 (hc : 760 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 760 ^ 2 * t ^ 2 + 1) :=
  ⟨6, by norm_num, (lucas_prime 83174401 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_761 (hc : 761 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 761 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_762 (hc : 762 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 762 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2322577 5 [2, 2, 2, 2, 3, 3, 127, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_763 (hc : 763 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 763 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_764 (hc : 764 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 764 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 149426177 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 191, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_765 (hc : 765 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 765 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_766 (hc : 766 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 766 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 150209537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 383, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_767 (hc : 767 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 767 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_768 (hc : 768 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 768 ^ 2 * t ^ 2 + 1) :=
  ⟨11, by norm_num, (lucas_prime 285474817 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_769 (hc : 769 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 769 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_770 (hc : 770 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 770 ^ 2 * t ^ 2 + 1) :=
  ⟨6, by norm_num, (lucas_prime 85377601 19 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 7, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_771 (hc : 771 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 771 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_772 (hc : 772 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 772 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 38142977 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 193, 193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_773 (hc : 773 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 773 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_774 (hc : 774 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 774 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 21566737 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 43, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_775 (hc : 775 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 775 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_776 (hc : 776 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 776 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 154157057 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 97, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_777 (hc : 777 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 777 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_778 (hc : 778 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 778 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2421137 3 [2, 2, 2, 2, 389, 389] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_779 (hc : 779 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 779 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_780 (hc : 780 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 780 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 38937601 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_781 (hc : 781 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 781 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_782 (hc : 782 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 782 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2446097 3 [2, 2, 2, 2, 17, 17, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_783 (hc : 783 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 783 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_784 (hc : 784 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 784 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 9834497 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_785 (hc : 785 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 785 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_786 (hc : 786 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 786 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 22240657 7 [2, 2, 2, 2, 3, 3, 3, 3, 131, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_787 (hc : 787 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 787 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_788 (hc : 788 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 788 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2483777 3 [2, 2, 2, 2, 2, 2, 197, 197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_789 (hc : 789 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 789 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_790 (hc : 790 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 790 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2496401 3 [2, 2, 2, 2, 5, 5, 79, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_791 (hc : 791 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 791 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_792 (hc : 792 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 792 ^ 2 * t ^ 2 + 1) :=
  ⟨11, by norm_num, (lucas_prime 303595777 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 11, 11, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_793 (hc : 793 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 793 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_794 (hc : 794 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 794 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, (lucas_prime 123565457 5 [2, 2, 2, 2, 7, 7, 397, 397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_795 (hc : 795 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 795 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_796 (hc : 796 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 796 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 10137857 3 [2, 2, 2, 2, 2, 2, 2, 2, 199, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_797 (hc : 797 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 797 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_798 (hc : 798 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 798 ^ 2 * t ^ 2 + 1) :=
  ⟨14, by norm_num, (lucas_prime 499254337 10 [2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 7, 7, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_799 (hc : 799 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 799 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_800 (hc : 800 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 800 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 40960001 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_801 (hc : 801 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 801 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_802 (hc : 802 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 802 ^ 2 * t ^ 2 + 1) :=
  ⟨15, by norm_num, (lucas_prime 578883601 19 [2, 2, 2, 2, 3, 3, 5, 5, 401, 401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_803 (hc : 803 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 803 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_804 (hc : 804 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 804 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, (lucas_prime 126697537 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 67, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_805 (hc : 805 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 805 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_806 (hc : 806 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 806 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 166306817 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_807 (hc : 807 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 807 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_808 (hc : 808 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 808 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2611457 3 [2, 2, 2, 2, 2, 2, 2, 2, 101, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_809 (hc : 809 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 809 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_810 (hc : 810 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 810 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 10497601 37 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_811 (hc : 811 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 811 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_812 (hc : 812 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 812 ^ 2 * t ^ 2 + 1) :=
  ⟨6, by norm_num, (lucas_prime 94945537 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 29, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_813 (hc : 813 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 813 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_814 (hc : 814 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 814 ^ 2 * t ^ 2 + 1) :=
  ⟨12, by norm_num, (lucas_prime 381655297 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 11, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_815 (hc : 815 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 815 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_816 (hc : 816 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 816 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 170459137 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_817 (hc : 817 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 817 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_818 (hc : 818 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 818 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 66912401 3 [2, 2, 2, 2, 5, 5, 409, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_819 (hc : 819 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 819 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_820 (hc : 820 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 820 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2689601 3 [2, 2, 2, 2, 2, 2, 5, 5, 41, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_821 (hc : 821 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 821 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_822 (hc : 822 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 822 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2702737 13 [2, 2, 2, 2, 3, 3, 137, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_823 (hc : 823 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 823 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_824 (hc : 824 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 824 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 24443137 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 103, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_825 (hc : 825 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 825 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_826 (hc : 826 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 826 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 10916417 3 [2, 2, 2, 2, 2, 2, 7, 7, 59, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_827 (hc : 827 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 827 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_828 (hc : 828 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 828 ^ 2 * t ^ 2 + 1) :=
  ⟨11, by norm_num, (lucas_prime 331822657 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 11, 11, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_829 (hc : 829 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 829 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_830 (hc : 830 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 830 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2755601 3 [2, 2, 2, 2, 5, 5, 83, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_831 (hc : 831 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 831 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_832 (hc : 832 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 832 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2768897 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_833 (hc : 833 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 833 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_834 (hc : 834 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 834 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 25040017 5 [2, 2, 2, 2, 3, 3, 3, 3, 139, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_835 (hc : 835 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 835 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_836 (hc : 836 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 836 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 25160257 7 [2, 2, 2, 2, 2, 2, 3, 3, 11, 11, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_837 (hc : 837 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 837 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_838 (hc : 838 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 838 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2808977 3 [2, 2, 2, 2, 419, 419] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_839 (hc : 839 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 839 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_840 (hc : 840 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 840 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 11289601 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_841 (hc : 841 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 841 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_842 (hc : 842 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 842 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2835857 3 [2, 2, 2, 2, 421, 421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_843 (hc : 843 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 843 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_844 (hc : 844 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 844 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, (lucas_prime 139617857 3 [2, 2, 2, 2, 2, 2, 7, 7, 211, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_845 (hc : 845 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 845 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_846 (hc : 846 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 846 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 25765777 13 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 47, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_847 (hc : 847 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 847 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_848 (hc : 848 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 848 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 46022657 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 53, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_849 (hc : 849 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 849 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_850 (hc : 850 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 850 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2890001 3 [2, 2, 2, 2, 5, 5, 5, 5, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩

private theorem block_701_725 (c : ℕ) (hlo : 701 ≤ c) (hhi : c ≤ 725) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
private theorem block_726_750 (c : ℕ) (hlo : 726 ≤ c) (hhi : c ≤ 750) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0
private theorem block_751_775 (c : ℕ) (hlo : 751 ≤ c) (hhi : c ≤ 775) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
private theorem block_776_800 (c : ℕ) (hlo : 776 ≤ c) (hhi : c ≤ 800) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
private theorem block_801_825 (c : ℕ) (hlo : 801 ≤ c) (hhi : c ≤ 825) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
private theorem block_826_850 (c : ℕ) (hlo : 826 ≤ c) (hhi : c ≤ 850) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0

private theorem of_range (c : ℕ) (hlo : 701 ≤ c) (hN : c ≤ 850) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  rcases Nat.lt_or_ge c 726 with h726 | h726
  · exact block_701_725 c hlo (Nat.lt_succ_iff.mp h726) h0
  rcases Nat.lt_or_ge c 751 with h751 | h751
  · exact block_726_750 c h726 (Nat.lt_succ_iff.mp h751) h0
  rcases Nat.lt_or_ge c 776 with h776 | h776
  · exact block_751_775 c h751 (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge c 801 with h801 | h801
  · exact block_776_800 c h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge c 826 with h826 | h826
  · exact block_801_825 c h801 (Nat.lt_succ_iff.mp h826) h0
  exact block_826_850 c h826 hN h0

def H1 : Prop := ∀ c : ℕ, 700 < c → c ≤ 850 → c % 2 = 0 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

def H2 : Prop := ∀ c : ℕ, 850 < c → c % 2 = 0 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

theorem H1_holds : H1 := by
  intro c hlo hhi h0
  have hl : 701 ≤ c := by omega
  exact of_range c hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a212275_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 c hlo a0
  by_cases hle : c ≤ 850
  · exact h1 c hlo hle a0
  · exact h2 c (by omega) a0

end OMA.R_oeis_a212275_R1_H1_R1_H2_R1_H2_R1_H2_R1
