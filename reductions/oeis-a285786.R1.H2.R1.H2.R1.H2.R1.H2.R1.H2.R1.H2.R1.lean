import OMAReductions.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a285786.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_751 : ∃ p : ℕ, Nat.Prime p ∧ (751 + 1) ^ 2 < p ∧ p < (751 + 1) * (751 + 2) :=
  ⟨565507, (lucas_prime 565507 2 [2, 3, 3, 89, 353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_752 : ∃ p : ℕ, Nat.Prime p ∧ (752 + 1) ^ 2 < p ∧ p < (752 + 1) * (752 + 2) :=
  ⟨567011, (lucas_prime 567011 2 [2, 5, 56701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_753 : ∃ p : ℕ, Nat.Prime p ∧ (753 + 1) ^ 2 < p ∧ p < (753 + 1) * (753 + 2) :=
  ⟨568523, (lucas_prime 568523 2 [2, 284261] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_754 : ∃ p : ℕ, Nat.Prime p ∧ (754 + 1) ^ 2 < p ∧ p < (754 + 1) * (754 + 2) :=
  ⟨570029, (lucas_prime 570029 2 [2, 2, 31, 4597] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_755 : ∃ p : ℕ, Nat.Prime p ∧ (755 + 1) ^ 2 < p ∧ p < (755 + 1) * (755 + 2) :=
  ⟨571541, (lucas_prime 571541 7 [2, 2, 5, 17, 41, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_756 : ∃ p : ℕ, Nat.Prime p ∧ (756 + 1) ^ 2 < p ∧ p < (756 + 1) * (756 + 2) :=
  ⟨573101, (lucas_prime 573101 2 [2, 2, 5, 5, 11, 521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_757 : ∃ p : ℕ, Nat.Prime p ∧ (757 + 1) ^ 2 < p ∧ p < (757 + 1) * (757 + 2) :=
  ⟨574597, (lucas_prime 574597 2 [2, 2, 3, 3, 11, 1451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_758 : ∃ p : ℕ, Nat.Prime p ∧ (758 + 1) ^ 2 < p ∧ p < (758 + 1) * (758 + 2) :=
  ⟨576089, (lucas_prime 576089 3 [2, 2, 2, 107, 673] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_759 : ∃ p : ℕ, Nat.Prime p ∧ (759 + 1) ^ 2 < p ∧ p < (759 + 1) * (759 + 2) :=
  ⟨577601, (lucas_prime 577601 3 [2, 2, 2, 2, 2, 2, 5, 5, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_760 : ∃ p : ℕ, Nat.Prime p ∧ (760 + 1) ^ 2 < p ∧ p < (760 + 1) * (760 + 2) :=
  ⟨579133, (lucas_prime 579133 2 [2, 2, 3, 3, 16087] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_761 : ∃ p : ℕ, Nat.Prime p ∧ (761 + 1) ^ 2 < p ∧ p < (761 + 1) * (761 + 2) :=
  ⟨580663, (lucas_prime 580663 3 [2, 3, 3, 3, 10753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_762 : ∃ p : ℕ, Nat.Prime p ∧ (762 + 1) ^ 2 < p ∧ p < (762 + 1) * (762 + 2) :=
  ⟨582173, (lucas_prime 582173 2 [2, 2, 145543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_763 : ∃ p : ℕ, Nat.Prime p ∧ (763 + 1) ^ 2 < p ∧ p < (763 + 1) * (763 + 2) :=
  ⟨583697, (lucas_prime 583697 3 [2, 2, 2, 2, 191, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_764 : ∃ p : ℕ, Nat.Prime p ∧ (764 + 1) ^ 2 < p ∧ p < (764 + 1) * (764 + 2) :=
  ⟨585251, (lucas_prime 585251 2 [2, 5, 5, 5, 2341] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_765 : ∃ p : ℕ, Nat.Prime p ∧ (765 + 1) ^ 2 < p ∧ p < (765 + 1) * (765 + 2) :=
  ⟨586769, (lucas_prime 586769 3 [2, 2, 2, 2, 7, 13, 13, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_766 : ∃ p : ℕ, Nat.Prime p ∧ (766 + 1) ^ 2 < p ∧ p < (766 + 1) * (766 + 2) :=
  ⟨588293, (lucas_prime 588293 2 [2, 2, 147073] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_767 : ∃ p : ℕ, Nat.Prime p ∧ (767 + 1) ^ 2 < p ∧ p < (767 + 1) * (767 + 2) :=
  ⟨589829, (lucas_prime 589829 2 [2, 2, 147457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_768 : ∃ p : ℕ, Nat.Prime p ∧ (768 + 1) ^ 2 < p ∧ p < (768 + 1) * (768 + 2) :=
  ⟨591377, (lucas_prime 591377 3 [2, 2, 2, 2, 23, 1607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_769 : ∃ p : ℕ, Nat.Prime p ∧ (769 + 1) ^ 2 < p ∧ p < (769 + 1) * (769 + 2) :=
  ⟨592903, (lucas_prime 592903 3 [2, 3, 3, 32939] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_770 : ∃ p : ℕ, Nat.Prime p ∧ (770 + 1) ^ 2 < p ∧ p < (770 + 1) * (770 + 2) :=
  ⟨594449, (lucas_prime 594449 3 [2, 2, 2, 2, 53, 701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_771 : ∃ p : ℕ, Nat.Prime p ∧ (771 + 1) ^ 2 < p ∧ p < (771 + 1) * (771 + 2) :=
  ⟨596009, (lucas_prime 596009 3 [2, 2, 2, 7, 29, 367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_772 : ∃ p : ℕ, Nat.Prime p ∧ (772 + 1) ^ 2 < p ∧ p < (772 + 1) * (772 + 2) :=
  ⟨597539, (lucas_prime 597539 2 [2, 109, 2741] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_773 : ∃ p : ℕ, Nat.Prime p ∧ (773 + 1) ^ 2 < p ∧ p < (773 + 1) * (773 + 2) :=
  ⟨599087, (lucas_prime 599087 5 [2, 59, 5077] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_774 : ∃ p : ℕ, Nat.Prime p ∧ (774 + 1) ^ 2 < p ∧ p < (774 + 1) * (774 + 2) :=
  ⟨600631, (lucas_prime 600631 6 [2, 3, 5, 20021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_775 : ∃ p : ℕ, Nat.Prime p ∧ (775 + 1) ^ 2 < p ∧ p < (775 + 1) * (775 + 2) :=
  ⟨602179, (lucas_prime 602179 2 [2, 3, 100363] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_776 : ∃ p : ℕ, Nat.Prime p ∧ (776 + 1) ^ 2 < p ∧ p < (776 + 1) * (776 + 2) :=
  ⟨603731, (lucas_prime 603731 2 [2, 5, 60373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_777 : ∃ p : ℕ, Nat.Prime p ∧ (777 + 1) ^ 2 < p ∧ p < (777 + 1) * (777 + 2) :=
  ⟨605309, (lucas_prime 605309 2 [2, 2, 11, 13757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_778 : ∃ p : ℕ, Nat.Prime p ∧ (778 + 1) ^ 2 < p ∧ p < (778 + 1) * (778 + 2) :=
  ⟨606847, (lucas_prime 606847 3 [2, 3, 101141] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_779 : ∃ p : ℕ, Nat.Prime p ∧ (779 + 1) ^ 2 < p ∧ p < (779 + 1) * (779 + 2) :=
  ⟨608401, (lucas_prime 608401 7 [2, 2, 2, 2, 3, 3, 5, 5, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_780 : ∃ p : ℕ, Nat.Prime p ∧ (780 + 1) ^ 2 < p ∧ p < (780 + 1) * (780 + 2) :=
  ⟨609979, (lucas_prime 609979 3 [2, 3, 101663] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_781 : ∃ p : ℕ, Nat.Prime p ∧ (781 + 1) ^ 2 < p ∧ p < (781 + 1) * (781 + 2) :=
  ⟨611531, (lucas_prime 611531 2 [2, 5, 61153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_782 : ∃ p : ℕ, Nat.Prime p ∧ (782 + 1) ^ 2 < p ∧ p < (782 + 1) * (782 + 2) :=
  ⟨613097, (lucas_prime 613097 3 [2, 2, 2, 11, 6967] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_783 : ∃ p : ℕ, Nat.Prime p ∧ (783 + 1) ^ 2 < p ∧ p < (783 + 1) * (783 + 2) :=
  ⟨614657, (lucas_prime 614657 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_784 : ∃ p : ℕ, Nat.Prime p ∧ (784 + 1) ^ 2 < p ∧ p < (784 + 1) * (784 + 2) :=
  ⟨616229, (lucas_prime 616229 2 [2, 2, 154057] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_785 : ∃ p : ℕ, Nat.Prime p ∧ (785 + 1) ^ 2 < p ∧ p < (785 + 1) * (785 + 2) :=
  ⟨617801, (lucas_prime 617801 6 [2, 2, 2, 5, 5, 3089] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_786 : ∃ p : ℕ, Nat.Prime p ∧ (786 + 1) ^ 2 < p ∧ p < (786 + 1) * (786 + 2) :=
  ⟨619373, (lucas_prime 619373 2 [2, 2, 13, 43, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_787 : ∃ p : ℕ, Nat.Prime p ∧ (787 + 1) ^ 2 < p ∧ p < (787 + 1) * (787 + 2) :=
  ⟨620947, (lucas_prime 620947 2 [2, 3, 3, 3, 3, 3833] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_788 : ∃ p : ℕ, Nat.Prime p ∧ (788 + 1) ^ 2 < p ∧ p < (788 + 1) * (788 + 2) :=
  ⟨622529, (lucas_prime 622529 3 [2, 2, 2, 2, 2, 2, 71, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_789 : ∃ p : ℕ, Nat.Prime p ∧ (789 + 1) ^ 2 < p ∧ p < (789 + 1) * (789 + 2) :=
  ⟨624119, (lucas_prime 624119 11 [2, 11, 11, 2579] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_790 : ∃ p : ℕ, Nat.Prime p ∧ (790 + 1) ^ 2 < p ∧ p < (790 + 1) * (790 + 2) :=
  ⟨625697, (lucas_prime 625697 3 [2, 2, 2, 2, 2, 19553] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_791 : ∃ p : ℕ, Nat.Prime p ∧ (791 + 1) ^ 2 < p ∧ p < (791 + 1) * (791 + 2) :=
  ⟨627269, (lucas_prime 627269 2 [2, 2, 156817] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_792 : ∃ p : ℕ, Nat.Prime p ∧ (792 + 1) ^ 2 < p ∧ p < (792 + 1) * (792 + 2) :=
  ⟨628861, (lucas_prime 628861 6 [2, 2, 3, 5, 47, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_793 : ∃ p : ℕ, Nat.Prime p ∧ (793 + 1) ^ 2 < p ∧ p < (793 + 1) * (793 + 2) :=
  ⟨630451, (lucas_prime 630451 3 [2, 3, 3, 3, 5, 5, 467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_794 : ∃ p : ℕ, Nat.Prime p ∧ (794 + 1) ^ 2 < p ∧ p < (794 + 1) * (794 + 2) :=
  ⟨632029, (lucas_prime 632029 2 [2, 2, 3, 31, 1699] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_795 : ∃ p : ℕ, Nat.Prime p ∧ (795 + 1) ^ 2 < p ∧ p < (795 + 1) * (795 + 2) :=
  ⟨633623, (lucas_prime 633623 5 [2, 11, 83, 347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_796 : ∃ p : ℕ, Nat.Prime p ∧ (796 + 1) ^ 2 < p ∧ p < (796 + 1) * (796 + 2) :=
  ⟨635249, (lucas_prime 635249 3 [2, 2, 2, 2, 39703] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_797 : ∃ p : ℕ, Nat.Prime p ∧ (797 + 1) ^ 2 < p ∧ p < (797 + 1) * (797 + 2) :=
  ⟨636809, (lucas_prime 636809 3 [2, 2, 2, 79601] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_798 : ∃ p : ℕ, Nat.Prime p ∧ (798 + 1) ^ 2 < p ∧ p < (798 + 1) * (798 + 2) :=
  ⟨638423, (lucas_prime 638423 5 [2, 319211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_799 : ∃ p : ℕ, Nat.Prime p ∧ (799 + 1) ^ 2 < p ∧ p < (799 + 1) * (799 + 2) :=
  ⟨640007, (lucas_prime 640007 5 [2, 97, 3299] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_800 : ∃ p : ℕ, Nat.Prime p ∧ (800 + 1) ^ 2 < p ∧ p < (800 + 1) * (800 + 2) :=
  ⟨641623, (lucas_prime 641623 5 [2, 3, 106937] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_801 : ∃ p : ℕ, Nat.Prime p ∧ (801 + 1) ^ 2 < p ∧ p < (801 + 1) * (801 + 2) :=
  ⟨643213, (lucas_prime 643213 2 [2, 2, 3, 3, 17, 1051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_802 : ∃ p : ℕ, Nat.Prime p ∧ (802 + 1) ^ 2 < p ∧ p < (802 + 1) * (802 + 2) :=
  ⟨644837, (lucas_prime 644837 2 [2, 2, 37, 4357] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_803 : ∃ p : ℕ, Nat.Prime p ∧ (803 + 1) ^ 2 < p ∧ p < (803 + 1) * (803 + 2) :=
  ⟨646421, (lucas_prime 646421 2 [2, 2, 5, 32321] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_804 : ∃ p : ℕ, Nat.Prime p ∧ (804 + 1) ^ 2 < p ∧ p < (804 + 1) * (804 + 2) :=
  ⟨648029, (lucas_prime 648029 2 [2, 2, 162007] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_805 : ∃ p : ℕ, Nat.Prime p ∧ (805 + 1) ^ 2 < p ∧ p < (805 + 1) * (805 + 2) :=
  ⟨649639, (lucas_prime 649639 3 [2, 3, 3, 11, 17, 193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_806 : ∃ p : ℕ, Nat.Prime p ∧ (806 + 1) ^ 2 < p ∧ p < (806 + 1) * (806 + 2) :=
  ⟨651251, (lucas_prime 651251 2 [2, 5, 5, 5, 5, 521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_807 : ∃ p : ℕ, Nat.Prime p ∧ (807 + 1) ^ 2 < p ∧ p < (807 + 1) * (807 + 2) :=
  ⟨652871, (lucas_prime 652871 13 [2, 5, 65287] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_808 : ∃ p : ℕ, Nat.Prime p ∧ (808 + 1) ^ 2 < p ∧ p < (808 + 1) * (808 + 2) :=
  ⟨654491, (lucas_prime 654491 2 [2, 5, 65449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_809 : ∃ p : ℕ, Nat.Prime p ∧ (809 + 1) ^ 2 < p ∧ p < (809 + 1) * (809 + 2) :=
  ⟨656113, (lucas_prime 656113 5 [2, 2, 2, 2, 3, 13669] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_810 : ∃ p : ℕ, Nat.Prime p ∧ (810 + 1) ^ 2 < p ∧ p < (810 + 1) * (810 + 2) :=
  ⟨657743, (lucas_prime 657743 7 [2, 19, 19, 911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_811 : ∃ p : ℕ, Nat.Prime p ∧ (811 + 1) ^ 2 < p ∧ p < (811 + 1) * (811 + 2) :=
  ⟨659353, (lucas_prime 659353 5 [2, 2, 2, 3, 83, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_812 : ∃ p : ℕ, Nat.Prime p ∧ (812 + 1) ^ 2 < p ∧ p < (812 + 1) * (812 + 2) :=
  ⟨660973, (lucas_prime 660973 2 [2, 2, 3, 13, 19, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_813 : ∃ p : ℕ, Nat.Prime p ∧ (813 + 1) ^ 2 < p ∧ p < (813 + 1) * (813 + 2) :=
  ⟨662617, (lucas_prime 662617 5 [2, 2, 2, 3, 3, 9203] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_814 : ∃ p : ℕ, Nat.Prime p ∧ (814 + 1) ^ 2 < p ∧ p < (814 + 1) * (814 + 2) :=
  ⟨664243, (lucas_prime 664243 2 [2, 3, 149, 743] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_815 : ∃ p : ℕ, Nat.Prime p ∧ (815 + 1) ^ 2 < p ∧ p < (815 + 1) * (815 + 2) :=
  ⟨665857, (lucas_prime 665857 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_816 : ∃ p : ℕ, Nat.Prime p ∧ (816 + 1) ^ 2 < p ∧ p < (816 + 1) * (816 + 2) :=
  ⟨667501, (lucas_prime 667501 2 [2, 2, 3, 5, 5, 5, 5, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_817 : ∃ p : ℕ, Nat.Prime p ∧ (817 + 1) ^ 2 < p ∧ p < (817 + 1) * (817 + 2) :=
  ⟨669127, (lucas_prime 669127 6 [2, 3, 111521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_818 : ∃ p : ℕ, Nat.Prime p ∧ (818 + 1) ^ 2 < p ∧ p < (818 + 1) * (818 + 2) :=
  ⟨670763, (lucas_prime 670763 2 [2, 335381] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_819 : ∃ p : ℕ, Nat.Prime p ∧ (819 + 1) ^ 2 < p ∧ p < (819 + 1) * (819 + 2) :=
  ⟨672439, (lucas_prime 672439 3 [2, 3, 13, 37, 233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_820 : ∃ p : ℕ, Nat.Prime p ∧ (820 + 1) ^ 2 < p ∧ p < (820 + 1) * (820 + 2) :=
  ⟨674057, (lucas_prime 674057 3 [2, 2, 2, 109, 773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_821 : ∃ p : ℕ, Nat.Prime p ∧ (821 + 1) ^ 2 < p ∧ p < (821 + 1) * (821 + 2) :=
  ⟨675713, (lucas_prime 675713 3 [2, 2, 2, 2, 2, 2, 2, 5279] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_822 : ∃ p : ℕ, Nat.Prime p ∧ (822 + 1) ^ 2 < p ∧ p < (822 + 1) * (822 + 2) :=
  ⟨677333, (lucas_prime 677333 2 [2, 2, 313, 541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_823 : ∃ p : ℕ, Nat.Prime p ∧ (823 + 1) ^ 2 < p ∧ p < (823 + 1) * (823 + 2) :=
  ⟨678989, (lucas_prime 678989 2 [2, 2, 199, 853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_824 : ∃ p : ℕ, Nat.Prime p ∧ (824 + 1) ^ 2 < p ∧ p < (824 + 1) * (824 + 2) :=
  ⟨680633, (lucas_prime 680633 3 [2, 2, 2, 149, 571] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_825 : ∃ p : ℕ, Nat.Prime p ∧ (825 + 1) ^ 2 < p ∧ p < (825 + 1) * (825 + 2) :=
  ⟨682277, (lucas_prime 682277 2 [2, 2, 7, 7, 59, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_826 : ∃ p : ℕ, Nat.Prime p ∧ (826 + 1) ^ 2 < p ∧ p < (826 + 1) * (826 + 2) :=
  ⟨683933, (lucas_prime 683933 2 [2, 2, 61, 2803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_827 : ∃ p : ℕ, Nat.Prime p ∧ (827 + 1) ^ 2 < p ∧ p < (827 + 1) * (827 + 2) :=
  ⟨685591, (lucas_prime 685591 6 [2, 3, 5, 22853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_828 : ∃ p : ℕ, Nat.Prime p ∧ (828 + 1) ^ 2 < p ∧ p < (828 + 1) * (828 + 2) :=
  ⟨687277, (lucas_prime 687277 2 [2, 2, 3, 3, 17, 1123] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_829 : ∃ p : ℕ, Nat.Prime p ∧ (829 + 1) ^ 2 < p ∧ p < (829 + 1) * (829 + 2) :=
  ⟨688907, (lucas_prime 688907 2 [2, 344453] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_830 : ∃ p : ℕ, Nat.Prime p ∧ (830 + 1) ^ 2 < p ∧ p < (830 + 1) * (830 + 2) :=
  ⟨690583, (lucas_prime 690583 5 [2, 3, 179, 643] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_831 : ∃ p : ℕ, Nat.Prime p ∧ (831 + 1) ^ 2 < p ∧ p < (831 + 1) * (831 + 2) :=
  ⟨692239, (lucas_prime 692239 6 [2, 3, 113, 1021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_832 : ∃ p : ℕ, Nat.Prime p ∧ (832 + 1) ^ 2 < p ∧ p < (832 + 1) * (832 + 2) :=
  ⟨693943, (lucas_prime 693943 3 [2, 3, 115657] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_833 : ∃ p : ℕ, Nat.Prime p ∧ (833 + 1) ^ 2 < p ∧ p < (833 + 1) * (833 + 2) :=
  ⟨695561, (lucas_prime 695561 3 [2, 2, 2, 5, 17389] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_834 : ∃ p : ℕ, Nat.Prime p ∧ (834 + 1) ^ 2 < p ∧ p < (834 + 1) * (834 + 2) :=
  ⟨697259, (lucas_prime 697259 2 [2, 348629] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_835 : ∃ p : ℕ, Nat.Prime p ∧ (835 + 1) ^ 2 < p ∧ p < (835 + 1) * (835 + 2) :=
  ⟨698899, (lucas_prime 698899 2 [2, 3, 116483] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_836 : ∃ p : ℕ, Nat.Prime p ∧ (836 + 1) ^ 2 < p ∧ p < (836 + 1) * (836 + 2) :=
  ⟨700571, (lucas_prime 700571 6 [2, 5, 13, 17, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_837 : ∃ p : ℕ, Nat.Prime p ∧ (837 + 1) ^ 2 < p ∧ p < (837 + 1) * (837 + 2) :=
  ⟨702257, (lucas_prime 702257 3 [2, 2, 2, 2, 43891] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_838 : ∃ p : ℕ, Nat.Prime p ∧ (838 + 1) ^ 2 < p ∧ p < (838 + 1) * (838 + 2) :=
  ⟨703943, (lucas_prime 703943 5 [2, 351971] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_839 : ∃ p : ℕ, Nat.Prime p ∧ (839 + 1) ^ 2 < p ∧ p < (839 + 1) * (839 + 2) :=
  ⟨705613, (lucas_prime 705613 2 [2, 2, 3, 127, 463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_840 : ∃ p : ℕ, Nat.Prime p ∧ (840 + 1) ^ 2 < p ∧ p < (840 + 1) * (840 + 2) :=
  ⟨707293, (lucas_prime 707293 2 [2, 2, 3, 3, 3, 3, 37, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_841 : ∃ p : ℕ, Nat.Prime p ∧ (841 + 1) ^ 2 < p ∧ p < (841 + 1) * (841 + 2) :=
  ⟨708979, (lucas_prime 708979 2 [2, 3, 118163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_842 : ∃ p : ℕ, Nat.Prime p ∧ (842 + 1) ^ 2 < p ∧ p < (842 + 1) * (842 + 2) :=
  ⟨710663, (lucas_prime 710663 5 [2, 355331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_843 : ∃ p : ℕ, Nat.Prime p ∧ (843 + 1) ^ 2 < p ∧ p < (843 + 1) * (843 + 2) :=
  ⟨712339, (lucas_prime 712339 2 [2, 3, 11, 43, 251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_844 : ∃ p : ℕ, Nat.Prime p ∧ (844 + 1) ^ 2 < p ∧ p < (844 + 1) * (844 + 2) :=
  ⟨714029, (lucas_prime 714029 3 [2, 2, 7, 7, 3643] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_845 : ∃ p : ℕ, Nat.Prime p ∧ (845 + 1) ^ 2 < p ∧ p < (845 + 1) * (845 + 2) :=
  ⟨715727, (lucas_prime 715727 5 [2, 11, 32533] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_846 : ∃ p : ℕ, Nat.Prime p ∧ (846 + 1) ^ 2 < p ∧ p < (846 + 1) * (846 + 2) :=
  ⟨717413, (lucas_prime 717413 2 [2, 2, 43, 43, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_847 : ∃ p : ℕ, Nat.Prime p ∧ (847 + 1) ^ 2 < p ∧ p < (847 + 1) * (847 + 2) :=
  ⟨719119, (lucas_prime 719119 3 [2, 3, 3, 3, 3, 23, 193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_848 : ∃ p : ℕ, Nat.Prime p ∧ (848 + 1) ^ 2 < p ∧ p < (848 + 1) * (848 + 2) :=
  ⟨720829, (lucas_prime 720829 2 [2, 2, 3, 3, 20023] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_849 : ∃ p : ℕ, Nat.Prime p ∧ (849 + 1) ^ 2 < p ∧ p < (849 + 1) * (849 + 2) :=
  ⟨722509, (lucas_prime 722509 2 [2, 2, 3, 60209] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_850 : ∃ p : ℕ, Nat.Prime p ∧ (850 + 1) ^ 2 < p ∧ p < (850 + 1) * (850 + 2) :=
  ⟨724211, (lucas_prime 724211 2 [2, 5, 72421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_851 : ∃ p : ℕ, Nat.Prime p ∧ (851 + 1) ^ 2 < p ∧ p < (851 + 1) * (851 + 2) :=
  ⟨725909, (lucas_prime 725909 2 [2, 2, 173, 1049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_852 : ∃ p : ℕ, Nat.Prime p ∧ (852 + 1) ^ 2 < p ∧ p < (852 + 1) * (852 + 2) :=
  ⟨727613, (lucas_prime 727613 2 [2, 2, 181903] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_853 : ∃ p : ℕ, Nat.Prime p ∧ (853 + 1) ^ 2 < p ∧ p < (853 + 1) * (853 + 2) :=
  ⟨729329, (lucas_prime 729329 3 [2, 2, 2, 2, 79, 577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_854 : ∃ p : ℕ, Nat.Prime p ∧ (854 + 1) ^ 2 < p ∧ p < (854 + 1) * (854 + 2) :=
  ⟨731033, (lucas_prime 731033 3 [2, 2, 2, 23, 29, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_855 : ∃ p : ℕ, Nat.Prime p ∧ (855 + 1) ^ 2 < p ∧ p < (855 + 1) * (855 + 2) :=
  ⟨732749, (lucas_prime 732749 2 [2, 2, 37, 4951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_856 : ∃ p : ℕ, Nat.Prime p ∧ (856 + 1) ^ 2 < p ∧ p < (856 + 1) * (856 + 2) :=
  ⟨734471, (lucas_prime 734471 17 [2, 5, 11, 11, 607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_857 : ∃ p : ℕ, Nat.Prime p ∧ (857 + 1) ^ 2 < p ∧ p < (857 + 1) * (857 + 2) :=
  ⟨736181, (lucas_prime 736181 2 [2, 2, 5, 36809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_858 : ∃ p : ℕ, Nat.Prime p ∧ (858 + 1) ^ 2 < p ∧ p < (858 + 1) * (858 + 2) :=
  ⟨737887, (lucas_prime 737887 6 [2, 3, 23, 5347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_859 : ∃ p : ℕ, Nat.Prime p ∧ (859 + 1) ^ 2 < p ∧ p < (859 + 1) * (859 + 2) :=
  ⟨739601, (lucas_prime 739601 3 [2, 2, 2, 2, 5, 5, 43, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_860 : ∃ p : ℕ, Nat.Prime p ∧ (860 + 1) ^ 2 < p ∧ p < (860 + 1) * (860 + 2) :=
  ⟨741337, (lucas_prime 741337 5 [2, 2, 2, 3, 17, 23, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_861 : ∃ p : ℕ, Nat.Prime p ∧ (861 + 1) ^ 2 < p ∧ p < (861 + 1) * (861 + 2) :=
  ⟨743047, (lucas_prime 743047 3 [2, 3, 59, 2099] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_862 : ∃ p : ℕ, Nat.Prime p ∧ (862 + 1) ^ 2 < p ∧ p < (862 + 1) * (862 + 2) :=
  ⟨744791, (lucas_prime 744791 11 [2, 5, 71, 1049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_863 : ∃ p : ℕ, Nat.Prime p ∧ (863 + 1) ^ 2 < p ∧ p < (863 + 1) * (863 + 2) :=
  ⟨746497, (lucas_prime 746497 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_864 : ∃ p : ℕ, Nat.Prime p ∧ (864 + 1) ^ 2 < p ∧ p < (864 + 1) * (864 + 2) :=
  ⟨748249, (lucas_prime 748249 7 [2, 2, 2, 3, 31177] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_865 : ∃ p : ℕ, Nat.Prime p ∧ (865 + 1) ^ 2 < p ∧ p < (865 + 1) * (865 + 2) :=
  ⟨749971, (lucas_prime 749971 3 [2, 3, 3, 5, 13, 641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_866 : ∃ p : ℕ, Nat.Prime p ∧ (866 + 1) ^ 2 < p ∧ p < (866 + 1) * (866 + 2) :=
  ⟨751691, (lucas_prime 751691 2 [2, 5, 75169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_867 : ∃ p : ℕ, Nat.Prime p ∧ (867 + 1) ^ 2 < p ∧ p < (867 + 1) * (867 + 2) :=
  ⟨753427, (lucas_prime 753427 2 [2, 3, 3, 19, 2203] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_868 : ∃ p : ℕ, Nat.Prime p ∧ (868 + 1) ^ 2 < p ∧ p < (868 + 1) * (868 + 2) :=
  ⟨755171, (lucas_prime 755171 6 [2, 5, 13, 37, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_869 : ∃ p : ℕ, Nat.Prime p ∧ (869 + 1) ^ 2 < p ∧ p < (869 + 1) * (869 + 2) :=
  ⟨756919, (lucas_prime 756919 7 [2, 3, 3, 3, 107, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_870 : ∃ p : ℕ, Nat.Prime p ∧ (870 + 1) ^ 2 < p ∧ p < (870 + 1) * (870 + 2) :=
  ⟨758671, (lucas_prime 758671 6 [2, 3, 5, 11, 11, 11, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_871 : ∃ p : ℕ, Nat.Prime p ∧ (871 + 1) ^ 2 < p ∧ p < (871 + 1) * (871 + 2) :=
  ⟨760411, (lucas_prime 760411 10 [2, 3, 3, 5, 7, 17, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_872 : ∃ p : ℕ, Nat.Prime p ∧ (872 + 1) ^ 2 < p ∧ p < (872 + 1) * (872 + 2) :=
  ⟨762187, (lucas_prime 762187 2 [2, 3, 127031] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_873 : ∃ p : ℕ, Nat.Prime p ∧ (873 + 1) ^ 2 < p ∧ p < (873 + 1) * (873 + 2) :=
  ⟨763879, (lucas_prime 763879 6 [2, 3, 17, 7489] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_874 : ∃ p : ℕ, Nat.Prime p ∧ (874 + 1) ^ 2 < p ∧ p < (874 + 1) * (874 + 2) :=
  ⟨765649, (lucas_prime 765649 17 [2, 2, 2, 2, 3, 3, 13, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_875 : ∃ p : ℕ, Nat.Prime p ∧ (875 + 1) ^ 2 < p ∧ p < (875 + 1) * (875 + 2) :=
  ⟨767381, (lucas_prime 767381 2 [2, 2, 5, 17, 37, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_876 : ∃ p : ℕ, Nat.Prime p ∧ (876 + 1) ^ 2 < p ∧ p < (876 + 1) * (876 + 2) :=
  ⟨769147, (lucas_prime 769147 2 [2, 3, 7, 18313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_877 : ∃ p : ℕ, Nat.Prime p ∧ (877 + 1) ^ 2 < p ∧ p < (877 + 1) * (877 + 2) :=
  ⟨770897, (lucas_prime 770897 3 [2, 2, 2, 2, 7, 6883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_878 : ∃ p : ℕ, Nat.Prime p ∧ (878 + 1) ^ 2 < p ∧ p < (878 + 1) * (878 + 2) :=
  ⟨772649, (lucas_prime 772649 3 [2, 2, 2, 96581] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_879 : ∃ p : ℕ, Nat.Prime p ∧ (879 + 1) ^ 2 < p ∧ p < (879 + 1) * (879 + 2) :=
  ⟨774427, (lucas_prime 774427 3 [2, 3, 337, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_880 : ∃ p : ℕ, Nat.Prime p ∧ (880 + 1) ^ 2 < p ∧ p < (880 + 1) * (880 + 2) :=
  ⟨776173, (lucas_prime 776173 2 [2, 2, 3, 71, 911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_881 : ∃ p : ℕ, Nat.Prime p ∧ (881 + 1) ^ 2 < p ∧ p < (881 + 1) * (881 + 2) :=
  ⟨777977, (lucas_prime 777977 3 [2, 2, 2, 31, 3137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_882 : ∃ p : ℕ, Nat.Prime p ∧ (882 + 1) ^ 2 < p ∧ p < (882 + 1) * (882 + 2) :=
  ⟨779693, (lucas_prime 779693 2 [2, 2, 421, 463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_883 : ∃ p : ℕ, Nat.Prime p ∧ (883 + 1) ^ 2 < p ∧ p < (883 + 1) * (883 + 2) :=
  ⟨781481, (lucas_prime 781481 3 [2, 2, 2, 5, 7, 2791] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_884 : ∃ p : ℕ, Nat.Prime p ∧ (884 + 1) ^ 2 < p ∧ p < (884 + 1) * (884 + 2) :=
  ⟨783227, (lucas_prime 783227 2 [2, 391613] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_885 : ∃ p : ℕ, Nat.Prime p ∧ (885 + 1) ^ 2 < p ∧ p < (885 + 1) * (885 + 2) :=
  ⟨785003, (lucas_prime 785003 2 [2, 389, 1009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_886 : ∃ p : ℕ, Nat.Prime p ∧ (886 + 1) ^ 2 < p ∧ p < (886 + 1) * (886 + 2) :=
  ⟨786803, (lucas_prime 786803 2 [2, 393401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_887 : ∃ p : ℕ, Nat.Prime p ∧ (887 + 1) ^ 2 < p ∧ p < (887 + 1) * (887 + 2) :=
  ⟨788549, (lucas_prime 788549 2 [2, 2, 197137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_888 : ∃ p : ℕ, Nat.Prime p ∧ (888 + 1) ^ 2 < p ∧ p < (888 + 1) * (888 + 2) :=
  ⟨790327, (lucas_prime 790327 3 [2, 3, 3, 23, 23, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_889 : ∃ p : ℕ, Nat.Prime p ∧ (889 + 1) ^ 2 < p ∧ p < (889 + 1) * (889 + 2) :=
  ⟨792101, (lucas_prime 792101 2 [2, 2, 5, 5, 89, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_890 : ∃ p : ℕ, Nat.Prime p ∧ (890 + 1) ^ 2 < p ∧ p < (890 + 1) * (890 + 2) :=
  ⟨793889, (lucas_prime 793889 3 [2, 2, 2, 2, 2, 24809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_891 : ∃ p : ℕ, Nat.Prime p ∧ (891 + 1) ^ 2 < p ∧ p < (891 + 1) * (891 + 2) :=
  ⟨795667, (lucas_prime 795667 2 [2, 3, 132611] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_892 : ∃ p : ℕ, Nat.Prime p ∧ (892 + 1) ^ 2 < p ∧ p < (892 + 1) * (892 + 2) :=
  ⟨797473, (lucas_prime 797473 7 [2, 2, 2, 2, 2, 3, 3, 3, 13, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_893 : ∃ p : ℕ, Nat.Prime p ∧ (893 + 1) ^ 2 < p ∧ p < (893 + 1) * (893 + 2) :=
  ⟨799259, (lucas_prime 799259 2 [2, 137, 2917] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_894 : ∃ p : ℕ, Nat.Prime p ∧ (894 + 1) ^ 2 < p ∧ p < (894 + 1) * (894 + 2) :=
  ⟨801037, (lucas_prime 801037 2 [2, 2, 3, 3, 3, 7417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_895 : ∃ p : ℕ, Nat.Prime p ∧ (895 + 1) ^ 2 < p ∧ p < (895 + 1) * (895 + 2) :=
  ⟨802829, (lucas_prime 802829 3 [2, 2, 13, 15439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_896 : ∃ p : ℕ, Nat.Prime p ∧ (896 + 1) ^ 2 < p ∧ p < (896 + 1) * (896 + 2) :=
  ⟨804611, (lucas_prime 804611 2 [2, 5, 17, 4733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_897 : ∃ p : ℕ, Nat.Prime p ∧ (897 + 1) ^ 2 < p ∧ p < (897 + 1) * (897 + 2) :=
  ⟨806447, (lucas_prime 806447 5 [2, 17, 23719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_898 : ∃ p : ℕ, Nat.Prime p ∧ (898 + 1) ^ 2 < p ∧ p < (898 + 1) * (898 + 2) :=
  ⟨808211, (lucas_prime 808211 2 [2, 5, 13, 6217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_899 : ∃ p : ℕ, Nat.Prime p ∧ (899 + 1) ^ 2 < p ∧ p < (899 + 1) * (899 + 2) :=
  ⟨810013, (lucas_prime 810013 2 [2, 2, 3, 7, 9643] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_900 : ∃ p : ℕ, Nat.Prime p ∧ (900 + 1) ^ 2 < p ∧ p < (900 + 1) * (900 + 2) :=
  ⟨811819, (lucas_prime 811819 7 [2, 3, 3, 7, 17, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_751_775 (k : ℕ) (hlo : 751 ≤ k) (hhi : k ≤ 775) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_776_800 (k : ℕ) (hlo : 776 ≤ k) (hhi : k ≤ 800) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_801_825 (k : ℕ) (hlo : 801 ≤ k) (hhi : k ≤ 825) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_826_850 (k : ℕ) (hlo : 826 ≤ k) (hhi : k ≤ 850) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_851_875 (k : ℕ) (hlo : 851 ≤ k) (hhi : k ≤ 875) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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
private theorem block_876_900 (k : ℕ) (hlo : 876 ≤ k) (hhi : k ≤ 900) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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

private theorem of_range (k : ℕ) (hlo : 751 ≤ k) (hN : k ≤ 900) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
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

def H1 : Prop := ∀ k : ℕ, 750 < k → k ≤ 900 → (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

def H2 : Prop := ∀ k : ℕ, 900 < k → (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 751 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 900
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
