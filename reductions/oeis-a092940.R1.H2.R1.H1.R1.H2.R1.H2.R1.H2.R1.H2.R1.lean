import OMAReductions.R_oeis_a092940_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a092940.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at m = 840 (cases in [691, 840]). -/

namespace OMA.R_oeis_a092940_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_691 (hp : Nat.Prime (6 * 691 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 691 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 691 ∧ Nat.Prime (6 * (691 - d) + 1) ∧ Nat.Prime (6 * (691 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_692 (hp : Nat.Prime (6 * 692 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 692 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 692 ∧ Nat.Prime (6 * (692 - d) + 1) ∧ Nat.Prime (6 * (692 + d) + 1) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_693 (hp : Nat.Prime (6 * 693 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 693 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 693 ∧ Nat.Prime (6 * (693 - d) + 1) ∧ Nat.Prime (6 * (693 + d) + 1) :=
  ⟨10, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_694 (hp : Nat.Prime (6 * 694 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 694 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 694 ∧ Nat.Prime (6 * (694 - d) + 1) ∧ Nat.Prime (6 * (694 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_695 (hp : Nat.Prime (6 * 695 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 695 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 695 ∧ Nat.Prime (6 * (695 - d) + 1) ∧ Nat.Prime (6 * (695 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_696 (hp : Nat.Prime (6 * 696 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 696 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 696 ∧ Nat.Prime (6 * (696 - d) + 1) ∧ Nat.Prime (6 * (696 + d) + 1) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_697 (hp : Nat.Prime (6 * 697 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 697 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 697 ∧ Nat.Prime (6 * (697 - d) + 1) ∧ Nat.Prime (6 * (697 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_698 (hp : Nat.Prime (6 * 698 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 698 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 698 ∧ Nat.Prime (6 * (698 - d) + 1) ∧ Nat.Prime (6 * (698 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_699 (hp : Nat.Prime (6 * 699 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 699 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 699 ∧ Nat.Prime (6 * (699 - d) + 1) ∧ Nat.Prime (6 * (699 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_700 (hp : Nat.Prime (6 * 700 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 700 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 700 ∧ Nat.Prime (6 * (700 - d) + 1) ∧ Nat.Prime (6 * (700 + d) + 1) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_701 (hp : Nat.Prime (6 * 701 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 701 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 701 ∧ Nat.Prime (6 * (701 - d) + 1) ∧ Nat.Prime (6 * (701 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_702 (hp : Nat.Prime (6 * 702 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 702 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 702 ∧ Nat.Prime (6 * (702 - d) + 1) ∧ Nat.Prime (6 * (702 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_703 (hp : Nat.Prime (6 * 703 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 703 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 703 ∧ Nat.Prime (6 * (703 - d) + 1) ∧ Nat.Prime (6 * (703 + d) + 1) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_704 (hp : Nat.Prime (6 * 704 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 704 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 704 ∧ Nat.Prime (6 * (704 - d) + 1) ∧ Nat.Prime (6 * (704 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_705 (hp : Nat.Prime (6 * 705 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 705 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 705 ∧ Nat.Prime (6 * (705 - d) + 1) ∧ Nat.Prime (6 * (705 + d) + 1) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_706 (hp : Nat.Prime (6 * 706 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 706 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 706 ∧ Nat.Prime (6 * (706 - d) + 1) ∧ Nat.Prime (6 * (706 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_707 (hp : Nat.Prime (6 * 707 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 707 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 707 ∧ Nat.Prime (6 * (707 - d) + 1) ∧ Nat.Prime (6 * (707 + d) + 1) :=
  ⟨14, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_708 (hp : Nat.Prime (6 * 708 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 708 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 708 ∧ Nat.Prime (6 * (708 - d) + 1) ∧ Nat.Prime (6 * (708 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_709 (hp : Nat.Prime (6 * 709 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 709 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 709 ∧ Nat.Prime (6 * (709 - d) + 1) ∧ Nat.Prime (6 * (709 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_710 (hp : Nat.Prime (6 * 710 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 710 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 710 ∧ Nat.Prime (6 * (710 - d) + 1) ∧ Nat.Prime (6 * (710 + d) + 1) :=
  ⟨17, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_711 (hp : Nat.Prime (6 * 711 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 711 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 711 ∧ Nat.Prime (6 * (711 - d) + 1) ∧ Nat.Prime (6 * (711 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_712 (hp : Nat.Prime (6 * 712 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 712 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 712 ∧ Nat.Prime (6 * (712 - d) + 1) ∧ Nat.Prime (6 * (712 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_713 (hp : Nat.Prime (6 * 713 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 713 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 713 ∧ Nat.Prime (6 * (713 - d) + 1) ∧ Nat.Prime (6 * (713 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_714 (hp : Nat.Prime (6 * 714 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 714 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 714 ∧ Nat.Prime (6 * (714 - d) + 1) ∧ Nat.Prime (6 * (714 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_715 (hp : Nat.Prime (6 * 715 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 715 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 715 ∧ Nat.Prime (6 * (715 - d) + 1) ∧ Nat.Prime (6 * (715 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_716 (hp : Nat.Prime (6 * 716 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 716 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 716 ∧ Nat.Prime (6 * (716 - d) + 1) ∧ Nat.Prime (6 * (716 + d) + 1) :=
  ⟨11, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_717 (hp : Nat.Prime (6 * 717 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 717 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 717 ∧ Nat.Prime (6 * (717 - d) + 1) ∧ Nat.Prime (6 * (717 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_718 (hp : Nat.Prime (6 * 718 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 718 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 718 ∧ Nat.Prime (6 * (718 - d) + 1) ∧ Nat.Prime (6 * (718 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_719 (hp : Nat.Prime (6 * 719 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 719 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 719 ∧ Nat.Prime (6 * (719 - d) + 1) ∧ Nat.Prime (6 * (719 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_720 (hp : Nat.Prime (6 * 720 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 720 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 720 ∧ Nat.Prime (6 * (720 - d) + 1) ∧ Nat.Prime (6 * (720 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_721 (hp : Nat.Prime (6 * 721 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 721 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 721 ∧ Nat.Prime (6 * (721 - d) + 1) ∧ Nat.Prime (6 * (721 + d) + 1) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_722 (hp : Nat.Prime (6 * 722 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 722 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 722 ∧ Nat.Prime (6 * (722 - d) + 1) ∧ Nat.Prime (6 * (722 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_723 (hp : Nat.Prime (6 * 723 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 723 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 723 ∧ Nat.Prime (6 * (723 - d) + 1) ∧ Nat.Prime (6 * (723 + d) + 1) :=
  ⟨18, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_724 (hp : Nat.Prime (6 * 724 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 724 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 724 ∧ Nat.Prime (6 * (724 - d) + 1) ∧ Nat.Prime (6 * (724 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_725 (hp : Nat.Prime (6 * 725 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 725 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 725 ∧ Nat.Prime (6 * (725 - d) + 1) ∧ Nat.Prime (6 * (725 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_726 (hp : Nat.Prime (6 * 726 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 726 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 726 ∧ Nat.Prime (6 * (726 - d) + 1) ∧ Nat.Prime (6 * (726 + d) + 1) :=
  ⟨14, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_727 (hp : Nat.Prime (6 * 727 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 727 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 727 ∧ Nat.Prime (6 * (727 - d) + 1) ∧ Nat.Prime (6 * (727 + d) + 1) :=
  ⟨20, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_728 (hp : Nat.Prime (6 * 728 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 728 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 728 ∧ Nat.Prime (6 * (728 - d) + 1) ∧ Nat.Prime (6 * (728 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_729 (hp : Nat.Prime (6 * 729 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 729 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 729 ∧ Nat.Prime (6 * (729 - d) + 1) ∧ Nat.Prime (6 * (729 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_730 (hp : Nat.Prime (6 * 730 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 730 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 730 ∧ Nat.Prime (6 * (730 - d) + 1) ∧ Nat.Prime (6 * (730 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_731 (hp : Nat.Prime (6 * 731 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 731 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 731 ∧ Nat.Prime (6 * (731 - d) + 1) ∧ Nat.Prime (6 * (731 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_732 (hp : Nat.Prime (6 * 732 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 732 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 732 ∧ Nat.Prime (6 * (732 - d) + 1) ∧ Nat.Prime (6 * (732 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_733 (hp : Nat.Prime (6 * 733 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 733 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 733 ∧ Nat.Prime (6 * (733 - d) + 1) ∧ Nat.Prime (6 * (733 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_734 (hp : Nat.Prime (6 * 734 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 734 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 734 ∧ Nat.Prime (6 * (734 - d) + 1) ∧ Nat.Prime (6 * (734 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_735 (hp : Nat.Prime (6 * 735 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 735 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 735 ∧ Nat.Prime (6 * (735 - d) + 1) ∧ Nat.Prime (6 * (735 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_736 (hp : Nat.Prime (6 * 736 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 736 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 736 ∧ Nat.Prime (6 * (736 - d) + 1) ∧ Nat.Prime (6 * (736 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_737 (hp : Nat.Prime (6 * 737 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 737 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 737 ∧ Nat.Prime (6 * (737 - d) + 1) ∧ Nat.Prime (6 * (737 + d) + 1) :=
  ⟨10, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_738 (hp : Nat.Prime (6 * 738 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 738 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 738 ∧ Nat.Prime (6 * (738 - d) + 1) ∧ Nat.Prime (6 * (738 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_739 (hp : Nat.Prime (6 * 739 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 739 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 739 ∧ Nat.Prime (6 * (739 - d) + 1) ∧ Nat.Prime (6 * (739 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_740 (hp : Nat.Prime (6 * 740 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 740 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 740 ∧ Nat.Prime (6 * (740 - d) + 1) ∧ Nat.Prime (6 * (740 + d) + 1) :=
  ⟨13, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_741 (hp : Nat.Prime (6 * 741 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 741 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 741 ∧ Nat.Prime (6 * (741 - d) + 1) ∧ Nat.Prime (6 * (741 + d) + 1) :=
  ⟨20, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_742 (hp : Nat.Prime (6 * 742 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 742 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 742 ∧ Nat.Prime (6 * (742 - d) + 1) ∧ Nat.Prime (6 * (742 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_743 (hp : Nat.Prime (6 * 743 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 743 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 743 ∧ Nat.Prime (6 * (743 - d) + 1) ∧ Nat.Prime (6 * (743 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_744 (hp : Nat.Prime (6 * 744 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 744 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 744 ∧ Nat.Prime (6 * (744 - d) + 1) ∧ Nat.Prime (6 * (744 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_745 (hp : Nat.Prime (6 * 745 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 745 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 745 ∧ Nat.Prime (6 * (745 - d) + 1) ∧ Nat.Prime (6 * (745 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_746 (hp : Nat.Prime (6 * 746 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 746 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 746 ∧ Nat.Prime (6 * (746 - d) + 1) ∧ Nat.Prime (6 * (746 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_747 (hp : Nat.Prime (6 * 747 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 747 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 747 ∧ Nat.Prime (6 * (747 - d) + 1) ∧ Nat.Prime (6 * (747 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_748 (hp : Nat.Prime (6 * 748 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 748 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 748 ∧ Nat.Prime (6 * (748 - d) + 1) ∧ Nat.Prime (6 * (748 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_749 (hp : Nat.Prime (6 * 749 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 749 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 749 ∧ Nat.Prime (6 * (749 - d) + 1) ∧ Nat.Prime (6 * (749 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_750 (hp : Nat.Prime (6 * 750 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 750 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 750 ∧ Nat.Prime (6 * (750 - d) + 1) ∧ Nat.Prime (6 * (750 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_751 (hp : Nat.Prime (6 * 751 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 751 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 751 ∧ Nat.Prime (6 * (751 - d) + 1) ∧ Nat.Prime (6 * (751 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_752 (hp : Nat.Prime (6 * 752 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 752 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 752 ∧ Nat.Prime (6 * (752 - d) + 1) ∧ Nat.Prime (6 * (752 + d) + 1) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_753 (hp : Nat.Prime (6 * 753 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 753 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 753 ∧ Nat.Prime (6 * (753 - d) + 1) ∧ Nat.Prime (6 * (753 + d) + 1) :=
  ⟨12, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_754 (hp : Nat.Prime (6 * 754 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 754 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 754 ∧ Nat.Prime (6 * (754 - d) + 1) ∧ Nat.Prime (6 * (754 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_755 (hp : Nat.Prime (6 * 755 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 755 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 755 ∧ Nat.Prime (6 * (755 - d) + 1) ∧ Nat.Prime (6 * (755 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_756 (hp : Nat.Prime (6 * 756 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 756 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 756 ∧ Nat.Prime (6 * (756 - d) + 1) ∧ Nat.Prime (6 * (756 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_757 (hp : Nat.Prime (6 * 757 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 757 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 757 ∧ Nat.Prime (6 * (757 - d) + 1) ∧ Nat.Prime (6 * (757 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_758 (hp : Nat.Prime (6 * 758 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 758 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 758 ∧ Nat.Prime (6 * (758 - d) + 1) ∧ Nat.Prime (6 * (758 + d) + 1) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_759 (hp : Nat.Prime (6 * 759 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 759 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 759 ∧ Nat.Prime (6 * (759 - d) + 1) ∧ Nat.Prime (6 * (759 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_760 (hp : Nat.Prime (6 * 760 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 760 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 760 ∧ Nat.Prime (6 * (760 - d) + 1) ∧ Nat.Prime (6 * (760 + d) + 1) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_761 (hp : Nat.Prime (6 * 761 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 761 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 761 ∧ Nat.Prime (6 * (761 - d) + 1) ∧ Nat.Prime (6 * (761 + d) + 1) :=
  ⟨9, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_762 (hp : Nat.Prime (6 * 762 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 762 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 762 ∧ Nat.Prime (6 * (762 - d) + 1) ∧ Nat.Prime (6 * (762 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_763 (hp : Nat.Prime (6 * 763 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 763 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 763 ∧ Nat.Prime (6 * (763 - d) + 1) ∧ Nat.Prime (6 * (763 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_764 (hp : Nat.Prime (6 * 764 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 764 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 764 ∧ Nat.Prime (6 * (764 - d) + 1) ∧ Nat.Prime (6 * (764 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_765 (hp : Nat.Prime (6 * 765 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 765 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 765 ∧ Nat.Prime (6 * (765 - d) + 1) ∧ Nat.Prime (6 * (765 + d) + 1) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_766 (hp : Nat.Prime (6 * 766 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 766 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 766 ∧ Nat.Prime (6 * (766 - d) + 1) ∧ Nat.Prime (6 * (766 + d) + 1) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_767 (hp : Nat.Prime (6 * 767 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 767 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 767 ∧ Nat.Prime (6 * (767 - d) + 1) ∧ Nat.Prime (6 * (767 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_768 (hp : Nat.Prime (6 * 768 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 768 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 768 ∧ Nat.Prime (6 * (768 - d) + 1) ∧ Nat.Prime (6 * (768 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_769 (hp : Nat.Prime (6 * 769 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 769 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 769 ∧ Nat.Prime (6 * (769 - d) + 1) ∧ Nat.Prime (6 * (769 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_770 (hp : Nat.Prime (6 * 770 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 770 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 770 ∧ Nat.Prime (6 * (770 - d) + 1) ∧ Nat.Prime (6 * (770 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_771 (hp : Nat.Prime (6 * 771 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 771 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 771 ∧ Nat.Prime (6 * (771 - d) + 1) ∧ Nat.Prime (6 * (771 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_772 (hp : Nat.Prime (6 * 772 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 772 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 772 ∧ Nat.Prime (6 * (772 - d) + 1) ∧ Nat.Prime (6 * (772 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_773 (hp : Nat.Prime (6 * 773 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 773 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 773 ∧ Nat.Prime (6 * (773 - d) + 1) ∧ Nat.Prime (6 * (773 + d) + 1) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_774 (hp : Nat.Prime (6 * 774 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 774 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 774 ∧ Nat.Prime (6 * (774 - d) + 1) ∧ Nat.Prime (6 * (774 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_775 (hp : Nat.Prime (6 * 775 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 775 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 775 ∧ Nat.Prime (6 * (775 - d) + 1) ∧ Nat.Prime (6 * (775 + d) + 1) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_776 (hp : Nat.Prime (6 * 776 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 776 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 776 ∧ Nat.Prime (6 * (776 - d) + 1) ∧ Nat.Prime (6 * (776 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_777 (hp : Nat.Prime (6 * 777 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 777 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 777 ∧ Nat.Prime (6 * (777 - d) + 1) ∧ Nat.Prime (6 * (777 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_778 (hp : Nat.Prime (6 * 778 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 778 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 778 ∧ Nat.Prime (6 * (778 - d) + 1) ∧ Nat.Prime (6 * (778 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_779 (hp : Nat.Prime (6 * 779 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 779 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 779 ∧ Nat.Prime (6 * (779 - d) + 1) ∧ Nat.Prime (6 * (779 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_780 (hp : Nat.Prime (6 * 780 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 780 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 780 ∧ Nat.Prime (6 * (780 - d) + 1) ∧ Nat.Prime (6 * (780 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_781 (hp : Nat.Prime (6 * 781 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 781 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 781 ∧ Nat.Prime (6 * (781 - d) + 1) ∧ Nat.Prime (6 * (781 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_782 (hp : Nat.Prime (6 * 782 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 782 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 782 ∧ Nat.Prime (6 * (782 - d) + 1) ∧ Nat.Prime (6 * (782 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_783 (hp : Nat.Prime (6 * 783 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 783 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 783 ∧ Nat.Prime (6 * (783 - d) + 1) ∧ Nat.Prime (6 * (783 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_784 (hp : Nat.Prime (6 * 784 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 784 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 784 ∧ Nat.Prime (6 * (784 - d) + 1) ∧ Nat.Prime (6 * (784 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_785 (hp : Nat.Prime (6 * 785 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 785 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 785 ∧ Nat.Prime (6 * (785 - d) + 1) ∧ Nat.Prime (6 * (785 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_786 (hp : Nat.Prime (6 * 786 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 786 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 786 ∧ Nat.Prime (6 * (786 - d) + 1) ∧ Nat.Prime (6 * (786 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_787 (hp : Nat.Prime (6 * 787 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 787 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 787 ∧ Nat.Prime (6 * (787 - d) + 1) ∧ Nat.Prime (6 * (787 + d) + 1) :=
  ⟨10, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_788 (hp : Nat.Prime (6 * 788 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 788 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 788 ∧ Nat.Prime (6 * (788 - d) + 1) ∧ Nat.Prime (6 * (788 + d) + 1) :=
  ⟨12, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_789 (hp : Nat.Prime (6 * 789 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 789 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 789 ∧ Nat.Prime (6 * (789 - d) + 1) ∧ Nat.Prime (6 * (789 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_790 (hp : Nat.Prime (6 * 790 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 790 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 790 ∧ Nat.Prime (6 * (790 - d) + 1) ∧ Nat.Prime (6 * (790 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_791 (hp : Nat.Prime (6 * 791 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 791 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 791 ∧ Nat.Prime (6 * (791 - d) + 1) ∧ Nat.Prime (6 * (791 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_792 (hp : Nat.Prime (6 * 792 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 792 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 792 ∧ Nat.Prime (6 * (792 - d) + 1) ∧ Nat.Prime (6 * (792 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_793 (hp : Nat.Prime (6 * 793 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 793 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 793 ∧ Nat.Prime (6 * (793 - d) + 1) ∧ Nat.Prime (6 * (793 + d) + 1) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_794 (hp : Nat.Prime (6 * 794 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 794 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 794 ∧ Nat.Prime (6 * (794 - d) + 1) ∧ Nat.Prime (6 * (794 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_795 (hp : Nat.Prime (6 * 795 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 795 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 795 ∧ Nat.Prime (6 * (795 - d) + 1) ∧ Nat.Prime (6 * (795 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_796 (hp : Nat.Prime (6 * 796 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 796 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 796 ∧ Nat.Prime (6 * (796 - d) + 1) ∧ Nat.Prime (6 * (796 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_797 (hp : Nat.Prime (6 * 797 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 797 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 797 ∧ Nat.Prime (6 * (797 - d) + 1) ∧ Nat.Prime (6 * (797 + d) + 1) :=
  ⟨20, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_798 (hp : Nat.Prime (6 * 798 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 798 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 798 ∧ Nat.Prime (6 * (798 - d) + 1) ∧ Nat.Prime (6 * (798 + d) + 1) :=
  ⟨28, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_799 (hp : Nat.Prime (6 * 799 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 799 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 799 ∧ Nat.Prime (6 * (799 - d) + 1) ∧ Nat.Prime (6 * (799 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_800 (hp : Nat.Prime (6 * 800 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 800 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 800 ∧ Nat.Prime (6 * (800 - d) + 1) ∧ Nat.Prime (6 * (800 + d) + 1) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_801 (hp : Nat.Prime (6 * 801 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 801 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 801 ∧ Nat.Prime (6 * (801 - d) + 1) ∧ Nat.Prime (6 * (801 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_802 (hp : Nat.Prime (6 * 802 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 802 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 802 ∧ Nat.Prime (6 * (802 - d) + 1) ∧ Nat.Prime (6 * (802 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_803 (hp : Nat.Prime (6 * 803 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 803 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 803 ∧ Nat.Prime (6 * (803 - d) + 1) ∧ Nat.Prime (6 * (803 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_804 (hp : Nat.Prime (6 * 804 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 804 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 804 ∧ Nat.Prime (6 * (804 - d) + 1) ∧ Nat.Prime (6 * (804 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_805 (hp : Nat.Prime (6 * 805 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 805 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 805 ∧ Nat.Prime (6 * (805 - d) + 1) ∧ Nat.Prime (6 * (805 + d) + 1) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_806 (hp : Nat.Prime (6 * 806 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 806 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 806 ∧ Nat.Prime (6 * (806 - d) + 1) ∧ Nat.Prime (6 * (806 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_807 (hp : Nat.Prime (6 * 807 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 807 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 807 ∧ Nat.Prime (6 * (807 - d) + 1) ∧ Nat.Prime (6 * (807 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_808 (hp : Nat.Prime (6 * 808 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 808 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 808 ∧ Nat.Prime (6 * (808 - d) + 1) ∧ Nat.Prime (6 * (808 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_809 (hp : Nat.Prime (6 * 809 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 809 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 809 ∧ Nat.Prime (6 * (809 - d) + 1) ∧ Nat.Prime (6 * (809 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_810 (hp : Nat.Prime (6 * 810 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 810 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 810 ∧ Nat.Prime (6 * (810 - d) + 1) ∧ Nat.Prime (6 * (810 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_811 (hp : Nat.Prime (6 * 811 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 811 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 811 ∧ Nat.Prime (6 * (811 - d) + 1) ∧ Nat.Prime (6 * (811 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_812 (hp : Nat.Prime (6 * 812 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 812 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 812 ∧ Nat.Prime (6 * (812 - d) + 1) ∧ Nat.Prime (6 * (812 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_813 (hp : Nat.Prime (6 * 813 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 813 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 813 ∧ Nat.Prime (6 * (813 - d) + 1) ∧ Nat.Prime (6 * (813 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_814 (hp : Nat.Prime (6 * 814 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 814 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 814 ∧ Nat.Prime (6 * (814 - d) + 1) ∧ Nat.Prime (6 * (814 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_815 (hp : Nat.Prime (6 * 815 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 815 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 815 ∧ Nat.Prime (6 * (815 - d) + 1) ∧ Nat.Prime (6 * (815 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_816 (hp : Nat.Prime (6 * 816 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 816 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 816 ∧ Nat.Prime (6 * (816 - d) + 1) ∧ Nat.Prime (6 * (816 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_817 (hp : Nat.Prime (6 * 817 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 817 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 817 ∧ Nat.Prime (6 * (817 - d) + 1) ∧ Nat.Prime (6 * (817 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_818 (hp : Nat.Prime (6 * 818 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 818 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 818 ∧ Nat.Prime (6 * (818 - d) + 1) ∧ Nat.Prime (6 * (818 + d) + 1) :=
  ⟨8, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_819 (hp : Nat.Prime (6 * 819 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 819 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 819 ∧ Nat.Prime (6 * (819 - d) + 1) ∧ Nat.Prime (6 * (819 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_820 (hp : Nat.Prime (6 * 820 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 820 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 820 ∧ Nat.Prime (6 * (820 - d) + 1) ∧ Nat.Prime (6 * (820 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_821 (hp : Nat.Prime (6 * 821 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 821 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 821 ∧ Nat.Prime (6 * (821 - d) + 1) ∧ Nat.Prime (6 * (821 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_822 (hp : Nat.Prime (6 * 822 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 822 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 822 ∧ Nat.Prime (6 * (822 - d) + 1) ∧ Nat.Prime (6 * (822 + d) + 1) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_823 (hp : Nat.Prime (6 * 823 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 823 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 823 ∧ Nat.Prime (6 * (823 - d) + 1) ∧ Nat.Prime (6 * (823 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_824 (hp : Nat.Prime (6 * 824 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 824 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 824 ∧ Nat.Prime (6 * (824 - d) + 1) ∧ Nat.Prime (6 * (824 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_825 (hp : Nat.Prime (6 * 825 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 825 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 825 ∧ Nat.Prime (6 * (825 - d) + 1) ∧ Nat.Prime (6 * (825 + d) + 1) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_826 (hp : Nat.Prime (6 * 826 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 826 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 826 ∧ Nat.Prime (6 * (826 - d) + 1) ∧ Nat.Prime (6 * (826 + d) + 1) :=
  ⟨9, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_827 (hp : Nat.Prime (6 * 827 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 827 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 827 ∧ Nat.Prime (6 * (827 - d) + 1) ∧ Nat.Prime (6 * (827 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_828 (hp : Nat.Prime (6 * 828 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 828 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 828 ∧ Nat.Prime (6 * (828 - d) + 1) ∧ Nat.Prime (6 * (828 + d) + 1) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_829 (hp : Nat.Prime (6 * 829 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 829 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 829 ∧ Nat.Prime (6 * (829 - d) + 1) ∧ Nat.Prime (6 * (829 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_830 (hp : Nat.Prime (6 * 830 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 830 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 830 ∧ Nat.Prime (6 * (830 - d) + 1) ∧ Nat.Prime (6 * (830 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_831 (hp : Nat.Prime (6 * 831 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 831 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 831 ∧ Nat.Prime (6 * (831 - d) + 1) ∧ Nat.Prime (6 * (831 + d) + 1) :=
  ⟨6, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_832 (hp : Nat.Prime (6 * 832 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 832 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 832 ∧ Nat.Prime (6 * (832 - d) + 1) ∧ Nat.Prime (6 * (832 + d) + 1) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_833 (hp : Nat.Prime (6 * 833 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 833 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 833 ∧ Nat.Prime (6 * (833 - d) + 1) ∧ Nat.Prime (6 * (833 + d) + 1) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_834 (hp : Nat.Prime (6 * 834 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 834 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 834 ∧ Nat.Prime (6 * (834 - d) + 1) ∧ Nat.Prime (6 * (834 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_835 (hp : Nat.Prime (6 * 835 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 835 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 835 ∧ Nat.Prime (6 * (835 - d) + 1) ∧ Nat.Prime (6 * (835 + d) + 1) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_836 (hp : Nat.Prime (6 * 836 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 836 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 836 ∧ Nat.Prime (6 * (836 - d) + 1) ∧ Nat.Prime (6 * (836 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_837 (hp : Nat.Prime (6 * 837 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 837 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 837 ∧ Nat.Prime (6 * (837 - d) + 1) ∧ Nat.Prime (6 * (837 + d) + 1) :=
  ⟨6, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_838 (hp : Nat.Prime (6 * 838 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 838 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 838 ∧ Nat.Prime (6 * (838 - d) + 1) ∧ Nat.Prime (6 * (838 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_839 (hp : Nat.Prime (6 * 839 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 839 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 839 ∧ Nat.Prime (6 * (839 - d) + 1) ∧ Nat.Prime (6 * (839 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_840 (hp : Nat.Prime (6 * 840 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 840 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 840 ∧ Nat.Prime (6 * (840 - d) + 1) ∧ Nat.Prime (6 * (840 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)

private theorem block_691_715 (m : ℕ) (hlo : 691 ≤ m) (hhi : m ≤ 715) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_691 h0 h1
  · exact exists_692 h0 h1
  · exact exists_693 h0 h1
  · exact exists_694 h0 h1
  · exact exists_695 h0 h1
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1
  · exact exists_701 h0 h1
  · exact exists_702 h0 h1
  · exact exists_703 h0 h1
  · exact exists_704 h0 h1
  · exact exists_705 h0 h1
  · exact exists_706 h0 h1
  · exact exists_707 h0 h1
  · exact exists_708 h0 h1
  · exact exists_709 h0 h1
  · exact exists_710 h0 h1
  · exact exists_711 h0 h1
  · exact exists_712 h0 h1
  · exact exists_713 h0 h1
  · exact exists_714 h0 h1
  · exact exists_715 h0 h1
private theorem block_716_740 (m : ℕ) (hlo : 716 ≤ m) (hhi : m ≤ 740) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_716 h0 h1
  · exact exists_717 h0 h1
  · exact exists_718 h0 h1
  · exact exists_719 h0 h1
  · exact exists_720 h0 h1
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
  · exact exists_726 h0 h1
  · exact exists_727 h0 h1
  · exact exists_728 h0 h1
  · exact exists_729 h0 h1
  · exact exists_730 h0 h1
  · exact exists_731 h0 h1
  · exact exists_732 h0 h1
  · exact exists_733 h0 h1
  · exact exists_734 h0 h1
  · exact exists_735 h0 h1
  · exact exists_736 h0 h1
  · exact exists_737 h0 h1
  · exact exists_738 h0 h1
  · exact exists_739 h0 h1
  · exact exists_740 h0 h1
private theorem block_741_765 (m : ℕ) (hlo : 741 ≤ m) (hhi : m ≤ 765) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_741 h0 h1
  · exact exists_742 h0 h1
  · exact exists_743 h0 h1
  · exact exists_744 h0 h1
  · exact exists_745 h0 h1
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1
  · exact exists_751 h0 h1
  · exact exists_752 h0 h1
  · exact exists_753 h0 h1
  · exact exists_754 h0 h1
  · exact exists_755 h0 h1
  · exact exists_756 h0 h1
  · exact exists_757 h0 h1
  · exact exists_758 h0 h1
  · exact exists_759 h0 h1
  · exact exists_760 h0 h1
  · exact exists_761 h0 h1
  · exact exists_762 h0 h1
  · exact exists_763 h0 h1
  · exact exists_764 h0 h1
  · exact exists_765 h0 h1
private theorem block_766_790 (m : ℕ) (hlo : 766 ≤ m) (hhi : m ≤ 790) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_766 h0 h1
  · exact exists_767 h0 h1
  · exact exists_768 h0 h1
  · exact exists_769 h0 h1
  · exact exists_770 h0 h1
  · exact exists_771 h0 h1
  · exact exists_772 h0 h1
  · exact exists_773 h0 h1
  · exact exists_774 h0 h1
  · exact exists_775 h0 h1
  · exact exists_776 h0 h1
  · exact exists_777 h0 h1
  · exact exists_778 h0 h1
  · exact exists_779 h0 h1
  · exact exists_780 h0 h1
  · exact exists_781 h0 h1
  · exact exists_782 h0 h1
  · exact exists_783 h0 h1
  · exact exists_784 h0 h1
  · exact exists_785 h0 h1
  · exact exists_786 h0 h1
  · exact exists_787 h0 h1
  · exact exists_788 h0 h1
  · exact exists_789 h0 h1
  · exact exists_790 h0 h1
private theorem block_791_815 (m : ℕ) (hlo : 791 ≤ m) (hhi : m ≤ 815) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_791 h0 h1
  · exact exists_792 h0 h1
  · exact exists_793 h0 h1
  · exact exists_794 h0 h1
  · exact exists_795 h0 h1
  · exact exists_796 h0 h1
  · exact exists_797 h0 h1
  · exact exists_798 h0 h1
  · exact exists_799 h0 h1
  · exact exists_800 h0 h1
  · exact exists_801 h0 h1
  · exact exists_802 h0 h1
  · exact exists_803 h0 h1
  · exact exists_804 h0 h1
  · exact exists_805 h0 h1
  · exact exists_806 h0 h1
  · exact exists_807 h0 h1
  · exact exists_808 h0 h1
  · exact exists_809 h0 h1
  · exact exists_810 h0 h1
  · exact exists_811 h0 h1
  · exact exists_812 h0 h1
  · exact exists_813 h0 h1
  · exact exists_814 h0 h1
  · exact exists_815 h0 h1
private theorem block_816_840 (m : ℕ) (hlo : 816 ≤ m) (hhi : m ≤ 840) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_816 h0 h1
  · exact exists_817 h0 h1
  · exact exists_818 h0 h1
  · exact exists_819 h0 h1
  · exact exists_820 h0 h1
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
  · exact exists_826 h0 h1
  · exact exists_827 h0 h1
  · exact exists_828 h0 h1
  · exact exists_829 h0 h1
  · exact exists_830 h0 h1
  · exact exists_831 h0 h1
  · exact exists_832 h0 h1
  · exact exists_833 h0 h1
  · exact exists_834 h0 h1
  · exact exists_835 h0 h1
  · exact exists_836 h0 h1
  · exact exists_837 h0 h1
  · exact exists_838 h0 h1
  · exact exists_839 h0 h1
  · exact exists_840 h0 h1

private theorem of_range (m : ℕ) (hlo : 691 ≤ m) (hN : m ≤ 840) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  rcases Nat.lt_or_ge m 716 with h716 | h716
  · exact block_691_715 m hlo (Nat.lt_succ_iff.mp h716) h0 h1
  rcases Nat.lt_or_ge m 741 with h741 | h741
  · exact block_716_740 m h716 (Nat.lt_succ_iff.mp h741) h0 h1
  rcases Nat.lt_or_ge m 766 with h766 | h766
  · exact block_741_765 m h741 (Nat.lt_succ_iff.mp h766) h0 h1
  rcases Nat.lt_or_ge m 791 with h791 | h791
  · exact block_766_790 m h766 (Nat.lt_succ_iff.mp h791) h0 h1
  rcases Nat.lt_or_ge m 816 with h816 | h816
  · exact block_791_815 m h791 (Nat.lt_succ_iff.mp h816) h0 h1
  exact block_816_840 m h816 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 690 < m → m ≤ 840 → Nat.Prime (6 * m + 1) → ¬ Nat.Prime (2 * (6 * m + 1) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1)

def H2 : Prop := ∀ m : ℕ, 840 < m → Nat.Prime (6 * m + 1) → ¬ Nat.Prime (2 * (6 * m + 1) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1)

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 691 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a092940_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 840
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a092940_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
