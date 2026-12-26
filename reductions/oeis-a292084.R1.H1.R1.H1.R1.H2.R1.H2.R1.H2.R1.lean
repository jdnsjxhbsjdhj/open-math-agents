import OMAReductions.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a292084.R1.H1.R1.H1.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_601 (hm : 601 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 601 - 1) * q :=
  by omega
private theorem exists_602 (hm : 602 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 602 - 1) * q :=
  ⟨17443, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (hm : 603 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 603 - 1) * q :=
  by omega
private theorem exists_604 (hm : 604 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 604 - 1) * q :=
  ⟨10259, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (hm : 605 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 605 - 1) * q :=
  by omega
private theorem exists_606 (hm : 606 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 606 - 1) * q :=
  ⟨44201, 73, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (hm : 607 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 607 - 1) * q :=
  by omega
private theorem exists_608 (hm : 608 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 608 - 1) * q :=
  ⟨3037, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (hm : 609 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 609 - 1) * q :=
  by omega
private theorem exists_610 (hm : 610 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 610 - 1) * q :=
  ⟨24989, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (hm : 611 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 611 - 1) * q :=
  by omega
private theorem exists_612 (hm : 612 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 612 - 1) * q :=
  ⟨7949, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (hm : 613 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 613 - 1) * q :=
  by omega
private theorem exists_614 (hm : 614 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 614 - 1) * q :=
  ⟨3067, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (hm : 615 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 615 - 1) * q :=
  by omega
private theorem exists_616 (hm : 616 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 616 - 1) * q :=
  ⟨10463, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (hm : 617 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 617 - 1) * q :=
  by omega
private theorem exists_618 (hm : 618 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 618 - 1) * q :=
  ⟨45077, 73, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (hm : 619 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 619 - 1) * q :=
  by omega
private theorem exists_620 (hm : 620 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 620 - 1) * q :=
  ⟨8053, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (hm : 621 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 621 - 1) * q :=
  by omega
private theorem exists_622 (hm : 622 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 622 - 1) * q :=
  ⟨32939, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (hm : 623 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 623 - 1) * q :=
  by omega
private theorem exists_624 (hm : 624 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 624 - 1) * q :=
  ⟨67961, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (hm : 625 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 625 - 1) * q :=
  by omega
private theorem exists_626 (hm : 626 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 626 - 1) * q :=
  ⟨23143, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (hm : 627 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 627 - 1) * q :=
  by omega
private theorem exists_628 (hm : 628 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 628 - 1) * q :=
  ⟨3137, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (hm : 629 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 629 - 1) * q :=
  by omega
private theorem exists_630 (hm : 630 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 630 - 1) * q :=
  ⟨23291, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (hm : 631 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 631 - 1) * q :=
  by omega
private theorem exists_632 (hm : 632 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 632 - 1) * q :=
  ⟨8209, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (hm : 633 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 633 - 1) * q :=
  by omega
private theorem exists_634 (hm : 634 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 634 - 1) * q :=
  ⟨3167, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (hm : 635 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 635 - 1) * q :=
  by omega
private theorem exists_636 (hm : 636 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 636 - 1) * q :=
  ⟨61643, 97, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (hm : 637 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 637 - 1) * q :=
  by omega
private theorem exists_638 (hm : 638 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 638 - 1) * q :=
  ⟨3187, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hm : 639 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 639 - 1) * q :=
  by omega
private theorem exists_640 (hm : 640 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 640 - 1) * q :=
  ⟨33893, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (hm : 641 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 641 - 1) * q :=
  by omega
private theorem exists_642 (hm : 642 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 642 - 1) * q :=
  ⟨46829, 73, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (hm : 643 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 643 - 1) * q :=
  by omega
private theorem exists_644 (hm : 644 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 644 - 1) * q :=
  ⟨3217, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (hm : 645 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 645 - 1) * q :=
  by omega
private theorem exists_646 (hm : 646 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 646 - 1) * q :=
  ⟨10973, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (hm : 647 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 647 - 1) * q :=
  by omega
private theorem exists_648 (hm : 648 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 648 - 1) * q :=
  ⟨23957, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (hm : 649 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 649 - 1) * q :=
  by omega
private theorem exists_650 (hm : 650 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 650 - 1) * q :=
  ⟨8443, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (hm : 651 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 651 - 1) * q :=
  by omega
private theorem exists_652 (hm : 652 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 652 - 1) * q :=
  ⟨3257, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (hm : 653 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 653 - 1) * q :=
  by omega
private theorem exists_654 (hm : 654 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 654 - 1) * q :=
  ⟨24179, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (hm : 655 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 655 - 1) * q :=
  by omega
private theorem exists_656 (hm : 656 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 656 - 1) * q :=
  ⟨8521, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (hm : 657 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 657 - 1) * q :=
  by omega
private theorem exists_658 (hm : 658 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 658 - 1) * q :=
  ⟨11177, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (hm : 659 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 659 - 1) * q :=
  by omega
private theorem exists_660 (hm : 660 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 660 - 1) * q :=
  ⟨8573, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (hm : 661 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 661 - 1) * q :=
  by omega
private theorem exists_662 (hm : 662 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 662 - 1) * q :=
  ⟨3307, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (hm : 663 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 663 - 1) * q :=
  by omega
private theorem exists_664 (hm : 664 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 664 - 1) * q :=
  ⟨11279, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (hm : 665 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 665 - 1) * q :=
  by omega
private theorem exists_666 (hm : 666 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 666 - 1) * q :=
  ⟨24623, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (hm : 667 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 667 - 1) * q :=
  by omega
private theorem exists_668 (hm : 668 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 668 - 1) * q :=
  ⟨8677, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (hm : 669 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 669 - 1) * q :=
  by omega
private theorem exists_670 (hm : 670 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 670 - 1) * q :=
  ⟨3347, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (hm : 671 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 671 - 1) * q :=
  by omega
private theorem exists_672 (hm : 672 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 672 - 1) * q :=
  ⟨40961, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (hm : 673 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 673 - 1) * q :=
  by omega
private theorem exists_674 (hm : 674 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 674 - 1) * q :=
  ⟨19531, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (hm : 675 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 675 - 1) * q :=
  by omega
private theorem exists_676 (hm : 676 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 676 - 1) * q :=
  ⟨11483, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (hm : 677 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 677 - 1) * q :=
  by omega
private theorem exists_678 (hm : 678 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 678 - 1) * q :=
  ⟨8807, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (hm : 679 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 679 - 1) * q :=
  by omega
private theorem exists_680 (hm : 680 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 680 - 1) * q :=
  ⟨11551, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (hm : 681 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 681 - 1) * q :=
  by omega
private theorem exists_682 (hm : 682 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 682 - 1) * q :=
  ⟨3407, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (hm : 683 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 683 - 1) * q :=
  by omega
private theorem exists_684 (hm : 684 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 684 - 1) * q :=
  ⟨107309, 157, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (hm : 685 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 685 - 1) * q :=
  by omega
private theorem exists_686 (hm : 686 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 686 - 1) * q :=
  ⟨74719, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (hm : 687 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 687 - 1) * q :=
  by omega
private theorem exists_688 (hm : 688 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 688 - 1) * q :=
  ⟨19937, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (hm : 689 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 689 - 1) * q :=
  by omega
private theorem exists_690 (hm : 690 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 690 - 1) * q :=
  ⟨8963, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (hm : 691 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 691 - 1) * q :=
  by omega
private theorem exists_692 (hm : 692 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 692 - 1) * q :=
  ⟨3457, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (hm : 693 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 693 - 1) * q :=
  by omega
private theorem exists_694 (hm : 694 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 694 - 1) * q :=
  ⟨3467, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (hm : 695 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 695 - 1) * q :=
  by omega
private theorem exists_696 (hm : 696 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 696 - 1) * q :=
  ⟨9041, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (hm : 697 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 697 - 1) * q :=
  by omega
private theorem exists_698 (hm : 698 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 698 - 1) * q :=
  ⟨9067, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (hm : 699 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 699 - 1) * q :=
  by omega
private theorem exists_700 (hm : 700 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 700 - 1) * q :=
  ⟨79043, 113, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (hm : 701 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 701 - 1) * q :=
  by omega
private theorem exists_702 (hm : 702 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 702 - 1) * q :=
  ⟨76463, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (hm : 703 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 703 - 1) * q :=
  by omega
private theorem exists_704 (hm : 704 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 704 - 1) * q :=
  ⟨3517, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (hm : 705 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 705 - 1) * q :=
  by omega
private theorem exists_706 (hm : 706 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 706 - 1) * q :=
  ⟨3527, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (hm : 707 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 707 - 1) * q :=
  by omega
private theorem exists_708 (hm : 708 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 708 - 1) * q :=
  ⟨26177, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (hm : 709 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 709 - 1) * q :=
  by omega
private theorem exists_710 (hm : 710 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 710 - 1) * q :=
  ⟨3547, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (hm : 711 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 711 - 1) * q :=
  by omega
private theorem exists_712 (hm : 712 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 712 - 1) * q :=
  ⟨3557, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (hm : 713 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 713 - 1) * q :=
  by omega
private theorem exists_714 (hm : 714 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 714 - 1) * q :=
  ⟨26399, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (hm : 715 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 715 - 1) * q :=
  by omega
private theorem exists_716 (hm : 716 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 716 - 1) * q :=
  ⟨12163, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (hm : 717 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 717 - 1) * q :=
  by omega
private theorem exists_718 (hm : 718 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 718 - 1) * q :=
  ⟨12197, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (hm : 719 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 719 - 1) * q :=
  by omega
private theorem exists_720 (hm : 720 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 720 - 1) * q :=
  ⟨43889, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 (hm : 721 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 721 - 1) * q :=
  by omega
private theorem exists_722 (hm : 722 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 722 - 1) * q :=
  ⟨3607, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (hm : 723 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 723 - 1) * q :=
  by omega
private theorem exists_724 (hm : 724 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 724 - 1) * q :=
  ⟨3617, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (hm : 725 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 725 - 1) * q :=
  by omega
private theorem exists_726 (hm : 726 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 726 - 1) * q :=
  ⟨9431, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (hm : 727 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 727 - 1) * q :=
  by omega
private theorem exists_728 (hm : 728 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 728 - 1) * q :=
  ⟨3637, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (hm : 729 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 729 - 1) * q :=
  by omega
private theorem exists_730 (hm : 730 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 730 - 1) * q :=
  ⟨12401, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (hm : 731 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 731 - 1) * q :=
  by omega
private theorem exists_732 (hm : 732 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 732 - 1) * q :=
  ⟨44621, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (hm : 733 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 733 - 1) * q :=
  by omega
private theorem exists_734 (hm : 734 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 734 - 1) * q :=
  ⟨132763, 181, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (hm : 735 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 735 - 1) * q :=
  by omega
private theorem exists_736 (hm : 736 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 736 - 1) * q :=
  ⟨3677, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (hm : 737 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 737 - 1) * q :=
  by omega
private theorem exists_738 (hm : 738 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 738 - 1) * q :=
  ⟨9587, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (hm : 739 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 739 - 1) * q :=
  by omega
private theorem exists_740 (hm : 740 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 740 - 1) * q :=
  ⟨3697, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (hm : 741 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 741 - 1) * q :=
  by omega
private theorem exists_742 (hm : 742 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 742 - 1) * q :=
  ⟨21503, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (hm : 743 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 743 - 1) * q :=
  by omega
private theorem exists_744 (hm : 744 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 744 - 1) * q :=
  ⟨27509, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (hm : 745 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 745 - 1) * q :=
  by omega
private theorem exists_746 (hm : 746 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 746 - 1) * q :=
  ⟨3727, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (hm : 747 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 747 - 1) * q :=
  by omega
private theorem exists_748 (hm : 748 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 748 - 1) * q :=
  ⟨84467, 113, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (hm : 749 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 749 - 1) * q :=
  by omega
private theorem exists_750 (hm : 750 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 750 - 1) * q :=
  ⟨9743, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0
  exact block_726_750 n h726 hN h0

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

def H2 : Prop := ∀ n : ℕ, 750 < n → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
