import OMAReductions.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083339.R1.H2.R1.H3.R1.H2.R1.H2.R1 at k = 752 (cases in [603, 752]). -/

namespace OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_603 (hm : 603 % 6 = 5) (hk : ¬ Nat.Prime 603) (hk2 : ¬ (2 * 603 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 603 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_604 (hm : 604 % 6 = 5) (hk : ¬ Nat.Prime 604) (hk2 : ¬ (2 * 604 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 604 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_605 (hm : 605 % 6 = 5) (hk : ¬ Nat.Prime 605) (hk2 : ¬ (2 * 605 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 605 :=
  ⟨17, 1193, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (hm : 606 % 6 = 5) (hk : ¬ Nat.Prime 606) (hk2 : ¬ (2 * 606 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 606 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_607 (hm : 607 % 6 = 5) (hk : ¬ Nat.Prime 607) (hk2 : ¬ (2 * 607 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 607 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_608 (hm : 608 % 6 = 5) (hk : ¬ Nat.Prime 608) (hk2 : ¬ (2 * 608 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 608 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_609 (hm : 609 % 6 = 5) (hk : ¬ Nat.Prime 609) (hk2 : ¬ (2 * 609 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 609 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_610 (hm : 610 % 6 = 5) (hk : ¬ Nat.Prime 610) (hk2 : ¬ (2 * 610 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 610 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_611 (hm : 611 % 6 = 5) (hk : ¬ Nat.Prime 611) (hk2 : ¬ (2 * 611 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 611 :=
  ⟨5, 1217, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (hm : 612 % 6 = 5) (hk : ¬ Nat.Prime 612) (hk2 : ¬ (2 * 612 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 612 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_613 (hm : 613 % 6 = 5) (hk : ¬ Nat.Prime 613) (hk2 : ¬ (2 * 613 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 613 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_614 (hm : 614 % 6 = 5) (hk : ¬ Nat.Prime 614) (hk2 : ¬ (2 * 614 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 614 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_615 (hm : 615 % 6 = 5) (hk : ¬ Nat.Prime 615) (hk2 : ¬ (2 * 615 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 615 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_616 (hm : 616 % 6 = 5) (hk : ¬ Nat.Prime 616) (hk2 : ¬ (2 * 616 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 616 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_617 (hm : 617 % 6 = 5) (hk : ¬ Nat.Prime 617) (hk2 : ¬ (2 * 617 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 617 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_618 (hm : 618 % 6 = 5) (hk : ¬ Nat.Prime 618) (hk2 : ¬ (2 * 618 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 618 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_619 (hm : 619 % 6 = 5) (hk : ¬ Nat.Prime 619) (hk2 : ¬ (2 * 619 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 619 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_620 (hm : 620 % 6 = 5) (hk : ¬ Nat.Prime 620) (hk2 : ¬ (2 * 620 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 620 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_621 (hm : 621 % 6 = 5) (hk : ¬ Nat.Prime 621) (hk2 : ¬ (2 * 621 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 621 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_622 (hm : 622 % 6 = 5) (hk : ¬ Nat.Prime 622) (hk2 : ¬ (2 * 622 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 622 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_623 (hm : 623 % 6 = 5) (hk : ¬ Nat.Prime 623) (hk2 : ¬ (2 * 623 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 623 :=
  ⟨17, 1229, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (hm : 624 % 6 = 5) (hk : ¬ Nat.Prime 624) (hk2 : ¬ (2 * 624 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 624 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_625 (hm : 625 % 6 = 5) (hk : ¬ Nat.Prime 625) (hk2 : ¬ (2 * 625 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 625 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_626 (hm : 626 % 6 = 5) (hk : ¬ Nat.Prime 626) (hk2 : ¬ (2 * 626 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 626 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_627 (hm : 627 % 6 = 5) (hk : ¬ Nat.Prime 627) (hk2 : ¬ (2 * 627 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 627 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_628 (hm : 628 % 6 = 5) (hk : ¬ Nat.Prime 628) (hk2 : ¬ (2 * 628 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 628 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_629 (hm : 629 % 6 = 5) (hk : ¬ Nat.Prime 629) (hk2 : ¬ (2 * 629 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 629 :=
  ⟨29, 1229, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hm : 630 % 6 = 5) (hk : ¬ Nat.Prime 630) (hk2 : ¬ (2 * 630 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 630 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_631 (hm : 631 % 6 = 5) (hk : ¬ Nat.Prime 631) (hk2 : ¬ (2 * 631 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 631 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_632 (hm : 632 % 6 = 5) (hk : ¬ Nat.Prime 632) (hk2 : ¬ (2 * 632 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 632 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_633 (hm : 633 % 6 = 5) (hk : ¬ Nat.Prime 633) (hk2 : ¬ (2 * 633 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 633 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_634 (hm : 634 % 6 = 5) (hk : ¬ Nat.Prime 634) (hk2 : ¬ (2 * 634 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 634 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_635 (hm : 635 % 6 = 5) (hk : ¬ Nat.Prime 635) (hk2 : ¬ (2 * 635 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 635 :=
  ⟨11, 1259, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (hm : 636 % 6 = 5) (hk : ¬ Nat.Prime 636) (hk2 : ¬ (2 * 636 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 636 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_637 (hm : 637 % 6 = 5) (hk : ¬ Nat.Prime 637) (hk2 : ¬ (2 * 637 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 637 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_638 (hm : 638 % 6 = 5) (hk : ¬ Nat.Prime 638) (hk2 : ¬ (2 * 638 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 638 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_639 (hm : 639 % 6 = 5) (hk : ¬ Nat.Prime 639) (hk2 : ¬ (2 * 639 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 639 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_640 (hm : 640 % 6 = 5) (hk : ¬ Nat.Prime 640) (hk2 : ¬ (2 * 640 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 640 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_641 (hm : 641 % 6 = 5) (hk : ¬ Nat.Prime 641) (hk2 : ¬ (2 * 641 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 641 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_642 (hm : 642 % 6 = 5) (hk : ¬ Nat.Prime 642) (hk2 : ¬ (2 * 642 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 642 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_643 (hm : 643 % 6 = 5) (hk : ¬ Nat.Prime 643) (hk2 : ¬ (2 * 643 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 643 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_644 (hm : 644 % 6 = 5) (hk : ¬ Nat.Prime 644) (hk2 : ¬ (2 * 644 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 644 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_645 (hm : 645 % 6 = 5) (hk : ¬ Nat.Prime 645) (hk2 : ¬ (2 * 645 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 645 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_646 (hm : 646 % 6 = 5) (hk : ¬ Nat.Prime 646) (hk2 : ¬ (2 * 646 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 646 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_647 (hm : 647 % 6 = 5) (hk : ¬ Nat.Prime 647) (hk2 : ¬ (2 * 647 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 647 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_648 (hm : 648 % 6 = 5) (hk : ¬ Nat.Prime 648) (hk2 : ¬ (2 * 648 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 648 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_649 (hm : 649 % 6 = 5) (hk : ¬ Nat.Prime 649) (hk2 : ¬ (2 * 649 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 649 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_650 (hm : 650 % 6 = 5) (hk : ¬ Nat.Prime 650) (hk2 : ¬ (2 * 650 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 650 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_651 (hm : 651 % 6 = 5) (hk : ¬ Nat.Prime 651) (hk2 : ¬ (2 * 651 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 651 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_652 (hm : 652 % 6 = 5) (hk : ¬ Nat.Prime 652) (hk2 : ¬ (2 * 652 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 652 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_653 (hm : 653 % 6 = 5) (hk : ¬ Nat.Prime 653) (hk2 : ¬ (2 * 653 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 653 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_654 (hm : 654 % 6 = 5) (hk : ¬ Nat.Prime 654) (hk2 : ¬ (2 * 654 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 654 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_655 (hm : 655 % 6 = 5) (hk : ¬ Nat.Prime 655) (hk2 : ¬ (2 * 655 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 655 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_656 (hm : 656 % 6 = 5) (hk : ¬ Nat.Prime 656) (hk2 : ¬ (2 * 656 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 656 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_657 (hm : 657 % 6 = 5) (hk : ¬ Nat.Prime 657) (hk2 : ¬ (2 * 657 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 657 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_658 (hm : 658 % 6 = 5) (hk : ¬ Nat.Prime 658) (hk2 : ¬ (2 * 658 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 658 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_659 (hm : 659 % 6 = 5) (hk : ¬ Nat.Prime 659) (hk2 : ¬ (2 * 659 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 659 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_660 (hm : 660 % 6 = 5) (hk : ¬ Nat.Prime 660) (hk2 : ¬ (2 * 660 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 660 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_661 (hm : 661 % 6 = 5) (hk : ¬ Nat.Prime 661) (hk2 : ¬ (2 * 661 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 661 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_662 (hm : 662 % 6 = 5) (hk : ¬ Nat.Prime 662) (hk2 : ¬ (2 * 662 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 662 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_663 (hm : 663 % 6 = 5) (hk : ¬ Nat.Prime 663) (hk2 : ¬ (2 * 663 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 663 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_664 (hm : 664 % 6 = 5) (hk : ¬ Nat.Prime 664) (hk2 : ¬ (2 * 664 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 664 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_665 (hm : 665 % 6 = 5) (hk : ¬ Nat.Prime 665) (hk2 : ¬ (2 * 665 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 665 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_666 (hm : 666 % 6 = 5) (hk : ¬ Nat.Prime 666) (hk2 : ¬ (2 * 666 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 666 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_667 (hm : 667 % 6 = 5) (hk : ¬ Nat.Prime 667) (hk2 : ¬ (2 * 667 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 667 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_668 (hm : 668 % 6 = 5) (hk : ¬ Nat.Prime 668) (hk2 : ¬ (2 * 668 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 668 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_669 (hm : 669 % 6 = 5) (hk : ¬ Nat.Prime 669) (hk2 : ¬ (2 * 669 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 669 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_670 (hm : 670 % 6 = 5) (hk : ¬ Nat.Prime 670) (hk2 : ¬ (2 * 670 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 670 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_671 (hm : 671 % 6 = 5) (hk : ¬ Nat.Prime 671) (hk2 : ¬ (2 * 671 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 671 :=
  ⟨23, 1319, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (hm : 672 % 6 = 5) (hk : ¬ Nat.Prime 672) (hk2 : ¬ (2 * 672 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 672 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_673 (hm : 673 % 6 = 5) (hk : ¬ Nat.Prime 673) (hk2 : ¬ (2 * 673 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 673 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_674 (hm : 674 % 6 = 5) (hk : ¬ Nat.Prime 674) (hk2 : ¬ (2 * 674 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 674 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_675 (hm : 675 % 6 = 5) (hk : ¬ Nat.Prime 675) (hk2 : ¬ (2 * 675 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 675 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_676 (hm : 676 % 6 = 5) (hk : ¬ Nat.Prime 676) (hk2 : ¬ (2 * 676 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 676 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_677 (hm : 677 % 6 = 5) (hk : ¬ Nat.Prime 677) (hk2 : ¬ (2 * 677 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 677 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_678 (hm : 678 % 6 = 5) (hk : ¬ Nat.Prime 678) (hk2 : ¬ (2 * 678 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 678 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_679 (hm : 679 % 6 = 5) (hk : ¬ Nat.Prime 679) (hk2 : ¬ (2 * 679 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 679 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_680 (hm : 680 % 6 = 5) (hk : ¬ Nat.Prime 680) (hk2 : ¬ (2 * 680 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 680 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_681 (hm : 681 % 6 = 5) (hk : ¬ Nat.Prime 681) (hk2 : ¬ (2 * 681 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 681 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_682 (hm : 682 % 6 = 5) (hk : ¬ Nat.Prime 682) (hk2 : ¬ (2 * 682 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 682 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_683 (hm : 683 % 6 = 5) (hk : ¬ Nat.Prime 683) (hk2 : ¬ (2 * 683 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 683 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_684 (hm : 684 % 6 = 5) (hk : ¬ Nat.Prime 684) (hk2 : ¬ (2 * 684 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 684 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_685 (hm : 685 % 6 = 5) (hk : ¬ Nat.Prime 685) (hk2 : ¬ (2 * 685 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 685 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_686 (hm : 686 % 6 = 5) (hk : ¬ Nat.Prime 686) (hk2 : ¬ (2 * 686 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 686 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_687 (hm : 687 % 6 = 5) (hk : ¬ Nat.Prime 687) (hk2 : ¬ (2 * 687 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 687 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_688 (hm : 688 % 6 = 5) (hk : ¬ Nat.Prime 688) (hk2 : ¬ (2 * 688 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 688 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_689 (hm : 689 % 6 = 5) (hk : ¬ Nat.Prime 689) (hk2 : ¬ (2 * 689 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 689 :=
  ⟨5, 1373, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (hm : 690 % 6 = 5) (hk : ¬ Nat.Prime 690) (hk2 : ¬ (2 * 690 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 690 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_691 (hm : 691 % 6 = 5) (hk : ¬ Nat.Prime 691) (hk2 : ¬ (2 * 691 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 691 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_692 (hm : 692 % 6 = 5) (hk : ¬ Nat.Prime 692) (hk2 : ¬ (2 * 692 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 692 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_693 (hm : 693 % 6 = 5) (hk : ¬ Nat.Prime 693) (hk2 : ¬ (2 * 693 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 693 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_694 (hm : 694 % 6 = 5) (hk : ¬ Nat.Prime 694) (hk2 : ¬ (2 * 694 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 694 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_695 (hm : 695 % 6 = 5) (hk : ¬ Nat.Prime 695) (hk2 : ¬ (2 * 695 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 695 :=
  ⟨17, 1373, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (hm : 696 % 6 = 5) (hk : ¬ Nat.Prime 696) (hk2 : ¬ (2 * 696 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 696 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_697 (hm : 697 % 6 = 5) (hk : ¬ Nat.Prime 697) (hk2 : ¬ (2 * 697 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 697 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_698 (hm : 698 % 6 = 5) (hk : ¬ Nat.Prime 698) (hk2 : ¬ (2 * 698 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 698 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_699 (hm : 699 % 6 = 5) (hk : ¬ Nat.Prime 699) (hk2 : ¬ (2 * 699 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 699 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_700 (hm : 700 % 6 = 5) (hk : ¬ Nat.Prime 700) (hk2 : ¬ (2 * 700 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 700 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_701 (hm : 701 % 6 = 5) (hk : ¬ Nat.Prime 701) (hk2 : ¬ (2 * 701 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 701 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_702 (hm : 702 % 6 = 5) (hk : ¬ Nat.Prime 702) (hk2 : ¬ (2 * 702 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 702 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_703 (hm : 703 % 6 = 5) (hk : ¬ Nat.Prime 703) (hk2 : ¬ (2 * 703 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 703 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_704 (hm : 704 % 6 = 5) (hk : ¬ Nat.Prime 704) (hk2 : ¬ (2 * 704 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 704 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_705 (hm : 705 % 6 = 5) (hk : ¬ Nat.Prime 705) (hk2 : ¬ (2 * 705 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 705 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_706 (hm : 706 % 6 = 5) (hk : ¬ Nat.Prime 706) (hk2 : ¬ (2 * 706 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 706 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_707 (hm : 707 % 6 = 5) (hk : ¬ Nat.Prime 707) (hk2 : ¬ (2 * 707 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 707 :=
  ⟨5, 1409, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (hm : 708 % 6 = 5) (hk : ¬ Nat.Prime 708) (hk2 : ¬ (2 * 708 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 708 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_709 (hm : 709 % 6 = 5) (hk : ¬ Nat.Prime 709) (hk2 : ¬ (2 * 709 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 709 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_710 (hm : 710 % 6 = 5) (hk : ¬ Nat.Prime 710) (hk2 : ¬ (2 * 710 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 710 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_711 (hm : 711 % 6 = 5) (hk : ¬ Nat.Prime 711) (hk2 : ¬ (2 * 711 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 711 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_712 (hm : 712 % 6 = 5) (hk : ¬ Nat.Prime 712) (hk2 : ¬ (2 * 712 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 712 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_713 (hm : 713 % 6 = 5) (hk : ¬ Nat.Prime 713) (hk2 : ¬ (2 * 713 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 713 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_714 (hm : 714 % 6 = 5) (hk : ¬ Nat.Prime 714) (hk2 : ¬ (2 * 714 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 714 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_715 (hm : 715 % 6 = 5) (hk : ¬ Nat.Prime 715) (hk2 : ¬ (2 * 715 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 715 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_716 (hm : 716 % 6 = 5) (hk : ¬ Nat.Prime 716) (hk2 : ¬ (2 * 716 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 716 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_717 (hm : 717 % 6 = 5) (hk : ¬ Nat.Prime 717) (hk2 : ¬ (2 * 717 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 717 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_718 (hm : 718 % 6 = 5) (hk : ¬ Nat.Prime 718) (hk2 : ¬ (2 * 718 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 718 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_719 (hm : 719 % 6 = 5) (hk : ¬ Nat.Prime 719) (hk2 : ¬ (2 * 719 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 719 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_720 (hm : 720 % 6 = 5) (hk : ¬ Nat.Prime 720) (hk2 : ¬ (2 * 720 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 720 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_721 (hm : 721 % 6 = 5) (hk : ¬ Nat.Prime 721) (hk2 : ¬ (2 * 721 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 721 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_722 (hm : 722 % 6 = 5) (hk : ¬ Nat.Prime 722) (hk2 : ¬ (2 * 722 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 722 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_723 (hm : 723 % 6 = 5) (hk : ¬ Nat.Prime 723) (hk2 : ¬ (2 * 723 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 723 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_724 (hm : 724 % 6 = 5) (hk : ¬ Nat.Prime 724) (hk2 : ¬ (2 * 724 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 724 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_725 (hm : 725 % 6 = 5) (hk : ¬ Nat.Prime 725) (hk2 : ¬ (2 * 725 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 725 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_726 (hm : 726 % 6 = 5) (hk : ¬ Nat.Prime 726) (hk2 : ¬ (2 * 726 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 726 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_727 (hm : 727 % 6 = 5) (hk : ¬ Nat.Prime 727) (hk2 : ¬ (2 * 727 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 727 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_728 (hm : 728 % 6 = 5) (hk : ¬ Nat.Prime 728) (hk2 : ¬ (2 * 728 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 728 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_729 (hm : 729 % 6 = 5) (hk : ¬ Nat.Prime 729) (hk2 : ¬ (2 * 729 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 729 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_730 (hm : 730 % 6 = 5) (hk : ¬ Nat.Prime 730) (hk2 : ¬ (2 * 730 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 730 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_731 (hm : 731 % 6 = 5) (hk : ¬ Nat.Prime 731) (hk2 : ¬ (2 * 731 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 731 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_732 (hm : 732 % 6 = 5) (hk : ¬ Nat.Prime 732) (hk2 : ¬ (2 * 732 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 732 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_733 (hm : 733 % 6 = 5) (hk : ¬ Nat.Prime 733) (hk2 : ¬ (2 * 733 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 733 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_734 (hm : 734 % 6 = 5) (hk : ¬ Nat.Prime 734) (hk2 : ¬ (2 * 734 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 734 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_735 (hm : 735 % 6 = 5) (hk : ¬ Nat.Prime 735) (hk2 : ¬ (2 * 735 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 735 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_736 (hm : 736 % 6 = 5) (hk : ¬ Nat.Prime 736) (hk2 : ¬ (2 * 736 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 736 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_737 (hm : 737 % 6 = 5) (hk : ¬ Nat.Prime 737) (hk2 : ¬ (2 * 737 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 737 :=
  have _ := hm; have _ := hk; absurd hk2 (by norm_num)
private theorem exists_738 (hm : 738 % 6 = 5) (hk : ¬ Nat.Prime 738) (hk2 : ¬ (2 * 738 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 738 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_739 (hm : 739 % 6 = 5) (hk : ¬ Nat.Prime 739) (hk2 : ¬ (2 * 739 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 739 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_740 (hm : 740 % 6 = 5) (hk : ¬ Nat.Prime 740) (hk2 : ¬ (2 * 740 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 740 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_741 (hm : 741 % 6 = 5) (hk : ¬ Nat.Prime 741) (hk2 : ¬ (2 * 741 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 741 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_742 (hm : 742 % 6 = 5) (hk : ¬ Nat.Prime 742) (hk2 : ¬ (2 * 742 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 742 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_743 (hm : 743 % 6 = 5) (hk : ¬ Nat.Prime 743) (hk2 : ¬ (2 * 743 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 743 :=
  have _ := hm; have _ := hk2; absurd hk (by norm_num)
private theorem exists_744 (hm : 744 % 6 = 5) (hk : ¬ Nat.Prime 744) (hk2 : ¬ (2 * 744 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 744 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_745 (hm : 745 % 6 = 5) (hk : ¬ Nat.Prime 745) (hk2 : ¬ (2 * 745 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 745 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_746 (hm : 746 % 6 = 5) (hk : ¬ Nat.Prime 746) (hk2 : ¬ (2 * 746 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 746 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_747 (hm : 747 % 6 = 5) (hk : ¬ Nat.Prime 747) (hk2 : ¬ (2 * 747 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 747 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_748 (hm : 748 % 6 = 5) (hk : ¬ Nat.Prime 748) (hk2 : ¬ (2 * 748 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 748 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_749 (hm : 749 % 6 = 5) (hk : ¬ Nat.Prime 749) (hk2 : ¬ (2 * 749 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 749 :=
  ⟨5, 1493, (by norm_num), (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (hm : 750 % 6 = 5) (hk : ¬ Nat.Prime 750) (hk2 : ¬ (2 * 750 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 750 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_751 (hm : 751 % 6 = 5) (hk : ¬ Nat.Prime 751) (hk2 : ¬ (2 * 751 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 751 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)
private theorem exists_752 (hm : 752 % 6 = 5) (hk : ¬ Nat.Prime 752) (hk2 : ¬ (2 * 752 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 752 :=
  have _ := hk; have _ := hk2; absurd hm (by decide)

private theorem block_603_627 (k : ℕ) (hlo : 603 ≤ k) (hhi : k ≤ 627) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_603 h0 h1 h2
  · exact exists_604 h0 h1 h2
  · exact exists_605 h0 h1 h2
  · exact exists_606 h0 h1 h2
  · exact exists_607 h0 h1 h2
  · exact exists_608 h0 h1 h2
  · exact exists_609 h0 h1 h2
  · exact exists_610 h0 h1 h2
  · exact exists_611 h0 h1 h2
  · exact exists_612 h0 h1 h2
  · exact exists_613 h0 h1 h2
  · exact exists_614 h0 h1 h2
  · exact exists_615 h0 h1 h2
  · exact exists_616 h0 h1 h2
  · exact exists_617 h0 h1 h2
  · exact exists_618 h0 h1 h2
  · exact exists_619 h0 h1 h2
  · exact exists_620 h0 h1 h2
  · exact exists_621 h0 h1 h2
  · exact exists_622 h0 h1 h2
  · exact exists_623 h0 h1 h2
  · exact exists_624 h0 h1 h2
  · exact exists_625 h0 h1 h2
  · exact exists_626 h0 h1 h2
  · exact exists_627 h0 h1 h2
private theorem block_628_652 (k : ℕ) (hlo : 628 ≤ k) (hhi : k ≤ 652) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_628 h0 h1 h2
  · exact exists_629 h0 h1 h2
  · exact exists_630 h0 h1 h2
  · exact exists_631 h0 h1 h2
  · exact exists_632 h0 h1 h2
  · exact exists_633 h0 h1 h2
  · exact exists_634 h0 h1 h2
  · exact exists_635 h0 h1 h2
  · exact exists_636 h0 h1 h2
  · exact exists_637 h0 h1 h2
  · exact exists_638 h0 h1 h2
  · exact exists_639 h0 h1 h2
  · exact exists_640 h0 h1 h2
  · exact exists_641 h0 h1 h2
  · exact exists_642 h0 h1 h2
  · exact exists_643 h0 h1 h2
  · exact exists_644 h0 h1 h2
  · exact exists_645 h0 h1 h2
  · exact exists_646 h0 h1 h2
  · exact exists_647 h0 h1 h2
  · exact exists_648 h0 h1 h2
  · exact exists_649 h0 h1 h2
  · exact exists_650 h0 h1 h2
  · exact exists_651 h0 h1 h2
  · exact exists_652 h0 h1 h2
private theorem block_653_677 (k : ℕ) (hlo : 653 ≤ k) (hhi : k ≤ 677) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_653 h0 h1 h2
  · exact exists_654 h0 h1 h2
  · exact exists_655 h0 h1 h2
  · exact exists_656 h0 h1 h2
  · exact exists_657 h0 h1 h2
  · exact exists_658 h0 h1 h2
  · exact exists_659 h0 h1 h2
  · exact exists_660 h0 h1 h2
  · exact exists_661 h0 h1 h2
  · exact exists_662 h0 h1 h2
  · exact exists_663 h0 h1 h2
  · exact exists_664 h0 h1 h2
  · exact exists_665 h0 h1 h2
  · exact exists_666 h0 h1 h2
  · exact exists_667 h0 h1 h2
  · exact exists_668 h0 h1 h2
  · exact exists_669 h0 h1 h2
  · exact exists_670 h0 h1 h2
  · exact exists_671 h0 h1 h2
  · exact exists_672 h0 h1 h2
  · exact exists_673 h0 h1 h2
  · exact exists_674 h0 h1 h2
  · exact exists_675 h0 h1 h2
  · exact exists_676 h0 h1 h2
  · exact exists_677 h0 h1 h2
private theorem block_678_702 (k : ℕ) (hlo : 678 ≤ k) (hhi : k ≤ 702) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_678 h0 h1 h2
  · exact exists_679 h0 h1 h2
  · exact exists_680 h0 h1 h2
  · exact exists_681 h0 h1 h2
  · exact exists_682 h0 h1 h2
  · exact exists_683 h0 h1 h2
  · exact exists_684 h0 h1 h2
  · exact exists_685 h0 h1 h2
  · exact exists_686 h0 h1 h2
  · exact exists_687 h0 h1 h2
  · exact exists_688 h0 h1 h2
  · exact exists_689 h0 h1 h2
  · exact exists_690 h0 h1 h2
  · exact exists_691 h0 h1 h2
  · exact exists_692 h0 h1 h2
  · exact exists_693 h0 h1 h2
  · exact exists_694 h0 h1 h2
  · exact exists_695 h0 h1 h2
  · exact exists_696 h0 h1 h2
  · exact exists_697 h0 h1 h2
  · exact exists_698 h0 h1 h2
  · exact exists_699 h0 h1 h2
  · exact exists_700 h0 h1 h2
  · exact exists_701 h0 h1 h2
  · exact exists_702 h0 h1 h2
private theorem block_703_727 (k : ℕ) (hlo : 703 ≤ k) (hhi : k ≤ 727) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_703 h0 h1 h2
  · exact exists_704 h0 h1 h2
  · exact exists_705 h0 h1 h2
  · exact exists_706 h0 h1 h2
  · exact exists_707 h0 h1 h2
  · exact exists_708 h0 h1 h2
  · exact exists_709 h0 h1 h2
  · exact exists_710 h0 h1 h2
  · exact exists_711 h0 h1 h2
  · exact exists_712 h0 h1 h2
  · exact exists_713 h0 h1 h2
  · exact exists_714 h0 h1 h2
  · exact exists_715 h0 h1 h2
  · exact exists_716 h0 h1 h2
  · exact exists_717 h0 h1 h2
  · exact exists_718 h0 h1 h2
  · exact exists_719 h0 h1 h2
  · exact exists_720 h0 h1 h2
  · exact exists_721 h0 h1 h2
  · exact exists_722 h0 h1 h2
  · exact exists_723 h0 h1 h2
  · exact exists_724 h0 h1 h2
  · exact exists_725 h0 h1 h2
  · exact exists_726 h0 h1 h2
  · exact exists_727 h0 h1 h2
private theorem block_728_752 (k : ℕ) (hlo : 728 ≤ k) (hhi : k ≤ 752) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_728 h0 h1 h2
  · exact exists_729 h0 h1 h2
  · exact exists_730 h0 h1 h2
  · exact exists_731 h0 h1 h2
  · exact exists_732 h0 h1 h2
  · exact exists_733 h0 h1 h2
  · exact exists_734 h0 h1 h2
  · exact exists_735 h0 h1 h2
  · exact exists_736 h0 h1 h2
  · exact exists_737 h0 h1 h2
  · exact exists_738 h0 h1 h2
  · exact exists_739 h0 h1 h2
  · exact exists_740 h0 h1 h2
  · exact exists_741 h0 h1 h2
  · exact exists_742 h0 h1 h2
  · exact exists_743 h0 h1 h2
  · exact exists_744 h0 h1 h2
  · exact exists_745 h0 h1 h2
  · exact exists_746 h0 h1 h2
  · exact exists_747 h0 h1 h2
  · exact exists_748 h0 h1 h2
  · exact exists_749 h0 h1 h2
  · exact exists_750 h0 h1 h2
  · exact exists_751 h0 h1 h2
  · exact exists_752 h0 h1 h2

private theorem of_range (k : ℕ) (hlo : 603 ≤ k) (hN : k ≤ 752) (h0 : k % 6 = 5) (h1 : ¬ Nat.Prime k) (h2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  rcases Nat.lt_or_ge k 628 with h628 | h628
  · exact block_603_627 k hlo (Nat.lt_succ_iff.mp h628) h0 h1 h2
  rcases Nat.lt_or_ge k 653 with h653 | h653
  · exact block_628_652 k h628 (Nat.lt_succ_iff.mp h653) h0 h1 h2
  rcases Nat.lt_or_ge k 678 with h678 | h678
  · exact block_653_677 k h653 (Nat.lt_succ_iff.mp h678) h0 h1 h2
  rcases Nat.lt_or_ge k 703 with h703 | h703
  · exact block_678_702 k h678 (Nat.lt_succ_iff.mp h703) h0 h1 h2
  rcases Nat.lt_or_ge k 728 with h728 | h728
  · exact block_703_727 k h703 (Nat.lt_succ_iff.mp h728) h0 h1 h2
  exact block_728_752 k h728 hN h0 h1 h2

def H1 : Prop := ∀ k : ℕ, 602 < k → k ≤ 752 → k % 6 = 5 → ¬ Nat.Prime k → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k

def H2 : Prop := ∀ k : ℕ, 752 < k → k % 6 = 5 → ¬ Nat.Prime k → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1 h2
  have hl : 603 ≤ k := by omega
  exact of_range k hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1 a2
  by_cases hle : k ≤ 752
  · exact h1 k hlo hle a0 a1 a2
  · exact h2 k (by omega) a0 a1 a2

end OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
