import OMAReductions.R_oeis_a092940_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a092940.R1.H2.R1.H1.R1.H2.R1.H2.R1 at m = 690 (cases in [541, 690]). -/

namespace OMA.R_oeis_a092940_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_541 (hp : Nat.Prime (6 * 541 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 541 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 541 ∧ Nat.Prime (6 * (541 - d) + 1) ∧ Nat.Prime (6 * (541 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_542 (hp : Nat.Prime (6 * 542 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 542 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 542 ∧ Nat.Prime (6 * (542 - d) + 1) ∧ Nat.Prime (6 * (542 + d) + 1) :=
  ⟨11, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_543 (hp : Nat.Prime (6 * 543 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 543 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 543 ∧ Nat.Prime (6 * (543 - d) + 1) ∧ Nat.Prime (6 * (543 + d) + 1) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_544 (hp : Nat.Prime (6 * 544 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 544 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 544 ∧ Nat.Prime (6 * (544 - d) + 1) ∧ Nat.Prime (6 * (544 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime (6 * 545 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 545 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 545 ∧ Nat.Prime (6 * (545 - d) + 1) ∧ Nat.Prime (6 * (545 + d) + 1) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_546 (hp : Nat.Prime (6 * 546 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 546 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 546 ∧ Nat.Prime (6 * (546 - d) + 1) ∧ Nat.Prime (6 * (546 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime (6 * 547 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 547 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 547 ∧ Nat.Prime (6 * (547 - d) + 1) ∧ Nat.Prime (6 * (547 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_548 (hp : Nat.Prime (6 * 548 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 548 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 548 ∧ Nat.Prime (6 * (548 - d) + 1) ∧ Nat.Prime (6 * (548 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime (6 * 549 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 549 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 549 ∧ Nat.Prime (6 * (549 - d) + 1) ∧ Nat.Prime (6 * (549 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime (6 * 550 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 550 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 550 ∧ Nat.Prime (6 * (550 - d) + 1) ∧ Nat.Prime (6 * (550 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_551 (hp : Nat.Prime (6 * 551 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 551 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 551 ∧ Nat.Prime (6 * (551 - d) + 1) ∧ Nat.Prime (6 * (551 + d) + 1) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_552 (hp : Nat.Prime (6 * 552 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 552 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 552 ∧ Nat.Prime (6 * (552 - d) + 1) ∧ Nat.Prime (6 * (552 + d) + 1) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_553 (hp : Nat.Prime (6 * 553 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 553 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 553 ∧ Nat.Prime (6 * (553 - d) + 1) ∧ Nat.Prime (6 * (553 + d) + 1) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_554 (hp : Nat.Prime (6 * 554 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 554 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 554 ∧ Nat.Prime (6 * (554 - d) + 1) ∧ Nat.Prime (6 * (554 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime (6 * 555 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 555 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 555 ∧ Nat.Prime (6 * (555 - d) + 1) ∧ Nat.Prime (6 * (555 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_556 (hp : Nat.Prime (6 * 556 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 556 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 556 ∧ Nat.Prime (6 * (556 - d) + 1) ∧ Nat.Prime (6 * (556 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_557 (hp : Nat.Prime (6 * 557 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 557 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 557 ∧ Nat.Prime (6 * (557 - d) + 1) ∧ Nat.Prime (6 * (557 + d) + 1) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_558 (hp : Nat.Prime (6 * 558 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 558 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 558 ∧ Nat.Prime (6 * (558 - d) + 1) ∧ Nat.Prime (6 * (558 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime (6 * 559 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 559 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 559 ∧ Nat.Prime (6 * (559 - d) + 1) ∧ Nat.Prime (6 * (559 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime (6 * 560 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 560 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 560 ∧ Nat.Prime (6 * (560 - d) + 1) ∧ Nat.Prime (6 * (560 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_561 (hp : Nat.Prime (6 * 561 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 561 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 561 ∧ Nat.Prime (6 * (561 - d) + 1) ∧ Nat.Prime (6 * (561 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime (6 * 562 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 562 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 562 ∧ Nat.Prime (6 * (562 - d) + 1) ∧ Nat.Prime (6 * (562 + d) + 1) :=
  ⟨10, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_563 (hp : Nat.Prime (6 * 563 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 563 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 563 ∧ Nat.Prime (6 * (563 - d) + 1) ∧ Nat.Prime (6 * (563 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_564 (hp : Nat.Prime (6 * 564 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 564 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 564 ∧ Nat.Prime (6 * (564 - d) + 1) ∧ Nat.Prime (6 * (564 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime (6 * 565 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 565 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 565 ∧ Nat.Prime (6 * (565 - d) + 1) ∧ Nat.Prime (6 * (565 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_566 (hp : Nat.Prime (6 * 566 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 566 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 566 ∧ Nat.Prime (6 * (566 - d) + 1) ∧ Nat.Prime (6 * (566 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime (6 * 567 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 567 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 567 ∧ Nat.Prime (6 * (567 - d) + 1) ∧ Nat.Prime (6 * (567 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime (6 * 568 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 568 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 568 ∧ Nat.Prime (6 * (568 - d) + 1) ∧ Nat.Prime (6 * (568 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_569 (hp : Nat.Prime (6 * 569 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 569 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 569 ∧ Nat.Prime (6 * (569 - d) + 1) ∧ Nat.Prime (6 * (569 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_570 (hp : Nat.Prime (6 * 570 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 570 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 570 ∧ Nat.Prime (6 * (570 - d) + 1) ∧ Nat.Prime (6 * (570 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_571 (hp : Nat.Prime (6 * 571 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 571 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 571 ∧ Nat.Prime (6 * (571 - d) + 1) ∧ Nat.Prime (6 * (571 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_572 (hp : Nat.Prime (6 * 572 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 572 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 572 ∧ Nat.Prime (6 * (572 - d) + 1) ∧ Nat.Prime (6 * (572 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_573 (hp : Nat.Prime (6 * 573 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 573 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 573 ∧ Nat.Prime (6 * (573 - d) + 1) ∧ Nat.Prime (6 * (573 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime (6 * 574 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 574 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 574 ∧ Nat.Prime (6 * (574 - d) + 1) ∧ Nat.Prime (6 * (574 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime (6 * 575 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 575 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 575 ∧ Nat.Prime (6 * (575 - d) + 1) ∧ Nat.Prime (6 * (575 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime (6 * 576 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 576 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 576 ∧ Nat.Prime (6 * (576 - d) + 1) ∧ Nat.Prime (6 * (576 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_577 (hp : Nat.Prime (6 * 577 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 577 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 577 ∧ Nat.Prime (6 * (577 - d) + 1) ∧ Nat.Prime (6 * (577 + d) + 1) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_578 (hp : Nat.Prime (6 * 578 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 578 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 578 ∧ Nat.Prime (6 * (578 - d) + 1) ∧ Nat.Prime (6 * (578 + d) + 1) :=
  ⟨13, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_579 (hp : Nat.Prime (6 * 579 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 579 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 579 ∧ Nat.Prime (6 * (579 - d) + 1) ∧ Nat.Prime (6 * (579 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime (6 * 580 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 580 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 580 ∧ Nat.Prime (6 * (580 - d) + 1) ∧ Nat.Prime (6 * (580 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime (6 * 581 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 581 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 581 ∧ Nat.Prime (6 * (581 - d) + 1) ∧ Nat.Prime (6 * (581 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime (6 * 582 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 582 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 582 ∧ Nat.Prime (6 * (582 - d) + 1) ∧ Nat.Prime (6 * (582 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime (6 * 583 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 583 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 583 ∧ Nat.Prime (6 * (583 - d) + 1) ∧ Nat.Prime (6 * (583 + d) + 1) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_584 (hp : Nat.Prime (6 * 584 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 584 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 584 ∧ Nat.Prime (6 * (584 - d) + 1) ∧ Nat.Prime (6 * (584 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime (6 * 585 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 585 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 585 ∧ Nat.Prime (6 * (585 - d) + 1) ∧ Nat.Prime (6 * (585 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_586 (hp : Nat.Prime (6 * 586 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 586 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 586 ∧ Nat.Prime (6 * (586 - d) + 1) ∧ Nat.Prime (6 * (586 + d) + 1) :=
  ⟨9, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_587 (hp : Nat.Prime (6 * 587 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 587 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 587 ∧ Nat.Prime (6 * (587 - d) + 1) ∧ Nat.Prime (6 * (587 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_588 (hp : Nat.Prime (6 * 588 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 588 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 588 ∧ Nat.Prime (6 * (588 - d) + 1) ∧ Nat.Prime (6 * (588 + d) + 1) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_589 (hp : Nat.Prime (6 * 589 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 589 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 589 ∧ Nat.Prime (6 * (589 - d) + 1) ∧ Nat.Prime (6 * (589 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime (6 * 590 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 590 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 590 ∧ Nat.Prime (6 * (590 - d) + 1) ∧ Nat.Prime (6 * (590 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_591 (hp : Nat.Prime (6 * 591 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 591 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 591 ∧ Nat.Prime (6 * (591 - d) + 1) ∧ Nat.Prime (6 * (591 + d) + 1) :=
  ⟨6, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_592 (hp : Nat.Prime (6 * 592 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 592 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 592 ∧ Nat.Prime (6 * (592 - d) + 1) ∧ Nat.Prime (6 * (592 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_593 (hp : Nat.Prime (6 * 593 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 593 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 593 ∧ Nat.Prime (6 * (593 - d) + 1) ∧ Nat.Prime (6 * (593 + d) + 1) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_594 (hp : Nat.Prime (6 * 594 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 594 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 594 ∧ Nat.Prime (6 * (594 - d) + 1) ∧ Nat.Prime (6 * (594 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime (6 * 595 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 595 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 595 ∧ Nat.Prime (6 * (595 - d) + 1) ∧ Nat.Prime (6 * (595 + d) + 1) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_596 (hp : Nat.Prime (6 * 596 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 596 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 596 ∧ Nat.Prime (6 * (596 - d) + 1) ∧ Nat.Prime (6 * (596 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime (6 * 597 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 597 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 597 ∧ Nat.Prime (6 * (597 - d) + 1) ∧ Nat.Prime (6 * (597 + d) + 1) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_598 (hp : Nat.Prime (6 * 598 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 598 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 598 ∧ Nat.Prime (6 * (598 - d) + 1) ∧ Nat.Prime (6 * (598 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_599 (hp : Nat.Prime (6 * 599 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 599 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 599 ∧ Nat.Prime (6 * (599 - d) + 1) ∧ Nat.Prime (6 * (599 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_600 (hp : Nat.Prime (6 * 600 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 600 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 600 ∧ Nat.Prime (6 * (600 - d) + 1) ∧ Nat.Prime (6 * (600 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_601 (hp : Nat.Prime (6 * 601 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 601 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 601 ∧ Nat.Prime (6 * (601 - d) + 1) ∧ Nat.Prime (6 * (601 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_602 (hp : Nat.Prime (6 * 602 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 602 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 602 ∧ Nat.Prime (6 * (602 - d) + 1) ∧ Nat.Prime (6 * (602 + d) + 1) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_603 (hp : Nat.Prime (6 * 603 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 603 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 603 ∧ Nat.Prime (6 * (603 - d) + 1) ∧ Nat.Prime (6 * (603 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime (6 * 604 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 604 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 604 ∧ Nat.Prime (6 * (604 - d) + 1) ∧ Nat.Prime (6 * (604 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_605 (hp : Nat.Prime (6 * 605 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 605 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 605 ∧ Nat.Prime (6 * (605 - d) + 1) ∧ Nat.Prime (6 * (605 + d) + 1) :=
  ⟨10, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_606 (hp : Nat.Prime (6 * 606 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 606 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 606 ∧ Nat.Prime (6 * (606 - d) + 1) ∧ Nat.Prime (6 * (606 + d) + 1) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_607 (hp : Nat.Prime (6 * 607 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 607 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 607 ∧ Nat.Prime (6 * (607 - d) + 1) ∧ Nat.Prime (6 * (607 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_608 (hp : Nat.Prime (6 * 608 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 608 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 608 ∧ Nat.Prime (6 * (608 - d) + 1) ∧ Nat.Prime (6 * (608 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime (6 * 609 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 609 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 609 ∧ Nat.Prime (6 * (609 - d) + 1) ∧ Nat.Prime (6 * (609 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime (6 * 610 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 610 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 610 ∧ Nat.Prime (6 * (610 - d) + 1) ∧ Nat.Prime (6 * (610 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime (6 * 611 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 611 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 611 ∧ Nat.Prime (6 * (611 - d) + 1) ∧ Nat.Prime (6 * (611 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime (6 * 612 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 612 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 612 ∧ Nat.Prime (6 * (612 - d) + 1) ∧ Nat.Prime (6 * (612 + d) + 1) :=
  ⟨6, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_613 (hp : Nat.Prime (6 * 613 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 613 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 613 ∧ Nat.Prime (6 * (613 - d) + 1) ∧ Nat.Prime (6 * (613 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_614 (hp : Nat.Prime (6 * 614 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 614 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 614 ∧ Nat.Prime (6 * (614 - d) + 1) ∧ Nat.Prime (6 * (614 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime (6 * 615 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 615 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 615 ∧ Nat.Prime (6 * (615 - d) + 1) ∧ Nat.Prime (6 * (615 + d) + 1) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_616 (hp : Nat.Prime (6 * 616 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 616 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 616 ∧ Nat.Prime (6 * (616 - d) + 1) ∧ Nat.Prime (6 * (616 + d) + 1) :=
  ⟨21, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_617 (hp : Nat.Prime (6 * 617 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 617 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 617 ∧ Nat.Prime (6 * (617 - d) + 1) ∧ Nat.Prime (6 * (617 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_618 (hp : Nat.Prime (6 * 618 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 618 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 618 ∧ Nat.Prime (6 * (618 - d) + 1) ∧ Nat.Prime (6 * (618 + d) + 1) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_619 (hp : Nat.Prime (6 * 619 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 619 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 619 ∧ Nat.Prime (6 * (619 - d) + 1) ∧ Nat.Prime (6 * (619 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_620 (hp : Nat.Prime (6 * 620 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 620 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 620 ∧ Nat.Prime (6 * (620 - d) + 1) ∧ Nat.Prime (6 * (620 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_621 (hp : Nat.Prime (6 * 621 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 621 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 621 ∧ Nat.Prime (6 * (621 - d) + 1) ∧ Nat.Prime (6 * (621 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_622 (hp : Nat.Prime (6 * 622 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 622 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 622 ∧ Nat.Prime (6 * (622 - d) + 1) ∧ Nat.Prime (6 * (622 + d) + 1) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_623 (hp : Nat.Prime (6 * 623 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 623 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 623 ∧ Nat.Prime (6 * (623 - d) + 1) ∧ Nat.Prime (6 * (623 + d) + 1) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_624 (hp : Nat.Prime (6 * 624 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 624 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 624 ∧ Nat.Prime (6 * (624 - d) + 1) ∧ Nat.Prime (6 * (624 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_625 (hp : Nat.Prime (6 * 625 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 625 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 625 ∧ Nat.Prime (6 * (625 - d) + 1) ∧ Nat.Prime (6 * (625 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_626 (hp : Nat.Prime (6 * 626 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 626 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 626 ∧ Nat.Prime (6 * (626 - d) + 1) ∧ Nat.Prime (6 * (626 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_627 (hp : Nat.Prime (6 * 627 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 627 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 627 ∧ Nat.Prime (6 * (627 - d) + 1) ∧ Nat.Prime (6 * (627 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_628 (hp : Nat.Prime (6 * 628 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 628 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 628 ∧ Nat.Prime (6 * (628 - d) + 1) ∧ Nat.Prime (6 * (628 + d) + 1) :=
  ⟨13, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_629 (hp : Nat.Prime (6 * 629 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 629 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 629 ∧ Nat.Prime (6 * (629 - d) + 1) ∧ Nat.Prime (6 * (629 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_630 (hp : Nat.Prime (6 * 630 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 630 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 630 ∧ Nat.Prime (6 * (630 - d) + 1) ∧ Nat.Prime (6 * (630 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_631 (hp : Nat.Prime (6 * 631 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 631 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 631 ∧ Nat.Prime (6 * (631 - d) + 1) ∧ Nat.Prime (6 * (631 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_632 (hp : Nat.Prime (6 * 632 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 632 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 632 ∧ Nat.Prime (6 * (632 - d) + 1) ∧ Nat.Prime (6 * (632 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_633 (hp : Nat.Prime (6 * 633 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 633 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 633 ∧ Nat.Prime (6 * (633 - d) + 1) ∧ Nat.Prime (6 * (633 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_634 (hp : Nat.Prime (6 * 634 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 634 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 634 ∧ Nat.Prime (6 * (634 - d) + 1) ∧ Nat.Prime (6 * (634 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_635 (hp : Nat.Prime (6 * 635 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 635 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 635 ∧ Nat.Prime (6 * (635 - d) + 1) ∧ Nat.Prime (6 * (635 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_636 (hp : Nat.Prime (6 * 636 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 636 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 636 ∧ Nat.Prime (6 * (636 - d) + 1) ∧ Nat.Prime (6 * (636 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_637 (hp : Nat.Prime (6 * 637 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 637 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 637 ∧ Nat.Prime (6 * (637 - d) + 1) ∧ Nat.Prime (6 * (637 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_638 (hp : Nat.Prime (6 * 638 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 638 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 638 ∧ Nat.Prime (6 * (638 - d) + 1) ∧ Nat.Prime (6 * (638 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_639 (hp : Nat.Prime (6 * 639 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 639 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 639 ∧ Nat.Prime (6 * (639 - d) + 1) ∧ Nat.Prime (6 * (639 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_640 (hp : Nat.Prime (6 * 640 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 640 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 640 ∧ Nat.Prime (6 * (640 - d) + 1) ∧ Nat.Prime (6 * (640 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_641 (hp : Nat.Prime (6 * 641 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 641 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 641 ∧ Nat.Prime (6 * (641 - d) + 1) ∧ Nat.Prime (6 * (641 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_642 (hp : Nat.Prime (6 * 642 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 642 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 642 ∧ Nat.Prime (6 * (642 - d) + 1) ∧ Nat.Prime (6 * (642 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_643 (hp : Nat.Prime (6 * 643 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 643 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 643 ∧ Nat.Prime (6 * (643 - d) + 1) ∧ Nat.Prime (6 * (643 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_644 (hp : Nat.Prime (6 * 644 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 644 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 644 ∧ Nat.Prime (6 * (644 - d) + 1) ∧ Nat.Prime (6 * (644 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_645 (hp : Nat.Prime (6 * 645 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 645 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 645 ∧ Nat.Prime (6 * (645 - d) + 1) ∧ Nat.Prime (6 * (645 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_646 (hp : Nat.Prime (6 * 646 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 646 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 646 ∧ Nat.Prime (6 * (646 - d) + 1) ∧ Nat.Prime (6 * (646 + d) + 1) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_647 (hp : Nat.Prime (6 * 647 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 647 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 647 ∧ Nat.Prime (6 * (647 - d) + 1) ∧ Nat.Prime (6 * (647 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_648 (hp : Nat.Prime (6 * 648 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 648 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 648 ∧ Nat.Prime (6 * (648 - d) + 1) ∧ Nat.Prime (6 * (648 + d) + 1) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_649 (hp : Nat.Prime (6 * 649 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 649 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 649 ∧ Nat.Prime (6 * (649 - d) + 1) ∧ Nat.Prime (6 * (649 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_650 (hp : Nat.Prime (6 * 650 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 650 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 650 ∧ Nat.Prime (6 * (650 - d) + 1) ∧ Nat.Prime (6 * (650 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_651 (hp : Nat.Prime (6 * 651 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 651 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 651 ∧ Nat.Prime (6 * (651 - d) + 1) ∧ Nat.Prime (6 * (651 + d) + 1) :=
  ⟨10, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_652 (hp : Nat.Prime (6 * 652 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 652 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 652 ∧ Nat.Prime (6 * (652 - d) + 1) ∧ Nat.Prime (6 * (652 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_653 (hp : Nat.Prime (6 * 653 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 653 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 653 ∧ Nat.Prime (6 * (653 - d) + 1) ∧ Nat.Prime (6 * (653 + d) + 1) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_654 (hp : Nat.Prime (6 * 654 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 654 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 654 ∧ Nat.Prime (6 * (654 - d) + 1) ∧ Nat.Prime (6 * (654 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_655 (hp : Nat.Prime (6 * 655 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 655 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 655 ∧ Nat.Prime (6 * (655 - d) + 1) ∧ Nat.Prime (6 * (655 + d) + 1) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_656 (hp : Nat.Prime (6 * 656 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 656 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 656 ∧ Nat.Prime (6 * (656 - d) + 1) ∧ Nat.Prime (6 * (656 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_657 (hp : Nat.Prime (6 * 657 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 657 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 657 ∧ Nat.Prime (6 * (657 - d) + 1) ∧ Nat.Prime (6 * (657 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_658 (hp : Nat.Prime (6 * 658 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 658 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 658 ∧ Nat.Prime (6 * (658 - d) + 1) ∧ Nat.Prime (6 * (658 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_659 (hp : Nat.Prime (6 * 659 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 659 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 659 ∧ Nat.Prime (6 * (659 - d) + 1) ∧ Nat.Prime (6 * (659 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_660 (hp : Nat.Prime (6 * 660 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 660 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 660 ∧ Nat.Prime (6 * (660 - d) + 1) ∧ Nat.Prime (6 * (660 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_661 (hp : Nat.Prime (6 * 661 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 661 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 661 ∧ Nat.Prime (6 * (661 - d) + 1) ∧ Nat.Prime (6 * (661 + d) + 1) :=
  ⟨6, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_662 (hp : Nat.Prime (6 * 662 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 662 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 662 ∧ Nat.Prime (6 * (662 - d) + 1) ∧ Nat.Prime (6 * (662 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_663 (hp : Nat.Prime (6 * 663 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 663 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 663 ∧ Nat.Prime (6 * (663 - d) + 1) ∧ Nat.Prime (6 * (663 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_664 (hp : Nat.Prime (6 * 664 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 664 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 664 ∧ Nat.Prime (6 * (664 - d) + 1) ∧ Nat.Prime (6 * (664 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_665 (hp : Nat.Prime (6 * 665 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 665 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 665 ∧ Nat.Prime (6 * (665 - d) + 1) ∧ Nat.Prime (6 * (665 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_666 (hp : Nat.Prime (6 * 666 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 666 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 666 ∧ Nat.Prime (6 * (666 - d) + 1) ∧ Nat.Prime (6 * (666 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_667 (hp : Nat.Prime (6 * 667 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 667 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 667 ∧ Nat.Prime (6 * (667 - d) + 1) ∧ Nat.Prime (6 * (667 + d) + 1) :=
  ⟨16, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_668 (hp : Nat.Prime (6 * 668 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 668 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 668 ∧ Nat.Prime (6 * (668 - d) + 1) ∧ Nat.Prime (6 * (668 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_669 (hp : Nat.Prime (6 * 669 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 669 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 669 ∧ Nat.Prime (6 * (669 - d) + 1) ∧ Nat.Prime (6 * (669 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_670 (hp : Nat.Prime (6 * 670 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 670 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 670 ∧ Nat.Prime (6 * (670 - d) + 1) ∧ Nat.Prime (6 * (670 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_671 (hp : Nat.Prime (6 * 671 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 671 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 671 ∧ Nat.Prime (6 * (671 - d) + 1) ∧ Nat.Prime (6 * (671 + d) + 1) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_672 (hp : Nat.Prime (6 * 672 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 672 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 672 ∧ Nat.Prime (6 * (672 - d) + 1) ∧ Nat.Prime (6 * (672 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_673 (hp : Nat.Prime (6 * 673 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 673 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 673 ∧ Nat.Prime (6 * (673 - d) + 1) ∧ Nat.Prime (6 * (673 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_674 (hp : Nat.Prime (6 * 674 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 674 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 674 ∧ Nat.Prime (6 * (674 - d) + 1) ∧ Nat.Prime (6 * (674 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_675 (hp : Nat.Prime (6 * 675 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 675 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 675 ∧ Nat.Prime (6 * (675 - d) + 1) ∧ Nat.Prime (6 * (675 + d) + 1) :=
  ⟨8, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_676 (hp : Nat.Prime (6 * 676 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 676 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 676 ∧ Nat.Prime (6 * (676 - d) + 1) ∧ Nat.Prime (6 * (676 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_677 (hp : Nat.Prime (6 * 677 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 677 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 677 ∧ Nat.Prime (6 * (677 - d) + 1) ∧ Nat.Prime (6 * (677 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_678 (hp : Nat.Prime (6 * 678 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 678 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 678 ∧ Nat.Prime (6 * (678 - d) + 1) ∧ Nat.Prime (6 * (678 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_679 (hp : Nat.Prime (6 * 679 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 679 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 679 ∧ Nat.Prime (6 * (679 - d) + 1) ∧ Nat.Prime (6 * (679 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_680 (hp : Nat.Prime (6 * 680 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 680 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 680 ∧ Nat.Prime (6 * (680 - d) + 1) ∧ Nat.Prime (6 * (680 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_681 (hp : Nat.Prime (6 * 681 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 681 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 681 ∧ Nat.Prime (6 * (681 - d) + 1) ∧ Nat.Prime (6 * (681 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_682 (hp : Nat.Prime (6 * 682 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 682 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 682 ∧ Nat.Prime (6 * (682 - d) + 1) ∧ Nat.Prime (6 * (682 + d) + 1) :=
  ⟨6, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_683 (hp : Nat.Prime (6 * 683 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 683 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 683 ∧ Nat.Prime (6 * (683 - d) + 1) ∧ Nat.Prime (6 * (683 + d) + 1) :=
  ⟨13, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_684 (hp : Nat.Prime (6 * 684 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 684 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 684 ∧ Nat.Prime (6 * (684 - d) + 1) ∧ Nat.Prime (6 * (684 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_685 (hp : Nat.Prime (6 * 685 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 685 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 685 ∧ Nat.Prime (6 * (685 - d) + 1) ∧ Nat.Prime (6 * (685 + d) + 1) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_686 (hp : Nat.Prime (6 * 686 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 686 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 686 ∧ Nat.Prime (6 * (686 - d) + 1) ∧ Nat.Prime (6 * (686 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_687 (hp : Nat.Prime (6 * 687 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 687 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 687 ∧ Nat.Prime (6 * (687 - d) + 1) ∧ Nat.Prime (6 * (687 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_688 (hp : Nat.Prime (6 * 688 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 688 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 688 ∧ Nat.Prime (6 * (688 - d) + 1) ∧ Nat.Prime (6 * (688 + d) + 1) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_689 (hp : Nat.Prime (6 * 689 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 689 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 689 ∧ Nat.Prime (6 * (689 - d) + 1) ∧ Nat.Prime (6 * (689 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_690 (hp : Nat.Prime (6 * 690 + 1)) (h2 : ¬ Nat.Prime (2 * (6 * 690 + 1) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 690 ∧ Nat.Prime (6 * (690 - d) + 1) ∧ Nat.Prime (6 * (690 + d) + 1) :=
  have _ := h2; absurd hp (by norm_num)

private theorem block_541_565 (m : ℕ) (hlo : 541 ≤ m) (hhi : m ≤ 565) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_541 h0 h1
  · exact exists_542 h0 h1
  · exact exists_543 h0 h1
  · exact exists_544 h0 h1
  · exact exists_545 h0 h1
  · exact exists_546 h0 h1
  · exact exists_547 h0 h1
  · exact exists_548 h0 h1
  · exact exists_549 h0 h1
  · exact exists_550 h0 h1
  · exact exists_551 h0 h1
  · exact exists_552 h0 h1
  · exact exists_553 h0 h1
  · exact exists_554 h0 h1
  · exact exists_555 h0 h1
  · exact exists_556 h0 h1
  · exact exists_557 h0 h1
  · exact exists_558 h0 h1
  · exact exists_559 h0 h1
  · exact exists_560 h0 h1
  · exact exists_561 h0 h1
  · exact exists_562 h0 h1
  · exact exists_563 h0 h1
  · exact exists_564 h0 h1
  · exact exists_565 h0 h1
private theorem block_566_590 (m : ℕ) (hlo : 566 ≤ m) (hhi : m ≤ 590) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_566 h0 h1
  · exact exists_567 h0 h1
  · exact exists_568 h0 h1
  · exact exists_569 h0 h1
  · exact exists_570 h0 h1
  · exact exists_571 h0 h1
  · exact exists_572 h0 h1
  · exact exists_573 h0 h1
  · exact exists_574 h0 h1
  · exact exists_575 h0 h1
  · exact exists_576 h0 h1
  · exact exists_577 h0 h1
  · exact exists_578 h0 h1
  · exact exists_579 h0 h1
  · exact exists_580 h0 h1
  · exact exists_581 h0 h1
  · exact exists_582 h0 h1
  · exact exists_583 h0 h1
  · exact exists_584 h0 h1
  · exact exists_585 h0 h1
  · exact exists_586 h0 h1
  · exact exists_587 h0 h1
  · exact exists_588 h0 h1
  · exact exists_589 h0 h1
  · exact exists_590 h0 h1
private theorem block_591_615 (m : ℕ) (hlo : 591 ≤ m) (hhi : m ≤ 615) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_591 h0 h1
  · exact exists_592 h0 h1
  · exact exists_593 h0 h1
  · exact exists_594 h0 h1
  · exact exists_595 h0 h1
  · exact exists_596 h0 h1
  · exact exists_597 h0 h1
  · exact exists_598 h0 h1
  · exact exists_599 h0 h1
  · exact exists_600 h0 h1
  · exact exists_601 h0 h1
  · exact exists_602 h0 h1
  · exact exists_603 h0 h1
  · exact exists_604 h0 h1
  · exact exists_605 h0 h1
  · exact exists_606 h0 h1
  · exact exists_607 h0 h1
  · exact exists_608 h0 h1
  · exact exists_609 h0 h1
  · exact exists_610 h0 h1
  · exact exists_611 h0 h1
  · exact exists_612 h0 h1
  · exact exists_613 h0 h1
  · exact exists_614 h0 h1
  · exact exists_615 h0 h1
private theorem block_616_640 (m : ℕ) (hlo : 616 ≤ m) (hhi : m ≤ 640) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_616 h0 h1
  · exact exists_617 h0 h1
  · exact exists_618 h0 h1
  · exact exists_619 h0 h1
  · exact exists_620 h0 h1
  · exact exists_621 h0 h1
  · exact exists_622 h0 h1
  · exact exists_623 h0 h1
  · exact exists_624 h0 h1
  · exact exists_625 h0 h1
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
  · exact exists_628 h0 h1
  · exact exists_629 h0 h1
  · exact exists_630 h0 h1
  · exact exists_631 h0 h1
  · exact exists_632 h0 h1
  · exact exists_633 h0 h1
  · exact exists_634 h0 h1
  · exact exists_635 h0 h1
  · exact exists_636 h0 h1
  · exact exists_637 h0 h1
  · exact exists_638 h0 h1
  · exact exists_639 h0 h1
  · exact exists_640 h0 h1
private theorem block_641_665 (m : ℕ) (hlo : 641 ≤ m) (hhi : m ≤ 665) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_641 h0 h1
  · exact exists_642 h0 h1
  · exact exists_643 h0 h1
  · exact exists_644 h0 h1
  · exact exists_645 h0 h1
  · exact exists_646 h0 h1
  · exact exists_647 h0 h1
  · exact exists_648 h0 h1
  · exact exists_649 h0 h1
  · exact exists_650 h0 h1
  · exact exists_651 h0 h1
  · exact exists_652 h0 h1
  · exact exists_653 h0 h1
  · exact exists_654 h0 h1
  · exact exists_655 h0 h1
  · exact exists_656 h0 h1
  · exact exists_657 h0 h1
  · exact exists_658 h0 h1
  · exact exists_659 h0 h1
  · exact exists_660 h0 h1
  · exact exists_661 h0 h1
  · exact exists_662 h0 h1
  · exact exists_663 h0 h1
  · exact exists_664 h0 h1
  · exact exists_665 h0 h1
private theorem block_666_690 (m : ℕ) (hlo : 666 ≤ m) (hhi : m ≤ 690) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  interval_cases m
  · exact exists_666 h0 h1
  · exact exists_667 h0 h1
  · exact exists_668 h0 h1
  · exact exists_669 h0 h1
  · exact exists_670 h0 h1
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
  · exact exists_676 h0 h1
  · exact exists_677 h0 h1
  · exact exists_678 h0 h1
  · exact exists_679 h0 h1
  · exact exists_680 h0 h1
  · exact exists_681 h0 h1
  · exact exists_682 h0 h1
  · exact exists_683 h0 h1
  · exact exists_684 h0 h1
  · exact exists_685 h0 h1
  · exact exists_686 h0 h1
  · exact exists_687 h0 h1
  · exact exists_688 h0 h1
  · exact exists_689 h0 h1
  · exact exists_690 h0 h1

private theorem of_range (m : ℕ) (hlo : 541 ≤ m) (hN : m ≤ 690) (h0 : Nat.Prime (6 * m + 1)) (h1 : ¬ Nat.Prime (2 * (6 * m + 1) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1) := by
  rcases Nat.lt_or_ge m 566 with h566 | h566
  · exact block_541_565 m hlo (Nat.lt_succ_iff.mp h566) h0 h1
  rcases Nat.lt_or_ge m 591 with h591 | h591
  · exact block_566_590 m h566 (Nat.lt_succ_iff.mp h591) h0 h1
  rcases Nat.lt_or_ge m 616 with h616 | h616
  · exact block_591_615 m h591 (Nat.lt_succ_iff.mp h616) h0 h1
  rcases Nat.lt_or_ge m 641 with h641 | h641
  · exact block_616_640 m h616 (Nat.lt_succ_iff.mp h641) h0 h1
  rcases Nat.lt_or_ge m 666 with h666 | h666
  · exact block_641_665 m h641 (Nat.lt_succ_iff.mp h666) h0 h1
  exact block_666_690 m h666 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 540 < m → m ≤ 690 → Nat.Prime (6 * m + 1) → ¬ Nat.Prime (2 * (6 * m + 1) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1)

def H2 : Prop := ∀ m : ℕ, 690 < m → Nat.Prime (6 * m + 1) → ¬ Nat.Prime (2 * (6 * m + 1) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1)

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 541 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a092940_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 690
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a092940_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
