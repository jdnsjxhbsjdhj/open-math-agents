import OMAReductions.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a292084.R1.H1.R1.H1.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1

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

private theorem exists_451 (hm : 451 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 451 - 1) * q :=
  by omega
private theorem exists_452 (hm : 452 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 452 - 1) * q :=
  ⟨5869, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (hm : 453 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 453 - 1) * q :=
  by omega
private theorem exists_454 (hm : 454 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 454 - 1) * q :=
  ⟨2267, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (hm : 455 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 455 - 1) * q :=
  by omega
private theorem exists_456 (hm : 456 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 456 - 1) * q :=
  ⟨87911, 193, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (hm : 457 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 457 - 1) * q :=
  by omega
private theorem exists_458 (hm : 458 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 458 - 1) * q :=
  ⟨2287, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (hm : 459 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 459 - 1) * q :=
  by omega
private theorem exists_460 (hm : 460 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 460 - 1) * q :=
  ⟨2297, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (hm : 461 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 461 - 1) * q :=
  by omega
private theorem exists_462 (hm : 462 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 462 - 1) * q :=
  ⟨28151, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (hm : 463 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 463 - 1) * q :=
  by omega
private theorem exists_464 (hm : 464 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 464 - 1) * q :=
  ⟨7879, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (hm : 465 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 465 - 1) * q :=
  by omega
private theorem exists_466 (hm : 466 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 466 - 1) * q :=
  ⟨13499, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (hm : 467 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 467 - 1) * q :=
  by omega
private theorem exists_468 (hm : 468 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 468 - 1) * q :=
  ⟨28517, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (hm : 469 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 469 - 1) * q :=
  by omega
private theorem exists_470 (hm : 470 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 470 - 1) * q :=
  ⟨2347, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (hm : 471 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 471 - 1) * q :=
  by omega
private theorem exists_472 (hm : 472 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 472 - 1) * q :=
  ⟨2357, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (hm : 473 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 473 - 1) * q :=
  by omega
private theorem exists_474 (hm : 474 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 474 - 1) * q :=
  ⟨17519, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (hm : 475 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 475 - 1) * q :=
  by omega
private theorem exists_476 (hm : 476 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 476 - 1) * q :=
  ⟨2377, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (hm : 477 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 477 - 1) * q :=
  by omega
private theorem exists_478 (hm : 478 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 478 - 1) * q :=
  ⟨8117, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (hm : 479 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 479 - 1) * q :=
  by omega
private theorem exists_480 (hm : 480 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 480 - 1) * q :=
  ⟨46511, 97, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (hm : 481 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 481 - 1) * q :=
  by omega
private theorem exists_482 (hm : 482 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 482 - 1) * q :=
  ⟨13963, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (hm : 483 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 483 - 1) * q :=
  by omega
private theorem exists_484 (hm : 484 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 484 - 1) * q :=
  ⟨2417, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (hm : 485 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 485 - 1) * q :=
  by omega
private theorem exists_486 (hm : 486 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 486 - 1) * q :=
  ⟨6311, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (hm : 487 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 487 - 1) * q :=
  by omega
private theorem exists_488 (hm : 488 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 488 - 1) * q :=
  ⟨2437, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (hm : 489 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 489 - 1) * q :=
  by omega
private theorem exists_490 (hm : 490 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 490 - 1) * q :=
  ⟨2447, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (hm : 491 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 491 - 1) * q :=
  by omega
private theorem exists_492 (hm : 492 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 492 - 1) * q :=
  ⟨6389, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (hm : 493 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 493 - 1) * q :=
  by omega
private theorem exists_494 (hm : 494 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 494 - 1) * q :=
  ⟨2467, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (hm : 495 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 495 - 1) * q :=
  by omega
private theorem exists_496 (hm : 496 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 496 - 1) * q :=
  ⟨2477, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (hm : 497 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 497 - 1) * q :=
  by omega
private theorem exists_498 (hm : 498 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 498 - 1) * q :=
  ⟨30347, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (hm : 499 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 499 - 1) * q :=
  by omega
private theorem exists_500 (hm : 500 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 500 - 1) * q :=
  ⟨18481, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (hm : 501 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 501 - 1) * q :=
  by omega
private theorem exists_502 (hm : 502 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 502 - 1) * q :=
  ⟨14543, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (hm : 503 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 503 - 1) * q :=
  by omega
private theorem exists_504 (hm : 504 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 504 - 1) * q :=
  ⟨30713, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (hm : 505 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 505 - 1) * q :=
  by omega
private theorem exists_506 (hm : 506 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 506 - 1) * q :=
  ⟨6571, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (hm : 507 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 507 - 1) * q :=
  by omega
private theorem exists_508 (hm : 508 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 508 - 1) * q :=
  ⟨8627, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (hm : 509 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 509 - 1) * q :=
  by omega
private theorem exists_510 (hm : 510 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 510 - 1) * q :=
  ⟨31079, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (hm : 511 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 511 - 1) * q :=
  by omega
private theorem exists_512 (hm : 512 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 512 - 1) * q :=
  ⟨2557, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (hm : 513 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 513 - 1) * q :=
  by omega
private theorem exists_514 (hm : 514 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 514 - 1) * q :=
  ⟨14891, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (hm : 515 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 515 - 1) * q :=
  by omega
private theorem exists_516 (hm : 516 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 516 - 1) * q :=
  ⟨6701, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (hm : 517 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 517 - 1) * q :=
  by omega
private theorem exists_518 (hm : 518 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 518 - 1) * q :=
  ⟨27427, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (hm : 519 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 519 - 1) * q :=
  by omega
private theorem exists_520 (hm : 520 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 520 - 1) * q :=
  ⟨8831, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (hm : 521 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 521 - 1) * q :=
  by omega
private theorem exists_522 (hm : 522 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 522 - 1) * q :=
  ⟨6779, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (hm : 523 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 523 - 1) * q :=
  by omega
private theorem exists_524 (hm : 524 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 524 - 1) * q :=
  ⟨2617, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (hm : 525 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 525 - 1) * q :=
  by omega
private theorem exists_526 (hm : 526 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 526 - 1) * q :=
  ⟨8933, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (hm : 527 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 527 - 1) * q :=
  by omega
private theorem exists_528 (hm : 528 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 528 - 1) * q :=
  ⟨6857, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (hm : 529 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 529 - 1) * q :=
  by omega
private theorem exists_530 (hm : 530 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 530 - 1) * q :=
  ⟨2647, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (hm : 531 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 531 - 1) * q :=
  by omega
private theorem exists_532 (hm : 532 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 532 - 1) * q :=
  ⟨2657, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (hm : 533 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 533 - 1) * q :=
  by omega
private theorem exists_534 (hm : 534 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 534 - 1) * q :=
  ⟨19739, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (hm : 535 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 535 - 1) * q :=
  by omega
private theorem exists_536 (hm : 536 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 536 - 1) * q :=
  ⟨2677, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (hm : 537 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 537 - 1) * q :=
  by omega
private theorem exists_538 (hm : 538 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 538 - 1) * q :=
  ⟨2687, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (hm : 539 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 539 - 1) * q :=
  by omega
private theorem exists_540 (hm : 540 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 540 - 1) * q :=
  ⟨7013, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (hm : 541 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 541 - 1) * q :=
  by omega
private theorem exists_542 (hm : 542 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 542 - 1) * q :=
  ⟨2707, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (hm : 543 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 543 - 1) * q :=
  by omega
private theorem exists_544 (hm : 544 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 544 - 1) * q :=
  ⟨9239, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (hm : 545 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 545 - 1) * q :=
  by omega
private theorem exists_546 (hm : 546 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 546 - 1) * q :=
  ⟨20183, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (hm : 547 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 547 - 1) * q :=
  by omega
private theorem exists_548 (hm : 548 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 548 - 1) * q :=
  ⟨15877, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (hm : 549 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 549 - 1) * q :=
  by omega
private theorem exists_550 (hm : 550 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 550 - 1) * q :=
  ⟨9341, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (hm : 551 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 551 - 1) * q :=
  by omega
private theorem exists_552 (hm : 552 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 552 - 1) * q :=
  ⟨33641, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (hm : 553 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 553 - 1) * q :=
  by omega
private theorem exists_554 (hm : 554 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 554 - 1) * q :=
  ⟨2767, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (hm : 555 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 555 - 1) * q :=
  by omega
private theorem exists_556 (hm : 556 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 556 - 1) * q :=
  ⟨2777, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (hm : 557 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 557 - 1) * q :=
  by omega
private theorem exists_558 (hm : 558 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 558 - 1) * q :=
  ⟨7247, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (hm : 559 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 559 - 1) * q :=
  by omega
private theorem exists_560 (hm : 560 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 560 - 1) * q :=
  ⟨2797, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (hm : 561 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 561 - 1) * q :=
  by omega
private theorem exists_562 (hm : 562 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 562 - 1) * q :=
  ⟨23021, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (hm : 563 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 563 - 1) * q :=
  by omega
private theorem exists_564 (hm : 564 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 564 - 1) * q :=
  ⟨20849, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (hm : 565 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 565 - 1) * q :=
  by omega
private theorem exists_566 (hm : 566 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 566 - 1) * q :=
  ⟨7351, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (hm : 567 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 567 - 1) * q :=
  by omega
private theorem exists_568 (hm : 568 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 568 - 1) * q :=
  ⟨2837, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (hm : 569 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 569 - 1) * q :=
  by omega
private theorem exists_570 (hm : 570 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 570 - 1) * q :=
  ⟨34739, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (hm : 571 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 571 - 1) * q :=
  by omega
private theorem exists_572 (hm : 572 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 572 - 1) * q :=
  ⟨2857, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (hm : 573 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 573 - 1) * q :=
  by omega
private theorem exists_574 (hm : 574 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 574 - 1) * q :=
  ⟨9749, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (hm : 575 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 575 - 1) * q :=
  by omega
private theorem exists_576 (hm : 576 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 576 - 1) * q :=
  ⟨7481, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (hm : 577 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 577 - 1) * q :=
  by omega
private theorem exists_578 (hm : 578 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 578 - 1) * q :=
  ⟨2887, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (hm : 579 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 579 - 1) * q :=
  by omega
private theorem exists_580 (hm : 580 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 580 - 1) * q :=
  ⟨2897, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (hm : 581 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 581 - 1) * q :=
  by omega
private theorem exists_582 (hm : 582 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 582 - 1) * q :=
  ⟨7559, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (hm : 583 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 583 - 1) * q :=
  by omega
private theorem exists_584 (hm : 584 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 584 - 1) * q :=
  ⟨2917, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (hm : 585 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 585 - 1) * q :=
  by omega
private theorem exists_586 (hm : 586 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 586 - 1) * q :=
  ⟨2927, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (hm : 587 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 587 - 1) * q :=
  by omega
private theorem exists_588 (hm : 588 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 588 - 1) * q :=
  ⟨21737, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (hm : 589 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 589 - 1) * q :=
  by omega
private theorem exists_590 (hm : 590 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 590 - 1) * q :=
  ⟨24169, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (hm : 591 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 591 - 1) * q :=
  by omega
private theorem exists_592 (hm : 592 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 592 - 1) * q :=
  ⟨2957, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (hm : 593 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 593 - 1) * q :=
  by omega
private theorem exists_594 (hm : 594 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 594 - 1) * q :=
  ⟨93179, 157, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (hm : 595 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 595 - 1) * q :=
  by omega
private theorem exists_596 (hm : 596 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 596 - 1) * q :=
  ⟨7741, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (hm : 597 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 597 - 1) * q :=
  by omega
private theorem exists_598 (hm : 598 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 598 - 1) * q :=
  ⟨17327, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (hm : 599 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 599 - 1) * q :=
  by omega
private theorem exists_600 (hm : 600 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 600 - 1) * q :=
  ⟨7793, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_451 h0
  · exact exists_452 h0
  · exact exists_453 h0
  · exact exists_454 h0
  · exact exists_455 h0
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0
  · exact exists_463 h0
  · exact exists_464 h0
  · exact exists_465 h0
  · exact exists_466 h0
  · exact exists_467 h0
  · exact exists_468 h0
  · exact exists_469 h0
  · exact exists_470 h0
  · exact exists_471 h0
  · exact exists_472 h0
  · exact exists_473 h0
  · exact exists_474 h0
  · exact exists_475 h0
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_476 h0
  · exact exists_477 h0
  · exact exists_478 h0
  · exact exists_479 h0
  · exact exists_480 h0
  · exact exists_481 h0
  · exact exists_482 h0
  · exact exists_483 h0
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_501 h0
  · exact exists_502 h0
  · exact exists_503 h0
  · exact exists_504 h0
  · exact exists_505 h0
  · exact exists_506 h0
  · exact exists_507 h0
  · exact exists_508 h0
  · exact exists_509 h0
  · exact exists_510 h0
  · exact exists_511 h0
  · exact exists_512 h0
  · exact exists_513 h0
  · exact exists_514 h0
  · exact exists_515 h0
  · exact exists_516 h0
  · exact exists_517 h0
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
  · exact exists_529 h0
  · exact exists_530 h0
  · exact exists_531 h0
  · exact exists_532 h0
  · exact exists_533 h0
  · exact exists_534 h0
  · exact exists_535 h0
  · exact exists_536 h0
  · exact exists_537 h0
  · exact exists_538 h0
  · exact exists_539 h0
  · exact exists_540 h0
  · exact exists_541 h0
  · exact exists_542 h0
  · exact exists_543 h0
  · exact exists_544 h0
  · exact exists_545 h0
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
  · exact exists_567 h0
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476) h0
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501) h0
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0
  exact block_576_600 n h576 hN h0

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

def H2 : Prop := ∀ n : ℕ, 600 < n → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1
