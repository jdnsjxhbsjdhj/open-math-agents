import OMAReductions.R_oeis_a092940_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a092940.R1.H2.R1.H2.R1.H2.R1 at m = 540 (cases in [391, 540]). -/

namespace OMA.R_oeis_a092940_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_391 (hp : Nat.Prime (6 * 391 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 391 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 391 ∧ Nat.Prime (6 * (391 - d) + 5) ∧ Nat.Prime (6 * (391 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_392 (hp : Nat.Prime (6 * 392 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 392 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 392 ∧ Nat.Prime (6 * (392 - d) + 5) ∧ Nat.Prime (6 * (392 + d) + 5) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_393 (hp : Nat.Prime (6 * 393 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 393 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 393 ∧ Nat.Prime (6 * (393 - d) + 5) ∧ Nat.Prime (6 * (393 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime (6 * 394 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 394 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 394 ∧ Nat.Prime (6 * (394 - d) + 5) ∧ Nat.Prime (6 * (394 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime (6 * 395 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 395 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 395 ∧ Nat.Prime (6 * (395 - d) + 5) ∧ Nat.Prime (6 * (395 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime (6 * 396 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 396 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 396 ∧ Nat.Prime (6 * (396 - d) + 5) ∧ Nat.Prime (6 * (396 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_397 (hp : Nat.Prime (6 * 397 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 397 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 397 ∧ Nat.Prime (6 * (397 - d) + 5) ∧ Nat.Prime (6 * (397 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_398 (hp : Nat.Prime (6 * 398 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 398 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 398 ∧ Nat.Prime (6 * (398 - d) + 5) ∧ Nat.Prime (6 * (398 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_399 (hp : Nat.Prime (6 * 399 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 399 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 399 ∧ Nat.Prime (6 * (399 - d) + 5) ∧ Nat.Prime (6 * (399 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_400 (hp : Nat.Prime (6 * 400 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 400 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 400 ∧ Nat.Prime (6 * (400 - d) + 5) ∧ Nat.Prime (6 * (400 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_401 (hp : Nat.Prime (6 * 401 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 401 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 401 ∧ Nat.Prime (6 * (401 - d) + 5) ∧ Nat.Prime (6 * (401 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_402 (hp : Nat.Prime (6 * 402 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 402 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 402 ∧ Nat.Prime (6 * (402 - d) + 5) ∧ Nat.Prime (6 * (402 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_403 (hp : Nat.Prime (6 * 403 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 403 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 403 ∧ Nat.Prime (6 * (403 - d) + 5) ∧ Nat.Prime (6 * (403 + d) + 5) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_404 (hp : Nat.Prime (6 * 404 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 404 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 404 ∧ Nat.Prime (6 * (404 - d) + 5) ∧ Nat.Prime (6 * (404 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime (6 * 405 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 405 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 405 ∧ Nat.Prime (6 * (405 - d) + 5) ∧ Nat.Prime (6 * (405 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime (6 * 406 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 406 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 406 ∧ Nat.Prime (6 * (406 - d) + 5) ∧ Nat.Prime (6 * (406 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_407 (hp : Nat.Prime (6 * 407 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 407 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 407 ∧ Nat.Prime (6 * (407 - d) + 5) ∧ Nat.Prime (6 * (407 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_408 (hp : Nat.Prime (6 * 408 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 408 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 408 ∧ Nat.Prime (6 * (408 - d) + 5) ∧ Nat.Prime (6 * (408 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime (6 * 409 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 409 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 409 ∧ Nat.Prime (6 * (409 - d) + 5) ∧ Nat.Prime (6 * (409 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_410 (hp : Nat.Prime (6 * 410 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 410 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 410 ∧ Nat.Prime (6 * (410 - d) + 5) ∧ Nat.Prime (6 * (410 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime (6 * 411 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 411 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 411 ∧ Nat.Prime (6 * (411 - d) + 5) ∧ Nat.Prime (6 * (411 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime (6 * 412 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 412 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 412 ∧ Nat.Prime (6 * (412 - d) + 5) ∧ Nat.Prime (6 * (412 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_413 (hp : Nat.Prime (6 * 413 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 413 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 413 ∧ Nat.Prime (6 * (413 - d) + 5) ∧ Nat.Prime (6 * (413 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime (6 * 414 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 414 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 414 ∧ Nat.Prime (6 * (414 - d) + 5) ∧ Nat.Prime (6 * (414 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime (6 * 415 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 415 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 415 ∧ Nat.Prime (6 * (415 - d) + 5) ∧ Nat.Prime (6 * (415 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime (6 * 416 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 416 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 416 ∧ Nat.Prime (6 * (416 - d) + 5) ∧ Nat.Prime (6 * (416 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime (6 * 417 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 417 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 417 ∧ Nat.Prime (6 * (417 - d) + 5) ∧ Nat.Prime (6 * (417 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime (6 * 418 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 418 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 418 ∧ Nat.Prime (6 * (418 - d) + 5) ∧ Nat.Prime (6 * (418 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime (6 * 419 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 419 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 419 ∧ Nat.Prime (6 * (419 - d) + 5) ∧ Nat.Prime (6 * (419 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_420 (hp : Nat.Prime (6 * 420 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 420 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 420 ∧ Nat.Prime (6 * (420 - d) + 5) ∧ Nat.Prime (6 * (420 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime (6 * 421 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 421 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 421 ∧ Nat.Prime (6 * (421 - d) + 5) ∧ Nat.Prime (6 * (421 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_422 (hp : Nat.Prime (6 * 422 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 422 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 422 ∧ Nat.Prime (6 * (422 - d) + 5) ∧ Nat.Prime (6 * (422 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime (6 * 423 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 423 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 423 ∧ Nat.Prime (6 * (423 - d) + 5) ∧ Nat.Prime (6 * (423 + d) + 5) :=
  ⟨11, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_424 (hp : Nat.Prime (6 * 424 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 424 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 424 ∧ Nat.Prime (6 * (424 - d) + 5) ∧ Nat.Prime (6 * (424 + d) + 5) :=
  ⟨12, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_425 (hp : Nat.Prime (6 * 425 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 425 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 425 ∧ Nat.Prime (6 * (425 - d) + 5) ∧ Nat.Prime (6 * (425 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime (6 * 426 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 426 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 426 ∧ Nat.Prime (6 * (426 - d) + 5) ∧ Nat.Prime (6 * (426 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime (6 * 427 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 427 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 427 ∧ Nat.Prime (6 * (427 - d) + 5) ∧ Nat.Prime (6 * (427 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime (6 * 428 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 428 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 428 ∧ Nat.Prime (6 * (428 - d) + 5) ∧ Nat.Prime (6 * (428 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime (6 * 429 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 429 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 429 ∧ Nat.Prime (6 * (429 - d) + 5) ∧ Nat.Prime (6 * (429 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_430 (hp : Nat.Prime (6 * 430 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 430 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 430 ∧ Nat.Prime (6 * (430 - d) + 5) ∧ Nat.Prime (6 * (430 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime (6 * 431 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 431 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 431 ∧ Nat.Prime (6 * (431 - d) + 5) ∧ Nat.Prime (6 * (431 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_432 (hp : Nat.Prime (6 * 432 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 432 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 432 ∧ Nat.Prime (6 * (432 - d) + 5) ∧ Nat.Prime (6 * (432 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime (6 * 433 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 433 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 433 ∧ Nat.Prime (6 * (433 - d) + 5) ∧ Nat.Prime (6 * (433 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_434 (hp : Nat.Prime (6 * 434 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 434 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 434 ∧ Nat.Prime (6 * (434 - d) + 5) ∧ Nat.Prime (6 * (434 + d) + 5) :=
  ⟨13, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_435 (hp : Nat.Prime (6 * 435 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 435 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 435 ∧ Nat.Prime (6 * (435 - d) + 5) ∧ Nat.Prime (6 * (435 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime (6 * 436 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 436 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 436 ∧ Nat.Prime (6 * (436 - d) + 5) ∧ Nat.Prime (6 * (436 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_437 (hp : Nat.Prime (6 * 437 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 437 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 437 ∧ Nat.Prime (6 * (437 - d) + 5) ∧ Nat.Prime (6 * (437 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime (6 * 438 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 438 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 438 ∧ Nat.Prime (6 * (438 - d) + 5) ∧ Nat.Prime (6 * (438 + d) + 5) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_439 (hp : Nat.Prime (6 * 439 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 439 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 439 ∧ Nat.Prime (6 * (439 - d) + 5) ∧ Nat.Prime (6 * (439 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_440 (hp : Nat.Prime (6 * 440 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 440 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 440 ∧ Nat.Prime (6 * (440 - d) + 5) ∧ Nat.Prime (6 * (440 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime (6 * 441 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 441 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 441 ∧ Nat.Prime (6 * (441 - d) + 5) ∧ Nat.Prime (6 * (441 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime (6 * 442 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 442 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 442 ∧ Nat.Prime (6 * (442 - d) + 5) ∧ Nat.Prime (6 * (442 + d) + 5) :=
  ⟨6, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_443 (hp : Nat.Prime (6 * 443 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 443 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 443 ∧ Nat.Prime (6 * (443 - d) + 5) ∧ Nat.Prime (6 * (443 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_444 (hp : Nat.Prime (6 * 444 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 444 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 444 ∧ Nat.Prime (6 * (444 - d) + 5) ∧ Nat.Prime (6 * (444 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime (6 * 445 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 445 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 445 ∧ Nat.Prime (6 * (445 - d) + 5) ∧ Nat.Prime (6 * (445 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime (6 * 446 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 446 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 446 ∧ Nat.Prime (6 * (446 - d) + 5) ∧ Nat.Prime (6 * (446 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime (6 * 447 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 447 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 447 ∧ Nat.Prime (6 * (447 - d) + 5) ∧ Nat.Prime (6 * (447 + d) + 5) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_448 (hp : Nat.Prime (6 * 448 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 448 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 448 ∧ Nat.Prime (6 * (448 - d) + 5) ∧ Nat.Prime (6 * (448 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_449 (hp : Nat.Prime (6 * 449 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 449 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 449 ∧ Nat.Prime (6 * (449 - d) + 5) ∧ Nat.Prime (6 * (449 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_450 (hp : Nat.Prime (6 * 450 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 450 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 450 ∧ Nat.Prime (6 * (450 - d) + 5) ∧ Nat.Prime (6 * (450 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime (6 * 451 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 451 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 451 ∧ Nat.Prime (6 * (451 - d) + 5) ∧ Nat.Prime (6 * (451 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_452 (hp : Nat.Prime (6 * 452 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 452 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 452 ∧ Nat.Prime (6 * (452 - d) + 5) ∧ Nat.Prime (6 * (452 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime (6 * 453 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 453 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 453 ∧ Nat.Prime (6 * (453 - d) + 5) ∧ Nat.Prime (6 * (453 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime (6 * 454 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 454 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 454 ∧ Nat.Prime (6 * (454 - d) + 5) ∧ Nat.Prime (6 * (454 + d) + 5) :=
  ⟨12, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_455 (hp : Nat.Prime (6 * 455 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 455 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 455 ∧ Nat.Prime (6 * (455 - d) + 5) ∧ Nat.Prime (6 * (455 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime (6 * 456 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 456 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 456 ∧ Nat.Prime (6 * (456 - d) + 5) ∧ Nat.Prime (6 * (456 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_457 (hp : Nat.Prime (6 * 457 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 457 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 457 ∧ Nat.Prime (6 * (457 - d) + 5) ∧ Nat.Prime (6 * (457 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_458 (hp : Nat.Prime (6 * 458 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 458 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 458 ∧ Nat.Prime (6 * (458 - d) + 5) ∧ Nat.Prime (6 * (458 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_459 (hp : Nat.Prime (6 * 459 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 459 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 459 ∧ Nat.Prime (6 * (459 - d) + 5) ∧ Nat.Prime (6 * (459 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime (6 * 460 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 460 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 460 ∧ Nat.Prime (6 * (460 - d) + 5) ∧ Nat.Prime (6 * (460 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime (6 * 461 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 461 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 461 ∧ Nat.Prime (6 * (461 - d) + 5) ∧ Nat.Prime (6 * (461 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_462 (hp : Nat.Prime (6 * 462 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 462 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 462 ∧ Nat.Prime (6 * (462 - d) + 5) ∧ Nat.Prime (6 * (462 + d) + 5) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_463 (hp : Nat.Prime (6 * 463 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 463 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 463 ∧ Nat.Prime (6 * (463 - d) + 5) ∧ Nat.Prime (6 * (463 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_464 (hp : Nat.Prime (6 * 464 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 464 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 464 ∧ Nat.Prime (6 * (464 - d) + 5) ∧ Nat.Prime (6 * (464 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_465 (hp : Nat.Prime (6 * 465 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 465 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 465 ∧ Nat.Prime (6 * (465 - d) + 5) ∧ Nat.Prime (6 * (465 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime (6 * 466 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 466 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 466 ∧ Nat.Prime (6 * (466 - d) + 5) ∧ Nat.Prime (6 * (466 + d) + 5) :=
  ⟨10, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_467 (hp : Nat.Prime (6 * 467 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 467 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 467 ∧ Nat.Prime (6 * (467 - d) + 5) ∧ Nat.Prime (6 * (467 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_468 (hp : Nat.Prime (6 * 468 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 468 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 468 ∧ Nat.Prime (6 * (468 - d) + 5) ∧ Nat.Prime (6 * (468 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime (6 * 469 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 469 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 469 ∧ Nat.Prime (6 * (469 - d) + 5) ∧ Nat.Prime (6 * (469 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_470 (hp : Nat.Prime (6 * 470 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 470 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 470 ∧ Nat.Prime (6 * (470 - d) + 5) ∧ Nat.Prime (6 * (470 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime (6 * 471 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 471 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 471 ∧ Nat.Prime (6 * (471 - d) + 5) ∧ Nat.Prime (6 * (471 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime (6 * 472 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 472 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 472 ∧ Nat.Prime (6 * (472 - d) + 5) ∧ Nat.Prime (6 * (472 + d) + 5) :=
  ⟨10, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_473 (hp : Nat.Prime (6 * 473 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 473 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 473 ∧ Nat.Prime (6 * (473 - d) + 5) ∧ Nat.Prime (6 * (473 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_474 (hp : Nat.Prime (6 * 474 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 474 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 474 ∧ Nat.Prime (6 * (474 - d) + 5) ∧ Nat.Prime (6 * (474 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime (6 * 475 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 475 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 475 ∧ Nat.Prime (6 * (475 - d) + 5) ∧ Nat.Prime (6 * (475 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime (6 * 476 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 476 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 476 ∧ Nat.Prime (6 * (476 - d) + 5) ∧ Nat.Prime (6 * (476 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_477 (hp : Nat.Prime (6 * 477 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 477 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 477 ∧ Nat.Prime (6 * (477 - d) + 5) ∧ Nat.Prime (6 * (477 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime (6 * 478 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 478 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 478 ∧ Nat.Prime (6 * (478 - d) + 5) ∧ Nat.Prime (6 * (478 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime (6 * 479 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 479 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 479 ∧ Nat.Prime (6 * (479 - d) + 5) ∧ Nat.Prime (6 * (479 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_480 (hp : Nat.Prime (6 * 480 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 480 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 480 ∧ Nat.Prime (6 * (480 - d) + 5) ∧ Nat.Prime (6 * (480 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime (6 * 481 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 481 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 481 ∧ Nat.Prime (6 * (481 - d) + 5) ∧ Nat.Prime (6 * (481 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime (6 * 482 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 482 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 482 ∧ Nat.Prime (6 * (482 - d) + 5) ∧ Nat.Prime (6 * (482 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_483 (hp : Nat.Prime (6 * 483 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 483 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 483 ∧ Nat.Prime (6 * (483 - d) + 5) ∧ Nat.Prime (6 * (483 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_484 (hp : Nat.Prime (6 * 484 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 484 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 484 ∧ Nat.Prime (6 * (484 - d) + 5) ∧ Nat.Prime (6 * (484 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_485 (hp : Nat.Prime (6 * 485 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 485 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 485 ∧ Nat.Prime (6 * (485 - d) + 5) ∧ Nat.Prime (6 * (485 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime (6 * 486 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 486 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 486 ∧ Nat.Prime (6 * (486 - d) + 5) ∧ Nat.Prime (6 * (486 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime (6 * 487 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 487 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 487 ∧ Nat.Prime (6 * (487 - d) + 5) ∧ Nat.Prime (6 * (487 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_488 (hp : Nat.Prime (6 * 488 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 488 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 488 ∧ Nat.Prime (6 * (488 - d) + 5) ∧ Nat.Prime (6 * (488 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime (6 * 489 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 489 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 489 ∧ Nat.Prime (6 * (489 - d) + 5) ∧ Nat.Prime (6 * (489 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_490 (hp : Nat.Prime (6 * 490 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 490 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 490 ∧ Nat.Prime (6 * (490 - d) + 5) ∧ Nat.Prime (6 * (490 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime (6 * 491 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 491 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 491 ∧ Nat.Prime (6 * (491 - d) + 5) ∧ Nat.Prime (6 * (491 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_492 (hp : Nat.Prime (6 * 492 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 492 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 492 ∧ Nat.Prime (6 * (492 - d) + 5) ∧ Nat.Prime (6 * (492 + d) + 5) :=
  ⟨9, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_493 (hp : Nat.Prime (6 * 493 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 493 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 493 ∧ Nat.Prime (6 * (493 - d) + 5) ∧ Nat.Prime (6 * (493 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_494 (hp : Nat.Prime (6 * 494 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 494 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 494 ∧ Nat.Prime (6 * (494 - d) + 5) ∧ Nat.Prime (6 * (494 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_495 (hp : Nat.Prime (6 * 495 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 495 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 495 ∧ Nat.Prime (6 * (495 - d) + 5) ∧ Nat.Prime (6 * (495 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime (6 * 496 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 496 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 496 ∧ Nat.Prime (6 * (496 - d) + 5) ∧ Nat.Prime (6 * (496 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime (6 * 497 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 497 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 497 ∧ Nat.Prime (6 * (497 - d) + 5) ∧ Nat.Prime (6 * (497 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime (6 * 498 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 498 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 498 ∧ Nat.Prime (6 * (498 - d) + 5) ∧ Nat.Prime (6 * (498 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime (6 * 499 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 499 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 499 ∧ Nat.Prime (6 * (499 - d) + 5) ∧ Nat.Prime (6 * (499 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_500 (hp : Nat.Prime (6 * 500 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 500 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 500 ∧ Nat.Prime (6 * (500 - d) + 5) ∧ Nat.Prime (6 * (500 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime (6 * 501 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 501 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 501 ∧ Nat.Prime (6 * (501 - d) + 5) ∧ Nat.Prime (6 * (501 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_502 (hp : Nat.Prime (6 * 502 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 502 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 502 ∧ Nat.Prime (6 * (502 - d) + 5) ∧ Nat.Prime (6 * (502 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime (6 * 503 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 503 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 503 ∧ Nat.Prime (6 * (503 - d) + 5) ∧ Nat.Prime (6 * (503 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_504 (hp : Nat.Prime (6 * 504 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 504 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 504 ∧ Nat.Prime (6 * (504 - d) + 5) ∧ Nat.Prime (6 * (504 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime (6 * 505 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 505 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 505 ∧ Nat.Prime (6 * (505 - d) + 5) ∧ Nat.Prime (6 * (505 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime (6 * 506 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 506 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 506 ∧ Nat.Prime (6 * (506 - d) + 5) ∧ Nat.Prime (6 * (506 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_507 (hp : Nat.Prime (6 * 507 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 507 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 507 ∧ Nat.Prime (6 * (507 - d) + 5) ∧ Nat.Prime (6 * (507 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime (6 * 508 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 508 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 508 ∧ Nat.Prime (6 * (508 - d) + 5) ∧ Nat.Prime (6 * (508 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime (6 * 509 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 509 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 509 ∧ Nat.Prime (6 * (509 - d) + 5) ∧ Nat.Prime (6 * (509 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_510 (hp : Nat.Prime (6 * 510 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 510 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 510 ∧ Nat.Prime (6 * (510 - d) + 5) ∧ Nat.Prime (6 * (510 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime (6 * 511 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 511 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 511 ∧ Nat.Prime (6 * (511 - d) + 5) ∧ Nat.Prime (6 * (511 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime (6 * 512 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 512 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 512 ∧ Nat.Prime (6 * (512 - d) + 5) ∧ Nat.Prime (6 * (512 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime (6 * 513 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 513 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 513 ∧ Nat.Prime (6 * (513 - d) + 5) ∧ Nat.Prime (6 * (513 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_514 (hp : Nat.Prime (6 * 514 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 514 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 514 ∧ Nat.Prime (6 * (514 - d) + 5) ∧ Nat.Prime (6 * (514 + d) + 5) :=
  ⟨8, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_515 (hp : Nat.Prime (6 * 515 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 515 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 515 ∧ Nat.Prime (6 * (515 - d) + 5) ∧ Nat.Prime (6 * (515 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime (6 * 516 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 516 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 516 ∧ Nat.Prime (6 * (516 - d) + 5) ∧ Nat.Prime (6 * (516 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime (6 * 517 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 517 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 517 ∧ Nat.Prime (6 * (517 - d) + 5) ∧ Nat.Prime (6 * (517 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime (6 * 518 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 518 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 518 ∧ Nat.Prime (6 * (518 - d) + 5) ∧ Nat.Prime (6 * (518 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime (6 * 519 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 519 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 519 ∧ Nat.Prime (6 * (519 - d) + 5) ∧ Nat.Prime (6 * (519 + d) + 5) :=
  ⟨30, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_520 (hp : Nat.Prime (6 * 520 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 520 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 520 ∧ Nat.Prime (6 * (520 - d) + 5) ∧ Nat.Prime (6 * (520 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime (6 * 521 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 521 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 521 ∧ Nat.Prime (6 * (521 - d) + 5) ∧ Nat.Prime (6 * (521 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_522 (hp : Nat.Prime (6 * 522 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 522 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 522 ∧ Nat.Prime (6 * (522 - d) + 5) ∧ Nat.Prime (6 * (522 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_523 (hp : Nat.Prime (6 * 523 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 523 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 523 ∧ Nat.Prime (6 * (523 - d) + 5) ∧ Nat.Prime (6 * (523 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_524 (hp : Nat.Prime (6 * 524 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 524 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 524 ∧ Nat.Prime (6 * (524 - d) + 5) ∧ Nat.Prime (6 * (524 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime (6 * 525 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 525 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 525 ∧ Nat.Prime (6 * (525 - d) + 5) ∧ Nat.Prime (6 * (525 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime (6 * 526 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 526 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 526 ∧ Nat.Prime (6 * (526 - d) + 5) ∧ Nat.Prime (6 * (526 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime (6 * 527 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 527 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 527 ∧ Nat.Prime (6 * (527 - d) + 5) ∧ Nat.Prime (6 * (527 + d) + 5) :=
  ⟨14, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_528 (hp : Nat.Prime (6 * 528 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 528 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 528 ∧ Nat.Prime (6 * (528 - d) + 5) ∧ Nat.Prime (6 * (528 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime (6 * 529 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 529 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 529 ∧ Nat.Prime (6 * (529 - d) + 5) ∧ Nat.Prime (6 * (529 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime (6 * 530 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 530 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 530 ∧ Nat.Prime (6 * (530 - d) + 5) ∧ Nat.Prime (6 * (530 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime (6 * 531 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 531 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 531 ∧ Nat.Prime (6 * (531 - d) + 5) ∧ Nat.Prime (6 * (531 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_532 (hp : Nat.Prime (6 * 532 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 532 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 532 ∧ Nat.Prime (6 * (532 - d) + 5) ∧ Nat.Prime (6 * (532 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime (6 * 533 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 533 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 533 ∧ Nat.Prime (6 * (533 - d) + 5) ∧ Nat.Prime (6 * (533 + d) + 5) :=
  ⟨20, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_534 (hp : Nat.Prime (6 * 534 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 534 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 534 ∧ Nat.Prime (6 * (534 - d) + 5) ∧ Nat.Prime (6 * (534 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_535 (hp : Nat.Prime (6 * 535 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 535 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 535 ∧ Nat.Prime (6 * (535 - d) + 5) ∧ Nat.Prime (6 * (535 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime (6 * 536 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 536 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 536 ∧ Nat.Prime (6 * (536 - d) + 5) ∧ Nat.Prime (6 * (536 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_537 (hp : Nat.Prime (6 * 537 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 537 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 537 ∧ Nat.Prime (6 * (537 - d) + 5) ∧ Nat.Prime (6 * (537 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime (6 * 538 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 538 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 538 ∧ Nat.Prime (6 * (538 - d) + 5) ∧ Nat.Prime (6 * (538 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime (6 * 539 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 539 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 539 ∧ Nat.Prime (6 * (539 - d) + 5) ∧ Nat.Prime (6 * (539 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime (6 * 540 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 540 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 540 ∧ Nat.Prime (6 * (540 - d) + 5) ∧ Nat.Prime (6 * (540 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)

private theorem block_391_415 (m : ℕ) (hlo : 391 ≤ m) (hhi : m ≤ 415) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_391 h0 h1
  · exact exists_392 h0 h1
  · exact exists_393 h0 h1
  · exact exists_394 h0 h1
  · exact exists_395 h0 h1
  · exact exists_396 h0 h1
  · exact exists_397 h0 h1
  · exact exists_398 h0 h1
  · exact exists_399 h0 h1
  · exact exists_400 h0 h1
  · exact exists_401 h0 h1
  · exact exists_402 h0 h1
  · exact exists_403 h0 h1
  · exact exists_404 h0 h1
  · exact exists_405 h0 h1
  · exact exists_406 h0 h1
  · exact exists_407 h0 h1
  · exact exists_408 h0 h1
  · exact exists_409 h0 h1
  · exact exists_410 h0 h1
  · exact exists_411 h0 h1
  · exact exists_412 h0 h1
  · exact exists_413 h0 h1
  · exact exists_414 h0 h1
  · exact exists_415 h0 h1
private theorem block_416_440 (m : ℕ) (hlo : 416 ≤ m) (hhi : m ≤ 440) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_416 h0 h1
  · exact exists_417 h0 h1
  · exact exists_418 h0 h1
  · exact exists_419 h0 h1
  · exact exists_420 h0 h1
  · exact exists_421 h0 h1
  · exact exists_422 h0 h1
  · exact exists_423 h0 h1
  · exact exists_424 h0 h1
  · exact exists_425 h0 h1
  · exact exists_426 h0 h1
  · exact exists_427 h0 h1
  · exact exists_428 h0 h1
  · exact exists_429 h0 h1
  · exact exists_430 h0 h1
  · exact exists_431 h0 h1
  · exact exists_432 h0 h1
  · exact exists_433 h0 h1
  · exact exists_434 h0 h1
  · exact exists_435 h0 h1
  · exact exists_436 h0 h1
  · exact exists_437 h0 h1
  · exact exists_438 h0 h1
  · exact exists_439 h0 h1
  · exact exists_440 h0 h1
private theorem block_441_465 (m : ℕ) (hlo : 441 ≤ m) (hhi : m ≤ 465) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_441 h0 h1
  · exact exists_442 h0 h1
  · exact exists_443 h0 h1
  · exact exists_444 h0 h1
  · exact exists_445 h0 h1
  · exact exists_446 h0 h1
  · exact exists_447 h0 h1
  · exact exists_448 h0 h1
  · exact exists_449 h0 h1
  · exact exists_450 h0 h1
  · exact exists_451 h0 h1
  · exact exists_452 h0 h1
  · exact exists_453 h0 h1
  · exact exists_454 h0 h1
  · exact exists_455 h0 h1
  · exact exists_456 h0 h1
  · exact exists_457 h0 h1
  · exact exists_458 h0 h1
  · exact exists_459 h0 h1
  · exact exists_460 h0 h1
  · exact exists_461 h0 h1
  · exact exists_462 h0 h1
  · exact exists_463 h0 h1
  · exact exists_464 h0 h1
  · exact exists_465 h0 h1
private theorem block_466_490 (m : ℕ) (hlo : 466 ≤ m) (hhi : m ≤ 490) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_466 h0 h1
  · exact exists_467 h0 h1
  · exact exists_468 h0 h1
  · exact exists_469 h0 h1
  · exact exists_470 h0 h1
  · exact exists_471 h0 h1
  · exact exists_472 h0 h1
  · exact exists_473 h0 h1
  · exact exists_474 h0 h1
  · exact exists_475 h0 h1
  · exact exists_476 h0 h1
  · exact exists_477 h0 h1
  · exact exists_478 h0 h1
  · exact exists_479 h0 h1
  · exact exists_480 h0 h1
  · exact exists_481 h0 h1
  · exact exists_482 h0 h1
  · exact exists_483 h0 h1
  · exact exists_484 h0 h1
  · exact exists_485 h0 h1
  · exact exists_486 h0 h1
  · exact exists_487 h0 h1
  · exact exists_488 h0 h1
  · exact exists_489 h0 h1
  · exact exists_490 h0 h1
private theorem block_491_515 (m : ℕ) (hlo : 491 ≤ m) (hhi : m ≤ 515) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_491 h0 h1
  · exact exists_492 h0 h1
  · exact exists_493 h0 h1
  · exact exists_494 h0 h1
  · exact exists_495 h0 h1
  · exact exists_496 h0 h1
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1
  · exact exists_501 h0 h1
  · exact exists_502 h0 h1
  · exact exists_503 h0 h1
  · exact exists_504 h0 h1
  · exact exists_505 h0 h1
  · exact exists_506 h0 h1
  · exact exists_507 h0 h1
  · exact exists_508 h0 h1
  · exact exists_509 h0 h1
  · exact exists_510 h0 h1
  · exact exists_511 h0 h1
  · exact exists_512 h0 h1
  · exact exists_513 h0 h1
  · exact exists_514 h0 h1
  · exact exists_515 h0 h1
private theorem block_516_540 (m : ℕ) (hlo : 516 ≤ m) (hhi : m ≤ 540) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_516 h0 h1
  · exact exists_517 h0 h1
  · exact exists_518 h0 h1
  · exact exists_519 h0 h1
  · exact exists_520 h0 h1
  · exact exists_521 h0 h1
  · exact exists_522 h0 h1
  · exact exists_523 h0 h1
  · exact exists_524 h0 h1
  · exact exists_525 h0 h1
  · exact exists_526 h0 h1
  · exact exists_527 h0 h1
  · exact exists_528 h0 h1
  · exact exists_529 h0 h1
  · exact exists_530 h0 h1
  · exact exists_531 h0 h1
  · exact exists_532 h0 h1
  · exact exists_533 h0 h1
  · exact exists_534 h0 h1
  · exact exists_535 h0 h1
  · exact exists_536 h0 h1
  · exact exists_537 h0 h1
  · exact exists_538 h0 h1
  · exact exists_539 h0 h1
  · exact exists_540 h0 h1

private theorem of_range (m : ℕ) (hlo : 391 ≤ m) (hN : m ≤ 540) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  rcases Nat.lt_or_ge m 416 with h416 | h416
  · exact block_391_415 m hlo (Nat.lt_succ_iff.mp h416) h0 h1
  rcases Nat.lt_or_ge m 441 with h441 | h441
  · exact block_416_440 m h416 (Nat.lt_succ_iff.mp h441) h0 h1
  rcases Nat.lt_or_ge m 466 with h466 | h466
  · exact block_441_465 m h441 (Nat.lt_succ_iff.mp h466) h0 h1
  rcases Nat.lt_or_ge m 491 with h491 | h491
  · exact block_466_490 m h466 (Nat.lt_succ_iff.mp h491) h0 h1
  rcases Nat.lt_or_ge m 516 with h516 | h516
  · exact block_491_515 m h491 (Nat.lt_succ_iff.mp h516) h0 h1
  exact block_516_540 m h516 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 390 < m → m ≤ 540 → Nat.Prime (6 * m + 5) → ¬ Nat.Prime (2 * (6 * m + 5) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5)

def H2 : Prop := ∀ m : ℕ, 540 < m → Nat.Prime (6 * m + 5) → ¬ Nat.Prime (2 * (6 * m + 5) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5)

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 391 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a092940_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 540
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a092940_R1_H2_R1_H2_R1_H2_R1_H2_R1
