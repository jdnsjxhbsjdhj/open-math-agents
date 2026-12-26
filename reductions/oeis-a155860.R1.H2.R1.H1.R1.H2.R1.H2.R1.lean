import OMAReductions.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H1.R1.H2.R1 at n = 500 (cases in [351, 500]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1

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

private theorem exists_351 : ∃ a b : ℕ, (6 * 351 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 351 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_352 : ∃ a b : ℕ, (6 * 352 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 352 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_353 : ∃ a b : ℕ, (6 * 353 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 353 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_354 : ∃ a b : ℕ, (6 * 354 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 354 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_355 : ∃ a b : ℕ, (6 * 355 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 355 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_356 : ∃ a b : ℕ, (6 * 356 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 356 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_357 : ∃ a b : ℕ, (6 * 357 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 357 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_358 : ∃ a b : ℕ, (6 * 358 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 358 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_359 : ∃ a b : ℕ, (6 * 359 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 359 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_360 : ∃ a b : ℕ, (6 * 360 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 360 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_361 : ∃ a b : ℕ, (6 * 361 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 361 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_362 : ∃ a b : ℕ, (6 * 362 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 362 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_363 : ∃ a b : ℕ, (6 * 363 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 363 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_364 : ∃ a b : ℕ, (6 * 364 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 364 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_365 : ∃ a b : ℕ, (6 * 365 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 365 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_366 : ∃ a b : ℕ, (6 * 366 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 366 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, Or.inr (by norm_num)⟩
private theorem exists_367 : ∃ a b : ℕ, (6 * 367 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 367 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_368 : ∃ a b : ℕ, (6 * 368 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 368 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_369 : ∃ a b : ℕ, (6 * 369 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 369 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_370 : ∃ a b : ℕ, (6 * 370 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 370 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_371 : ∃ a b : ℕ, (6 * 371 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 371 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_372 : ∃ a b : ℕ, (6 * 372 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 372 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_373 : ∃ a b : ℕ, (6 * 373 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 373 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_374 : ∃ a b : ℕ, (6 * 374 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 374 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_375 : ∃ a b : ℕ, (6 * 375 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 375 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_376 : ∃ a b : ℕ, (6 * 376 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 376 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_377 : ∃ a b : ℕ, (6 * 377 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 377 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_378 : ∃ a b : ℕ, (6 * 378 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 378 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_379 : ∃ a b : ℕ, (6 * 379 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 379 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_380 : ∃ a b : ℕ, (6 * 380 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 380 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_381 : ∃ a b : ℕ, (6 * 381 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 381 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_382 : ∃ a b : ℕ, (6 * 382 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 382 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_383 : ∃ a b : ℕ, (6 * 383 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 383 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_384 : ∃ a b : ℕ, (6 * 384 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 384 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_385 : ∃ a b : ℕ, (6 * 385 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 385 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_386 : ∃ a b : ℕ, (6 * 386 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 386 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_387 : ∃ a b : ℕ, (6 * 387 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 387 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_388 : ∃ a b : ℕ, (6 * 388 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 388 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_389 : ∃ a b : ℕ, (6 * 389 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 389 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_390 : ∃ a b : ℕ, (6 * 390 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 390 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_391 : ∃ a b : ℕ, (6 * 391 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 391 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_392 : ∃ a b : ℕ, (6 * 392 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 392 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_393 : ∃ a b : ℕ, (6 * 393 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 393 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_394 : ∃ a b : ℕ, (6 * 394 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 394 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_395 : ∃ a b : ℕ, (6 * 395 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 395 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_396 : ∃ a b : ℕ, (6 * 396 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 396 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_397 : ∃ a b : ℕ, (6 * 397 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 397 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_398 : ∃ a b : ℕ, (6 * 398 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 398 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_399 : ∃ a b : ℕ, (6 * 399 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 399 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_400 : ∃ a b : ℕ, (6 * 400 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 400 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_401 : ∃ a b : ℕ, (6 * 401 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 401 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_402 : ∃ a b : ℕ, (6 * 402 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 402 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_403 : ∃ a b : ℕ, (6 * 403 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 403 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_404 : ∃ a b : ℕ, (6 * 404 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 404 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_405 : ∃ a b : ℕ, (6 * 405 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 405 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_406 : ∃ a b : ℕ, (6 * 406 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 406 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_407 : ∃ a b : ℕ, (6 * 407 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 407 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_408 : ∃ a b : ℕ, (6 * 408 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 408 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_409 : ∃ a b : ℕ, (6 * 409 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 409 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_410 : ∃ a b : ℕ, (6 * 410 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 410 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_411 : ∃ a b : ℕ, (6 * 411 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 411 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_412 : ∃ a b : ℕ, (6 * 412 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 412 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_413 : ∃ a b : ℕ, (6 * 413 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 413 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_414 : ∃ a b : ℕ, (6 * 414 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 414 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_415 : ∃ a b : ℕ, (6 * 415 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 415 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_416 : ∃ a b : ℕ, (6 * 416 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 416 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_417 : ∃ a b : ℕ, (6 * 417 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 417 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_418 : ∃ a b : ℕ, (6 * 418 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 418 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_419 : ∃ a b : ℕ, (6 * 419 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 419 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_420 : ∃ a b : ℕ, (6 * 420 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 420 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_421 : ∃ a b : ℕ, (6 * 421 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 421 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_422 : ∃ a b : ℕ, (6 * 422 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 422 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_423 : ∃ a b : ℕ, (6 * 423 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 423 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_424 : ∃ a b : ℕ, (6 * 424 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 424 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_425 : ∃ a b : ℕ, (6 * 425 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 425 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_426 : ∃ a b : ℕ, (6 * 426 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 426 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_427 : ∃ a b : ℕ, (6 * 427 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 427 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_428 : ∃ a b : ℕ, (6 * 428 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 428 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_429 : ∃ a b : ℕ, (6 * 429 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 429 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_430 : ∃ a b : ℕ, (6 * 430 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 430 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_431 : ∃ a b : ℕ, (6 * 431 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 431 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_432 : ∃ a b : ℕ, (6 * 432 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 432 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_433 : ∃ a b : ℕ, (6 * 433 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 433 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_434 : ∃ a b : ℕ, (6 * 434 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 434 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_435 : ∃ a b : ℕ, (6 * 435 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 435 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, Or.inr (by norm_num)⟩
private theorem exists_436 : ∃ a b : ℕ, (6 * 436 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 436 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_437 : ∃ a b : ℕ, (6 * 437 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 437 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_438 : ∃ a b : ℕ, (6 * 438 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 438 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_439 : ∃ a b : ℕ, (6 * 439 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 439 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_440 : ∃ a b : ℕ, (6 * 440 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 440 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_441 : ∃ a b : ℕ, (6 * 441 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 441 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_442 : ∃ a b : ℕ, (6 * 442 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 442 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_443 : ∃ a b : ℕ, (6 * 443 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 443 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_444 : ∃ a b : ℕ, (6 * 444 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 444 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_445 : ∃ a b : ℕ, (6 * 445 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 445 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_446 : ∃ a b : ℕ, (6 * 446 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 446 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_447 : ∃ a b : ℕ, (6 * 447 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 447 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_448 : ∃ a b : ℕ, (6 * 448 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 448 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_449 : ∃ a b : ℕ, (6 * 449 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 449 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_450 : ∃ a b : ℕ, (6 * 450 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 450 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_451 : ∃ a b : ℕ, (6 * 451 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 451 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_452 : ∃ a b : ℕ, (6 * 452 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 452 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_453 : ∃ a b : ℕ, (6 * 453 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 453 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_454 : ∃ a b : ℕ, (6 * 454 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 454 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_455 : ∃ a b : ℕ, (6 * 455 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 455 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_456 : ∃ a b : ℕ, (6 * 456 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 456 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_457 : ∃ a b : ℕ, (6 * 457 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 457 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_458 : ∃ a b : ℕ, (6 * 458 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 458 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_459 : ∃ a b : ℕ, (6 * 459 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 459 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_460 : ∃ a b : ℕ, (6 * 460 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 460 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_461 : ∃ a b : ℕ, (6 * 461 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 461 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_462 : ∃ a b : ℕ, (6 * 462 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 462 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_463 : ∃ a b : ℕ, (6 * 463 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 463 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_464 : ∃ a b : ℕ, (6 * 464 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 464 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_465 : ∃ a b : ℕ, (6 * 465 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 465 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_466 : ∃ a b : ℕ, (6 * 466 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 466 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_467 : ∃ a b : ℕ, (6 * 467 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 467 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_468 : ∃ a b : ℕ, (6 * 468 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 468 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_469 : ∃ a b : ℕ, (6 * 469 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 469 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_470 : ∃ a b : ℕ, (6 * 470 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 470 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_471 : ∃ a b : ℕ, (6 * 471 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 471 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_472 : ∃ a b : ℕ, (6 * 472 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 472 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_473 : ∃ a b : ℕ, (6 * 473 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 473 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_474 : ∃ a b : ℕ, (6 * 474 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 474 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_475 : ∃ a b : ℕ, (6 * 475 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 475 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_476 : ∃ a b : ℕ, (6 * 476 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 476 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_477 : ∃ a b : ℕ, (6 * 477 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 477 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_478 : ∃ a b : ℕ, (6 * 478 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 478 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_479 : ∃ a b : ℕ, (6 * 479 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 479 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_480 : ∃ a b : ℕ, (6 * 480 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 480 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_481 : ∃ a b : ℕ, (6 * 481 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 481 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_482 : ∃ a b : ℕ, (6 * 482 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 482 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_483 : ∃ a b : ℕ, (6 * 483 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 483 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_484 : ∃ a b : ℕ, (6 * 484 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 484 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_485 : ∃ a b : ℕ, (6 * 485 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 485 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_486 : ∃ a b : ℕ, (6 * 486 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 486 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_487 : ∃ a b : ℕ, (6 * 487 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 487 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_488 : ∃ a b : ℕ, (6 * 488 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 488 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_489 : ∃ a b : ℕ, (6 * 489 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 489 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_490 : ∃ a b : ℕ, (6 * 490 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 490 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_491 : ∃ a b : ℕ, (6 * 491 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 491 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_492 : ∃ a b : ℕ, (6 * 492 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 492 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_493 : ∃ a b : ℕ, (6 * 493 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 493 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_494 : ∃ a b : ℕ, (6 * 494 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 494 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_495 : ∃ a b : ℕ, (6 * 495 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 495 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_496 : ∃ a b : ℕ, (6 * 496 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 496 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_497 : ∃ a b : ℕ, (6 * 497 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 497 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_498 : ∃ a b : ℕ, (6 * 498 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 498 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_499 : ∃ a b : ℕ, (6 * 499 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 499 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_500 : ∃ a b : ℕ, (6 * 500 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 500 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩

private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450
private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500

private theorem of_range (n : ℕ) (hlo : 351 ≤ n) (hN : n ≤ 500) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n hlo (Nat.lt_succ_iff.mp h376)
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401)
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426)
  rcases Nat.lt_or_ge n 451 with h451 | h451
  · exact block_426_450 n h426 (Nat.lt_succ_iff.mp h451)
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n h451 (Nat.lt_succ_iff.mp h476)
  exact block_476_500 n h476 hN

def H1 : Prop := ∀ n : ℕ, 350 < n → n ≤ 500 → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 500 < n → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 351 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 500
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1_H2_R1
