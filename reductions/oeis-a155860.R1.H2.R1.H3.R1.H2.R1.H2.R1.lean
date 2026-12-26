import OMAReductions.R_oeis_a155860_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H3.R1.H2.R1 at n = 500 (cases in [351, 500]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H3_R1_H2_R1_H2_R1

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

private theorem exists_351 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 351 + 5) : ∃ a b : ℕ, (6 * 351 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_352 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 352 + 5) : ∃ a b : ℕ, (6 * 352 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_353 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 353 + 5) : ∃ a b : ℕ, (6 * 353 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_354 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 354 + 5) : ∃ a b : ℕ, (6 * 354 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_355 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 355 + 5) : ∃ a b : ℕ, (6 * 355 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_356 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 356 + 5) : ∃ a b : ℕ, (6 * 356 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_357 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 357 + 5) : ∃ a b : ℕ, (6 * 357 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_358 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 358 + 5) : ∃ a b : ℕ, (6 * 358 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_359 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 359 + 5) : ∃ a b : ℕ, (6 * 359 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_360 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 360 + 5) : ∃ a b : ℕ, (6 * 360 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_361 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 361 + 5) : ∃ a b : ℕ, (6 * 361 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_362 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 362 + 5) : ∃ a b : ℕ, (6 * 362 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_363 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 363 + 5) : ∃ a b : ℕ, (6 * 363 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_364 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 364 + 5) : ∃ a b : ℕ, (6 * 364 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_365 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 365 + 5) : ∃ a b : ℕ, (6 * 365 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_366 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 366 + 5) : ∃ a b : ℕ, (6 * 366 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_367 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 367 + 5) : ∃ a b : ℕ, (6 * 367 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_368 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 368 + 5) : ∃ a b : ℕ, (6 * 368 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_369 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 369 + 5) : ∃ a b : ℕ, (6 * 369 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_370 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 370 + 5) : ∃ a b : ℕ, (6 * 370 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_371 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 371 + 5) : ∃ a b : ℕ, (6 * 371 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_372 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 372 + 5) : ∃ a b : ℕ, (6 * 372 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_373 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 373 + 5) : ∃ a b : ℕ, (6 * 373 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_374 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 374 + 5) : ∃ a b : ℕ, (6 * 374 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_375 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 375 + 5) : ∃ a b : ℕ, (6 * 375 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_376 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 376 + 5) : ∃ a b : ℕ, (6 * 376 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_377 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 377 + 5) : ∃ a b : ℕ, (6 * 377 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_378 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 378 + 5) : ∃ a b : ℕ, (6 * 378 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_379 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 379 + 5) : ∃ a b : ℕ, (6 * 379 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_380 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 380 + 5) : ∃ a b : ℕ, (6 * 380 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_381 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 381 + 5) : ∃ a b : ℕ, (6 * 381 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_382 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 382 + 5) : ∃ a b : ℕ, (6 * 382 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_383 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 383 + 5) : ∃ a b : ℕ, (6 * 383 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_384 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 384 + 5) : ∃ a b : ℕ, (6 * 384 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_385 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 385 + 5) : ∃ a b : ℕ, (6 * 385 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_386 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 386 + 5) : ∃ a b : ℕ, (6 * 386 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_387 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 387 + 5) : ∃ a b : ℕ, (6 * 387 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_388 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 388 + 5) : ∃ a b : ℕ, (6 * 388 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_389 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 389 + 5) : ∃ a b : ℕ, (6 * 389 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_390 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 390 + 5) : ∃ a b : ℕ, (6 * 390 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_391 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 391 + 5) : ∃ a b : ℕ, (6 * 391 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_392 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 392 + 5) : ∃ a b : ℕ, (6 * 392 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_393 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 393 + 5) : ∃ a b : ℕ, (6 * 393 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_394 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 394 + 5) : ∃ a b : ℕ, (6 * 394 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_395 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 395 + 5) : ∃ a b : ℕ, (6 * 395 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_396 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 396 + 5) : ∃ a b : ℕ, (6 * 396 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_397 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 397 + 5) : ∃ a b : ℕ, (6 * 397 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_398 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 398 + 5) : ∃ a b : ℕ, (6 * 398 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_399 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 399 + 5) : ∃ a b : ℕ, (6 * 399 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_400 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 400 + 5) : ∃ a b : ℕ, (6 * 400 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_401 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 401 + 5) : ∃ a b : ℕ, (6 * 401 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_402 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 402 + 5) : ∃ a b : ℕ, (6 * 402 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_403 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 403 + 5) : ∃ a b : ℕ, (6 * 403 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_404 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 404 + 5) : ∃ a b : ℕ, (6 * 404 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_405 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 405 + 5) : ∃ a b : ℕ, (6 * 405 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_406 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 406 + 5) : ∃ a b : ℕ, (6 * 406 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_407 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 407 + 5) : ∃ a b : ℕ, (6 * 407 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_408 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 408 + 5) : ∃ a b : ℕ, (6 * 408 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_409 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 409 + 5) : ∃ a b : ℕ, (6 * 409 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 8, (by norm_num)⟩
private theorem exists_410 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 410 + 5) : ∃ a b : ℕ, (6 * 410 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_411 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 411 + 5) : ∃ a b : ℕ, (6 * 411 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_412 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 412 + 5) : ∃ a b : ℕ, (6 * 412 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_413 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 413 + 5) : ∃ a b : ℕ, (6 * 413 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_414 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 414 + 5) : ∃ a b : ℕ, (6 * 414 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_415 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 415 + 5) : ∃ a b : ℕ, (6 * 415 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_416 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 416 + 5) : ∃ a b : ℕ, (6 * 416 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_417 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 417 + 5) : ∃ a b : ℕ, (6 * 417 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_418 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 418 + 5) : ∃ a b : ℕ, (6 * 418 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_419 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 419 + 5) : ∃ a b : ℕ, (6 * 419 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_420 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 420 + 5) : ∃ a b : ℕ, (6 * 420 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_421 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 421 + 5) : ∃ a b : ℕ, (6 * 421 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_422 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 422 + 5) : ∃ a b : ℕ, (6 * 422 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_423 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 423 + 5) : ∃ a b : ℕ, (6 * 423 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_424 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 424 + 5) : ∃ a b : ℕ, (6 * 424 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_425 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 425 + 5) : ∃ a b : ℕ, (6 * 425 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_426 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 426 + 5) : ∃ a b : ℕ, (6 * 426 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_427 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 427 + 5) : ∃ a b : ℕ, (6 * 427 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_428 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 428 + 5) : ∃ a b : ℕ, (6 * 428 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_429 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 429 + 5) : ∃ a b : ℕ, (6 * 429 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_430 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 430 + 5) : ∃ a b : ℕ, (6 * 430 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_431 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 431 + 5) : ∃ a b : ℕ, (6 * 431 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_432 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 432 + 5) : ∃ a b : ℕ, (6 * 432 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨1, 2, (by norm_num)⟩
private theorem exists_433 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 433 + 5) : ∃ a b : ℕ, (6 * 433 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_434 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 434 + 5) : ∃ a b : ℕ, (6 * 434 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_435 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 435 + 5) : ∃ a b : ℕ, (6 * 435 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨1, 0, (by norm_num)⟩
private theorem exists_436 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 436 + 5) : ∃ a b : ℕ, (6 * 436 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_437 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 437 + 5) : ∃ a b : ℕ, (6 * 437 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_438 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 438 + 5) : ∃ a b : ℕ, (6 * 438 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_439 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 439 + 5) : ∃ a b : ℕ, (6 * 439 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_440 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 440 + 5) : ∃ a b : ℕ, (6 * 440 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_441 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 441 + 5) : ∃ a b : ℕ, (6 * 441 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_442 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 442 + 5) : ∃ a b : ℕ, (6 * 442 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_443 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 443 + 5) : ∃ a b : ℕ, (6 * 443 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_444 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 444 + 5) : ∃ a b : ℕ, (6 * 444 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_445 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 445 + 5) : ∃ a b : ℕ, (6 * 445 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_446 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 446 + 5) : ∃ a b : ℕ, (6 * 446 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_447 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 447 + 5) : ∃ a b : ℕ, (6 * 447 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_448 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 448 + 5) : ∃ a b : ℕ, (6 * 448 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_449 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 449 + 5) : ∃ a b : ℕ, (6 * 449 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_450 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 450 + 5) : ∃ a b : ℕ, (6 * 450 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_451 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 451 + 5) : ∃ a b : ℕ, (6 * 451 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_452 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 452 + 5) : ∃ a b : ℕ, (6 * 452 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_453 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 453 + 5) : ∃ a b : ℕ, (6 * 453 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_454 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 454 + 5) : ∃ a b : ℕ, (6 * 454 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_455 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 455 + 5) : ∃ a b : ℕ, (6 * 455 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_456 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 456 + 5) : ∃ a b : ℕ, (6 * 456 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_457 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 457 + 5) : ∃ a b : ℕ, (6 * 457 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_458 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 458 + 5) : ∃ a b : ℕ, (6 * 458 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_459 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 459 + 5) : ∃ a b : ℕ, (6 * 459 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_460 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 460 + 5) : ∃ a b : ℕ, (6 * 460 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_461 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 461 + 5) : ∃ a b : ℕ, (6 * 461 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_462 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 462 + 5) : ∃ a b : ℕ, (6 * 462 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_463 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 463 + 5) : ∃ a b : ℕ, (6 * 463 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_464 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 464 + 5) : ∃ a b : ℕ, (6 * 464 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_465 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 465 + 5) : ∃ a b : ℕ, (6 * 465 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_466 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 466 + 5) : ∃ a b : ℕ, (6 * 466 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_467 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 467 + 5) : ∃ a b : ℕ, (6 * 467 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_468 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 468 + 5) : ∃ a b : ℕ, (6 * 468 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_469 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 469 + 5) : ∃ a b : ℕ, (6 * 469 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_470 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 470 + 5) : ∃ a b : ℕ, (6 * 470 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_471 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 471 + 5) : ∃ a b : ℕ, (6 * 471 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_472 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 472 + 5) : ∃ a b : ℕ, (6 * 472 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 8, (by norm_num)⟩
private theorem exists_473 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 473 + 5) : ∃ a b : ℕ, (6 * 473 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_474 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 474 + 5) : ∃ a b : ℕ, (6 * 474 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_475 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 475 + 5) : ∃ a b : ℕ, (6 * 475 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_476 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 476 + 5) : ∃ a b : ℕ, (6 * 476 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_477 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 477 + 5) : ∃ a b : ℕ, (6 * 477 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_478 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 478 + 5) : ∃ a b : ℕ, (6 * 478 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_479 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 479 + 5) : ∃ a b : ℕ, (6 * 479 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_480 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 480 + 5) : ∃ a b : ℕ, (6 * 480 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_481 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 481 + 5) : ∃ a b : ℕ, (6 * 481 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_482 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 482 + 5) : ∃ a b : ℕ, (6 * 482 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_483 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 483 + 5) : ∃ a b : ℕ, (6 * 483 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_484 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 484 + 5) : ∃ a b : ℕ, (6 * 484 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_485 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 485 + 5) : ∃ a b : ℕ, (6 * 485 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_486 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 486 + 5) : ∃ a b : ℕ, (6 * 486 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 8, (by norm_num)⟩
private theorem exists_487 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 487 + 5) : ∃ a b : ℕ, (6 * 487 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_488 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 488 + 5) : ∃ a b : ℕ, (6 * 488 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_489 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 489 + 5) : ∃ a b : ℕ, (6 * 489 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_490 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 490 + 5) : ∃ a b : ℕ, (6 * 490 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_491 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 491 + 5) : ∃ a b : ℕ, (6 * 491 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_492 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 492 + 5) : ∃ a b : ℕ, (6 * 492 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_493 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 493 + 5) : ∃ a b : ℕ, (6 * 493 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_494 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 494 + 5) : ∃ a b : ℕ, (6 * 494 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_495 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 495 + 5) : ∃ a b : ℕ, (6 * 495 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 7, (by norm_num)⟩
private theorem exists_496 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 496 + 5) : ∃ a b : ℕ, (6 * 496 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_497 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 497 + 5) : ∃ a b : ℕ, (6 * 497 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_498 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 498 + 5) : ∃ a b : ℕ, (6 * 498 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_499 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 499 + 5) : ∃ a b : ℕ, (6 * 499 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_500 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 500 + 5) : ∃ a b : ℕ, (6 * 500 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩

private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_351 h0
  · exact exists_352 h0
  · exact exists_353 h0
  · exact exists_354 h0
  · exact exists_355 h0
  · exact exists_356 h0
  · exact exists_357 h0
  · exact exists_358 h0
  · exact exists_359 h0
  · exact exists_360 h0
  · exact exists_361 h0
  · exact exists_362 h0
  · exact exists_363 h0
  · exact exists_364 h0
  · exact exists_365 h0
  · exact exists_366 h0
  · exact exists_367 h0
  · exact exists_368 h0
  · exact exists_369 h0
  · exact exists_370 h0
  · exact exists_371 h0
  · exact exists_372 h0
  · exact exists_373 h0
  · exact exists_374 h0
  · exact exists_375 h0
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_376 h0
  · exact exists_377 h0
  · exact exists_378 h0
  · exact exists_379 h0
  · exact exists_380 h0
  · exact exists_381 h0
  · exact exists_382 h0
  · exact exists_383 h0
  · exact exists_384 h0
  · exact exists_385 h0
  · exact exists_386 h0
  · exact exists_387 h0
  · exact exists_388 h0
  · exact exists_389 h0
  · exact exists_390 h0
  · exact exists_391 h0
  · exact exists_392 h0
  · exact exists_393 h0
  · exact exists_394 h0
  · exact exists_395 h0
  · exact exists_396 h0
  · exact exists_397 h0
  · exact exists_398 h0
  · exact exists_399 h0
  · exact exists_400 h0
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_401 h0
  · exact exists_402 h0
  · exact exists_403 h0
  · exact exists_404 h0
  · exact exists_405 h0
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
  · exact exists_413 h0
  · exact exists_414 h0
  · exact exists_415 h0
  · exact exists_416 h0
  · exact exists_417 h0
  · exact exists_418 h0
  · exact exists_419 h0
  · exact exists_420 h0
  · exact exists_421 h0
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_426 h0
  · exact exists_427 h0
  · exact exists_428 h0
  · exact exists_429 h0
  · exact exists_430 h0
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
  · exact exists_438 h0
  · exact exists_439 h0
  · exact exists_440 h0
  · exact exists_441 h0
  · exact exists_442 h0
  · exact exists_443 h0
  · exact exists_444 h0
  · exact exists_445 h0
  · exact exists_446 h0
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0
private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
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
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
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

private theorem of_range (n : ℕ) (hlo : 351 ≤ n) (hN : n ≤ 500) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n hlo (Nat.lt_succ_iff.mp h376) h0
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0
  rcases Nat.lt_or_ge n 451 with h451 | h451
  · exact block_426_450 n h426 (Nat.lt_succ_iff.mp h451) h0
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n h451 (Nat.lt_succ_iff.mp h476) h0
  exact block_476_500 n h476 hN h0

def H1 : Prop := ∀ n : ℕ, 350 < n → n ≤ 500 → (¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) → ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 500 < n → (¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) → ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 351 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 500
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a155860_R1_H2_R1_H3_R1_H2_R1_H2_R1
