import OMAReductions.R_oeis_a291191_R2_H4_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a291191.R2.H4.R1.H2.R1 at n = 460 (cases in [311, 460]). -/

namespace OMA.R_oeis_a291191_R2_H4_R1_H2_R1_H2_R1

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

private theorem exists_311 (hd : ¬ 32 ∣ 311) : ∃ x y z w : ℕ, 311 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 9, 15, by norm_num, (lucas_prime 262151 13 [2, 5, 5, 7, 7, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_312 (hd : ¬ 32 ∣ 312) : ∃ x y z w : ℕ, 312 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 8, 10, 12, by norm_num, (lucas_prime 1055141 2 [2, 2, 5, 52757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_313 (hd : ¬ 32 ∣ 313) : ∃ x y z w : ℕ, 313 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 17, by norm_num, (by norm_num)⟩
private theorem exists_314 (hd : ¬ 32 ∣ 314) : ∃ x y z w : ℕ, 314 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 6, 7, 15, by norm_num, (by norm_num)⟩
private theorem exists_315 (hd : ¬ 32 ∣ 315) : ∃ x y z w : ℕ, 315 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 9, 15, by norm_num, (lucas_prime 262153 10 [2, 2, 2, 3, 3, 11, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_316 (hd : ¬ 32 ∣ 316) : ∃ x y z w : ℕ, 316 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 10, 14, by norm_num, (lucas_prime 1048661 3 [2, 2, 5, 52433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_317 (hd : ¬ 32 ∣ 317) : ∃ x y z w : ℕ, 317 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 14, 0, 11, by norm_num, (lucas_prime 4782971 2 [2, 5, 29, 16493] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_318 (hd : ¬ 32 ∣ 318) : ∃ x y z w : ℕ, 318 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 14, 11, by norm_num, (lucas_prime 268435459 2 [2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_319 (hd : ¬ 32 ∣ 319) : ∃ x y z w : ℕ, 319 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 5, 17, by norm_num, (by norm_num)⟩
private theorem exists_320 (hd : ¬ 32 ∣ 320) : ∃ x y z w : ℕ, 320 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_321 (hd : ¬ 32 ∣ 321) : ∃ x y z w : ℕ, 321 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 8, 16, by norm_num, (by norm_num)⟩
private theorem exists_322 (hd : ¬ 32 ∣ 322) : ∃ x y z w : ℕ, 322 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 14, 11, by norm_num, (lucas_prime 268435463 5 [2, 4057, 33083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_323 (hd : ¬ 32 ∣ 323) : ∃ x y z w : ℕ, 323 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 5, 17, by norm_num, (by norm_num)⟩
private theorem exists_324 (hd : ¬ 32 ∣ 324) : ∃ x y z w : ℕ, 324 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 18, by norm_num, (by norm_num)⟩
private theorem exists_325 (hd : ¬ 32 ∣ 325) : ∃ x y z w : ℕ, 325 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 18, by norm_num, (by norm_num)⟩
private theorem exists_326 (hd : ¬ 32 ∣ 326) : ∃ x y z w : ℕ, 326 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 18, by norm_num, (by norm_num)⟩
private theorem exists_327 (hd : ¬ 32 ∣ 327) : ∃ x y z w : ℕ, 327 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 3, 17, by norm_num, (by norm_num)⟩
private theorem exists_328 (hd : ¬ 32 ∣ 328) : ∃ x y z w : ℕ, 328 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 18, by norm_num, (by norm_num)⟩
private theorem exists_329 (hd : ¬ 32 ∣ 329) : ∃ x y z w : ℕ, 329 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 18, by norm_num, (by norm_num)⟩
private theorem exists_330 (hd : ¬ 32 ∣ 330) : ∃ x y z w : ℕ, 330 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 18, by norm_num, (by norm_num)⟩
private theorem exists_331 (hd : ¬ 32 ∣ 331) : ∃ x y z w : ℕ, 331 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 3, 9, 15, by norm_num, (lucas_prime 262187 2 [2, 337, 389] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_332 (hd : ¬ 32 ∣ 332) : ∃ x y z w : ℕ, 332 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 6, 2, 16, by norm_num, (by norm_num)⟩
private theorem exists_333 (hd : ¬ 32 ∣ 333) : ∃ x y z w : ℕ, 333 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 18, by norm_num, (by norm_num)⟩
private theorem exists_334 (hd : ¬ 32 ∣ 334) : ∃ x y z w : ℕ, 334 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 18, by norm_num, (by norm_num)⟩
private theorem exists_335 (hd : ¬ 32 ∣ 335) : ∃ x y z w : ℕ, 335 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 9, 15, by norm_num, (lucas_prime 262391 19 [2, 5, 19, 1381] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_336 (hd : ¬ 32 ∣ 336) : ∃ x y z w : ℕ, 336 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 18, by norm_num, (by norm_num)⟩
private theorem exists_337 (hd : ¬ 32 ∣ 337) : ∃ x y z w : ℕ, 337 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 3, 18, 0, by norm_num, (lucas_prime 68719476767 5 [2, 163, 883, 238727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_338 (hd : ¬ 32 ∣ 338) : ∃ x y z w : ℕ, 338 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 9, 16, by norm_num, (lucas_prime 262147 2 [2, 3, 43691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_339 (hd : ¬ 32 ∣ 339) : ∃ x y z w : ℕ, 339 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 7, 7, 15, by norm_num, (by norm_num)⟩
private theorem exists_340 (hd : ¬ 32 ∣ 340) : ∃ x y z w : ℕ, 340 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 18, by norm_num, (by norm_num)⟩
private theorem exists_341 (hd : ¬ 32 ∣ 341) : ∃ x y z w : ℕ, 341 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 14, 12, by norm_num, (lucas_prime 268435459 2 [2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_342 (hd : ¬ 32 ∣ 342) : ∃ x y z w : ℕ, 342 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 9, 16, by norm_num, (lucas_prime 262151 13 [2, 5, 5, 7, 7, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_343 (hd : ¬ 32 ∣ 343) : ∃ x y z w : ℕ, 343 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 17, 5, by norm_num, (lucas_prime 17179869431 7 [2, 5, 503, 3415481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_344 (hd : ¬ 32 ∣ 344) : ∃ x y z w : ℕ, 344 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 4, 6, 16, by norm_num, (by norm_num)⟩
private theorem exists_345 (hd : ¬ 32 ∣ 345) : ∃ x y z w : ℕ, 345 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 4, 18, by norm_num, (by norm_num)⟩
private theorem exists_346 (hd : ¬ 32 ∣ 346) : ∃ x y z w : ℕ, 346 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 15, 0, 11, by norm_num, (lucas_prime 14348909 2 [2, 2, 7, 31, 61, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_347 (hd : ¬ 32 ∣ 347) : ∃ x y z w : ℕ, 347 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 15, 11, by norm_num, (lucas_prime 1073741827 2 [2, 3, 59, 3033169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_348 (hd : ¬ 32 ∣ 348) : ∃ x y z w : ℕ, 348 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 18, by norm_num, (by norm_num)⟩
private theorem exists_349 (hd : ¬ 32 ∣ 349) : ∃ x y z w : ℕ, 349 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 16, 8, by norm_num, (lucas_prime 4294967543 5 [2, 103, 281, 74197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_350 (hd : ¬ 32 ∣ 350) : ∃ x y z w : ℕ, 350 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 9, 3, 16, by norm_num, (by norm_num)⟩
private theorem exists_351 (hd : ¬ 32 ∣ 351) : ∃ x y z w : ℕ, 351 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 15, 11, by norm_num, (lucas_prime 1073741831 13 [2, 5, 7, 1901, 8069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_352 (hd : ¬ 32 ∣ 352) : ∃ x y z w : ℕ, 352 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_353 (hd : ¬ 32 ∣ 353) : ∃ x y z w : ℕ, 353 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 8, 0, 17, by norm_num, (by norm_num)⟩
private theorem exists_354 (hd : ¬ 32 ∣ 354) : ∃ x y z w : ℕ, 354 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 8, 17, by norm_num, (by norm_num)⟩
private theorem exists_355 (hd : ¬ 32 ∣ 355) : ∃ x y z w : ℕ, 355 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 15, 11, by norm_num, (lucas_prime 1073741833 5 [2, 2, 2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_356 (hd : ¬ 32 ∣ 356) : ∃ x y z w : ℕ, 356 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 10, 0, 16, by norm_num, (by norm_num)⟩
private theorem exists_357 (hd : ¬ 32 ∣ 357) : ∃ x y z w : ℕ, 357 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 2, 18, by norm_num, (by norm_num)⟩
private theorem exists_358 (hd : ¬ 32 ∣ 358) : ∃ x y z w : ℕ, 358 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 8, 17, by norm_num, (by norm_num)⟩
private theorem exists_359 (hd : ¬ 32 ∣ 359) : ∃ x y z w : ℕ, 359 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 9, 11, 11, by norm_num, (lucas_prime 4214051 2 [2, 5, 5, 271, 311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_360 (hd : ¬ 32 ∣ 360) : ∃ x y z w : ℕ, 360 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 12, 4, 14, by norm_num, (lucas_prime 531701 2 [2, 2, 5, 5, 13, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_361 (hd : ¬ 32 ∣ 361) : ∃ x y z w : ℕ, 361 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 19, by norm_num, (by norm_num)⟩
private theorem exists_362 (hd : ¬ 32 ∣ 362) : ∃ x y z w : ℕ, 362 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 19, by norm_num, (by norm_num)⟩
private theorem exists_363 (hd : ¬ 32 ∣ 363) : ∃ x y z w : ℕ, 363 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 19, by norm_num, (by norm_num)⟩
private theorem exists_364 (hd : ¬ 32 ∣ 364) : ∃ x y z w : ℕ, 364 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 10, 16, by norm_num, (lucas_prime 1048589 2 [2, 2, 262147] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_365 (hd : ¬ 32 ∣ 365) : ∃ x y z w : ℕ, 365 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 19, by norm_num, (by norm_num)⟩
private theorem exists_366 (hd : ¬ 32 ∣ 366) : ∃ x y z w : ℕ, 366 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 19, by norm_num, (by norm_num)⟩
private theorem exists_367 (hd : ¬ 32 ∣ 367) : ∃ x y z w : ℕ, 367 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 19, by norm_num, (by norm_num)⟩
private theorem exists_368 (hd : ¬ 32 ∣ 368) : ∃ x y z w : ℕ, 368 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 2, 2, 18, by norm_num, (by norm_num)⟩
private theorem exists_369 (hd : ¬ 32 ∣ 369) : ∃ x y z w : ℕ, 369 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 15, 0, 12, by norm_num, (lucas_prime 14348909 2 [2, 2, 7, 31, 61, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_370 (hd : ¬ 32 ∣ 370) : ∃ x y z w : ℕ, 370 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 19, by norm_num, (by norm_num)⟩
private theorem exists_371 (hd : ¬ 32 ∣ 371) : ∃ x y z w : ℕ, 371 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 19, by norm_num, (by norm_num)⟩
private theorem exists_372 (hd : ¬ 32 ∣ 372) : ∃ x y z w : ℕ, 372 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 4, 4, 18, by norm_num, (by norm_num)⟩
private theorem exists_373 (hd : ¬ 32 ∣ 373) : ∃ x y z w : ℕ, 373 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 19, by norm_num, (by norm_num)⟩
private theorem exists_374 (hd : ¬ 32 ∣ 374) : ∃ x y z w : ℕ, 374 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 15, 12, by norm_num, (lucas_prime 1073741831 13 [2, 5, 7, 1901, 8069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_375 (hd : ¬ 32 ∣ 375) : ∃ x y z w : ℕ, 375 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 19, by norm_num, (by norm_num)⟩
private theorem exists_376 (hd : ¬ 32 ∣ 376) : ∃ x y z w : ℕ, 376 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 10, 16, by norm_num, (lucas_prime 1048661 3 [2, 2, 5, 52433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_377 (hd : ¬ 32 ∣ 377) : ∃ x y z w : ℕ, 377 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 19, by norm_num, (by norm_num)⟩
private theorem exists_378 (hd : ¬ 32 ∣ 378) : ∃ x y z w : ℕ, 378 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 19, 3, by norm_num, (lucas_prime 274877906957 2 [2, 2, 61, 523, 2154013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_379 (hd : ¬ 32 ∣ 379) : ∃ x y z w : ℕ, 379 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 3, 19, by norm_num, (by norm_num)⟩
private theorem exists_380 (hd : ¬ 32 ∣ 380) : ∃ x y z w : ℕ, 380 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 6, 12, 14, by norm_num, (lucas_prime 16777949 2 [2, 2, 11, 23, 59, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_381 (hd : ¬ 32 ∣ 381) : ∃ x y z w : ℕ, 381 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 7, 2, 18, by norm_num, (by norm_num)⟩
private theorem exists_382 (hd : ¬ 32 ∣ 382) : ∃ x y z w : ℕ, 382 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 4, 19, by norm_num, (by norm_num)⟩
private theorem exists_383 (hd : ¬ 32 ∣ 383) : ∃ x y z w : ℕ, 383 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 9, 3, 17, by norm_num, (by norm_num)⟩
private theorem exists_384 (hd : ¬ 32 ∣ 384) : ∃ x y z w : ℕ, 384 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_385 (hd : ¬ 32 ∣ 385) : ∃ x y z w : ℕ, 385 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 19, by norm_num, (by norm_num)⟩
private theorem exists_386 (hd : ¬ 32 ∣ 386) : ∃ x y z w : ℕ, 386 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 3, 18, 7, by norm_num, (lucas_prime 68719476767 5 [2, 163, 883, 238727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_387 (hd : ¬ 32 ∣ 387) : ∃ x y z w : ℕ, 387 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 1, 3, 19, by norm_num, (by norm_num)⟩
private theorem exists_388 (hd : ¬ 32 ∣ 388) : ∃ x y z w : ℕ, 388 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 8, 0, 18, by norm_num, (by norm_num)⟩
private theorem exists_389 (hd : ¬ 32 ∣ 389) : ∃ x y z w : ℕ, 389 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 10, 0, 17, by norm_num, (by norm_num)⟩
private theorem exists_390 (hd : ¬ 32 ∣ 390) : ∃ x y z w : ℕ, 390 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 3, 19, by norm_num, (by norm_num)⟩
private theorem exists_391 (hd : ¬ 32 ∣ 391) : ∃ x y z w : ℕ, 391 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 5, 19, by norm_num, (by norm_num)⟩
private theorem exists_392 (hd : ¬ 32 ∣ 392) : ∃ x y z w : ℕ, 392 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 14, 0, 14, by norm_num, (lucas_prime 4782971 2 [2, 5, 29, 16493] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_393 (hd : ¬ 32 ∣ 393) : ∃ x y z w : ℕ, 393 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 14, 14, by norm_num, (lucas_prime 268435459 2 [2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_394 (hd : ¬ 32 ∣ 394) : ∃ x y z w : ℕ, 394 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 15, 0, 13, by norm_num, (lucas_prime 14348909 2 [2, 2, 7, 31, 61, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_395 (hd : ¬ 32 ∣ 395) : ∃ x y z w : ℕ, 395 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 15, 13, by norm_num, (lucas_prime 1073741827 2 [2, 3, 59, 3033169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_396 (hd : ¬ 32 ∣ 396) : ∃ x y z w : ℕ, 396 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 8, 2, 18, by norm_num, (by norm_num)⟩
private theorem exists_397 (hd : ¬ 32 ∣ 397) : ∃ x y z w : ℕ, 397 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 14, 14, by norm_num, (lucas_prime 268435463 5 [2, 4057, 33083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_398 (hd : ¬ 32 ∣ 398) : ∃ x y z w : ℕ, 398 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 6, 19, by norm_num, (by norm_num)⟩
private theorem exists_399 (hd : ¬ 32 ∣ 399) : ∃ x y z w : ℕ, 399 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 15, 13, by norm_num, (lucas_prime 1073741831 13 [2, 5, 7, 1901, 8069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_400 (hd : ¬ 32 ∣ 400) : ∃ x y z w : ℕ, 400 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 20, by norm_num, (by norm_num)⟩
private theorem exists_401 (hd : ¬ 32 ∣ 401) : ∃ x y z w : ℕ, 401 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 20, by norm_num, (by norm_num)⟩
private theorem exists_402 (hd : ¬ 32 ∣ 402) : ∃ x y z w : ℕ, 402 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 20, by norm_num, (by norm_num)⟩
private theorem exists_403 (hd : ¬ 32 ∣ 403) : ∃ x y z w : ℕ, 403 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 15, 13, by norm_num, (lucas_prime 1073741833 5 [2, 2, 2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_404 (hd : ¬ 32 ∣ 404) : ∃ x y z w : ℕ, 404 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 20, by norm_num, (by norm_num)⟩
private theorem exists_405 (hd : ¬ 32 ∣ 405) : ∃ x y z w : ℕ, 405 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 20, by norm_num, (by norm_num)⟩
private theorem exists_406 (hd : ¬ 32 ∣ 406) : ∃ x y z w : ℕ, 406 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 9, 18, by norm_num, (lucas_prime 262147 2 [2, 3, 43691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_407 (hd : ¬ 32 ∣ 407) : ∃ x y z w : ℕ, 407 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 1, 3, 19, by norm_num, (by norm_num)⟩
private theorem exists_408 (hd : ¬ 32 ∣ 408) : ∃ x y z w : ℕ, 408 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 8, 14, 12, by norm_num, (lucas_prime 268442021 3 [2, 2, 5, 7, 11, 31, 5623] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_409 (hd : ¬ 32 ∣ 409) : ∃ x y z w : ℕ, 409 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 20, by norm_num, (by norm_num)⟩
private theorem exists_410 (hd : ¬ 32 ∣ 410) : ∃ x y z w : ℕ, 410 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 20, by norm_num, (by norm_num)⟩
private theorem exists_411 (hd : ¬ 32 ∣ 411) : ∃ x y z w : ℕ, 411 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 1, 15, 13, by norm_num, (lucas_prime 1073741843 2 [2, 643, 834947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_412 (hd : ¬ 32 ∣ 412) : ∃ x y z w : ℕ, 412 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 20, by norm_num, (by norm_num)⟩
private theorem exists_413 (hd : ¬ 32 ∣ 413) : ∃ x y z w : ℕ, 413 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 6, 7, 18, by norm_num, (by norm_num)⟩
private theorem exists_414 (hd : ¬ 32 ∣ 414) : ∃ x y z w : ℕ, 414 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 20, by norm_num, (by norm_num)⟩
private theorem exists_415 (hd : ¬ 32 ∣ 415) : ∃ x y z w : ℕ, 415 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 19, 7, by norm_num, (lucas_prime 274877906951 7 [2, 5, 5, 35573, 154543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_416 (hd : ¬ 32 ∣ 416) : ∃ x y z w : ℕ, 416 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_417 (hd : ¬ 32 ∣ 417) : ∃ x y z w : ℕ, 417 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 3, 2, 20, by norm_num, (by norm_num)⟩
private theorem exists_418 (hd : ¬ 32 ∣ 418) : ∃ x y z w : ℕ, 418 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 19, 7, by norm_num, (lucas_prime 274877906957 2 [2, 2, 61, 523, 2154013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_419 (hd : ¬ 32 ∣ 419) : ∃ x y z w : ℕ, 419 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 13, 3, 15, by norm_num, (lucas_prime 1594403 2 [2, 797201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_420 (hd : ¬ 32 ∣ 420) : ∃ x y z w : ℕ, 420 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 12, 4, 16, by norm_num, (lucas_prime 531701 2 [2, 2, 5, 5, 13, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_421 (hd : ¬ 32 ∣ 421) : ∃ x y z w : ℕ, 421 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 14, 0, 15, by norm_num, (lucas_prime 4782971 2 [2, 5, 29, 16493] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_422 (hd : ¬ 32 ∣ 422) : ∃ x y z w : ℕ, 422 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 14, 15, by norm_num, (lucas_prime 268435459 2 [2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_423 (hd : ¬ 32 ∣ 423) : ∃ x y z w : ℕ, 423 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 17, 7, 9, by norm_num, (lucas_prime 129156551 19 [2, 5, 5, 2583131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_424 (hd : ¬ 32 ∣ 424) : ∃ x y z w : ℕ, 424 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 10, 0, 18, by norm_num, (by norm_num)⟩
private theorem exists_425 (hd : ¬ 32 ∣ 425) : ∃ x y z w : ℕ, 425 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 8, 0, 19, by norm_num, (by norm_num)⟩
private theorem exists_426 (hd : ¬ 32 ∣ 426) : ∃ x y z w : ℕ, 426 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 8, 19, by norm_num, (by norm_num)⟩
private theorem exists_427 (hd : ¬ 32 ∣ 427) : ∃ x y z w : ℕ, 427 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 5, 5, 19, by norm_num, (by norm_num)⟩
private theorem exists_428 (hd : ¬ 32 ∣ 428) : ∃ x y z w : ℕ, 428 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 2, 8, 18, by norm_num, (by norm_num)⟩
private theorem exists_429 (hd : ¬ 32 ∣ 429) : ∃ x y z w : ℕ, 429 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 10, 18, by norm_num, (lucas_prime 1048583 5 [2, 29, 101, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_430 (hd : ¬ 32 ∣ 430) : ∃ x y z w : ℕ, 430 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 5, 20, by norm_num, (by norm_num)⟩
private theorem exists_431 (hd : ¬ 32 ∣ 431) : ∃ x y z w : ℕ, 431 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 1, 15, 13, by norm_num, (lucas_prime 1073741891 6 [2, 5, 13, 23, 359111] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_432 (hd : ¬ 32 ∣ 432) : ∃ x y z w : ℕ, 432 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 10, 18, by norm_num, (lucas_prime 1048589 2 [2, 2, 262147] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_433 (hd : ¬ 32 ∣ 433) : ∃ x y z w : ℕ, 433 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 19, 8, by norm_num, (lucas_prime 274877906957 2 [2, 2, 61, 523, 2154013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_434 (hd : ¬ 32 ∣ 434) : ∃ x y z w : ℕ, 434 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 9, 18, by norm_num, (lucas_prime 262391 19 [2, 5, 19, 1381] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_435 (hd : ¬ 32 ∣ 435) : ∃ x y z w : ℕ, 435 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 3, 7, 19, by norm_num, (by norm_num)⟩
private theorem exists_436 (hd : ¬ 32 ∣ 436) : ∃ x y z w : ℕ, 436 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 20, 4, 4, by norm_num, (lucas_prime 3486784661 3 [2, 2, 5, 17, 10255249] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_437 (hd : ¬ 32 ∣ 437) : ∃ x y z w : ℕ, 437 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 6, 20, by norm_num, (by norm_num)⟩
private theorem exists_438 (hd : ¬ 32 ∣ 438) : ∃ x y z w : ℕ, 438 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 3, 20, by norm_num, (by norm_num)⟩
private theorem exists_439 (hd : ¬ 32 ∣ 439) : ∃ x y z w : ℕ, 439 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 7, 19, by norm_num, (by norm_num)⟩
private theorem exists_440 (hd : ¬ 32 ∣ 440) : ∃ x y z w : ℕ, 440 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 6, 12, 16, by norm_num, (lucas_prime 16777949 2 [2, 2, 11, 23, 59, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_441 (hd : ¬ 32 ∣ 441) : ∃ x y z w : ℕ, 441 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 21, by norm_num, (by norm_num)⟩
private theorem exists_442 (hd : ¬ 32 ∣ 442) : ∃ x y z w : ℕ, 442 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 21, by norm_num, (by norm_num)⟩
private theorem exists_443 (hd : ¬ 32 ∣ 443) : ∃ x y z w : ℕ, 443 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 21, by norm_num, (by norm_num)⟩
private theorem exists_444 (hd : ¬ 32 ∣ 444) : ∃ x y z w : ℕ, 444 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 10, 18, by norm_num, (lucas_prime 1048661 3 [2, 2, 5, 52433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_445 (hd : ¬ 32 ∣ 445) : ∃ x y z w : ℕ, 445 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 21, by norm_num, (by norm_num)⟩
private theorem exists_446 (hd : ¬ 32 ∣ 446) : ∃ x y z w : ℕ, 446 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 21, by norm_num, (by norm_num)⟩
private theorem exists_447 (hd : ¬ 32 ∣ 447) : ∃ x y z w : ℕ, 447 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 21, by norm_num, (by norm_num)⟩
private theorem exists_448 (hd : ¬ 32 ∣ 448) : ∃ x y z w : ℕ, 448 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_449 (hd : ¬ 32 ∣ 449) : ∃ x y z w : ℕ, 449 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 3, 6, 20, by norm_num, (by norm_num)⟩
private theorem exists_450 (hd : ¬ 32 ∣ 450) : ∃ x y z w : ℕ, 450 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 21, by norm_num, (by norm_num)⟩
private theorem exists_451 (hd : ¬ 32 ∣ 451) : ∃ x y z w : ℕ, 451 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 21, by norm_num, (by norm_num)⟩
private theorem exists_452 (hd : ¬ 32 ∣ 452) : ∃ x y z w : ℕ, 452 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 14, 0, 16, by norm_num, (lucas_prime 4782971 2 [2, 5, 29, 16493] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_453 (hd : ¬ 32 ∣ 453) : ∃ x y z w : ℕ, 453 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 14, 16, by norm_num, (lucas_prime 268435459 2 [2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_454 (hd : ¬ 32 ∣ 454) : ∃ x y z w : ℕ, 454 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 16, 13, by norm_num, (lucas_prime 4294967543 5 [2, 103, 281, 74197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_455 (hd : ¬ 32 ∣ 455) : ∃ x y z w : ℕ, 455 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 21, by norm_num, (by norm_num)⟩
private theorem exists_456 (hd : ¬ 32 ∣ 456) : ∃ x y z w : ℕ, 456 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 8, 8, 18, by norm_num, (by norm_num)⟩
private theorem exists_457 (hd : ¬ 32 ∣ 457) : ∃ x y z w : ℕ, 457 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 21, by norm_num, (by norm_num)⟩
private theorem exists_458 (hd : ¬ 32 ∣ 458) : ∃ x y z w : ℕ, 458 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 3, 2, 21, by norm_num, (by norm_num)⟩
private theorem exists_459 (hd : ¬ 32 ∣ 459) : ∃ x y z w : ℕ, 459 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 3, 21, by norm_num, (by norm_num)⟩
private theorem exists_460 (hd : ¬ 32 ∣ 460) : ∃ x y z w : ℕ, 460 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 8, 14, 14, by norm_num, (lucas_prime 268442021 3 [2, 2, 5, 7, 11, 31, 5623] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩

private theorem block_311_335 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 335) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_311 h1
  · exact exists_312 h1
  · exact exists_313 h1
  · exact exists_314 h1
  · exact exists_315 h1
  · exact exists_316 h1
  · exact exists_317 h1
  · exact exists_318 h1
  · exact exists_319 h1
  · exact exists_320 h1
  · exact exists_321 h1
  · exact exists_322 h1
  · exact exists_323 h1
  · exact exists_324 h1
  · exact exists_325 h1
  · exact exists_326 h1
  · exact exists_327 h1
  · exact exists_328 h1
  · exact exists_329 h1
  · exact exists_330 h1
  · exact exists_331 h1
  · exact exists_332 h1
  · exact exists_333 h1
  · exact exists_334 h1
  · exact exists_335 h1
private theorem block_336_360 (n : ℕ) (hlo : 336 ≤ n) (hhi : n ≤ 360) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_336 h1
  · exact exists_337 h1
  · exact exists_338 h1
  · exact exists_339 h1
  · exact exists_340 h1
  · exact exists_341 h1
  · exact exists_342 h1
  · exact exists_343 h1
  · exact exists_344 h1
  · exact exists_345 h1
  · exact exists_346 h1
  · exact exists_347 h1
  · exact exists_348 h1
  · exact exists_349 h1
  · exact exists_350 h1
  · exact exists_351 h1
  · exact exists_352 h1
  · exact exists_353 h1
  · exact exists_354 h1
  · exact exists_355 h1
  · exact exists_356 h1
  · exact exists_357 h1
  · exact exists_358 h1
  · exact exists_359 h1
  · exact exists_360 h1
private theorem block_361_385 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 385) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_361 h1
  · exact exists_362 h1
  · exact exists_363 h1
  · exact exists_364 h1
  · exact exists_365 h1
  · exact exists_366 h1
  · exact exists_367 h1
  · exact exists_368 h1
  · exact exists_369 h1
  · exact exists_370 h1
  · exact exists_371 h1
  · exact exists_372 h1
  · exact exists_373 h1
  · exact exists_374 h1
  · exact exists_375 h1
  · exact exists_376 h1
  · exact exists_377 h1
  · exact exists_378 h1
  · exact exists_379 h1
  · exact exists_380 h1
  · exact exists_381 h1
  · exact exists_382 h1
  · exact exists_383 h1
  · exact exists_384 h1
  · exact exists_385 h1
private theorem block_386_410 (n : ℕ) (hlo : 386 ≤ n) (hhi : n ≤ 410) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_386 h1
  · exact exists_387 h1
  · exact exists_388 h1
  · exact exists_389 h1
  · exact exists_390 h1
  · exact exists_391 h1
  · exact exists_392 h1
  · exact exists_393 h1
  · exact exists_394 h1
  · exact exists_395 h1
  · exact exists_396 h1
  · exact exists_397 h1
  · exact exists_398 h1
  · exact exists_399 h1
  · exact exists_400 h1
  · exact exists_401 h1
  · exact exists_402 h1
  · exact exists_403 h1
  · exact exists_404 h1
  · exact exists_405 h1
  · exact exists_406 h1
  · exact exists_407 h1
  · exact exists_408 h1
  · exact exists_409 h1
  · exact exists_410 h1
private theorem block_411_435 (n : ℕ) (hlo : 411 ≤ n) (hhi : n ≤ 435) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_411 h1
  · exact exists_412 h1
  · exact exists_413 h1
  · exact exists_414 h1
  · exact exists_415 h1
  · exact exists_416 h1
  · exact exists_417 h1
  · exact exists_418 h1
  · exact exists_419 h1
  · exact exists_420 h1
  · exact exists_421 h1
  · exact exists_422 h1
  · exact exists_423 h1
  · exact exists_424 h1
  · exact exists_425 h1
  · exact exists_426 h1
  · exact exists_427 h1
  · exact exists_428 h1
  · exact exists_429 h1
  · exact exists_430 h1
  · exact exists_431 h1
  · exact exists_432 h1
  · exact exists_433 h1
  · exact exists_434 h1
  · exact exists_435 h1
private theorem block_436_460 (n : ℕ) (hlo : 436 ≤ n) (hhi : n ≤ 460) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_436 h1
  · exact exists_437 h1
  · exact exists_438 h1
  · exact exists_439 h1
  · exact exists_440 h1
  · exact exists_441 h1
  · exact exists_442 h1
  · exact exists_443 h1
  · exact exists_444 h1
  · exact exists_445 h1
  · exact exists_446 h1
  · exact exists_447 h1
  · exact exists_448 h1
  · exact exists_449 h1
  · exact exists_450 h1
  · exact exists_451 h1
  · exact exists_452 h1
  · exact exists_453 h1
  · exact exists_454 h1
  · exact exists_455 h1
  · exact exists_456 h1
  · exact exists_457 h1
  · exact exists_458 h1
  · exact exists_459 h1
  · exact exists_460 h1

private theorem of_range (n : ℕ) (hlo : 311 ≤ n) (hN : n ≤ 460) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  rcases Nat.lt_or_ge n 336 with h336 | h336
  · exact block_311_335 n hlo (Nat.lt_succ_iff.mp h336) h0 h1
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact block_336_360 n h336 (Nat.lt_succ_iff.mp h361) h0 h1
  rcases Nat.lt_or_ge n 386 with h386 | h386
  · exact block_361_385 n h361 (Nat.lt_succ_iff.mp h386) h0 h1
  rcases Nat.lt_or_ge n 411 with h411 | h411
  · exact block_386_410 n h386 (Nat.lt_succ_iff.mp h411) h0 h1
  rcases Nat.lt_or_ge n 436 with h436 | h436
  · exact block_411_435 n h411 (Nat.lt_succ_iff.mp h436) h0 h1
  exact block_436_460 n h436 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 310 < n → n ≤ 460 → 0 < n → ¬ 32 ∣ n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime

def H2 : Prop := ∀ n : ℕ, 460 < n → 0 < n → ¬ 32 ∣ n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 311 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a291191_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 460
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a291191_R2_H4_R1_H2_R1_H2_R1
