import OMAReductions.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a242441.R1.H2.R1.H2.R1.H2.R1 at n = 2448 (cases in [2299, 2448]). -/

namespace OMA.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_2299 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2299 ∧ p.Prime ∧ p < 2299 ∧ k ^ 2 * p ≡ 1 [MOD 2299] :=
  ⟨8, 467, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2300 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2300 ∧ p.Prime ∧ p < 2300 ∧ k ^ 2 * p ≡ 1 [MOD 2300] :=
  ⟨3, 1789, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2301 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2301 ∧ p.Prime ∧ p < 2301 ∧ k ^ 2 * p ≡ 1 [MOD 2301] :=
  ⟨22, 2011, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2302 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2302 ∧ p.Prime ∧ p < 2302 ∧ k ^ 2 * p ≡ 1 [MOD 2302] :=
  ⟨3, 1279, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2303 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2303 ∧ p.Prime ∧ p < 2303 ∧ k ^ 2 * p ≡ 1 [MOD 2303] :=
  ⟨11, 571, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2304 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2304 ∧ p.Prime ∧ p < 2304 ∧ k ^ 2 * p ≡ 1 [MOD 2304] :=
  ⟨11, 457, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2305 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2305 ∧ p.Prime ∧ p < 2305 ∧ k ^ 2 * p ≡ 1 [MOD 2305] :=
  ⟨4, 2161, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2306 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2306 ∧ p.Prime ∧ p < 2306 ∧ k ^ 2 * p ≡ 1 [MOD 2306] :=
  ⟨15, 41, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2307 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2307 ∧ p.Prime ∧ p < 2307 ∧ k ^ 2 * p ≡ 1 [MOD 2307] :=
  ⟨2, 577, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2308 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2308 ∧ p.Prime ∧ p < 2308 ∧ k ^ 2 * p ≡ 1 [MOD 2308] :=
  ⟨5, 277, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2309 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2309 ∧ p.Prime ∧ p < 2309 ∧ k ^ 2 * p ≡ 1 [MOD 2309] :=
  ⟨4, 433, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2310 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2310 ∧ p.Prime ∧ p < 2310 ∧ k ^ 2 * p ≡ 1 [MOD 2310] :=
  ⟨13, 2269, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2311 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2311 ∧ p.Prime ∧ p < 2311 ∧ k ^ 2 * p ≡ 1 [MOD 2311] :=
  ⟨7, 283, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2312 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2312 ∧ p.Prime ∧ p < 2312 ∧ k ^ 2 * p ≡ 1 [MOD 2312] :=
  ⟨3, 257, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2313 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2313 ∧ p.Prime ∧ p < 2313 ∧ k ^ 2 * p ≡ 1 [MOD 2313] :=
  ⟨34, 2311, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2314 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2314 ∧ p.Prime ∧ p < 2314 ∧ k ^ 2 * p ≡ 1 [MOD 2314] :=
  ⟨5, 1481, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2315 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2315 ∧ p.Prime ∧ p < 2315 ∧ k ^ 2 * p ≡ 1 [MOD 2315] :=
  ⟨8, 1049, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2316 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2316 ∧ p.Prime ∧ p < 2316 ∧ k ^ 2 * p ≡ 1 [MOD 2316] :=
  ⟨5, 1297, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2317 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2317 ∧ p.Prime ∧ p < 2317 ∧ k ^ 2 * p ≡ 1 [MOD 2317] :=
  ⟨5, 2039, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2318 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2318 ∧ p.Prime ∧ p < 2318 ∧ k ^ 2 * p ≡ 1 [MOD 2318] :=
  ⟨5, 1669, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2319 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2319 ∧ p.Prime ∧ p < 2319 ∧ k ^ 2 * p ≡ 1 [MOD 2319] :=
  ⟨10, 487, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2320 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2320 ∧ p.Prime ∧ p < 2320 ∧ k ^ 2 * p ≡ 1 [MOD 2320] :=
  ⟨3, 1289, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2321 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2321 ∧ p.Prime ∧ p < 2321 ∧ k ^ 2 * p ≡ 1 [MOD 2321] :=
  ⟨2, 1741, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2322 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2322 ∧ p.Prime ∧ p < 2322 ∧ k ^ 2 * p ≡ 1 [MOD 2322] :=
  ⟨5, 1579, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2323 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2323 ∧ p.Prime ∧ p < 2323 ∧ k ^ 2 * p ≡ 1 [MOD 2323] :=
  ⟨6, 1097, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2324 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2324 ∧ p.Prime ∧ p < 2324 ∧ k ^ 2 * p ≡ 1 [MOD 2324] :=
  ⟨3, 1033, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2325 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2325 ∧ p.Prime ∧ p < 2325 ∧ k ^ 2 * p ≡ 1 [MOD 2325] :=
  ⟨8, 109, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2326 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2326 ∧ p.Prime ∧ p < 2326 ∧ k ^ 2 * p ≡ 1 [MOD 2326] :=
  ⟨11, 2153, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2327 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2327 ∧ p.Prime ∧ p < 2327 ∧ k ^ 2 * p ≡ 1 [MOD 2327] :=
  ⟨5, 1117, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2328 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2328 ∧ p.Prime ∧ p < 2328 ∧ k ^ 2 * p ≡ 1 [MOD 2328] :=
  ⟨13, 1777, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2329 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2329 ∧ p.Prime ∧ p < 2329 ∧ k ^ 2 * p ≡ 1 [MOD 2329] :=
  ⟨2, 1747, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2330 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2330 ∧ p.Prime ∧ p < 2330 ∧ k ^ 2 * p ≡ 1 [MOD 2330] :=
  ⟨11, 751, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2331 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2331 ∧ p.Prime ∧ p < 2331 ∧ k ^ 2 * p ≡ 1 [MOD 2331] :=
  ⟨5, 373, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2332 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2332 ∧ p.Prime ∧ p < 2332 ∧ k ^ 2 * p ≡ 1 [MOD 2332] :=
  ⟨5, 653, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2333 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2333 ∧ p.Prime ∧ p < 2333 ∧ k ^ 2 * p ≡ 1 [MOD 2333] :=
  ⟨8, 401, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2334 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2334 ∧ p.Prime ∧ p < 2334 ∧ k ^ 2 * p ≡ 1 [MOD 2334] :=
  ⟨7, 1429, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2335 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2335 ∧ p.Prime ∧ p < 2335 ∧ k ^ 2 * p ≡ 1 [MOD 2335] :=
  ⟨11, 1621, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2336 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2336 ∧ p.Prime ∧ p < 2336 ∧ k ^ 2 * p ≡ 1 [MOD 2336] :=
  ⟨13, 857, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2337 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2337 ∧ p.Prime ∧ p < 2337 ∧ k ^ 2 * p ≡ 1 [MOD 2337] :=
  ⟨2, 1753, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2338 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2338 ∧ p.Prime ∧ p < 2338 ∧ k ^ 2 * p ≡ 1 [MOD 2338] :=
  ⟨11, 599, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2339 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2339 ∧ p.Prime ∧ p < 2339 ∧ k ^ 2 * p ≡ 1 [MOD 2339] :=
  ⟨12, 601, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2340 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2340 ∧ p.Prime ∧ p < 2340 ∧ k ^ 2 * p ≡ 1 [MOD 2340] :=
  ⟨17, 2089, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2341 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2341 ∧ p.Prime ∧ p < 2341 ∧ k ^ 2 * p ≡ 1 [MOD 2341] :=
  ⟨3, 2081, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2342 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2342 ∧ p.Prime ∧ p < 2342 ∧ k ^ 2 * p ≡ 1 [MOD 2342] :=
  ⟨7, 239, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2343 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2343 ∧ p.Prime ∧ p < 2343 ∧ k ^ 2 * p ≡ 1 [MOD 2343] :=
  ⟨10, 2179, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2344 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2344 ∧ p.Prime ∧ p < 2344 ∧ k ^ 2 * p ≡ 1 [MOD 2344] :=
  ⟨3, 521, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2345 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2345 ∧ p.Prime ∧ p < 2345 ∧ k ^ 2 * p ≡ 1 [MOD 2345] :=
  ⟨2, 1759, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2346 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2346 ∧ p.Prime ∧ p < 2346 ∧ k ^ 2 * p ≡ 1 [MOD 2346] :=
  ⟨5, 1783, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2347 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2347 ∧ p.Prime ∧ p < 2347 ∧ k ^ 2 * p ≡ 1 [MOD 2347] :=
  ⟨2, 587, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2348 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2348 ∧ p.Prime ∧ p < 2348 ∧ k ^ 2 * p ≡ 1 [MOD 2348] :=
  ⟨9, 29, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2349 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2349 ∧ p.Prime ∧ p < 2349 ∧ k ^ 2 * p ≡ 1 [MOD 2349] :=
  ⟨8, 991, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2350 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2350 ∧ p.Prime ∧ p < 2350 ∧ k ^ 2 * p ≡ 1 [MOD 2350] :=
  ⟨3, 2089, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2351 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2351 ∧ p.Prime ∧ p < 2351 ∧ k ^ 2 * p ≡ 1 [MOD 2351] :=
  ⟨19, 521, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2352 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2352 ∧ p.Prime ∧ p < 2352 ∧ k ^ 2 * p ≡ 1 [MOD 2352] :=
  ⟨5, 1129, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2353 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2353 ∧ p.Prime ∧ p < 2353 ∧ k ^ 2 * p ≡ 1 [MOD 2353] :=
  ⟨3, 523, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2354 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2354 ∧ p.Prime ∧ p < 2354 ∧ k ^ 2 * p ≡ 1 [MOD 2354] :=
  ⟨3, 1831, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2355 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2355 ∧ p.Prime ∧ p < 2355 ∧ k ^ 2 * p ≡ 1 [MOD 2355] :=
  ⟨7, 769, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2356 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2356 ∧ p.Prime ∧ p < 2356 ∧ k ^ 2 * p ≡ 1 [MOD 2356] :=
  ⟨7, 577, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2357 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2357 ∧ p.Prime ∧ p < 2357 ∧ k ^ 2 * p ≡ 1 [MOD 2357] :=
  ⟨8, 1289, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2358 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2358 ∧ p.Prime ∧ p < 2358 ∧ k ^ 2 * p ≡ 1 [MOD 2358] :=
  ⟨5, 283, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2359 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2359 ∧ p.Prime ∧ p < 2359 ∧ k ^ 2 * p ≡ 1 [MOD 2359] :=
  ⟨4, 1327, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2360 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2360 ∧ p.Prime ∧ p < 2360 ∧ k ^ 2 * p ≡ 1 [MOD 2360] :=
  ⟨3, 1049, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2361 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2361 ∧ p.Prime ∧ p < 2361 ∧ k ^ 2 * p ≡ 1 [MOD 2361] :=
  ⟨4, 1033, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2362 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2362 ∧ p.Prime ∧ p < 2362 ∧ k ^ 2 * p ≡ 1 [MOD 2362] :=
  ⟨11, 937, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2363 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2363 ∧ p.Prime ∧ p < 2363 ∧ k ^ 2 * p ≡ 1 [MOD 2363] :=
  ⟨22, 83, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2364 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2364 ∧ p.Prime ∧ p < 2364 ∧ k ^ 2 * p ≡ 1 [MOD 2364] :=
  ⟨7, 193, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2365 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2365 ∧ p.Prime ∧ p < 2365 ∧ k ^ 2 * p ≡ 1 [MOD 2365] :=
  ⟨6, 1511, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2366 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2366 ∧ p.Prime ∧ p < 2366 ∧ k ^ 2 * p ≡ 1 [MOD 2366] :=
  ⟨3, 263, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2367 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2367 ∧ p.Prime ∧ p < 2367 ∧ k ^ 2 * p ≡ 1 [MOD 2367] :=
  ⟨5, 2083, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2368 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2368 ∧ p.Prime ∧ p < 2368 ∧ k ^ 2 * p ≡ 1 [MOD 2368] :=
  ⟨11, 137, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2369 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2369 ∧ p.Prime ∧ p < 2369 ∧ k ^ 2 * p ≡ 1 [MOD 2369] :=
  ⟨2, 1777, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2370 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2370 ∧ p.Prime ∧ p < 2370 ∧ k ^ 2 * p ≡ 1 [MOD 2370] :=
  ⟨7, 919, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2371 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2371 ∧ p.Prime ∧ p < 2371 ∧ k ^ 2 * p ≡ 1 [MOD 2371] :=
  ⟨2, 593, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2372 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2372 ∧ p.Prime ∧ p < 2372 ∧ k ^ 2 * p ≡ 1 [MOD 2372] :=
  ⟨5, 1613, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2373 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2373 ∧ p.Prime ∧ p < 2373 ∧ k ^ 2 * p ≡ 1 [MOD 2373] :=
  ⟨13, 337, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2374 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2374 ∧ p.Prime ∧ p < 2374 ∧ k ^ 2 * p ≡ 1 [MOD 2374] :=
  ⟨3, 1319, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2375 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2375 ∧ p.Prime ∧ p < 2375 ∧ k ^ 2 * p ≡ 1 [MOD 2375] :=
  ⟨9, 821, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2376 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2376 ∧ p.Prime ∧ p < 2376 ∧ k ^ 2 * p ≡ 1 [MOD 2376] :=
  ⟨5, 2281, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2377 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2377 ∧ p.Prime ∧ p < 2377 ∧ k ^ 2 * p ≡ 1 [MOD 2377] :=
  ⟨2, 1783, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2378 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2378 ∧ p.Prime ∧ p < 2378 ∧ k ^ 2 * p ≡ 1 [MOD 2378] :=
  ⟨5, 761, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2379 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2379 ∧ p.Prime ∧ p < 2379 ∧ k ^ 2 * p ≡ 1 [MOD 2379] :=
  ⟨4, 1933, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2380 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2380 ∧ p.Prime ∧ p < 2380 ∧ k ^ 2 * p ≡ 1 [MOD 2380] :=
  ⟨9, 1381, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2381 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2381 ∧ p.Prime ∧ p < 2381 ∧ k ^ 2 * p ≡ 1 [MOD 2381] :=
  ⟨4, 1637, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2382 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2382 ∧ p.Prime ∧ p < 2382 ∧ k ^ 2 * p ≡ 1 [MOD 2382] :=
  ⟨11, 1693, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2383 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2383 ∧ p.Prime ∧ p < 2383 ∧ k ^ 2 * p ≡ 1 [MOD 2383] :=
  ⟨4, 149, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2384 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2384 ∧ p.Prime ∧ p < 2384 ∧ k ^ 2 * p ≡ 1 [MOD 2384] :=
  ⟨5, 1049, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2385 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2385 ∧ p.Prime ∧ p < 2385 ∧ k ^ 2 * p ≡ 1 [MOD 2385] :=
  ⟨2, 1789, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2386 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2386 ∧ p.Prime ∧ p < 2386 ∧ k ^ 2 * p ≡ 1 [MOD 2386] :=
  ⟨5, 859, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2387 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2387 ∧ p.Prime ∧ p < 2387 ∧ k ^ 2 * p ≡ 1 [MOD 2387] :=
  ⟨3, 1061, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2388 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2388 ∧ p.Prime ∧ p < 2388 ∧ k ^ 2 * p ≡ 1 [MOD 2388] :=
  ⟨7, 1657, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2389 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2389 ∧ p.Prime ∧ p < 2389 ∧ k ^ 2 * p ≡ 1 [MOD 2389] :=
  ⟨9, 59, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2390 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2390 ∧ p.Prime ∧ p < 2390 ∧ k ^ 2 * p ≡ 1 [MOD 2390] :=
  ⟨7, 439, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2391 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2391 ∧ p.Prime ∧ p < 2391 ∧ k ^ 2 * p ≡ 1 [MOD 2391] :=
  ⟨14, 61, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2392 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2392 ∧ p.Prime ∧ p < 2392 ∧ k ^ 2 * p ≡ 1 [MOD 2392] :=
  ⟨11, 257, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2393 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2393 ∧ p.Prime ∧ p < 2393 ∧ k ^ 2 * p ≡ 1 [MOD 2393] :=
  ⟨5, 1723, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2394 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2394 ∧ p.Prime ∧ p < 2394 ∧ k ^ 2 * p ≡ 1 [MOD 2394] :=
  ⟨5, 2011, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2395 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2395 ∧ p.Prime ∧ p < 2395 ∧ k ^ 2 * p ≡ 1 [MOD 2395] :=
  ⟨2, 599, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2396 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2396 ∧ p.Prime ∧ p < 2396 ∧ k ^ 2 * p ≡ 1 [MOD 2396] :=
  ⟨11, 2297, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2397 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2397 ∧ p.Prime ∧ p < 2397 ∧ k ^ 2 * p ≡ 1 [MOD 2397] :=
  ⟨16, 103, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2398 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2398 ∧ p.Prime ∧ p < 2398 ∧ k ^ 2 * p ≡ 1 [MOD 2398] :=
  ⟨13, 1873, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2399 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2399 ∧ p.Prime ∧ p < 2399 ∧ k ^ 2 * p ≡ 1 [MOD 2399] :=
  ⟨8, 1237, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2400 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2400 ∧ p.Prime ∧ p < 2400 ∧ k ^ 2 * p ≡ 1 [MOD 2400] :=
  ⟨11, 2281, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2401 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2401 ∧ p.Prime ∧ p < 2401 ∧ k ^ 2 * p ≡ 1 [MOD 2401] :=
  ⟨2, 1801, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2402 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2402 ∧ p.Prime ∧ p < 2402 ∧ k ^ 2 * p ≡ 1 [MOD 2402] :=
  ⟨5, 1153, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2403 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2403 ∧ p.Prime ∧ p < 2403 ∧ k ^ 2 * p ≡ 1 [MOD 2403] :=
  ⟨2, 601, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2404 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2404 ∧ p.Prime ∧ p < 2404 ∧ k ^ 2 * p ≡ 1 [MOD 2404] :=
  ⟨3, 2137, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2405 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2405 ∧ p.Prime ∧ p < 2405 ∧ k ^ 2 * p ≡ 1 [MOD 2405] :=
  ⟨3, 1069, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2406 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2406 ∧ p.Prime ∧ p < 2406 ∧ k ^ 2 * p ≡ 1 [MOD 2406] :=
  ⟨13, 541, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2407 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2407 ∧ p.Prime ∧ p < 2407 ∧ k ^ 2 * p ≡ 1 [MOD 2407] :=
  ⟨11, 557, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2408 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2408 ∧ p.Prime ∧ p < 2408 ∧ k ^ 2 * p ≡ 1 [MOD 2408] :=
  ⟨3, 1873, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2409 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2409 ∧ p.Prime ∧ p < 2409 ∧ k ^ 2 * p ≡ 1 [MOD 2409] :=
  ⟨16, 367, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2410 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2410 ∧ p.Prime ∧ p < 2410 ∧ k ^ 2 * p ≡ 1 [MOD 2410] :=
  ⟨27, 2129, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2411 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2411 ∧ p.Prime ∧ p < 2411 ∧ k ^ 2 * p ≡ 1 [MOD 2411] :=
  ⟨6, 67, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2412 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2412 ∧ p.Prime ∧ p < 2412 ∧ k ^ 2 * p ≡ 1 [MOD 2412] :=
  ⟨5, 193, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2413 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2413 ∧ p.Prime ∧ p < 2413 ∧ k ^ 2 * p ≡ 1 [MOD 2413] :=
  ⟨7, 197, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2414 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2414 ∧ p.Prime ∧ p < 2414 ∧ k ^ 2 * p ≡ 1 [MOD 2414] :=
  ⟨7, 739, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2415 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2415 ∧ p.Prime ∧ p < 2415 ∧ k ^ 2 * p ≡ 1 [MOD 2415] :=
  ⟨4, 151, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2416 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2416 ∧ p.Prime ∧ p < 2416 ∧ k ^ 2 * p ≡ 1 [MOD 2416] :=
  ⟨7, 641, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2417 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2417 ∧ p.Prime ∧ p < 2417 ∧ k ^ 2 * p ≡ 1 [MOD 2417] :=
  ⟨14, 37, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2418 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2418 ∧ p.Prime ∧ p < 2418 ∧ k ^ 2 * p ≡ 1 [MOD 2418] :=
  ⟨5, 1741, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2419 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2419 ∧ p.Prime ∧ p < 2419 ∧ k ^ 2 * p ≡ 1 [MOD 2419] :=
  ⟨20, 127, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2420 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2420 ∧ p.Prime ∧ p < 2420 ∧ k ^ 2 * p ≡ 1 [MOD 2420] :=
  ⟨3, 269, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2421 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2421 ∧ p.Prime ∧ p < 2421 ∧ k ^ 2 * p ≡ 1 [MOD 2421] :=
  ⟨7, 1087, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2422 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2422 ∧ p.Prime ∧ p < 2422 ∧ k ^ 2 * p ≡ 1 [MOD 2422] :=
  ⟨3, 2153, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2423 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2423 ∧ p.Prime ∧ p < 2423 ∧ k ^ 2 * p ≡ 1 [MOD 2423] :=
  ⟨14, 853, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2424 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2424 ∧ p.Prime ∧ p < 2424 ∧ k ^ 2 * p ≡ 1 [MOD 2424] :=
  ⟨5, 97, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2425 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2425 ∧ p.Prime ∧ p < 2425 ∧ k ^ 2 * p ≡ 1 [MOD 2425] :=
  ⟨4, 1061, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2426 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2426 ∧ p.Prime ∧ p < 2426 ∧ k ^ 2 * p ≡ 1 [MOD 2426] :=
  ⟨11, 401, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2427 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2427 ∧ p.Prime ∧ p < 2427 ∧ k ^ 2 * p ≡ 1 [MOD 2427] :=
  ⟨2, 607, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2428 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2428 ∧ p.Prime ∧ p < 2428 ∧ k ^ 2 * p ≡ 1 [MOD 2428] :=
  ⟨9, 1229, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2429 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2429 ∧ p.Prime ∧ p < 2429 ∧ k ^ 2 * p ≡ 1 [MOD 2429] :=
  ⟨24, 991, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2430 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2430 ∧ p.Prime ∧ p < 2430 ∧ k ^ 2 * p ≡ 1 [MOD 2430] :=
  ⟨11, 241, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2431 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2431 ∧ p.Prime ∧ p < 2431 ∧ k ^ 2 * p ≡ 1 [MOD 2431] :=
  ⟨3, 2161, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2432 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2432 ∧ p.Prime ∧ p < 2432 ∧ k ^ 2 * p ≡ 1 [MOD 2432] :=
  ⟨7, 1489, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2433 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2433 ∧ p.Prime ∧ p < 2433 ∧ k ^ 2 * p ≡ 1 [MOD 2433] :=
  ⟨4, 2281, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2434 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2434 ∧ p.Prime ∧ p < 2434 ∧ k ^ 2 * p ≡ 1 [MOD 2434] :=
  ⟨3, 541, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2435 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2435 ∧ p.Prime ∧ p < 2435 ∧ k ^ 2 * p ≡ 1 [MOD 2435] :=
  ⟨4, 761, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2436 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2436 ∧ p.Prime ∧ p < 2436 ∧ k ^ 2 * p ≡ 1 [MOD 2436] :=
  ⟨5, 877, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2437 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2437 ∧ p.Prime ∧ p < 2437 ∧ k ^ 2 * p ≡ 1 [MOD 2437] :=
  ⟨4, 457, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2438 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2438 ∧ p.Prime ∧ p < 2438 ∧ k ^ 2 * p ≡ 1 [MOD 2438] :=
  ⟨3, 271, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2439 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2439 ∧ p.Prime ∧ p < 2439 ∧ k ^ 2 * p ≡ 1 [MOD 2439] :=
  ⟨37, 1297, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2440 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2440 ∧ p.Prime ∧ p < 2440 ∧ k ^ 2 * p ≡ 1 [MOD 2440] :=
  ⟨9, 241, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2441 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2441 ∧ p.Prime ∧ p < 2441 ∧ k ^ 2 * p ≡ 1 [MOD 2441] :=
  ⟨2, 1831, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2442 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2442 ∧ p.Prime ∧ p < 2442 ∧ k ^ 2 * p ≡ 1 [MOD 2442] :=
  ⟨7, 2143, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2443 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2443 ∧ p.Prime ∧ p < 2443 ∧ k ^ 2 * p ≡ 1 [MOD 2443] :=
  ⟨5, 1759, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2444 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2444 ∧ p.Prime ∧ p < 2444 ∧ k ^ 2 * p ≡ 1 [MOD 2444] :=
  ⟨3, 1901, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2445 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2445 ∧ p.Prime ∧ p < 2445 ∧ k ^ 2 * p ≡ 1 [MOD 2445] :=
  ⟨7, 499, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2446 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2446 ∧ p.Prime ∧ p < 2446 ∧ k ^ 2 * p ≡ 1 [MOD 2446] :=
  ⟨7, 1847, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2447 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2447 ∧ p.Prime ∧ p < 2447 ∧ k ^ 2 * p ≡ 1 [MOD 2447] :=
  ⟨12, 17, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2448 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2448 ∧ p.Prime ∧ p < 2448 ∧ k ^ 2 * p ≡ 1 [MOD 2448] :=
  ⟨7, 1249, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩

private theorem block_2299_2323 (n : ℕ) (hlo : 2299 ≤ n) (hhi : n ≤ 2323) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2299
  · exact exists_2300
  · exact exists_2301
  · exact exists_2302
  · exact exists_2303
  · exact exists_2304
  · exact exists_2305
  · exact exists_2306
  · exact exists_2307
  · exact exists_2308
  · exact exists_2309
  · exact exists_2310
  · exact exists_2311
  · exact exists_2312
  · exact exists_2313
  · exact exists_2314
  · exact exists_2315
  · exact exists_2316
  · exact exists_2317
  · exact exists_2318
  · exact exists_2319
  · exact exists_2320
  · exact exists_2321
  · exact exists_2322
  · exact exists_2323
private theorem block_2324_2348 (n : ℕ) (hlo : 2324 ≤ n) (hhi : n ≤ 2348) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2324
  · exact exists_2325
  · exact exists_2326
  · exact exists_2327
  · exact exists_2328
  · exact exists_2329
  · exact exists_2330
  · exact exists_2331
  · exact exists_2332
  · exact exists_2333
  · exact exists_2334
  · exact exists_2335
  · exact exists_2336
  · exact exists_2337
  · exact exists_2338
  · exact exists_2339
  · exact exists_2340
  · exact exists_2341
  · exact exists_2342
  · exact exists_2343
  · exact exists_2344
  · exact exists_2345
  · exact exists_2346
  · exact exists_2347
  · exact exists_2348
private theorem block_2349_2373 (n : ℕ) (hlo : 2349 ≤ n) (hhi : n ≤ 2373) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2349
  · exact exists_2350
  · exact exists_2351
  · exact exists_2352
  · exact exists_2353
  · exact exists_2354
  · exact exists_2355
  · exact exists_2356
  · exact exists_2357
  · exact exists_2358
  · exact exists_2359
  · exact exists_2360
  · exact exists_2361
  · exact exists_2362
  · exact exists_2363
  · exact exists_2364
  · exact exists_2365
  · exact exists_2366
  · exact exists_2367
  · exact exists_2368
  · exact exists_2369
  · exact exists_2370
  · exact exists_2371
  · exact exists_2372
  · exact exists_2373
private theorem block_2374_2398 (n : ℕ) (hlo : 2374 ≤ n) (hhi : n ≤ 2398) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2374
  · exact exists_2375
  · exact exists_2376
  · exact exists_2377
  · exact exists_2378
  · exact exists_2379
  · exact exists_2380
  · exact exists_2381
  · exact exists_2382
  · exact exists_2383
  · exact exists_2384
  · exact exists_2385
  · exact exists_2386
  · exact exists_2387
  · exact exists_2388
  · exact exists_2389
  · exact exists_2390
  · exact exists_2391
  · exact exists_2392
  · exact exists_2393
  · exact exists_2394
  · exact exists_2395
  · exact exists_2396
  · exact exists_2397
  · exact exists_2398
private theorem block_2399_2423 (n : ℕ) (hlo : 2399 ≤ n) (hhi : n ≤ 2423) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2399
  · exact exists_2400
  · exact exists_2401
  · exact exists_2402
  · exact exists_2403
  · exact exists_2404
  · exact exists_2405
  · exact exists_2406
  · exact exists_2407
  · exact exists_2408
  · exact exists_2409
  · exact exists_2410
  · exact exists_2411
  · exact exists_2412
  · exact exists_2413
  · exact exists_2414
  · exact exists_2415
  · exact exists_2416
  · exact exists_2417
  · exact exists_2418
  · exact exists_2419
  · exact exists_2420
  · exact exists_2421
  · exact exists_2422
  · exact exists_2423
private theorem block_2424_2448 (n : ℕ) (hlo : 2424 ≤ n) (hhi : n ≤ 2448) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2424
  · exact exists_2425
  · exact exists_2426
  · exact exists_2427
  · exact exists_2428
  · exact exists_2429
  · exact exists_2430
  · exact exists_2431
  · exact exists_2432
  · exact exists_2433
  · exact exists_2434
  · exact exists_2435
  · exact exists_2436
  · exact exists_2437
  · exact exists_2438
  · exact exists_2439
  · exact exists_2440
  · exact exists_2441
  · exact exists_2442
  · exact exists_2443
  · exact exists_2444
  · exact exists_2445
  · exact exists_2446
  · exact exists_2447
  · exact exists_2448

private theorem of_range (n : ℕ) (hlo : 2299 ≤ n) (hN : n ≤ 2448) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  rcases Nat.lt_or_ge n 2324 with h2324 | h2324
  · exact block_2299_2323 n hlo (Nat.lt_succ_iff.mp h2324)
  rcases Nat.lt_or_ge n 2349 with h2349 | h2349
  · exact block_2324_2348 n h2324 (Nat.lt_succ_iff.mp h2349)
  rcases Nat.lt_or_ge n 2374 with h2374 | h2374
  · exact block_2349_2373 n h2349 (Nat.lt_succ_iff.mp h2374)
  rcases Nat.lt_or_ge n 2399 with h2399 | h2399
  · exact block_2374_2398 n h2374 (Nat.lt_succ_iff.mp h2399)
  rcases Nat.lt_or_ge n 2424 with h2424 | h2424
  · exact block_2399_2423 n h2399 (Nat.lt_succ_iff.mp h2424)
  exact block_2424_2448 n h2424 hN

def H1 : Prop := ∀ n : ℕ, 2298 < n → n ≤ 2448 → ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

def H2 : Prop := ∀ n : ℕ, 2448 < n → ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2299 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2448
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1_H2_R1
