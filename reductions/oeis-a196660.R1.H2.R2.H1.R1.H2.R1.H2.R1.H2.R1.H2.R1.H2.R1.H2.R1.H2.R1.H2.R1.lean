import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a196660.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2371 (cases in [2222, 2371]). -/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_2222 (ho : Odd 2222) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2222) ∣ p + 1 ∧ p < 2222 * 2222 :=
  by exact absurd ho (by decide)
private theorem exists_2223 (ho : Odd 2223) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2223) ∣ p + 1 ∧ p < 2223 * 2223 :=
  ⟨13337, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2224 (ho : Odd 2224) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2224) ∣ p + 1 ∧ p < 2224 * 2224 :=
  by exact absurd ho (by decide)
private theorem exists_2225 (ho : Odd 2225) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2225) ∣ p + 1 ∧ p < 2225 * 2225 :=
  ⟨26699, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2226 (ho : Odd 2226) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2226) ∣ p + 1 ∧ p < 2226 * 2226 :=
  by exact absurd ho (by decide)
private theorem exists_2227 (ho : Odd 2227) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2227) ∣ p + 1 ∧ p < 2227 * 2227 :=
  ⟨26723, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2228 (ho : Odd 2228) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2228) ∣ p + 1 ∧ p < 2228 * 2228 :=
  by exact absurd ho (by decide)
private theorem exists_2229 (ho : Odd 2229) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2229) ∣ p + 1 ∧ p < 2229 * 2229 :=
  ⟨4457, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2230 (ho : Odd 2230) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2230) ∣ p + 1 ∧ p < 2230 * 2230 :=
  by exact absurd ho (by decide)
private theorem exists_2231 (ho : Odd 2231) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2231) ∣ p + 1 ∧ p < 2231 * 2231 :=
  ⟨8923, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2232 (ho : Odd 2232) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2232) ∣ p + 1 ∧ p < 2232 * 2232 :=
  by exact absurd ho (by decide)
private theorem exists_2233 (ho : Odd 2233) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2233) ∣ p + 1 ∧ p < 2233 * 2233 :=
  ⟨13397, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2234 (ho : Odd 2234) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2234) ∣ p + 1 ∧ p < 2234 * 2234 :=
  by exact absurd ho (by decide)
private theorem exists_2235 (ho : Odd 2235) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2235) ∣ p + 1 ∧ p < 2235 * 2235 :=
  ⟨22349, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2236 (ho : Odd 2236) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2236) ∣ p + 1 ∧ p < 2236 * 2236 :=
  by exact absurd ho (by decide)
private theorem exists_2237 (ho : Odd 2237) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2237) ∣ p + 1 ∧ p < 2237 * 2237 :=
  ⟨13421, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2238 (ho : Odd 2238) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2238) ∣ p + 1 ∧ p < 2238 * 2238 :=
  by exact absurd ho (by decide)
private theorem exists_2239 (ho : Odd 2239) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2239) ∣ p + 1 ∧ p < 2239 * 2239 :=
  ⟨17911, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2240 (ho : Odd 2240) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2240) ∣ p + 1 ∧ p < 2240 * 2240 :=
  by exact absurd ho (by decide)
private theorem exists_2241 (ho : Odd 2241) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2241) ∣ p + 1 ∧ p < 2241 * 2241 :=
  ⟨4481, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2242 (ho : Odd 2242) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2242) ∣ p + 1 ∧ p < 2242 * 2242 :=
  by exact absurd ho (by decide)
private theorem exists_2243 (ho : Odd 2243) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2243) ∣ p + 1 ∧ p < 2243 * 2243 :=
  ⟨8971, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2244 (ho : Odd 2244) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2244) ∣ p + 1 ∧ p < 2244 * 2244 :=
  by exact absurd ho (by decide)
private theorem exists_2245 (ho : Odd 2245) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2245) ∣ p + 1 ∧ p < 2245 * 2245 :=
  ⟨13469, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2246 (ho : Odd 2246) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2246) ∣ p + 1 ∧ p < 2246 * 2246 :=
  by exact absurd ho (by decide)
private theorem exists_2247 (ho : Odd 2247) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2247) ∣ p + 1 ∧ p < 2247 * 2247 :=
  ⟨4493, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2248 (ho : Odd 2248) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2248) ∣ p + 1 ∧ p < 2248 * 2248 :=
  by exact absurd ho (by decide)
private theorem exists_2249 (ho : Odd 2249) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2249) ∣ p + 1 ∧ p < 2249 * 2249 :=
  ⟨26987, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2250 (ho : Odd 2250) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2250) ∣ p + 1 ∧ p < 2250 * 2250 :=
  by exact absurd ho (by decide)
private theorem exists_2251 (ho : Odd 2251) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2251) ∣ p + 1 ∧ p < 2251 * 2251 :=
  ⟨27011, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2252 (ho : Odd 2252) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2252) ∣ p + 1 ∧ p < 2252 * 2252 :=
  by exact absurd ho (by decide)
private theorem exists_2253 (ho : Odd 2253) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2253) ∣ p + 1 ∧ p < 2253 * 2253 :=
  ⟨9011, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2254 (ho : Odd 2254) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2254) ∣ p + 1 ∧ p < 2254 * 2254 :=
  by exact absurd ho (by decide)
private theorem exists_2255 (ho : Odd 2255) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2255) ∣ p + 1 ∧ p < 2255 * 2255 :=
  ⟨22549, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2256 (ho : Odd 2256) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2256) ∣ p + 1 ∧ p < 2256 * 2256 :=
  by exact absurd ho (by decide)
private theorem exists_2257 (ho : Odd 2257) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2257) ∣ p + 1 ∧ p < 2257 * 2257 :=
  ⟨4513, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2258 (ho : Odd 2258) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2258) ∣ p + 1 ∧ p < 2258 * 2258 :=
  by exact absurd ho (by decide)
private theorem exists_2259 (ho : Odd 2259) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2259) ∣ p + 1 ∧ p < 2259 * 2259 :=
  ⟨4517, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2260 (ho : Odd 2260) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2260) ∣ p + 1 ∧ p < 2260 * 2260 :=
  by exact absurd ho (by decide)
private theorem exists_2261 (ho : Odd 2261) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2261) ∣ p + 1 ∧ p < 2261 * 2261 :=
  ⟨9043, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2262 (ho : Odd 2262) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2262) ∣ p + 1 ∧ p < 2262 * 2262 :=
  by exact absurd ho (by decide)
private theorem exists_2263 (ho : Odd 2263) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2263) ∣ p + 1 ∧ p < 2263 * 2263 :=
  ⟨13577, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2264 (ho : Odd 2264) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2264) ∣ p + 1 ∧ p < 2264 * 2264 :=
  by exact absurd ho (by decide)
private theorem exists_2265 (ho : Odd 2265) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2265) ∣ p + 1 ∧ p < 2265 * 2265 :=
  ⟨9059, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2266 (ho : Odd 2266) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2266) ∣ p + 1 ∧ p < 2266 * 2266 :=
  by exact absurd ho (by decide)
private theorem exists_2267 (ho : Odd 2267) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2267) ∣ p + 1 ∧ p < 2267 * 2267 :=
  ⟨9067, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2268 (ho : Odd 2268) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2268) ∣ p + 1 ∧ p < 2268 * 2268 :=
  by exact absurd ho (by decide)
private theorem exists_2269 (ho : Odd 2269) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2269) ∣ p + 1 ∧ p < 2269 * 2269 :=
  ⟨13613, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2270 (ho : Odd 2270) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2270) ∣ p + 1 ∧ p < 2270 * 2270 :=
  by exact absurd ho (by decide)
private theorem exists_2271 (ho : Odd 2271) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2271) ∣ p + 1 ∧ p < 2271 * 2271 :=
  ⟨22709, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2272 (ho : Odd 2272) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2272) ∣ p + 1 ∧ p < 2272 * 2272 :=
  by exact absurd ho (by decide)
private theorem exists_2273 (ho : Odd 2273) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2273) ∣ p + 1 ∧ p < 2273 * 2273 :=
  ⟨9091, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2274 (ho : Odd 2274) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2274) ∣ p + 1 ∧ p < 2274 * 2274 :=
  by exact absurd ho (by decide)
private theorem exists_2275 (ho : Odd 2275) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2275) ∣ p + 1 ∧ p < 2275 * 2275 :=
  ⟨4549, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2276 (ho : Odd 2276) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2276) ∣ p + 1 ∧ p < 2276 * 2276 :=
  by exact absurd ho (by decide)
private theorem exists_2277 (ho : Odd 2277) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2277) ∣ p + 1 ∧ p < 2277 * 2277 :=
  ⟨22769, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2278 (ho : Odd 2278) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2278) ∣ p + 1 ∧ p < 2278 * 2278 :=
  by exact absurd ho (by decide)
private theorem exists_2279 (ho : Odd 2279) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2279) ∣ p + 1 ∧ p < 2279 * 2279 :=
  ⟨91159, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2280 (ho : Odd 2280) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2280) ∣ p + 1 ∧ p < 2280 * 2280 :=
  by exact absurd ho (by decide)
private theorem exists_2281 (ho : Odd 2281) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2281) ∣ p + 1 ∧ p < 2281 * 2281 :=
  ⟨4561, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2282 (ho : Odd 2282) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2282) ∣ p + 1 ∧ p < 2282 * 2282 :=
  by exact absurd ho (by decide)
private theorem exists_2283 (ho : Odd 2283) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2283) ∣ p + 1 ∧ p < 2283 * 2283 :=
  ⟨13697, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2284 (ho : Odd 2284) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2284) ∣ p + 1 ∧ p < 2284 * 2284 :=
  by exact absurd ho (by decide)
private theorem exists_2285 (ho : Odd 2285) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2285) ∣ p + 1 ∧ p < 2285 * 2285 :=
  ⟨13709, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2286 (ho : Odd 2286) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2286) ∣ p + 1 ∧ p < 2286 * 2286 :=
  by exact absurd ho (by decide)
private theorem exists_2287 (ho : Odd 2287) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2287) ∣ p + 1 ∧ p < 2287 * 2287 :=
  ⟨13721, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2288 (ho : Odd 2288) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2288) ∣ p + 1 ∧ p < 2288 * 2288 :=
  by exact absurd ho (by decide)
private theorem exists_2289 (ho : Odd 2289) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2289) ∣ p + 1 ∧ p < 2289 * 2289 :=
  ⟨18311, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2290 (ho : Odd 2290) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2290) ∣ p + 1 ∧ p < 2290 * 2290 :=
  by exact absurd ho (by decide)
private theorem exists_2291 (ho : Odd 2291) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2291) ∣ p + 1 ∧ p < 2291 * 2291 :=
  ⟨54983, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2292 (ho : Odd 2292) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2292) ∣ p + 1 ∧ p < 2292 * 2292 :=
  by exact absurd ho (by decide)
private theorem exists_2293 (ho : Odd 2293) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2293) ∣ p + 1 ∧ p < 2293 * 2293 :=
  ⟨13757, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2294 (ho : Odd 2294) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2294) ∣ p + 1 ∧ p < 2294 * 2294 :=
  by exact absurd ho (by decide)
private theorem exists_2295 (ho : Odd 2295) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2295) ∣ p + 1 ∧ p < 2295 * 2295 :=
  ⟨27539, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2296 (ho : Odd 2296) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2296) ∣ p + 1 ∧ p < 2296 * 2296 :=
  by exact absurd ho (by decide)
private theorem exists_2297 (ho : Odd 2297) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2297) ∣ p + 1 ∧ p < 2297 * 2297 :=
  ⟨9187, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2298 (ho : Odd 2298) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2298) ∣ p + 1 ∧ p < 2298 * 2298 :=
  by exact absurd ho (by decide)
private theorem exists_2299 (ho : Odd 2299) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2299) ∣ p + 1 ∧ p < 2299 * 2299 :=
  ⟨4597, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2300 (ho : Odd 2300) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2300) ∣ p + 1 ∧ p < 2300 * 2300 :=
  by exact absurd ho (by decide)
private theorem exists_2301 (ho : Odd 2301) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2301) ∣ p + 1 ∧ p < 2301 * 2301 :=
  ⟨9203, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2302 (ho : Odd 2302) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2302) ∣ p + 1 ∧ p < 2302 * 2302 :=
  by exact absurd ho (by decide)
private theorem exists_2303 (ho : Odd 2303) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2303) ∣ p + 1 ∧ p < 2303 * 2303 :=
  ⟨23029, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2304 (ho : Odd 2304) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2304) ∣ p + 1 ∧ p < 2304 * 2304 :=
  by exact absurd ho (by decide)
private theorem exists_2305 (ho : Odd 2305) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2305) ∣ p + 1 ∧ p < 2305 * 2305 :=
  ⟨13829, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2306 (ho : Odd 2306) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2306) ∣ p + 1 ∧ p < 2306 * 2306 :=
  by exact absurd ho (by decide)
private theorem exists_2307 (ho : Odd 2307) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2307) ∣ p + 1 ∧ p < 2307 * 2307 :=
  ⟨9227, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2308 (ho : Odd 2308) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2308) ∣ p + 1 ∧ p < 2308 * 2308 :=
  by exact absurd ho (by decide)
private theorem exists_2309 (ho : Odd 2309) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2309) ∣ p + 1 ∧ p < 2309 * 2309 :=
  ⟨36943, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2310 (ho : Odd 2310) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2310) ∣ p + 1 ∧ p < 2310 * 2310 :=
  by exact absurd ho (by decide)
private theorem exists_2311 (ho : Odd 2311) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2311) ∣ p + 1 ∧ p < 2311 * 2311 :=
  ⟨4621, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2312 (ho : Odd 2312) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2312) ∣ p + 1 ∧ p < 2312 * 2312 :=
  by exact absurd ho (by decide)
private theorem exists_2313 (ho : Odd 2313) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2313) ∣ p + 1 ∧ p < 2313 * 2313 :=
  ⟨13877, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2314 (ho : Odd 2314) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2314) ∣ p + 1 ∧ p < 2314 * 2314 :=
  by exact absurd ho (by decide)
private theorem exists_2315 (ho : Odd 2315) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2315) ∣ p + 1 ∧ p < 2315 * 2315 :=
  ⟨27779, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2316 (ho : Odd 2316) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2316) ∣ p + 1 ∧ p < 2316 * 2316 :=
  by exact absurd ho (by decide)
private theorem exists_2317 (ho : Odd 2317) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2317) ∣ p + 1 ∧ p < 2317 * 2317 :=
  ⟨13901, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2318 (ho : Odd 2318) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2318) ∣ p + 1 ∧ p < 2318 * 2318 :=
  by exact absurd ho (by decide)
private theorem exists_2319 (ho : Odd 2319) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2319) ∣ p + 1 ∧ p < 2319 * 2319 :=
  ⟨4637, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2320 (ho : Odd 2320) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2320) ∣ p + 1 ∧ p < 2320 * 2320 :=
  by exact absurd ho (by decide)
private theorem exists_2321 (ho : Odd 2321) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2321) ∣ p + 1 ∧ p < 2321 * 2321 :=
  ⟨9283, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2322 (ho : Odd 2322) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2322) ∣ p + 1 ∧ p < 2322 * 2322 :=
  by exact absurd ho (by decide)
private theorem exists_2323 (ho : Odd 2323) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2323) ∣ p + 1 ∧ p < 2323 * 2323 :=
  ⟨18583, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2324 (ho : Odd 2324) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2324) ∣ p + 1 ∧ p < 2324 * 2324 :=
  by exact absurd ho (by decide)
private theorem exists_2325 (ho : Odd 2325) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2325) ∣ p + 1 ∧ p < 2325 * 2325 :=
  ⟨4649, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2326 (ho : Odd 2326) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2326) ∣ p + 1 ∧ p < 2326 * 2326 :=
  by exact absurd ho (by decide)
private theorem exists_2327 (ho : Odd 2327) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2327) ∣ p + 1 ∧ p < 2327 * 2327 :=
  ⟨23269, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2328 (ho : Odd 2328) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2328) ∣ p + 1 ∧ p < 2328 * 2328 :=
  by exact absurd ho (by decide)
private theorem exists_2329 (ho : Odd 2329) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2329) ∣ p + 1 ∧ p < 2329 * 2329 :=
  ⟨4657, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2330 (ho : Odd 2330) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2330) ∣ p + 1 ∧ p < 2330 * 2330 :=
  by exact absurd ho (by decide)
private theorem exists_2331 (ho : Odd 2331) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2331) ∣ p + 1 ∧ p < 2331 * 2331 :=
  ⟨9323, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2332 (ho : Odd 2332) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2332) ∣ p + 1 ∧ p < 2332 * 2332 :=
  by exact absurd ho (by decide)
private theorem exists_2333 (ho : Odd 2333) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2333) ∣ p + 1 ∧ p < 2333 * 2333 :=
  ⟨13997, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2334 (ho : Odd 2334) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2334) ∣ p + 1 ∧ p < 2334 * 2334 :=
  by exact absurd ho (by decide)
private theorem exists_2335 (ho : Odd 2335) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2335) ∣ p + 1 ∧ p < 2335 * 2335 :=
  ⟨14009, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2336 (ho : Odd 2336) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2336) ∣ p + 1 ∧ p < 2336 * 2336 :=
  by exact absurd ho (by decide)
private theorem exists_2337 (ho : Odd 2337) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2337) ∣ p + 1 ∧ p < 2337 * 2337 :=
  ⟨4673, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2338 (ho : Odd 2338) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2338) ∣ p + 1 ∧ p < 2338 * 2338 :=
  by exact absurd ho (by decide)
private theorem exists_2339 (ho : Odd 2339) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2339) ∣ p + 1 ∧ p < 2339 * 2339 :=
  ⟨14033, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2340 (ho : Odd 2340) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2340) ∣ p + 1 ∧ p < 2340 * 2340 :=
  by exact absurd ho (by decide)
private theorem exists_2341 (ho : Odd 2341) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2341) ∣ p + 1 ∧ p < 2341 * 2341 :=
  ⟨46819, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2342 (ho : Odd 2342) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2342) ∣ p + 1 ∧ p < 2342 * 2342 :=
  by exact absurd ho (by decide)
private theorem exists_2343 (ho : Odd 2343) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2343) ∣ p + 1 ∧ p < 2343 * 2343 :=
  ⟨9371, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2344 (ho : Odd 2344) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2344) ∣ p + 1 ∧ p < 2344 * 2344 :=
  by exact absurd ho (by decide)
private theorem exists_2345 (ho : Odd 2345) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2345) ∣ p + 1 ∧ p < 2345 * 2345 :=
  ⟨42209, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2346 (ho : Odd 2346) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2346) ∣ p + 1 ∧ p < 2346 * 2346 :=
  by exact absurd ho (by decide)
private theorem exists_2347 (ho : Odd 2347) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2347) ∣ p + 1 ∧ p < 2347 * 2347 :=
  ⟨14081, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2348 (ho : Odd 2348) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2348) ∣ p + 1 ∧ p < 2348 * 2348 :=
  by exact absurd ho (by decide)
private theorem exists_2349 (ho : Odd 2349) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2349) ∣ p + 1 ∧ p < 2349 * 2349 :=
  ⟨42281, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2350 (ho : Odd 2350) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2350) ∣ p + 1 ∧ p < 2350 * 2350 :=
  by exact absurd ho (by decide)
private theorem exists_2351 (ho : Odd 2351) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2351) ∣ p + 1 ∧ p < 2351 * 2351 :=
  ⟨9403, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2352 (ho : Odd 2352) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2352) ∣ p + 1 ∧ p < 2352 * 2352 :=
  by exact absurd ho (by decide)
private theorem exists_2353 (ho : Odd 2353) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2353) ∣ p + 1 ∧ p < 2353 * 2353 :=
  ⟨32941, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2354 (ho : Odd 2354) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2354) ∣ p + 1 ∧ p < 2354 * 2354 :=
  by exact absurd ho (by decide)
private theorem exists_2355 (ho : Odd 2355) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2355) ∣ p + 1 ∧ p < 2355 * 2355 :=
  ⟨9419, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2356 (ho : Odd 2356) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2356) ∣ p + 1 ∧ p < 2356 * 2356 :=
  by exact absurd ho (by decide)
private theorem exists_2357 (ho : Odd 2357) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2357) ∣ p + 1 ∧ p < 2357 * 2357 :=
  ⟨28283, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2358 (ho : Odd 2358) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2358) ∣ p + 1 ∧ p < 2358 * 2358 :=
  by exact absurd ho (by decide)
private theorem exists_2359 (ho : Odd 2359) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2359) ∣ p + 1 ∧ p < 2359 * 2359 :=
  ⟨14153, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2360 (ho : Odd 2360) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2360) ∣ p + 1 ∧ p < 2360 * 2360 :=
  by exact absurd ho (by decide)
private theorem exists_2361 (ho : Odd 2361) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2361) ∣ p + 1 ∧ p < 2361 * 2361 :=
  ⟨4721, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2362 (ho : Odd 2362) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2362) ∣ p + 1 ∧ p < 2362 * 2362 :=
  by exact absurd ho (by decide)
private theorem exists_2363 (ho : Odd 2363) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2363) ∣ p + 1 ∧ p < 2363 * 2363 :=
  ⟨14177, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2364 (ho : Odd 2364) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2364) ∣ p + 1 ∧ p < 2364 * 2364 :=
  by exact absurd ho (by decide)
private theorem exists_2365 (ho : Odd 2365) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2365) ∣ p + 1 ∧ p < 2365 * 2365 :=
  ⟨4729, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2366 (ho : Odd 2366) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2366) ∣ p + 1 ∧ p < 2366 * 2366 :=
  by exact absurd ho (by decide)
private theorem exists_2367 (ho : Odd 2367) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2367) ∣ p + 1 ∧ p < 2367 * 2367 :=
  ⟨4733, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2368 (ho : Odd 2368) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2368) ∣ p + 1 ∧ p < 2368 * 2368 :=
  by exact absurd ho (by decide)
private theorem exists_2369 (ho : Odd 2369) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2369) ∣ p + 1 ∧ p < 2369 * 2369 :=
  ⟨23689, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2370 (ho : Odd 2370) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2370) ∣ p + 1 ∧ p < 2370 * 2370 :=
  by exact absurd ho (by decide)
private theorem exists_2371 (ho : Odd 2371) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2371) ∣ p + 1 ∧ p < 2371 * 2371 :=
  ⟨42677, (by norm_num), by norm_num, by norm_num⟩

private theorem block_2222_2246 (n : ℕ) (hlo : 2222 ≤ n) (hhi : n ≤ 2246) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2222 h0
  · exact exists_2223 h0
  · exact exists_2224 h0
  · exact exists_2225 h0
  · exact exists_2226 h0
  · exact exists_2227 h0
  · exact exists_2228 h0
  · exact exists_2229 h0
  · exact exists_2230 h0
  · exact exists_2231 h0
  · exact exists_2232 h0
  · exact exists_2233 h0
  · exact exists_2234 h0
  · exact exists_2235 h0
  · exact exists_2236 h0
  · exact exists_2237 h0
  · exact exists_2238 h0
  · exact exists_2239 h0
  · exact exists_2240 h0
  · exact exists_2241 h0
  · exact exists_2242 h0
  · exact exists_2243 h0
  · exact exists_2244 h0
  · exact exists_2245 h0
  · exact exists_2246 h0
private theorem block_2247_2271 (n : ℕ) (hlo : 2247 ≤ n) (hhi : n ≤ 2271) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2247 h0
  · exact exists_2248 h0
  · exact exists_2249 h0
  · exact exists_2250 h0
  · exact exists_2251 h0
  · exact exists_2252 h0
  · exact exists_2253 h0
  · exact exists_2254 h0
  · exact exists_2255 h0
  · exact exists_2256 h0
  · exact exists_2257 h0
  · exact exists_2258 h0
  · exact exists_2259 h0
  · exact exists_2260 h0
  · exact exists_2261 h0
  · exact exists_2262 h0
  · exact exists_2263 h0
  · exact exists_2264 h0
  · exact exists_2265 h0
  · exact exists_2266 h0
  · exact exists_2267 h0
  · exact exists_2268 h0
  · exact exists_2269 h0
  · exact exists_2270 h0
  · exact exists_2271 h0
private theorem block_2272_2296 (n : ℕ) (hlo : 2272 ≤ n) (hhi : n ≤ 2296) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2272 h0
  · exact exists_2273 h0
  · exact exists_2274 h0
  · exact exists_2275 h0
  · exact exists_2276 h0
  · exact exists_2277 h0
  · exact exists_2278 h0
  · exact exists_2279 h0
  · exact exists_2280 h0
  · exact exists_2281 h0
  · exact exists_2282 h0
  · exact exists_2283 h0
  · exact exists_2284 h0
  · exact exists_2285 h0
  · exact exists_2286 h0
  · exact exists_2287 h0
  · exact exists_2288 h0
  · exact exists_2289 h0
  · exact exists_2290 h0
  · exact exists_2291 h0
  · exact exists_2292 h0
  · exact exists_2293 h0
  · exact exists_2294 h0
  · exact exists_2295 h0
  · exact exists_2296 h0
private theorem block_2297_2321 (n : ℕ) (hlo : 2297 ≤ n) (hhi : n ≤ 2321) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2297 h0
  · exact exists_2298 h0
  · exact exists_2299 h0
  · exact exists_2300 h0
  · exact exists_2301 h0
  · exact exists_2302 h0
  · exact exists_2303 h0
  · exact exists_2304 h0
  · exact exists_2305 h0
  · exact exists_2306 h0
  · exact exists_2307 h0
  · exact exists_2308 h0
  · exact exists_2309 h0
  · exact exists_2310 h0
  · exact exists_2311 h0
  · exact exists_2312 h0
  · exact exists_2313 h0
  · exact exists_2314 h0
  · exact exists_2315 h0
  · exact exists_2316 h0
  · exact exists_2317 h0
  · exact exists_2318 h0
  · exact exists_2319 h0
  · exact exists_2320 h0
  · exact exists_2321 h0
private theorem block_2322_2346 (n : ℕ) (hlo : 2322 ≤ n) (hhi : n ≤ 2346) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2322 h0
  · exact exists_2323 h0
  · exact exists_2324 h0
  · exact exists_2325 h0
  · exact exists_2326 h0
  · exact exists_2327 h0
  · exact exists_2328 h0
  · exact exists_2329 h0
  · exact exists_2330 h0
  · exact exists_2331 h0
  · exact exists_2332 h0
  · exact exists_2333 h0
  · exact exists_2334 h0
  · exact exists_2335 h0
  · exact exists_2336 h0
  · exact exists_2337 h0
  · exact exists_2338 h0
  · exact exists_2339 h0
  · exact exists_2340 h0
  · exact exists_2341 h0
  · exact exists_2342 h0
  · exact exists_2343 h0
  · exact exists_2344 h0
  · exact exists_2345 h0
  · exact exists_2346 h0
private theorem block_2347_2371 (n : ℕ) (hlo : 2347 ≤ n) (hhi : n ≤ 2371) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2347 h0
  · exact exists_2348 h0
  · exact exists_2349 h0
  · exact exists_2350 h0
  · exact exists_2351 h0
  · exact exists_2352 h0
  · exact exists_2353 h0
  · exact exists_2354 h0
  · exact exists_2355 h0
  · exact exists_2356 h0
  · exact exists_2357 h0
  · exact exists_2358 h0
  · exact exists_2359 h0
  · exact exists_2360 h0
  · exact exists_2361 h0
  · exact exists_2362 h0
  · exact exists_2363 h0
  · exact exists_2364 h0
  · exact exists_2365 h0
  · exact exists_2366 h0
  · exact exists_2367 h0
  · exact exists_2368 h0
  · exact exists_2369 h0
  · exact exists_2370 h0
  · exact exists_2371 h0

private theorem of_range (n : ℕ) (hlo : 2222 ≤ n) (hN : n ≤ 2371) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 2247 with h2247 | h2247
  · exact block_2222_2246 n hlo (Nat.lt_succ_iff.mp h2247) h0
  rcases Nat.lt_or_ge n 2272 with h2272 | h2272
  · exact block_2247_2271 n h2247 (Nat.lt_succ_iff.mp h2272) h0
  rcases Nat.lt_or_ge n 2297 with h2297 | h2297
  · exact block_2272_2296 n h2272 (Nat.lt_succ_iff.mp h2297) h0
  rcases Nat.lt_or_ge n 2322 with h2322 | h2322
  · exact block_2297_2321 n h2297 (Nat.lt_succ_iff.mp h2322) h0
  rcases Nat.lt_or_ge n 2347 with h2347 | h2347
  · exact block_2322_2346 n h2322 (Nat.lt_succ_iff.mp h2347) h0
  exact block_2347_2371 n h2347 hN h0

def H1 : Prop := ∀ n : ℕ, 2221 < n → n ≤ 2371 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop := ∀ n : ℕ, 2371 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2222 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2371
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
