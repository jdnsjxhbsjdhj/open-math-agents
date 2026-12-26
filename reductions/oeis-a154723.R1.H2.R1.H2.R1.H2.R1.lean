import OMAReductions.R_oeis_a154723_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154723.R1.H2.R1.H2.R1 at n = 2451 (cases in [2302, 2451]). -/

namespace OMA.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a154723

private theorem exists_2302 (h3 : 2302 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2302 ∧ 2302 < b ∧ a + b = 2 * 2302 :=
  ⟨2293, 2311, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2303 (h3 : 2303 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2303 ∧ 2303 < b ∧ a + b = 2 * 2303 :=
  absurd (by decide) h3
private theorem exists_2304 (h3 : 2304 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2304 ∧ 2304 < b ∧ a + b = 2 * 2304 :=
  ⟨2297, 2311, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2305 (h3 : 2305 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2305 ∧ 2305 < b ∧ a + b = 2 * 2305 :=
  ⟨2269, 2341, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2306 (h3 : 2306 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2306 ∧ 2306 < b ∧ a + b = 2 * 2306 :=
  absurd (by decide) h3
private theorem exists_2307 (h3 : 2307 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2307 ∧ 2307 < b ∧ a + b = 2 * 2307 :=
  ⟨2281, 2333, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2308 (h3 : 2308 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2308 ∧ 2308 < b ∧ a + b = 2 * 2308 :=
  ⟨2269, 2347, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2309 (h3 : 2309 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2309 ∧ 2309 < b ∧ a + b = 2 * 2309 :=
  absurd (by decide) h3
private theorem exists_2310 (h3 : 2310 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2310 ∧ 2310 < b ∧ a + b = 2 * 2310 :=
  ⟨2309, 2311, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2311 (h3 : 2311 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2311 ∧ 2311 < b ∧ a + b = 2 * 2311 :=
  ⟨2281, 2341, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2312 (h3 : 2312 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2312 ∧ 2312 < b ∧ a + b = 2 * 2312 :=
  absurd (by decide) h3
private theorem exists_2313 (h3 : 2313 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2313 ∧ 2313 < b ∧ a + b = 2 * 2313 :=
  ⟨2293, 2333, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2314 (h3 : 2314 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2314 ∧ 2314 < b ∧ a + b = 2 * 2314 :=
  ⟨2287, 2341, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2315 (h3 : 2315 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2315 ∧ 2315 < b ∧ a + b = 2 * 2315 :=
  absurd (by decide) h3
private theorem exists_2316 (h3 : 2316 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2316 ∧ 2316 < b ∧ a + b = 2 * 2316 :=
  ⟨2293, 2339, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2317 (h3 : 2317 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2317 ∧ 2317 < b ∧ a + b = 2 * 2317 :=
  ⟨2293, 2341, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2318 (h3 : 2318 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2318 ∧ 2318 < b ∧ a + b = 2 * 2318 :=
  absurd (by decide) h3
private theorem exists_2319 (h3 : 2319 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2319 ∧ 2319 < b ∧ a + b = 2 * 2319 :=
  ⟨2297, 2341, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2320 (h3 : 2320 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2320 ∧ 2320 < b ∧ a + b = 2 * 2320 :=
  ⟨2293, 2347, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2321 (h3 : 2321 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2321 ∧ 2321 < b ∧ a + b = 2 * 2321 :=
  absurd (by decide) h3
private theorem exists_2322 (h3 : 2322 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2322 ∧ 2322 < b ∧ a + b = 2 * 2322 :=
  ⟨2311, 2333, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2323 (h3 : 2323 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2323 ∧ 2323 < b ∧ a + b = 2 * 2323 :=
  ⟨2269, 2377, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2324 (h3 : 2324 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2324 ∧ 2324 < b ∧ a + b = 2 * 2324 :=
  absurd (by decide) h3
private theorem exists_2325 (h3 : 2325 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2325 ∧ 2325 < b ∧ a + b = 2 * 2325 :=
  ⟨2311, 2339, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2326 (h3 : 2326 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2326 ∧ 2326 < b ∧ a + b = 2 * 2326 :=
  ⟨2311, 2341, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2327 (h3 : 2327 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2327 ∧ 2327 < b ∧ a + b = 2 * 2327 :=
  absurd (by decide) h3
private theorem exists_2328 (h3 : 2328 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2328 ∧ 2328 < b ∧ a + b = 2 * 2328 :=
  ⟨2309, 2347, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2329 (h3 : 2329 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2329 ∧ 2329 < b ∧ a + b = 2 * 2329 :=
  ⟨2311, 2347, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2330 (h3 : 2330 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2330 ∧ 2330 < b ∧ a + b = 2 * 2330 :=
  absurd (by decide) h3
private theorem exists_2331 (h3 : 2331 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2331 ∧ 2331 < b ∧ a + b = 2 * 2331 :=
  ⟨2311, 2351, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2332 (h3 : 2332 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2332 ∧ 2332 < b ∧ a + b = 2 * 2332 :=
  ⟨2293, 2371, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2333 (h3 : 2333 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2333 ∧ 2333 < b ∧ a + b = 2 * 2333 :=
  absurd (by decide) h3
private theorem exists_2334 (h3 : 2334 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2334 ∧ 2334 < b ∧ a + b = 2 * 2334 :=
  ⟨2311, 2357, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2335 (h3 : 2335 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2335 ∧ 2335 < b ∧ a + b = 2 * 2335 :=
  ⟨2293, 2377, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2336 (h3 : 2336 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2336 ∧ 2336 < b ∧ a + b = 2 * 2336 :=
  absurd (by decide) h3
private theorem exists_2337 (h3 : 2337 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2337 ∧ 2337 < b ∧ a + b = 2 * 2337 :=
  ⟨2333, 2341, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2338 (h3 : 2338 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2338 ∧ 2338 < b ∧ a + b = 2 * 2338 :=
  ⟨2293, 2383, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2339 (h3 : 2339 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2339 ∧ 2339 < b ∧ a + b = 2 * 2339 :=
  absurd (by decide) h3
private theorem exists_2340 (h3 : 2340 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2340 ∧ 2340 < b ∧ a + b = 2 * 2340 :=
  ⟨2339, 2341, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2341 (h3 : 2341 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2341 ∧ 2341 < b ∧ a + b = 2 * 2341 :=
  ⟨2311, 2371, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2342 (h3 : 2342 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2342 ∧ 2342 < b ∧ a + b = 2 * 2342 :=
  absurd (by decide) h3
private theorem exists_2343 (h3 : 2343 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2343 ∧ 2343 < b ∧ a + b = 2 * 2343 :=
  ⟨2339, 2347, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2344 (h3 : 2344 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2344 ∧ 2344 < b ∧ a + b = 2 * 2344 :=
  ⟨2341, 2347, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2345 (h3 : 2345 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2345 ∧ 2345 < b ∧ a + b = 2 * 2345 :=
  absurd (by decide) h3
private theorem exists_2346 (h3 : 2346 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2346 ∧ 2346 < b ∧ a + b = 2 * 2346 :=
  ⟨2341, 2351, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2347 (h3 : 2347 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2347 ∧ 2347 < b ∧ a + b = 2 * 2347 :=
  ⟨2311, 2383, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2348 (h3 : 2348 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2348 ∧ 2348 < b ∧ a + b = 2 * 2348 :=
  absurd (by decide) h3
private theorem exists_2349 (h3 : 2349 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2349 ∧ 2349 < b ∧ a + b = 2 * 2349 :=
  ⟨2347, 2351, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2350 (h3 : 2350 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2350 ∧ 2350 < b ∧ a + b = 2 * 2350 :=
  ⟨2311, 2389, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2351 (h3 : 2351 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2351 ∧ 2351 < b ∧ a + b = 2 * 2351 :=
  absurd (by decide) h3
private theorem exists_2352 (h3 : 2352 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2352 ∧ 2352 < b ∧ a + b = 2 * 2352 :=
  ⟨2347, 2357, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2353 (h3 : 2353 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2353 ∧ 2353 < b ∧ a + b = 2 * 2353 :=
  ⟨2269, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2354 (h3 : 2354 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2354 ∧ 2354 < b ∧ a + b = 2 * 2354 :=
  absurd (by decide) h3
private theorem exists_2355 (h3 : 2355 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2355 ∧ 2355 < b ∧ a + b = 2 * 2355 :=
  ⟨2339, 2371, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2356 (h3 : 2356 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2356 ∧ 2356 < b ∧ a + b = 2 * 2356 :=
  ⟨2341, 2371, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2357 (h3 : 2357 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2357 ∧ 2357 < b ∧ a + b = 2 * 2357 :=
  absurd (by decide) h3
private theorem exists_2358 (h3 : 2358 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2358 ∧ 2358 < b ∧ a + b = 2 * 2358 :=
  ⟨2339, 2377, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2359 (h3 : 2359 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2359 ∧ 2359 < b ∧ a + b = 2 * 2359 :=
  ⟨2347, 2371, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2360 (h3 : 2360 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2360 ∧ 2360 < b ∧ a + b = 2 * 2360 :=
  absurd (by decide) h3
private theorem exists_2361 (h3 : 2361 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2361 ∧ 2361 < b ∧ a + b = 2 * 2361 :=
  ⟨2351, 2371, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2362 (h3 : 2362 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2362 ∧ 2362 < b ∧ a + b = 2 * 2362 :=
  ⟨2347, 2377, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2363 (h3 : 2363 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2363 ∧ 2363 < b ∧ a + b = 2 * 2363 :=
  absurd (by decide) h3
private theorem exists_2364 (h3 : 2364 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2364 ∧ 2364 < b ∧ a + b = 2 * 2364 :=
  ⟨2357, 2371, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2365 (h3 : 2365 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2365 ∧ 2365 < b ∧ a + b = 2 * 2365 :=
  ⟨2347, 2383, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2366 (h3 : 2366 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2366 ∧ 2366 < b ∧ a + b = 2 * 2366 :=
  absurd (by decide) h3
private theorem exists_2367 (h3 : 2367 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2367 ∧ 2367 < b ∧ a + b = 2 * 2367 :=
  ⟨2357, 2377, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2368 (h3 : 2368 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2368 ∧ 2368 < b ∧ a + b = 2 * 2368 :=
  ⟨2347, 2389, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2369 (h3 : 2369 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2369 ∧ 2369 < b ∧ a + b = 2 * 2369 :=
  absurd (by decide) h3
private theorem exists_2370 (h3 : 2370 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2370 ∧ 2370 < b ∧ a + b = 2 * 2370 :=
  ⟨2357, 2383, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2371 (h3 : 2371 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2371 ∧ 2371 < b ∧ a + b = 2 * 2371 :=
  ⟨2269, 2473, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2372 (h3 : 2372 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2372 ∧ 2372 < b ∧ a + b = 2 * 2372 :=
  absurd (by decide) h3
private theorem exists_2373 (h3 : 2373 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2373 ∧ 2373 < b ∧ a + b = 2 * 2373 :=
  ⟨2357, 2389, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2374 (h3 : 2374 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2374 ∧ 2374 < b ∧ a + b = 2 * 2374 :=
  ⟨2371, 2377, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2375 (h3 : 2375 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2375 ∧ 2375 < b ∧ a + b = 2 * 2375 :=
  absurd (by decide) h3
private theorem exists_2376 (h3 : 2376 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2376 ∧ 2376 < b ∧ a + b = 2 * 2376 :=
  ⟨2371, 2381, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2377 (h3 : 2377 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2377 ∧ 2377 < b ∧ a + b = 2 * 2377 :=
  ⟨2371, 2383, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2378 (h3 : 2378 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2378 ∧ 2378 < b ∧ a + b = 2 * 2378 :=
  absurd (by decide) h3
private theorem exists_2379 (h3 : 2379 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2379 ∧ 2379 < b ∧ a + b = 2 * 2379 :=
  ⟨2377, 2381, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2380 (h3 : 2380 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2380 ∧ 2380 < b ∧ a + b = 2 * 2380 :=
  ⟨2377, 2383, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2381 (h3 : 2381 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2381 ∧ 2381 < b ∧ a + b = 2 * 2381 :=
  absurd (by decide) h3
private theorem exists_2382 (h3 : 2382 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2382 ∧ 2382 < b ∧ a + b = 2 * 2382 :=
  ⟨2381, 2383, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2383 (h3 : 2383 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2383 ∧ 2383 < b ∧ a + b = 2 * 2383 :=
  ⟨2377, 2389, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2384 (h3 : 2384 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2384 ∧ 2384 < b ∧ a + b = 2 * 2384 :=
  absurd (by decide) h3
private theorem exists_2385 (h3 : 2385 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2385 ∧ 2385 < b ∧ a + b = 2 * 2385 :=
  ⟨2381, 2389, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2386 (h3 : 2386 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2386 ∧ 2386 < b ∧ a + b = 2 * 2386 :=
  ⟨2383, 2389, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2387 (h3 : 2387 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2387 ∧ 2387 < b ∧ a + b = 2 * 2387 :=
  absurd (by decide) h3
private theorem exists_2388 (h3 : 2388 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2388 ∧ 2388 < b ∧ a + b = 2 * 2388 :=
  ⟨2383, 2393, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2389 (h3 : 2389 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2389 ∧ 2389 < b ∧ a + b = 2 * 2389 :=
  ⟨2341, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2390 (h3 : 2390 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2390 ∧ 2390 < b ∧ a + b = 2 * 2390 :=
  absurd (by decide) h3
private theorem exists_2391 (h3 : 2391 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2391 ∧ 2391 < b ∧ a + b = 2 * 2391 :=
  ⟨2389, 2393, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2392 (h3 : 2392 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2392 ∧ 2392 < b ∧ a + b = 2 * 2392 :=
  ⟨2347, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2393 (h3 : 2393 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2393 ∧ 2393 < b ∧ a + b = 2 * 2393 :=
  absurd (by decide) h3
private theorem exists_2394 (h3 : 2394 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2394 ∧ 2394 < b ∧ a + b = 2 * 2394 :=
  ⟨2389, 2399, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2395 (h3 : 2395 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2395 ∧ 2395 < b ∧ a + b = 2 * 2395 :=
  ⟨2287, 2503, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2396 (h3 : 2396 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2396 ∧ 2396 < b ∧ a + b = 2 * 2396 :=
  absurd (by decide) h3
private theorem exists_2397 (h3 : 2397 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2397 ∧ 2397 < b ∧ a + b = 2 * 2397 :=
  ⟨2383, 2411, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2398 (h3 : 2398 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2398 ∧ 2398 < b ∧ a + b = 2 * 2398 :=
  ⟨2293, 2503, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2399 (h3 : 2399 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2399 ∧ 2399 < b ∧ a + b = 2 * 2399 :=
  absurd (by decide) h3
private theorem exists_2400 (h3 : 2400 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2400 ∧ 2400 < b ∧ a + b = 2 * 2400 :=
  ⟨2389, 2411, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2401 (h3 : 2401 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2401 ∧ 2401 < b ∧ a + b = 2 * 2401 :=
  ⟨2281, 2521, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2402 (h3 : 2402 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2402 ∧ 2402 < b ∧ a + b = 2 * 2402 :=
  absurd (by decide) h3
private theorem exists_2403 (h3 : 2403 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2403 ∧ 2403 < b ∧ a + b = 2 * 2403 :=
  ⟨2389, 2417, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2404 (h3 : 2404 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2404 ∧ 2404 < b ∧ a + b = 2 * 2404 :=
  ⟨2371, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2405 (h3 : 2405 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2405 ∧ 2405 < b ∧ a + b = 2 * 2405 :=
  absurd (by decide) h3
private theorem exists_2406 (h3 : 2406 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2406 ∧ 2406 < b ∧ a + b = 2 * 2406 :=
  ⟨2389, 2423, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2407 (h3 : 2407 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2407 ∧ 2407 < b ∧ a + b = 2 * 2407 :=
  ⟨2377, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2408 (h3 : 2408 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2408 ∧ 2408 < b ∧ a + b = 2 * 2408 :=
  absurd (by decide) h3
private theorem exists_2409 (h3 : 2409 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2409 ∧ 2409 < b ∧ a + b = 2 * 2409 :=
  ⟨2381, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2410 (h3 : 2410 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2410 ∧ 2410 < b ∧ a + b = 2 * 2410 :=
  ⟨2383, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2411 (h3 : 2411 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2411 ∧ 2411 < b ∧ a + b = 2 * 2411 :=
  absurd (by decide) h3
private theorem exists_2412 (h3 : 2412 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2412 ∧ 2412 < b ∧ a + b = 2 * 2412 :=
  ⟨2383, 2441, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2413 (h3 : 2413 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2413 ∧ 2413 < b ∧ a + b = 2 * 2413 :=
  ⟨2389, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2414 (h3 : 2414 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2414 ∧ 2414 < b ∧ a + b = 2 * 2414 :=
  absurd (by decide) h3
private theorem exists_2415 (h3 : 2415 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2415 ∧ 2415 < b ∧ a + b = 2 * 2415 :=
  ⟨2393, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2416 (h3 : 2416 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2416 ∧ 2416 < b ∧ a + b = 2 * 2416 :=
  ⟨2311, 2521, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2417 (h3 : 2417 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2417 ∧ 2417 < b ∧ a + b = 2 * 2417 :=
  absurd (by decide) h3
private theorem exists_2418 (h3 : 2418 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2418 ∧ 2418 < b ∧ a + b = 2 * 2418 :=
  ⟨2399, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2419 (h3 : 2419 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2419 ∧ 2419 < b ∧ a + b = 2 * 2419 :=
  ⟨2371, 2467, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2420 (h3 : 2420 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2420 ∧ 2420 < b ∧ a + b = 2 * 2420 :=
  absurd (by decide) h3
private theorem exists_2421 (h3 : 2421 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2421 ∧ 2421 < b ∧ a + b = 2 * 2421 :=
  ⟨2383, 2459, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2422 (h3 : 2422 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2422 ∧ 2422 < b ∧ a + b = 2 * 2422 :=
  ⟨2377, 2467, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2423 (h3 : 2423 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2423 ∧ 2423 < b ∧ a + b = 2 * 2423 :=
  absurd (by decide) h3
private theorem exists_2424 (h3 : 2424 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2424 ∧ 2424 < b ∧ a + b = 2 * 2424 :=
  ⟨2411, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2425 (h3 : 2425 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2425 ∧ 2425 < b ∧ a + b = 2 * 2425 :=
  ⟨2383, 2467, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2426 (h3 : 2426 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2426 ∧ 2426 < b ∧ a + b = 2 * 2426 :=
  absurd (by decide) h3
private theorem exists_2427 (h3 : 2427 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2427 ∧ 2427 < b ∧ a + b = 2 * 2427 :=
  ⟨2417, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2428 (h3 : 2428 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2428 ∧ 2428 < b ∧ a + b = 2 * 2428 :=
  ⟨2389, 2467, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2429 (h3 : 2429 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2429 ∧ 2429 < b ∧ a + b = 2 * 2429 :=
  absurd (by decide) h3
private theorem exists_2430 (h3 : 2430 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2430 ∧ 2430 < b ∧ a + b = 2 * 2430 :=
  ⟨2423, 2437, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2431 (h3 : 2431 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2431 ∧ 2431 < b ∧ a + b = 2 * 2431 :=
  ⟨2389, 2473, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2432 (h3 : 2432 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2432 ∧ 2432 < b ∧ a + b = 2 * 2432 :=
  absurd (by decide) h3
private theorem exists_2433 (h3 : 2433 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2433 ∧ 2433 < b ∧ a + b = 2 * 2433 :=
  ⟨2399, 2467, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2434 (h3 : 2434 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2434 ∧ 2434 < b ∧ a + b = 2 * 2434 :=
  ⟨2347, 2521, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2435 (h3 : 2435 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2435 ∧ 2435 < b ∧ a + b = 2 * 2435 :=
  absurd (by decide) h3
private theorem exists_2436 (h3 : 2436 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2436 ∧ 2436 < b ∧ a + b = 2 * 2436 :=
  ⟨2399, 2473, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2437 (h3 : 2437 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2437 ∧ 2437 < b ∧ a + b = 2 * 2437 :=
  ⟨2371, 2503, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2438 (h3 : 2438 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2438 ∧ 2438 < b ∧ a + b = 2 * 2438 :=
  absurd (by decide) h3
private theorem exists_2439 (h3 : 2439 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2439 ∧ 2439 < b ∧ a + b = 2 * 2439 :=
  ⟨2437, 2441, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2440 (h3 : 2440 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2440 ∧ 2440 < b ∧ a + b = 2 * 2440 :=
  ⟨2377, 2503, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2441 (h3 : 2441 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2441 ∧ 2441 < b ∧ a + b = 2 * 2441 :=
  absurd (by decide) h3
private theorem exists_2442 (h3 : 2442 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2442 ∧ 2442 < b ∧ a + b = 2 * 2442 :=
  ⟨2437, 2447, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2443 (h3 : 2443 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2443 ∧ 2443 < b ∧ a + b = 2 * 2443 :=
  ⟨2383, 2503, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2444 (h3 : 2444 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2444 ∧ 2444 < b ∧ a + b = 2 * 2444 :=
  absurd (by decide) h3
private theorem exists_2445 (h3 : 2445 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2445 ∧ 2445 < b ∧ a + b = 2 * 2445 :=
  ⟨2423, 2467, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2446 (h3 : 2446 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2446 ∧ 2446 < b ∧ a + b = 2 * 2446 :=
  ⟨2389, 2503, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2447 (h3 : 2447 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2447 ∧ 2447 < b ∧ a + b = 2 * 2447 :=
  absurd (by decide) h3
private theorem exists_2448 (h3 : 2448 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2448 ∧ 2448 < b ∧ a + b = 2 * 2448 :=
  ⟨2437, 2459, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2449 (h3 : 2449 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2449 ∧ 2449 < b ∧ a + b = 2 * 2449 :=
  ⟨2377, 2521, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2450 (h3 : 2450 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2450 ∧ 2450 < b ∧ a + b = 2 * 2450 :=
  absurd (by decide) h3
private theorem exists_2451 (h3 : 2451 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2451 ∧ 2451 < b ∧ a + b = 2 * 2451 :=
  ⟨2399, 2503, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_2302_2326 (n : ℕ) (hlo : 2302 ≤ n) (hhi : n ≤ 2326) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2322 h0
  · exact exists_2323 h0
  · exact exists_2324 h0
  · exact exists_2325 h0
  · exact exists_2326 h0
private theorem block_2327_2351 (n : ℕ) (hlo : 2327 ≤ n) (hhi : n ≤ 2351) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2347 h0
  · exact exists_2348 h0
  · exact exists_2349 h0
  · exact exists_2350 h0
  · exact exists_2351 h0
private theorem block_2352_2376 (n : ℕ) (hlo : 2352 ≤ n) (hhi : n ≤ 2376) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2372 h0
  · exact exists_2373 h0
  · exact exists_2374 h0
  · exact exists_2375 h0
  · exact exists_2376 h0
private theorem block_2377_2401 (n : ℕ) (hlo : 2377 ≤ n) (hhi : n ≤ 2401) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2377 h0
  · exact exists_2378 h0
  · exact exists_2379 h0
  · exact exists_2380 h0
  · exact exists_2381 h0
  · exact exists_2382 h0
  · exact exists_2383 h0
  · exact exists_2384 h0
  · exact exists_2385 h0
  · exact exists_2386 h0
  · exact exists_2387 h0
  · exact exists_2388 h0
  · exact exists_2389 h0
  · exact exists_2390 h0
  · exact exists_2391 h0
  · exact exists_2392 h0
  · exact exists_2393 h0
  · exact exists_2394 h0
  · exact exists_2395 h0
  · exact exists_2396 h0
  · exact exists_2397 h0
  · exact exists_2398 h0
  · exact exists_2399 h0
  · exact exists_2400 h0
  · exact exists_2401 h0
private theorem block_2402_2426 (n : ℕ) (hlo : 2402 ≤ n) (hhi : n ≤ 2426) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2402 h0
  · exact exists_2403 h0
  · exact exists_2404 h0
  · exact exists_2405 h0
  · exact exists_2406 h0
  · exact exists_2407 h0
  · exact exists_2408 h0
  · exact exists_2409 h0
  · exact exists_2410 h0
  · exact exists_2411 h0
  · exact exists_2412 h0
  · exact exists_2413 h0
  · exact exists_2414 h0
  · exact exists_2415 h0
  · exact exists_2416 h0
  · exact exists_2417 h0
  · exact exists_2418 h0
  · exact exists_2419 h0
  · exact exists_2420 h0
  · exact exists_2421 h0
  · exact exists_2422 h0
  · exact exists_2423 h0
  · exact exists_2424 h0
  · exact exists_2425 h0
  · exact exists_2426 h0
private theorem block_2427_2451 (n : ℕ) (hlo : 2427 ≤ n) (hhi : n ≤ 2451) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2427 h0
  · exact exists_2428 h0
  · exact exists_2429 h0
  · exact exists_2430 h0
  · exact exists_2431 h0
  · exact exists_2432 h0
  · exact exists_2433 h0
  · exact exists_2434 h0
  · exact exists_2435 h0
  · exact exists_2436 h0
  · exact exists_2437 h0
  · exact exists_2438 h0
  · exact exists_2439 h0
  · exact exists_2440 h0
  · exact exists_2441 h0
  · exact exists_2442 h0
  · exact exists_2443 h0
  · exact exists_2444 h0
  · exact exists_2445 h0
  · exact exists_2446 h0
  · exact exists_2447 h0
  · exact exists_2448 h0
  · exact exists_2449 h0
  · exact exists_2450 h0
  · exact exists_2451 h0

private theorem of_range (n : ℕ) (hlo : 2302 ≤ n) (hN : n ≤ 2451) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  rcases Nat.lt_or_ge n 2327 with h2327 | h2327
  · exact block_2302_2326 n hlo (Nat.lt_succ_iff.mp h2327) h0
  rcases Nat.lt_or_ge n 2352 with h2352 | h2352
  · exact block_2327_2351 n h2327 (Nat.lt_succ_iff.mp h2352) h0
  rcases Nat.lt_or_ge n 2377 with h2377 | h2377
  · exact block_2352_2376 n h2352 (Nat.lt_succ_iff.mp h2377) h0
  rcases Nat.lt_or_ge n 2402 with h2402 | h2402
  · exact block_2377_2401 n h2377 (Nat.lt_succ_iff.mp h2402) h0
  rcases Nat.lt_or_ge n 2427 with h2427 | h2427
  · exact block_2402_2426 n h2402 (Nat.lt_succ_iff.mp h2427) h0
  exact block_2427_2451 n h2427 hN h0

def H1 : Prop := ∀ n : ℕ, 2301 < n → n ≤ 2451 → n % 3 ≠ 2 → ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

def H2 : Prop := ∀ n : ℕ, 2451 < n → n % 3 ≠ 2 → ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2302 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154723_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2451
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1
