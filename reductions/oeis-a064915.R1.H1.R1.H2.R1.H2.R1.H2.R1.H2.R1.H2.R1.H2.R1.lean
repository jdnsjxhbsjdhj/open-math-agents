import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2420 (cases in [2271, 2420]). -/

namespace OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2271 (ho : 2271 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2271 = p + q * 2 ^ 2 :=
  ⟨2251, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2272 (ho : 2272 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2272 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2273 (ho : 2273 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2273 = p + q * 2 ^ 2 :=
  ⟨2221, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 (ho : 2274 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2274 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2275 (ho : 2275 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2275 = p + q * 2 ^ 2 :=
  ⟨2267, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2276 (ho : 2276 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2276 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2277 (ho : 2277 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2277 = p + q * 2 ^ 2 :=
  ⟨2269, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2278 (ho : 2278 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2278 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2279 (ho : 2279 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2279 = p + q * 2 ^ 2 :=
  ⟨2267, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2280 (ho : 2280 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2280 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2281 (ho : 2281 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2281 = p + q * 2 ^ 2 :=
  ⟨2273, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 (ho : 2282 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2282 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2283 (ho : 2283 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2283 = p + q * 2 ^ 2 :=
  ⟨2239, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2284 (ho : 2284 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2284 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2285 (ho : 2285 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2285 = p + q * 2 ^ 2 :=
  ⟨2273, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2286 (ho : 2286 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2286 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2287 (ho : 2287 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2287 = p + q * 2 ^ 2 :=
  ⟨2267, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 (ho : 2288 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2288 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2289 (ho : 2289 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2289 = p + q * 2 ^ 2 :=
  ⟨2281, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2290 (ho : 2290 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2290 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2291 (ho : 2291 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2291 = p + q * 2 ^ 2 :=
  ⟨2239, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2292 (ho : 2292 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2292 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2293 (ho : 2293 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2293 = p + q * 2 ^ 2 :=
  ⟨2281, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 (ho : 2294 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2294 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2295 (ho : 2295 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2295 = p + q * 2 ^ 2 :=
  ⟨2287, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2296 (ho : 2296 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2296 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2297 (ho : 2297 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2297 = p + q * 2 ^ 2 :=
  ⟨2269, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 (ho : 2298 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2298 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2299 (ho : 2299 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2299 = p + q * 2 ^ 2 :=
  ⟨2287, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2300 (ho : 2300 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2300 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2301 (ho : 2301 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2301 = p + q * 2 ^ 2 :=
  ⟨2293, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2302 (ho : 2302 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2302 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2303 (ho : 2303 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2303 = p + q * 2 ^ 2 :=
  ⟨2251, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2304 (ho : 2304 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2304 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2305 (ho : 2305 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2305 = p + q * 2 ^ 2 :=
  ⟨2297, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2306 (ho : 2306 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2306 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2307 (ho : 2307 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2307 = p + q * 2 ^ 2 :=
  ⟨2287, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2308 (ho : 2308 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2308 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2309 (ho : 2309 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2309 = p + q * 2 ^ 2 :=
  ⟨2297, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2310 (ho : 2310 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2310 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2311 (ho : 2311 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2311 = p + q * 2 ^ 2 :=
  ⟨2267, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2312 (ho : 2312 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2312 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2313 (ho : 2313 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2313 = p + q * 2 ^ 2 :=
  ⟨2293, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2314 (ho : 2314 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2314 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2315 (ho : 2315 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2315 = p + q * 2 ^ 2 :=
  ⟨2287, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2316 (ho : 2316 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2316 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2317 (ho : 2317 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2317 = p + q * 2 ^ 2 :=
  ⟨2309, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2318 (ho : 2318 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2318 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2319 (ho : 2319 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2319 = p + q * 2 ^ 2 :=
  ⟨2311, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2320 (ho : 2320 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2320 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2321 (ho : 2321 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2321 = p + q * 2 ^ 2 :=
  ⟨2309, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2322 (ho : 2322 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2322 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2323 (ho : 2323 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2323 = p + q * 2 ^ 2 :=
  ⟨2311, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2324 (ho : 2324 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2324 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2325 (ho : 2325 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2325 = p + q * 2 ^ 2 :=
  ⟨2297, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2326 (ho : 2326 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2326 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2327 (ho : 2327 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2327 = p + q * 2 ^ 2 :=
  ⟨2251, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2328 (ho : 2328 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2328 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2329 (ho : 2329 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2329 = p + q * 2 ^ 2 :=
  ⟨2309, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2330 (ho : 2330 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2330 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2331 (ho : 2331 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2331 = p + q * 2 ^ 2 :=
  ⟨2311, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2332 (ho : 2332 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2332 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2333 (ho : 2333 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2333 = p + q * 2 ^ 2 :=
  ⟨2281, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2334 (ho : 2334 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2334 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2335 (ho : 2335 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2335 = p + q * 2 ^ 2 :=
  ⟨2267, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2336 (ho : 2336 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2336 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2337 (ho : 2337 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2337 = p + q * 2 ^ 2 :=
  ⟨2309, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2338 (ho : 2338 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2338 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2339 (ho : 2339 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2339 = p + q * 2 ^ 2 :=
  ⟨2311, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2340 (ho : 2340 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2340 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2341 (ho : 2341 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2341 = p + q * 2 ^ 2 :=
  ⟨2333, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2342 (ho : 2342 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2342 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2343 (ho : 2343 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2343 = p + q * 2 ^ 2 :=
  ⟨2267, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2344 (ho : 2344 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2344 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2345 (ho : 2345 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2345 = p + q * 2 ^ 2 :=
  ⟨2333, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2346 (ho : 2346 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2346 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2347 (ho : 2347 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2347 = p + q * 2 ^ 2 :=
  ⟨2339, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2348 (ho : 2348 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2348 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2349 (ho : 2349 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2349 = p + q * 2 ^ 2 :=
  ⟨2341, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2350 (ho : 2350 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2350 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2351 (ho : 2351 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2351 = p + q * 2 ^ 2 :=
  ⟨2339, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2352 (ho : 2352 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2352 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2353 (ho : 2353 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2353 = p + q * 2 ^ 2 :=
  ⟨2341, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2354 (ho : 2354 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2354 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2355 (ho : 2355 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2355 = p + q * 2 ^ 2 :=
  ⟨2347, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2356 (ho : 2356 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2356 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2357 (ho : 2357 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2357 = p + q * 2 ^ 2 :=
  ⟨2281, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2358 (ho : 2358 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2358 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2359 (ho : 2359 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2359 = p + q * 2 ^ 2 :=
  ⟨2351, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2360 (ho : 2360 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2360 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2361 (ho : 2361 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2361 = p + q * 2 ^ 2 :=
  ⟨2341, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2362 (ho : 2362 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2362 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2363 (ho : 2363 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2363 = p + q * 2 ^ 2 :=
  ⟨2351, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2364 (ho : 2364 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2364 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2365 (ho : 2365 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2365 = p + q * 2 ^ 2 :=
  ⟨2357, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2366 (ho : 2366 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2366 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2367 (ho : 2367 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2367 = p + q * 2 ^ 2 :=
  ⟨2347, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2368 (ho : 2368 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2368 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2369 (ho : 2369 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2369 = p + q * 2 ^ 2 :=
  ⟨2357, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2370 (ho : 2370 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2370 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2371 (ho : 2371 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2371 = p + q * 2 ^ 2 :=
  ⟨2351, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2372 (ho : 2372 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2372 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2373 (ho : 2373 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2373 = p + q * 2 ^ 2 :=
  ⟨2297, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2374 (ho : 2374 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2374 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2375 (ho : 2375 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2375 = p + q * 2 ^ 2 :=
  ⟨2347, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2376 (ho : 2376 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2376 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2377 (ho : 2377 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2377 = p + q * 2 ^ 2 :=
  ⟨2357, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2378 (ho : 2378 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2378 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2379 (ho : 2379 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2379 = p + q * 2 ^ 2 :=
  ⟨2371, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2380 (ho : 2380 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2380 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2381 (ho : 2381 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2381 = p + q * 2 ^ 2 :=
  ⟨2137, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2382 (ho : 2382 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2382 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2383 (ho : 2383 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2383 = p + q * 2 ^ 2 :=
  ⟨2371, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2384 (ho : 2384 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2384 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2385 (ho : 2385 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2385 = p + q * 2 ^ 2 :=
  ⟨2377, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2386 (ho : 2386 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2386 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2387 (ho : 2387 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2387 = p + q * 2 ^ 2 :=
  ⟨2311, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2388 (ho : 2388 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2388 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2389 (ho : 2389 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2389 = p + q * 2 ^ 2 :=
  ⟨2381, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2390 (ho : 2390 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2390 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2391 (ho : 2391 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2391 = p + q * 2 ^ 2 :=
  ⟨2383, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2392 (ho : 2392 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2392 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2393 (ho : 2393 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2393 = p + q * 2 ^ 2 :=
  ⟨2381, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2394 (ho : 2394 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2394 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2395 (ho : 2395 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2395 = p + q * 2 ^ 2 :=
  ⟨2383, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2396 (ho : 2396 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2396 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2397 (ho : 2397 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2397 = p + q * 2 ^ 2 :=
  ⟨2389, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2398 (ho : 2398 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2398 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2399 (ho : 2399 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2399 = p + q * 2 ^ 2 :=
  ⟨2371, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2400 (ho : 2400 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2400 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2401 (ho : 2401 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2401 = p + q * 2 ^ 2 :=
  ⟨2393, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2402 (ho : 2402 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2402 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2403 (ho : 2403 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2403 = p + q * 2 ^ 2 :=
  ⟨2383, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2404 (ho : 2404 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2404 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2405 (ho : 2405 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2405 = p + q * 2 ^ 2 :=
  ⟨2393, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2406 (ho : 2406 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2406 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2407 (ho : 2407 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2407 = p + q * 2 ^ 2 :=
  ⟨2399, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2408 (ho : 2408 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2408 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2409 (ho : 2409 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2409 = p + q * 2 ^ 2 :=
  ⟨2389, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2410 (ho : 2410 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2410 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2411 (ho : 2411 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2411 = p + q * 2 ^ 2 :=
  ⟨2399, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2412 (ho : 2412 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2412 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2413 (ho : 2413 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2413 = p + q * 2 ^ 2 :=
  ⟨2393, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2414 (ho : 2414 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2414 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2415 (ho : 2415 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2415 = p + q * 2 ^ 2 :=
  ⟨2371, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2416 (ho : 2416 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2416 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2417 (ho : 2417 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2417 = p + q * 2 ^ 2 :=
  ⟨2389, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2418 (ho : 2418 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2418 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2419 (ho : 2419 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2419 = p + q * 2 ^ 2 :=
  ⟨2411, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2420 (ho : 2420 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2420 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)

private theorem block_2271_2295 (n : ℕ) (hlo : 2271 ≤ n) (hhi : n ≤ 2295) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2271 h0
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
private theorem block_2296_2320 (n : ℕ) (hlo : 2296 ≤ n) (hhi : n ≤ 2320) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2296 h0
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
private theorem block_2321_2345 (n : ℕ) (hlo : 2321 ≤ n) (hhi : n ≤ 2345) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2321 h0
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
private theorem block_2346_2370 (n : ℕ) (hlo : 2346 ≤ n) (hhi : n ≤ 2370) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2346 h0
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
private theorem block_2371_2395 (n : ℕ) (hlo : 2371 ≤ n) (hhi : n ≤ 2395) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2371 h0
  · exact exists_2372 h0
  · exact exists_2373 h0
  · exact exists_2374 h0
  · exact exists_2375 h0
  · exact exists_2376 h0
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
private theorem block_2396_2420 (n : ℕ) (hlo : 2396 ≤ n) (hhi : n ≤ 2420) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2396 h0
  · exact exists_2397 h0
  · exact exists_2398 h0
  · exact exists_2399 h0
  · exact exists_2400 h0
  · exact exists_2401 h0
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

private theorem of_range (n : ℕ) (hlo : 2271 ≤ n) (hN : n ≤ 2420) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  rcases Nat.lt_or_ge n 2296 with h2296 | h2296
  · exact block_2271_2295 n hlo (Nat.lt_succ_iff.mp h2296) h0
  rcases Nat.lt_or_ge n 2321 with h2321 | h2321
  · exact block_2296_2320 n h2296 (Nat.lt_succ_iff.mp h2321) h0
  rcases Nat.lt_or_ge n 2346 with h2346 | h2346
  · exact block_2321_2345 n h2321 (Nat.lt_succ_iff.mp h2346) h0
  rcases Nat.lt_or_ge n 2371 with h2371 | h2371
  · exact block_2346_2370 n h2346 (Nat.lt_succ_iff.mp h2371) h0
  rcases Nat.lt_or_ge n 2396 with h2396 | h2396
  · exact block_2371_2395 n h2371 (Nat.lt_succ_iff.mp h2396) h0
  exact block_2396_2420 n h2396 hN h0

def H1 : Prop := ∀ n : ℕ, 2270 < n → n ≤ 2420 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

def H2 : Prop := ∀ n : ℕ, 2420 < n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2271 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2420
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
