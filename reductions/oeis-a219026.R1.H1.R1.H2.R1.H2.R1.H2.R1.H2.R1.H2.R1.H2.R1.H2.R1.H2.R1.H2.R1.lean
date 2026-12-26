import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219026.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2500 (cases in [2351, 2500]). -/

namespace OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2351 (ho : Odd 2351) : ∃ p : ℕ, p ≤ 2351 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2351 - p) ∧ Nat.Prime (2 * 2351 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2352 (ho : Odd 2352) : ∃ p : ℕ, p ≤ 2352 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2352 - p) ∧ Nat.Prime (2 * 2352 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2353 (ho : Odd 2353) : ∃ p : ℕ, p ≤ 2353 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2353 - p) ∧ Nat.Prime (2 * 2353 + p - 2) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2354 (ho : Odd 2354) : ∃ p : ℕ, p ≤ 2354 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2354 - p) ∧ Nat.Prime (2 * 2354 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2355 (ho : Odd 2355) : ∃ p : ℕ, p ≤ 2355 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2355 - p) ∧ Nat.Prime (2 * 2355 + p - 2) :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2356 (ho : Odd 2356) : ∃ p : ℕ, p ≤ 2356 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2356 - p) ∧ Nat.Prime (2 * 2356 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2357 (ho : Odd 2357) : ∃ p : ℕ, p ≤ 2357 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2357 - p) ∧ Nat.Prime (2 * 2357 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2358 (ho : Odd 2358) : ∃ p : ℕ, p ≤ 2358 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2358 - p) ∧ Nat.Prime (2 * 2358 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2359 (ho : Odd 2359) : ∃ p : ℕ, p ≤ 2359 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2359 - p) ∧ Nat.Prime (2 * 2359 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2360 (ho : Odd 2360) : ∃ p : ℕ, p ≤ 2360 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2360 - p) ∧ Nat.Prime (2 * 2360 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2361 (ho : Odd 2361) : ∃ p : ℕ, p ≤ 2361 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2361 - p) ∧ Nat.Prime (2 * 2361 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2362 (ho : Odd 2362) : ∃ p : ℕ, p ≤ 2362 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2362 - p) ∧ Nat.Prime (2 * 2362 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2363 (ho : Odd 2363) : ∃ p : ℕ, p ≤ 2363 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2363 - p) ∧ Nat.Prime (2 * 2363 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2364 (ho : Odd 2364) : ∃ p : ℕ, p ≤ 2364 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2364 - p) ∧ Nat.Prime (2 * 2364 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2365 (ho : Odd 2365) : ∃ p : ℕ, p ≤ 2365 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2365 - p) ∧ Nat.Prime (2 * 2365 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2366 (ho : Odd 2366) : ∃ p : ℕ, p ≤ 2366 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2366 - p) ∧ Nat.Prime (2 * 2366 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2367 (ho : Odd 2367) : ∃ p : ℕ, p ≤ 2367 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2367 - p) ∧ Nat.Prime (2 * 2367 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2368 (ho : Odd 2368) : ∃ p : ℕ, p ≤ 2368 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2368 - p) ∧ Nat.Prime (2 * 2368 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2369 (ho : Odd 2369) : ∃ p : ℕ, p ≤ 2369 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2369 - p) ∧ Nat.Prime (2 * 2369 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2370 (ho : Odd 2370) : ∃ p : ℕ, p ≤ 2370 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2370 - p) ∧ Nat.Prime (2 * 2370 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2371 (ho : Odd 2371) : ∃ p : ℕ, p ≤ 2371 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2371 - p) ∧ Nat.Prime (2 * 2371 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2372 (ho : Odd 2372) : ∃ p : ℕ, p ≤ 2372 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2372 - p) ∧ Nat.Prime (2 * 2372 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2373 (ho : Odd 2373) : ∃ p : ℕ, p ≤ 2373 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2373 - p) ∧ Nat.Prime (2 * 2373 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2374 (ho : Odd 2374) : ∃ p : ℕ, p ≤ 2374 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2374 - p) ∧ Nat.Prime (2 * 2374 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2375 (ho : Odd 2375) : ∃ p : ℕ, p ≤ 2375 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2375 - p) ∧ Nat.Prime (2 * 2375 + p - 2) :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2376 (ho : Odd 2376) : ∃ p : ℕ, p ≤ 2376 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2376 - p) ∧ Nat.Prime (2 * 2376 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2377 (ho : Odd 2377) : ∃ p : ℕ, p ≤ 2377 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2377 - p) ∧ Nat.Prime (2 * 2377 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2378 (ho : Odd 2378) : ∃ p : ℕ, p ≤ 2378 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2378 - p) ∧ Nat.Prime (2 * 2378 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2379 (ho : Odd 2379) : ∃ p : ℕ, p ≤ 2379 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2379 - p) ∧ Nat.Prime (2 * 2379 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2380 (ho : Odd 2380) : ∃ p : ℕ, p ≤ 2380 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2380 - p) ∧ Nat.Prime (2 * 2380 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2381 (ho : Odd 2381) : ∃ p : ℕ, p ≤ 2381 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2381 - p) ∧ Nat.Prime (2 * 2381 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2382 (ho : Odd 2382) : ∃ p : ℕ, p ≤ 2382 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2382 - p) ∧ Nat.Prime (2 * 2382 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2383 (ho : Odd 2383) : ∃ p : ℕ, p ≤ 2383 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2383 - p) ∧ Nat.Prime (2 * 2383 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2384 (ho : Odd 2384) : ∃ p : ℕ, p ≤ 2384 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2384 - p) ∧ Nat.Prime (2 * 2384 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2385 (ho : Odd 2385) : ∃ p : ℕ, p ≤ 2385 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2385 - p) ∧ Nat.Prime (2 * 2385 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2386 (ho : Odd 2386) : ∃ p : ℕ, p ≤ 2386 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2386 - p) ∧ Nat.Prime (2 * 2386 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2387 (ho : Odd 2387) : ∃ p : ℕ, p ≤ 2387 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2387 - p) ∧ Nat.Prime (2 * 2387 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2388 (ho : Odd 2388) : ∃ p : ℕ, p ≤ 2388 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2388 - p) ∧ Nat.Prime (2 * 2388 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2389 (ho : Odd 2389) : ∃ p : ℕ, p ≤ 2389 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2389 - p) ∧ Nat.Prime (2 * 2389 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2390 (ho : Odd 2390) : ∃ p : ℕ, p ≤ 2390 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2390 - p) ∧ Nat.Prime (2 * 2390 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2391 (ho : Odd 2391) : ∃ p : ℕ, p ≤ 2391 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2391 - p) ∧ Nat.Prime (2 * 2391 + p - 2) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2392 (ho : Odd 2392) : ∃ p : ℕ, p ≤ 2392 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2392 - p) ∧ Nat.Prime (2 * 2392 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2393 (ho : Odd 2393) : ∃ p : ℕ, p ≤ 2393 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2393 - p) ∧ Nat.Prime (2 * 2393 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2394 (ho : Odd 2394) : ∃ p : ℕ, p ≤ 2394 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2394 - p) ∧ Nat.Prime (2 * 2394 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2395 (ho : Odd 2395) : ∃ p : ℕ, p ≤ 2395 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2395 - p) ∧ Nat.Prime (2 * 2395 + p - 2) :=
  ⟨199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2396 (ho : Odd 2396) : ∃ p : ℕ, p ≤ 2396 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2396 - p) ∧ Nat.Prime (2 * 2396 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2397 (ho : Odd 2397) : ∃ p : ℕ, p ≤ 2397 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2397 - p) ∧ Nat.Prime (2 * 2397 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2398 (ho : Odd 2398) : ∃ p : ℕ, p ≤ 2398 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2398 - p) ∧ Nat.Prime (2 * 2398 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2399 (ho : Odd 2399) : ∃ p : ℕ, p ≤ 2399 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2399 - p) ∧ Nat.Prime (2 * 2399 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2400 (ho : Odd 2400) : ∃ p : ℕ, p ≤ 2400 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2400 - p) ∧ Nat.Prime (2 * 2400 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2401 (ho : Odd 2401) : ∃ p : ℕ, p ≤ 2401 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2401 - p) ∧ Nat.Prime (2 * 2401 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2402 (ho : Odd 2402) : ∃ p : ℕ, p ≤ 2402 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2402 - p) ∧ Nat.Prime (2 * 2402 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2403 (ho : Odd 2403) : ∃ p : ℕ, p ≤ 2403 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2403 - p) ∧ Nat.Prime (2 * 2403 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2404 (ho : Odd 2404) : ∃ p : ℕ, p ≤ 2404 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2404 - p) ∧ Nat.Prime (2 * 2404 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2405 (ho : Odd 2405) : ∃ p : ℕ, p ≤ 2405 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2405 - p) ∧ Nat.Prime (2 * 2405 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2406 (ho : Odd 2406) : ∃ p : ℕ, p ≤ 2406 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2406 - p) ∧ Nat.Prime (2 * 2406 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2407 (ho : Odd 2407) : ∃ p : ℕ, p ≤ 2407 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2407 - p) ∧ Nat.Prime (2 * 2407 + p - 2) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2408 (ho : Odd 2408) : ∃ p : ℕ, p ≤ 2408 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2408 - p) ∧ Nat.Prime (2 * 2408 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2409 (ho : Odd 2409) : ∃ p : ℕ, p ≤ 2409 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2409 - p) ∧ Nat.Prime (2 * 2409 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2410 (ho : Odd 2410) : ∃ p : ℕ, p ≤ 2410 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2410 - p) ∧ Nat.Prime (2 * 2410 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2411 (ho : Odd 2411) : ∃ p : ℕ, p ≤ 2411 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2411 - p) ∧ Nat.Prime (2 * 2411 + p - 2) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2412 (ho : Odd 2412) : ∃ p : ℕ, p ≤ 2412 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2412 - p) ∧ Nat.Prime (2 * 2412 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2413 (ho : Odd 2413) : ∃ p : ℕ, p ≤ 2413 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2413 - p) ∧ Nat.Prime (2 * 2413 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2414 (ho : Odd 2414) : ∃ p : ℕ, p ≤ 2414 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2414 - p) ∧ Nat.Prime (2 * 2414 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2415 (ho : Odd 2415) : ∃ p : ℕ, p ≤ 2415 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2415 - p) ∧ Nat.Prime (2 * 2415 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2416 (ho : Odd 2416) : ∃ p : ℕ, p ≤ 2416 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2416 - p) ∧ Nat.Prime (2 * 2416 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2417 (ho : Odd 2417) : ∃ p : ℕ, p ≤ 2417 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2417 - p) ∧ Nat.Prime (2 * 2417 + p - 2) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2418 (ho : Odd 2418) : ∃ p : ℕ, p ≤ 2418 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2418 - p) ∧ Nat.Prime (2 * 2418 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2419 (ho : Odd 2419) : ∃ p : ℕ, p ≤ 2419 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2419 - p) ∧ Nat.Prime (2 * 2419 + p - 2) :=
  ⟨241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2420 (ho : Odd 2420) : ∃ p : ℕ, p ≤ 2420 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2420 - p) ∧ Nat.Prime (2 * 2420 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2421 (ho : Odd 2421) : ∃ p : ℕ, p ≤ 2421 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2421 - p) ∧ Nat.Prime (2 * 2421 + p - 2) :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2422 (ho : Odd 2422) : ∃ p : ℕ, p ≤ 2422 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2422 - p) ∧ Nat.Prime (2 * 2422 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2423 (ho : Odd 2423) : ∃ p : ℕ, p ≤ 2423 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2423 - p) ∧ Nat.Prime (2 * 2423 + p - 2) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2424 (ho : Odd 2424) : ∃ p : ℕ, p ≤ 2424 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2424 - p) ∧ Nat.Prime (2 * 2424 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2425 (ho : Odd 2425) : ∃ p : ℕ, p ≤ 2425 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2425 - p) ∧ Nat.Prime (2 * 2425 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2426 (ho : Odd 2426) : ∃ p : ℕ, p ≤ 2426 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2426 - p) ∧ Nat.Prime (2 * 2426 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2427 (ho : Odd 2427) : ∃ p : ℕ, p ≤ 2427 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2427 - p) ∧ Nat.Prime (2 * 2427 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2428 (ho : Odd 2428) : ∃ p : ℕ, p ≤ 2428 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2428 - p) ∧ Nat.Prime (2 * 2428 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2429 (ho : Odd 2429) : ∃ p : ℕ, p ≤ 2429 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2429 - p) ∧ Nat.Prime (2 * 2429 + p - 2) :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2430 (ho : Odd 2430) : ∃ p : ℕ, p ≤ 2430 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2430 - p) ∧ Nat.Prime (2 * 2430 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2431 (ho : Odd 2431) : ∃ p : ℕ, p ≤ 2431 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2431 - p) ∧ Nat.Prime (2 * 2431 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2432 (ho : Odd 2432) : ∃ p : ℕ, p ≤ 2432 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2432 - p) ∧ Nat.Prime (2 * 2432 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2433 (ho : Odd 2433) : ∃ p : ℕ, p ≤ 2433 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2433 - p) ∧ Nat.Prime (2 * 2433 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2434 (ho : Odd 2434) : ∃ p : ℕ, p ≤ 2434 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2434 - p) ∧ Nat.Prime (2 * 2434 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2435 (ho : Odd 2435) : ∃ p : ℕ, p ≤ 2435 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2435 - p) ∧ Nat.Prime (2 * 2435 + p - 2) :=
  ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2436 (ho : Odd 2436) : ∃ p : ℕ, p ≤ 2436 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2436 - p) ∧ Nat.Prime (2 * 2436 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2437 (ho : Odd 2437) : ∃ p : ℕ, p ≤ 2437 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2437 - p) ∧ Nat.Prime (2 * 2437 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2438 (ho : Odd 2438) : ∃ p : ℕ, p ≤ 2438 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2438 - p) ∧ Nat.Prime (2 * 2438 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2439 (ho : Odd 2439) : ∃ p : ℕ, p ≤ 2439 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2439 - p) ∧ Nat.Prime (2 * 2439 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2440 (ho : Odd 2440) : ∃ p : ℕ, p ≤ 2440 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2440 - p) ∧ Nat.Prime (2 * 2440 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2441 (ho : Odd 2441) : ∃ p : ℕ, p ≤ 2441 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2441 - p) ∧ Nat.Prime (2 * 2441 + p - 2) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2442 (ho : Odd 2442) : ∃ p : ℕ, p ≤ 2442 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2442 - p) ∧ Nat.Prime (2 * 2442 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2443 (ho : Odd 2443) : ∃ p : ℕ, p ≤ 2443 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2443 - p) ∧ Nat.Prime (2 * 2443 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2444 (ho : Odd 2444) : ∃ p : ℕ, p ≤ 2444 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2444 - p) ∧ Nat.Prime (2 * 2444 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2445 (ho : Odd 2445) : ∃ p : ℕ, p ≤ 2445 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2445 - p) ∧ Nat.Prime (2 * 2445 + p - 2) :=
  ⟨199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2446 (ho : Odd 2446) : ∃ p : ℕ, p ≤ 2446 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2446 - p) ∧ Nat.Prime (2 * 2446 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2447 (ho : Odd 2447) : ∃ p : ℕ, p ≤ 2447 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2447 - p) ∧ Nat.Prime (2 * 2447 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2448 (ho : Odd 2448) : ∃ p : ℕ, p ≤ 2448 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2448 - p) ∧ Nat.Prime (2 * 2448 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2449 (ho : Odd 2449) : ∃ p : ℕ, p ≤ 2449 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2449 - p) ∧ Nat.Prime (2 * 2449 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2450 (ho : Odd 2450) : ∃ p : ℕ, p ≤ 2450 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2450 - p) ∧ Nat.Prime (2 * 2450 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2451 (ho : Odd 2451) : ∃ p : ℕ, p ≤ 2451 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2451 - p) ∧ Nat.Prime (2 * 2451 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2452 (ho : Odd 2452) : ∃ p : ℕ, p ≤ 2452 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2452 - p) ∧ Nat.Prime (2 * 2452 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2453 (ho : Odd 2453) : ∃ p : ℕ, p ≤ 2453 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2453 - p) ∧ Nat.Prime (2 * 2453 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2454 (ho : Odd 2454) : ∃ p : ℕ, p ≤ 2454 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2454 - p) ∧ Nat.Prime (2 * 2454 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2455 (ho : Odd 2455) : ∃ p : ℕ, p ≤ 2455 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2455 - p) ∧ Nat.Prime (2 * 2455 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2456 (ho : Odd 2456) : ∃ p : ℕ, p ≤ 2456 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2456 - p) ∧ Nat.Prime (2 * 2456 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2457 (ho : Odd 2457) : ∃ p : ℕ, p ≤ 2457 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2457 - p) ∧ Nat.Prime (2 * 2457 + p - 2) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2458 (ho : Odd 2458) : ∃ p : ℕ, p ≤ 2458 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2458 - p) ∧ Nat.Prime (2 * 2458 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2459 (ho : Odd 2459) : ∃ p : ℕ, p ≤ 2459 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2459 - p) ∧ Nat.Prime (2 * 2459 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2460 (ho : Odd 2460) : ∃ p : ℕ, p ≤ 2460 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2460 - p) ∧ Nat.Prime (2 * 2460 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2461 (ho : Odd 2461) : ∃ p : ℕ, p ≤ 2461 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2461 - p) ∧ Nat.Prime (2 * 2461 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2462 (ho : Odd 2462) : ∃ p : ℕ, p ≤ 2462 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2462 - p) ∧ Nat.Prime (2 * 2462 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2463 (ho : Odd 2463) : ∃ p : ℕ, p ≤ 2463 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2463 - p) ∧ Nat.Prime (2 * 2463 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2464 (ho : Odd 2464) : ∃ p : ℕ, p ≤ 2464 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2464 - p) ∧ Nat.Prime (2 * 2464 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2465 (ho : Odd 2465) : ∃ p : ℕ, p ≤ 2465 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2465 - p) ∧ Nat.Prime (2 * 2465 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2466 (ho : Odd 2466) : ∃ p : ℕ, p ≤ 2466 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2466 - p) ∧ Nat.Prime (2 * 2466 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2467 (ho : Odd 2467) : ∃ p : ℕ, p ≤ 2467 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2467 - p) ∧ Nat.Prime (2 * 2467 + p - 2) :=
  ⟨277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2468 (ho : Odd 2468) : ∃ p : ℕ, p ≤ 2468 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2468 - p) ∧ Nat.Prime (2 * 2468 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2469 (ho : Odd 2469) : ∃ p : ℕ, p ≤ 2469 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2469 - p) ∧ Nat.Prime (2 * 2469 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2470 (ho : Odd 2470) : ∃ p : ℕ, p ≤ 2470 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2470 - p) ∧ Nat.Prime (2 * 2470 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2471 (ho : Odd 2471) : ∃ p : ℕ, p ≤ 2471 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2471 - p) ∧ Nat.Prime (2 * 2471 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2472 (ho : Odd 2472) : ∃ p : ℕ, p ≤ 2472 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2472 - p) ∧ Nat.Prime (2 * 2472 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2473 (ho : Odd 2473) : ∃ p : ℕ, p ≤ 2473 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2473 - p) ∧ Nat.Prime (2 * 2473 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2474 (ho : Odd 2474) : ∃ p : ℕ, p ≤ 2474 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2474 - p) ∧ Nat.Prime (2 * 2474 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2475 (ho : Odd 2475) : ∃ p : ℕ, p ≤ 2475 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2475 - p) ∧ Nat.Prime (2 * 2475 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2476 (ho : Odd 2476) : ∃ p : ℕ, p ≤ 2476 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2476 - p) ∧ Nat.Prime (2 * 2476 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2477 (ho : Odd 2477) : ∃ p : ℕ, p ≤ 2477 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2477 - p) ∧ Nat.Prime (2 * 2477 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2478 (ho : Odd 2478) : ∃ p : ℕ, p ≤ 2478 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2478 - p) ∧ Nat.Prime (2 * 2478 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2479 (ho : Odd 2479) : ∃ p : ℕ, p ≤ 2479 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2479 - p) ∧ Nat.Prime (2 * 2479 + p - 2) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2480 (ho : Odd 2480) : ∃ p : ℕ, p ≤ 2480 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2480 - p) ∧ Nat.Prime (2 * 2480 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2481 (ho : Odd 2481) : ∃ p : ℕ, p ≤ 2481 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2481 - p) ∧ Nat.Prime (2 * 2481 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2482 (ho : Odd 2482) : ∃ p : ℕ, p ≤ 2482 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2482 - p) ∧ Nat.Prime (2 * 2482 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2483 (ho : Odd 2483) : ∃ p : ℕ, p ≤ 2483 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2483 - p) ∧ Nat.Prime (2 * 2483 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2484 (ho : Odd 2484) : ∃ p : ℕ, p ≤ 2484 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2484 - p) ∧ Nat.Prime (2 * 2484 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2485 (ho : Odd 2485) : ∃ p : ℕ, p ≤ 2485 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2485 - p) ∧ Nat.Prime (2 * 2485 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2486 (ho : Odd 2486) : ∃ p : ℕ, p ≤ 2486 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2486 - p) ∧ Nat.Prime (2 * 2486 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2487 (ho : Odd 2487) : ∃ p : ℕ, p ≤ 2487 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2487 - p) ∧ Nat.Prime (2 * 2487 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2488 (ho : Odd 2488) : ∃ p : ℕ, p ≤ 2488 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2488 - p) ∧ Nat.Prime (2 * 2488 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2489 (ho : Odd 2489) : ∃ p : ℕ, p ≤ 2489 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2489 - p) ∧ Nat.Prime (2 * 2489 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2490 (ho : Odd 2490) : ∃ p : ℕ, p ≤ 2490 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2490 - p) ∧ Nat.Prime (2 * 2490 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2491 (ho : Odd 2491) : ∃ p : ℕ, p ≤ 2491 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2491 - p) ∧ Nat.Prime (2 * 2491 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2492 (ho : Odd 2492) : ∃ p : ℕ, p ≤ 2492 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2492 - p) ∧ Nat.Prime (2 * 2492 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2493 (ho : Odd 2493) : ∃ p : ℕ, p ≤ 2493 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2493 - p) ∧ Nat.Prime (2 * 2493 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2494 (ho : Odd 2494) : ∃ p : ℕ, p ≤ 2494 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2494 - p) ∧ Nat.Prime (2 * 2494 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2495 (ho : Odd 2495) : ∃ p : ℕ, p ≤ 2495 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2495 - p) ∧ Nat.Prime (2 * 2495 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2496 (ho : Odd 2496) : ∃ p : ℕ, p ≤ 2496 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2496 - p) ∧ Nat.Prime (2 * 2496 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2497 (ho : Odd 2497) : ∃ p : ℕ, p ≤ 2497 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2497 - p) ∧ Nat.Prime (2 * 2497 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2498 (ho : Odd 2498) : ∃ p : ℕ, p ≤ 2498 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2498 - p) ∧ Nat.Prime (2 * 2498 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2499 (ho : Odd 2499) : ∃ p : ℕ, p ≤ 2499 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2499 - p) ∧ Nat.Prime (2 * 2499 + p - 2) :=
  ⟨277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2500 (ho : Odd 2500) : ∃ p : ℕ, p ≤ 2500 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2500 - p) ∧ Nat.Prime (2 * 2500 + p - 2) :=
  by exact absurd ho (by decide)

private theorem block_2351_2375 (n : ℕ) (hlo : 2351 ≤ n) (hhi : n ≤ 2375) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2351 h1
  · exact exists_2352 h1
  · exact exists_2353 h1
  · exact exists_2354 h1
  · exact exists_2355 h1
  · exact exists_2356 h1
  · exact exists_2357 h1
  · exact exists_2358 h1
  · exact exists_2359 h1
  · exact exists_2360 h1
  · exact exists_2361 h1
  · exact exists_2362 h1
  · exact exists_2363 h1
  · exact exists_2364 h1
  · exact exists_2365 h1
  · exact exists_2366 h1
  · exact exists_2367 h1
  · exact exists_2368 h1
  · exact exists_2369 h1
  · exact exists_2370 h1
  · exact exists_2371 h1
  · exact exists_2372 h1
  · exact exists_2373 h1
  · exact exists_2374 h1
  · exact exists_2375 h1
private theorem block_2376_2400 (n : ℕ) (hlo : 2376 ≤ n) (hhi : n ≤ 2400) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2376 h1
  · exact exists_2377 h1
  · exact exists_2378 h1
  · exact exists_2379 h1
  · exact exists_2380 h1
  · exact exists_2381 h1
  · exact exists_2382 h1
  · exact exists_2383 h1
  · exact exists_2384 h1
  · exact exists_2385 h1
  · exact exists_2386 h1
  · exact exists_2387 h1
  · exact exists_2388 h1
  · exact exists_2389 h1
  · exact exists_2390 h1
  · exact exists_2391 h1
  · exact exists_2392 h1
  · exact exists_2393 h1
  · exact exists_2394 h1
  · exact exists_2395 h1
  · exact exists_2396 h1
  · exact exists_2397 h1
  · exact exists_2398 h1
  · exact exists_2399 h1
  · exact exists_2400 h1
private theorem block_2401_2425 (n : ℕ) (hlo : 2401 ≤ n) (hhi : n ≤ 2425) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2401 h1
  · exact exists_2402 h1
  · exact exists_2403 h1
  · exact exists_2404 h1
  · exact exists_2405 h1
  · exact exists_2406 h1
  · exact exists_2407 h1
  · exact exists_2408 h1
  · exact exists_2409 h1
  · exact exists_2410 h1
  · exact exists_2411 h1
  · exact exists_2412 h1
  · exact exists_2413 h1
  · exact exists_2414 h1
  · exact exists_2415 h1
  · exact exists_2416 h1
  · exact exists_2417 h1
  · exact exists_2418 h1
  · exact exists_2419 h1
  · exact exists_2420 h1
  · exact exists_2421 h1
  · exact exists_2422 h1
  · exact exists_2423 h1
  · exact exists_2424 h1
  · exact exists_2425 h1
private theorem block_2426_2450 (n : ℕ) (hlo : 2426 ≤ n) (hhi : n ≤ 2450) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2426 h1
  · exact exists_2427 h1
  · exact exists_2428 h1
  · exact exists_2429 h1
  · exact exists_2430 h1
  · exact exists_2431 h1
  · exact exists_2432 h1
  · exact exists_2433 h1
  · exact exists_2434 h1
  · exact exists_2435 h1
  · exact exists_2436 h1
  · exact exists_2437 h1
  · exact exists_2438 h1
  · exact exists_2439 h1
  · exact exists_2440 h1
  · exact exists_2441 h1
  · exact exists_2442 h1
  · exact exists_2443 h1
  · exact exists_2444 h1
  · exact exists_2445 h1
  · exact exists_2446 h1
  · exact exists_2447 h1
  · exact exists_2448 h1
  · exact exists_2449 h1
  · exact exists_2450 h1
private theorem block_2451_2475 (n : ℕ) (hlo : 2451 ≤ n) (hhi : n ≤ 2475) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2451 h1
  · exact exists_2452 h1
  · exact exists_2453 h1
  · exact exists_2454 h1
  · exact exists_2455 h1
  · exact exists_2456 h1
  · exact exists_2457 h1
  · exact exists_2458 h1
  · exact exists_2459 h1
  · exact exists_2460 h1
  · exact exists_2461 h1
  · exact exists_2462 h1
  · exact exists_2463 h1
  · exact exists_2464 h1
  · exact exists_2465 h1
  · exact exists_2466 h1
  · exact exists_2467 h1
  · exact exists_2468 h1
  · exact exists_2469 h1
  · exact exists_2470 h1
  · exact exists_2471 h1
  · exact exists_2472 h1
  · exact exists_2473 h1
  · exact exists_2474 h1
  · exact exists_2475 h1
private theorem block_2476_2500 (n : ℕ) (hlo : 2476 ≤ n) (hhi : n ≤ 2500) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2476 h1
  · exact exists_2477 h1
  · exact exists_2478 h1
  · exact exists_2479 h1
  · exact exists_2480 h1
  · exact exists_2481 h1
  · exact exists_2482 h1
  · exact exists_2483 h1
  · exact exists_2484 h1
  · exact exists_2485 h1
  · exact exists_2486 h1
  · exact exists_2487 h1
  · exact exists_2488 h1
  · exact exists_2489 h1
  · exact exists_2490 h1
  · exact exists_2491 h1
  · exact exists_2492 h1
  · exact exists_2493 h1
  · exact exists_2494 h1
  · exact exists_2495 h1
  · exact exists_2496 h1
  · exact exists_2497 h1
  · exact exists_2498 h1
  · exact exists_2499 h1
  · exact exists_2500 h1

private theorem of_range (n : ℕ) (hlo : 2351 ≤ n) (hN : n ≤ 2500) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  rcases Nat.lt_or_ge n 2376 with h2376 | h2376
  · exact block_2351_2375 n hlo (Nat.lt_succ_iff.mp h2376) h0 h1
  rcases Nat.lt_or_ge n 2401 with h2401 | h2401
  · exact block_2376_2400 n h2376 (Nat.lt_succ_iff.mp h2401) h0 h1
  rcases Nat.lt_or_ge n 2426 with h2426 | h2426
  · exact block_2401_2425 n h2401 (Nat.lt_succ_iff.mp h2426) h0 h1
  rcases Nat.lt_or_ge n 2451 with h2451 | h2451
  · exact block_2426_2450 n h2426 (Nat.lt_succ_iff.mp h2451) h0 h1
  rcases Nat.lt_or_ge n 2476 with h2476 | h2476
  · exact block_2451_2475 n h2451 (Nat.lt_succ_iff.mp h2476) h0 h1
  exact block_2476_2500 n h2476 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 2350 < n → n ≤ 2500 → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

def H2 : Prop := ∀ n : ℕ, 2500 < n → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 2351 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 2500
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
