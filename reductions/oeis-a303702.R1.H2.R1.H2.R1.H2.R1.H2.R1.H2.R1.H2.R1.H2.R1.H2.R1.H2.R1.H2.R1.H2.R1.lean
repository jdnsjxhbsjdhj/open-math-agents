import OMAReductions.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303702.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2521 (cases in [2372, 2521]). -/

namespace OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2372 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2372 :=
  ⟨4733, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2373 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2373 :=
  ⟨4663, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2374 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2374 :=
  ⟨4663, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2375 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2375 :=
  ⟨4721, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2376 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2376 :=
  ⟨4723, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2377 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2377 :=
  ⟨4751, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2378 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2378 :=
  ⟨4751, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2379 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2379 :=
  ⟨4729, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2380 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2380 :=
  ⟨4729, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2381 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2381 :=
  ⟨4759, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2382 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2382 :=
  ⟨4759, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2383 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2383 :=
  ⟨4759, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2384 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2384 :=
  ⟨4523, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2385 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2385 :=
  ⟨4759, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2386 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2386 :=
  ⟨4759, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2387 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2387 :=
  ⟨4691, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2388 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2388 :=
  ⟨4691, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2389 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2389 :=
  ⟨4759, 4, 1, by norm_num, by norm_num⟩
private theorem exists_2390 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2390 :=
  ⟨4751, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2391 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2391 :=
  ⟨4051, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2392 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2392 :=
  ⟨4051, 2, 6, by norm_num, by norm_num⟩
private theorem exists_2393 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2393 :=
  ⟨4783, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2394 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2394 :=
  ⟨4783, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2395 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2395 :=
  ⟨4787, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2396 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2396 :=
  ⟨4789, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2397 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2397 :=
  ⟨4789, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2398 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2398 :=
  ⟨4793, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2399 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2399 :=
  ⟨4793, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2400 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2400 :=
  ⟨4789, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2401 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2401 :=
  ⟨4799, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2402 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2402 :=
  ⟨4801, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2403 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2403 :=
  ⟨4801, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2404 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2404 :=
  ⟨4801, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2405 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2405 :=
  ⟨4799, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2406 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2406 :=
  ⟨4801, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2407 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2407 :=
  ⟨4801, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2408 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2408 :=
  ⟨4813, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2409 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2409 :=
  ⟨4813, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2410 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2410 :=
  ⟨4817, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2411 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2411 :=
  ⟨4817, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2412 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2412 :=
  ⟨4813, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2413 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2413 :=
  ⟨4813, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2414 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2414 :=
  ⟨4817, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2415 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2415 :=
  ⟨4801, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2416 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2416 :=
  ⟨4801, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2417 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2417 :=
  ⟨4831, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2418 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2418 :=
  ⟨4831, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2419 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2419 :=
  ⟨4831, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2420 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2420 :=
  ⟨4831, 3, 0, by norm_num, by norm_num⟩
private theorem exists_2421 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2421 :=
  ⟨4831, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2422 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2422 :=
  ⟨4831, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2423 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2423 :=
  ⟨4817, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2424 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2424 :=
  ⟨4603, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2425 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2425 :=
  ⟨4603, 2, 5, by norm_num, by norm_num⟩
private theorem exists_2426 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2426 :=
  ⟨2663, 1, 7, by norm_num, by norm_num⟩
private theorem exists_2427 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2427 :=
  ⟨2663, 2, 7, by norm_num, by norm_num⟩
private theorem exists_2428 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2428 :=
  ⟨4831, 4, 2, by norm_num, by norm_num⟩
private theorem exists_2429 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2429 :=
  ⟨4127, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2430 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2430 :=
  ⟨4831, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2431 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2431 :=
  ⟨4831, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2432 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2432 :=
  ⟨4861, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2433 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2433 :=
  ⟨4861, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2434 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2434 :=
  ⟨4861, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2435 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2435 :=
  ⟨4787, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2436 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2436 :=
  ⟨4861, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2437 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2437 :=
  ⟨4871, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2438 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2438 :=
  ⟨4871, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2439 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2439 :=
  ⟨2689, 1, 7, by norm_num, by norm_num⟩
private theorem exists_2440 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2440 :=
  ⟨4877, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2441 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2441 :=
  ⟨4877, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2442 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2442 :=
  ⟨4801, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2443 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2443 :=
  ⟨4801, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2444 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2444 :=
  ⟨4877, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2445 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2445 :=
  ⟨4861, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2446 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2446 :=
  ⟨4889, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2447 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2447 :=
  ⟨4889, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2448 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2448 :=
  ⟨4813, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2449 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2449 :=
  ⟨4813, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2450 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2450 :=
  ⟨4889, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2451 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2451 :=
  ⟨4657, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2452 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2452 :=
  ⟨4657, 2, 5, by norm_num, by norm_num⟩
private theorem exists_2453 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2453 :=
  ⟨4903, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2454 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2454 :=
  ⟨4903, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2455 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2455 :=
  ⟨4903, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2456 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2456 :=
  ⟨4909, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2457 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2457 :=
  ⟨4909, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2458 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2458 :=
  ⟨4909, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2459 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2459 :=
  ⟨4889, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2460 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2460 :=
  ⟨4909, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2461 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2461 :=
  ⟨4919, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2462 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2462 :=
  ⟨4919, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2463 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2463 :=
  ⟨4919, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2464 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2464 :=
  ⟨4919, 3, 0, by norm_num, by norm_num⟩
private theorem exists_2465 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2465 :=
  ⟨4919, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2466 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2466 :=
  ⟨4903, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2467 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2467 :=
  ⟨4931, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2468 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2468 :=
  ⟨4933, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2469 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2469 :=
  ⟨4933, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2470 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2470 :=
  ⟨4937, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2471 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2471 :=
  ⟨4937, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2472 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2472 :=
  ⟨4933, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2473 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2473 :=
  ⟨4943, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2474 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2474 :=
  ⟨4943, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2475 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2475 :=
  ⟨4219, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2476 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2476 :=
  ⟨4219, 2, 6, by norm_num, by norm_num⟩
private theorem exists_2477 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2477 :=
  ⟨4951, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2478 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2478 :=
  ⟨4951, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2479 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2479 :=
  ⟨4951, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2480 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2480 :=
  ⟨4957, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2481 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2481 :=
  ⟨4957, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2482 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2482 :=
  ⟨4957, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2483 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2483 :=
  ⟨4937, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2484 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2484 :=
  ⟨4957, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2485 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2485 :=
  ⟨4967, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2486 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2486 :=
  ⟨4969, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2487 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2487 :=
  ⟨4969, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2488 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2488 :=
  ⟨4973, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2489 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2489 :=
  ⟨4973, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2490 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2490 :=
  ⟨4969, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2491 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2491 :=
  ⟨4969, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2492 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2492 :=
  ⟨4973, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2493 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2493 :=
  ⟨4957, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2494 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2494 :=
  ⟨4957, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2495 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2495 :=
  ⟨4987, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2496 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2496 :=
  ⟨4987, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2497 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2497 :=
  ⟨4987, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2498 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2498 :=
  ⟨4993, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2499 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2499 :=
  ⟨4993, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2500 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2500 :=
  ⟨4993, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2501 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2501 :=
  ⟨4999, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2502 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2502 :=
  ⟨4999, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2503 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2503 :=
  ⟨5003, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2504 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2504 :=
  ⟨5003, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2505 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2505 :=
  ⟨4999, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2506 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2506 :=
  ⟨5009, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2507 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2507 :=
  ⟨5011, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2508 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2508 :=
  ⟨5011, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2509 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2509 :=
  ⟨5011, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2510 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2510 :=
  ⟨5009, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2511 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2511 :=
  ⟨5011, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2512 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2512 :=
  ⟨5021, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2513 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2513 :=
  ⟨5023, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2514 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2514 :=
  ⟨5023, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2515 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2515 :=
  ⟨5023, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2516 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2516 :=
  ⟨5021, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2517 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2517 :=
  ⟨5023, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2518 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2518 :=
  ⟨5023, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2519 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2519 :=
  ⟨5009, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2520 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2520 :=
  ⟨5011, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2521 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2521 :=
  ⟨5039, 1, 0, by norm_num, by norm_num⟩

private theorem block_2372_2396 (n : ℕ) (hlo : 2372 ≤ n) (hhi : n ≤ 2396) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2372
  · exact exists_2373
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
private theorem block_2397_2421 (n : ℕ) (hlo : 2397 ≤ n) (hhi : n ≤ 2421) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2397
  · exact exists_2398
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
private theorem block_2422_2446 (n : ℕ) (hlo : 2422 ≤ n) (hhi : n ≤ 2446) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2422
  · exact exists_2423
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
private theorem block_2447_2471 (n : ℕ) (hlo : 2447 ≤ n) (hhi : n ≤ 2471) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2447
  · exact exists_2448
  · exact exists_2449
  · exact exists_2450
  · exact exists_2451
  · exact exists_2452
  · exact exists_2453
  · exact exists_2454
  · exact exists_2455
  · exact exists_2456
  · exact exists_2457
  · exact exists_2458
  · exact exists_2459
  · exact exists_2460
  · exact exists_2461
  · exact exists_2462
  · exact exists_2463
  · exact exists_2464
  · exact exists_2465
  · exact exists_2466
  · exact exists_2467
  · exact exists_2468
  · exact exists_2469
  · exact exists_2470
  · exact exists_2471
private theorem block_2472_2496 (n : ℕ) (hlo : 2472 ≤ n) (hhi : n ≤ 2496) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2472
  · exact exists_2473
  · exact exists_2474
  · exact exists_2475
  · exact exists_2476
  · exact exists_2477
  · exact exists_2478
  · exact exists_2479
  · exact exists_2480
  · exact exists_2481
  · exact exists_2482
  · exact exists_2483
  · exact exists_2484
  · exact exists_2485
  · exact exists_2486
  · exact exists_2487
  · exact exists_2488
  · exact exists_2489
  · exact exists_2490
  · exact exists_2491
  · exact exists_2492
  · exact exists_2493
  · exact exists_2494
  · exact exists_2495
  · exact exists_2496
private theorem block_2497_2521 (n : ℕ) (hlo : 2497 ≤ n) (hhi : n ≤ 2521) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2497
  · exact exists_2498
  · exact exists_2499
  · exact exists_2500
  · exact exists_2501
  · exact exists_2502
  · exact exists_2503
  · exact exists_2504
  · exact exists_2505
  · exact exists_2506
  · exact exists_2507
  · exact exists_2508
  · exact exists_2509
  · exact exists_2510
  · exact exists_2511
  · exact exists_2512
  · exact exists_2513
  · exact exists_2514
  · exact exists_2515
  · exact exists_2516
  · exact exists_2517
  · exact exists_2518
  · exact exists_2519
  · exact exists_2520
  · exact exists_2521

private theorem of_range (n : ℕ) (hlo : 2372 ≤ n) (hN : n ≤ 2521) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  rcases Nat.lt_or_ge n 2397 with h2397 | h2397
  · exact block_2372_2396 n hlo (Nat.lt_succ_iff.mp h2397) h0
  rcases Nat.lt_or_ge n 2422 with h2422 | h2422
  · exact block_2397_2421 n h2397 (Nat.lt_succ_iff.mp h2422) h0
  rcases Nat.lt_or_ge n 2447 with h2447 | h2447
  · exact block_2422_2446 n h2422 (Nat.lt_succ_iff.mp h2447) h0
  rcases Nat.lt_or_ge n 2472 with h2472 | h2472
  · exact block_2447_2471 n h2447 (Nat.lt_succ_iff.mp h2472) h0
  rcases Nat.lt_or_ge n 2497 with h2497 | h2497
  · exact block_2472_2496 n h2472 (Nat.lt_succ_iff.mp h2497) h0
  exact block_2497_2521 n h2497 hN h0

def H1 : Prop := ∀ n : ℕ, 2371 < n → n ≤ 2521 → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop := ∀ n : ℕ, 2521 < n → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2372 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2521
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
