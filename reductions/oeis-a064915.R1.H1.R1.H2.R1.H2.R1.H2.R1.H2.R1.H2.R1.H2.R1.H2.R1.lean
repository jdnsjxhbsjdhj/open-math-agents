import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2570 (cases in [2421, 2570]). -/

namespace OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2421 (ho : 2421 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2421 = p + q * 2 ^ 2 :=
  ⟨2393, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2422 (ho : 2422 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2422 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2423 (ho : 2423 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2423 = p + q * 2 ^ 2 :=
  ⟨2411, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2424 (ho : 2424 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2424 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2425 (ho : 2425 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2425 = p + q * 2 ^ 2 :=
  ⟨2417, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2426 (ho : 2426 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2426 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2427 (ho : 2427 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2427 = p + q * 2 ^ 2 :=
  ⟨2399, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2428 (ho : 2428 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2428 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2429 (ho : 2429 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2429 = p + q * 2 ^ 2 :=
  ⟨2417, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2430 (ho : 2430 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2430 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2431 (ho : 2431 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2431 = p + q * 2 ^ 2 :=
  ⟨2423, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2432 (ho : 2432 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2432 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2433 (ho : 2433 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2433 = p + q * 2 ^ 2 :=
  ⟨2389, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2434 (ho : 2434 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2434 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2435 (ho : 2435 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2435 = p + q * 2 ^ 2 :=
  ⟨2423, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2436 (ho : 2436 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2436 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2437 (ho : 2437 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2437 = p + q * 2 ^ 2 :=
  ⟨2417, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2438 (ho : 2438 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2438 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2439 (ho : 2439 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2439 = p + q * 2 ^ 2 :=
  ⟨2411, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2440 (ho : 2440 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2440 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2441 (ho : 2441 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2441 = p + q * 2 ^ 2 :=
  ⟨2389, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2442 (ho : 2442 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2442 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2443 (ho : 2443 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2443 = p + q * 2 ^ 2 :=
  ⟨2423, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2444 (ho : 2444 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2444 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2445 (ho : 2445 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2445 = p + q * 2 ^ 2 :=
  ⟨2437, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2446 (ho : 2446 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2446 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2447 (ho : 2447 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2447 = p + q * 2 ^ 2 :=
  ⟨2371, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2448 (ho : 2448 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2448 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2449 (ho : 2449 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2449 = p + q * 2 ^ 2 :=
  ⟨2441, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2450 (ho : 2450 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2450 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2451 (ho : 2451 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2451 = p + q * 2 ^ 2 :=
  ⟨2423, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2452 (ho : 2452 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2452 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2453 (ho : 2453 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2453 = p + q * 2 ^ 2 :=
  ⟨2441, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2454 (ho : 2454 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2454 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2455 (ho : 2455 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2455 = p + q * 2 ^ 2 :=
  ⟨2447, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2456 (ho : 2456 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2456 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2457 (ho : 2457 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2457 = p + q * 2 ^ 2 :=
  ⟨2437, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2458 (ho : 2458 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2458 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2459 (ho : 2459 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2459 = p + q * 2 ^ 2 :=
  ⟨2447, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2460 (ho : 2460 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2460 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2461 (ho : 2461 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2461 = p + q * 2 ^ 2 :=
  ⟨2441, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2462 (ho : 2462 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2462 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2463 (ho : 2463 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2463 = p + q * 2 ^ 2 :=
  ⟨2411, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2464 (ho : 2464 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2464 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2465 (ho : 2465 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2465 = p + q * 2 ^ 2 :=
  ⟨2437, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2466 (ho : 2466 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2466 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2467 (ho : 2467 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2467 = p + q * 2 ^ 2 :=
  ⟨2459, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2468 (ho : 2468 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2468 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2469 (ho : 2469 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2469 = p + q * 2 ^ 2 :=
  ⟨2441, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2470 (ho : 2470 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2470 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2471 (ho : 2471 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2471 = p + q * 2 ^ 2 :=
  ⟨2459, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2472 (ho : 2472 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2472 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2473 (ho : 2473 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2473 = p + q * 2 ^ 2 :=
  ⟨2381, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2474 (ho : 2474 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2474 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2475 (ho : 2475 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2475 = p + q * 2 ^ 2 :=
  ⟨2467, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2476 (ho : 2476 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2476 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2477 (ho : 2477 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2477 = p + q * 2 ^ 2 :=
  ⟨2161, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2478 (ho : 2478 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2478 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2479 (ho : 2479 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2479 = p + q * 2 ^ 2 :=
  ⟨2467, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2480 (ho : 2480 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2480 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2481 (ho : 2481 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2481 = p + q * 2 ^ 2 :=
  ⟨2473, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2482 (ho : 2482 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2482 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2483 (ho : 2483 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2483 = p + q * 2 ^ 2 :=
  ⟨2311, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2484 (ho : 2484 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2484 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2485 (ho : 2485 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2485 = p + q * 2 ^ 2 :=
  ⟨2477, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2486 (ho : 2486 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2486 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2487 (ho : 2487 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2487 = p + q * 2 ^ 2 :=
  ⟨2467, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2488 (ho : 2488 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2488 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2489 (ho : 2489 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2489 = p + q * 2 ^ 2 :=
  ⟨2477, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2490 (ho : 2490 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2490 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2491 (ho : 2491 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2491 = p + q * 2 ^ 2 :=
  ⟨2447, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2492 (ho : 2492 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2492 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2493 (ho : 2493 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2493 = p + q * 2 ^ 2 :=
  ⟨2473, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2494 (ho : 2494 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2494 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2495 (ho : 2495 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2495 = p + q * 2 ^ 2 :=
  ⟨2467, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2496 (ho : 2496 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2496 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2497 (ho : 2497 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2497 = p + q * 2 ^ 2 :=
  ⟨2477, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2498 (ho : 2498 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2498 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2499 (ho : 2499 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2499 = p + q * 2 ^ 2 :=
  ⟨2447, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2500 (ho : 2500 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2500 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2501 (ho : 2501 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2501 = p + q * 2 ^ 2 :=
  ⟨2473, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2502 (ho : 2502 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2502 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2503 (ho : 2503 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2503 = p + q * 2 ^ 2 :=
  ⟨2459, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2504 (ho : 2504 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2504 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2505 (ho : 2505 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2505 = p + q * 2 ^ 2 :=
  ⟨2477, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2506 (ho : 2506 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2506 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2507 (ho : 2507 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2507 = p + q * 2 ^ 2 :=
  ⟨2383, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2508 (ho : 2508 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2508 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2509 (ho : 2509 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2509 = p + q * 2 ^ 2 :=
  ⟨2441, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2510 (ho : 2510 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2510 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2511 (ho : 2511 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2511 = p + q * 2 ^ 2 :=
  ⟨2503, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2512 (ho : 2512 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2512 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2513 (ho : 2513 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2513 = p + q * 2 ^ 2 :=
  ⟨2437, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2514 (ho : 2514 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2514 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2515 (ho : 2515 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2515 = p + q * 2 ^ 2 :=
  ⟨2503, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2516 (ho : 2516 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2516 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2517 (ho : 2517 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2517 = p + q * 2 ^ 2 :=
  ⟨2473, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2518 (ho : 2518 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2518 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2519 (ho : 2519 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2519 = p + q * 2 ^ 2 :=
  ⟨2467, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2520 (ho : 2520 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2520 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2521 (ho : 2521 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2521 = p + q * 2 ^ 2 :=
  ⟨2477, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2522 (ho : 2522 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2522 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2523 (ho : 2523 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2523 = p + q * 2 ^ 2 :=
  ⟨2503, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2524 (ho : 2524 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2524 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2525 (ho : 2525 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2525 = p + q * 2 ^ 2 :=
  ⟨2473, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2526 (ho : 2526 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2526 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2527 (ho : 2527 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2527 = p + q * 2 ^ 2 :=
  ⟨2459, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2528 (ho : 2528 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2528 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2529 (ho : 2529 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2529 = p + q * 2 ^ 2 :=
  ⟨2521, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2530 (ho : 2530 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2530 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2531 (ho : 2531 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2531 = p + q * 2 ^ 2 :=
  ⟨2503, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2532 (ho : 2532 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2532 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2533 (ho : 2533 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2533 = p + q * 2 ^ 2 :=
  ⟨2521, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2534 (ho : 2534 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2534 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2535 (ho : 2535 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2535 = p + q * 2 ^ 2 :=
  ⟨2467, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2536 (ho : 2536 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2536 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2537 (ho : 2537 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2537 = p + q * 2 ^ 2 :=
  ⟨2389, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2538 (ho : 2538 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2538 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2539 (ho : 2539 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2539 = p + q * 2 ^ 2 :=
  ⟨2531, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2540 (ho : 2540 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2540 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2541 (ho : 2541 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2541 = p + q * 2 ^ 2 :=
  ⟨2521, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2542 (ho : 2542 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2542 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2543 (ho : 2543 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2543 = p + q * 2 ^ 2 :=
  ⟨2531, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2544 (ho : 2544 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2544 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2545 (ho : 2545 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2545 = p + q * 2 ^ 2 :=
  ⟨2477, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2546 (ho : 2546 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2546 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2547 (ho : 2547 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2547 = p + q * 2 ^ 2 :=
  ⟨2539, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2548 (ho : 2548 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2548 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2549 (ho : 2549 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2549 = p + q * 2 ^ 2 :=
  ⟨2521, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2550 (ho : 2550 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2550 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2551 (ho : 2551 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2551 = p + q * 2 ^ 2 :=
  ⟨2543, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2552 (ho : 2552 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2552 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2553 (ho : 2553 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2553 = p + q * 2 ^ 2 :=
  ⟨2477, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2554 (ho : 2554 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2554 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2555 (ho : 2555 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2555 = p + q * 2 ^ 2 :=
  ⟨2543, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2556 (ho : 2556 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2556 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2557 (ho : 2557 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2557 = p + q * 2 ^ 2 :=
  ⟨2549, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2558 (ho : 2558 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2558 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2559 (ho : 2559 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2559 = p + q * 2 ^ 2 :=
  ⟨2551, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2560 (ho : 2560 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2560 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2561 (ho : 2561 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2561 = p + q * 2 ^ 2 :=
  ⟨2549, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2562 (ho : 2562 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2562 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2563 (ho : 2563 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2563 = p + q * 2 ^ 2 :=
  ⟨2551, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2564 (ho : 2564 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2564 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2565 (ho : 2565 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2565 = p + q * 2 ^ 2 :=
  ⟨2557, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2566 (ho : 2566 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2566 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2567 (ho : 2567 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2567 = p + q * 2 ^ 2 :=
  ⟨2539, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2568 (ho : 2568 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2568 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2569 (ho : 2569 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2569 = p + q * 2 ^ 2 :=
  ⟨2557, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2570 (ho : 2570 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2570 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)

private theorem block_2421_2445 (n : ℕ) (hlo : 2421 ≤ n) (hhi : n ≤ 2445) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2421 h0
  · exact exists_2422 h0
  · exact exists_2423 h0
  · exact exists_2424 h0
  · exact exists_2425 h0
  · exact exists_2426 h0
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
private theorem block_2446_2470 (n : ℕ) (hlo : 2446 ≤ n) (hhi : n ≤ 2470) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2446 h0
  · exact exists_2447 h0
  · exact exists_2448 h0
  · exact exists_2449 h0
  · exact exists_2450 h0
  · exact exists_2451 h0
  · exact exists_2452 h0
  · exact exists_2453 h0
  · exact exists_2454 h0
  · exact exists_2455 h0
  · exact exists_2456 h0
  · exact exists_2457 h0
  · exact exists_2458 h0
  · exact exists_2459 h0
  · exact exists_2460 h0
  · exact exists_2461 h0
  · exact exists_2462 h0
  · exact exists_2463 h0
  · exact exists_2464 h0
  · exact exists_2465 h0
  · exact exists_2466 h0
  · exact exists_2467 h0
  · exact exists_2468 h0
  · exact exists_2469 h0
  · exact exists_2470 h0
private theorem block_2471_2495 (n : ℕ) (hlo : 2471 ≤ n) (hhi : n ≤ 2495) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2471 h0
  · exact exists_2472 h0
  · exact exists_2473 h0
  · exact exists_2474 h0
  · exact exists_2475 h0
  · exact exists_2476 h0
  · exact exists_2477 h0
  · exact exists_2478 h0
  · exact exists_2479 h0
  · exact exists_2480 h0
  · exact exists_2481 h0
  · exact exists_2482 h0
  · exact exists_2483 h0
  · exact exists_2484 h0
  · exact exists_2485 h0
  · exact exists_2486 h0
  · exact exists_2487 h0
  · exact exists_2488 h0
  · exact exists_2489 h0
  · exact exists_2490 h0
  · exact exists_2491 h0
  · exact exists_2492 h0
  · exact exists_2493 h0
  · exact exists_2494 h0
  · exact exists_2495 h0
private theorem block_2496_2520 (n : ℕ) (hlo : 2496 ≤ n) (hhi : n ≤ 2520) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2496 h0
  · exact exists_2497 h0
  · exact exists_2498 h0
  · exact exists_2499 h0
  · exact exists_2500 h0
  · exact exists_2501 h0
  · exact exists_2502 h0
  · exact exists_2503 h0
  · exact exists_2504 h0
  · exact exists_2505 h0
  · exact exists_2506 h0
  · exact exists_2507 h0
  · exact exists_2508 h0
  · exact exists_2509 h0
  · exact exists_2510 h0
  · exact exists_2511 h0
  · exact exists_2512 h0
  · exact exists_2513 h0
  · exact exists_2514 h0
  · exact exists_2515 h0
  · exact exists_2516 h0
  · exact exists_2517 h0
  · exact exists_2518 h0
  · exact exists_2519 h0
  · exact exists_2520 h0
private theorem block_2521_2545 (n : ℕ) (hlo : 2521 ≤ n) (hhi : n ≤ 2545) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2521 h0
  · exact exists_2522 h0
  · exact exists_2523 h0
  · exact exists_2524 h0
  · exact exists_2525 h0
  · exact exists_2526 h0
  · exact exists_2527 h0
  · exact exists_2528 h0
  · exact exists_2529 h0
  · exact exists_2530 h0
  · exact exists_2531 h0
  · exact exists_2532 h0
  · exact exists_2533 h0
  · exact exists_2534 h0
  · exact exists_2535 h0
  · exact exists_2536 h0
  · exact exists_2537 h0
  · exact exists_2538 h0
  · exact exists_2539 h0
  · exact exists_2540 h0
  · exact exists_2541 h0
  · exact exists_2542 h0
  · exact exists_2543 h0
  · exact exists_2544 h0
  · exact exists_2545 h0
private theorem block_2546_2570 (n : ℕ) (hlo : 2546 ≤ n) (hhi : n ≤ 2570) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2546 h0
  · exact exists_2547 h0
  · exact exists_2548 h0
  · exact exists_2549 h0
  · exact exists_2550 h0
  · exact exists_2551 h0
  · exact exists_2552 h0
  · exact exists_2553 h0
  · exact exists_2554 h0
  · exact exists_2555 h0
  · exact exists_2556 h0
  · exact exists_2557 h0
  · exact exists_2558 h0
  · exact exists_2559 h0
  · exact exists_2560 h0
  · exact exists_2561 h0
  · exact exists_2562 h0
  · exact exists_2563 h0
  · exact exists_2564 h0
  · exact exists_2565 h0
  · exact exists_2566 h0
  · exact exists_2567 h0
  · exact exists_2568 h0
  · exact exists_2569 h0
  · exact exists_2570 h0

private theorem of_range (n : ℕ) (hlo : 2421 ≤ n) (hN : n ≤ 2570) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  rcases Nat.lt_or_ge n 2446 with h2446 | h2446
  · exact block_2421_2445 n hlo (Nat.lt_succ_iff.mp h2446) h0
  rcases Nat.lt_or_ge n 2471 with h2471 | h2471
  · exact block_2446_2470 n h2446 (Nat.lt_succ_iff.mp h2471) h0
  rcases Nat.lt_or_ge n 2496 with h2496 | h2496
  · exact block_2471_2495 n h2471 (Nat.lt_succ_iff.mp h2496) h0
  rcases Nat.lt_or_ge n 2521 with h2521 | h2521
  · exact block_2496_2520 n h2496 (Nat.lt_succ_iff.mp h2521) h0
  rcases Nat.lt_or_ge n 2546 with h2546 | h2546
  · exact block_2521_2545 n h2521 (Nat.lt_succ_iff.mp h2546) h0
  exact block_2546_2570 n h2546 hN h0

def H1 : Prop := ∀ n : ℕ, 2420 < n → n ≤ 2570 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

def H2 : Prop := ∀ n : ℕ, 2570 < n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2421 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2570
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
