import OMAReductions.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154723.R1.H2.R1.H2.R1.H2.R1 at n = 2601 (cases in [2452, 2601]). -/

namespace OMA.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a154723

private theorem exists_2452 (h3 : 2452 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2452 ∧ 2452 < b ∧ a + b = 2 * 2452 :=
  ⟨2437, 2467, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2453 (h3 : 2453 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2453 ∧ 2453 < b ∧ a + b = 2 * 2453 :=
  absurd (by decide) h3
private theorem exists_2454 (h3 : 2454 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2454 ∧ 2454 < b ∧ a + b = 2 * 2454 :=
  ⟨2441, 2467, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2455 (h3 : 2455 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2455 ∧ 2455 < b ∧ a + b = 2 * 2455 :=
  ⟨2437, 2473, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2456 (h3 : 2456 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2456 ∧ 2456 < b ∧ a + b = 2 * 2456 :=
  absurd (by decide) h3
private theorem exists_2457 (h3 : 2457 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2457 ∧ 2457 < b ∧ a + b = 2 * 2457 :=
  ⟨2447, 2467, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2458 (h3 : 2458 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2458 ∧ 2458 < b ∧ a + b = 2 * 2458 :=
  ⟨2377, 2539, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2459 (h3 : 2459 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2459 ∧ 2459 < b ∧ a + b = 2 * 2459 :=
  absurd (by decide) h3
private theorem exists_2460 (h3 : 2460 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2460 ∧ 2460 < b ∧ a + b = 2 * 2460 :=
  ⟨2447, 2473, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2461 (h3 : 2461 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2461 ∧ 2461 < b ∧ a + b = 2 * 2461 :=
  ⟨2383, 2539, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2462 (h3 : 2462 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2462 ∧ 2462 < b ∧ a + b = 2 * 2462 :=
  absurd (by decide) h3
private theorem exists_2463 (h3 : 2463 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2463 ∧ 2463 < b ∧ a + b = 2 * 2463 :=
  ⟨2459, 2467, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2464 (h3 : 2464 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2464 ∧ 2464 < b ∧ a + b = 2 * 2464 :=
  ⟨2389, 2539, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2465 (h3 : 2465 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2465 ∧ 2465 < b ∧ a + b = 2 * 2465 :=
  absurd (by decide) h3
private theorem exists_2466 (h3 : 2466 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2466 ∧ 2466 < b ∧ a + b = 2 * 2466 :=
  ⟨2459, 2473, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2467 (h3 : 2467 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2467 ∧ 2467 < b ∧ a + b = 2 * 2467 :=
  ⟨2383, 2551, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2468 (h3 : 2468 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2468 ∧ 2468 < b ∧ a + b = 2 * 2468 :=
  absurd (by decide) h3
private theorem exists_2469 (h3 : 2469 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2469 ∧ 2469 < b ∧ a + b = 2 * 2469 :=
  ⟨2417, 2521, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2470 (h3 : 2470 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2470 ∧ 2470 < b ∧ a + b = 2 * 2470 :=
  ⟨2467, 2473, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2471 (h3 : 2471 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2471 ∧ 2471 < b ∧ a + b = 2 * 2471 :=
  absurd (by decide) h3
private theorem exists_2472 (h3 : 2472 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2472 ∧ 2472 < b ∧ a + b = 2 * 2472 :=
  ⟨2467, 2477, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2473 (h3 : 2473 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2473 ∧ 2473 < b ∧ a + b = 2 * 2473 :=
  ⟨2389, 2557, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2474 (h3 : 2474 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2474 ∧ 2474 < b ∧ a + b = 2 * 2474 :=
  absurd (by decide) h3
private theorem exists_2475 (h3 : 2475 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2475 ∧ 2475 < b ∧ a + b = 2 * 2475 :=
  ⟨2473, 2477, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2476 (h3 : 2476 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2476 ∧ 2476 < b ∧ a + b = 2 * 2476 :=
  ⟨2293, 2659, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2477 (h3 : 2477 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2477 ∧ 2477 < b ∧ a + b = 2 * 2477 :=
  absurd (by decide) h3
private theorem exists_2478 (h3 : 2478 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2478 ∧ 2478 < b ∧ a + b = 2 * 2478 :=
  ⟨2417, 2539, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2479 (h3 : 2479 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2479 ∧ 2479 < b ∧ a + b = 2 * 2479 :=
  ⟨2437, 2521, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2480 (h3 : 2480 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2480 ∧ 2480 < b ∧ a + b = 2 * 2480 :=
  absurd (by decide) h3
private theorem exists_2481 (h3 : 2481 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2481 ∧ 2481 < b ∧ a + b = 2 * 2481 :=
  ⟨2459, 2503, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2482 (h3 : 2482 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2482 ∧ 2482 < b ∧ a + b = 2 * 2482 :=
  ⟨2371, 2593, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2483 (h3 : 2483 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2483 ∧ 2483 < b ∧ a + b = 2 * 2483 :=
  absurd (by decide) h3
private theorem exists_2484 (h3 : 2484 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2484 ∧ 2484 < b ∧ a + b = 2 * 2484 :=
  ⟨2447, 2521, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2485 (h3 : 2485 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2485 ∧ 2485 < b ∧ a + b = 2 * 2485 :=
  ⟨2467, 2503, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2486 (h3 : 2486 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2486 ∧ 2486 < b ∧ a + b = 2 * 2486 :=
  absurd (by decide) h3
private theorem exists_2487 (h3 : 2487 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2487 ∧ 2487 < b ∧ a + b = 2 * 2487 :=
  ⟨2423, 2551, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2488 (h3 : 2488 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2488 ∧ 2488 < b ∧ a + b = 2 * 2488 :=
  ⟨2473, 2503, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2489 (h3 : 2489 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2489 ∧ 2489 < b ∧ a + b = 2 * 2489 :=
  absurd (by decide) h3
private theorem exists_2490 (h3 : 2490 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2490 ∧ 2490 < b ∧ a + b = 2 * 2490 :=
  ⟨2477, 2503, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2491 (h3 : 2491 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2491 ∧ 2491 < b ∧ a + b = 2 * 2491 :=
  ⟨2389, 2593, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2492 (h3 : 2492 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2492 ∧ 2492 < b ∧ a + b = 2 * 2492 :=
  absurd (by decide) h3
private theorem exists_2493 (h3 : 2493 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2493 ∧ 2493 < b ∧ a + b = 2 * 2493 :=
  ⟨2447, 2539, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2494 (h3 : 2494 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2494 ∧ 2494 < b ∧ a + b = 2 * 2494 :=
  ⟨2467, 2521, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2495 (h3 : 2495 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2495 ∧ 2495 < b ∧ a + b = 2 * 2495 :=
  absurd (by decide) h3
private theorem exists_2496 (h3 : 2496 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2496 ∧ 2496 < b ∧ a + b = 2 * 2496 :=
  ⟨2441, 2551, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2497 (h3 : 2497 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2497 ∧ 2497 < b ∧ a + b = 2 * 2497 :=
  ⟨2473, 2521, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2498 (h3 : 2498 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2498 ∧ 2498 < b ∧ a + b = 2 * 2498 :=
  absurd (by decide) h3
private theorem exists_2499 (h3 : 2499 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2499 ∧ 2499 < b ∧ a + b = 2 * 2499 :=
  ⟨2477, 2521, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2500 (h3 : 2500 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2500 ∧ 2500 < b ∧ a + b = 2 * 2500 :=
  ⟨2383, 2617, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2501 (h3 : 2501 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2501 ∧ 2501 < b ∧ a + b = 2 * 2501 :=
  absurd (by decide) h3
private theorem exists_2502 (h3 : 2502 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2502 ∧ 2502 < b ∧ a + b = 2 * 2502 :=
  ⟨2473, 2531, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2503 (h3 : 2503 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2503 ∧ 2503 < b ∧ a + b = 2 * 2503 :=
  ⟨2467, 2539, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2504 (h3 : 2504 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2504 ∧ 2504 < b ∧ a + b = 2 * 2504 :=
  absurd (by decide) h3
private theorem exists_2505 (h3 : 2505 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2505 ∧ 2505 < b ∧ a + b = 2 * 2505 :=
  ⟨2467, 2543, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2506 (h3 : 2506 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2506 ∧ 2506 < b ∧ a + b = 2 * 2506 :=
  ⟨2473, 2539, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2507 (h3 : 2507 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2507 ∧ 2507 < b ∧ a + b = 2 * 2507 :=
  absurd (by decide) h3
private theorem exists_2508 (h3 : 2508 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2508 ∧ 2508 < b ∧ a + b = 2 * 2508 :=
  ⟨2477, 2539, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2509 (h3 : 2509 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2509 ∧ 2509 < b ∧ a + b = 2 * 2509 :=
  ⟨2467, 2551, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2510 (h3 : 2510 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2510 ∧ 2510 < b ∧ a + b = 2 * 2510 :=
  absurd (by decide) h3
private theorem exists_2511 (h3 : 2511 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2511 ∧ 2511 < b ∧ a + b = 2 * 2511 :=
  ⟨2473, 2549, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2512 (h3 : 2512 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2512 ∧ 2512 < b ∧ a + b = 2 * 2512 :=
  ⟨2503, 2521, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2513 (h3 : 2513 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2513 ∧ 2513 < b ∧ a + b = 2 * 2513 :=
  absurd (by decide) h3
private theorem exists_2514 (h3 : 2514 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2514 ∧ 2514 < b ∧ a + b = 2 * 2514 :=
  ⟨2477, 2551, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2515 (h3 : 2515 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2515 ∧ 2515 < b ∧ a + b = 2 * 2515 :=
  ⟨2473, 2557, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2516 (h3 : 2516 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2516 ∧ 2516 < b ∧ a + b = 2 * 2516 :=
  absurd (by decide) h3
private theorem exists_2517 (h3 : 2517 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2517 ∧ 2517 < b ∧ a + b = 2 * 2517 :=
  ⟨2503, 2531, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2518 (h3 : 2518 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2518 ∧ 2518 < b ∧ a + b = 2 * 2518 :=
  ⟨2389, 2647, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2519 (h3 : 2519 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2519 ∧ 2519 < b ∧ a + b = 2 * 2519 :=
  absurd (by decide) h3
private theorem exists_2520 (h3 : 2520 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2520 ∧ 2520 < b ∧ a + b = 2 * 2520 :=
  ⟨2447, 2593, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2521 (h3 : 2521 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2521 ∧ 2521 < b ∧ a + b = 2 * 2521 :=
  ⟨2503, 2539, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2522 (h3 : 2522 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2522 ∧ 2522 < b ∧ a + b = 2 * 2522 :=
  absurd (by decide) h3
private theorem exists_2523 (h3 : 2523 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2523 ∧ 2523 < b ∧ a + b = 2 * 2523 :=
  ⟨2503, 2543, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2524 (h3 : 2524 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2524 ∧ 2524 < b ∧ a + b = 2 * 2524 :=
  ⟨2389, 2659, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2525 (h3 : 2525 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2525 ∧ 2525 < b ∧ a + b = 2 * 2525 :=
  absurd (by decide) h3
private theorem exists_2526 (h3 : 2526 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2526 ∧ 2526 < b ∧ a + b = 2 * 2526 :=
  ⟨2521, 2531, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2527 (h3 : 2527 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2527 ∧ 2527 < b ∧ a + b = 2 * 2527 :=
  ⟨2503, 2551, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2528 (h3 : 2528 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2528 ∧ 2528 < b ∧ a + b = 2 * 2528 :=
  absurd (by decide) h3
private theorem exists_2529 (h3 : 2529 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2529 ∧ 2529 < b ∧ a + b = 2 * 2529 :=
  ⟨2467, 2591, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2530 (h3 : 2530 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2530 ∧ 2530 < b ∧ a + b = 2 * 2530 :=
  ⟨2521, 2539, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2531 (h3 : 2531 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2531 ∧ 2531 < b ∧ a + b = 2 * 2531 :=
  absurd (by decide) h3
private theorem exists_2532 (h3 : 2532 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2532 ∧ 2532 < b ∧ a + b = 2 * 2532 :=
  ⟨2521, 2543, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2533 (h3 : 2533 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2533 ∧ 2533 < b ∧ a + b = 2 * 2533 :=
  ⟨2473, 2593, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2534 (h3 : 2534 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2534 ∧ 2534 < b ∧ a + b = 2 * 2534 :=
  absurd (by decide) h3
private theorem exists_2535 (h3 : 2535 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2535 ∧ 2535 < b ∧ a + b = 2 * 2535 :=
  ⟨2531, 2539, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2536 (h3 : 2536 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2536 ∧ 2536 < b ∧ a + b = 2 * 2536 :=
  ⟨2521, 2551, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2537 (h3 : 2537 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2537 ∧ 2537 < b ∧ a + b = 2 * 2537 :=
  absurd (by decide) h3
private theorem exists_2538 (h3 : 2538 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2538 ∧ 2538 < b ∧ a + b = 2 * 2538 :=
  ⟨2467, 2609, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2539 (h3 : 2539 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2539 ∧ 2539 < b ∧ a + b = 2 * 2539 :=
  ⟨2521, 2557, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2540 (h3 : 2540 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2540 ∧ 2540 < b ∧ a + b = 2 * 2540 :=
  absurd (by decide) h3
private theorem exists_2541 (h3 : 2541 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2541 ∧ 2541 < b ∧ a + b = 2 * 2541 :=
  ⟨2539, 2543, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2542 (h3 : 2542 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2542 ∧ 2542 < b ∧ a + b = 2 * 2542 :=
  ⟨2467, 2617, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2543 (h3 : 2543 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2543 ∧ 2543 < b ∧ a + b = 2 * 2543 :=
  absurd (by decide) h3
private theorem exists_2544 (h3 : 2544 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2544 ∧ 2544 < b ∧ a + b = 2 * 2544 :=
  ⟨2539, 2549, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2545 (h3 : 2545 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2545 ∧ 2545 < b ∧ a + b = 2 * 2545 :=
  ⟨2539, 2551, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2546 (h3 : 2546 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2546 ∧ 2546 < b ∧ a + b = 2 * 2546 :=
  absurd (by decide) h3
private theorem exists_2547 (h3 : 2547 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2547 ∧ 2547 < b ∧ a + b = 2 * 2547 :=
  ⟨2543, 2551, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2548 (h3 : 2548 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2548 ∧ 2548 < b ∧ a + b = 2 * 2548 :=
  ⟨2539, 2557, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2549 (h3 : 2549 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2549 ∧ 2549 < b ∧ a + b = 2 * 2549 :=
  absurd (by decide) h3
private theorem exists_2550 (h3 : 2550 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2550 ∧ 2550 < b ∧ a + b = 2 * 2550 :=
  ⟨2549, 2551, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2551 (h3 : 2551 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2551 ∧ 2551 < b ∧ a + b = 2 * 2551 :=
  ⟨2389, 2713, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2552 (h3 : 2552 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2552 ∧ 2552 < b ∧ a + b = 2 * 2552 :=
  absurd (by decide) h3
private theorem exists_2553 (h3 : 2553 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2553 ∧ 2553 < b ∧ a + b = 2 * 2553 :=
  ⟨2549, 2557, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2554 (h3 : 2554 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2554 ∧ 2554 < b ∧ a + b = 2 * 2554 :=
  ⟨2551, 2557, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2555 (h3 : 2555 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2555 ∧ 2555 < b ∧ a + b = 2 * 2555 :=
  absurd (by decide) h3
private theorem exists_2556 (h3 : 2556 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2556 ∧ 2556 < b ∧ a + b = 2 * 2556 :=
  ⟨2521, 2591, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2557 (h3 : 2557 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2557 ∧ 2557 < b ∧ a + b = 2 * 2557 :=
  ⟨2521, 2593, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2558 (h3 : 2558 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2558 ∧ 2558 < b ∧ a + b = 2 * 2558 :=
  absurd (by decide) h3
private theorem exists_2559 (h3 : 2559 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2559 ∧ 2559 < b ∧ a + b = 2 * 2559 :=
  ⟨2539, 2579, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2560 (h3 : 2560 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2560 ∧ 2560 < b ∧ a + b = 2 * 2560 :=
  ⟨2503, 2617, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2561 (h3 : 2561 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2561 ∧ 2561 < b ∧ a + b = 2 * 2561 :=
  absurd (by decide) h3
private theorem exists_2562 (h3 : 2562 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2562 ∧ 2562 < b ∧ a + b = 2 * 2562 :=
  ⟨2531, 2593, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2563 (h3 : 2563 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2563 ∧ 2563 < b ∧ a + b = 2 * 2563 :=
  ⟨2467, 2659, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2564 (h3 : 2564 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2564 ∧ 2564 < b ∧ a + b = 2 * 2564 :=
  absurd (by decide) h3
private theorem exists_2565 (h3 : 2565 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2565 ∧ 2565 < b ∧ a + b = 2 * 2565 :=
  ⟨2551, 2579, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2566 (h3 : 2566 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2566 ∧ 2566 < b ∧ a + b = 2 * 2566 :=
  ⟨2539, 2593, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2567 (h3 : 2567 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2567 ∧ 2567 < b ∧ a + b = 2 * 2567 :=
  absurd (by decide) h3
private theorem exists_2568 (h3 : 2568 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2568 ∧ 2568 < b ∧ a + b = 2 * 2568 :=
  ⟨2557, 2579, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2569 (h3 : 2569 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2569 ∧ 2569 < b ∧ a + b = 2 * 2569 :=
  ⟨2521, 2617, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2570 (h3 : 2570 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2570 ∧ 2570 < b ∧ a + b = 2 * 2570 :=
  absurd (by decide) h3
private theorem exists_2571 (h3 : 2571 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2571 ∧ 2571 < b ∧ a + b = 2 * 2571 :=
  ⟨2551, 2591, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2572 (h3 : 2572 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2572 ∧ 2572 < b ∧ a + b = 2 * 2572 :=
  ⟨2551, 2593, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2573 (h3 : 2573 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2573 ∧ 2573 < b ∧ a + b = 2 * 2573 :=
  absurd (by decide) h3
private theorem exists_2574 (h3 : 2574 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2574 ∧ 2574 < b ∧ a + b = 2 * 2574 :=
  ⟨2557, 2591, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2575 (h3 : 2575 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2575 ∧ 2575 < b ∧ a + b = 2 * 2575 :=
  ⟨2557, 2593, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2576 (h3 : 2576 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2576 ∧ 2576 < b ∧ a + b = 2 * 2576 :=
  absurd (by decide) h3
private theorem exists_2577 (h3 : 2577 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2577 ∧ 2577 < b ∧ a + b = 2 * 2577 :=
  ⟨2521, 2633, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2578 (h3 : 2578 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2578 ∧ 2578 < b ∧ a + b = 2 * 2578 :=
  ⟨2539, 2617, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2579 (h3 : 2579 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2579 ∧ 2579 < b ∧ a + b = 2 * 2579 :=
  absurd (by decide) h3
private theorem exists_2580 (h3 : 2580 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2580 ∧ 2580 < b ∧ a + b = 2 * 2580 :=
  ⟨2551, 2609, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2581 (h3 : 2581 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2581 ∧ 2581 < b ∧ a + b = 2 * 2581 :=
  ⟨2503, 2659, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2582 (h3 : 2582 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2582 ∧ 2582 < b ∧ a + b = 2 * 2582 :=
  absurd (by decide) h3
private theorem exists_2583 (h3 : 2583 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2583 ∧ 2583 < b ∧ a + b = 2 * 2583 :=
  ⟨2557, 2609, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2584 (h3 : 2584 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2584 ∧ 2584 < b ∧ a + b = 2 * 2584 :=
  ⟨2551, 2617, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2585 (h3 : 2585 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2585 ∧ 2585 < b ∧ a + b = 2 * 2585 :=
  absurd (by decide) h3
private theorem exists_2586 (h3 : 2586 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2586 ∧ 2586 < b ∧ a + b = 2 * 2586 :=
  ⟨2579, 2593, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2587 (h3 : 2587 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2587 ∧ 2587 < b ∧ a + b = 2 * 2587 :=
  ⟨2557, 2617, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2588 (h3 : 2588 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2588 ∧ 2588 < b ∧ a + b = 2 * 2588 :=
  absurd (by decide) h3
private theorem exists_2589 (h3 : 2589 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2589 ∧ 2589 < b ∧ a + b = 2 * 2589 :=
  ⟨2557, 2621, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2590 (h3 : 2590 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2590 ∧ 2590 < b ∧ a + b = 2 * 2590 :=
  ⟨2521, 2659, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2591 (h3 : 2591 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2591 ∧ 2591 < b ∧ a + b = 2 * 2591 :=
  absurd (by decide) h3
private theorem exists_2592 (h3 : 2592 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2592 ∧ 2592 < b ∧ a + b = 2 * 2592 :=
  ⟨2591, 2593, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2593 (h3 : 2593 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2593 ∧ 2593 < b ∧ a + b = 2 * 2593 :=
  ⟨2539, 2647, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2594 (h3 : 2594 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2594 ∧ 2594 < b ∧ a + b = 2 * 2594 :=
  absurd (by decide) h3
private theorem exists_2595 (h3 : 2595 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2595 ∧ 2595 < b ∧ a + b = 2 * 2595 :=
  ⟨2557, 2633, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2596 (h3 : 2596 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2596 ∧ 2596 < b ∧ a + b = 2 * 2596 :=
  ⟨2521, 2671, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2597 (h3 : 2597 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2597 ∧ 2597 < b ∧ a + b = 2 * 2597 :=
  absurd (by decide) h3
private theorem exists_2598 (h3 : 2598 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2598 ∧ 2598 < b ∧ a + b = 2 * 2598 :=
  ⟨2579, 2617, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2599 (h3 : 2599 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2599 ∧ 2599 < b ∧ a + b = 2 * 2599 :=
  ⟨2551, 2647, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2600 (h3 : 2600 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2600 ∧ 2600 < b ∧ a + b = 2 * 2600 :=
  absurd (by decide) h3
private theorem exists_2601 (h3 : 2601 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2601 ∧ 2601 < b ∧ a + b = 2 * 2601 :=
  ⟨2593, 2609, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_2452_2476 (n : ℕ) (hlo : 2452 ≤ n) (hhi : n ≤ 2476) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2471 h0
  · exact exists_2472 h0
  · exact exists_2473 h0
  · exact exists_2474 h0
  · exact exists_2475 h0
  · exact exists_2476 h0
private theorem block_2477_2501 (n : ℕ) (hlo : 2477 ≤ n) (hhi : n ≤ 2501) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2496 h0
  · exact exists_2497 h0
  · exact exists_2498 h0
  · exact exists_2499 h0
  · exact exists_2500 h0
  · exact exists_2501 h0
private theorem block_2502_2526 (n : ℕ) (hlo : 2502 ≤ n) (hhi : n ≤ 2526) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2521 h0
  · exact exists_2522 h0
  · exact exists_2523 h0
  · exact exists_2524 h0
  · exact exists_2525 h0
  · exact exists_2526 h0
private theorem block_2527_2551 (n : ℕ) (hlo : 2527 ≤ n) (hhi : n ≤ 2551) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2546 h0
  · exact exists_2547 h0
  · exact exists_2548 h0
  · exact exists_2549 h0
  · exact exists_2550 h0
  · exact exists_2551 h0
private theorem block_2552_2576 (n : ℕ) (hlo : 2552 ≤ n) (hhi : n ≤ 2576) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2571 h0
  · exact exists_2572 h0
  · exact exists_2573 h0
  · exact exists_2574 h0
  · exact exists_2575 h0
  · exact exists_2576 h0
private theorem block_2577_2601 (n : ℕ) (hlo : 2577 ≤ n) (hhi : n ≤ 2601) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2577 h0
  · exact exists_2578 h0
  · exact exists_2579 h0
  · exact exists_2580 h0
  · exact exists_2581 h0
  · exact exists_2582 h0
  · exact exists_2583 h0
  · exact exists_2584 h0
  · exact exists_2585 h0
  · exact exists_2586 h0
  · exact exists_2587 h0
  · exact exists_2588 h0
  · exact exists_2589 h0
  · exact exists_2590 h0
  · exact exists_2591 h0
  · exact exists_2592 h0
  · exact exists_2593 h0
  · exact exists_2594 h0
  · exact exists_2595 h0
  · exact exists_2596 h0
  · exact exists_2597 h0
  · exact exists_2598 h0
  · exact exists_2599 h0
  · exact exists_2600 h0
  · exact exists_2601 h0

private theorem of_range (n : ℕ) (hlo : 2452 ≤ n) (hN : n ≤ 2601) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  rcases Nat.lt_or_ge n 2477 with h2477 | h2477
  · exact block_2452_2476 n hlo (Nat.lt_succ_iff.mp h2477) h0
  rcases Nat.lt_or_ge n 2502 with h2502 | h2502
  · exact block_2477_2501 n h2477 (Nat.lt_succ_iff.mp h2502) h0
  rcases Nat.lt_or_ge n 2527 with h2527 | h2527
  · exact block_2502_2526 n h2502 (Nat.lt_succ_iff.mp h2527) h0
  rcases Nat.lt_or_ge n 2552 with h2552 | h2552
  · exact block_2527_2551 n h2527 (Nat.lt_succ_iff.mp h2552) h0
  rcases Nat.lt_or_ge n 2577 with h2577 | h2577
  · exact block_2552_2576 n h2552 (Nat.lt_succ_iff.mp h2577) h0
  exact block_2577_2601 n h2577 hN h0

def H1 : Prop := ∀ n : ℕ, 2451 < n → n ≤ 2601 → n % 3 ≠ 2 → ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

def H2 : Prop := ∀ n : ℕ, 2601 < n → n % 3 ≠ 2 → ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2452 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2601
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1_H2_R1
