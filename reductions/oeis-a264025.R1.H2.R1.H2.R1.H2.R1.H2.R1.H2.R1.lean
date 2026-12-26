import OMAReductions.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a264025.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2600 (cases in [2451, 2600]). -/

namespace OMA.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2451 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2451 ∧ u % 4 = 1 ∧ 8 * (2451 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 49, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2452 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2452 ∧ u % 4 = 1 ∧ 8 * (2452 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 17, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2453 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2453 ∧ u % 4 = 1 ∧ 8 * (2453 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 77, 117, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2454 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2454 ∧ u % 4 = 1 ∧ 8 * (2454 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 17, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2455 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2455 ∧ u % 4 = 1 ∧ 8 * (2455 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 77, 117, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2456 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2456 ∧ u % 4 = 1 ∧ 8 * (2456 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨10, 21, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2457 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2457 ∧ u % 4 = 1 ∧ 8 * (2457 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 17, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2458 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2458 ∧ u % 4 = 1 ∧ 8 * (2458 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 113, 83, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2459 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2459 ∧ u % 4 = 1 ∧ 8 * (2459 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 55, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2460 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2460 ∧ u % 4 = 1 ∧ 8 * (2460 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 93, 105, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2461 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2461 ∧ u % 4 = 1 ∧ 8 * (2461 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 121, 71, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2462 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2462 ∧ u % 4 = 1 ∧ 8 * (2462 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 93, 105, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2463 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2463 ∧ u % 4 = 1 ∧ 8 * (2463 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 121, 71, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2464 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2464 ∧ u % 4 = 1 ∧ 8 * (2464 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 129, 55, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2465 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2465 ∧ u % 4 = 1 ∧ 8 * (2465 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 45, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2466 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2466 ∧ u % 4 = 1 ∧ 8 * (2466 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 121, 71, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2467 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2467 ∧ u % 4 = 1 ∧ 8 * (2467 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 137, 31, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2468 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2468 ∧ u % 4 = 1 ∧ 8 * (2468 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 129, 55, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2469 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2469 ∧ u % 4 = 1 ∧ 8 * (2469 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 137, 31, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2470 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2470 ∧ u % 4 = 1 ∧ 8 * (2470 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 45, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2471 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2471 ∧ u % 4 = 1 ∧ 8 * (2471 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 21, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2472 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2472 ∧ u % 4 = 1 ∧ 8 * (2472 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 137, 31, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2473 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2473 ∧ u % 4 = 1 ∧ 8 * (2473 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 21, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2474 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2474 ∧ u % 4 = 1 ∧ 8 * (2474 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 81, 115, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2475 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2475 ∧ u % 4 = 1 ∧ 8 * (2475 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 121, 71, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2476 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2476 ∧ u % 4 = 1 ∧ 8 * (2476 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 89, 109, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2477 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2477 ∧ u % 4 = 1 ∧ 8 * (2477 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 37, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2478 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2478 ∧ u % 4 = 1 ∧ 8 * (2478 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 89, 109, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2479 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2479 ∧ u % 4 = 1 ∧ 8 * (2479 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 81, 115, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2480 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2480 ∧ u % 4 = 1 ∧ 8 * (2480 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 21, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2481 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2481 ∧ u % 4 = 1 ∧ 8 * (2481 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 89, 109, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2482 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2482 ∧ u % 4 = 1 ∧ 8 * (2482 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 61, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2483 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2483 ∧ u % 4 = 1 ∧ 8 * (2483 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 33, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2484 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2484 ∧ u % 4 = 1 ∧ 8 * (2484 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 61, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2485 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2485 ∧ u % 4 = 1 ∧ 8 * (2485 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 33, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2486 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2486 ∧ u % 4 = 1 ∧ 8 * (2486 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 1, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2487 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2487 ∧ u % 4 = 1 ∧ 8 * (2487 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 57, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2488 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2488 ∧ u % 4 = 1 ∧ 8 * (2488 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 133, 47, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2489 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2489 ∧ u % 4 = 1 ∧ 8 * (2489 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 5, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2490 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2490 ∧ u % 4 = 1 ∧ 8 * (2490 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 133, 47, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2491 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2491 ∧ u % 4 = 1 ∧ 8 * (2491 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 5, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2492 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2492 ∧ u % 4 = 1 ∧ 8 * (2492 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 117, 79, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2493 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2493 ∧ u % 4 = 1 ∧ 8 * (2493 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 133, 47, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2494 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2494 ∧ u % 4 = 1 ∧ 8 * (2494 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 25, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2495 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2495 ∧ u % 4 = 1 ∧ 8 * (2495 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 1, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2496 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2496 ∧ u % 4 = 1 ∧ 8 * (2496 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 9, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2497 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2497 ∧ u % 4 = 1 ∧ 8 * (2497 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 53, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2498 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2498 ∧ u % 4 = 1 ∧ 8 * (2498 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 9, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2499 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2499 ∧ u % 4 = 1 ∧ 8 * (2499 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 53, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2500 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2500 ∧ u % 4 = 1 ∧ 8 * (2500 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 85, 113, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2501 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2501 ∧ u % 4 = 1 ∧ 8 * (2501 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 101, 99, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2502 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2502 ∧ u % 4 = 1 ∧ 8 * (2502 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 85, 113, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2503 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2503 ∧ u % 4 = 1 ∧ 8 * (2503 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 97, 103, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2504 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2504 ∧ u % 4 = 1 ∧ 8 * (2504 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨10, 37, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2505 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2505 ∧ u % 4 = 1 ∧ 8 * (2505 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 97, 103, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2506 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2506 ∧ u % 4 = 1 ∧ 8 * (2506 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 101, 99, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2507 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2507 ∧ u % 4 = 1 ∧ 8 * (2507 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 13, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2508 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2508 ∧ u % 4 = 1 ∧ 8 * (2508 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 97, 103, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2509 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2509 ∧ u % 4 = 1 ∧ 8 * (2509 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 13, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2510 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2510 ∧ u % 4 = 1 ∧ 8 * (2510 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 101, 99, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2511 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2511 ∧ u % 4 = 1 ∧ 8 * (2511 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 53, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2512 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2512 ∧ u % 4 = 1 ∧ 8 * (2512 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 49, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2513 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2513 ∧ u % 4 = 1 ∧ 8 * (2513 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 93, 107, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2514 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2514 ∧ u % 4 = 1 ∧ 8 * (2514 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 141, 15, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2515 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2515 ∧ u % 4 = 1 ∧ 8 * (2515 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 125, 67, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2516 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2516 ∧ u % 4 = 1 ∧ 8 * (2516 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 59, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2517 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2517 ∧ u % 4 = 1 ∧ 8 * (2517 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 125, 67, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2518 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2518 ∧ u % 4 = 1 ∧ 8 * (2518 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 37, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2519 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2519 ∧ u % 4 = 1 ∧ 8 * (2519 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 141, 15, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2520 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2520 ∧ u % 4 = 1 ∧ 8 * (2520 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 37, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2521 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2521 ∧ u % 4 = 1 ∧ 8 * (2521 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 29, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2522 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2522 ∧ u % 4 = 1 ∧ 8 * (2522 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 17, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2523 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2523 ∧ u % 4 = 1 ∧ 8 * (2523 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 29, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2524 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2524 ∧ u % 4 = 1 ∧ 8 * (2524 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 17, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2525 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2525 ∧ u % 4 = 1 ∧ 8 * (2525 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 129, 59, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2526 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2526 ∧ u % 4 = 1 ∧ 8 * (2526 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 29, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2527 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2527 ∧ u % 4 = 1 ∧ 8 * (2527 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 17, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2528 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2528 ∧ u % 4 = 1 ∧ 8 * (2528 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 141, 15, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2529 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2529 ∧ u % 4 = 1 ∧ 8 * (2529 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 125, 67, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2530 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2530 ∧ u % 4 = 1 ∧ 8 * (2530 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 29, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2531 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2531 ∧ u % 4 = 1 ∧ 8 * (2531 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 89, 111, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2532 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2532 ∧ u % 4 = 1 ∧ 8 * (2532 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 45, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2533 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2533 ∧ u % 4 = 1 ∧ 8 * (2533 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 89, 111, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2534 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2534 ∧ u % 4 = 1 ∧ 8 * (2534 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 121, 75, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2535 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2535 ∧ u % 4 = 1 ∧ 8 * (2535 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 29, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2536 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2536 ∧ u % 4 = 1 ∧ 8 * (2536 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 121, 75, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2537 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2537 ∧ u % 4 = 1 ∧ 8 * (2537 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 133, 51, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2538 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2538 ∧ u % 4 = 1 ∧ 8 * (2538 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 37, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2539 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2539 ∧ u % 4 = 1 ∧ 8 * (2539 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 133, 51, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2540 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2540 ∧ u % 4 = 1 ∧ 8 * (2540 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 89, 111, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2541 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2541 ∧ u % 4 = 1 ∧ 8 * (2541 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 21, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2542 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2542 ∧ u % 4 = 1 ∧ 8 * (2542 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 133, 51, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2543 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2543 ∧ u % 4 = 1 ∧ 8 * (2543 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 113, 87, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2544 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2544 ∧ u % 4 = 1 ∧ 8 * (2544 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨12, 137, 31, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2545 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2545 ∧ u % 4 = 1 ∧ 8 * (2545 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 65, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2546 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2546 ∧ u % 4 = 1 ∧ 8 * (2546 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 61, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2547 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2547 ∧ u % 4 = 1 ∧ 8 * (2547 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 65, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2548 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2548 ∧ u % 4 = 1 ∧ 8 * (2548 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 61, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2549 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2549 ∧ u % 4 = 1 ∧ 8 * (2549 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 69, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2550 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2550 ∧ u % 4 = 1 ∧ 8 * (2550 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 65, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2551 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2551 ∧ u % 4 = 1 ∧ 8 * (2551 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 101, 101, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2552 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2552 ∧ u % 4 = 1 ∧ 8 * (2552 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 33, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2553 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2553 ∧ u % 4 = 1 ∧ 8 * (2553 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 101, 101, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2554 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2554 ∧ u % 4 = 1 ∧ 8 * (2554 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 33, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2555 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2555 ∧ u % 4 = 1 ∧ 8 * (2555 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 97, 105, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2556 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2556 ∧ u % 4 = 1 ∧ 8 * (2556 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 101, 101, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2557 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2557 ∧ u % 4 = 1 ∧ 8 * (2557 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 1, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2558 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2558 ∧ u % 4 = 1 ∧ 8 * (2558 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 73, 123, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2559 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2559 ∧ u % 4 = 1 ∧ 8 * (2559 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 1, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2560 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2560 ∧ u % 4 = 1 ∧ 8 * (2560 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 5, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2561 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2561 ∧ u % 4 = 1 ∧ 8 * (2561 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 33, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2562 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2562 ∧ u % 4 = 1 ∧ 8 * (2562 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 5, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2563 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2563 ∧ u % 4 = 1 ∧ 8 * (2563 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 53, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2564 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2564 ∧ u % 4 = 1 ∧ 8 * (2564 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 25, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2565 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2565 ∧ u % 4 = 1 ∧ 8 * (2565 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 53, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2566 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2566 ∧ u % 4 = 1 ∧ 8 * (2566 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 25, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2567 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2567 ∧ u % 4 = 1 ∧ 8 * (2567 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 9, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2568 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2568 ∧ u % 4 = 1 ∧ 8 * (2568 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 53, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2569 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2569 ∧ u % 4 = 1 ∧ 8 * (2569 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 9, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2570 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2570 ∧ u % 4 = 1 ∧ 8 * (2570 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 113, 87, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2571 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2571 ∧ u % 4 = 1 ∧ 8 * (2571 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 1, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2572 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2572 ∧ u % 4 = 1 ∧ 8 * (2572 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 77, 121, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2573 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2573 ∧ u % 4 = 1 ∧ 8 * (2573 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 117, 83, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2574 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2574 ∧ u % 4 = 1 ∧ 8 * (2574 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 77, 121, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2575 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2575 ∧ u % 4 = 1 ∧ 8 * (2575 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 117, 83, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2576 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2576 ∧ u % 4 = 1 ∧ 8 * (2576 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 9, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2577 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2577 ∧ u % 4 = 1 ∧ 8 * (2577 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 63, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2578 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2578 ∧ u % 4 = 1 ∧ 8 * (2578 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 13, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2579 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2579 ∧ u % 4 = 1 ∧ 8 * (2579 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 49, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2580 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2580 ∧ u % 4 = 1 ∧ 8 * (2580 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 13, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2581 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2581 ∧ u % 4 = 1 ∧ 8 * (2581 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 49, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2582 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2582 ∧ u % 4 = 1 ∧ 8 * (2582 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 129, 63, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2583 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2583 ∧ u % 4 = 1 ∧ 8 * (2583 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 13, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2584 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2584 ∧ u % 4 = 1 ∧ 8 * (2584 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 125, 71, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2585 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2585 ∧ u % 4 = 1 ∧ 8 * (2585 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 73, 123, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2586 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2586 ∧ u % 4 = 1 ∧ 8 * (2586 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 125, 71, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2587 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2587 ∧ u % 4 = 1 ∧ 8 * (2587 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 37, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2588 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2588 ∧ u % 4 = 1 ∧ 8 * (2588 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 49, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2589 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2589 ∧ u % 4 = 1 ∧ 8 * (2589 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 37, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2590 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2590 ∧ u % 4 = 1 ∧ 8 * (2590 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 133, 55, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2591 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2591 ∧ u % 4 = 1 ∧ 8 * (2591 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 29, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2592 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2592 ∧ u % 4 = 1 ∧ 8 * (2592 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 133, 55, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2593 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2593 ∧ u % 4 = 1 ∧ 8 * (2593 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 17, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2594 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2594 ∧ u % 4 = 1 ∧ 8 * (2594 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 9, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2595 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2595 ∧ u % 4 = 1 ∧ 8 * (2595 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 17, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2596 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2596 ∧ u % 4 = 1 ∧ 8 * (2596 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 29, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2597 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2597 ∧ u % 4 = 1 ∧ 8 * (2597 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 129, 63, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2598 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2598 ∧ u % 4 = 1 ∧ 8 * (2598 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 17, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2599 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2599 ∧ u % 4 = 1 ∧ 8 * (2599 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 133, 55, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2600 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2600 ∧ u % 4 = 1 ∧ 8 * (2600 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 45, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_2451_2475 (n : ℕ) (hlo : 2451 ≤ n) (hhi : n ≤ 2475) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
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
  · exact exists_2472
  · exact exists_2473
  · exact exists_2474
  · exact exists_2475
private theorem block_2476_2500 (n : ℕ) (hlo : 2476 ≤ n) (hhi : n ≤ 2500) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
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
  · exact exists_2497
  · exact exists_2498
  · exact exists_2499
  · exact exists_2500
private theorem block_2501_2525 (n : ℕ) (hlo : 2501 ≤ n) (hhi : n ≤ 2525) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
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
  · exact exists_2522
  · exact exists_2523
  · exact exists_2524
  · exact exists_2525
private theorem block_2526_2550 (n : ℕ) (hlo : 2526 ≤ n) (hhi : n ≤ 2550) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2526
  · exact exists_2527
  · exact exists_2528
  · exact exists_2529
  · exact exists_2530
  · exact exists_2531
  · exact exists_2532
  · exact exists_2533
  · exact exists_2534
  · exact exists_2535
  · exact exists_2536
  · exact exists_2537
  · exact exists_2538
  · exact exists_2539
  · exact exists_2540
  · exact exists_2541
  · exact exists_2542
  · exact exists_2543
  · exact exists_2544
  · exact exists_2545
  · exact exists_2546
  · exact exists_2547
  · exact exists_2548
  · exact exists_2549
  · exact exists_2550
private theorem block_2551_2575 (n : ℕ) (hlo : 2551 ≤ n) (hhi : n ≤ 2575) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2551
  · exact exists_2552
  · exact exists_2553
  · exact exists_2554
  · exact exists_2555
  · exact exists_2556
  · exact exists_2557
  · exact exists_2558
  · exact exists_2559
  · exact exists_2560
  · exact exists_2561
  · exact exists_2562
  · exact exists_2563
  · exact exists_2564
  · exact exists_2565
  · exact exists_2566
  · exact exists_2567
  · exact exists_2568
  · exact exists_2569
  · exact exists_2570
  · exact exists_2571
  · exact exists_2572
  · exact exists_2573
  · exact exists_2574
  · exact exists_2575
private theorem block_2576_2600 (n : ℕ) (hlo : 2576 ≤ n) (hhi : n ≤ 2600) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2576
  · exact exists_2577
  · exact exists_2578
  · exact exists_2579
  · exact exists_2580
  · exact exists_2581
  · exact exists_2582
  · exact exists_2583
  · exact exists_2584
  · exact exists_2585
  · exact exists_2586
  · exact exists_2587
  · exact exists_2588
  · exact exists_2589
  · exact exists_2590
  · exact exists_2591
  · exact exists_2592
  · exact exists_2593
  · exact exists_2594
  · exact exists_2595
  · exact exists_2596
  · exact exists_2597
  · exact exists_2598
  · exact exists_2599
  · exact exists_2600

private theorem of_range (n : ℕ) (hlo : 2451 ≤ n) (hN : n ≤ 2600) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  rcases Nat.lt_or_ge n 2476 with h2476 | h2476
  · exact block_2451_2475 n hlo (Nat.lt_succ_iff.mp h2476)
  rcases Nat.lt_or_ge n 2501 with h2501 | h2501
  · exact block_2476_2500 n h2476 (Nat.lt_succ_iff.mp h2501)
  rcases Nat.lt_or_ge n 2526 with h2526 | h2526
  · exact block_2501_2525 n h2501 (Nat.lt_succ_iff.mp h2526)
  rcases Nat.lt_or_ge n 2551 with h2551 | h2551
  · exact block_2526_2550 n h2526 (Nat.lt_succ_iff.mp h2551)
  rcases Nat.lt_or_ge n 2576 with h2576 | h2576
  · exact block_2551_2575 n h2551 (Nat.lt_succ_iff.mp h2576)
  exact block_2576_2600 n h2576 hN

def H1 : Prop := ∀ n : ℕ, 2450 < n → n ≤ 2600 → ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

def H2 : Prop := ∀ n : ℕ, 2600 < n → ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
