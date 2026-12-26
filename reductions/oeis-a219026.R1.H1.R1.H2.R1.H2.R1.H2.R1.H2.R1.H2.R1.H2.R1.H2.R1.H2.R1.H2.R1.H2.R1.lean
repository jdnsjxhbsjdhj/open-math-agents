import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219026.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2650 (cases in [2501, 2650]). -/

namespace OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2501 (ho : Odd 2501) : ∃ p : ℕ, p ≤ 2501 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2501 - p) ∧ Nat.Prime (2 * 2501 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2502 (ho : Odd 2502) : ∃ p : ℕ, p ≤ 2502 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2502 - p) ∧ Nat.Prime (2 * 2502 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2503 (ho : Odd 2503) : ∃ p : ℕ, p ≤ 2503 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2503 - p) ∧ Nat.Prime (2 * 2503 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2504 (ho : Odd 2504) : ∃ p : ℕ, p ≤ 2504 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2504 - p) ∧ Nat.Prime (2 * 2504 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2505 (ho : Odd 2505) : ∃ p : ℕ, p ≤ 2505 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2505 - p) ∧ Nat.Prime (2 * 2505 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2506 (ho : Odd 2506) : ∃ p : ℕ, p ≤ 2506 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2506 - p) ∧ Nat.Prime (2 * 2506 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2507 (ho : Odd 2507) : ∃ p : ℕ, p ≤ 2507 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2507 - p) ∧ Nat.Prime (2 * 2507 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2508 (ho : Odd 2508) : ∃ p : ℕ, p ≤ 2508 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2508 - p) ∧ Nat.Prime (2 * 2508 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2509 (ho : Odd 2509) : ∃ p : ℕ, p ≤ 2509 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2509 - p) ∧ Nat.Prime (2 * 2509 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2510 (ho : Odd 2510) : ∃ p : ℕ, p ≤ 2510 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2510 - p) ∧ Nat.Prime (2 * 2510 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2511 (ho : Odd 2511) : ∃ p : ℕ, p ≤ 2511 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2511 - p) ∧ Nat.Prime (2 * 2511 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2512 (ho : Odd 2512) : ∃ p : ℕ, p ≤ 2512 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2512 - p) ∧ Nat.Prime (2 * 2512 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2513 (ho : Odd 2513) : ∃ p : ℕ, p ≤ 2513 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2513 - p) ∧ Nat.Prime (2 * 2513 + p - 2) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2514 (ho : Odd 2514) : ∃ p : ℕ, p ≤ 2514 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2514 - p) ∧ Nat.Prime (2 * 2514 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2515 (ho : Odd 2515) : ∃ p : ℕ, p ≤ 2515 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2515 - p) ∧ Nat.Prime (2 * 2515 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2516 (ho : Odd 2516) : ∃ p : ℕ, p ≤ 2516 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2516 - p) ∧ Nat.Prime (2 * 2516 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2517 (ho : Odd 2517) : ∃ p : ℕ, p ≤ 2517 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2517 - p) ∧ Nat.Prime (2 * 2517 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2518 (ho : Odd 2518) : ∃ p : ℕ, p ≤ 2518 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2518 - p) ∧ Nat.Prime (2 * 2518 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2519 (ho : Odd 2519) : ∃ p : ℕ, p ≤ 2519 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2519 - p) ∧ Nat.Prime (2 * 2519 + p - 2) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2520 (ho : Odd 2520) : ∃ p : ℕ, p ≤ 2520 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2520 - p) ∧ Nat.Prime (2 * 2520 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2521 (ho : Odd 2521) : ∃ p : ℕ, p ≤ 2521 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2521 - p) ∧ Nat.Prime (2 * 2521 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2522 (ho : Odd 2522) : ∃ p : ℕ, p ≤ 2522 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2522 - p) ∧ Nat.Prime (2 * 2522 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2523 (ho : Odd 2523) : ∃ p : ℕ, p ≤ 2523 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2523 - p) ∧ Nat.Prime (2 * 2523 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2524 (ho : Odd 2524) : ∃ p : ℕ, p ≤ 2524 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2524 - p) ∧ Nat.Prime (2 * 2524 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2525 (ho : Odd 2525) : ∃ p : ℕ, p ≤ 2525 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2525 - p) ∧ Nat.Prime (2 * 2525 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2526 (ho : Odd 2526) : ∃ p : ℕ, p ≤ 2526 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2526 - p) ∧ Nat.Prime (2 * 2526 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2527 (ho : Odd 2527) : ∃ p : ℕ, p ≤ 2527 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2527 - p) ∧ Nat.Prime (2 * 2527 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2528 (ho : Odd 2528) : ∃ p : ℕ, p ≤ 2528 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2528 - p) ∧ Nat.Prime (2 * 2528 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2529 (ho : Odd 2529) : ∃ p : ℕ, p ≤ 2529 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2529 - p) ∧ Nat.Prime (2 * 2529 + p - 2) :=
  ⟨181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2530 (ho : Odd 2530) : ∃ p : ℕ, p ≤ 2530 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2530 - p) ∧ Nat.Prime (2 * 2530 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2531 (ho : Odd 2531) : ∃ p : ℕ, p ≤ 2531 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2531 - p) ∧ Nat.Prime (2 * 2531 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2532 (ho : Odd 2532) : ∃ p : ℕ, p ≤ 2532 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2532 - p) ∧ Nat.Prime (2 * 2532 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2533 (ho : Odd 2533) : ∃ p : ℕ, p ≤ 2533 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2533 - p) ∧ Nat.Prime (2 * 2533 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2534 (ho : Odd 2534) : ∃ p : ℕ, p ≤ 2534 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2534 - p) ∧ Nat.Prime (2 * 2534 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2535 (ho : Odd 2535) : ∃ p : ℕ, p ≤ 2535 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2535 - p) ∧ Nat.Prime (2 * 2535 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2536 (ho : Odd 2536) : ∃ p : ℕ, p ≤ 2536 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2536 - p) ∧ Nat.Prime (2 * 2536 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2537 (ho : Odd 2537) : ∃ p : ℕ, p ≤ 2537 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2537 - p) ∧ Nat.Prime (2 * 2537 + p - 2) :=
  ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2538 (ho : Odd 2538) : ∃ p : ℕ, p ≤ 2538 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2538 - p) ∧ Nat.Prime (2 * 2538 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2539 (ho : Odd 2539) : ∃ p : ℕ, p ≤ 2539 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2539 - p) ∧ Nat.Prime (2 * 2539 + p - 2) :=
  ⟨487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2540 (ho : Odd 2540) : ∃ p : ℕ, p ≤ 2540 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2540 - p) ∧ Nat.Prime (2 * 2540 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2541 (ho : Odd 2541) : ∃ p : ℕ, p ≤ 2541 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2541 - p) ∧ Nat.Prime (2 * 2541 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2542 (ho : Odd 2542) : ∃ p : ℕ, p ≤ 2542 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2542 - p) ∧ Nat.Prime (2 * 2542 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2543 (ho : Odd 2543) : ∃ p : ℕ, p ≤ 2543 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2543 - p) ∧ Nat.Prime (2 * 2543 + p - 2) :=
  ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2544 (ho : Odd 2544) : ∃ p : ℕ, p ≤ 2544 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2544 - p) ∧ Nat.Prime (2 * 2544 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2545 (ho : Odd 2545) : ∃ p : ℕ, p ≤ 2545 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2545 - p) ∧ Nat.Prime (2 * 2545 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2546 (ho : Odd 2546) : ∃ p : ℕ, p ≤ 2546 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2546 - p) ∧ Nat.Prime (2 * 2546 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2547 (ho : Odd 2547) : ∃ p : ℕ, p ≤ 2547 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2547 - p) ∧ Nat.Prime (2 * 2547 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2548 (ho : Odd 2548) : ∃ p : ℕ, p ≤ 2548 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2548 - p) ∧ Nat.Prime (2 * 2548 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2549 (ho : Odd 2549) : ∃ p : ℕ, p ≤ 2549 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2549 - p) ∧ Nat.Prime (2 * 2549 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2550 (ho : Odd 2550) : ∃ p : ℕ, p ≤ 2550 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2550 - p) ∧ Nat.Prime (2 * 2550 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2551 (ho : Odd 2551) : ∃ p : ℕ, p ≤ 2551 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2551 - p) ∧ Nat.Prime (2 * 2551 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2552 (ho : Odd 2552) : ∃ p : ℕ, p ≤ 2552 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2552 - p) ∧ Nat.Prime (2 * 2552 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2553 (ho : Odd 2553) : ∃ p : ℕ, p ≤ 2553 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2553 - p) ∧ Nat.Prime (2 * 2553 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2554 (ho : Odd 2554) : ∃ p : ℕ, p ≤ 2554 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2554 - p) ∧ Nat.Prime (2 * 2554 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2555 (ho : Odd 2555) : ∃ p : ℕ, p ≤ 2555 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2555 - p) ∧ Nat.Prime (2 * 2555 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2556 (ho : Odd 2556) : ∃ p : ℕ, p ≤ 2556 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2556 - p) ∧ Nat.Prime (2 * 2556 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2557 (ho : Odd 2557) : ∃ p : ℕ, p ≤ 2557 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2557 - p) ∧ Nat.Prime (2 * 2557 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2558 (ho : Odd 2558) : ∃ p : ℕ, p ≤ 2558 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2558 - p) ∧ Nat.Prime (2 * 2558 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2559 (ho : Odd 2559) : ∃ p : ℕ, p ≤ 2559 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2559 - p) ∧ Nat.Prime (2 * 2559 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2560 (ho : Odd 2560) : ∃ p : ℕ, p ≤ 2560 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2560 - p) ∧ Nat.Prime (2 * 2560 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2561 (ho : Odd 2561) : ∃ p : ℕ, p ≤ 2561 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2561 - p) ∧ Nat.Prime (2 * 2561 + p - 2) :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2562 (ho : Odd 2562) : ∃ p : ℕ, p ≤ 2562 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2562 - p) ∧ Nat.Prime (2 * 2562 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2563 (ho : Odd 2563) : ∃ p : ℕ, p ≤ 2563 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2563 - p) ∧ Nat.Prime (2 * 2563 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2564 (ho : Odd 2564) : ∃ p : ℕ, p ≤ 2564 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2564 - p) ∧ Nat.Prime (2 * 2564 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2565 (ho : Odd 2565) : ∃ p : ℕ, p ≤ 2565 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2565 - p) ∧ Nat.Prime (2 * 2565 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2566 (ho : Odd 2566) : ∃ p : ℕ, p ≤ 2566 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2566 - p) ∧ Nat.Prime (2 * 2566 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2567 (ho : Odd 2567) : ∃ p : ℕ, p ≤ 2567 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2567 - p) ∧ Nat.Prime (2 * 2567 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2568 (ho : Odd 2568) : ∃ p : ℕ, p ≤ 2568 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2568 - p) ∧ Nat.Prime (2 * 2568 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2569 (ho : Odd 2569) : ∃ p : ℕ, p ≤ 2569 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2569 - p) ∧ Nat.Prime (2 * 2569 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2570 (ho : Odd 2570) : ∃ p : ℕ, p ≤ 2570 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2570 - p) ∧ Nat.Prime (2 * 2570 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2571 (ho : Odd 2571) : ∃ p : ℕ, p ≤ 2571 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2571 - p) ∧ Nat.Prime (2 * 2571 + p - 2) :=
  ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2572 (ho : Odd 2572) : ∃ p : ℕ, p ≤ 2572 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2572 - p) ∧ Nat.Prime (2 * 2572 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2573 (ho : Odd 2573) : ∃ p : ℕ, p ≤ 2573 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2573 - p) ∧ Nat.Prime (2 * 2573 + p - 2) :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2574 (ho : Odd 2574) : ∃ p : ℕ, p ≤ 2574 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2574 - p) ∧ Nat.Prime (2 * 2574 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2575 (ho : Odd 2575) : ∃ p : ℕ, p ≤ 2575 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2575 - p) ∧ Nat.Prime (2 * 2575 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2576 (ho : Odd 2576) : ∃ p : ℕ, p ≤ 2576 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2576 - p) ∧ Nat.Prime (2 * 2576 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2577 (ho : Odd 2577) : ∃ p : ℕ, p ≤ 2577 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2577 - p) ∧ Nat.Prime (2 * 2577 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2578 (ho : Odd 2578) : ∃ p : ℕ, p ≤ 2578 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2578 - p) ∧ Nat.Prime (2 * 2578 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2579 (ho : Odd 2579) : ∃ p : ℕ, p ≤ 2579 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2579 - p) ∧ Nat.Prime (2 * 2579 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2580 (ho : Odd 2580) : ∃ p : ℕ, p ≤ 2580 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2580 - p) ∧ Nat.Prime (2 * 2580 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2581 (ho : Odd 2581) : ∃ p : ℕ, p ≤ 2581 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2581 - p) ∧ Nat.Prime (2 * 2581 + p - 2) :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2582 (ho : Odd 2582) : ∃ p : ℕ, p ≤ 2582 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2582 - p) ∧ Nat.Prime (2 * 2582 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2583 (ho : Odd 2583) : ∃ p : ℕ, p ≤ 2583 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2583 - p) ∧ Nat.Prime (2 * 2583 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2584 (ho : Odd 2584) : ∃ p : ℕ, p ≤ 2584 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2584 - p) ∧ Nat.Prime (2 * 2584 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2585 (ho : Odd 2585) : ∃ p : ℕ, p ≤ 2585 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2585 - p) ∧ Nat.Prime (2 * 2585 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2586 (ho : Odd 2586) : ∃ p : ℕ, p ≤ 2586 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2586 - p) ∧ Nat.Prime (2 * 2586 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2587 (ho : Odd 2587) : ∃ p : ℕ, p ≤ 2587 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2587 - p) ∧ Nat.Prime (2 * 2587 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2588 (ho : Odd 2588) : ∃ p : ℕ, p ≤ 2588 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2588 - p) ∧ Nat.Prime (2 * 2588 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2589 (ho : Odd 2589) : ∃ p : ℕ, p ≤ 2589 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2589 - p) ∧ Nat.Prime (2 * 2589 + p - 2) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2590 (ho : Odd 2590) : ∃ p : ℕ, p ≤ 2590 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2590 - p) ∧ Nat.Prime (2 * 2590 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2591 (ho : Odd 2591) : ∃ p : ℕ, p ≤ 2591 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2591 - p) ∧ Nat.Prime (2 * 2591 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2592 (ho : Odd 2592) : ∃ p : ℕ, p ≤ 2592 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2592 - p) ∧ Nat.Prime (2 * 2592 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2593 (ho : Odd 2593) : ∃ p : ℕ, p ≤ 2593 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2593 - p) ∧ Nat.Prime (2 * 2593 + p - 2) :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2594 (ho : Odd 2594) : ∃ p : ℕ, p ≤ 2594 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2594 - p) ∧ Nat.Prime (2 * 2594 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2595 (ho : Odd 2595) : ∃ p : ℕ, p ≤ 2595 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2595 - p) ∧ Nat.Prime (2 * 2595 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2596 (ho : Odd 2596) : ∃ p : ℕ, p ≤ 2596 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2596 - p) ∧ Nat.Prime (2 * 2596 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2597 (ho : Odd 2597) : ∃ p : ℕ, p ≤ 2597 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2597 - p) ∧ Nat.Prime (2 * 2597 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2598 (ho : Odd 2598) : ∃ p : ℕ, p ≤ 2598 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2598 - p) ∧ Nat.Prime (2 * 2598 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2599 (ho : Odd 2599) : ∃ p : ℕ, p ≤ 2599 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2599 - p) ∧ Nat.Prime (2 * 2599 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2600 (ho : Odd 2600) : ∃ p : ℕ, p ≤ 2600 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2600 - p) ∧ Nat.Prime (2 * 2600 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2601 (ho : Odd 2601) : ∃ p : ℕ, p ≤ 2601 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2601 - p) ∧ Nat.Prime (2 * 2601 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2602 (ho : Odd 2602) : ∃ p : ℕ, p ≤ 2602 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2602 - p) ∧ Nat.Prime (2 * 2602 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2603 (ho : Odd 2603) : ∃ p : ℕ, p ≤ 2603 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2603 - p) ∧ Nat.Prime (2 * 2603 + p - 2) :=
  ⟨233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2604 (ho : Odd 2604) : ∃ p : ℕ, p ≤ 2604 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2604 - p) ∧ Nat.Prime (2 * 2604 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2605 (ho : Odd 2605) : ∃ p : ℕ, p ≤ 2605 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2605 - p) ∧ Nat.Prime (2 * 2605 + p - 2) :=
  ⟨199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2606 (ho : Odd 2606) : ∃ p : ℕ, p ≤ 2606 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2606 - p) ∧ Nat.Prime (2 * 2606 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2607 (ho : Odd 2607) : ∃ p : ℕ, p ≤ 2607 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2607 - p) ∧ Nat.Prime (2 * 2607 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2608 (ho : Odd 2608) : ∃ p : ℕ, p ≤ 2608 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2608 - p) ∧ Nat.Prime (2 * 2608 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2609 (ho : Odd 2609) : ∃ p : ℕ, p ≤ 2609 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2609 - p) ∧ Nat.Prime (2 * 2609 + p - 2) :=
  ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2610 (ho : Odd 2610) : ∃ p : ℕ, p ≤ 2610 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2610 - p) ∧ Nat.Prime (2 * 2610 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2611 (ho : Odd 2611) : ∃ p : ℕ, p ≤ 2611 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2611 - p) ∧ Nat.Prime (2 * 2611 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2612 (ho : Odd 2612) : ∃ p : ℕ, p ≤ 2612 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2612 - p) ∧ Nat.Prime (2 * 2612 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2613 (ho : Odd 2613) : ∃ p : ℕ, p ≤ 2613 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2613 - p) ∧ Nat.Prime (2 * 2613 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2614 (ho : Odd 2614) : ∃ p : ℕ, p ≤ 2614 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2614 - p) ∧ Nat.Prime (2 * 2614 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2615 (ho : Odd 2615) : ∃ p : ℕ, p ≤ 2615 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2615 - p) ∧ Nat.Prime (2 * 2615 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2616 (ho : Odd 2616) : ∃ p : ℕ, p ≤ 2616 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2616 - p) ∧ Nat.Prime (2 * 2616 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2617 (ho : Odd 2617) : ∃ p : ℕ, p ≤ 2617 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2617 - p) ∧ Nat.Prime (2 * 2617 + p - 2) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2618 (ho : Odd 2618) : ∃ p : ℕ, p ≤ 2618 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2618 - p) ∧ Nat.Prime (2 * 2618 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2619 (ho : Odd 2619) : ∃ p : ℕ, p ≤ 2619 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2619 - p) ∧ Nat.Prime (2 * 2619 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2620 (ho : Odd 2620) : ∃ p : ℕ, p ≤ 2620 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2620 - p) ∧ Nat.Prime (2 * 2620 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2621 (ho : Odd 2621) : ∃ p : ℕ, p ≤ 2621 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2621 - p) ∧ Nat.Prime (2 * 2621 + p - 2) :=
  ⟨191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2622 (ho : Odd 2622) : ∃ p : ℕ, p ≤ 2622 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2622 - p) ∧ Nat.Prime (2 * 2622 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2623 (ho : Odd 2623) : ∃ p : ℕ, p ≤ 2623 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2623 - p) ∧ Nat.Prime (2 * 2623 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2624 (ho : Odd 2624) : ∃ p : ℕ, p ≤ 2624 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2624 - p) ∧ Nat.Prime (2 * 2624 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2625 (ho : Odd 2625) : ∃ p : ℕ, p ≤ 2625 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2625 - p) ∧ Nat.Prime (2 * 2625 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2626 (ho : Odd 2626) : ∃ p : ℕ, p ≤ 2626 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2626 - p) ∧ Nat.Prime (2 * 2626 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2627 (ho : Odd 2627) : ∃ p : ℕ, p ≤ 2627 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2627 - p) ∧ Nat.Prime (2 * 2627 + p - 2) :=
  ⟨167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2628 (ho : Odd 2628) : ∃ p : ℕ, p ≤ 2628 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2628 - p) ∧ Nat.Prime (2 * 2628 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2629 (ho : Odd 2629) : ∃ p : ℕ, p ≤ 2629 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2629 - p) ∧ Nat.Prime (2 * 2629 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2630 (ho : Odd 2630) : ∃ p : ℕ, p ≤ 2630 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2630 - p) ∧ Nat.Prime (2 * 2630 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2631 (ho : Odd 2631) : ∃ p : ℕ, p ≤ 2631 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2631 - p) ∧ Nat.Prime (2 * 2631 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2632 (ho : Odd 2632) : ∃ p : ℕ, p ≤ 2632 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2632 - p) ∧ Nat.Prime (2 * 2632 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2633 (ho : Odd 2633) : ∃ p : ℕ, p ≤ 2633 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2633 - p) ∧ Nat.Prime (2 * 2633 + p - 2) :=
  ⟨167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2634 (ho : Odd 2634) : ∃ p : ℕ, p ≤ 2634 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2634 - p) ∧ Nat.Prime (2 * 2634 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2635 (ho : Odd 2635) : ∃ p : ℕ, p ≤ 2635 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2635 - p) ∧ Nat.Prime (2 * 2635 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2636 (ho : Odd 2636) : ∃ p : ℕ, p ≤ 2636 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2636 - p) ∧ Nat.Prime (2 * 2636 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2637 (ho : Odd 2637) : ∃ p : ℕ, p ≤ 2637 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2637 - p) ∧ Nat.Prime (2 * 2637 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2638 (ho : Odd 2638) : ∃ p : ℕ, p ≤ 2638 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2638 - p) ∧ Nat.Prime (2 * 2638 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2639 (ho : Odd 2639) : ∃ p : ℕ, p ≤ 2639 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2639 - p) ∧ Nat.Prime (2 * 2639 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2640 (ho : Odd 2640) : ∃ p : ℕ, p ≤ 2640 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2640 - p) ∧ Nat.Prime (2 * 2640 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2641 (ho : Odd 2641) : ∃ p : ℕ, p ≤ 2641 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2641 - p) ∧ Nat.Prime (2 * 2641 + p - 2) :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2642 (ho : Odd 2642) : ∃ p : ℕ, p ≤ 2642 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2642 - p) ∧ Nat.Prime (2 * 2642 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2643 (ho : Odd 2643) : ∃ p : ℕ, p ≤ 2643 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2643 - p) ∧ Nat.Prime (2 * 2643 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2644 (ho : Odd 2644) : ∃ p : ℕ, p ≤ 2644 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2644 - p) ∧ Nat.Prime (2 * 2644 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2645 (ho : Odd 2645) : ∃ p : ℕ, p ≤ 2645 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2645 - p) ∧ Nat.Prime (2 * 2645 + p - 2) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2646 (ho : Odd 2646) : ∃ p : ℕ, p ≤ 2646 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2646 - p) ∧ Nat.Prime (2 * 2646 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2647 (ho : Odd 2647) : ∃ p : ℕ, p ≤ 2647 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2647 - p) ∧ Nat.Prime (2 * 2647 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2648 (ho : Odd 2648) : ∃ p : ℕ, p ≤ 2648 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2648 - p) ∧ Nat.Prime (2 * 2648 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2649 (ho : Odd 2649) : ∃ p : ℕ, p ≤ 2649 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2649 - p) ∧ Nat.Prime (2 * 2649 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2650 (ho : Odd 2650) : ∃ p : ℕ, p ≤ 2650 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2650 - p) ∧ Nat.Prime (2 * 2650 + p - 2) :=
  absurd ho (by decide)

private theorem block_2501_2525 (n : ℕ) (hlo : 2501 ≤ n) (hhi : n ≤ 2525) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2501 h1
  · exact exists_2502 h1
  · exact exists_2503 h1
  · exact exists_2504 h1
  · exact exists_2505 h1
  · exact exists_2506 h1
  · exact exists_2507 h1
  · exact exists_2508 h1
  · exact exists_2509 h1
  · exact exists_2510 h1
  · exact exists_2511 h1
  · exact exists_2512 h1
  · exact exists_2513 h1
  · exact exists_2514 h1
  · exact exists_2515 h1
  · exact exists_2516 h1
  · exact exists_2517 h1
  · exact exists_2518 h1
  · exact exists_2519 h1
  · exact exists_2520 h1
  · exact exists_2521 h1
  · exact exists_2522 h1
  · exact exists_2523 h1
  · exact exists_2524 h1
  · exact exists_2525 h1
private theorem block_2526_2550 (n : ℕ) (hlo : 2526 ≤ n) (hhi : n ≤ 2550) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2526 h1
  · exact exists_2527 h1
  · exact exists_2528 h1
  · exact exists_2529 h1
  · exact exists_2530 h1
  · exact exists_2531 h1
  · exact exists_2532 h1
  · exact exists_2533 h1
  · exact exists_2534 h1
  · exact exists_2535 h1
  · exact exists_2536 h1
  · exact exists_2537 h1
  · exact exists_2538 h1
  · exact exists_2539 h1
  · exact exists_2540 h1
  · exact exists_2541 h1
  · exact exists_2542 h1
  · exact exists_2543 h1
  · exact exists_2544 h1
  · exact exists_2545 h1
  · exact exists_2546 h1
  · exact exists_2547 h1
  · exact exists_2548 h1
  · exact exists_2549 h1
  · exact exists_2550 h1
private theorem block_2551_2575 (n : ℕ) (hlo : 2551 ≤ n) (hhi : n ≤ 2575) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2551 h1
  · exact exists_2552 h1
  · exact exists_2553 h1
  · exact exists_2554 h1
  · exact exists_2555 h1
  · exact exists_2556 h1
  · exact exists_2557 h1
  · exact exists_2558 h1
  · exact exists_2559 h1
  · exact exists_2560 h1
  · exact exists_2561 h1
  · exact exists_2562 h1
  · exact exists_2563 h1
  · exact exists_2564 h1
  · exact exists_2565 h1
  · exact exists_2566 h1
  · exact exists_2567 h1
  · exact exists_2568 h1
  · exact exists_2569 h1
  · exact exists_2570 h1
  · exact exists_2571 h1
  · exact exists_2572 h1
  · exact exists_2573 h1
  · exact exists_2574 h1
  · exact exists_2575 h1
private theorem block_2576_2600 (n : ℕ) (hlo : 2576 ≤ n) (hhi : n ≤ 2600) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2576 h1
  · exact exists_2577 h1
  · exact exists_2578 h1
  · exact exists_2579 h1
  · exact exists_2580 h1
  · exact exists_2581 h1
  · exact exists_2582 h1
  · exact exists_2583 h1
  · exact exists_2584 h1
  · exact exists_2585 h1
  · exact exists_2586 h1
  · exact exists_2587 h1
  · exact exists_2588 h1
  · exact exists_2589 h1
  · exact exists_2590 h1
  · exact exists_2591 h1
  · exact exists_2592 h1
  · exact exists_2593 h1
  · exact exists_2594 h1
  · exact exists_2595 h1
  · exact exists_2596 h1
  · exact exists_2597 h1
  · exact exists_2598 h1
  · exact exists_2599 h1
  · exact exists_2600 h1
private theorem block_2601_2625 (n : ℕ) (hlo : 2601 ≤ n) (hhi : n ≤ 2625) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2601 h1
  · exact exists_2602 h1
  · exact exists_2603 h1
  · exact exists_2604 h1
  · exact exists_2605 h1
  · exact exists_2606 h1
  · exact exists_2607 h1
  · exact exists_2608 h1
  · exact exists_2609 h1
  · exact exists_2610 h1
  · exact exists_2611 h1
  · exact exists_2612 h1
  · exact exists_2613 h1
  · exact exists_2614 h1
  · exact exists_2615 h1
  · exact exists_2616 h1
  · exact exists_2617 h1
  · exact exists_2618 h1
  · exact exists_2619 h1
  · exact exists_2620 h1
  · exact exists_2621 h1
  · exact exists_2622 h1
  · exact exists_2623 h1
  · exact exists_2624 h1
  · exact exists_2625 h1
private theorem block_2626_2650 (n : ℕ) (hlo : 2626 ≤ n) (hhi : n ≤ 2650) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2626 h1
  · exact exists_2627 h1
  · exact exists_2628 h1
  · exact exists_2629 h1
  · exact exists_2630 h1
  · exact exists_2631 h1
  · exact exists_2632 h1
  · exact exists_2633 h1
  · exact exists_2634 h1
  · exact exists_2635 h1
  · exact exists_2636 h1
  · exact exists_2637 h1
  · exact exists_2638 h1
  · exact exists_2639 h1
  · exact exists_2640 h1
  · exact exists_2641 h1
  · exact exists_2642 h1
  · exact exists_2643 h1
  · exact exists_2644 h1
  · exact exists_2645 h1
  · exact exists_2646 h1
  · exact exists_2647 h1
  · exact exists_2648 h1
  · exact exists_2649 h1
  · exact exists_2650 h1

private theorem of_range (n : ℕ) (hlo : 2501 ≤ n) (hN : n ≤ 2650) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  rcases Nat.lt_or_ge n 2526 with h2526 | h2526
  · exact block_2501_2525 n hlo (Nat.lt_succ_iff.mp h2526) h0 h1
  rcases Nat.lt_or_ge n 2551 with h2551 | h2551
  · exact block_2526_2550 n h2526 (Nat.lt_succ_iff.mp h2551) h0 h1
  rcases Nat.lt_or_ge n 2576 with h2576 | h2576
  · exact block_2551_2575 n h2551 (Nat.lt_succ_iff.mp h2576) h0 h1
  rcases Nat.lt_or_ge n 2601 with h2601 | h2601
  · exact block_2576_2600 n h2576 (Nat.lt_succ_iff.mp h2601) h0 h1
  rcases Nat.lt_or_ge n 2626 with h2626 | h2626
  · exact block_2601_2625 n h2601 (Nat.lt_succ_iff.mp h2626) h0 h1
  exact block_2626_2650 n h2626 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 2500 < n → n ≤ 2650 → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

def H2 : Prop := ∀ n : ℕ, 2650 < n → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 2501 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 2650
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
