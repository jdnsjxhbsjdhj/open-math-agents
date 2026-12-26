import OMAReductions.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a182481.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3600 (cases in [3451, 3600]). -/

namespace OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3451 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3451 - 1) ∧ Nat.Prime (6 * k * 3451 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3452 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3452 - 1) ∧ Nat.Prime (6 * k * 3452 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3453 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3453 - 1) ∧ Nat.Prime (6 * k * 3453 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3454 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3454 - 1) ∧ Nat.Prime (6 * k * 3454 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3455 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3455 - 1) ∧ Nat.Prime (6 * k * 3455 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3456 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3456 - 1) ∧ Nat.Prime (6 * k * 3456 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3457 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3457 - 1) ∧ Nat.Prime (6 * k * 3457 + 1) :=
  ⟨44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3458 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3458 - 1) ∧ Nat.Prime (6 * k * 3458 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3459 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3459 - 1) ∧ Nat.Prime (6 * k * 3459 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3460 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3460 - 1) ∧ Nat.Prime (6 * k * 3460 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3461 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3461 - 1) ∧ Nat.Prime (6 * k * 3461 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3462 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3462 - 1) ∧ Nat.Prime (6 * k * 3462 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3463 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3463 - 1) ∧ Nat.Prime (6 * k * 3463 + 1) :=
  ⟨70, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3464 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3464 - 1) ∧ Nat.Prime (6 * k * 3464 + 1) :=
  ⟨58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3465 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3465 - 1) ∧ Nat.Prime (6 * k * 3465 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3466 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3466 - 1) ∧ Nat.Prime (6 * k * 3466 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3467 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3467 - 1) ∧ Nat.Prime (6 * k * 3467 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3468 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3468 - 1) ∧ Nat.Prime (6 * k * 3468 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3469 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3469 - 1) ∧ Nat.Prime (6 * k * 3469 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3470 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3470 - 1) ∧ Nat.Prime (6 * k * 3470 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3471 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3471 - 1) ∧ Nat.Prime (6 * k * 3471 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3472 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3472 - 1) ∧ Nat.Prime (6 * k * 3472 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3473 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3473 - 1) ∧ Nat.Prime (6 * k * 3473 + 1) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3474 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3474 - 1) ∧ Nat.Prime (6 * k * 3474 + 1) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3475 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3475 - 1) ∧ Nat.Prime (6 * k * 3475 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3476 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3476 - 1) ∧ Nat.Prime (6 * k * 3476 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3477 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3477 - 1) ∧ Nat.Prime (6 * k * 3477 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3478 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3478 - 1) ∧ Nat.Prime (6 * k * 3478 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3479 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3479 - 1) ∧ Nat.Prime (6 * k * 3479 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3480 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3480 - 1) ∧ Nat.Prime (6 * k * 3480 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3481 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3481 - 1) ∧ Nat.Prime (6 * k * 3481 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3482 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3482 - 1) ∧ Nat.Prime (6 * k * 3482 + 1) :=
  ⟨55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3483 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3483 - 1) ∧ Nat.Prime (6 * k * 3483 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3484 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3484 - 1) ∧ Nat.Prime (6 * k * 3484 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3485 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3485 - 1) ∧ Nat.Prime (6 * k * 3485 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3486 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3486 - 1) ∧ Nat.Prime (6 * k * 3486 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3487 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3487 - 1) ∧ Nat.Prime (6 * k * 3487 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3488 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3488 - 1) ∧ Nat.Prime (6 * k * 3488 + 1) :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3489 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3489 - 1) ∧ Nat.Prime (6 * k * 3489 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3490 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3490 - 1) ∧ Nat.Prime (6 * k * 3490 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3491 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3491 - 1) ∧ Nat.Prime (6 * k * 3491 + 1) :=
  ⟨62, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3492 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3492 - 1) ∧ Nat.Prime (6 * k * 3492 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3493 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3493 - 1) ∧ Nat.Prime (6 * k * 3493 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3494 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3494 - 1) ∧ Nat.Prime (6 * k * 3494 + 1) :=
  ⟨52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3495 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3495 - 1) ∧ Nat.Prime (6 * k * 3495 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3496 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3496 - 1) ∧ Nat.Prime (6 * k * 3496 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3497 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3497 - 1) ∧ Nat.Prime (6 * k * 3497 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3498 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3498 - 1) ∧ Nat.Prime (6 * k * 3498 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3499 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3499 - 1) ∧ Nat.Prime (6 * k * 3499 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3500 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3500 - 1) ∧ Nat.Prime (6 * k * 3500 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3501 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3501 - 1) ∧ Nat.Prime (6 * k * 3501 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3502 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3502 - 1) ∧ Nat.Prime (6 * k * 3502 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3503 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3503 - 1) ∧ Nat.Prime (6 * k * 3503 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3504 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3504 - 1) ∧ Nat.Prime (6 * k * 3504 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3505 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3505 - 1) ∧ Nat.Prime (6 * k * 3505 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3506 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3506 - 1) ∧ Nat.Prime (6 * k * 3506 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3507 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3507 - 1) ∧ Nat.Prime (6 * k * 3507 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3508 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3508 - 1) ∧ Nat.Prime (6 * k * 3508 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3509 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3509 - 1) ∧ Nat.Prime (6 * k * 3509 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3510 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3510 - 1) ∧ Nat.Prime (6 * k * 3510 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3511 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3511 - 1) ∧ Nat.Prime (6 * k * 3511 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3512 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3512 - 1) ∧ Nat.Prime (6 * k * 3512 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3513 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3513 - 1) ∧ Nat.Prime (6 * k * 3513 + 1) :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3514 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3514 - 1) ∧ Nat.Prime (6 * k * 3514 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3515 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3515 - 1) ∧ Nat.Prime (6 * k * 3515 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3516 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3516 - 1) ∧ Nat.Prime (6 * k * 3516 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3517 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3517 - 1) ∧ Nat.Prime (6 * k * 3517 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3518 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3518 - 1) ∧ Nat.Prime (6 * k * 3518 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3519 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3519 - 1) ∧ Nat.Prime (6 * k * 3519 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3520 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3520 - 1) ∧ Nat.Prime (6 * k * 3520 + 1) :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3521 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3521 - 1) ∧ Nat.Prime (6 * k * 3521 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3522 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3522 - 1) ∧ Nat.Prime (6 * k * 3522 + 1) :=
  ⟨44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3523 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3523 - 1) ∧ Nat.Prime (6 * k * 3523 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3524 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3524 - 1) ∧ Nat.Prime (6 * k * 3524 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3525 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3525 - 1) ∧ Nat.Prime (6 * k * 3525 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3526 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3526 - 1) ∧ Nat.Prime (6 * k * 3526 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3527 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3527 - 1) ∧ Nat.Prime (6 * k * 3527 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3528 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3528 - 1) ∧ Nat.Prime (6 * k * 3528 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3529 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3529 - 1) ∧ Nat.Prime (6 * k * 3529 + 1) :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3530 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3530 - 1) ∧ Nat.Prime (6 * k * 3530 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3531 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3531 - 1) ∧ Nat.Prime (6 * k * 3531 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3532 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3532 - 1) ∧ Nat.Prime (6 * k * 3532 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3533 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3533 - 1) ∧ Nat.Prime (6 * k * 3533 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3534 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3534 - 1) ∧ Nat.Prime (6 * k * 3534 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3535 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3535 - 1) ∧ Nat.Prime (6 * k * 3535 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3536 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3536 - 1) ∧ Nat.Prime (6 * k * 3536 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3537 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3537 - 1) ∧ Nat.Prime (6 * k * 3537 + 1) :=
  ⟨55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3538 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3538 - 1) ∧ Nat.Prime (6 * k * 3538 + 1) :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3539 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3539 - 1) ∧ Nat.Prime (6 * k * 3539 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3540 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3540 - 1) ∧ Nat.Prime (6 * k * 3540 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3541 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3541 - 1) ∧ Nat.Prime (6 * k * 3541 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3542 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3542 - 1) ∧ Nat.Prime (6 * k * 3542 + 1) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3543 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3543 - 1) ∧ Nat.Prime (6 * k * 3543 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3544 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3544 - 1) ∧ Nat.Prime (6 * k * 3544 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3545 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3545 - 1) ∧ Nat.Prime (6 * k * 3545 + 1) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3546 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3546 - 1) ∧ Nat.Prime (6 * k * 3546 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3547 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3547 - 1) ∧ Nat.Prime (6 * k * 3547 + 1) :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3548 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3548 - 1) ∧ Nat.Prime (6 * k * 3548 + 1) :=
  ⟨49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3549 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3549 - 1) ∧ Nat.Prime (6 * k * 3549 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3550 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3550 - 1) ∧ Nat.Prime (6 * k * 3550 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3551 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3551 - 1) ∧ Nat.Prime (6 * k * 3551 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3552 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3552 - 1) ∧ Nat.Prime (6 * k * 3552 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3553 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3553 - 1) ∧ Nat.Prime (6 * k * 3553 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3554 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3554 - 1) ∧ Nat.Prime (6 * k * 3554 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3555 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3555 - 1) ∧ Nat.Prime (6 * k * 3555 + 1) :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3556 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3556 - 1) ∧ Nat.Prime (6 * k * 3556 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3557 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3557 - 1) ∧ Nat.Prime (6 * k * 3557 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3558 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3558 - 1) ∧ Nat.Prime (6 * k * 3558 + 1) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3559 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3559 - 1) ∧ Nat.Prime (6 * k * 3559 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3560 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3560 - 1) ∧ Nat.Prime (6 * k * 3560 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3561 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3561 - 1) ∧ Nat.Prime (6 * k * 3561 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3562 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3562 - 1) ∧ Nat.Prime (6 * k * 3562 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3563 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3563 - 1) ∧ Nat.Prime (6 * k * 3563 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3564 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3564 - 1) ∧ Nat.Prime (6 * k * 3564 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3565 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3565 - 1) ∧ Nat.Prime (6 * k * 3565 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3566 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3566 - 1) ∧ Nat.Prime (6 * k * 3566 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3567 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3567 - 1) ∧ Nat.Prime (6 * k * 3567 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3568 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3568 - 1) ∧ Nat.Prime (6 * k * 3568 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3569 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3569 - 1) ∧ Nat.Prime (6 * k * 3569 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3570 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3570 - 1) ∧ Nat.Prime (6 * k * 3570 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3571 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3571 - 1) ∧ Nat.Prime (6 * k * 3571 + 1) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3572 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3572 - 1) ∧ Nat.Prime (6 * k * 3572 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3573 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3573 - 1) ∧ Nat.Prime (6 * k * 3573 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3574 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3574 - 1) ∧ Nat.Prime (6 * k * 3574 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3575 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3575 - 1) ∧ Nat.Prime (6 * k * 3575 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3576 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3576 - 1) ∧ Nat.Prime (6 * k * 3576 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3577 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3577 - 1) ∧ Nat.Prime (6 * k * 3577 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3578 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3578 - 1) ∧ Nat.Prime (6 * k * 3578 + 1) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3579 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3579 - 1) ∧ Nat.Prime (6 * k * 3579 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3580 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3580 - 1) ∧ Nat.Prime (6 * k * 3580 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3581 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3581 - 1) ∧ Nat.Prime (6 * k * 3581 + 1) :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3582 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3582 - 1) ∧ Nat.Prime (6 * k * 3582 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3583 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3583 - 1) ∧ Nat.Prime (6 * k * 3583 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3584 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3584 - 1) ∧ Nat.Prime (6 * k * 3584 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3585 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3585 - 1) ∧ Nat.Prime (6 * k * 3585 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3586 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3586 - 1) ∧ Nat.Prime (6 * k * 3586 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3587 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3587 - 1) ∧ Nat.Prime (6 * k * 3587 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3588 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3588 - 1) ∧ Nat.Prime (6 * k * 3588 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3589 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3589 - 1) ∧ Nat.Prime (6 * k * 3589 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3590 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3590 - 1) ∧ Nat.Prime (6 * k * 3590 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3591 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3591 - 1) ∧ Nat.Prime (6 * k * 3591 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3592 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3592 - 1) ∧ Nat.Prime (6 * k * 3592 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3593 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3593 - 1) ∧ Nat.Prime (6 * k * 3593 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3594 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3594 - 1) ∧ Nat.Prime (6 * k * 3594 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3595 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3595 - 1) ∧ Nat.Prime (6 * k * 3595 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3596 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3596 - 1) ∧ Nat.Prime (6 * k * 3596 + 1) :=
  ⟨70, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3597 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3597 - 1) ∧ Nat.Prime (6 * k * 3597 + 1) :=
  ⟨44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3598 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3598 - 1) ∧ Nat.Prime (6 * k * 3598 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3599 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3599 - 1) ∧ Nat.Prime (6 * k * 3599 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3600 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3600 - 1) ∧ Nat.Prime (6 * k * 3600 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩

private theorem block_3451_3475 (n : ℕ) (hlo : 3451 ≤ n) (hhi : n ≤ 3475) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3451
  · exact exists_3452
  · exact exists_3453
  · exact exists_3454
  · exact exists_3455
  · exact exists_3456
  · exact exists_3457
  · exact exists_3458
  · exact exists_3459
  · exact exists_3460
  · exact exists_3461
  · exact exists_3462
  · exact exists_3463
  · exact exists_3464
  · exact exists_3465
  · exact exists_3466
  · exact exists_3467
  · exact exists_3468
  · exact exists_3469
  · exact exists_3470
  · exact exists_3471
  · exact exists_3472
  · exact exists_3473
  · exact exists_3474
  · exact exists_3475
private theorem block_3476_3500 (n : ℕ) (hlo : 3476 ≤ n) (hhi : n ≤ 3500) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3476
  · exact exists_3477
  · exact exists_3478
  · exact exists_3479
  · exact exists_3480
  · exact exists_3481
  · exact exists_3482
  · exact exists_3483
  · exact exists_3484
  · exact exists_3485
  · exact exists_3486
  · exact exists_3487
  · exact exists_3488
  · exact exists_3489
  · exact exists_3490
  · exact exists_3491
  · exact exists_3492
  · exact exists_3493
  · exact exists_3494
  · exact exists_3495
  · exact exists_3496
  · exact exists_3497
  · exact exists_3498
  · exact exists_3499
  · exact exists_3500
private theorem block_3501_3525 (n : ℕ) (hlo : 3501 ≤ n) (hhi : n ≤ 3525) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3501
  · exact exists_3502
  · exact exists_3503
  · exact exists_3504
  · exact exists_3505
  · exact exists_3506
  · exact exists_3507
  · exact exists_3508
  · exact exists_3509
  · exact exists_3510
  · exact exists_3511
  · exact exists_3512
  · exact exists_3513
  · exact exists_3514
  · exact exists_3515
  · exact exists_3516
  · exact exists_3517
  · exact exists_3518
  · exact exists_3519
  · exact exists_3520
  · exact exists_3521
  · exact exists_3522
  · exact exists_3523
  · exact exists_3524
  · exact exists_3525
private theorem block_3526_3550 (n : ℕ) (hlo : 3526 ≤ n) (hhi : n ≤ 3550) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3526
  · exact exists_3527
  · exact exists_3528
  · exact exists_3529
  · exact exists_3530
  · exact exists_3531
  · exact exists_3532
  · exact exists_3533
  · exact exists_3534
  · exact exists_3535
  · exact exists_3536
  · exact exists_3537
  · exact exists_3538
  · exact exists_3539
  · exact exists_3540
  · exact exists_3541
  · exact exists_3542
  · exact exists_3543
  · exact exists_3544
  · exact exists_3545
  · exact exists_3546
  · exact exists_3547
  · exact exists_3548
  · exact exists_3549
  · exact exists_3550
private theorem block_3551_3575 (n : ℕ) (hlo : 3551 ≤ n) (hhi : n ≤ 3575) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3551
  · exact exists_3552
  · exact exists_3553
  · exact exists_3554
  · exact exists_3555
  · exact exists_3556
  · exact exists_3557
  · exact exists_3558
  · exact exists_3559
  · exact exists_3560
  · exact exists_3561
  · exact exists_3562
  · exact exists_3563
  · exact exists_3564
  · exact exists_3565
  · exact exists_3566
  · exact exists_3567
  · exact exists_3568
  · exact exists_3569
  · exact exists_3570
  · exact exists_3571
  · exact exists_3572
  · exact exists_3573
  · exact exists_3574
  · exact exists_3575
private theorem block_3576_3600 (n : ℕ) (hlo : 3576 ≤ n) (hhi : n ≤ 3600) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3576
  · exact exists_3577
  · exact exists_3578
  · exact exists_3579
  · exact exists_3580
  · exact exists_3581
  · exact exists_3582
  · exact exists_3583
  · exact exists_3584
  · exact exists_3585
  · exact exists_3586
  · exact exists_3587
  · exact exists_3588
  · exact exists_3589
  · exact exists_3590
  · exact exists_3591
  · exact exists_3592
  · exact exists_3593
  · exact exists_3594
  · exact exists_3595
  · exact exists_3596
  · exact exists_3597
  · exact exists_3598
  · exact exists_3599
  · exact exists_3600

private theorem of_range (n : ℕ) (hlo : 3451 ≤ n) (hN : n ≤ 3600) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  rcases Nat.lt_or_ge n 3476 with h3476 | h3476
  · exact block_3451_3475 n hlo (Nat.lt_succ_iff.mp h3476)
  rcases Nat.lt_or_ge n 3501 with h3501 | h3501
  · exact block_3476_3500 n h3476 (Nat.lt_succ_iff.mp h3501)
  rcases Nat.lt_or_ge n 3526 with h3526 | h3526
  · exact block_3501_3525 n h3501 (Nat.lt_succ_iff.mp h3526)
  rcases Nat.lt_or_ge n 3551 with h3551 | h3551
  · exact block_3526_3550 n h3526 (Nat.lt_succ_iff.mp h3551)
  rcases Nat.lt_or_ge n 3576 with h3576 | h3576
  · exact block_3551_3575 n h3551 (Nat.lt_succ_iff.mp h3576)
  exact block_3576_3600 n h3576 hN

def H1 : Prop := ∀ n : ℕ, 3450 < n → n ≤ 3600 → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

def H2 : Prop := ∀ n : ℕ, 3600 < n → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
