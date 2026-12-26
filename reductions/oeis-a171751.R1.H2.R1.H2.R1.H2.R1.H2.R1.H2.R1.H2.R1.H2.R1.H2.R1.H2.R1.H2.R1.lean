import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4570 (cases in [4421, 4570]). -/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4421 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4421 ∧ (4421 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4422 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4422 ∧ (4422 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4423 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4423 ∧ (4423 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4424 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4424 ∧ (4424 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4425 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4425 ∧ (4425 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4426 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4426 ∧ (4426 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4427 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4427 ∧ (4427 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4428 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4428 ∧ (4428 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4429 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4429 ∧ (4429 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4430 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4430 ∧ (4430 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4431 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4431 ∧ (4431 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4432 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4432 ∧ (4432 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4433 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4433 ∧ (4433 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4434 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4434 ∧ (4434 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4435 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4435 ∧ (4435 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4436 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4436 ∧ (4436 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4437 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4437 ∧ (4437 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4438 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4438 ∧ (4438 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4439 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4439 ∧ (4439 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4440 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4440 ∧ (4440 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4441 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4441 ∧ (4441 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4442 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4442 ∧ (4442 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4443 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4443 ∧ (4443 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4444 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4444 ∧ (4444 * k + 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4445 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4445 ∧ (4445 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4446 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4446 ∧ (4446 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4447 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4447 ∧ (4447 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4448 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4448 ∧ (4448 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4449 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4449 ∧ (4449 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4450 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4450 ∧ (4450 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4451 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4451 ∧ (4451 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4452 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4452 ∧ (4452 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4453 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4453 ∧ (4453 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4454 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4454 ∧ (4454 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4455 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4455 ∧ (4455 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4456 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4456 ∧ (4456 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4457 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4457 ∧ (4457 * k + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4458 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4458 ∧ (4458 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4459 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4459 ∧ (4459 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4460 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4460 ∧ (4460 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4461 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4461 ∧ (4461 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4462 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4462 ∧ (4462 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4463 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4463 ∧ (4463 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4464 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4464 ∧ (4464 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4465 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4465 ∧ (4465 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4466 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4466 ∧ (4466 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4467 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4467 ∧ (4467 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4468 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4468 ∧ (4468 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4469 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4469 ∧ (4469 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4470 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4470 ∧ (4470 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4471 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4471 ∧ (4471 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4472 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4472 ∧ (4472 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4473 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4473 ∧ (4473 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4474 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4474 ∧ (4474 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4475 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4475 ∧ (4475 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4476 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4476 ∧ (4476 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4477 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4477 ∧ (4477 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4478 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4478 ∧ (4478 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4479 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4479 ∧ (4479 * k + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4480 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4480 ∧ (4480 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4481 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4481 ∧ (4481 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4482 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4482 ∧ (4482 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4483 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4483 ∧ (4483 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4484 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4484 ∧ (4484 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4485 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4485 ∧ (4485 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4486 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4486 ∧ (4486 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4487 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4487 ∧ (4487 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4488 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4488 ∧ (4488 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4489 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4489 ∧ (4489 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4490 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4490 ∧ (4490 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4491 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4491 ∧ (4491 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4492 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4492 ∧ (4492 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4493 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4493 ∧ (4493 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4494 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4494 ∧ (4494 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4495 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4495 ∧ (4495 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4496 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4496 ∧ (4496 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4497 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4497 ∧ (4497 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4498 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4498 ∧ (4498 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4499 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4499 ∧ (4499 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4500 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4500 ∧ (4500 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4501 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4501 ∧ (4501 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4502 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4502 ∧ (4502 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4503 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4503 ∧ (4503 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4504 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4504 ∧ (4504 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4505 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4505 ∧ (4505 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4506 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4506 ∧ (4506 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4507 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4507 ∧ (4507 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4508 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4508 ∧ (4508 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4509 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4509 ∧ (4509 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4510 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4510 ∧ (4510 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4511 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4511 ∧ (4511 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4512 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4512 ∧ (4512 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4513 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4513 ∧ (4513 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4514 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4514 ∧ (4514 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4515 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4515 ∧ (4515 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4516 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4516 ∧ (4516 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4517 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4517 ∧ (4517 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4518 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4518 ∧ (4518 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4519 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4519 ∧ (4519 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4520 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4520 ∧ (4520 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4521 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4521 ∧ (4521 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4522 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4522 ∧ (4522 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4523 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4523 ∧ (4523 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4524 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4524 ∧ (4524 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4525 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4525 ∧ (4525 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4526 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4526 ∧ (4526 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4527 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4527 ∧ (4527 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4528 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4528 ∧ (4528 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4529 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4529 ∧ (4529 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4530 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4530 ∧ (4530 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4531 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4531 ∧ (4531 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4532 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4532 ∧ (4532 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4533 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4533 ∧ (4533 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4534 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4534 ∧ (4534 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4535 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4535 ∧ (4535 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4536 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4536 ∧ (4536 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4537 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4537 ∧ (4537 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4538 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4538 ∧ (4538 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4539 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4539 ∧ (4539 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4540 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4540 ∧ (4540 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4541 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4541 ∧ (4541 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4542 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4542 ∧ (4542 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4543 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4543 ∧ (4543 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4544 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4544 ∧ (4544 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4545 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4545 ∧ (4545 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4546 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4546 ∧ (4546 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4547 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4547 ∧ (4547 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4548 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4548 ∧ (4548 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4549 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4549 ∧ (4549 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4550 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4550 ∧ (4550 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4551 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4551 ∧ (4551 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4552 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4552 ∧ (4552 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4553 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4553 ∧ (4553 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4554 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4554 ∧ (4554 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4555 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4555 ∧ (4555 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4556 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4556 ∧ (4556 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4557 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4557 ∧ (4557 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4558 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4558 ∧ (4558 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4559 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4559 ∧ (4559 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4560 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4560 ∧ (4560 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4561 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4561 ∧ (4561 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4562 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4562 ∧ (4562 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4563 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4563 ∧ (4563 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4564 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4564 ∧ (4564 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4565 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4565 ∧ (4565 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4566 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4566 ∧ (4566 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4567 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4567 ∧ (4567 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4568 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4568 ∧ (4568 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4569 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4569 ∧ (4569 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4570 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4570 ∧ (4570 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩

private theorem block_4421_4445 (n : ℕ) (hlo : 4421 ≤ n) (hhi : n ≤ 4445) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4421
  · exact exists_4422
  · exact exists_4423
  · exact exists_4424
  · exact exists_4425
  · exact exists_4426
  · exact exists_4427
  · exact exists_4428
  · exact exists_4429
  · exact exists_4430
  · exact exists_4431
  · exact exists_4432
  · exact exists_4433
  · exact exists_4434
  · exact exists_4435
  · exact exists_4436
  · exact exists_4437
  · exact exists_4438
  · exact exists_4439
  · exact exists_4440
  · exact exists_4441
  · exact exists_4442
  · exact exists_4443
  · exact exists_4444
  · exact exists_4445
private theorem block_4446_4470 (n : ℕ) (hlo : 4446 ≤ n) (hhi : n ≤ 4470) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4446
  · exact exists_4447
  · exact exists_4448
  · exact exists_4449
  · exact exists_4450
  · exact exists_4451
  · exact exists_4452
  · exact exists_4453
  · exact exists_4454
  · exact exists_4455
  · exact exists_4456
  · exact exists_4457
  · exact exists_4458
  · exact exists_4459
  · exact exists_4460
  · exact exists_4461
  · exact exists_4462
  · exact exists_4463
  · exact exists_4464
  · exact exists_4465
  · exact exists_4466
  · exact exists_4467
  · exact exists_4468
  · exact exists_4469
  · exact exists_4470
private theorem block_4471_4495 (n : ℕ) (hlo : 4471 ≤ n) (hhi : n ≤ 4495) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4471
  · exact exists_4472
  · exact exists_4473
  · exact exists_4474
  · exact exists_4475
  · exact exists_4476
  · exact exists_4477
  · exact exists_4478
  · exact exists_4479
  · exact exists_4480
  · exact exists_4481
  · exact exists_4482
  · exact exists_4483
  · exact exists_4484
  · exact exists_4485
  · exact exists_4486
  · exact exists_4487
  · exact exists_4488
  · exact exists_4489
  · exact exists_4490
  · exact exists_4491
  · exact exists_4492
  · exact exists_4493
  · exact exists_4494
  · exact exists_4495
private theorem block_4496_4520 (n : ℕ) (hlo : 4496 ≤ n) (hhi : n ≤ 4520) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4496
  · exact exists_4497
  · exact exists_4498
  · exact exists_4499
  · exact exists_4500
  · exact exists_4501
  · exact exists_4502
  · exact exists_4503
  · exact exists_4504
  · exact exists_4505
  · exact exists_4506
  · exact exists_4507
  · exact exists_4508
  · exact exists_4509
  · exact exists_4510
  · exact exists_4511
  · exact exists_4512
  · exact exists_4513
  · exact exists_4514
  · exact exists_4515
  · exact exists_4516
  · exact exists_4517
  · exact exists_4518
  · exact exists_4519
  · exact exists_4520
private theorem block_4521_4545 (n : ℕ) (hlo : 4521 ≤ n) (hhi : n ≤ 4545) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4521
  · exact exists_4522
  · exact exists_4523
  · exact exists_4524
  · exact exists_4525
  · exact exists_4526
  · exact exists_4527
  · exact exists_4528
  · exact exists_4529
  · exact exists_4530
  · exact exists_4531
  · exact exists_4532
  · exact exists_4533
  · exact exists_4534
  · exact exists_4535
  · exact exists_4536
  · exact exists_4537
  · exact exists_4538
  · exact exists_4539
  · exact exists_4540
  · exact exists_4541
  · exact exists_4542
  · exact exists_4543
  · exact exists_4544
  · exact exists_4545
private theorem block_4546_4570 (n : ℕ) (hlo : 4546 ≤ n) (hhi : n ≤ 4570) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4546
  · exact exists_4547
  · exact exists_4548
  · exact exists_4549
  · exact exists_4550
  · exact exists_4551
  · exact exists_4552
  · exact exists_4553
  · exact exists_4554
  · exact exists_4555
  · exact exists_4556
  · exact exists_4557
  · exact exists_4558
  · exact exists_4559
  · exact exists_4560
  · exact exists_4561
  · exact exists_4562
  · exact exists_4563
  · exact exists_4564
  · exact exists_4565
  · exact exists_4566
  · exact exists_4567
  · exact exists_4568
  · exact exists_4569
  · exact exists_4570

private theorem of_range (n : ℕ) (hlo : 4421 ≤ n) (hN : n ≤ 4570) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  rcases Nat.lt_or_ge n 4446 with h4446 | h4446
  · exact block_4421_4445 n hlo (Nat.lt_succ_iff.mp h4446)
  rcases Nat.lt_or_ge n 4471 with h4471 | h4471
  · exact block_4446_4470 n h4446 (Nat.lt_succ_iff.mp h4471)
  rcases Nat.lt_or_ge n 4496 with h4496 | h4496
  · exact block_4471_4495 n h4471 (Nat.lt_succ_iff.mp h4496)
  rcases Nat.lt_or_ge n 4521 with h4521 | h4521
  · exact block_4496_4520 n h4496 (Nat.lt_succ_iff.mp h4521)
  rcases Nat.lt_or_ge n 4546 with h4546 | h4546
  · exact block_4521_4545 n h4521 (Nat.lt_succ_iff.mp h4546)
  exact block_4546_4570 n h4546 hN

def H1 : Prop := ∀ n : ℕ, 4420 < n → n ≤ 4570 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 4570 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4421 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4570
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
