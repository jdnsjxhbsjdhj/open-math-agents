import OMAReductions.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a047160.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4550 (cases in [4401, 4550]). -/

namespace OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4401 : ∃ m : ℕ, m ≤ 4401 ∧ (4401 - m).Prime ∧ (4401 + m).Prime :=
  ⟨62, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4402 : ∃ m : ℕ, m ≤ 4402 ∧ (4402 - m).Prime ∧ (4402 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4403 : ∃ m : ℕ, m ≤ 4403 ∧ (4403 - m).Prime ∧ (4403 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4404 : ∃ m : ℕ, m ≤ 4404 ∧ (4404 - m).Prime ∧ (4404 + m).Prime :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4405 : ∃ m : ℕ, m ≤ 4405 ∧ (4405 - m).Prime ∧ (4405 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4406 : ∃ m : ℕ, m ≤ 4406 ∧ (4406 - m).Prime ∧ (4406 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4407 : ∃ m : ℕ, m ≤ 4407 ∧ (4407 - m).Prime ∧ (4407 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4408 : ∃ m : ℕ, m ≤ 4408 ∧ (4408 - m).Prime ∧ (4408 + m).Prime :=
  ⟨111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4409 : ∃ m : ℕ, m ≤ 4409 ∧ (4409 - m).Prime ∧ (4409 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4410 : ∃ m : ℕ, m ≤ 4410 ∧ (4410 - m).Prime ∧ (4410 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4411 : ∃ m : ℕ, m ≤ 4411 ∧ (4411 - m).Prime ∧ (4411 + m).Prime :=
  ⟨72, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4412 : ∃ m : ℕ, m ≤ 4412 ∧ (4412 - m).Prime ∧ (4412 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4413 : ∃ m : ℕ, m ≤ 4413 ∧ (4413 - m).Prime ∧ (4413 + m).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4414 : ∃ m : ℕ, m ≤ 4414 ∧ (4414 - m).Prime ∧ (4414 + m).Prime :=
  ⟨153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4415 : ∃ m : ℕ, m ≤ 4415 ∧ (4415 - m).Prime ∧ (4415 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4416 : ∃ m : ℕ, m ≤ 4416 ∧ (4416 - m).Prime ∧ (4416 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4417 : ∃ m : ℕ, m ≤ 4417 ∧ (4417 - m).Prime ∧ (4417 + m).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4418 : ∃ m : ℕ, m ≤ 4418 ∧ (4418 - m).Prime ∧ (4418 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4419 : ∃ m : ℕ, m ≤ 4419 ∧ (4419 - m).Prime ∧ (4419 + m).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4420 : ∃ m : ℕ, m ≤ 4420 ∧ (4420 - m).Prime ∧ (4420 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4421 : ∃ m : ℕ, m ≤ 4421 ∧ (4421 - m).Prime ∧ (4421 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4422 : ∃ m : ℕ, m ≤ 4422 ∧ (4422 - m).Prime ∧ (4422 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4423 : ∃ m : ℕ, m ≤ 4423 ∧ (4423 - m).Prime ∧ (4423 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4424 : ∃ m : ℕ, m ≤ 4424 ∧ (4424 - m).Prime ∧ (4424 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4425 : ∃ m : ℕ, m ≤ 4425 ∧ (4425 - m).Prime ∧ (4425 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4426 : ∃ m : ℕ, m ≤ 4426 ∧ (4426 - m).Prime ∧ (4426 + m).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4427 : ∃ m : ℕ, m ≤ 4427 ∧ (4427 - m).Prime ∧ (4427 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4428 : ∃ m : ℕ, m ≤ 4428 ∧ (4428 - m).Prime ∧ (4428 + m).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4429 : ∃ m : ℕ, m ≤ 4429 ∧ (4429 - m).Prime ∧ (4429 + m).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4430 : ∃ m : ℕ, m ≤ 4430 ∧ (4430 - m).Prime ∧ (4430 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4431 : ∃ m : ℕ, m ≤ 4431 ∧ (4431 - m).Prime ∧ (4431 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4432 : ∃ m : ℕ, m ≤ 4432 ∧ (4432 - m).Prime ∧ (4432 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4433 : ∃ m : ℕ, m ≤ 4433 ∧ (4433 - m).Prime ∧ (4433 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4434 : ∃ m : ℕ, m ≤ 4434 ∧ (4434 - m).Prime ∧ (4434 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4435 : ∃ m : ℕ, m ≤ 4435 ∧ (4435 - m).Prime ∧ (4435 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4436 : ∃ m : ℕ, m ≤ 4436 ∧ (4436 - m).Prime ∧ (4436 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4437 : ∃ m : ℕ, m ≤ 4437 ∧ (4437 - m).Prime ∧ (4437 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4438 : ∃ m : ℕ, m ≤ 4438 ∧ (4438 - m).Prime ∧ (4438 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4439 : ∃ m : ℕ, m ≤ 4439 ∧ (4439 - m).Prime ∧ (4439 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4440 : ∃ m : ℕ, m ≤ 4440 ∧ (4440 - m).Prime ∧ (4440 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4441 : ∃ m : ℕ, m ≤ 4441 ∧ (4441 - m).Prime ∧ (4441 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4442 : ∃ m : ℕ, m ≤ 4442 ∧ (4442 - m).Prime ∧ (4442 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4443 : ∃ m : ℕ, m ≤ 4443 ∧ (4443 - m).Prime ∧ (4443 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4444 : ∃ m : ℕ, m ≤ 4444 ∧ (4444 - m).Prime ∧ (4444 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4445 : ∃ m : ℕ, m ≤ 4445 ∧ (4445 - m).Prime ∧ (4445 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4446 : ∃ m : ℕ, m ≤ 4446 ∧ (4446 - m).Prime ∧ (4446 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4447 : ∃ m : ℕ, m ≤ 4447 ∧ (4447 - m).Prime ∧ (4447 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4448 : ∃ m : ℕ, m ≤ 4448 ∧ (4448 - m).Prime ∧ (4448 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4449 : ∃ m : ℕ, m ≤ 4449 ∧ (4449 - m).Prime ∧ (4449 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4450 : ∃ m : ℕ, m ≤ 4450 ∧ (4450 - m).Prime ∧ (4450 + m).Prime :=
  ⟨111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4451 : ∃ m : ℕ, m ≤ 4451 ∧ (4451 - m).Prime ∧ (4451 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4452 : ∃ m : ℕ, m ≤ 4452 ∧ (4452 - m).Prime ∧ (4452 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4453 : ∃ m : ℕ, m ≤ 4453 ∧ (4453 - m).Prime ∧ (4453 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4454 : ∃ m : ℕ, m ≤ 4454 ∧ (4454 - m).Prime ∧ (4454 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4455 : ∃ m : ℕ, m ≤ 4455 ∧ (4455 - m).Prime ∧ (4455 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4456 : ∃ m : ℕ, m ≤ 4456 ∧ (4456 - m).Prime ∧ (4456 + m).Prime :=
  ⟨93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4457 : ∃ m : ℕ, m ≤ 4457 ∧ (4457 - m).Prime ∧ (4457 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4458 : ∃ m : ℕ, m ≤ 4458 ∧ (4458 - m).Prime ∧ (4458 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4459 : ∃ m : ℕ, m ≤ 4459 ∧ (4459 - m).Prime ∧ (4459 + m).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4460 : ∃ m : ℕ, m ≤ 4460 ∧ (4460 - m).Prime ∧ (4460 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4461 : ∃ m : ℕ, m ≤ 4461 ∧ (4461 - m).Prime ∧ (4461 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4462 : ∃ m : ℕ, m ≤ 4462 ∧ (4462 - m).Prime ∧ (4462 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4463 : ∃ m : ℕ, m ≤ 4463 ∧ (4463 - m).Prime ∧ (4463 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4464 : ∃ m : ℕ, m ≤ 4464 ∧ (4464 - m).Prime ∧ (4464 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4465 : ∃ m : ℕ, m ≤ 4465 ∧ (4465 - m).Prime ∧ (4465 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4466 : ∃ m : ℕ, m ≤ 4466 ∧ (4466 - m).Prime ∧ (4466 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4467 : ∃ m : ℕ, m ≤ 4467 ∧ (4467 - m).Prime ∧ (4467 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4468 : ∃ m : ℕ, m ≤ 4468 ∧ (4468 - m).Prime ∧ (4468 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4469 : ∃ m : ℕ, m ≤ 4469 ∧ (4469 - m).Prime ∧ (4469 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4470 : ∃ m : ℕ, m ≤ 4470 ∧ (4470 - m).Prime ∧ (4470 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4471 : ∃ m : ℕ, m ≤ 4471 ∧ (4471 - m).Prime ∧ (4471 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4472 : ∃ m : ℕ, m ≤ 4472 ∧ (4472 - m).Prime ∧ (4472 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4473 : ∃ m : ℕ, m ≤ 4473 ∧ (4473 - m).Prime ∧ (4473 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4474 : ∃ m : ℕ, m ≤ 4474 ∧ (4474 - m).Prime ∧ (4474 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4475 : ∃ m : ℕ, m ≤ 4475 ∧ (4475 - m).Prime ∧ (4475 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4476 : ∃ m : ℕ, m ≤ 4476 ∧ (4476 - m).Prime ∧ (4476 + m).Prime :=
  ⟨85, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4477 : ∃ m : ℕ, m ≤ 4477 ∧ (4477 - m).Prime ∧ (4477 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4478 : ∃ m : ℕ, m ≤ 4478 ∧ (4478 - m).Prime ∧ (4478 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4479 : ∃ m : ℕ, m ≤ 4479 ∧ (4479 - m).Prime ∧ (4479 + m).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4480 : ∃ m : ℕ, m ≤ 4480 ∧ (4480 - m).Prime ∧ (4480 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4481 : ∃ m : ℕ, m ≤ 4481 ∧ (4481 - m).Prime ∧ (4481 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4482 : ∃ m : ℕ, m ≤ 4482 ∧ (4482 - m).Prime ∧ (4482 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4483 : ∃ m : ℕ, m ≤ 4483 ∧ (4483 - m).Prime ∧ (4483 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4484 : ∃ m : ℕ, m ≤ 4484 ∧ (4484 - m).Prime ∧ (4484 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4485 : ∃ m : ℕ, m ≤ 4485 ∧ (4485 - m).Prime ∧ (4485 + m).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4486 : ∃ m : ℕ, m ≤ 4486 ∧ (4486 - m).Prime ∧ (4486 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4487 : ∃ m : ℕ, m ≤ 4487 ∧ (4487 - m).Prime ∧ (4487 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4488 : ∃ m : ℕ, m ≤ 4488 ∧ (4488 - m).Prime ∧ (4488 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4489 : ∃ m : ℕ, m ≤ 4489 ∧ (4489 - m).Prime ∧ (4489 + m).Prime :=
  ⟨132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4490 : ∃ m : ℕ, m ≤ 4490 ∧ (4490 - m).Prime ∧ (4490 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4491 : ∃ m : ℕ, m ≤ 4491 ∧ (4491 - m).Prime ∧ (4491 + m).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4492 : ∃ m : ℕ, m ≤ 4492 ∧ (4492 - m).Prime ∧ (4492 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4493 : ∃ m : ℕ, m ≤ 4493 ∧ (4493 - m).Prime ∧ (4493 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4494 : ∃ m : ℕ, m ≤ 4494 ∧ (4494 - m).Prime ∧ (4494 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4495 : ∃ m : ℕ, m ≤ 4495 ∧ (4495 - m).Prime ∧ (4495 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4496 : ∃ m : ℕ, m ≤ 4496 ∧ (4496 - m).Prime ∧ (4496 + m).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4497 : ∃ m : ℕ, m ≤ 4497 ∧ (4497 - m).Prime ∧ (4497 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4498 : ∃ m : ℕ, m ≤ 4498 ∧ (4498 - m).Prime ∧ (4498 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4499 : ∃ m : ℕ, m ≤ 4499 ∧ (4499 - m).Prime ∧ (4499 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4500 : ∃ m : ℕ, m ≤ 4500 ∧ (4500 - m).Prime ∧ (4500 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4501 : ∃ m : ℕ, m ≤ 4501 ∧ (4501 - m).Prime ∧ (4501 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4502 : ∃ m : ℕ, m ≤ 4502 ∧ (4502 - m).Prime ∧ (4502 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4503 : ∃ m : ℕ, m ≤ 4503 ∧ (4503 - m).Prime ∧ (4503 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4504 : ∃ m : ℕ, m ≤ 4504 ∧ (4504 - m).Prime ∧ (4504 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4505 : ∃ m : ℕ, m ≤ 4505 ∧ (4505 - m).Prime ∧ (4505 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4506 : ∃ m : ℕ, m ≤ 4506 ∧ (4506 - m).Prime ∧ (4506 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4507 : ∃ m : ℕ, m ≤ 4507 ∧ (4507 - m).Prime ∧ (4507 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4508 : ∃ m : ℕ, m ≤ 4508 ∧ (4508 - m).Prime ∧ (4508 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4509 : ∃ m : ℕ, m ≤ 4509 ∧ (4509 - m).Prime ∧ (4509 + m).Prime :=
  ⟨52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4510 : ∃ m : ℕ, m ≤ 4510 ∧ (4510 - m).Prime ∧ (4510 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4511 : ∃ m : ℕ, m ≤ 4511 ∧ (4511 - m).Prime ∧ (4511 + m).Prime :=
  ⟨138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4512 : ∃ m : ℕ, m ≤ 4512 ∧ (4512 - m).Prime ∧ (4512 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4513 : ∃ m : ℕ, m ≤ 4513 ∧ (4513 - m).Prime ∧ (4513 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4514 : ∃ m : ℕ, m ≤ 4514 ∧ (4514 - m).Prime ∧ (4514 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4515 : ∃ m : ℕ, m ≤ 4515 ∧ (4515 - m).Prime ∧ (4515 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4516 : ∃ m : ℕ, m ≤ 4516 ∧ (4516 - m).Prime ∧ (4516 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4517 : ∃ m : ℕ, m ≤ 4517 ∧ (4517 - m).Prime ∧ (4517 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4518 : ∃ m : ℕ, m ≤ 4518 ∧ (4518 - m).Prime ∧ (4518 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4519 : ∃ m : ℕ, m ≤ 4519 ∧ (4519 - m).Prime ∧ (4519 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4520 : ∃ m : ℕ, m ≤ 4520 ∧ (4520 - m).Prime ∧ (4520 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4521 : ∃ m : ℕ, m ≤ 4521 ∧ (4521 - m).Prime ∧ (4521 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4522 : ∃ m : ℕ, m ≤ 4522 ∧ (4522 - m).Prime ∧ (4522 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4523 : ∃ m : ℕ, m ≤ 4523 ∧ (4523 - m).Prime ∧ (4523 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4524 : ∃ m : ℕ, m ≤ 4524 ∧ (4524 - m).Prime ∧ (4524 + m).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4525 : ∃ m : ℕ, m ≤ 4525 ∧ (4525 - m).Prime ∧ (4525 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4526 : ∃ m : ℕ, m ≤ 4526 ∧ (4526 - m).Prime ∧ (4526 + m).Prime :=
  ⟨117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4527 : ∃ m : ℕ, m ≤ 4527 ∧ (4527 - m).Prime ∧ (4527 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4528 : ∃ m : ℕ, m ≤ 4528 ∧ (4528 - m).Prime ∧ (4528 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4529 : ∃ m : ℕ, m ≤ 4529 ∧ (4529 - m).Prime ∧ (4529 + m).Prime :=
  ⟨108, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4530 : ∃ m : ℕ, m ≤ 4530 ∧ (4530 - m).Prime ∧ (4530 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4531 : ∃ m : ℕ, m ≤ 4531 ∧ (4531 - m).Prime ∧ (4531 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4532 : ∃ m : ℕ, m ≤ 4532 ∧ (4532 - m).Prime ∧ (4532 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4533 : ∃ m : ℕ, m ≤ 4533 ∧ (4533 - m).Prime ∧ (4533 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4534 : ∃ m : ℕ, m ≤ 4534 ∧ (4534 - m).Prime ∧ (4534 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4535 : ∃ m : ℕ, m ≤ 4535 ∧ (4535 - m).Prime ∧ (4535 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4536 : ∃ m : ℕ, m ≤ 4536 ∧ (4536 - m).Prime ∧ (4536 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4537 : ∃ m : ℕ, m ≤ 4537 ∧ (4537 - m).Prime ∧ (4537 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4538 : ∃ m : ℕ, m ≤ 4538 ∧ (4538 - m).Prime ∧ (4538 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4539 : ∃ m : ℕ, m ≤ 4539 ∧ (4539 - m).Prime ∧ (4539 + m).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4540 : ∃ m : ℕ, m ≤ 4540 ∧ (4540 - m).Prime ∧ (4540 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4541 : ∃ m : ℕ, m ≤ 4541 ∧ (4541 - m).Prime ∧ (4541 + m).Prime :=
  ⟨132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4542 : ∃ m : ℕ, m ≤ 4542 ∧ (4542 - m).Prime ∧ (4542 + m).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4543 : ∃ m : ℕ, m ≤ 4543 ∧ (4543 - m).Prime ∧ (4543 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4544 : ∃ m : ℕ, m ≤ 4544 ∧ (4544 - m).Prime ∧ (4544 + m).Prime :=
  ⟨93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4545 : ∃ m : ℕ, m ≤ 4545 ∧ (4545 - m).Prime ∧ (4545 + m).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4546 : ∃ m : ℕ, m ≤ 4546 ∧ (4546 - m).Prime ∧ (4546 + m).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4547 : ∃ m : ℕ, m ≤ 4547 ∧ (4547 - m).Prime ∧ (4547 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4548 : ∃ m : ℕ, m ≤ 4548 ∧ (4548 - m).Prime ∧ (4548 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4549 : ∃ m : ℕ, m ≤ 4549 ∧ (4549 - m).Prime ∧ (4549 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4550 : ∃ m : ℕ, m ≤ 4550 ∧ (4550 - m).Prime ∧ (4550 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩

private theorem block_4401_4425 (n : ℕ) (hlo : 4401 ≤ n) (hhi : n ≤ 4425) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4401
  · exact exists_4402
  · exact exists_4403
  · exact exists_4404
  · exact exists_4405
  · exact exists_4406
  · exact exists_4407
  · exact exists_4408
  · exact exists_4409
  · exact exists_4410
  · exact exists_4411
  · exact exists_4412
  · exact exists_4413
  · exact exists_4414
  · exact exists_4415
  · exact exists_4416
  · exact exists_4417
  · exact exists_4418
  · exact exists_4419
  · exact exists_4420
  · exact exists_4421
  · exact exists_4422
  · exact exists_4423
  · exact exists_4424
  · exact exists_4425
private theorem block_4426_4450 (n : ℕ) (hlo : 4426 ≤ n) (hhi : n ≤ 4450) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4446
  · exact exists_4447
  · exact exists_4448
  · exact exists_4449
  · exact exists_4450
private theorem block_4451_4475 (n : ℕ) (hlo : 4451 ≤ n) (hhi : n ≤ 4475) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4471
  · exact exists_4472
  · exact exists_4473
  · exact exists_4474
  · exact exists_4475
private theorem block_4476_4500 (n : ℕ) (hlo : 4476 ≤ n) (hhi : n ≤ 4500) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4496
  · exact exists_4497
  · exact exists_4498
  · exact exists_4499
  · exact exists_4500
private theorem block_4501_4525 (n : ℕ) (hlo : 4501 ≤ n) (hhi : n ≤ 4525) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4521
  · exact exists_4522
  · exact exists_4523
  · exact exists_4524
  · exact exists_4525
private theorem block_4526_4550 (n : ℕ) (hlo : 4526 ≤ n) (hhi : n ≤ 4550) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4546
  · exact exists_4547
  · exact exists_4548
  · exact exists_4549
  · exact exists_4550

private theorem of_range (n : ℕ) (hlo : 4401 ≤ n) (hN : n ≤ 4550) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  rcases Nat.lt_or_ge n 4426 with h4426 | h4426
  · exact block_4401_4425 n hlo (Nat.lt_succ_iff.mp h4426)
  rcases Nat.lt_or_ge n 4451 with h4451 | h4451
  · exact block_4426_4450 n h4426 (Nat.lt_succ_iff.mp h4451)
  rcases Nat.lt_or_ge n 4476 with h4476 | h4476
  · exact block_4451_4475 n h4451 (Nat.lt_succ_iff.mp h4476)
  rcases Nat.lt_or_ge n 4501 with h4501 | h4501
  · exact block_4476_4500 n h4476 (Nat.lt_succ_iff.mp h4501)
  rcases Nat.lt_or_ge n 4526 with h4526 | h4526
  · exact block_4501_4525 n h4501 (Nat.lt_succ_iff.mp h4526)
  exact block_4526_4550 n h4526 hN

def H1 : Prop := ∀ n : ℕ, 4400 < n → n ≤ 4550 → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

def H2 : Prop := ∀ n : ℕ, 4550 < n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4401 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4550
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
