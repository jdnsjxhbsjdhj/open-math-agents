import OMAReductions.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a187757.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4600 (cases in [4451, 4600]). -/

namespace OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4451 (h1 : 1 < 4451) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4451 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4452 (h1 : 1 < 4452) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4452 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4453 (h1 : 1 < 4453) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4453 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4454 (h1 : 1 < 4454) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4454 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4455 (h1 : 1 < 4455) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4455 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4456 (h1 : 1 < 4456) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4456 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4457 (h1 : 1 < 4457) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4457 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4458 (h1 : 1 < 4458) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4458 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4459 (h1 : 1 < 4459) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4459 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4460 (h1 : 1 < 4460) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4460 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨137, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4461 (h1 : 1 < 4461) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4461 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4462 (h1 : 1 < 4462) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4462 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4463 (h1 : 1 < 4463) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4463 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4464 (h1 : 1 < 4464) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4464 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4465 (h1 : 1 < 4465) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4465 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4466 (h1 : 1 < 4466) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4466 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4467 (h1 : 1 < 4467) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4467 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨670, 3797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4468 (h1 : 1 < 4468) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4468 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4469 (h1 : 1 < 4469) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4469 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4470 (h1 : 1 < 4470) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4470 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4471 (h1 : 1 < 4471) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4471 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4472 (h1 : 1 < 4472) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4472 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4473 (h1 : 1 < 4473) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4473 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4474 (h1 : 1 < 4474) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4474 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4475 (h1 : 1 < 4475) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4475 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4476 (h1 : 1 < 4476) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4476 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨143, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4477 (h1 : 1 < 4477) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4477 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4478 (h1 : 1 < 4478) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4478 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4479 (h1 : 1 < 4479) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4479 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4480 (h1 : 1 < 4480) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4480 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4481 (h1 : 1 < 4481) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4481 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4482 (h1 : 1 < 4482) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4482 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4483 (h1 : 1 < 4483) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4483 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨147, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4484 (h1 : 1 < 4484) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4484 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4485 (h1 : 1 < 4485) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4485 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4486 (h1 : 1 < 4486) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4486 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4487 (h1 : 1 < 4487) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4487 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4488 (h1 : 1 < 4488) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4488 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4489 (h1 : 1 < 4489) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4489 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4490 (h1 : 1 < 4490) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4490 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4491 (h1 : 1 < 4491) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4491 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨268, 4223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4492 (h1 : 1 < 4492) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4492 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4493 (h1 : 1 < 4493) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4493 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4494 (h1 : 1 < 4494) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4494 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4495 (h1 : 1 < 4495) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4495 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨172, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4496 (h1 : 1 < 4496) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4496 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4497 (h1 : 1 < 4497) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4497 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4498 (h1 : 1 < 4498) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4498 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4499 (h1 : 1 < 4499) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4499 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4500 (h1 : 1 < 4500) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4500 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨177, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4501 (h1 : 1 < 4501) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4501 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4502 (h1 : 1 < 4502) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4502 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨565, 3937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4503 (h1 : 1 < 4503) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4503 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4504 (h1 : 1 < 4504) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4504 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4505 (h1 : 1 < 4505) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4505 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4506 (h1 : 1 < 4506) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4506 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨170, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4507 (h1 : 1 < 4507) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4507 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨550, 3957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4508 (h1 : 1 < 4508) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4508 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4509 (h1 : 1 < 4509) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4509 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4510 (h1 : 1 < 4510) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4510 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4511 (h1 : 1 < 4511) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4511 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4512 (h1 : 1 < 4512) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4512 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨135, 4377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4513 (h1 : 1 < 4513) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4513 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4514 (h1 : 1 < 4514) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4514 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4515 (h1 : 1 < 4515) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4515 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4516 (h1 : 1 < 4516) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4516 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4517 (h1 : 1 < 4517) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4517 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4518 (h1 : 1 < 4518) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4518 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4519 (h1 : 1 < 4519) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4519 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4520 (h1 : 1 < 4520) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4520 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4521 (h1 : 1 < 4521) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4521 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4522 (h1 : 1 < 4522) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4522 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4523 (h1 : 1 < 4523) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4523 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4524 (h1 : 1 < 4524) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4524 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4525 (h1 : 1 < 4525) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4525 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨143, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4526 (h1 : 1 < 4526) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4526 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4527 (h1 : 1 < 4527) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4527 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4528 (h1 : 1 < 4528) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4528 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨177, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4529 (h1 : 1 < 4529) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4529 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4530 (h1 : 1 < 4530) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4530 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4531 (h1 : 1 < 4531) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4531 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4532 (h1 : 1 < 4532) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4532 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨325, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4533 (h1 : 1 < 4533) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4533 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4534 (h1 : 1 < 4534) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4534 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4535 (h1 : 1 < 4535) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4535 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4536 (h1 : 1 < 4536) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4536 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4537 (h1 : 1 < 4537) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4537 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4538 (h1 : 1 < 4538) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4538 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4539 (h1 : 1 < 4539) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4539 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨87, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4540 (h1 : 1 < 4540) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4540 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4541 (h1 : 1 < 4541) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4541 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨205, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4542 (h1 : 1 < 4542) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4542 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4543 (h1 : 1 < 4543) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4543 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4544 (h1 : 1 < 4544) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4544 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4545 (h1 : 1 < 4545) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4545 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4546 (h1 : 1 < 4546) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4546 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨213, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4547 (h1 : 1 < 4547) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4547 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4548 (h1 : 1 < 4548) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4548 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4549 (h1 : 1 < 4549) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4549 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4550 (h1 : 1 < 4550) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4550 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4551 (h1 : 1 < 4551) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4551 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4552 (h1 : 1 < 4552) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4552 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4553 (h1 : 1 < 4553) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4553 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4554 (h1 : 1 < 4554) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4554 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4555 (h1 : 1 < 4555) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4555 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4556 (h1 : 1 < 4556) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4556 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4557 (h1 : 1 < 4557) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4557 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4558 (h1 : 1 < 4558) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4558 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4559 (h1 : 1 < 4559) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4559 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4560 (h1 : 1 < 4560) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4560 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨287, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4561 (h1 : 1 < 4561) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4561 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4562 (h1 : 1 < 4562) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4562 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4563 (h1 : 1 < 4563) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4563 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4564 (h1 : 1 < 4564) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4564 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4565 (h1 : 1 < 4565) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4565 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨242, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4566 (h1 : 1 < 4566) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4566 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨215, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4567 (h1 : 1 < 4567) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4567 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨325, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4568 (h1 : 1 < 4568) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4568 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 4491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4569 (h1 : 1 < 4569) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4569 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4570 (h1 : 1 < 4570) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4570 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4571 (h1 : 1 < 4571) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4571 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4572 (h1 : 1 < 4572) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4572 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4573 (h1 : 1 < 4573) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4573 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4574 (h1 : 1 < 4574) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4574 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4575 (h1 : 1 < 4575) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4575 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4576 (h1 : 1 < 4576) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4576 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4577 (h1 : 1 < 4577) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4577 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨555, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4578 (h1 : 1 < 4578) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4578 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4579 (h1 : 1 < 4579) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4579 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4580 (h1 : 1 < 4580) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4580 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨247, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4581 (h1 : 1 < 4581) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4581 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4582 (h1 : 1 < 4582) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4582 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4583 (h1 : 1 < 4583) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4583 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4584 (h1 : 1 < 4584) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4584 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4585 (h1 : 1 < 4585) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4585 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨138, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4586 (h1 : 1 < 4586) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4586 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4587 (h1 : 1 < 4587) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4587 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4588 (h1 : 1 < 4588) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4588 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4589 (h1 : 1 < 4589) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4589 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4590 (h1 : 1 < 4590) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4590 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨138, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4591 (h1 : 1 < 4591) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4591 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4592 (h1 : 1 < 4592) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4592 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨215, 4377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4593 (h1 : 1 < 4593) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4593 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4594 (h1 : 1 < 4594) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4594 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4595 (h1 : 1 < 4595) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4595 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨143, 4452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4596 (h1 : 1 < 4596) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4596 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4597 (h1 : 1 < 4597) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4597 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨215, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4598 (h1 : 1 < 4598) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4598 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4599 (h1 : 1 < 4599) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4599 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨87, 4512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4600 (h1 : 1 < 4600) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4600 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨578, 4022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_4451_4475 (n : ℕ) (hlo : 4451 ≤ n) (hhi : n ≤ 4475) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4451 h0
  · exact exists_4452 h0
  · exact exists_4453 h0
  · exact exists_4454 h0
  · exact exists_4455 h0
  · exact exists_4456 h0
  · exact exists_4457 h0
  · exact exists_4458 h0
  · exact exists_4459 h0
  · exact exists_4460 h0
  · exact exists_4461 h0
  · exact exists_4462 h0
  · exact exists_4463 h0
  · exact exists_4464 h0
  · exact exists_4465 h0
  · exact exists_4466 h0
  · exact exists_4467 h0
  · exact exists_4468 h0
  · exact exists_4469 h0
  · exact exists_4470 h0
  · exact exists_4471 h0
  · exact exists_4472 h0
  · exact exists_4473 h0
  · exact exists_4474 h0
  · exact exists_4475 h0
private theorem block_4476_4500 (n : ℕ) (hlo : 4476 ≤ n) (hhi : n ≤ 4500) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4476 h0
  · exact exists_4477 h0
  · exact exists_4478 h0
  · exact exists_4479 h0
  · exact exists_4480 h0
  · exact exists_4481 h0
  · exact exists_4482 h0
  · exact exists_4483 h0
  · exact exists_4484 h0
  · exact exists_4485 h0
  · exact exists_4486 h0
  · exact exists_4487 h0
  · exact exists_4488 h0
  · exact exists_4489 h0
  · exact exists_4490 h0
  · exact exists_4491 h0
  · exact exists_4492 h0
  · exact exists_4493 h0
  · exact exists_4494 h0
  · exact exists_4495 h0
  · exact exists_4496 h0
  · exact exists_4497 h0
  · exact exists_4498 h0
  · exact exists_4499 h0
  · exact exists_4500 h0
private theorem block_4501_4525 (n : ℕ) (hlo : 4501 ≤ n) (hhi : n ≤ 4525) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4501 h0
  · exact exists_4502 h0
  · exact exists_4503 h0
  · exact exists_4504 h0
  · exact exists_4505 h0
  · exact exists_4506 h0
  · exact exists_4507 h0
  · exact exists_4508 h0
  · exact exists_4509 h0
  · exact exists_4510 h0
  · exact exists_4511 h0
  · exact exists_4512 h0
  · exact exists_4513 h0
  · exact exists_4514 h0
  · exact exists_4515 h0
  · exact exists_4516 h0
  · exact exists_4517 h0
  · exact exists_4518 h0
  · exact exists_4519 h0
  · exact exists_4520 h0
  · exact exists_4521 h0
  · exact exists_4522 h0
  · exact exists_4523 h0
  · exact exists_4524 h0
  · exact exists_4525 h0
private theorem block_4526_4550 (n : ℕ) (hlo : 4526 ≤ n) (hhi : n ≤ 4550) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4526 h0
  · exact exists_4527 h0
  · exact exists_4528 h0
  · exact exists_4529 h0
  · exact exists_4530 h0
  · exact exists_4531 h0
  · exact exists_4532 h0
  · exact exists_4533 h0
  · exact exists_4534 h0
  · exact exists_4535 h0
  · exact exists_4536 h0
  · exact exists_4537 h0
  · exact exists_4538 h0
  · exact exists_4539 h0
  · exact exists_4540 h0
  · exact exists_4541 h0
  · exact exists_4542 h0
  · exact exists_4543 h0
  · exact exists_4544 h0
  · exact exists_4545 h0
  · exact exists_4546 h0
  · exact exists_4547 h0
  · exact exists_4548 h0
  · exact exists_4549 h0
  · exact exists_4550 h0
private theorem block_4551_4575 (n : ℕ) (hlo : 4551 ≤ n) (hhi : n ≤ 4575) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4551 h0
  · exact exists_4552 h0
  · exact exists_4553 h0
  · exact exists_4554 h0
  · exact exists_4555 h0
  · exact exists_4556 h0
  · exact exists_4557 h0
  · exact exists_4558 h0
  · exact exists_4559 h0
  · exact exists_4560 h0
  · exact exists_4561 h0
  · exact exists_4562 h0
  · exact exists_4563 h0
  · exact exists_4564 h0
  · exact exists_4565 h0
  · exact exists_4566 h0
  · exact exists_4567 h0
  · exact exists_4568 h0
  · exact exists_4569 h0
  · exact exists_4570 h0
  · exact exists_4571 h0
  · exact exists_4572 h0
  · exact exists_4573 h0
  · exact exists_4574 h0
  · exact exists_4575 h0
private theorem block_4576_4600 (n : ℕ) (hlo : 4576 ≤ n) (hhi : n ≤ 4600) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4576 h0
  · exact exists_4577 h0
  · exact exists_4578 h0
  · exact exists_4579 h0
  · exact exists_4580 h0
  · exact exists_4581 h0
  · exact exists_4582 h0
  · exact exists_4583 h0
  · exact exists_4584 h0
  · exact exists_4585 h0
  · exact exists_4586 h0
  · exact exists_4587 h0
  · exact exists_4588 h0
  · exact exists_4589 h0
  · exact exists_4590 h0
  · exact exists_4591 h0
  · exact exists_4592 h0
  · exact exists_4593 h0
  · exact exists_4594 h0
  · exact exists_4595 h0
  · exact exists_4596 h0
  · exact exists_4597 h0
  · exact exists_4598 h0
  · exact exists_4599 h0
  · exact exists_4600 h0

private theorem of_range (n : ℕ) (hlo : 4451 ≤ n) (hN : n ≤ 4600) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 4476 with h4476 | h4476
  · exact block_4451_4475 n hlo (Nat.lt_succ_iff.mp h4476) h0
  rcases Nat.lt_or_ge n 4501 with h4501 | h4501
  · exact block_4476_4500 n h4476 (Nat.lt_succ_iff.mp h4501) h0
  rcases Nat.lt_or_ge n 4526 with h4526 | h4526
  · exact block_4501_4525 n h4501 (Nat.lt_succ_iff.mp h4526) h0
  rcases Nat.lt_or_ge n 4551 with h4551 | h4551
  · exact block_4526_4550 n h4526 (Nat.lt_succ_iff.mp h4551) h0
  rcases Nat.lt_or_ge n 4576 with h4576 | h4576
  · exact block_4551_4575 n h4551 (Nat.lt_succ_iff.mp h4576) h0
  exact block_4576_4600 n h4576 hN h0

def H1 : Prop := ∀ n : ℕ, 4450 < n → n ≤ 4600 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop := ∀ n : ℕ, 4600 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 4451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 4600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
