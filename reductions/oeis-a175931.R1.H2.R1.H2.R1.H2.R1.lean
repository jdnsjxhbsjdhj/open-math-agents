import OMAReductions.R_oeis_a175931_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a175931.R1.H2.R1.H2.R1 at m = 4539 (cases in [4390, 4539]). -/

namespace OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4390 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4390 ∧ 2*v < 4390 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4390-u)-1).Prime ∧ (6*(4390-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4390-v)-1).Prime ∧ (6*(4390-v)+1).Prime :=
  ⟨38, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4391 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4391 ∧ 2*v < 4391 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4391-u)-1).Prime ∧ (6*(4391-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4391-v)-1).Prime ∧ (6*(4391-v)+1).Prime :=
  ⟨58, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4392 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4392 ∧ 2*v < 4392 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4392-u)-1).Prime ∧ (6*(4392-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4392-v)-1).Prime ∧ (6*(4392-v)+1).Prime :=
  ⟨17, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4393 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4393 ∧ 2*v < 4393 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4393-u)-1).Prime ∧ (6*(4393-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4393-v)-1).Prime ∧ (6*(4393-v)+1).Prime :=
  ⟨18, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4394 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4394 ∧ 2*v < 4394 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4394-u)-1).Prime ∧ (6*(4394-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4394-v)-1).Prime ∧ (6*(4394-v)+1).Prime :=
  ⟨17, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4395 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4395 ∧ 2*v < 4395 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4395-u)-1).Prime ∧ (6*(4395-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4395-v)-1).Prime ∧ (6*(4395-v)+1).Prime :=
  ⟨18, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4396 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4396 ∧ 2*v < 4396 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4396-u)-1).Prime ∧ (6*(4396-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4396-v)-1).Prime ∧ (6*(4396-v)+1).Prime :=
  ⟨378, 448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4397 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4397 ∧ 2*v < 4397 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4397-u)-1).Prime ∧ (6*(4397-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4397-v)-1).Prime ∧ (6*(4397-v)+1).Prime :=
  ⟨45, 425, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4398 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4398 ∧ 2*v < 4398 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4398-u)-1).Prime ∧ (6*(4398-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4398-v)-1).Prime ∧ (6*(4398-v)+1).Prime :=
  ⟨23, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4399 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4399 ∧ 2*v < 4399 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4399-u)-1).Prime ∧ (6*(4399-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4399-v)-1).Prime ∧ (6*(4399-v)+1).Prime :=
  ⟨47, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4400 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4400 ∧ 2*v < 4400 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4400-u)-1).Prime ∧ (6*(4400-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4400-v)-1).Prime ∧ (6*(4400-v)+1).Prime :=
  ⟨23, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4401 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4401 ∧ 2*v < 4401 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4401-u)-1).Prime ∧ (6*(4401-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4401-v)-1).Prime ∧ (6*(4401-v)+1).Prime :=
  ⟨138, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4402 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4402 ∧ 2*v < 4402 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4402-u)-1).Prime ∧ (6*(4402-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4402-v)-1).Prime ∧ (6*(4402-v)+1).Prime :=
  ⟨25, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4403 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4403 ∧ 2*v < 4403 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4403-u)-1).Prime ∧ (6*(4403-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4403-v)-1).Prime ∧ (6*(4403-v)+1).Prime :=
  ⟨70, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4404 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4404 ∧ 2*v < 4404 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4404-u)-1).Prime ∧ (6*(4404-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4404-v)-1).Prime ∧ (6*(4404-v)+1).Prime :=
  ⟨52, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4405 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4405 ∧ 2*v < 4405 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4405-u)-1).Prime ∧ (6*(4405-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4405-v)-1).Prime ∧ (6*(4405-v)+1).Prime :=
  ⟨30, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4406 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4406 ∧ 2*v < 4406 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4406-u)-1).Prime ∧ (6*(4406-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4406-v)-1).Prime ∧ (6*(4406-v)+1).Prime :=
  ⟨143, 693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4407 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4407 ∧ 2*v < 4407 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4407-u)-1).Prime ∧ (6*(4407-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4407-v)-1).Prime ∧ (6*(4407-v)+1).Prime :=
  ⟨30, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4408 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4408 ∧ 2*v < 4408 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4408-u)-1).Prime ∧ (6*(4408-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4408-v)-1).Prime ∧ (6*(4408-v)+1).Prime :=
  ⟨33, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4409 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4409 ∧ 2*v < 4409 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4409-u)-1).Prime ∧ (6*(4409-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4409-v)-1).Prime ∧ (6*(4409-v)+1).Prime :=
  ⟨32, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4410 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4410 ∧ 2*v < 4410 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4410-u)-1).Prime ∧ (6*(4410-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4410-v)-1).Prime ∧ (6*(4410-v)+1).Prime :=
  ⟨33, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4411 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4411 ∧ 2*v < 4411 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4411-u)-1).Prime ∧ (6*(4411-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4411-v)-1).Prime ∧ (6*(4411-v)+1).Prime :=
  ⟨103, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4412 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4412 ∧ 2*v < 4412 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4412-u)-1).Prime ∧ (6*(4412-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4412-v)-1).Prime ∧ (6*(4412-v)+1).Prime :=
  ⟨177, 217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4413 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4413 ∧ 2*v < 4413 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4413-u)-1).Prime ∧ (6*(4413-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4413-v)-1).Prime ∧ (6*(4413-v)+1).Prime :=
  ⟨38, 465, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4414 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4414 ∧ 2*v < 4414 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4414-u)-1).Prime ∧ (6*(4414-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4414-v)-1).Prime ∧ (6*(4414-v)+1).Prime :=
  ⟨147, 242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4415 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4415 ∧ 2*v < 4415 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4415-u)-1).Prime ∧ (6*(4415-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4415-v)-1).Prime ∧ (6*(4415-v)+1).Prime :=
  ⟨38, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4416 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4416 ∧ 2*v < 4416 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4416-u)-1).Prime ∧ (6*(4416-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4416-v)-1).Prime ∧ (6*(4416-v)+1).Prime :=
  ⟨578, 688, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4417 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4417 ∧ 2*v < 4417 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4417-u)-1).Prime ∧ (6*(4417-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4417-v)-1).Prime ∧ (6*(4417-v)+1).Prime :=
  ⟨40, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4418 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4418 ∧ 2*v < 4418 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4418-u)-1).Prime ∧ (6*(4418-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4418-v)-1).Prime ∧ (6*(4418-v)+1).Prime :=
  ⟨110, 348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4419 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4419 ∧ 2*v < 4419 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4419-u)-1).Prime ∧ (6*(4419-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4419-v)-1).Prime ∧ (6*(4419-v)+1).Prime :=
  ⟨247, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4420 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4420 ∧ 2*v < 4420 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4420-u)-1).Prime ∧ (6*(4420-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4420-v)-1).Prime ∧ (6*(4420-v)+1).Prime :=
  ⟨45, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4421 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4421 ∧ 2*v < 4421 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4421-u)-1).Prime ∧ (6*(4421-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4421-v)-1).Prime ∧ (6*(4421-v)+1).Prime :=
  ⟨268, 578, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4422 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4422 ∧ 2*v < 4422 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4422-u)-1).Prime ∧ (6*(4422-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4422-v)-1).Prime ∧ (6*(4422-v)+1).Prime :=
  ⟨45, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4423 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4423 ∧ 2*v < 4423 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4423-u)-1).Prime ∧ (6*(4423-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4423-v)-1).Prime ∧ (6*(4423-v)+1).Prime :=
  ⟨205, 270, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4424 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4424 ∧ 2*v < 4424 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4424-u)-1).Prime ∧ (6*(4424-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4424-v)-1).Prime ∧ (6*(4424-v)+1).Prime :=
  ⟨47, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4425 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4425 ∧ 2*v < 4425 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4425-u)-1).Prime ∧ (6*(4425-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4425-v)-1).Prime ∧ (6*(4425-v)+1).Prime :=
  ⟨103, 355, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4426 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4426 ∧ 2*v < 4426 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4426-u)-1).Prime ∧ (6*(4426-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4426-v)-1).Prime ∧ (6*(4426-v)+1).Prime :=
  ⟨588, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4427 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4427 ∧ 2*v < 4427 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4427-u)-1).Prime ∧ (6*(4427-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4427-v)-1).Prime ∧ (6*(4427-v)+1).Prime :=
  ⟨52, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4428 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4428 ∧ 2*v < 4428 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4428-u)-1).Prime ∧ (6*(4428-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4428-v)-1).Prime ∧ (6*(4428-v)+1).Prime :=
  ⟨95, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4429 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4429 ∧ 2*v < 4429 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4429-u)-1).Prime ∧ (6*(4429-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4429-v)-1).Prime ∧ (6*(4429-v)+1).Prime :=
  ⟨52, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4430 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4430 ∧ 2*v < 4430 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4430-u)-1).Prime ∧ (6*(4430-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4430-v)-1).Prime ∧ (6*(4430-v)+1).Prime :=
  ⟨213, 590, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4431 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4431 ∧ 2*v < 4431 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4431-u)-1).Prime ∧ (6*(4431-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4431-v)-1).Prime ∧ (6*(4431-v)+1).Prime :=
  ⟨213, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4432 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4432 ∧ 2*v < 4432 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4432-u)-1).Prime ∧ (6*(4432-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4432-v)-1).Prime ∧ (6*(4432-v)+1).Prime :=
  ⟨110, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4433 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4433 ∧ 2*v < 4433 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4433-u)-1).Prime ∧ (6*(4433-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4433-v)-1).Prime ∧ (6*(4433-v)+1).Prime :=
  ⟨58, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4434 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4434 ∧ 2*v < 4434 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4434-u)-1).Prime ∧ (6*(4434-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4434-v)-1).Prime ∧ (6*(4434-v)+1).Prime :=
  ⟨217, 1127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4435 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4435 ∧ 2*v < 4435 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4435-u)-1).Prime ∧ (6*(4435-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4435-v)-1).Prime ∧ (6*(4435-v)+1).Prime :=
  ⟨58, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4436 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4436 ∧ 2*v < 4436 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4436-u)-1).Prime ∧ (6*(4436-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4436-v)-1).Prime ∧ (6*(4436-v)+1).Prime :=
  ⟨103, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4437 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4437 ∧ 2*v < 4437 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4437-u)-1).Prime ∧ (6*(4437-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4437-v)-1).Prime ∧ (6*(4437-v)+1).Prime :=
  ⟨137, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4438 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4438 ∧ 2*v < 4438 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4438-u)-1).Prime ∧ (6*(4438-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4438-v)-1).Prime ∧ (6*(4438-v)+1).Prime :=
  ⟨138, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4439 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4439 ∧ 2*v < 4439 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4439-u)-1).Prime ∧ (6*(4439-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4439-v)-1).Prime ∧ (6*(4439-v)+1).Prime :=
  ⟨87, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4440 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4440 ∧ 2*v < 4440 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4440-u)-1).Prime ∧ (6*(4440-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4440-v)-1).Prime ∧ (6*(4440-v)+1).Prime :=
  ⟨107, 177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4441 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4441 ∧ 2*v < 4441 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4441-u)-1).Prime ∧ (6*(4441-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4441-v)-1).Prime ∧ (6*(4441-v)+1).Prime :=
  ⟨278, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4442 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4442 ∧ 2*v < 4442 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4442-u)-1).Prime ∧ (6*(4442-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4442-v)-1).Prime ∧ (6*(4442-v)+1).Prime :=
  ⟨175, 247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4443 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4443 ∧ 2*v < 4443 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4443-u)-1).Prime ∧ (6*(4443-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4443-v)-1).Prime ∧ (6*(4443-v)+1).Prime :=
  ⟨110, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4444 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4444 ∧ 2*v < 4444 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4444-u)-1).Prime ∧ (6*(4444-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4444-v)-1).Prime ∧ (6*(4444-v)+1).Prime :=
  ⟨177, 562, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4445 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4445 ∧ 2*v < 4445 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4445-u)-1).Prime ∧ (6*(4445-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4445-v)-1).Prime ∧ (6*(4445-v)+1).Prime :=
  ⟨70, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4446 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4446 ∧ 2*v < 4446 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4446-u)-1).Prime ∧ (6*(4446-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4446-v)-1).Prime ∧ (6*(4446-v)+1).Prime :=
  ⟨138, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4447 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4447 ∧ 2*v < 4447 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4447-u)-1).Prime ∧ (6*(4447-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4447-v)-1).Prime ∧ (6*(4447-v)+1).Prime :=
  ⟨70, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4448 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4448 ∧ 2*v < 4448 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4448-u)-1).Prime ∧ (6*(4448-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4448-v)-1).Prime ∧ (6*(4448-v)+1).Prime :=
  ⟨1, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4449 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4449 ∧ 2*v < 4449 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4449-u)-1).Prime ∧ (6*(4449-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4449-v)-1).Prime ∧ (6*(4449-v)+1).Prime :=
  ⟨2, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4450 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4450 ∧ 2*v < 4450 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4450-u)-1).Prime ∧ (6*(4450-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4450-v)-1).Prime ∧ (6*(4450-v)+1).Prime :=
  ⟨3, 205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4451 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4451 ∧ 2*v < 4451 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4451-u)-1).Prime ∧ (6*(4451-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4451-v)-1).Prime ∧ (6*(4451-v)+1).Prime :=
  ⟨1, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4452 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4452 ∧ 2*v < 4452 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4452-u)-1).Prime ∧ (6*(4452-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4452-v)-1).Prime ∧ (6*(4452-v)+1).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4453 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4453 ∧ 2*v < 4453 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4453-u)-1).Prime ∧ (6*(4453-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4453-v)-1).Prime ∧ (6*(4453-v)+1).Prime :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4454 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4454 ∧ 2*v < 4454 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4454-u)-1).Prime ∧ (6*(4454-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4454-v)-1).Prime ∧ (6*(4454-v)+1).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4455 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4455 ∧ 2*v < 4455 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4455-u)-1).Prime ∧ (6*(4455-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4455-v)-1).Prime ∧ (6*(4455-v)+1).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4456 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4456 ∧ 2*v < 4456 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4456-u)-1).Prime ∧ (6*(4456-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4456-v)-1).Prime ∧ (6*(4456-v)+1).Prime :=
  ⟨1, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4457 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4457 ∧ 2*v < 4457 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4457-u)-1).Prime ∧ (6*(4457-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4457-v)-1).Prime ∧ (6*(4457-v)+1).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4458 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4458 ∧ 2*v < 4458 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4458-u)-1).Prime ∧ (6*(4458-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4458-v)-1).Prime ∧ (6*(4458-v)+1).Prime :=
  ⟨3, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4459 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4459 ∧ 2*v < 4459 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4459-u)-1).Prime ∧ (6*(4459-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4459-v)-1).Prime ∧ (6*(4459-v)+1).Prime :=
  ⟨7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4460 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4460 ∧ 2*v < 4460 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4460-u)-1).Prime ∧ (6*(4460-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4460-v)-1).Prime ∧ (6*(4460-v)+1).Prime :=
  ⟨5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4461 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4461 ∧ 2*v < 4461 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4461-u)-1).Prime ∧ (6*(4461-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4461-v)-1).Prime ∧ (6*(4461-v)+1).Prime :=
  ⟨298, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4462 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4462 ∧ 2*v < 4462 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4462-u)-1).Prime ∧ (6*(4462-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4462-v)-1).Prime ∧ (6*(4462-v)+1).Prime :=
  ⟨7, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4463 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4463 ∧ 2*v < 4463 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4463-u)-1).Prime ∧ (6*(4463-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4463-v)-1).Prime ∧ (6*(4463-v)+1).Prime :=
  ⟨268, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4464 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4464 ∧ 2*v < 4464 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4464-u)-1).Prime ∧ (6*(4464-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4464-v)-1).Prime ∧ (6*(4464-v)+1).Prime :=
  ⟨12, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4465 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4465 ∧ 2*v < 4465 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4465-u)-1).Prime ∧ (6*(4465-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4465-v)-1).Prime ∧ (6*(4465-v)+1).Prime :=
  ⟨10, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4466 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4466 ∧ 2*v < 4466 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4466-u)-1).Prime ∧ (6*(4466-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4466-v)-1).Prime ∧ (6*(4466-v)+1).Prime :=
  ⟨248, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4467 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4467 ∧ 2*v < 4467 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4467-u)-1).Prime ∧ (6*(4467-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4467-v)-1).Prime ∧ (6*(4467-v)+1).Prime :=
  ⟨12, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4468 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4468 ∧ 2*v < 4468 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4468-u)-1).Prime ∧ (6*(4468-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4468-v)-1).Prime ∧ (6*(4468-v)+1).Prime :=
  ⟨18, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4469 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4469 ∧ 2*v < 4469 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4469-u)-1).Prime ∧ (6*(4469-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4469-v)-1).Prime ∧ (6*(4469-v)+1).Prime :=
  ⟨17, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4470 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4470 ∧ 2*v < 4470 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4470-u)-1).Prime ∧ (6*(4470-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4470-v)-1).Prime ∧ (6*(4470-v)+1).Prime :=
  ⟨18, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4471 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4471 ∧ 2*v < 4471 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4471-u)-1).Prime ∧ (6*(4471-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4471-v)-1).Prime ∧ (6*(4471-v)+1).Prime :=
  ⟨138, 628, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4472 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4472 ∧ 2*v < 4472 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4472-u)-1).Prime ∧ (6*(4472-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4472-v)-1).Prime ∧ (6*(4472-v)+1).Prime :=
  ⟨17, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4473 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4473 ∧ 2*v < 4473 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4473-u)-1).Prime ∧ (6*(4473-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4473-v)-1).Prime ∧ (6*(4473-v)+1).Prime :=
  ⟨18, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4474 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4474 ∧ 2*v < 4474 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4474-u)-1).Prime ∧ (6*(4474-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4474-v)-1).Prime ∧ (6*(4474-v)+1).Prime :=
  ⟨712, 872, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4475 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4475 ∧ 2*v < 4475 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4475-u)-1).Prime ∧ (6*(4475-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4475-v)-1).Prime ∧ (6*(4475-v)+1).Prime :=
  ⟨23, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4476 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4476 ∧ 2*v < 4476 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4476-u)-1).Prime ∧ (6*(4476-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4476-v)-1).Prime ∧ (6*(4476-v)+1).Prime :=
  ⟨143, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4477 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4477 ∧ 2*v < 4477 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4477-u)-1).Prime ∧ (6*(4477-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4477-v)-1).Prime ∧ (6*(4477-v)+1).Prime :=
  ⟨25, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4478 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4478 ∧ 2*v < 4478 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4478-u)-1).Prime ∧ (6*(4478-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4478-v)-1).Prime ∧ (6*(4478-v)+1).Prime :=
  ⟨1, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4479 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4479 ∧ 2*v < 4479 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4479-u)-1).Prime ∧ (6*(4479-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4479-v)-1).Prime ∧ (6*(4479-v)+1).Prime :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4480 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4480 ∧ 2*v < 4480 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4480-u)-1).Prime ∧ (6*(4480-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4480-v)-1).Prime ∧ (6*(4480-v)+1).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4481 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4481 ∧ 2*v < 4481 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4481-u)-1).Prime ∧ (6*(4481-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4481-v)-1).Prime ∧ (6*(4481-v)+1).Prime :=
  ⟨1, 543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4482 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4482 ∧ 2*v < 4482 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4482-u)-1).Prime ∧ (6*(4482-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4482-v)-1).Prime ∧ (6*(4482-v)+1).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4483 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4483 ∧ 2*v < 4483 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4483-u)-1).Prime ∧ (6*(4483-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4483-v)-1).Prime ∧ (6*(4483-v)+1).Prime :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4484 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4484 ∧ 2*v < 4484 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4484-u)-1).Prime ∧ (6*(4484-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4484-v)-1).Prime ∧ (6*(4484-v)+1).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4485 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4485 ∧ 2*v < 4485 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4485-u)-1).Prime ∧ (6*(4485-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4485-v)-1).Prime ∧ (6*(4485-v)+1).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4486 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4486 ∧ 2*v < 4486 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4486-u)-1).Prime ∧ (6*(4486-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4486-v)-1).Prime ∧ (6*(4486-v)+1).Prime :=
  ⟨268, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4487 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4487 ∧ 2*v < 4487 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4487-u)-1).Prime ∧ (6*(4487-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4487-v)-1).Prime ∧ (6*(4487-v)+1).Prime :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4488 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4488 ∧ 2*v < 4488 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4488-u)-1).Prime ∧ (6*(4488-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4488-v)-1).Prime ∧ (6*(4488-v)+1).Prime :=
  ⟨33, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4489 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4489 ∧ 2*v < 4489 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4489-u)-1).Prime ∧ (6*(4489-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4489-v)-1).Prime ∧ (6*(4489-v)+1).Prime :=
  ⟨7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4490 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4490 ∧ 2*v < 4490 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4490-u)-1).Prime ∧ (6*(4490-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4490-v)-1).Prime ∧ (6*(4490-v)+1).Prime :=
  ⟨10, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4491 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4491 ∧ 2*v < 4491 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4491-u)-1).Prime ∧ (6*(4491-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4491-v)-1).Prime ∧ (6*(4491-v)+1).Prime :=
  ⟨338, 543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4492 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4492 ∧ 2*v < 4492 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4492-u)-1).Prime ∧ (6*(4492-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4492-v)-1).Prime ∧ (6*(4492-v)+1).Prime :=
  ⟨10, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4493 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4493 ∧ 2*v < 4493 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4493-u)-1).Prime ∧ (6*(4493-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4493-v)-1).Prime ∧ (6*(4493-v)+1).Prime :=
  ⟨1, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4494 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4494 ∧ 2*v < 4494 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4494-u)-1).Prime ∧ (6*(4494-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4494-v)-1).Prime ∧ (6*(4494-v)+1).Prime :=
  ⟨2, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4495 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4495 ∧ 2*v < 4495 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4495-u)-1).Prime ∧ (6*(4495-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4495-v)-1).Prime ∧ (6*(4495-v)+1).Prime :=
  ⟨3, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4496 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4496 ∧ 2*v < 4496 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4496-u)-1).Prime ∧ (6*(4496-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4496-v)-1).Prime ∧ (6*(4496-v)+1).Prime :=
  ⟨278, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4497 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4497 ∧ 2*v < 4497 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4497-u)-1).Prime ∧ (6*(4497-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4497-v)-1).Prime ∧ (6*(4497-v)+1).Prime :=
  ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4498 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4498 ∧ 2*v < 4498 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4498-u)-1).Prime ∧ (6*(4498-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4498-v)-1).Prime ∧ (6*(4498-v)+1).Prime :=
  ⟨18, 550, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4499 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4499 ∧ 2*v < 4499 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4499-u)-1).Prime ∧ (6*(4499-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4499-v)-1).Prime ∧ (6*(4499-v)+1).Prime :=
  ⟨7, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4500 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4500 ∧ 2*v < 4500 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4500-u)-1).Prime ∧ (6*(4500-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4500-v)-1).Prime ∧ (6*(4500-v)+1).Prime :=
  ⟨18, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4501 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4501 ∧ 2*v < 4501 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4501-u)-1).Prime ∧ (6*(4501-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4501-v)-1).Prime ∧ (6*(4501-v)+1).Prime :=
  ⟨238, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4502 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4502 ∧ 2*v < 4502 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4502-u)-1).Prime ∧ (6*(4502-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4502-v)-1).Prime ∧ (6*(4502-v)+1).Prime :=
  ⟨10, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4503 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4503 ∧ 2*v < 4503 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4503-u)-1).Prime ∧ (6*(4503-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4503-v)-1).Prime ∧ (6*(4503-v)+1).Prime :=
  ⟨23, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4504 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4504 ∧ 2*v < 4504 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4504-u)-1).Prime ∧ (6*(4504-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4504-v)-1).Prime ∧ (6*(4504-v)+1).Prime :=
  ⟨12, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4505 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4505 ∧ 2*v < 4505 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4505-u)-1).Prime ∧ (6*(4505-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4505-v)-1).Prime ∧ (6*(4505-v)+1).Prime :=
  ⟨23, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4506 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4506 ∧ 2*v < 4506 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4506-u)-1).Prime ∧ (6*(4506-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4506-v)-1).Prime ∧ (6*(4506-v)+1).Prime :=
  ⟨723, 913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4507 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4507 ∧ 2*v < 4507 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4507-u)-1).Prime ∧ (6*(4507-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4507-v)-1).Prime ∧ (6*(4507-v)+1).Prime :=
  ⟨25, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4508 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4508 ∧ 2*v < 4508 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4508-u)-1).Prime ∧ (6*(4508-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4508-v)-1).Prime ∧ (6*(4508-v)+1).Prime :=
  ⟨58, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4509 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4509 ∧ 2*v < 4509 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4509-u)-1).Prime ∧ (6*(4509-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4509-v)-1).Prime ∧ (6*(4509-v)+1).Prime :=
  ⟨17, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4510 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4510 ∧ 2*v < 4510 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4510-u)-1).Prime ∧ (6*(4510-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4510-v)-1).Prime ∧ (6*(4510-v)+1).Prime :=
  ⟨18, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4511 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4511 ∧ 2*v < 4511 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4511-u)-1).Prime ∧ (6*(4511-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4511-v)-1).Prime ∧ (6*(4511-v)+1).Prime :=
  ⟨1, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4512 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4512 ∧ 2*v < 4512 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4512-u)-1).Prime ∧ (6*(4512-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4512-v)-1).Prime ∧ (6*(4512-v)+1).Prime :=
  ⟨2, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4513 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4513 ∧ 2*v < 4513 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4513-u)-1).Prime ∧ (6*(4513-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4513-v)-1).Prime ∧ (6*(4513-v)+1).Prime :=
  ⟨3, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4514 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4514 ∧ 2*v < 4514 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4514-u)-1).Prime ∧ (6*(4514-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4514-v)-1).Prime ∧ (6*(4514-v)+1).Prime :=
  ⟨32, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4515 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4515 ∧ 2*v < 4515 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4515-u)-1).Prime ∧ (6*(4515-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4515-v)-1).Prime ∧ (6*(4515-v)+1).Prime :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4516 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4516 ∧ 2*v < 4516 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4516-u)-1).Prime ∧ (6*(4516-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4516-v)-1).Prime ∧ (6*(4516-v)+1).Prime :=
  ⟨298, 578, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4517 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4517 ∧ 2*v < 4517 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4517-u)-1).Prime ∧ (6*(4517-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4517-v)-1).Prime ∧ (6*(4517-v)+1).Prime :=
  ⟨7, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4518 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4518 ∧ 2*v < 4518 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4518-u)-1).Prime ∧ (6*(4518-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4518-v)-1).Prime ∧ (6*(4518-v)+1).Prime :=
  ⟨38, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4519 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4519 ∧ 2*v < 4519 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4519-u)-1).Prime ∧ (6*(4519-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4519-v)-1).Prime ∧ (6*(4519-v)+1).Prime :=
  ⟨1, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4520 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4520 ∧ 2*v < 4520 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4520-u)-1).Prime ∧ (6*(4520-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4520-v)-1).Prime ∧ (6*(4520-v)+1).Prime :=
  ⟨2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4521 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4521 ∧ 2*v < 4521 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4521-u)-1).Prime ∧ (6*(4521-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4521-v)-1).Prime ∧ (6*(4521-v)+1).Prime :=
  ⟨3, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4522 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4522 ∧ 2*v < 4522 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4522-u)-1).Prime ∧ (6*(4522-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4522-v)-1).Prime ∧ (6*(4522-v)+1).Prime :=
  ⟨12, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4523 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4523 ∧ 2*v < 4523 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4523-u)-1).Prime ∧ (6*(4523-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4523-v)-1).Prime ∧ (6*(4523-v)+1).Prime :=
  ⟨5, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4524 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4524 ∧ 2*v < 4524 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4524-u)-1).Prime ∧ (6*(4524-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4524-v)-1).Prime ∧ (6*(4524-v)+1).Prime :=
  ⟨32, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4525 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4525 ∧ 2*v < 4525 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4525-u)-1).Prime ∧ (6*(4525-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4525-v)-1).Prime ∧ (6*(4525-v)+1).Prime :=
  ⟨7, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4526 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4526 ∧ 2*v < 4526 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4526-u)-1).Prime ∧ (6*(4526-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4526-v)-1).Prime ∧ (6*(4526-v)+1).Prime :=
  ⟨373, 578, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4527 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4527 ∧ 2*v < 4527 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4527-u)-1).Prime ∧ (6*(4527-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4527-v)-1).Prime ∧ (6*(4527-v)+1).Prime :=
  ⟨17, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4528 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4528 ∧ 2*v < 4528 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4528-u)-1).Prime ∧ (6*(4528-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4528-v)-1).Prime ∧ (6*(4528-v)+1).Prime :=
  ⟨10, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4529 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4529 ∧ 2*v < 4529 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4529-u)-1).Prime ∧ (6*(4529-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4529-v)-1).Prime ∧ (6*(4529-v)+1).Prime :=
  ⟨47, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4530 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4530 ∧ 2*v < 4530 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4530-u)-1).Prime ∧ (6*(4530-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4530-v)-1).Prime ∧ (6*(4530-v)+1).Prime :=
  ⟨12, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4531 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4531 ∧ 2*v < 4531 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4531-u)-1).Prime ∧ (6*(4531-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4531-v)-1).Prime ∧ (6*(4531-v)+1).Prime :=
  ⟨268, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4532 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4532 ∧ 2*v < 4532 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4532-u)-1).Prime ∧ (6*(4532-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4532-v)-1).Prime ∧ (6*(4532-v)+1).Prime :=
  ⟨40, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4533 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4533 ∧ 2*v < 4533 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4533-u)-1).Prime ∧ (6*(4533-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4533-v)-1).Prime ∧ (6*(4533-v)+1).Prime :=
  ⟨23, 270, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4534 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4534 ∧ 2*v < 4534 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4534-u)-1).Prime ∧ (6*(4534-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4534-v)-1).Prime ∧ (6*(4534-v)+1).Prime :=
  ⟨52, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4535 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4535 ∧ 2*v < 4535 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4535-u)-1).Prime ∧ (6*(4535-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4535-v)-1).Prime ∧ (6*(4535-v)+1).Prime :=
  ⟨17, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4536 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4536 ∧ 2*v < 4536 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4536-u)-1).Prime ∧ (6*(4536-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4536-v)-1).Prime ∧ (6*(4536-v)+1).Prime :=
  ⟨18, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4537 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4537 ∧ 2*v < 4537 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4537-u)-1).Prime ∧ (6*(4537-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4537-v)-1).Prime ∧ (6*(4537-v)+1).Prime :=
  ⟨45, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4538 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4538 ∧ 2*v < 4538 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4538-u)-1).Prime ∧ (6*(4538-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4538-v)-1).Prime ∧ (6*(4538-v)+1).Prime :=
  ⟨58, 205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4539 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4539 ∧ 2*v < 4539 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4539-u)-1).Prime ∧ (6*(4539-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4539-v)-1).Prime ∧ (6*(4539-v)+1).Prime :=
  ⟨47, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_4390_4414 (m : ℕ) (hlo : 4390 ≤ m) (hhi : m ≤ 4414) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4390
  · exact exists_4391
  · exact exists_4392
  · exact exists_4393
  · exact exists_4394
  · exact exists_4395
  · exact exists_4396
  · exact exists_4397
  · exact exists_4398
  · exact exists_4399
  · exact exists_4400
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
private theorem block_4415_4439 (m : ℕ) (hlo : 4415 ≤ m) (hhi : m ≤ 4439) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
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
private theorem block_4440_4464 (m : ℕ) (hlo : 4440 ≤ m) (hhi : m ≤ 4464) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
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
private theorem block_4465_4489 (m : ℕ) (hlo : 4465 ≤ m) (hhi : m ≤ 4489) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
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
private theorem block_4490_4514 (m : ℕ) (hlo : 4490 ≤ m) (hhi : m ≤ 4514) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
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
private theorem block_4515_4539 (m : ℕ) (hlo : 4515 ≤ m) (hhi : m ≤ 4539) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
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

private theorem of_range (m : ℕ) (hlo : 4390 ≤ m) (hN : m ≤ 4539) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  rcases Nat.lt_or_ge m 4415 with h4415 | h4415
  · exact block_4390_4414 m hlo (Nat.lt_succ_iff.mp h4415)
  rcases Nat.lt_or_ge m 4440 with h4440 | h4440
  · exact block_4415_4439 m h4415 (Nat.lt_succ_iff.mp h4440)
  rcases Nat.lt_or_ge m 4465 with h4465 | h4465
  · exact block_4440_4464 m h4440 (Nat.lt_succ_iff.mp h4465)
  rcases Nat.lt_or_ge m 4490 with h4490 | h4490
  · exact block_4465_4489 m h4465 (Nat.lt_succ_iff.mp h4490)
  rcases Nat.lt_or_ge m 4515 with h4515 | h4515
  · exact block_4490_4514 m h4490 (Nat.lt_succ_iff.mp h4515)
  exact block_4515_4539 m h4515 hN

def H1 : Prop := ∀ m : ℕ, 4389 < m → m ≤ 4539 → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

def H2 : Prop := ∀ m : ℕ, 4539 < m → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 4390 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a175931_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 4539
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1
