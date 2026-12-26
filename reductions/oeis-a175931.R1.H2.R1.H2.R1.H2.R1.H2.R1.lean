import OMAReductions.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a175931.R1.H2.R1.H2.R1.H2.R1 at m = 4689 (cases in [4540, 4689]). -/

namespace OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4540 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4540 ∧ 2*v < 4540 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4540-u)-1).Prime ∧ (6*(4540-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4540-v)-1).Prime ∧ (6*(4540-v)+1).Prime :=
  ⟨30, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4541 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4541 ∧ 2*v < 4541 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4541-u)-1).Prime ∧ (6*(4541-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4541-v)-1).Prime ∧ (6*(4541-v)+1).Prime :=
  ⟨1, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4542 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4542 ∧ 2*v < 4542 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4542-u)-1).Prime ∧ (6*(4542-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4542-v)-1).Prime ∧ (6*(4542-v)+1).Prime :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4543 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4543 ∧ 2*v < 4543 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4543-u)-1).Prime ∧ (6*(4543-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4543-v)-1).Prime ∧ (6*(4543-v)+1).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4544 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4544 ∧ 2*v < 4544 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4544-u)-1).Prime ∧ (6*(4544-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4544-v)-1).Prime ∧ (6*(4544-v)+1).Prime :=
  ⟨52, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4545 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4545 ∧ 2*v < 4545 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4545-u)-1).Prime ∧ (6*(4545-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4545-v)-1).Prime ∧ (6*(4545-v)+1).Prime :=
  ⟨5, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4546 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4546 ∧ 2*v < 4546 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4546-u)-1).Prime ∧ (6*(4546-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4546-v)-1).Prime ∧ (6*(4546-v)+1).Prime :=
  ⟨213, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4547 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4547 ∧ 2*v < 4547 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4547-u)-1).Prime ∧ (6*(4547-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4547-v)-1).Prime ∧ (6*(4547-v)+1).Prime :=
  ⟨7, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4548 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4548 ∧ 2*v < 4548 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4548-u)-1).Prime ∧ (6*(4548-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4548-v)-1).Prime ∧ (6*(4548-v)+1).Prime :=
  ⟨1, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4549 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4549 ∧ 2*v < 4549 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4549-u)-1).Prime ∧ (6*(4549-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4549-v)-1).Prime ∧ (6*(4549-v)+1).Prime :=
  ⟨2, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4550 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4550 ∧ 2*v < 4550 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4550-u)-1).Prime ∧ (6*(4550-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4550-v)-1).Prime ∧ (6*(4550-v)+1).Prime :=
  ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4551 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4551 ∧ 2*v < 4551 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4551-u)-1).Prime ∧ (6*(4551-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4551-v)-1).Prime ∧ (6*(4551-v)+1).Prime :=
  ⟨33, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4552 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4552 ∧ 2*v < 4552 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4552-u)-1).Prime ∧ (6*(4552-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4552-v)-1).Prime ∧ (6*(4552-v)+1).Prime :=
  ⟨5, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4553 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4553 ∧ 2*v < 4553 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4553-u)-1).Prime ∧ (6*(4553-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4553-v)-1).Prime ∧ (6*(4553-v)+1).Prime :=
  ⟨103, 220, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4554 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4554 ∧ 2*v < 4554 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4554-u)-1).Prime ∧ (6*(4554-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4554-v)-1).Prime ∧ (6*(4554-v)+1).Prime :=
  ⟨7, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4555 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4555 ∧ 2*v < 4555 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4555-u)-1).Prime ∧ (6*(4555-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4555-v)-1).Prime ∧ (6*(4555-v)+1).Prime :=
  ⟨45, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4556 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4556 ∧ 2*v < 4556 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4556-u)-1).Prime ∧ (6*(4556-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4556-v)-1).Prime ∧ (6*(4556-v)+1).Prime :=
  ⟨38, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4557 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4557 ∧ 2*v < 4557 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4557-u)-1).Prime ∧ (6*(4557-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4557-v)-1).Prime ∧ (6*(4557-v)+1).Prime :=
  ⟨10, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4558 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4558 ∧ 2*v < 4558 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4558-u)-1).Prime ∧ (6*(4558-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4558-v)-1).Prime ∧ (6*(4558-v)+1).Prime :=
  ⟨18, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4559 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4559 ∧ 2*v < 4559 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4559-u)-1).Prime ∧ (6*(4559-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4559-v)-1).Prime ∧ (6*(4559-v)+1).Prime :=
  ⟨12, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4560 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4560 ∧ 2*v < 4560 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4560-u)-1).Prime ∧ (6*(4560-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4560-v)-1).Prime ∧ (6*(4560-v)+1).Prime :=
  ⟨110, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4561 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4561 ∧ 2*v < 4561 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4561-u)-1).Prime ∧ (6*(4561-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4561-v)-1).Prime ∧ (6*(4561-v)+1).Prime :=
  ⟨298, 543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4562 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4562 ∧ 2*v < 4562 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4562-u)-1).Prime ∧ (6*(4562-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4562-v)-1).Prime ∧ (6*(4562-v)+1).Prime :=
  ⟨52, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4563 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4563 ∧ 2*v < 4563 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4563-u)-1).Prime ∧ (6*(4563-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4563-v)-1).Prime ∧ (6*(4563-v)+1).Prime :=
  ⟨23, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4564 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4564 ∧ 2*v < 4564 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4564-u)-1).Prime ∧ (6*(4564-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4564-v)-1).Prime ∧ (6*(4564-v)+1).Prime :=
  ⟨17, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4565 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4565 ∧ 2*v < 4565 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4565-u)-1).Prime ∧ (6*(4565-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4565-v)-1).Prime ∧ (6*(4565-v)+1).Prime :=
  ⟨18, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4566 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4566 ∧ 2*v < 4566 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4566-u)-1).Prime ∧ (6*(4566-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4566-v)-1).Prime ∧ (6*(4566-v)+1).Prime :=
  ⟨348, 628, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4567 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4567 ∧ 2*v < 4567 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4567-u)-1).Prime ∧ (6*(4567-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4567-v)-1).Prime ∧ (6*(4567-v)+1).Prime :=
  ⟨87, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4568 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4568 ∧ 2*v < 4568 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4568-u)-1).Prime ∧ (6*(4568-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4568-v)-1).Prime ∧ (6*(4568-v)+1).Prime :=
  ⟨58, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4569 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4569 ∧ 2*v < 4569 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4569-u)-1).Prime ∧ (6*(4569-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4569-v)-1).Prime ∧ (6*(4569-v)+1).Prime :=
  ⟨1, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4570 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4570 ∧ 2*v < 4570 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4570-u)-1).Prime ∧ (6*(4570-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4570-v)-1).Prime ∧ (6*(4570-v)+1).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4571 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4571 ∧ 2*v < 4571 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4571-u)-1).Prime ∧ (6*(4571-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4571-v)-1).Prime ∧ (6*(4571-v)+1).Prime :=
  ⟨3, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4572 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4572 ∧ 2*v < 4572 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4572-u)-1).Prime ∧ (6*(4572-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4572-v)-1).Prime ∧ (6*(4572-v)+1).Prime :=
  ⟨25, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4573 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4573 ∧ 2*v < 4573 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4573-u)-1).Prime ∧ (6*(4573-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4573-v)-1).Prime ∧ (6*(4573-v)+1).Prime :=
  ⟨5, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4574 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4574 ∧ 2*v < 4574 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4574-u)-1).Prime ∧ (6*(4574-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4574-v)-1).Prime ∧ (6*(4574-v)+1).Prime :=
  ⟨357, 707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4575 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4575 ∧ 2*v < 4575 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4575-u)-1).Prime ∧ (6*(4575-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4575-v)-1).Prime ∧ (6*(4575-v)+1).Prime :=
  ⟨7, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4576 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4576 ∧ 2*v < 4576 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4576-u)-1).Prime ∧ (6*(4576-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4576-v)-1).Prime ∧ (6*(4576-v)+1).Prime :=
  ⟨58, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4577 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4577 ∧ 2*v < 4577 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4577-u)-1).Prime ∧ (6*(4577-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4577-v)-1).Prime ∧ (6*(4577-v)+1).Prime :=
  ⟨30, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4578 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4578 ∧ 2*v < 4578 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4578-u)-1).Prime ∧ (6*(4578-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4578-v)-1).Prime ∧ (6*(4578-v)+1).Prime :=
  ⟨10, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4579 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4579 ∧ 2*v < 4579 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4579-u)-1).Prime ∧ (6*(4579-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4579-v)-1).Prime ∧ (6*(4579-v)+1).Prime :=
  ⟨32, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4580 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4580 ∧ 2*v < 4580 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4580-u)-1).Prime ∧ (6*(4580-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4580-v)-1).Prime ∧ (6*(4580-v)+1).Prime :=
  ⟨12, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4581 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4581 ∧ 2*v < 4581 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4581-u)-1).Prime ∧ (6*(4581-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4581-v)-1).Prime ∧ (6*(4581-v)+1).Prime :=
  ⟨1, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4582 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4582 ∧ 2*v < 4582 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4582-u)-1).Prime ∧ (6*(4582-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4582-v)-1).Prime ∧ (6*(4582-v)+1).Prime :=
  ⟨2, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4583 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4583 ∧ 2*v < 4583 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4583-u)-1).Prime ∧ (6*(4583-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4583-v)-1).Prime ∧ (6*(4583-v)+1).Prime :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4584 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4584 ∧ 2*v < 4584 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4584-u)-1).Prime ∧ (6*(4584-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4584-v)-1).Prime ∧ (6*(4584-v)+1).Prime :=
  ⟨107, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4585 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4585 ∧ 2*v < 4585 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4585-u)-1).Prime ∧ (6*(4585-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4585-v)-1).Prime ∧ (6*(4585-v)+1).Prime :=
  ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4586 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4586 ∧ 2*v < 4586 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4586-u)-1).Prime ∧ (6*(4586-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4586-v)-1).Prime ∧ (6*(4586-v)+1).Prime :=
  ⟨18, 278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4587 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4587 ∧ 2*v < 4587 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4587-u)-1).Prime ∧ (6*(4587-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4587-v)-1).Prime ∧ (6*(4587-v)+1).Prime :=
  ⟨7, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4588 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4588 ∧ 2*v < 4588 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4588-u)-1).Prime ∧ (6*(4588-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4588-v)-1).Prime ∧ (6*(4588-v)+1).Prime :=
  ⟨70, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4589 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4589 ∧ 2*v < 4589 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4589-u)-1).Prime ∧ (6*(4589-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4589-v)-1).Prime ∧ (6*(4589-v)+1).Prime :=
  ⟨1, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4590 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4590 ∧ 2*v < 4590 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4590-u)-1).Prime ∧ (6*(4590-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4590-v)-1).Prime ∧ (6*(4590-v)+1).Prime :=
  ⟨2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4591 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4591 ∧ 2*v < 4591 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4591-u)-1).Prime ∧ (6*(4591-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4591-v)-1).Prime ∧ (6*(4591-v)+1).Prime :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4592 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4592 ∧ 2*v < 4592 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4592-u)-1).Prime ∧ (6*(4592-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4592-v)-1).Prime ∧ (6*(4592-v)+1).Prime :=
  ⟨2, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4593 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4593 ∧ 2*v < 4593 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4593-u)-1).Prime ∧ (6*(4593-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4593-v)-1).Prime ∧ (6*(4593-v)+1).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4594 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4594 ∧ 2*v < 4594 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4594-u)-1).Prime ∧ (6*(4594-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4594-v)-1).Prime ∧ (6*(4594-v)+1).Prime :=
  ⟨47, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4595 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4595 ∧ 2*v < 4595 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4595-u)-1).Prime ∧ (6*(4595-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4595-v)-1).Prime ∧ (6*(4595-v)+1).Prime :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4596 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4596 ∧ 2*v < 4596 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4596-u)-1).Prime ∧ (6*(4596-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4596-v)-1).Prime ∧ (6*(4596-v)+1).Prime :=
  ⟨333, 378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4597 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4597 ∧ 2*v < 4597 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4597-u)-1).Prime ∧ (6*(4597-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4597-v)-1).Prime ∧ (6*(4597-v)+1).Prime :=
  ⟨7, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4598 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4598 ∧ 2*v < 4598 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4598-u)-1).Prime ∧ (6*(4598-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4598-v)-1).Prime ∧ (6*(4598-v)+1).Prime :=
  ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4599 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4599 ∧ 2*v < 4599 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4599-u)-1).Prime ∧ (6*(4599-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4599-v)-1).Prime ∧ (6*(4599-v)+1).Prime :=
  ⟨2, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4600 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4600 ∧ 2*v < 4600 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4600-u)-1).Prime ∧ (6*(4600-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4600-v)-1).Prime ∧ (6*(4600-v)+1).Prime :=
  ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4601 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4601 ∧ 2*v < 4601 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4601-u)-1).Prime ∧ (6*(4601-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4601-v)-1).Prime ∧ (6*(4601-v)+1).Prime :=
  ⟨33, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4602 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4602 ∧ 2*v < 4602 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4602-u)-1).Prime ∧ (6*(4602-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4602-v)-1).Prime ∧ (6*(4602-v)+1).Prime :=
  ⟨5, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4603 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4603 ∧ 2*v < 4603 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4603-u)-1).Prime ∧ (6*(4603-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4603-v)-1).Prime ∧ (6*(4603-v)+1).Prime :=
  ⟨23, 270, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4604 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4604 ∧ 2*v < 4604 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4604-u)-1).Prime ∧ (6*(4604-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4604-v)-1).Prime ∧ (6*(4604-v)+1).Prime :=
  ⟨7, 432, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4605 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4605 ∧ 2*v < 4605 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4605-u)-1).Prime ∧ (6*(4605-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4605-v)-1).Prime ∧ (6*(4605-v)+1).Prime :=
  ⟨17, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4606 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4606 ∧ 2*v < 4606 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4606-u)-1).Prime ∧ (6*(4606-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4606-v)-1).Prime ∧ (6*(4606-v)+1).Prime :=
  ⟨18, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4607 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4607 ∧ 2*v < 4607 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4607-u)-1).Prime ∧ (6*(4607-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4607-v)-1).Prime ∧ (6*(4607-v)+1).Prime :=
  ⟨10, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4608 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4608 ∧ 2*v < 4608 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4608-u)-1).Prime ∧ (6*(4608-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4608-v)-1).Prime ∧ (6*(4608-v)+1).Prime :=
  ⟨18, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4609 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4609 ∧ 2*v < 4609 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4609-u)-1).Prime ∧ (6*(4609-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4609-v)-1).Prime ∧ (6*(4609-v)+1).Prime :=
  ⟨12, 287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4610 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4610 ∧ 2*v < 4610 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4610-u)-1).Prime ∧ (6*(4610-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4610-v)-1).Prime ∧ (6*(4610-v)+1).Prime :=
  ⟨30, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4611 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4611 ∧ 2*v < 4611 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4611-u)-1).Prime ∧ (6*(4611-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4611-v)-1).Prime ∧ (6*(4611-v)+1).Prime :=
  ⟨23, 278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4612 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4612 ∧ 2*v < 4612 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4612-u)-1).Prime ∧ (6*(4612-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4612-v)-1).Prime ∧ (6*(4612-v)+1).Prime :=
  ⟨32, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4613 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4613 ∧ 2*v < 4613 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4613-u)-1).Prime ∧ (6*(4613-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4613-v)-1).Prime ∧ (6*(4613-v)+1).Prime :=
  ⟨23, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4614 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4614 ∧ 2*v < 4614 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4614-u)-1).Prime ∧ (6*(4614-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4614-v)-1).Prime ∧ (6*(4614-v)+1).Prime :=
  ⟨17, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4615 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4615 ∧ 2*v < 4615 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4615-u)-1).Prime ∧ (6*(4615-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4615-v)-1).Prime ∧ (6*(4615-v)+1).Prime :=
  ⟨18, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4616 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4616 ∧ 2*v < 4616 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4616-u)-1).Prime ∧ (6*(4616-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4616-v)-1).Prime ∧ (6*(4616-v)+1).Prime :=
  ⟨1, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4617 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4617 ∧ 2*v < 4617 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4617-u)-1).Prime ∧ (6*(4617-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4617-v)-1).Prime ∧ (6*(4617-v)+1).Prime :=
  ⟨2, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4618 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4618 ∧ 2*v < 4618 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4618-u)-1).Prime ∧ (6*(4618-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4618-v)-1).Prime ∧ (6*(4618-v)+1).Prime :=
  ⟨3, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4619 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4619 ∧ 2*v < 4619 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4619-u)-1).Prime ∧ (6*(4619-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4619-v)-1).Prime ∧ (6*(4619-v)+1).Prime :=
  ⟨72, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4620 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4620 ∧ 2*v < 4620 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4620-u)-1).Prime ∧ (6*(4620-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4620-v)-1).Prime ∧ (6*(4620-v)+1).Prime :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4621 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4621 ∧ 2*v < 4621 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4621-u)-1).Prime ∧ (6*(4621-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4621-v)-1).Prime ∧ (6*(4621-v)+1).Prime :=
  ⟨33, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4622 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4622 ∧ 2*v < 4622 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4622-u)-1).Prime ∧ (6*(4622-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4622-v)-1).Prime ∧ (6*(4622-v)+1).Prime :=
  ⟨7, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4623 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4623 ∧ 2*v < 4623 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4623-u)-1).Prime ∧ (6*(4623-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4623-v)-1).Prime ∧ (6*(4623-v)+1).Prime :=
  ⟨33, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4624 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4624 ∧ 2*v < 4624 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4624-u)-1).Prime ∧ (6*(4624-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4624-v)-1).Prime ∧ (6*(4624-v)+1).Prime :=
  ⟨1, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4625 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4625 ∧ 2*v < 4625 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4625-u)-1).Prime ∧ (6*(4625-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4625-v)-1).Prime ∧ (6*(4625-v)+1).Prime :=
  ⟨2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4626 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4626 ∧ 2*v < 4626 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4626-u)-1).Prime ∧ (6*(4626-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4626-v)-1).Prime ∧ (6*(4626-v)+1).Prime :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4627 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4627 ∧ 2*v < 4627 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4627-u)-1).Prime ∧ (6*(4627-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4627-v)-1).Prime ∧ (6*(4627-v)+1).Prime :=
  ⟨2, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4628 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4628 ∧ 2*v < 4628 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4628-u)-1).Prime ∧ (6*(4628-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4628-v)-1).Prime ∧ (6*(4628-v)+1).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4629 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4629 ∧ 2*v < 4629 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4629-u)-1).Prime ∧ (6*(4629-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4629-v)-1).Prime ∧ (6*(4629-v)+1).Prime :=
  ⟨32, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4630 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4630 ∧ 2*v < 4630 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4630-u)-1).Prime ∧ (6*(4630-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4630-v)-1).Prime ∧ (6*(4630-v)+1).Prime :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4631 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4631 ∧ 2*v < 4631 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4631-u)-1).Prime ∧ (6*(4631-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4631-v)-1).Prime ∧ (6*(4631-v)+1).Prime :=
  ⟨298, 693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4632 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4632 ∧ 2*v < 4632 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4632-u)-1).Prime ∧ (6*(4632-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4632-v)-1).Prime ∧ (6*(4632-v)+1).Prime :=
  ⟨7, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4633 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4633 ∧ 2*v < 4633 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4633-u)-1).Prime ∧ (6*(4633-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4633-v)-1).Prime ∧ (6*(4633-v)+1).Prime :=
  ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4634 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4634 ∧ 2*v < 4634 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4634-u)-1).Prime ∧ (6*(4634-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4634-v)-1).Prime ∧ (6*(4634-v)+1).Prime :=
  ⟨2, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4635 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4635 ∧ 2*v < 4635 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4635-u)-1).Prime ∧ (6*(4635-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4635-v)-1).Prime ∧ (6*(4635-v)+1).Prime :=
  ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4636 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4636 ∧ 2*v < 4636 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4636-u)-1).Prime ∧ (6*(4636-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4636-v)-1).Prime ∧ (6*(4636-v)+1).Prime :=
  ⟨373, 688, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4637 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4637 ∧ 2*v < 4637 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4637-u)-1).Prime ∧ (6*(4637-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4637-v)-1).Prime ∧ (6*(4637-v)+1).Prime :=
  ⟨5, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4638 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4638 ∧ 2*v < 4638 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4638-u)-1).Prime ∧ (6*(4638-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4638-v)-1).Prime ∧ (6*(4638-v)+1).Prime :=
  ⟨23, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4639 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4639 ∧ 2*v < 4639 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4639-u)-1).Prime ∧ (6*(4639-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4639-v)-1).Prime ∧ (6*(4639-v)+1).Prime :=
  ⟨7, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4640 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4640 ∧ 2*v < 4640 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4640-u)-1).Prime ∧ (6*(4640-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4640-v)-1).Prime ∧ (6*(4640-v)+1).Prime :=
  ⟨17, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4641 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4641 ∧ 2*v < 4641 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4641-u)-1).Prime ∧ (6*(4641-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4641-v)-1).Prime ∧ (6*(4641-v)+1).Prime :=
  ⟨18, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4642 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4642 ∧ 2*v < 4642 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4642-u)-1).Prime ∧ (6*(4642-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4642-v)-1).Prime ∧ (6*(4642-v)+1).Prime :=
  ⟨10, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4643 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4643 ∧ 2*v < 4643 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4643-u)-1).Prime ∧ (6*(4643-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4643-v)-1).Prime ∧ (6*(4643-v)+1).Prime :=
  ⟨18, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4644 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4644 ∧ 2*v < 4644 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4644-u)-1).Prime ∧ (6*(4644-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4644-v)-1).Prime ∧ (6*(4644-v)+1).Prime :=
  ⟨12, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4645 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4645 ∧ 2*v < 4645 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4645-u)-1).Prime ∧ (6*(4645-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4645-v)-1).Prime ∧ (6*(4645-v)+1).Prime :=
  ⟨30, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4646 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4646 ∧ 2*v < 4646 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4646-u)-1).Prime ∧ (6*(4646-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4646-v)-1).Prime ∧ (6*(4646-v)+1).Prime :=
  ⟨23, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4647 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4647 ∧ 2*v < 4647 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4647-u)-1).Prime ∧ (6*(4647-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4647-v)-1).Prime ∧ (6*(4647-v)+1).Prime :=
  ⟨32, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4648 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4648 ∧ 2*v < 4648 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4648-u)-1).Prime ∧ (6*(4648-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4648-v)-1).Prime ∧ (6*(4648-v)+1).Prime :=
  ⟨23, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4649 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4649 ∧ 2*v < 4649 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4649-u)-1).Prime ∧ (6*(4649-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4649-v)-1).Prime ∧ (6*(4649-v)+1).Prime :=
  ⟨17, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4650 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4650 ∧ 2*v < 4650 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4650-u)-1).Prime ∧ (6*(4650-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4650-v)-1).Prime ∧ (6*(4650-v)+1).Prime :=
  ⟨18, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4651 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4651 ∧ 2*v < 4651 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4651-u)-1).Prime ∧ (6*(4651-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4651-v)-1).Prime ∧ (6*(4651-v)+1).Prime :=
  ⟨703, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4652 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4652 ∧ 2*v < 4652 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4652-u)-1).Prime ∧ (6*(4652-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4652-v)-1).Prime ∧ (6*(4652-v)+1).Prime :=
  ⟨72, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4653 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4653 ∧ 2*v < 4653 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4653-u)-1).Prime ∧ (6*(4653-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4653-v)-1).Prime ∧ (6*(4653-v)+1).Prime :=
  ⟨30, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4654 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4654 ∧ 2*v < 4654 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4654-u)-1).Prime ∧ (6*(4654-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4654-v)-1).Prime ∧ (6*(4654-v)+1).Prime :=
  ⟨1, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4655 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4655 ∧ 2*v < 4655 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4655-u)-1).Prime ∧ (6*(4655-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4655-v)-1).Prime ∧ (6*(4655-v)+1).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4656 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4656 ∧ 2*v < 4656 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4656-u)-1).Prime ∧ (6*(4656-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4656-v)-1).Prime ∧ (6*(4656-v)+1).Prime :=
  ⟨3, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4657 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4657 ∧ 2*v < 4657 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4657-u)-1).Prime ∧ (6*(4657-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4657-v)-1).Prime ∧ (6*(4657-v)+1).Prime :=
  ⟨25, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4658 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4658 ∧ 2*v < 4658 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4658-u)-1).Prime ∧ (6*(4658-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4658-v)-1).Prime ∧ (6*(4658-v)+1).Prime :=
  ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4659 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4659 ∧ 2*v < 4659 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4659-u)-1).Prime ∧ (6*(4659-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4659-v)-1).Prime ∧ (6*(4659-v)+1).Prime :=
  ⟨2, 177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4660 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4660 ∧ 2*v < 4660 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4660-u)-1).Prime ∧ (6*(4660-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4660-v)-1).Prime ∧ (6*(4660-v)+1).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4661 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4661 ∧ 2*v < 4661 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4661-u)-1).Prime ∧ (6*(4661-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4661-v)-1).Prime ∧ (6*(4661-v)+1).Prime :=
  ⟨38, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4662 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4662 ∧ 2*v < 4662 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4662-u)-1).Prime ∧ (6*(4662-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4662-v)-1).Prime ∧ (6*(4662-v)+1).Prime :=
  ⟨5, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4663 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4663 ∧ 2*v < 4663 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4663-u)-1).Prime ∧ (6*(4663-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4663-v)-1).Prime ∧ (6*(4663-v)+1).Prime :=
  ⟨10, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4664 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4664 ∧ 2*v < 4664 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4664-u)-1).Prime ∧ (6*(4664-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4664-v)-1).Prime ∧ (6*(4664-v)+1).Prime :=
  ⟨7, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4665 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4665 ∧ 2*v < 4665 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4665-u)-1).Prime ∧ (6*(4665-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4665-v)-1).Prime ∧ (6*(4665-v)+1).Prime :=
  ⟨12, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4666 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4666 ∧ 2*v < 4666 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4666-u)-1).Prime ∧ (6*(4666-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4666-v)-1).Prime ∧ (6*(4666-v)+1).Prime :=
  ⟨333, 448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4667 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4667 ∧ 2*v < 4667 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4667-u)-1).Prime ∧ (6*(4667-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4667-v)-1).Prime ∧ (6*(4667-v)+1).Prime :=
  ⟨10, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4668 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4668 ∧ 2*v < 4668 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4668-u)-1).Prime ∧ (6*(4668-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4668-v)-1).Prime ∧ (6*(4668-v)+1).Prime :=
  ⟨45, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4669 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4669 ∧ 2*v < 4669 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4669-u)-1).Prime ∧ (6*(4669-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4669-v)-1).Prime ∧ (6*(4669-v)+1).Prime :=
  ⟨12, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4670 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4670 ∧ 2*v < 4670 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4670-u)-1).Prime ∧ (6*(4670-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4670-v)-1).Prime ∧ (6*(4670-v)+1).Prime :=
  ⟨17, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4671 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4671 ∧ 2*v < 4671 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4671-u)-1).Prime ∧ (6*(4671-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4671-v)-1).Prime ∧ (6*(4671-v)+1).Prime :=
  ⟨18, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4672 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4672 ∧ 2*v < 4672 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4672-u)-1).Prime ∧ (6*(4672-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4672-v)-1).Prime ∧ (6*(4672-v)+1).Prime :=
  ⟨40, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4673 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4673 ∧ 2*v < 4673 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4673-u)-1).Prime ∧ (6*(4673-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4673-v)-1).Prime ∧ (6*(4673-v)+1).Prime :=
  ⟨58, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4674 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4674 ∧ 2*v < 4674 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4674-u)-1).Prime ∧ (6*(4674-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4674-v)-1).Prime ∧ (6*(4674-v)+1).Prime :=
  ⟨17, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4675 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4675 ∧ 2*v < 4675 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4675-u)-1).Prime ∧ (6*(4675-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4675-v)-1).Prime ∧ (6*(4675-v)+1).Prime :=
  ⟨18, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4676 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4676 ∧ 2*v < 4676 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4676-u)-1).Prime ∧ (6*(4676-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4676-v)-1).Prime ∧ (6*(4676-v)+1).Prime :=
  ⟨23, 753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4677 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4677 ∧ 2*v < 4677 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4677-u)-1).Prime ∧ (6*(4677-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4677-v)-1).Prime ∧ (6*(4677-v)+1).Prime :=
  ⟨45, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4678 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4678 ∧ 2*v < 4678 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4678-u)-1).Prime ∧ (6*(4678-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4678-v)-1).Prime ∧ (6*(4678-v)+1).Prime :=
  ⟨25, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4679 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4679 ∧ 2*v < 4679 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4679-u)-1).Prime ∧ (6*(4679-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4679-v)-1).Prime ∧ (6*(4679-v)+1).Prime :=
  ⟨47, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4680 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4680 ∧ 2*v < 4680 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4680-u)-1).Prime ∧ (6*(4680-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4680-v)-1).Prime ∧ (6*(4680-v)+1).Prime :=
  ⟨23, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4681 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4681 ∧ 2*v < 4681 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4681-u)-1).Prime ∧ (6*(4681-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4681-v)-1).Prime ∧ (6*(4681-v)+1).Prime :=
  ⟨58, 348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4682 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4682 ∧ 2*v < 4682 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4682-u)-1).Prime ∧ (6*(4682-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4682-v)-1).Prime ∧ (6*(4682-v)+1).Prime :=
  ⟨25, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4683 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4683 ∧ 2*v < 4683 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4683-u)-1).Prime ∧ (6*(4683-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4683-v)-1).Prime ∧ (6*(4683-v)+1).Prime :=
  ⟨30, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4684 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4684 ∧ 2*v < 4684 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4684-u)-1).Prime ∧ (6*(4684-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4684-v)-1).Prime ∧ (6*(4684-v)+1).Prime :=
  ⟨1, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4685 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4685 ∧ 2*v < 4685 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4685-u)-1).Prime ∧ (6*(4685-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4685-v)-1).Prime ∧ (6*(4685-v)+1).Prime :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4686 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4686 ∧ 2*v < 4686 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4686-u)-1).Prime ∧ (6*(4686-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4686-v)-1).Prime ∧ (6*(4686-v)+1).Prime :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4687 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4687 ∧ 2*v < 4687 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4687-u)-1).Prime ∧ (6*(4687-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4687-v)-1).Prime ∧ (6*(4687-v)+1).Prime :=
  ⟨2, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4688 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4688 ∧ 2*v < 4688 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4688-u)-1).Prime ∧ (6*(4688-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4688-v)-1).Prime ∧ (6*(4688-v)+1).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4689 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4689 ∧ 2*v < 4689 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4689-u)-1).Prime ∧ (6*(4689-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4689-v)-1).Prime ∧ (6*(4689-v)+1).Prime :=
  ⟨32, 242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_4540_4564 (m : ℕ) (hlo : 4540 ≤ m) (hhi : m ≤ 4564) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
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
private theorem block_4565_4589 (m : ℕ) (hlo : 4565 ≤ m) (hhi : m ≤ 4589) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4565
  · exact exists_4566
  · exact exists_4567
  · exact exists_4568
  · exact exists_4569
  · exact exists_4570
  · exact exists_4571
  · exact exists_4572
  · exact exists_4573
  · exact exists_4574
  · exact exists_4575
  · exact exists_4576
  · exact exists_4577
  · exact exists_4578
  · exact exists_4579
  · exact exists_4580
  · exact exists_4581
  · exact exists_4582
  · exact exists_4583
  · exact exists_4584
  · exact exists_4585
  · exact exists_4586
  · exact exists_4587
  · exact exists_4588
  · exact exists_4589
private theorem block_4590_4614 (m : ℕ) (hlo : 4590 ≤ m) (hhi : m ≤ 4614) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4590
  · exact exists_4591
  · exact exists_4592
  · exact exists_4593
  · exact exists_4594
  · exact exists_4595
  · exact exists_4596
  · exact exists_4597
  · exact exists_4598
  · exact exists_4599
  · exact exists_4600
  · exact exists_4601
  · exact exists_4602
  · exact exists_4603
  · exact exists_4604
  · exact exists_4605
  · exact exists_4606
  · exact exists_4607
  · exact exists_4608
  · exact exists_4609
  · exact exists_4610
  · exact exists_4611
  · exact exists_4612
  · exact exists_4613
  · exact exists_4614
private theorem block_4615_4639 (m : ℕ) (hlo : 4615 ≤ m) (hhi : m ≤ 4639) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4615
  · exact exists_4616
  · exact exists_4617
  · exact exists_4618
  · exact exists_4619
  · exact exists_4620
  · exact exists_4621
  · exact exists_4622
  · exact exists_4623
  · exact exists_4624
  · exact exists_4625
  · exact exists_4626
  · exact exists_4627
  · exact exists_4628
  · exact exists_4629
  · exact exists_4630
  · exact exists_4631
  · exact exists_4632
  · exact exists_4633
  · exact exists_4634
  · exact exists_4635
  · exact exists_4636
  · exact exists_4637
  · exact exists_4638
  · exact exists_4639
private theorem block_4640_4664 (m : ℕ) (hlo : 4640 ≤ m) (hhi : m ≤ 4664) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4640
  · exact exists_4641
  · exact exists_4642
  · exact exists_4643
  · exact exists_4644
  · exact exists_4645
  · exact exists_4646
  · exact exists_4647
  · exact exists_4648
  · exact exists_4649
  · exact exists_4650
  · exact exists_4651
  · exact exists_4652
  · exact exists_4653
  · exact exists_4654
  · exact exists_4655
  · exact exists_4656
  · exact exists_4657
  · exact exists_4658
  · exact exists_4659
  · exact exists_4660
  · exact exists_4661
  · exact exists_4662
  · exact exists_4663
  · exact exists_4664
private theorem block_4665_4689 (m : ℕ) (hlo : 4665 ≤ m) (hhi : m ≤ 4689) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4665
  · exact exists_4666
  · exact exists_4667
  · exact exists_4668
  · exact exists_4669
  · exact exists_4670
  · exact exists_4671
  · exact exists_4672
  · exact exists_4673
  · exact exists_4674
  · exact exists_4675
  · exact exists_4676
  · exact exists_4677
  · exact exists_4678
  · exact exists_4679
  · exact exists_4680
  · exact exists_4681
  · exact exists_4682
  · exact exists_4683
  · exact exists_4684
  · exact exists_4685
  · exact exists_4686
  · exact exists_4687
  · exact exists_4688
  · exact exists_4689

private theorem of_range (m : ℕ) (hlo : 4540 ≤ m) (hN : m ≤ 4689) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  rcases Nat.lt_or_ge m 4565 with h4565 | h4565
  · exact block_4540_4564 m hlo (Nat.lt_succ_iff.mp h4565)
  rcases Nat.lt_or_ge m 4590 with h4590 | h4590
  · exact block_4565_4589 m h4565 (Nat.lt_succ_iff.mp h4590)
  rcases Nat.lt_or_ge m 4615 with h4615 | h4615
  · exact block_4590_4614 m h4590 (Nat.lt_succ_iff.mp h4615)
  rcases Nat.lt_or_ge m 4640 with h4640 | h4640
  · exact block_4615_4639 m h4615 (Nat.lt_succ_iff.mp h4640)
  rcases Nat.lt_or_ge m 4665 with h4665 | h4665
  · exact block_4640_4664 m h4640 (Nat.lt_succ_iff.mp h4665)
  exact block_4665_4689 m h4665 hN

def H1 : Prop := ∀ m : ℕ, 4539 < m → m ≤ 4689 → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

def H2 : Prop := ∀ m : ℕ, 4689 < m → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 4540 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 4689
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1
