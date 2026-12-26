import OMAReductions.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a175931.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 4839 (cases in [4690, 4839]). -/

namespace OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4690 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4690 ∧ 2*v < 4690 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4690-u)-1).Prime ∧ (6*(4690-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4690-v)-1).Prime ∧ (6*(4690-v)+1).Prime :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4691 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4691 ∧ 2*v < 4691 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4691-u)-1).Prime ∧ (6*(4691-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4691-v)-1).Prime ∧ (6*(4691-v)+1).Prime :=
  ⟨38, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4692 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4692 ∧ 2*v < 4692 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4692-u)-1).Prime ∧ (6*(4692-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4692-v)-1).Prime ∧ (6*(4692-v)+1).Prime :=
  ⟨7, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4693 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4693 ∧ 2*v < 4693 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4693-u)-1).Prime ∧ (6*(4693-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4693-v)-1).Prime ∧ (6*(4693-v)+1).Prime :=
  ⟨10, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4694 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4694 ∧ 2*v < 4694 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4694-u)-1).Prime ∧ (6*(4694-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4694-v)-1).Prime ∧ (6*(4694-v)+1).Prime :=
  ⟨147, 217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4695 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4695 ∧ 2*v < 4695 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4695-u)-1).Prime ∧ (6*(4695-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4695-v)-1).Prime ∧ (6*(4695-v)+1).Prime :=
  ⟨10, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4696 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4696 ∧ 2*v < 4696 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4696-u)-1).Prime ∧ (6*(4696-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4696-v)-1).Prime ∧ (6*(4696-v)+1).Prime :=
  ⟨543, 758, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4697 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4697 ∧ 2*v < 4697 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4697-u)-1).Prime ∧ (6*(4697-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4697-v)-1).Prime ∧ (6*(4697-v)+1).Prime :=
  ⟨12, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4698 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4698 ∧ 2*v < 4698 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4698-u)-1).Prime ∧ (6*(4698-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4698-v)-1).Prime ∧ (6*(4698-v)+1).Prime :=
  ⟨1, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4699 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4699 ∧ 2*v < 4699 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4699-u)-1).Prime ∧ (6*(4699-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4699-v)-1).Prime ∧ (6*(4699-v)+1).Prime :=
  ⟨2, 217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4700 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4700 ∧ 2*v < 4700 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4700-u)-1).Prime ∧ (6*(4700-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4700-v)-1).Prime ∧ (6*(4700-v)+1).Prime :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4701 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4701 ∧ 2*v < 4701 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4701-u)-1).Prime ∧ (6*(4701-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4701-v)-1).Prime ∧ (6*(4701-v)+1).Prime :=
  ⟨18, 753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4702 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4702 ∧ 2*v < 4702 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4702-u)-1).Prime ∧ (6*(4702-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4702-v)-1).Prime ∧ (6*(4702-v)+1).Prime :=
  ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4703 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4703 ∧ 2*v < 4703 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4703-u)-1).Prime ∧ (6*(4703-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4703-v)-1).Prime ∧ (6*(4703-v)+1).Prime :=
  ⟨18, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4704 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4704 ∧ 2*v < 4704 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4704-u)-1).Prime ∧ (6*(4704-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4704-v)-1).Prime ∧ (6*(4704-v)+1).Prime :=
  ⟨7, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4705 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4705 ∧ 2*v < 4705 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4705-u)-1).Prime ∧ (6*(4705-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4705-v)-1).Prime ∧ (6*(4705-v)+1).Prime :=
  ⟨52, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4706 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4706 ∧ 2*v < 4706 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4706-u)-1).Prime ∧ (6*(4706-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4706-v)-1).Prime ∧ (6*(4706-v)+1).Prime :=
  ⟨23, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4707 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4707 ∧ 2*v < 4707 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4707-u)-1).Prime ∧ (6*(4707-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4707-v)-1).Prime ∧ (6*(4707-v)+1).Prime :=
  ⟨10, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4708 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4708 ∧ 2*v < 4708 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4708-u)-1).Prime ∧ (6*(4708-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4708-v)-1).Prime ∧ (6*(4708-v)+1).Prime :=
  ⟨23, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4709 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4709 ∧ 2*v < 4709 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4709-u)-1).Prime ∧ (6*(4709-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4709-v)-1).Prime ∧ (6*(4709-v)+1).Prime :=
  ⟨12, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4710 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4710 ∧ 2*v < 4710 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4710-u)-1).Prime ∧ (6*(4710-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4710-v)-1).Prime ∧ (6*(4710-v)+1).Prime :=
  ⟨25, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4711 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4711 ∧ 2*v < 4711 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4711-u)-1).Prime ∧ (6*(4711-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4711-v)-1).Prime ∧ (6*(4711-v)+1).Prime :=
  ⟨58, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4712 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4712 ∧ 2*v < 4712 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4712-u)-1).Prime ∧ (6*(4712-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4712-v)-1).Prime ∧ (6*(4712-v)+1).Prime :=
  ⟨87, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4713 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4713 ∧ 2*v < 4713 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4713-u)-1).Prime ∧ (6*(4713-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4713-v)-1).Prime ∧ (6*(4713-v)+1).Prime :=
  ⟨30, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4714 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4714 ∧ 2*v < 4714 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4714-u)-1).Prime ∧ (6*(4714-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4714-v)-1).Prime ∧ (6*(4714-v)+1).Prime :=
  ⟨1, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4715 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4715 ∧ 2*v < 4715 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4715-u)-1).Prime ∧ (6*(4715-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4715-v)-1).Prime ∧ (6*(4715-v)+1).Prime :=
  ⟨2, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4716 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4716 ∧ 2*v < 4716 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4716-u)-1).Prime ∧ (6*(4716-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4716-v)-1).Prime ∧ (6*(4716-v)+1).Prime :=
  ⟨3, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4717 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4717 ∧ 2*v < 4717 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4717-u)-1).Prime ∧ (6*(4717-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4717-v)-1).Prime ∧ (6*(4717-v)+1).Prime :=
  ⟨32, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4718 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4718 ∧ 2*v < 4718 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4718-u)-1).Prime ∧ (6*(4718-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4718-v)-1).Prime ∧ (6*(4718-v)+1).Prime :=
  ⟨5, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4719 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4719 ∧ 2*v < 4719 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4719-u)-1).Prime ∧ (6*(4719-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4719-v)-1).Prime ∧ (6*(4719-v)+1).Prime :=
  ⟨1, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4720 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4720 ∧ 2*v < 4720 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4720-u)-1).Prime ∧ (6*(4720-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4720-v)-1).Prime ∧ (6*(4720-v)+1).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4721 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4721 ∧ 2*v < 4721 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4721-u)-1).Prime ∧ (6*(4721-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4721-v)-1).Prime ∧ (6*(4721-v)+1).Prime :=
  ⟨3, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4722 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4722 ∧ 2*v < 4722 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4722-u)-1).Prime ∧ (6*(4722-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4722-v)-1).Prime ∧ (6*(4722-v)+1).Prime :=
  ⟨25, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4723 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4723 ∧ 2*v < 4723 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4723-u)-1).Prime ∧ (6*(4723-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4723-v)-1).Prime ∧ (6*(4723-v)+1).Prime :=
  ⟨5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4724 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4724 ∧ 2*v < 4724 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4724-u)-1).Prime ∧ (6*(4724-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4724-v)-1).Prime ∧ (6*(4724-v)+1).Prime :=
  ⟨177, 242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4725 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4725 ∧ 2*v < 4725 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4725-u)-1).Prime ∧ (6*(4725-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4725-v)-1).Prime ∧ (6*(4725-v)+1).Prime :=
  ⟨7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4726 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4726 ∧ 2*v < 4726 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4726-u)-1).Prime ∧ (6*(4726-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4726-v)-1).Prime ∧ (6*(4726-v)+1).Prime :=
  ⟨1, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4727 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4727 ∧ 2*v < 4727 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4727-u)-1).Prime ∧ (6*(4727-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4727-v)-1).Prime ∧ (6*(4727-v)+1).Prime :=
  ⟨2, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4728 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4728 ∧ 2*v < 4728 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4728-u)-1).Prime ∧ (6*(4728-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4728-v)-1).Prime ∧ (6*(4728-v)+1).Prime :=
  ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4729 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4729 ∧ 2*v < 4729 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4729-u)-1).Prime ∧ (6*(4729-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4729-v)-1).Prime ∧ (6*(4729-v)+1).Prime :=
  ⟨32, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4730 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4730 ∧ 2*v < 4730 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4730-u)-1).Prime ∧ (6*(4730-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4730-v)-1).Prime ∧ (6*(4730-v)+1).Prime :=
  ⟨5, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4731 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4731 ∧ 2*v < 4731 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4731-u)-1).Prime ∧ (6*(4731-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4731-v)-1).Prime ∧ (6*(4731-v)+1).Prime :=
  ⟨18, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4732 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4732 ∧ 2*v < 4732 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4732-u)-1).Prime ∧ (6*(4732-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4732-v)-1).Prime ∧ (6*(4732-v)+1).Prime :=
  ⟨7, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4733 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4733 ∧ 2*v < 4733 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4733-u)-1).Prime ∧ (6*(4733-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4733-v)-1).Prime ∧ (6*(4733-v)+1).Prime :=
  ⟨110, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4734 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4734 ∧ 2*v < 4734 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4734-u)-1).Prime ∧ (6*(4734-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4734-v)-1).Prime ∧ (6*(4734-v)+1).Prime :=
  ⟨77, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4735 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4735 ∧ 2*v < 4735 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4735-u)-1).Prime ∧ (6*(4735-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4735-v)-1).Prime ∧ (6*(4735-v)+1).Prime :=
  ⟨10, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4736 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4736 ∧ 2*v < 4736 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4736-u)-1).Prime ∧ (6*(4736-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4736-v)-1).Prime ∧ (6*(4736-v)+1).Prime :=
  ⟨1, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4737 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4737 ∧ 2*v < 4737 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4737-u)-1).Prime ∧ (6*(4737-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4737-v)-1).Prime ∧ (6*(4737-v)+1).Prime :=
  ⟨2, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4738 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4738 ∧ 2*v < 4738 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4738-u)-1).Prime ∧ (6*(4738-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4738-v)-1).Prime ∧ (6*(4738-v)+1).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4739 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4739 ∧ 2*v < 4739 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4739-u)-1).Prime ∧ (6*(4739-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4739-v)-1).Prime ∧ (6*(4739-v)+1).Prime :=
  ⟨107, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4740 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4740 ∧ 2*v < 4740 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4740-u)-1).Prime ∧ (6*(4740-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4740-v)-1).Prime ∧ (6*(4740-v)+1).Prime :=
  ⟨5, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4741 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4741 ∧ 2*v < 4741 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4741-u)-1).Prime ∧ (6*(4741-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4741-v)-1).Prime ∧ (6*(4741-v)+1).Prime :=
  ⟨23, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4742 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4742 ∧ 2*v < 4742 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4742-u)-1).Prime ∧ (6*(4742-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4742-v)-1).Prime ∧ (6*(4742-v)+1).Prime :=
  ⟨7, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4743 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4743 ∧ 2*v < 4743 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4743-u)-1).Prime ∧ (6*(4743-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4743-v)-1).Prime ∧ (6*(4743-v)+1).Prime :=
  ⟨18, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4744 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4744 ∧ 2*v < 4744 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4744-u)-1).Prime ∧ (6*(4744-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4744-v)-1).Prime ∧ (6*(4744-v)+1).Prime :=
  ⟨47, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4745 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4745 ∧ 2*v < 4745 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4745-u)-1).Prime ∧ (6*(4745-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4745-v)-1).Prime ∧ (6*(4745-v)+1).Prime :=
  ⟨10, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4746 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4746 ∧ 2*v < 4746 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4746-u)-1).Prime ∧ (6*(4746-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4746-v)-1).Prime ∧ (6*(4746-v)+1).Prime :=
  ⟨33, 528, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4747 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4747 ∧ 2*v < 4747 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4747-u)-1).Prime ∧ (6*(4747-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4747-v)-1).Prime ∧ (6*(4747-v)+1).Prime :=
  ⟨12, 270, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4748 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4748 ∧ 2*v < 4748 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4748-u)-1).Prime ∧ (6*(4748-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4748-v)-1).Prime ∧ (6*(4748-v)+1).Prime :=
  ⟨23, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4749 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4749 ∧ 2*v < 4749 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4749-u)-1).Prime ∧ (6*(4749-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4749-v)-1).Prime ∧ (6*(4749-v)+1).Prime :=
  ⟨52, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4750 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4750 ∧ 2*v < 4750 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4750-u)-1).Prime ∧ (6*(4750-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4750-v)-1).Prime ∧ (6*(4750-v)+1).Prime :=
  ⟨25, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4751 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4751 ∧ 2*v < 4751 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4751-u)-1).Prime ∧ (6*(4751-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4751-v)-1).Prime ∧ (6*(4751-v)+1).Prime :=
  ⟨33, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4752 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4752 ∧ 2*v < 4752 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4752-u)-1).Prime ∧ (6*(4752-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4752-v)-1).Prime ∧ (6*(4752-v)+1).Prime :=
  ⟨17, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4753 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4753 ∧ 2*v < 4753 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4753-u)-1).Prime ∧ (6*(4753-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4753-v)-1).Prime ∧ (6*(4753-v)+1).Prime :=
  ⟨18, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4754 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4754 ∧ 2*v < 4754 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4754-u)-1).Prime ∧ (6*(4754-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4754-v)-1).Prime ∧ (6*(4754-v)+1).Prime :=
  ⟨432, 872, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4755 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4755 ∧ 2*v < 4755 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4755-u)-1).Prime ∧ (6*(4755-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4755-v)-1).Prime ∧ (6*(4755-v)+1).Prime :=
  ⟨30, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4756 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4756 ∧ 2*v < 4756 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4756-u)-1).Prime ∧ (6*(4756-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4756-v)-1).Prime ∧ (6*(4756-v)+1).Prime :=
  ⟨38, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4757 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4757 ∧ 2*v < 4757 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4757-u)-1).Prime ∧ (6*(4757-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4757-v)-1).Prime ∧ (6*(4757-v)+1).Prime :=
  ⟨32, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4758 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4758 ∧ 2*v < 4758 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4758-u)-1).Prime ∧ (6*(4758-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4758-v)-1).Prime ∧ (6*(4758-v)+1).Prime :=
  ⟨23, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4759 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4759 ∧ 2*v < 4759 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4759-u)-1).Prime ∧ (6*(4759-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4759-v)-1).Prime ∧ (6*(4759-v)+1).Prime :=
  ⟨1, 312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4760 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4760 ∧ 2*v < 4760 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4760-u)-1).Prime ∧ (6*(4760-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4760-v)-1).Prime ∧ (6*(4760-v)+1).Prime :=
  ⟨2, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4761 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4761 ∧ 2*v < 4761 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4761-u)-1).Prime ∧ (6*(4761-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4761-v)-1).Prime ∧ (6*(4761-v)+1).Prime :=
  ⟨3, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4762 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4762 ∧ 2*v < 4762 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4762-u)-1).Prime ∧ (6*(4762-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4762-v)-1).Prime ∧ (6*(4762-v)+1).Prime :=
  ⟨77, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4763 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4763 ∧ 2*v < 4763 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4763-u)-1).Prime ∧ (6*(4763-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4763-v)-1).Prime ∧ (6*(4763-v)+1).Prime :=
  ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4764 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4764 ∧ 2*v < 4764 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4764-u)-1).Prime ∧ (6*(4764-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4764-v)-1).Prime ∧ (6*(4764-v)+1).Prime :=
  ⟨2, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4765 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4765 ∧ 2*v < 4765 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4765-u)-1).Prime ∧ (6*(4765-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4765-v)-1).Prime ∧ (6*(4765-v)+1).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4766 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4766 ∧ 2*v < 4766 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4766-u)-1).Prime ∧ (6*(4766-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4766-v)-1).Prime ∧ (6*(4766-v)+1).Prime :=
  ⟨143, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4767 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4767 ∧ 2*v < 4767 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4767-u)-1).Prime ∧ (6*(4767-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4767-v)-1).Prime ∧ (6*(4767-v)+1).Prime :=
  ⟨5, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4768 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4768 ∧ 2*v < 4768 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4768-u)-1).Prime ∧ (6*(4768-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4768-v)-1).Prime ∧ (6*(4768-v)+1).Prime :=
  ⟨10, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4769 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4769 ∧ 2*v < 4769 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4769-u)-1).Prime ∧ (6*(4769-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4769-v)-1).Prime ∧ (6*(4769-v)+1).Prime :=
  ⟨7, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4770 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4770 ∧ 2*v < 4770 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4770-u)-1).Prime ∧ (6*(4770-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4770-v)-1).Prime ∧ (6*(4770-v)+1).Prime :=
  ⟨12, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4771 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4771 ∧ 2*v < 4771 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4771-u)-1).Prime ∧ (6*(4771-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4771-v)-1).Prime ∧ (6*(4771-v)+1).Prime :=
  ⟨1, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4772 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4772 ∧ 2*v < 4772 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4772-u)-1).Prime ∧ (6*(4772-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4772-v)-1).Prime ∧ (6*(4772-v)+1).Prime :=
  ⟨2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4773 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4773 ∧ 2*v < 4773 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4773-u)-1).Prime ∧ (6*(4773-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4773-v)-1).Prime ∧ (6*(4773-v)+1).Prime :=
  ⟨3, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4774 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4774 ∧ 2*v < 4774 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4774-u)-1).Prime ∧ (6*(4774-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4774-v)-1).Prime ∧ (6*(4774-v)+1).Prime :=
  ⟨12, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4775 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4775 ∧ 2*v < 4775 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4775-u)-1).Prime ∧ (6*(4775-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4775-v)-1).Prime ∧ (6*(4775-v)+1).Prime :=
  ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4776 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4776 ∧ 2*v < 4776 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4776-u)-1).Prime ∧ (6*(4776-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4776-v)-1).Prime ∧ (6*(4776-v)+1).Prime :=
  ⟨18, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4777 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4777 ∧ 2*v < 4777 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4777-u)-1).Prime ∧ (6*(4777-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4777-v)-1).Prime ∧ (6*(4777-v)+1).Prime :=
  ⟨7, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4778 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4778 ∧ 2*v < 4778 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4778-u)-1).Prime ∧ (6*(4778-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4778-v)-1).Prime ∧ (6*(4778-v)+1).Prime :=
  ⟨1, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4779 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4779 ∧ 2*v < 4779 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4779-u)-1).Prime ∧ (6*(4779-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4779-v)-1).Prime ∧ (6*(4779-v)+1).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4780 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4780 ∧ 2*v < 4780 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4780-u)-1).Prime ∧ (6*(4780-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4780-v)-1).Prime ∧ (6*(4780-v)+1).Prime :=
  ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4781 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4781 ∧ 2*v < 4781 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4781-u)-1).Prime ∧ (6*(4781-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4781-v)-1).Prime ∧ (6*(4781-v)+1).Prime :=
  ⟨23, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4782 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4782 ∧ 2*v < 4782 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4782-u)-1).Prime ∧ (6*(4782-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4782-v)-1).Prime ∧ (6*(4782-v)+1).Prime :=
  ⟨5, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4783 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4783 ∧ 2*v < 4783 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4783-u)-1).Prime ∧ (6*(4783-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4783-v)-1).Prime ∧ (6*(4783-v)+1).Prime :=
  ⟨25, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4784 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4784 ∧ 2*v < 4784 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4784-u)-1).Prime ∧ (6*(4784-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4784-v)-1).Prime ∧ (6*(4784-v)+1).Prime :=
  ⟨7, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4785 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4785 ∧ 2*v < 4785 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4785-u)-1).Prime ∧ (6*(4785-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4785-v)-1).Prime ∧ (6*(4785-v)+1).Prime :=
  ⟨23, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4786 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4786 ∧ 2*v < 4786 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4786-u)-1).Prime ∧ (6*(4786-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4786-v)-1).Prime ∧ (6*(4786-v)+1).Prime :=
  ⟨103, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4787 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4787 ∧ 2*v < 4787 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4787-u)-1).Prime ∧ (6*(4787-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4787-v)-1).Prime ∧ (6*(4787-v)+1).Prime :=
  ⟨10, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4788 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4788 ∧ 2*v < 4788 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4788-u)-1).Prime ∧ (6*(4788-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4788-v)-1).Prime ∧ (6*(4788-v)+1).Prime :=
  ⟨18, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4789 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4789 ∧ 2*v < 4789 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4789-u)-1).Prime ∧ (6*(4789-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4789-v)-1).Prime ∧ (6*(4789-v)+1).Prime :=
  ⟨12, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4790 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4790 ∧ 2*v < 4790 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4790-u)-1).Prime ∧ (6*(4790-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4790-v)-1).Prime ∧ (6*(4790-v)+1).Prime :=
  ⟨32, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4791 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4791 ∧ 2*v < 4791 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4791-u)-1).Prime ∧ (6*(4791-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4791-v)-1).Prime ∧ (6*(4791-v)+1).Prime :=
  ⟨33, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4792 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4792 ∧ 2*v < 4792 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4792-u)-1).Prime ∧ (6*(4792-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4792-v)-1).Prime ∧ (6*(4792-v)+1).Prime :=
  ⟨30, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4793 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4793 ∧ 2*v < 4793 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4793-u)-1).Prime ∧ (6*(4793-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4793-v)-1).Prime ∧ (6*(4793-v)+1).Prime :=
  ⟨1, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4794 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4794 ∧ 2*v < 4794 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4794-u)-1).Prime ∧ (6*(4794-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4794-v)-1).Prime ∧ (6*(4794-v)+1).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4795 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4795 ∧ 2*v < 4795 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4795-u)-1).Prime ∧ (6*(4795-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4795-v)-1).Prime ∧ (6*(4795-v)+1).Prime :=
  ⟨3, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4796 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4796 ∧ 2*v < 4796 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4796-u)-1).Prime ∧ (6*(4796-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4796-v)-1).Prime ∧ (6*(4796-v)+1).Prime :=
  ⟨38, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4797 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4797 ∧ 2*v < 4797 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4797-u)-1).Prime ∧ (6*(4797-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4797-v)-1).Prime ∧ (6*(4797-v)+1).Prime :=
  ⟨5, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4798 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4798 ∧ 2*v < 4798 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4798-u)-1).Prime ∧ (6*(4798-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4798-v)-1).Prime ∧ (6*(4798-v)+1).Prime :=
  ⟨40, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4799 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4799 ∧ 2*v < 4799 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4799-u)-1).Prime ∧ (6*(4799-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4799-v)-1).Prime ∧ (6*(4799-v)+1).Prime :=
  ⟨7, 322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4800 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4800 ∧ 2*v < 4800 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4800-u)-1).Prime ∧ (6*(4800-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4800-v)-1).Prime ∧ (6*(4800-v)+1).Prime :=
  ⟨23, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4801 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4801 ∧ 2*v < 4801 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4801-u)-1).Prime ∧ (6*(4801-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4801-v)-1).Prime ∧ (6*(4801-v)+1).Prime :=
  ⟨213, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4802 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4802 ∧ 2*v < 4802 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4802-u)-1).Prime ∧ (6*(4802-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4802-v)-1).Prime ∧ (6*(4802-v)+1).Prime :=
  ⟨10, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4803 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4803 ∧ 2*v < 4803 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4803-u)-1).Prime ∧ (6*(4803-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4803-v)-1).Prime ∧ (6*(4803-v)+1).Prime :=
  ⟨33, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4804 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4804 ∧ 2*v < 4804 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4804-u)-1).Prime ∧ (6*(4804-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4804-v)-1).Prime ∧ (6*(4804-v)+1).Prime :=
  ⟨12, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4805 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4805 ∧ 2*v < 4805 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4805-u)-1).Prime ∧ (6*(4805-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4805-v)-1).Prime ∧ (6*(4805-v)+1).Prime :=
  ⟨47, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4806 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4806 ∧ 2*v < 4806 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4806-u)-1).Prime ∧ (6*(4806-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4806-v)-1).Prime ∧ (6*(4806-v)+1).Prime :=
  ⟨238, 543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4807 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4807 ∧ 2*v < 4807 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4807-u)-1).Prime ∧ (6*(4807-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4807-v)-1).Prime ∧ (6*(4807-v)+1).Prime :=
  ⟨30, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4808 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4808 ∧ 2*v < 4808 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4808-u)-1).Prime ∧ (6*(4808-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4808-v)-1).Prime ∧ (6*(4808-v)+1).Prime :=
  ⟨38, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4809 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4809 ∧ 2*v < 4809 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4809-u)-1).Prime ∧ (6*(4809-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4809-v)-1).Prime ∧ (6*(4809-v)+1).Prime :=
  ⟨17, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4810 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4810 ∧ 2*v < 4810 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4810-u)-1).Prime ∧ (6*(4810-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4810-v)-1).Prime ∧ (6*(4810-v)+1).Prime :=
  ⟨18, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4811 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4811 ∧ 2*v < 4811 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4811-u)-1).Prime ∧ (6*(4811-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4811-v)-1).Prime ∧ (6*(4811-v)+1).Prime :=
  ⟨593, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4812 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4812 ∧ 2*v < 4812 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4812-u)-1).Prime ∧ (6*(4812-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4812-v)-1).Prime ∧ (6*(4812-v)+1).Prime :=
  ⟨77, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4813 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4813 ∧ 2*v < 4813 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4813-u)-1).Prime ∧ (6*(4813-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4813-v)-1).Prime ∧ (6*(4813-v)+1).Prime :=
  ⟨95, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4814 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4814 ∧ 2*v < 4814 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4814-u)-1).Prime ∧ (6*(4814-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4814-v)-1).Prime ∧ (6*(4814-v)+1).Prime :=
  ⟨52, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4815 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4815 ∧ 2*v < 4815 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4815-u)-1).Prime ∧ (6*(4815-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4815-v)-1).Prime ∧ (6*(4815-v)+1).Prime :=
  ⟨23, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4816 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4816 ∧ 2*v < 4816 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4816-u)-1).Prime ∧ (6*(4816-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4816-v)-1).Prime ∧ (6*(4816-v)+1).Prime :=
  ⟨58, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4817 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4817 ∧ 2*v < 4817 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4817-u)-1).Prime ∧ (6*(4817-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4817-v)-1).Prime ∧ (6*(4817-v)+1).Prime :=
  ⟨25, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4818 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4818 ∧ 2*v < 4818 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4818-u)-1).Prime ∧ (6*(4818-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4818-v)-1).Prime ∧ (6*(4818-v)+1).Prime :=
  ⟨100, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4819 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4819 ∧ 2*v < 4819 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4819-u)-1).Prime ∧ (6*(4819-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4819-v)-1).Prime ∧ (6*(4819-v)+1).Prime :=
  ⟨467, 2387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4820 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4820 ∧ 2*v < 4820 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4820-u)-1).Prime ∧ (6*(4820-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4820-v)-1).Prime ∧ (6*(4820-v)+1).Prime :=
  ⟨58, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4821 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4821 ∧ 2*v < 4821 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4821-u)-1).Prime ∧ (6*(4821-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4821-v)-1).Prime ∧ (6*(4821-v)+1).Prime :=
  ⟨103, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4822 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4822 ∧ 2*v < 4822 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4822-u)-1).Prime ∧ (6*(4822-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4822-v)-1).Prime ∧ (6*(4822-v)+1).Prime :=
  ⟨30, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4823 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4823 ∧ 2*v < 4823 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4823-u)-1).Prime ∧ (6*(4823-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4823-v)-1).Prime ∧ (6*(4823-v)+1).Prime :=
  ⟨110, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4824 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4824 ∧ 2*v < 4824 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4824-u)-1).Prime ∧ (6*(4824-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4824-v)-1).Prime ∧ (6*(4824-v)+1).Prime :=
  ⟨32, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4825 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4825 ∧ 2*v < 4825 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4825-u)-1).Prime ∧ (6*(4825-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4825-v)-1).Prime ∧ (6*(4825-v)+1).Prime :=
  ⟨33, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4826 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4826 ∧ 2*v < 4826 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4826-u)-1).Prime ∧ (6*(4826-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4826-v)-1).Prime ∧ (6*(4826-v)+1).Prime :=
  ⟨143, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4827 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4827 ∧ 2*v < 4827 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4827-u)-1).Prime ∧ (6*(4827-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4827-v)-1).Prime ∧ (6*(4827-v)+1).Prime :=
  ⟨170, 247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4828 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4828 ∧ 2*v < 4828 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4828-u)-1).Prime ∧ (6*(4828-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4828-v)-1).Prime ∧ (6*(4828-v)+1).Prime :=
  ⟨58, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4829 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4829 ∧ 2*v < 4829 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4829-u)-1).Prime ∧ (6*(4829-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4829-v)-1).Prime ∧ (6*(4829-v)+1).Prime :=
  ⟨52, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4830 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4830 ∧ 2*v < 4830 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4830-u)-1).Prime ∧ (6*(4830-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4830-v)-1).Prime ∧ (6*(4830-v)+1).Prime :=
  ⟨38, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4831 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4831 ∧ 2*v < 4831 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4831-u)-1).Prime ∧ (6*(4831-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4831-v)-1).Prime ∧ (6*(4831-v)+1).Prime :=
  ⟨313, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4832 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4832 ∧ 2*v < 4832 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4832-u)-1).Prime ∧ (6*(4832-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4832-v)-1).Prime ∧ (6*(4832-v)+1).Prime :=
  ⟨40, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4833 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4833 ∧ 2*v < 4833 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4833-u)-1).Prime ∧ (6*(4833-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4833-v)-1).Prime ∧ (6*(4833-v)+1).Prime :=
  ⟨378, 500, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4834 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4834 ∧ 2*v < 4834 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4834-u)-1).Prime ∧ (6*(4834-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4834-v)-1).Prime ∧ (6*(4834-v)+1).Prime :=
  ⟨72, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4835 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4835 ∧ 2*v < 4835 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4835-u)-1).Prime ∧ (6*(4835-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4835-v)-1).Prime ∧ (6*(4835-v)+1).Prime :=
  ⟨58, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4836 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4836 ∧ 2*v < 4836 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4836-u)-1).Prime ∧ (6*(4836-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4836-v)-1).Prime ∧ (6*(4836-v)+1).Prime :=
  ⟨213, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4837 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4837 ∧ 2*v < 4837 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4837-u)-1).Prime ∧ (6*(4837-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4837-v)-1).Prime ∧ (6*(4837-v)+1).Prime :=
  ⟨45, 205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4838 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4838 ∧ 2*v < 4838 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4838-u)-1).Prime ∧ (6*(4838-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4838-v)-1).Prime ∧ (6*(4838-v)+1).Prime :=
  ⟨1, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4839 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4839 ∧ 2*v < 4839 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4839-u)-1).Prime ∧ (6*(4839-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4839-v)-1).Prime ∧ (6*(4839-v)+1).Prime :=
  ⟨2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_4690_4714 (m : ℕ) (hlo : 4690 ≤ m) (hhi : m ≤ 4714) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4690
  · exact exists_4691
  · exact exists_4692
  · exact exists_4693
  · exact exists_4694
  · exact exists_4695
  · exact exists_4696
  · exact exists_4697
  · exact exists_4698
  · exact exists_4699
  · exact exists_4700
  · exact exists_4701
  · exact exists_4702
  · exact exists_4703
  · exact exists_4704
  · exact exists_4705
  · exact exists_4706
  · exact exists_4707
  · exact exists_4708
  · exact exists_4709
  · exact exists_4710
  · exact exists_4711
  · exact exists_4712
  · exact exists_4713
  · exact exists_4714
private theorem block_4715_4739 (m : ℕ) (hlo : 4715 ≤ m) (hhi : m ≤ 4739) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4715
  · exact exists_4716
  · exact exists_4717
  · exact exists_4718
  · exact exists_4719
  · exact exists_4720
  · exact exists_4721
  · exact exists_4722
  · exact exists_4723
  · exact exists_4724
  · exact exists_4725
  · exact exists_4726
  · exact exists_4727
  · exact exists_4728
  · exact exists_4729
  · exact exists_4730
  · exact exists_4731
  · exact exists_4732
  · exact exists_4733
  · exact exists_4734
  · exact exists_4735
  · exact exists_4736
  · exact exists_4737
  · exact exists_4738
  · exact exists_4739
private theorem block_4740_4764 (m : ℕ) (hlo : 4740 ≤ m) (hhi : m ≤ 4764) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4740
  · exact exists_4741
  · exact exists_4742
  · exact exists_4743
  · exact exists_4744
  · exact exists_4745
  · exact exists_4746
  · exact exists_4747
  · exact exists_4748
  · exact exists_4749
  · exact exists_4750
  · exact exists_4751
  · exact exists_4752
  · exact exists_4753
  · exact exists_4754
  · exact exists_4755
  · exact exists_4756
  · exact exists_4757
  · exact exists_4758
  · exact exists_4759
  · exact exists_4760
  · exact exists_4761
  · exact exists_4762
  · exact exists_4763
  · exact exists_4764
private theorem block_4765_4789 (m : ℕ) (hlo : 4765 ≤ m) (hhi : m ≤ 4789) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4765
  · exact exists_4766
  · exact exists_4767
  · exact exists_4768
  · exact exists_4769
  · exact exists_4770
  · exact exists_4771
  · exact exists_4772
  · exact exists_4773
  · exact exists_4774
  · exact exists_4775
  · exact exists_4776
  · exact exists_4777
  · exact exists_4778
  · exact exists_4779
  · exact exists_4780
  · exact exists_4781
  · exact exists_4782
  · exact exists_4783
  · exact exists_4784
  · exact exists_4785
  · exact exists_4786
  · exact exists_4787
  · exact exists_4788
  · exact exists_4789
private theorem block_4790_4814 (m : ℕ) (hlo : 4790 ≤ m) (hhi : m ≤ 4814) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4790
  · exact exists_4791
  · exact exists_4792
  · exact exists_4793
  · exact exists_4794
  · exact exists_4795
  · exact exists_4796
  · exact exists_4797
  · exact exists_4798
  · exact exists_4799
  · exact exists_4800
  · exact exists_4801
  · exact exists_4802
  · exact exists_4803
  · exact exists_4804
  · exact exists_4805
  · exact exists_4806
  · exact exists_4807
  · exact exists_4808
  · exact exists_4809
  · exact exists_4810
  · exact exists_4811
  · exact exists_4812
  · exact exists_4813
  · exact exists_4814
private theorem block_4815_4839 (m : ℕ) (hlo : 4815 ≤ m) (hhi : m ≤ 4839) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4815
  · exact exists_4816
  · exact exists_4817
  · exact exists_4818
  · exact exists_4819
  · exact exists_4820
  · exact exists_4821
  · exact exists_4822
  · exact exists_4823
  · exact exists_4824
  · exact exists_4825
  · exact exists_4826
  · exact exists_4827
  · exact exists_4828
  · exact exists_4829
  · exact exists_4830
  · exact exists_4831
  · exact exists_4832
  · exact exists_4833
  · exact exists_4834
  · exact exists_4835
  · exact exists_4836
  · exact exists_4837
  · exact exists_4838
  · exact exists_4839

private theorem of_range (m : ℕ) (hlo : 4690 ≤ m) (hN : m ≤ 4839) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  rcases Nat.lt_or_ge m 4715 with h4715 | h4715
  · exact block_4690_4714 m hlo (Nat.lt_succ_iff.mp h4715)
  rcases Nat.lt_or_ge m 4740 with h4740 | h4740
  · exact block_4715_4739 m h4715 (Nat.lt_succ_iff.mp h4740)
  rcases Nat.lt_or_ge m 4765 with h4765 | h4765
  · exact block_4740_4764 m h4740 (Nat.lt_succ_iff.mp h4765)
  rcases Nat.lt_or_ge m 4790 with h4790 | h4790
  · exact block_4765_4789 m h4765 (Nat.lt_succ_iff.mp h4790)
  rcases Nat.lt_or_ge m 4815 with h4815 | h4815
  · exact block_4790_4814 m h4790 (Nat.lt_succ_iff.mp h4815)
  exact block_4815_4839 m h4815 hN

def H1 : Prop := ∀ m : ℕ, 4689 < m → m ≤ 4839 → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

def H2 : Prop := ∀ m : ℕ, 4839 < m → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 4690 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 4839
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
