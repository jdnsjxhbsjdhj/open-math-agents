import OMAReductions.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a175931.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 4989 (cases in [4840, 4989]). -/

namespace OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4840 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4840 ∧ 2*v < 4840 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4840-u)-1).Prime ∧ (6*(4840-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4840-v)-1).Prime ∧ (6*(4840-v)+1).Prime :=
  ⟨3, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4841 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4841 ∧ 2*v < 4841 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4841-u)-1).Prime ∧ (6*(4841-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4841-v)-1).Prime ∧ (6*(4841-v)+1).Prime :=
  ⟨578, 688, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4842 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4842 ∧ 2*v < 4842 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4842-u)-1).Prime ∧ (6*(4842-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4842-v)-1).Prime ∧ (6*(4842-v)+1).Prime :=
  ⟨5, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4843 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4843 ∧ 2*v < 4843 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4843-u)-1).Prime ∧ (6*(4843-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4843-v)-1).Prime ∧ (6*(4843-v)+1).Prime :=
  ⟨220, 325, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4844 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4844 ∧ 2*v < 4844 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4844-u)-1).Prime ∧ (6*(4844-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4844-v)-1).Prime ∧ (6*(4844-v)+1).Prime :=
  ⟨7, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4845 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4845 ∧ 2*v < 4845 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4845-u)-1).Prime ∧ (6*(4845-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4845-v)-1).Prime ∧ (6*(4845-v)+1).Prime :=
  ⟨87, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4846 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4846 ∧ 2*v < 4846 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4846-u)-1).Prime ∧ (6*(4846-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4846-v)-1).Prime ∧ (6*(4846-v)+1).Prime :=
  ⟨278, 628, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4847 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4847 ∧ 2*v < 4847 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4847-u)-1).Prime ∧ (6*(4847-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4847-v)-1).Prime ∧ (6*(4847-v)+1).Prime :=
  ⟨10, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4848 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4848 ∧ 2*v < 4848 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4848-u)-1).Prime ∧ (6*(4848-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4848-v)-1).Prime ∧ (6*(4848-v)+1).Prime :=
  ⟨135, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4849 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4849 ∧ 2*v < 4849 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4849-u)-1).Prime ∧ (6*(4849-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4849-v)-1).Prime ∧ (6*(4849-v)+1).Prime :=
  ⟨12, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4850 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4850 ∧ 2*v < 4850 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4850-u)-1).Prime ∧ (6*(4850-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4850-v)-1).Prime ∧ (6*(4850-v)+1).Prime :=
  ⟨58, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4851 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4851 ∧ 2*v < 4851 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4851-u)-1).Prime ∧ (6*(4851-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4851-v)-1).Prime ∧ (6*(4851-v)+1).Prime :=
  ⟨138, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4852 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4852 ∧ 2*v < 4852 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4852-u)-1).Prime ∧ (6*(4852-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4852-v)-1).Prime ∧ (6*(4852-v)+1).Prime :=
  ⟨220, 312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4853 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4853 ∧ 2*v < 4853 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4853-u)-1).Prime ∧ (6*(4853-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4853-v)-1).Prime ∧ (6*(4853-v)+1).Prime :=
  ⟨95, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4854 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4854 ∧ 2*v < 4854 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4854-u)-1).Prime ∧ (6*(4854-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4854-v)-1).Prime ∧ (6*(4854-v)+1).Prime :=
  ⟨17, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4855 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4855 ∧ 2*v < 4855 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4855-u)-1).Prime ∧ (6*(4855-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4855-v)-1).Prime ∧ (6*(4855-v)+1).Prime :=
  ⟨18, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4856 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4856 ∧ 2*v < 4856 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4856-u)-1).Prime ∧ (6*(4856-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4856-v)-1).Prime ∧ (6*(4856-v)+1).Prime :=
  ⟨1, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4857 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4857 ∧ 2*v < 4857 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4857-u)-1).Prime ∧ (6*(4857-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4857-v)-1).Prime ∧ (6*(4857-v)+1).Prime :=
  ⟨2, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4858 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4858 ∧ 2*v < 4858 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4858-u)-1).Prime ∧ (6*(4858-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4858-v)-1).Prime ∧ (6*(4858-v)+1).Prime :=
  ⟨3, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4859 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4859 ∧ 2*v < 4859 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4859-u)-1).Prime ∧ (6*(4859-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4859-v)-1).Prime ∧ (6*(4859-v)+1).Prime :=
  ⟨312, 642, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4860 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4860 ∧ 2*v < 4860 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4860-u)-1).Prime ∧ (6*(4860-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4860-v)-1).Prime ∧ (6*(4860-v)+1).Prime :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4861 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4861 ∧ 2*v < 4861 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4861-u)-1).Prime ∧ (6*(4861-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4861-v)-1).Prime ∧ (6*(4861-v)+1).Prime :=
  ⟨103, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4862 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4862 ∧ 2*v < 4862 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4862-u)-1).Prime ∧ (6*(4862-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4862-v)-1).Prime ∧ (6*(4862-v)+1).Prime :=
  ⟨7, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4863 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4863 ∧ 2*v < 4863 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4863-u)-1).Prime ∧ (6*(4863-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4863-v)-1).Prime ∧ (6*(4863-v)+1).Prime :=
  ⟨138, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4864 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4864 ∧ 2*v < 4864 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4864-u)-1).Prime ∧ (6*(4864-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4864-v)-1).Prime ∧ (6*(4864-v)+1).Prime :=
  ⟨72, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4865 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4865 ∧ 2*v < 4865 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4865-u)-1).Prime ∧ (6*(4865-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4865-v)-1).Prime ∧ (6*(4865-v)+1).Prime :=
  ⟨10, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4866 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4866 ∧ 2*v < 4866 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4866-u)-1).Prime ∧ (6*(4866-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4866-v)-1).Prime ∧ (6*(4866-v)+1).Prime :=
  ⟨213, 278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4867 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4867 ∧ 2*v < 4867 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4867-u)-1).Prime ∧ (6*(4867-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4867-v)-1).Prime ∧ (6*(4867-v)+1).Prime :=
  ⟨12, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4868 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4868 ∧ 2*v < 4868 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4868-u)-1).Prime ∧ (6*(4868-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4868-v)-1).Prime ∧ (6*(4868-v)+1).Prime :=
  ⟨110, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4869 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4869 ∧ 2*v < 4869 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4869-u)-1).Prime ∧ (6*(4869-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4869-v)-1).Prime ∧ (6*(4869-v)+1).Prime :=
  ⟨1, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4870 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4870 ∧ 2*v < 4870 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4870-u)-1).Prime ∧ (6*(4870-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4870-v)-1).Prime ∧ (6*(4870-v)+1).Prime :=
  ⟨2, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4871 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4871 ∧ 2*v < 4871 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4871-u)-1).Prime ∧ (6*(4871-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4871-v)-1).Prime ∧ (6*(4871-v)+1).Prime :=
  ⟨3, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4872 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4872 ∧ 2*v < 4872 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4872-u)-1).Prime ∧ (6*(4872-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4872-v)-1).Prime ∧ (6*(4872-v)+1).Prime :=
  ⟨17, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4873 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4873 ∧ 2*v < 4873 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4873-u)-1).Prime ∧ (6*(4873-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4873-v)-1).Prime ∧ (6*(4873-v)+1).Prime :=
  ⟨5, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4874 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4874 ∧ 2*v < 4874 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4874-u)-1).Prime ∧ (6*(4874-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4874-v)-1).Prime ∧ (6*(4874-v)+1).Prime :=
  ⟨177, 217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4875 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4875 ∧ 2*v < 4875 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4875-u)-1).Prime ∧ (6*(4875-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4875-v)-1).Prime ∧ (6*(4875-v)+1).Prime :=
  ⟨7, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4876 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4876 ∧ 2*v < 4876 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4876-u)-1).Prime ∧ (6*(4876-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4876-v)-1).Prime ∧ (6*(4876-v)+1).Prime :=
  ⟨543, 723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4877 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4877 ∧ 2*v < 4877 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4877-u)-1).Prime ∧ (6*(4877-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4877-v)-1).Prime ∧ (6*(4877-v)+1).Prime :=
  ⟨40, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4878 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4878 ∧ 2*v < 4878 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4878-u)-1).Prime ∧ (6*(4878-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4878-v)-1).Prime ∧ (6*(4878-v)+1).Prime :=
  ⟨10, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4879 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4879 ∧ 2*v < 4879 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4879-u)-1).Prime ∧ (6*(4879-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4879-v)-1).Prime ∧ (6*(4879-v)+1).Prime :=
  ⟨87, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4880 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4880 ∧ 2*v < 4880 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4880-u)-1).Prime ∧ (6*(4880-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4880-v)-1).Prime ∧ (6*(4880-v)+1).Prime :=
  ⟨12, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4881 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4881 ∧ 2*v < 4881 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4881-u)-1).Prime ∧ (6*(4881-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4881-v)-1).Prime ∧ (6*(4881-v)+1).Prime :=
  ⟨313, 943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4882 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4882 ∧ 2*v < 4882 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4882-u)-1).Prime ∧ (6*(4882-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4882-v)-1).Prime ∧ (6*(4882-v)+1).Prime :=
  ⟨45, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4883 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4883 ∧ 2*v < 4883 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4883-u)-1).Prime ∧ (6*(4883-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4883-v)-1).Prime ∧ (6*(4883-v)+1).Prime :=
  ⟨170, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4884 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4884 ∧ 2*v < 4884 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4884-u)-1).Prime ∧ (6*(4884-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4884-v)-1).Prime ∧ (6*(4884-v)+1).Prime :=
  ⟨47, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4885 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4885 ∧ 2*v < 4885 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4885-u)-1).Prime ∧ (6*(4885-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4885-v)-1).Prime ∧ (6*(4885-v)+1).Prime :=
  ⟨17, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4886 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4886 ∧ 2*v < 4886 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4886-u)-1).Prime ∧ (6*(4886-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4886-v)-1).Prime ∧ (6*(4886-v)+1).Prime :=
  ⟨18, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4887 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4887 ∧ 2*v < 4887 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4887-u)-1).Prime ∧ (6*(4887-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4887-v)-1).Prime ∧ (6*(4887-v)+1).Prime :=
  ⟨32, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4888 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4888 ∧ 2*v < 4888 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4888-u)-1).Prime ∧ (6*(4888-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4888-v)-1).Prime ∧ (6*(4888-v)+1).Prime :=
  ⟨33, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4889 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4889 ∧ 2*v < 4889 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4889-u)-1).Prime ∧ (6*(4889-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4889-v)-1).Prime ∧ (6*(4889-v)+1).Prime :=
  ⟨52, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4890 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4890 ∧ 2*v < 4890 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4890-u)-1).Prime ∧ (6*(4890-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4890-v)-1).Prime ∧ (6*(4890-v)+1).Prime :=
  ⟨172, 177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4891 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4891 ∧ 2*v < 4891 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4891-u)-1).Prime ∧ (6*(4891-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4891-v)-1).Prime ∧ (6*(4891-v)+1).Prime :=
  ⟨23, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4892 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4892 ∧ 2*v < 4892 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4892-u)-1).Prime ∧ (6*(4892-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4892-v)-1).Prime ∧ (6*(4892-v)+1).Prime :=
  ⟨100, 312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4893 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4893 ∧ 2*v < 4893 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4893-u)-1).Prime ∧ (6*(4893-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4893-v)-1).Prime ∧ (6*(4893-v)+1).Prime :=
  ⟨25, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4894 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4894 ∧ 2*v < 4894 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4894-u)-1).Prime ∧ (6*(4894-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4894-v)-1).Prime ∧ (6*(4894-v)+1).Prime :=
  ⟨347, 542, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4895 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4895 ∧ 2*v < 4895 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4895-u)-1).Prime ∧ (6*(4895-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4895-v)-1).Prime ∧ (6*(4895-v)+1).Prime :=
  ⟨40, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4896 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4896 ∧ 2*v < 4896 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4896-u)-1).Prime ∧ (6*(4896-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4896-v)-1).Prime ∧ (6*(4896-v)+1).Prime :=
  ⟨138, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4897 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4897 ∧ 2*v < 4897 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4897-u)-1).Prime ∧ (6*(4897-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4897-v)-1).Prime ∧ (6*(4897-v)+1).Prime :=
  ⟨135, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4898 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4898 ∧ 2*v < 4898 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4898-u)-1).Prime ∧ (6*(4898-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4898-v)-1).Prime ∧ (6*(4898-v)+1).Prime :=
  ⟨30, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4899 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4899 ∧ 2*v < 4899 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4899-u)-1).Prime ∧ (6*(4899-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4899-v)-1).Prime ∧ (6*(4899-v)+1).Prime :=
  ⟨1, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4900 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4900 ∧ 2*v < 4900 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4900-u)-1).Prime ∧ (6*(4900-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4900-v)-1).Prime ∧ (6*(4900-v)+1).Prime :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4901 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4901 ∧ 2*v < 4901 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4901-u)-1).Prime ∧ (6*(4901-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4901-v)-1).Prime ∧ (6*(4901-v)+1).Prime :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4902 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4902 ∧ 2*v < 4902 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4902-u)-1).Prime ∧ (6*(4902-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4902-v)-1).Prime ∧ (6*(4902-v)+1).Prime :=
  ⟨2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4903 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4903 ∧ 2*v < 4903 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4903-u)-1).Prime ∧ (6*(4903-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4903-v)-1).Prime ∧ (6*(4903-v)+1).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4904 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4904 ∧ 2*v < 4904 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4904-u)-1).Prime ∧ (6*(4904-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4904-v)-1).Prime ∧ (6*(4904-v)+1).Prime :=
  ⟨247, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4905 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4905 ∧ 2*v < 4905 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4905-u)-1).Prime ∧ (6*(4905-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4905-v)-1).Prime ∧ (6*(4905-v)+1).Prime :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4906 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4906 ∧ 2*v < 4906 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4906-u)-1).Prime ∧ (6*(4906-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4906-v)-1).Prime ∧ (6*(4906-v)+1).Prime :=
  ⟨38, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4907 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4907 ∧ 2*v < 4907 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4907-u)-1).Prime ∧ (6*(4907-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4907-v)-1).Prime ∧ (6*(4907-v)+1).Prime :=
  ⟨7, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4908 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4908 ∧ 2*v < 4908 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4908-u)-1).Prime ∧ (6*(4908-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4908-v)-1).Prime ∧ (6*(4908-v)+1).Prime :=
  ⟨10, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4909 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4909 ∧ 2*v < 4909 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4909-u)-1).Prime ∧ (6*(4909-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4909-v)-1).Prime ∧ (6*(4909-v)+1).Prime :=
  ⟨72, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4910 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4910 ∧ 2*v < 4910 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4910-u)-1).Prime ∧ (6*(4910-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4910-v)-1).Prime ∧ (6*(4910-v)+1).Prime :=
  ⟨10, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4911 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4911 ∧ 2*v < 4911 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4911-u)-1).Prime ∧ (6*(4911-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4911-v)-1).Prime ∧ (6*(4911-v)+1).Prime :=
  ⟨578, 693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4912 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4912 ∧ 2*v < 4912 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4912-u)-1).Prime ∧ (6*(4912-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4912-v)-1).Prime ∧ (6*(4912-v)+1).Prime :=
  ⟨12, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4913 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4913 ∧ 2*v < 4913 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4913-u)-1).Prime ∧ (6*(4913-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4913-v)-1).Prime ∧ (6*(4913-v)+1).Prime :=
  ⟨45, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4914 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4914 ∧ 2*v < 4914 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4914-u)-1).Prime ∧ (6*(4914-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4914-v)-1).Prime ∧ (6*(4914-v)+1).Prime :=
  ⟨77, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4915 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4915 ∧ 2*v < 4915 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4915-u)-1).Prime ∧ (6*(4915-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4915-v)-1).Prime ∧ (6*(4915-v)+1).Prime :=
  ⟨17, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4916 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4916 ∧ 2*v < 4916 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4916-u)-1).Prime ∧ (6*(4916-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4916-v)-1).Prime ∧ (6*(4916-v)+1).Prime :=
  ⟨18, 348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4917 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4917 ∧ 2*v < 4917 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4917-u)-1).Prime ∧ (6*(4917-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4917-v)-1).Prime ∧ (6*(4917-v)+1).Prime :=
  ⟨17, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4918 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4918 ∧ 2*v < 4918 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4918-u)-1).Prime ∧ (6*(4918-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4918-v)-1).Prime ∧ (6*(4918-v)+1).Prime :=
  ⟨18, 205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4919 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4919 ∧ 2*v < 4919 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4919-u)-1).Prime ∧ (6*(4919-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4919-v)-1).Prime ∧ (6*(4919-v)+1).Prime :=
  ⟨287, 322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4920 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4920 ∧ 2*v < 4920 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4920-u)-1).Prime ∧ (6*(4920-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4920-v)-1).Prime ∧ (6*(4920-v)+1).Prime :=
  ⟨52, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4921 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4921 ∧ 2*v < 4921 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4921-u)-1).Prime ∧ (6*(4921-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4921-v)-1).Prime ∧ (6*(4921-v)+1).Prime :=
  ⟨23, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4922 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4922 ∧ 2*v < 4922 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4922-u)-1).Prime ∧ (6*(4922-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4922-v)-1).Prime ∧ (6*(4922-v)+1).Prime :=
  ⟨325, 467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4923 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4923 ∧ 2*v < 4923 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4923-u)-1).Prime ∧ (6*(4923-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4923-v)-1).Prime ∧ (6*(4923-v)+1).Prime :=
  ⟨23, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4924 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4924 ∧ 2*v < 4924 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4924-u)-1).Prime ∧ (6*(4924-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4924-v)-1).Prime ∧ (6*(4924-v)+1).Prime :=
  ⟨87, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4925 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4925 ∧ 2*v < 4925 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4925-u)-1).Prime ∧ (6*(4925-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4925-v)-1).Prime ∧ (6*(4925-v)+1).Prime :=
  ⟨25, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4926 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4926 ∧ 2*v < 4926 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4926-u)-1).Prime ∧ (6*(4926-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4926-v)-1).Prime ∧ (6*(4926-v)+1).Prime :=
  ⟨58, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4927 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4927 ∧ 2*v < 4927 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4927-u)-1).Prime ∧ (6*(4927-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4927-v)-1).Prime ∧ (6*(4927-v)+1).Prime :=
  ⟨72, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4928 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4928 ∧ 2*v < 4928 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4928-u)-1).Prime ∧ (6*(4928-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4928-v)-1).Prime ∧ (6*(4928-v)+1).Prime :=
  ⟨30, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4929 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4929 ∧ 2*v < 4929 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4929-u)-1).Prime ∧ (6*(4929-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4929-v)-1).Prime ∧ (6*(4929-v)+1).Prime :=
  ⟨1, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4930 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4930 ∧ 2*v < 4930 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4930-u)-1).Prime ∧ (6*(4930-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4930-v)-1).Prime ∧ (6*(4930-v)+1).Prime :=
  ⟨2, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4931 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4931 ∧ 2*v < 4931 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4931-u)-1).Prime ∧ (6*(4931-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4931-v)-1).Prime ∧ (6*(4931-v)+1).Prime :=
  ⟨3, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4932 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4932 ∧ 2*v < 4932 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4932-u)-1).Prime ∧ (6*(4932-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4932-v)-1).Prime ∧ (6*(4932-v)+1).Prime :=
  ⟨32, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4933 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4933 ∧ 2*v < 4933 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4933-u)-1).Prime ∧ (6*(4933-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4933-v)-1).Prime ∧ (6*(4933-v)+1).Prime :=
  ⟨5, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4934 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4934 ∧ 2*v < 4934 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4934-u)-1).Prime ∧ (6*(4934-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4934-v)-1).Prime ∧ (6*(4934-v)+1).Prime :=
  ⟨172, 452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4935 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4935 ∧ 2*v < 4935 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4935-u)-1).Prime ∧ (6*(4935-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4935-v)-1).Prime ∧ (6*(4935-v)+1).Prime :=
  ⟨7, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4936 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4936 ∧ 2*v < 4936 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4936-u)-1).Prime ∧ (6*(4936-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4936-v)-1).Prime ∧ (6*(4936-v)+1).Prime :=
  ⟨38, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4937 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4937 ∧ 2*v < 4937 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4937-u)-1).Prime ∧ (6*(4937-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4937-v)-1).Prime ∧ (6*(4937-v)+1).Prime :=
  ⟨100, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4938 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4938 ∧ 2*v < 4938 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4938-u)-1).Prime ∧ (6*(4938-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4938-v)-1).Prime ∧ (6*(4938-v)+1).Prime :=
  ⟨10, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4939 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4939 ∧ 2*v < 4939 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4939-u)-1).Prime ∧ (6*(4939-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4939-v)-1).Prime ∧ (6*(4939-v)+1).Prime :=
  ⟨147, 177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4940 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4940 ∧ 2*v < 4940 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4940-u)-1).Prime ∧ (6*(4940-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4940-v)-1).Prime ∧ (6*(4940-v)+1).Prime :=
  ⟨12, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4941 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4941 ∧ 2*v < 4941 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4941-u)-1).Prime ∧ (6*(4941-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4941-v)-1).Prime ∧ (6*(4941-v)+1).Prime :=
  ⟨373, 723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4942 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4942 ∧ 2*v < 4942 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4942-u)-1).Prime ∧ (6*(4942-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4942-v)-1).Prime ∧ (6*(4942-v)+1).Prime :=
  ⟨87, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4943 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4943 ∧ 2*v < 4943 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4943-u)-1).Prime ∧ (6*(4943-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4943-v)-1).Prime ∧ (6*(4943-v)+1).Prime :=
  ⟨45, 355, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4944 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4944 ∧ 2*v < 4944 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4944-u)-1).Prime ∧ (6*(4944-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4944-v)-1).Prime ∧ (6*(4944-v)+1).Prime :=
  ⟨107, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4945 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4945 ∧ 2*v < 4945 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4945-u)-1).Prime ∧ (6*(4945-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4945-v)-1).Prime ∧ (6*(4945-v)+1).Prime :=
  ⟨17, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4946 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4946 ∧ 2*v < 4946 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4946-u)-1).Prime ∧ (6*(4946-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4946-v)-1).Prime ∧ (6*(4946-v)+1).Prime :=
  ⟨1, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4947 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4947 ∧ 2*v < 4947 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4947-u)-1).Prime ∧ (6*(4947-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4947-v)-1).Prime ∧ (6*(4947-v)+1).Prime :=
  ⟨2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4948 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4948 ∧ 2*v < 4948 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4948-u)-1).Prime ∧ (6*(4948-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4948-v)-1).Prime ∧ (6*(4948-v)+1).Prime :=
  ⟨3, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4949 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4949 ∧ 2*v < 4949 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4949-u)-1).Prime ∧ (6*(4949-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4949-v)-1).Prime ∧ (6*(4949-v)+1).Prime :=
  ⟨172, 352, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4950 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4950 ∧ 2*v < 4950 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4950-u)-1).Prime ∧ (6*(4950-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4950-v)-1).Prime ∧ (6*(4950-v)+1).Prime :=
  ⟨5, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4951 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4951 ∧ 2*v < 4951 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4951-u)-1).Prime ∧ (6*(4951-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4951-v)-1).Prime ∧ (6*(4951-v)+1).Prime :=
  ⟨23, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4952 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4952 ∧ 2*v < 4952 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4952-u)-1).Prime ∧ (6*(4952-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4952-v)-1).Prime ∧ (6*(4952-v)+1).Prime :=
  ⟨7, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4953 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4953 ∧ 2*v < 4953 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4953-u)-1).Prime ∧ (6*(4953-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4953-v)-1).Prime ∧ (6*(4953-v)+1).Prime :=
  ⟨25, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4954 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4954 ∧ 2*v < 4954 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4954-u)-1).Prime ∧ (6*(4954-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4954-v)-1).Prime ∧ (6*(4954-v)+1).Prime :=
  ⟨177, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4955 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4955 ∧ 2*v < 4955 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4955-u)-1).Prime ∧ (6*(4955-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4955-v)-1).Prime ∧ (6*(4955-v)+1).Prime :=
  ⟨10, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4956 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4956 ∧ 2*v < 4956 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4956-u)-1).Prime ∧ (6*(4956-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4956-v)-1).Prime ∧ (6*(4956-v)+1).Prime :=
  ⟨58, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4957 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4957 ∧ 2*v < 4957 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4957-u)-1).Prime ∧ (6*(4957-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4957-v)-1).Prime ∧ (6*(4957-v)+1).Prime :=
  ⟨12, 325, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4958 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4958 ∧ 2*v < 4958 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4958-u)-1).Prime ∧ (6*(4958-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4958-v)-1).Prime ∧ (6*(4958-v)+1).Prime :=
  ⟨30, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4959 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4959 ∧ 2*v < 4959 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4959-u)-1).Prime ∧ (6*(4959-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4959-v)-1).Prime ∧ (6*(4959-v)+1).Prime :=
  ⟨182, 467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4960 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4960 ∧ 2*v < 4960 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4960-u)-1).Prime ∧ (6*(4960-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4960-v)-1).Prime ∧ (6*(4960-v)+1).Prime :=
  ⟨32, 242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4961 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4961 ∧ 2*v < 4961 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4961-u)-1).Prime ∧ (6*(4961-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4961-v)-1).Prime ∧ (6*(4961-v)+1).Prime :=
  ⟨1, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4962 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4962 ∧ 2*v < 4962 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4962-u)-1).Prime ∧ (6*(4962-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4962-v)-1).Prime ∧ (6*(4962-v)+1).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4963 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4963 ∧ 2*v < 4963 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4963-u)-1).Prime ∧ (6*(4963-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4963-v)-1).Prime ∧ (6*(4963-v)+1).Prime :=
  ⟨3, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4964 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4964 ∧ 2*v < 4964 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4964-u)-1).Prime ∧ (6*(4964-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4964-v)-1).Prime ∧ (6*(4964-v)+1).Prime :=
  ⟨172, 612, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4965 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4965 ∧ 2*v < 4965 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4965-u)-1).Prime ∧ (6*(4965-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4965-v)-1).Prime ∧ (6*(4965-v)+1).Prime :=
  ⟨5, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4966 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4966 ∧ 2*v < 4966 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4966-u)-1).Prime ∧ (6*(4966-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4966-v)-1).Prime ∧ (6*(4966-v)+1).Prime :=
  ⟨38, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4967 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4967 ∧ 2*v < 4967 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4967-u)-1).Prime ∧ (6*(4967-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4967-v)-1).Prime ∧ (6*(4967-v)+1).Prime :=
  ⟨7, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4968 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4968 ∧ 2*v < 4968 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4968-u)-1).Prime ∧ (6*(4968-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4968-v)-1).Prime ∧ (6*(4968-v)+1).Prime :=
  ⟨23, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4969 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4969 ∧ 2*v < 4969 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4969-u)-1).Prime ∧ (6*(4969-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4969-v)-1).Prime ∧ (6*(4969-v)+1).Prime :=
  ⟨177, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4970 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4970 ∧ 2*v < 4970 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4970-u)-1).Prime ∧ (6*(4970-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4970-v)-1).Prime ∧ (6*(4970-v)+1).Prime :=
  ⟨10, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4971 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4971 ∧ 2*v < 4971 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4971-u)-1).Prime ∧ (6*(4971-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4971-v)-1).Prime ∧ (6*(4971-v)+1).Prime :=
  ⟨103, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4972 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4972 ∧ 2*v < 4972 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4972-u)-1).Prime ∧ (6*(4972-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4972-v)-1).Prime ∧ (6*(4972-v)+1).Prime :=
  ⟨12, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4973 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4973 ∧ 2*v < 4973 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4973-u)-1).Prime ∧ (6*(4973-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4973-v)-1).Prime ∧ (6*(4973-v)+1).Prime :=
  ⟨45, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4974 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4974 ∧ 2*v < 4974 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4974-u)-1).Prime ∧ (6*(4974-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4974-v)-1).Prime ∧ (6*(4974-v)+1).Prime :=
  ⟨137, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4975 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4975 ∧ 2*v < 4975 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4975-u)-1).Prime ∧ (6*(4975-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4975-v)-1).Prime ∧ (6*(4975-v)+1).Prime :=
  ⟨30, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4976 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4976 ∧ 2*v < 4976 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4976-u)-1).Prime ∧ (6*(4976-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4976-v)-1).Prime ∧ (6*(4976-v)+1).Prime :=
  ⟨758, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4977 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4977 ∧ 2*v < 4977 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4977-u)-1).Prime ∧ (6*(4977-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4977-v)-1).Prime ∧ (6*(4977-v)+1).Prime :=
  ⟨17, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4978 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4978 ∧ 2*v < 4978 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4978-u)-1).Prime ∧ (6*(4978-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4978-v)-1).Prime ∧ (6*(4978-v)+1).Prime :=
  ⟨18, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4979 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4979 ∧ 2*v < 4979 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4979-u)-1).Prime ∧ (6*(4979-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4979-v)-1).Prime ∧ (6*(4979-v)+1).Prime :=
  ⟨217, 322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4980 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4980 ∧ 2*v < 4980 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4980-u)-1).Prime ∧ (6*(4980-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4980-v)-1).Prime ∧ (6*(4980-v)+1).Prime :=
  ⟨52, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4981 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4981 ∧ 2*v < 4981 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4981-u)-1).Prime ∧ (6*(4981-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4981-v)-1).Prime ∧ (6*(4981-v)+1).Prime :=
  ⟨1, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4982 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4982 ∧ 2*v < 4982 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4982-u)-1).Prime ∧ (6*(4982-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4982-v)-1).Prime ∧ (6*(4982-v)+1).Prime :=
  ⟨2, 205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4983 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4983 ∧ 2*v < 4983 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4983-u)-1).Prime ∧ (6*(4983-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4983-v)-1).Prime ∧ (6*(4983-v)+1).Prime :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4984 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4984 ∧ 2*v < 4984 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4984-u)-1).Prime ∧ (6*(4984-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4984-v)-1).Prime ∧ (6*(4984-v)+1).Prime :=
  ⟨147, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4985 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4985 ∧ 2*v < 4985 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4985-u)-1).Prime ∧ (6*(4985-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4985-v)-1).Prime ∧ (6*(4985-v)+1).Prime :=
  ⟨5, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4986 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4986 ∧ 2*v < 4986 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4986-u)-1).Prime ∧ (6*(4986-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4986-v)-1).Prime ∧ (6*(4986-v)+1).Prime :=
  ⟨58, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4987 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4987 ∧ 2*v < 4987 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4987-u)-1).Prime ∧ (6*(4987-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4987-v)-1).Prime ∧ (6*(4987-v)+1).Prime :=
  ⟨7, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4988 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4988 ∧ 2*v < 4988 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4988-u)-1).Prime ∧ (6*(4988-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4988-v)-1).Prime ∧ (6*(4988-v)+1).Prime :=
  ⟨270, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4989 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4989 ∧ 2*v < 4989 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4989-u)-1).Prime ∧ (6*(4989-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4989-v)-1).Prime ∧ (6*(4989-v)+1).Prime :=
  ⟨357, 542, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_4840_4864 (m : ℕ) (hlo : 4840 ≤ m) (hhi : m ≤ 4864) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4840
  · exact exists_4841
  · exact exists_4842
  · exact exists_4843
  · exact exists_4844
  · exact exists_4845
  · exact exists_4846
  · exact exists_4847
  · exact exists_4848
  · exact exists_4849
  · exact exists_4850
  · exact exists_4851
  · exact exists_4852
  · exact exists_4853
  · exact exists_4854
  · exact exists_4855
  · exact exists_4856
  · exact exists_4857
  · exact exists_4858
  · exact exists_4859
  · exact exists_4860
  · exact exists_4861
  · exact exists_4862
  · exact exists_4863
  · exact exists_4864
private theorem block_4865_4889 (m : ℕ) (hlo : 4865 ≤ m) (hhi : m ≤ 4889) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4865
  · exact exists_4866
  · exact exists_4867
  · exact exists_4868
  · exact exists_4869
  · exact exists_4870
  · exact exists_4871
  · exact exists_4872
  · exact exists_4873
  · exact exists_4874
  · exact exists_4875
  · exact exists_4876
  · exact exists_4877
  · exact exists_4878
  · exact exists_4879
  · exact exists_4880
  · exact exists_4881
  · exact exists_4882
  · exact exists_4883
  · exact exists_4884
  · exact exists_4885
  · exact exists_4886
  · exact exists_4887
  · exact exists_4888
  · exact exists_4889
private theorem block_4890_4914 (m : ℕ) (hlo : 4890 ≤ m) (hhi : m ≤ 4914) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4890
  · exact exists_4891
  · exact exists_4892
  · exact exists_4893
  · exact exists_4894
  · exact exists_4895
  · exact exists_4896
  · exact exists_4897
  · exact exists_4898
  · exact exists_4899
  · exact exists_4900
  · exact exists_4901
  · exact exists_4902
  · exact exists_4903
  · exact exists_4904
  · exact exists_4905
  · exact exists_4906
  · exact exists_4907
  · exact exists_4908
  · exact exists_4909
  · exact exists_4910
  · exact exists_4911
  · exact exists_4912
  · exact exists_4913
  · exact exists_4914
private theorem block_4915_4939 (m : ℕ) (hlo : 4915 ≤ m) (hhi : m ≤ 4939) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4915
  · exact exists_4916
  · exact exists_4917
  · exact exists_4918
  · exact exists_4919
  · exact exists_4920
  · exact exists_4921
  · exact exists_4922
  · exact exists_4923
  · exact exists_4924
  · exact exists_4925
  · exact exists_4926
  · exact exists_4927
  · exact exists_4928
  · exact exists_4929
  · exact exists_4930
  · exact exists_4931
  · exact exists_4932
  · exact exists_4933
  · exact exists_4934
  · exact exists_4935
  · exact exists_4936
  · exact exists_4937
  · exact exists_4938
  · exact exists_4939
private theorem block_4940_4964 (m : ℕ) (hlo : 4940 ≤ m) (hhi : m ≤ 4964) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4940
  · exact exists_4941
  · exact exists_4942
  · exact exists_4943
  · exact exists_4944
  · exact exists_4945
  · exact exists_4946
  · exact exists_4947
  · exact exists_4948
  · exact exists_4949
  · exact exists_4950
  · exact exists_4951
  · exact exists_4952
  · exact exists_4953
  · exact exists_4954
  · exact exists_4955
  · exact exists_4956
  · exact exists_4957
  · exact exists_4958
  · exact exists_4959
  · exact exists_4960
  · exact exists_4961
  · exact exists_4962
  · exact exists_4963
  · exact exists_4964
private theorem block_4965_4989 (m : ℕ) (hlo : 4965 ≤ m) (hhi : m ≤ 4989) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4965
  · exact exists_4966
  · exact exists_4967
  · exact exists_4968
  · exact exists_4969
  · exact exists_4970
  · exact exists_4971
  · exact exists_4972
  · exact exists_4973
  · exact exists_4974
  · exact exists_4975
  · exact exists_4976
  · exact exists_4977
  · exact exists_4978
  · exact exists_4979
  · exact exists_4980
  · exact exists_4981
  · exact exists_4982
  · exact exists_4983
  · exact exists_4984
  · exact exists_4985
  · exact exists_4986
  · exact exists_4987
  · exact exists_4988
  · exact exists_4989

private theorem of_range (m : ℕ) (hlo : 4840 ≤ m) (hN : m ≤ 4989) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  rcases Nat.lt_or_ge m 4865 with h4865 | h4865
  · exact block_4840_4864 m hlo (Nat.lt_succ_iff.mp h4865)
  rcases Nat.lt_or_ge m 4890 with h4890 | h4890
  · exact block_4865_4889 m h4865 (Nat.lt_succ_iff.mp h4890)
  rcases Nat.lt_or_ge m 4915 with h4915 | h4915
  · exact block_4890_4914 m h4890 (Nat.lt_succ_iff.mp h4915)
  rcases Nat.lt_or_ge m 4940 with h4940 | h4940
  · exact block_4915_4939 m h4915 (Nat.lt_succ_iff.mp h4940)
  rcases Nat.lt_or_ge m 4965 with h4965 | h4965
  · exact block_4940_4964 m h4940 (Nat.lt_succ_iff.mp h4965)
  exact block_4965_4989 m h4965 hN

def H1 : Prop := ∀ m : ℕ, 4839 < m → m ≤ 4989 → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

def H2 : Prop := ∀ m : ℕ, 4989 < m → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 4840 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 4989
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
