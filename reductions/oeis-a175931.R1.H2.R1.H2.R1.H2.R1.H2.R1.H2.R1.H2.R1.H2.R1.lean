import OMAReductions.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a175931.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 5139 (cases in [4990, 5139]). -/

namespace OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4990 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4990 ∧ 2*v < 4990 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4990-u)-1).Prime ∧ (6*(4990-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4990-v)-1).Prime ∧ (6*(4990-v)+1).Prime :=
  ⟨10, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4991 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4991 ∧ 2*v < 4991 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4991-u)-1).Prime ∧ (6*(4991-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4991-v)-1).Prime ∧ (6*(4991-v)+1).Prime :=
  ⟨278, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4992 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4992 ∧ 2*v < 4992 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4992-u)-1).Prime ∧ (6*(4992-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4992-v)-1).Prime ∧ (6*(4992-v)+1).Prime :=
  ⟨12, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4993 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4993 ∧ 2*v < 4993 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4993-u)-1).Prime ∧ (6*(4993-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4993-v)-1).Prime ∧ (6*(4993-v)+1).Prime :=
  ⟨33, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4994 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4994 ∧ 2*v < 4994 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4994-u)-1).Prime ∧ (6*(4994-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4994-v)-1).Prime ∧ (6*(4994-v)+1).Prime :=
  ⟨217, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4995 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4995 ∧ 2*v < 4995 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4995-u)-1).Prime ∧ (6*(4995-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4995-v)-1).Prime ∧ (6*(4995-v)+1).Prime :=
  ⟨95, 270, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4996 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4996 ∧ 2*v < 4996 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4996-u)-1).Prime ∧ (6*(4996-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4996-v)-1).Prime ∧ (6*(4996-v)+1).Prime :=
  ⟨238, 278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4997 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4997 ∧ 2*v < 4997 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4997-u)-1).Prime ∧ (6*(4997-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4997-v)-1).Prime ∧ (6*(4997-v)+1).Prime :=
  ⟨17, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4998 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4998 ∧ 2*v < 4998 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4998-u)-1).Prime ∧ (6*(4998-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4998-v)-1).Prime ∧ (6*(4998-v)+1).Prime :=
  ⟨18, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4999 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4999 ∧ 2*v < 4999 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4999-u)-1).Prime ∧ (6*(4999-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4999-v)-1).Prime ∧ (6*(4999-v)+1).Prime :=
  ⟨452, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5000 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5000 ∧ 2*v < 5000 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5000-u)-1).Prime ∧ (6*(5000-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5000-v)-1).Prime ∧ (6*(5000-v)+1).Prime :=
  ⟨40, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5001 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5001 ∧ 2*v < 5001 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5001-u)-1).Prime ∧ (6*(5001-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5001-v)-1).Prime ∧ (6*(5001-v)+1).Prime :=
  ⟨103, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5002 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5002 ∧ 2*v < 5002 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5002-u)-1).Prime ∧ (6*(5002-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5002-v)-1).Prime ∧ (6*(5002-v)+1).Prime :=
  ⟨147, 455, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5003 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5003 ∧ 2*v < 5003 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5003-u)-1).Prime ∧ (6*(5003-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5003-v)-1).Prime ∧ (6*(5003-v)+1).Prime :=
  ⟨1, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5004 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5004 ∧ 2*v < 5004 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5004-u)-1).Prime ∧ (6*(5004-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5004-v)-1).Prime ∧ (6*(5004-v)+1).Prime :=
  ⟨2, 242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5005 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5005 ∧ 2*v < 5005 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5005-u)-1).Prime ∧ (6*(5005-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5005-v)-1).Prime ∧ (6*(5005-v)+1).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5006 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5006 ∧ 2*v < 5006 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5006-u)-1).Prime ∧ (6*(5006-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5006-v)-1).Prime ∧ (6*(5006-v)+1).Prime :=
  ⟨138, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5007 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5007 ∧ 2*v < 5007 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5007-u)-1).Prime ∧ (6*(5007-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5007-v)-1).Prime ∧ (6*(5007-v)+1).Prime :=
  ⟨5, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5008 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5008 ∧ 2*v < 5008 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5008-u)-1).Prime ∧ (6*(5008-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5008-v)-1).Prime ∧ (6*(5008-v)+1).Prime :=
  ⟨110, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5009 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5009 ∧ 2*v < 5009 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5009-u)-1).Prime ∧ (6*(5009-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5009-v)-1).Prime ∧ (6*(5009-v)+1).Prime :=
  ⟨7, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5010 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5010 ∧ 2*v < 5010 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5010-u)-1).Prime ∧ (6*(5010-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5010-v)-1).Prime ∧ (6*(5010-v)+1).Prime :=
  ⟨30, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5011 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5011 ∧ 2*v < 5011 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5011-u)-1).Prime ∧ (6*(5011-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5011-v)-1).Prime ∧ (6*(5011-v)+1).Prime :=
  ⟨143, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5012 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5012 ∧ 2*v < 5012 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5012-u)-1).Prime ∧ (6*(5012-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5012-v)-1).Prime ∧ (6*(5012-v)+1).Prime :=
  ⟨10, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5013 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5013 ∧ 2*v < 5013 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5013-u)-1).Prime ∧ (6*(5013-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5013-v)-1).Prime ∧ (6*(5013-v)+1).Prime :=
  ⟨33, 278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5014 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5014 ∧ 2*v < 5014 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5014-u)-1).Prime ∧ (6*(5014-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5014-v)-1).Prime ∧ (6*(5014-v)+1).Prime :=
  ⟨12, 177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5015 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5015 ∧ 2*v < 5015 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5015-u)-1).Prime ∧ (6*(5015-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5015-v)-1).Prime ∧ (6*(5015-v)+1).Prime :=
  ⟨70, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5016 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5016 ∧ 2*v < 5016 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5016-u)-1).Prime ∧ (6*(5016-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5016-v)-1).Prime ∧ (6*(5016-v)+1).Prime :=
  ⟨1, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5017 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5017 ∧ 2*v < 5017 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5017-u)-1).Prime ∧ (6*(5017-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5017-v)-1).Prime ∧ (6*(5017-v)+1).Prime :=
  ⟨2, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5018 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5018 ∧ 2*v < 5018 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5018-u)-1).Prime ∧ (6*(5018-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5018-v)-1).Prime ∧ (6*(5018-v)+1).Prime :=
  ⟨3, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5019 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5019 ∧ 2*v < 5019 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5019-u)-1).Prime ∧ (6*(5019-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5019-v)-1).Prime ∧ (6*(5019-v)+1).Prime :=
  ⟨17, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5020 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5020 ∧ 2*v < 5020 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5020-u)-1).Prime ∧ (6*(5020-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5020-v)-1).Prime ∧ (6*(5020-v)+1).Prime :=
  ⟨5, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5021 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5021 ∧ 2*v < 5021 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5021-u)-1).Prime ∧ (6*(5021-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5021-v)-1).Prime ∧ (6*(5021-v)+1).Prime :=
  ⟨338, 688, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5022 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5022 ∧ 2*v < 5022 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5022-u)-1).Prime ∧ (6*(5022-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5022-v)-1).Prime ∧ (6*(5022-v)+1).Prime :=
  ⟨7, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5023 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5023 ∧ 2*v < 5023 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5023-u)-1).Prime ∧ (6*(5023-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5023-v)-1).Prime ∧ (6*(5023-v)+1).Prime :=
  ⟨95, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5024 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5024 ∧ 2*v < 5024 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5024-u)-1).Prime ∧ (6*(5024-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5024-v)-1).Prime ∧ (6*(5024-v)+1).Prime :=
  ⟨1, 247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5025 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5025 ∧ 2*v < 5025 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5025-u)-1).Prime ∧ (6*(5025-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5025-v)-1).Prime ∧ (6*(5025-v)+1).Prime :=
  ⟨2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5026 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5026 ∧ 2*v < 5026 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5026-u)-1).Prime ∧ (6*(5026-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5026-v)-1).Prime ∧ (6*(5026-v)+1).Prime :=
  ⟨3, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5027 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5027 ∧ 2*v < 5027 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5027-u)-1).Prime ∧ (6*(5027-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5027-v)-1).Prime ∧ (6*(5027-v)+1).Prime :=
  ⟨12, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5028 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5028 ∧ 2*v < 5028 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5028-u)-1).Prime ∧ (6*(5028-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5028-v)-1).Prime ∧ (6*(5028-v)+1).Prime :=
  ⟨5, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5029 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5029 ∧ 2*v < 5029 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5029-u)-1).Prime ∧ (6*(5029-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5029-v)-1).Prime ∧ (6*(5029-v)+1).Prime :=
  ⟨192, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5030 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5030 ∧ 2*v < 5030 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5030-u)-1).Prime ∧ (6*(5030-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5030-v)-1).Prime ∧ (6*(5030-v)+1).Prime :=
  ⟨7, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5031 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5031 ∧ 2*v < 5031 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5031-u)-1).Prime ∧ (6*(5031-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5031-v)-1).Prime ∧ (6*(5031-v)+1).Prime :=
  ⟨103, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5032 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5032 ∧ 2*v < 5032 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5032-u)-1).Prime ∧ (6*(5032-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5032-v)-1).Prime ∧ (6*(5032-v)+1).Prime :=
  ⟨17, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5033 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5033 ∧ 2*v < 5033 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5033-u)-1).Prime ∧ (6*(5033-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5033-v)-1).Prime ∧ (6*(5033-v)+1).Prime :=
  ⟨10, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5034 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5034 ∧ 2*v < 5034 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5034-u)-1).Prime ∧ (6*(5034-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5034-v)-1).Prime ∧ (6*(5034-v)+1).Prime :=
  ⟨32, 242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5035 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5035 ∧ 2*v < 5035 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5035-u)-1).Prime ∧ (6*(5035-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5035-v)-1).Prime ∧ (6*(5035-v)+1).Prime :=
  ⟨12, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5036 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5036 ∧ 2*v < 5036 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5036-u)-1).Prime ∧ (6*(5036-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5036-v)-1).Prime ∧ (6*(5036-v)+1).Prime :=
  ⟨138, 278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5037 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5037 ∧ 2*v < 5037 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5037-u)-1).Prime ∧ (6*(5037-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5037-v)-1).Prime ∧ (6*(5037-v)+1).Prime :=
  ⟨77, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5038 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5038 ∧ 2*v < 5038 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5038-u)-1).Prime ∧ (6*(5038-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5038-v)-1).Prime ∧ (6*(5038-v)+1).Prime :=
  ⟨23, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5039 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5039 ∧ 2*v < 5039 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5039-u)-1).Prime ∧ (6*(5039-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5039-v)-1).Prime ∧ (6*(5039-v)+1).Prime :=
  ⟨247, 562, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5040 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5040 ∧ 2*v < 5040 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5040-u)-1).Prime ∧ (6*(5040-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5040-v)-1).Prime ∧ (6*(5040-v)+1).Prime :=
  ⟨17, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5041 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5041 ∧ 2*v < 5041 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5041-u)-1).Prime ∧ (6*(5041-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5041-v)-1).Prime ∧ (6*(5041-v)+1).Prime :=
  ⟨18, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5042 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5042 ∧ 2*v < 5042 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5042-u)-1).Prime ∧ (6*(5042-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5042-v)-1).Prime ∧ (6*(5042-v)+1).Prime :=
  ⟨40, 205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5043 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5043 ∧ 2*v < 5043 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5043-u)-1).Prime ∧ (6*(5043-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5043-v)-1).Prime ∧ (6*(5043-v)+1).Prime :=
  ⟨143, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5044 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5044 ∧ 2*v < 5044 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5044-u)-1).Prime ∧ (6*(5044-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5044-v)-1).Prime ∧ (6*(5044-v)+1).Prime :=
  ⟨347, 562, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5045 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5045 ∧ 2*v < 5045 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5045-u)-1).Prime ∧ (6*(5045-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5045-v)-1).Prime ∧ (6*(5045-v)+1).Prime :=
  ⟨30, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5046 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5046 ∧ 2*v < 5046 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5046-u)-1).Prime ∧ (6*(5046-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5046-v)-1).Prime ∧ (6*(5046-v)+1).Prime :=
  ⟨1, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5047 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5047 ∧ 2*v < 5047 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5047-u)-1).Prime ∧ (6*(5047-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5047-v)-1).Prime ∧ (6*(5047-v)+1).Prime :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5048 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5048 ∧ 2*v < 5048 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5048-u)-1).Prime ∧ (6*(5048-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5048-v)-1).Prime ∧ (6*(5048-v)+1).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5049 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5049 ∧ 2*v < 5049 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5049-u)-1).Prime ∧ (6*(5049-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5049-v)-1).Prime ∧ (6*(5049-v)+1).Prime :=
  ⟨47, 287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5050 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5050 ∧ 2*v < 5050 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5050-u)-1).Prime ∧ (6*(5050-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5050-v)-1).Prime ∧ (6*(5050-v)+1).Prime :=
  ⟨5, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5051 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5051 ∧ 2*v < 5051 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5051-u)-1).Prime ∧ (6*(5051-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5051-v)-1).Prime ∧ (6*(5051-v)+1).Prime :=
  ⟨333, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5052 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5052 ∧ 2*v < 5052 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5052-u)-1).Prime ∧ (6*(5052-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5052-v)-1).Prime ∧ (6*(5052-v)+1).Prime :=
  ⟨7, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5053 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5053 ∧ 2*v < 5053 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5053-u)-1).Prime ∧ (6*(5053-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5053-v)-1).Prime ∧ (6*(5053-v)+1).Prime :=
  ⟨30, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5054 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5054 ∧ 2*v < 5054 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5054-u)-1).Prime ∧ (6*(5054-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5054-v)-1).Prime ∧ (6*(5054-v)+1).Prime :=
  ⟨52, 217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5055 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5055 ∧ 2*v < 5055 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5055-u)-1).Prime ∧ (6*(5055-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5055-v)-1).Prime ∧ (6*(5055-v)+1).Prime :=
  ⟨10, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5056 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5056 ∧ 2*v < 5056 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5056-u)-1).Prime ∧ (6*(5056-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5056-v)-1).Prime ∧ (6*(5056-v)+1).Prime :=
  ⟨33, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5057 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5057 ∧ 2*v < 5057 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5057-u)-1).Prime ∧ (6*(5057-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5057-v)-1).Prime ∧ (6*(5057-v)+1).Prime :=
  ⟨12, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5058 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5058 ∧ 2*v < 5058 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5058-u)-1).Prime ∧ (6*(5058-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5058-v)-1).Prime ∧ (6*(5058-v)+1).Prime :=
  ⟨333, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5059 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5059 ∧ 2*v < 5059 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5059-u)-1).Prime ∧ (6*(5059-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5059-v)-1).Prime ∧ (6*(5059-v)+1).Prime :=
  ⟨577, 612, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5060 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5060 ∧ 2*v < 5060 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5060-u)-1).Prime ∧ (6*(5060-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5060-v)-1).Prime ∧ (6*(5060-v)+1).Prime :=
  ⟨45, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5061 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5061 ∧ 2*v < 5061 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5061-u)-1).Prime ∧ (6*(5061-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5061-v)-1).Prime ∧ (6*(5061-v)+1).Prime :=
  ⟨38, 348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5062 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5062 ∧ 2*v < 5062 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5062-u)-1).Prime ∧ (6*(5062-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5062-v)-1).Prime ∧ (6*(5062-v)+1).Prime :=
  ⟨17, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5063 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5063 ∧ 2*v < 5063 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5063-u)-1).Prime ∧ (6*(5063-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5063-v)-1).Prime ∧ (6*(5063-v)+1).Prime :=
  ⟨18, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5064 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5064 ∧ 2*v < 5064 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5064-u)-1).Prime ∧ (6*(5064-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5064-v)-1).Prime ∧ (6*(5064-v)+1).Prime :=
  ⟨287, 432, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5065 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5065 ∧ 2*v < 5065 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5065-u)-1).Prime ∧ (6*(5065-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5065-v)-1).Prime ∧ (6*(5065-v)+1).Prime :=
  ⟨137, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5066 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5066 ∧ 2*v < 5066 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5066-u)-1).Prime ∧ (6*(5066-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5066-v)-1).Prime ∧ (6*(5066-v)+1).Prime :=
  ⟨1, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5067 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5067 ∧ 2*v < 5067 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5067-u)-1).Prime ∧ (6*(5067-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5067-v)-1).Prime ∧ (6*(5067-v)+1).Prime :=
  ⟨2, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5068 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5068 ∧ 2*v < 5068 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5068-u)-1).Prime ∧ (6*(5068-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5068-v)-1).Prime ∧ (6*(5068-v)+1).Prime :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5069 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5069 ∧ 2*v < 5069 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5069-u)-1).Prime ∧ (6*(5069-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5069-v)-1).Prime ∧ (6*(5069-v)+1).Prime :=
  ⟨577, 747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5070 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5070 ∧ 2*v < 5070 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5070-u)-1).Prime ∧ (6*(5070-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5070-v)-1).Prime ∧ (6*(5070-v)+1).Prime :=
  ⟨5, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5071 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5071 ∧ 2*v < 5071 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5071-u)-1).Prime ∧ (6*(5071-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5071-v)-1).Prime ∧ (6*(5071-v)+1).Prime :=
  ⟨143, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5072 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5072 ∧ 2*v < 5072 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5072-u)-1).Prime ∧ (6*(5072-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5072-v)-1).Prime ∧ (6*(5072-v)+1).Prime :=
  ⟨7, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5073 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5073 ∧ 2*v < 5073 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5073-u)-1).Prime ∧ (6*(5073-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5073-v)-1).Prime ∧ (6*(5073-v)+1).Prime :=
  ⟨58, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5074 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5074 ∧ 2*v < 5074 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5074-u)-1).Prime ∧ (6*(5074-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5074-v)-1).Prime ∧ (6*(5074-v)+1).Prime :=
  ⟨72, 312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5075 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5075 ∧ 2*v < 5075 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5075-u)-1).Prime ∧ (6*(5075-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5075-v)-1).Prime ∧ (6*(5075-v)+1).Prime :=
  ⟨10, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5076 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5076 ∧ 2*v < 5076 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5076-u)-1).Prime ∧ (6*(5076-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5076-v)-1).Prime ∧ (6*(5076-v)+1).Prime :=
  ⟨913, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5077 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5077 ∧ 2*v < 5077 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5077-u)-1).Prime ∧ (6*(5077-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5077-v)-1).Prime ∧ (6*(5077-v)+1).Prime :=
  ⟨12, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5078 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5078 ∧ 2*v < 5078 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5078-u)-1).Prime ∧ (6*(5078-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5078-v)-1).Prime ∧ (6*(5078-v)+1).Prime :=
  ⟨33, 425, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5079 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5079 ∧ 2*v < 5079 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5079-u)-1).Prime ∧ (6*(5079-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5079-v)-1).Prime ∧ (6*(5079-v)+1).Prime :=
  ⟨1, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5080 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5080 ∧ 2*v < 5080 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5080-u)-1).Prime ∧ (6*(5080-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5080-v)-1).Prime ∧ (6*(5080-v)+1).Prime :=
  ⟨2, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5081 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5081 ∧ 2*v < 5081 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5081-u)-1).Prime ∧ (6*(5081-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5081-v)-1).Prime ∧ (6*(5081-v)+1).Prime :=
  ⟨3, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5082 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5082 ∧ 2*v < 5082 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5082-u)-1).Prime ∧ (6*(5082-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5082-v)-1).Prime ∧ (6*(5082-v)+1).Prime :=
  ⟨17, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5083 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5083 ∧ 2*v < 5083 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5083-u)-1).Prime ∧ (6*(5083-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5083-v)-1).Prime ∧ (6*(5083-v)+1).Prime :=
  ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5084 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5084 ∧ 2*v < 5084 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5084-u)-1).Prime ∧ (6*(5084-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5084-v)-1).Prime ∧ (6*(5084-v)+1).Prime :=
  ⟨2, 247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5085 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5085 ∧ 2*v < 5085 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5085-u)-1).Prime ∧ (6*(5085-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5085-v)-1).Prime ∧ (6*(5085-v)+1).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5086 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5086 ∧ 2*v < 5086 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5086-u)-1).Prime ∧ (6*(5086-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5086-v)-1).Prime ∧ (6*(5086-v)+1).Prime :=
  ⟨373, 753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5087 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5087 ∧ 2*v < 5087 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5087-u)-1).Prime ∧ (6*(5087-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5087-v)-1).Prime ∧ (6*(5087-v)+1).Prime :=
  ⟨5, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5088 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5088 ∧ 2*v < 5088 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5088-u)-1).Prime ∧ (6*(5088-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5088-v)-1).Prime ∧ (6*(5088-v)+1).Prime :=
  ⟨10, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5089 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5089 ∧ 2*v < 5089 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5089-u)-1).Prime ∧ (6*(5089-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5089-v)-1).Prime ∧ (6*(5089-v)+1).Prime :=
  ⟨7, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5090 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5090 ∧ 2*v < 5090 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5090-u)-1).Prime ∧ (6*(5090-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5090-v)-1).Prime ∧ (6*(5090-v)+1).Prime :=
  ⟨12, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5091 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5091 ∧ 2*v < 5091 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5091-u)-1).Prime ∧ (6*(5091-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5091-v)-1).Prime ∧ (6*(5091-v)+1).Prime :=
  ⟨333, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5092 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5092 ∧ 2*v < 5092 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5092-u)-1).Prime ∧ (6*(5092-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5092-v)-1).Prime ∧ (6*(5092-v)+1).Prime :=
  ⟨10, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5093 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5093 ∧ 2*v < 5093 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5093-u)-1).Prime ∧ (6*(5093-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5093-v)-1).Prime ∧ (6*(5093-v)+1).Prime :=
  ⟨70, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5094 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5094 ∧ 2*v < 5094 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5094-u)-1).Prime ∧ (6*(5094-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5094-v)-1).Prime ∧ (6*(5094-v)+1).Prime :=
  ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5095 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5095 ∧ 2*v < 5095 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5095-u)-1).Prime ∧ (6*(5095-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5095-v)-1).Prime ∧ (6*(5095-v)+1).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5096 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5096 ∧ 2*v < 5096 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5096-u)-1).Prime ∧ (6*(5096-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5096-v)-1).Prime ∧ (6*(5096-v)+1).Prime :=
  ⟨3, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5097 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5097 ∧ 2*v < 5097 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5097-u)-1).Prime ∧ (6*(5097-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5097-v)-1).Prime ∧ (6*(5097-v)+1).Prime :=
  ⟨32, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5098 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5098 ∧ 2*v < 5098 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5098-u)-1).Prime ∧ (6*(5098-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5098-v)-1).Prime ∧ (6*(5098-v)+1).Prime :=
  ⟨5, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5099 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5099 ∧ 2*v < 5099 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5099-u)-1).Prime ∧ (6*(5099-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5099-v)-1).Prime ∧ (6*(5099-v)+1).Prime :=
  ⟨17, 322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5100 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5100 ∧ 2*v < 5100 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5100-u)-1).Prime ∧ (6*(5100-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5100-v)-1).Prime ∧ (6*(5100-v)+1).Prime :=
  ⟨7, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5101 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5101 ∧ 2*v < 5101 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5101-u)-1).Prime ∧ (6*(5101-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5101-v)-1).Prime ∧ (6*(5101-v)+1).Prime :=
  ⟨23, 448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5102 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5102 ∧ 2*v < 5102 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5102-u)-1).Prime ∧ (6*(5102-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5102-v)-1).Prime ∧ (6*(5102-v)+1).Prime :=
  ⟨87, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5103 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5103 ∧ 2*v < 5103 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5103-u)-1).Prime ∧ (6*(5103-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5103-v)-1).Prime ∧ (6*(5103-v)+1).Prime :=
  ⟨10, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5104 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5104 ∧ 2*v < 5104 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5104-u)-1).Prime ∧ (6*(5104-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5104-v)-1).Prime ∧ (6*(5104-v)+1).Prime :=
  ⟨312, 612, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5105 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5105 ∧ 2*v < 5105 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5105-u)-1).Prime ∧ (6*(5105-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5105-v)-1).Prime ∧ (6*(5105-v)+1).Prime :=
  ⟨12, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5106 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5106 ∧ 2*v < 5106 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5106-u)-1).Prime ∧ (6*(5106-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5106-v)-1).Prime ∧ (6*(5106-v)+1).Prime :=
  ⟨238, 348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5107 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5107 ∧ 2*v < 5107 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5107-u)-1).Prime ∧ (6*(5107-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5107-v)-1).Prime ∧ (6*(5107-v)+1).Prime :=
  ⟨25, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5108 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5108 ∧ 2*v < 5108 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5108-u)-1).Prime ∧ (6*(5108-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5108-v)-1).Prime ∧ (6*(5108-v)+1).Prime :=
  ⟨30, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5109 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5109 ∧ 2*v < 5109 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5109-u)-1).Prime ∧ (6*(5109-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5109-v)-1).Prime ∧ (6*(5109-v)+1).Prime :=
  ⟨107, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5110 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5110 ∧ 2*v < 5110 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5110-u)-1).Prime ∧ (6*(5110-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5110-v)-1).Prime ∧ (6*(5110-v)+1).Prime :=
  ⟨17, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5111 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5111 ∧ 2*v < 5111 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5111-u)-1).Prime ∧ (6*(5111-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5111-v)-1).Prime ∧ (6*(5111-v)+1).Prime :=
  ⟨18, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5112 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5112 ∧ 2*v < 5112 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5112-u)-1).Prime ∧ (6*(5112-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5112-v)-1).Prime ∧ (6*(5112-v)+1).Prime :=
  ⟨30, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5113 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5113 ∧ 2*v < 5113 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5113-u)-1).Prime ∧ (6*(5113-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5113-v)-1).Prime ∧ (6*(5113-v)+1).Prime :=
  ⟨213, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5114 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5114 ∧ 2*v < 5114 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5114-u)-1).Prime ∧ (6*(5114-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5114-v)-1).Prime ∧ (6*(5114-v)+1).Prime :=
  ⟨32, 322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5115 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5115 ∧ 2*v < 5115 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5115-u)-1).Prime ∧ (6*(5115-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5115-v)-1).Prime ∧ (6*(5115-v)+1).Prime :=
  ⟨33, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5116 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5116 ∧ 2*v < 5116 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5116-u)-1).Prime ∧ (6*(5116-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5116-v)-1).Prime ∧ (6*(5116-v)+1).Prime :=
  ⟨23, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5117 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5117 ∧ 2*v < 5117 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5117-u)-1).Prime ∧ (6*(5117-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5117-v)-1).Prime ∧ (6*(5117-v)+1).Prime :=
  ⟨52, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5118 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5118 ∧ 2*v < 5118 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5118-u)-1).Prime ∧ (6*(5118-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5118-v)-1).Prime ∧ (6*(5118-v)+1).Prime :=
  ⟨25, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5119 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5119 ∧ 2*v < 5119 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5119-u)-1).Prime ∧ (6*(5119-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5119-v)-1).Prime ∧ (6*(5119-v)+1).Prime :=
  ⟨357, 637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5120 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5120 ∧ 2*v < 5120 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5120-u)-1).Prime ∧ (6*(5120-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5120-v)-1).Prime ∧ (6*(5120-v)+1).Prime :=
  ⟨38, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5121 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5121 ∧ 2*v < 5121 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5121-u)-1).Prime ∧ (6*(5121-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5121-v)-1).Prime ∧ (6*(5121-v)+1).Prime :=
  ⟨903, 1348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5122 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5122 ∧ 2*v < 5122 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5122-u)-1).Prime ∧ (6*(5122-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5122-v)-1).Prime ∧ (6*(5122-v)+1).Prime :=
  ⟨40, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5123 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5123 ∧ 2*v < 5123 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5123-u)-1).Prime ∧ (6*(5123-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5123-v)-1).Prime ∧ (6*(5123-v)+1).Prime :=
  ⟨30, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5124 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5124 ∧ 2*v < 5124 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5124-u)-1).Prime ∧ (6*(5124-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5124-v)-1).Prime ∧ (6*(5124-v)+1).Prime :=
  ⟨287, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5125 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5125 ∧ 2*v < 5125 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5125-u)-1).Prime ∧ (6*(5125-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5125-v)-1).Prime ∧ (6*(5125-v)+1).Prime :=
  ⟨32, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5126 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5126 ∧ 2*v < 5126 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5126-u)-1).Prime ∧ (6*(5126-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5126-v)-1).Prime ∧ (6*(5126-v)+1).Prime :=
  ⟨33, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5127 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5127 ∧ 2*v < 5127 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5127-u)-1).Prime ∧ (6*(5127-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5127-v)-1).Prime ∧ (6*(5127-v)+1).Prime :=
  ⟨45, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5128 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5128 ∧ 2*v < 5128 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5128-u)-1).Prime ∧ (6*(5128-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5128-v)-1).Prime ∧ (6*(5128-v)+1).Prime :=
  ⟨443, 560, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5129 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5129 ∧ 2*v < 5129 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5129-u)-1).Prime ∧ (6*(5129-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5129-v)-1).Prime ∧ (6*(5129-v)+1).Prime :=
  ⟨47, 352, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5130 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5130 ∧ 2*v < 5130 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5130-u)-1).Prime ∧ (6*(5130-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5130-v)-1).Prime ∧ (6*(5130-v)+1).Prime :=
  ⟨52, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5131 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5131 ∧ 2*v < 5131 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5131-u)-1).Prime ∧ (6*(5131-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5131-v)-1).Prime ∧ (6*(5131-v)+1).Prime :=
  ⟨38, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5132 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5132 ∧ 2*v < 5132 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5132-u)-1).Prime ∧ (6*(5132-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5132-v)-1).Prime ∧ (6*(5132-v)+1).Prime :=
  ⟨87, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5133 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5133 ∧ 2*v < 5133 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5133-u)-1).Prime ∧ (6*(5133-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5133-v)-1).Prime ∧ (6*(5133-v)+1).Prime :=
  ⟨40, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5134 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5134 ∧ 2*v < 5134 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5134-u)-1).Prime ∧ (6*(5134-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5134-v)-1).Prime ∧ (6*(5134-v)+1).Prime :=
  ⟨52, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5135 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5135 ∧ 2*v < 5135 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5135-u)-1).Prime ∧ (6*(5135-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5135-v)-1).Prime ∧ (6*(5135-v)+1).Prime :=
  ⟨70, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5136 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5136 ∧ 2*v < 5136 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5136-u)-1).Prime ∧ (6*(5136-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5136-v)-1).Prime ∧ (6*(5136-v)+1).Prime :=
  ⟨58, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5137 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5137 ∧ 2*v < 5137 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5137-u)-1).Prime ∧ (6*(5137-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5137-v)-1).Prime ∧ (6*(5137-v)+1).Prime :=
  ⟨72, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5138 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5138 ∧ 2*v < 5138 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5138-u)-1).Prime ∧ (6*(5138-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5138-v)-1).Prime ∧ (6*(5138-v)+1).Prime :=
  ⟨45, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5139 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5139 ∧ 2*v < 5139 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5139-u)-1).Prime ∧ (6*(5139-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5139-v)-1).Prime ∧ (6*(5139-v)+1).Prime :=
  ⟨137, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_4990_5014 (m : ℕ) (hlo : 4990 ≤ m) (hhi : m ≤ 5014) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4990
  · exact exists_4991
  · exact exists_4992
  · exact exists_4993
  · exact exists_4994
  · exact exists_4995
  · exact exists_4996
  · exact exists_4997
  · exact exists_4998
  · exact exists_4999
  · exact exists_5000
  · exact exists_5001
  · exact exists_5002
  · exact exists_5003
  · exact exists_5004
  · exact exists_5005
  · exact exists_5006
  · exact exists_5007
  · exact exists_5008
  · exact exists_5009
  · exact exists_5010
  · exact exists_5011
  · exact exists_5012
  · exact exists_5013
  · exact exists_5014
private theorem block_5015_5039 (m : ℕ) (hlo : 5015 ≤ m) (hhi : m ≤ 5039) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5015
  · exact exists_5016
  · exact exists_5017
  · exact exists_5018
  · exact exists_5019
  · exact exists_5020
  · exact exists_5021
  · exact exists_5022
  · exact exists_5023
  · exact exists_5024
  · exact exists_5025
  · exact exists_5026
  · exact exists_5027
  · exact exists_5028
  · exact exists_5029
  · exact exists_5030
  · exact exists_5031
  · exact exists_5032
  · exact exists_5033
  · exact exists_5034
  · exact exists_5035
  · exact exists_5036
  · exact exists_5037
  · exact exists_5038
  · exact exists_5039
private theorem block_5040_5064 (m : ℕ) (hlo : 5040 ≤ m) (hhi : m ≤ 5064) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5040
  · exact exists_5041
  · exact exists_5042
  · exact exists_5043
  · exact exists_5044
  · exact exists_5045
  · exact exists_5046
  · exact exists_5047
  · exact exists_5048
  · exact exists_5049
  · exact exists_5050
  · exact exists_5051
  · exact exists_5052
  · exact exists_5053
  · exact exists_5054
  · exact exists_5055
  · exact exists_5056
  · exact exists_5057
  · exact exists_5058
  · exact exists_5059
  · exact exists_5060
  · exact exists_5061
  · exact exists_5062
  · exact exists_5063
  · exact exists_5064
private theorem block_5065_5089 (m : ℕ) (hlo : 5065 ≤ m) (hhi : m ≤ 5089) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5065
  · exact exists_5066
  · exact exists_5067
  · exact exists_5068
  · exact exists_5069
  · exact exists_5070
  · exact exists_5071
  · exact exists_5072
  · exact exists_5073
  · exact exists_5074
  · exact exists_5075
  · exact exists_5076
  · exact exists_5077
  · exact exists_5078
  · exact exists_5079
  · exact exists_5080
  · exact exists_5081
  · exact exists_5082
  · exact exists_5083
  · exact exists_5084
  · exact exists_5085
  · exact exists_5086
  · exact exists_5087
  · exact exists_5088
  · exact exists_5089
private theorem block_5090_5114 (m : ℕ) (hlo : 5090 ≤ m) (hhi : m ≤ 5114) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5090
  · exact exists_5091
  · exact exists_5092
  · exact exists_5093
  · exact exists_5094
  · exact exists_5095
  · exact exists_5096
  · exact exists_5097
  · exact exists_5098
  · exact exists_5099
  · exact exists_5100
  · exact exists_5101
  · exact exists_5102
  · exact exists_5103
  · exact exists_5104
  · exact exists_5105
  · exact exists_5106
  · exact exists_5107
  · exact exists_5108
  · exact exists_5109
  · exact exists_5110
  · exact exists_5111
  · exact exists_5112
  · exact exists_5113
  · exact exists_5114
private theorem block_5115_5139 (m : ℕ) (hlo : 5115 ≤ m) (hhi : m ≤ 5139) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5115
  · exact exists_5116
  · exact exists_5117
  · exact exists_5118
  · exact exists_5119
  · exact exists_5120
  · exact exists_5121
  · exact exists_5122
  · exact exists_5123
  · exact exists_5124
  · exact exists_5125
  · exact exists_5126
  · exact exists_5127
  · exact exists_5128
  · exact exists_5129
  · exact exists_5130
  · exact exists_5131
  · exact exists_5132
  · exact exists_5133
  · exact exists_5134
  · exact exists_5135
  · exact exists_5136
  · exact exists_5137
  · exact exists_5138
  · exact exists_5139

private theorem of_range (m : ℕ) (hlo : 4990 ≤ m) (hN : m ≤ 5139) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  rcases Nat.lt_or_ge m 5015 with h5015 | h5015
  · exact block_4990_5014 m hlo (Nat.lt_succ_iff.mp h5015)
  rcases Nat.lt_or_ge m 5040 with h5040 | h5040
  · exact block_5015_5039 m h5015 (Nat.lt_succ_iff.mp h5040)
  rcases Nat.lt_or_ge m 5065 with h5065 | h5065
  · exact block_5040_5064 m h5040 (Nat.lt_succ_iff.mp h5065)
  rcases Nat.lt_or_ge m 5090 with h5090 | h5090
  · exact block_5065_5089 m h5065 (Nat.lt_succ_iff.mp h5090)
  rcases Nat.lt_or_ge m 5115 with h5115 | h5115
  · exact block_5090_5114 m h5090 (Nat.lt_succ_iff.mp h5115)
  exact block_5115_5139 m h5115 hN

def H1 : Prop := ∀ m : ℕ, 4989 < m → m ≤ 5139 → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

def H2 : Prop := ∀ m : ℕ, 5139 < m → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 4990 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 5139
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
