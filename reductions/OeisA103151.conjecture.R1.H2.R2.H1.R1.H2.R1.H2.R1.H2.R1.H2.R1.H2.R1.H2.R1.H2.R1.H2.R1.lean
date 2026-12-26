import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA103151.conjecture.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1001200 (cases in [1001051, 1001200]). -/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1001051 : ∃ u v : ℕ, u + v + 1 = 1001051 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001050, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001052 : ∃ u v : ℕ, u + v + 1 = 1001052 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001053 : ∃ u v : ℕ, u + v + 1 = 1001053 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001054 : ∃ u v : ℕ, u + v + 1 = 1001054 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001055 : ∃ u v : ℕ, u + v + 1 = 1001055 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001056 : ∃ u v : ℕ, u + v + 1 = 1001056 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001057 : ∃ u v : ℕ, u + v + 1 = 1001057 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001058 : ∃ u v : ℕ, u + v + 1 = 1001058 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001059 : ∃ u v : ℕ, u + v + 1 = 1001059 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001060 : ∃ u v : ℕ, u + v + 1 = 1001060 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001061 : ∃ u v : ℕ, u + v + 1 = 1001061 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001062 : ∃ u v : ℕ, u + v + 1 = 1001062 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001063 : ∃ u v : ℕ, u + v + 1 = 1001063 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001064 : ∃ u v : ℕ, u + v + 1 = 1001064 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1001050, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001065 : ∃ u v : ℕ, u + v + 1 = 1001065 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001066 : ∃ u v : ℕ, u + v + 1 = 1001066 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1001051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001067 : ∃ u v : ℕ, u + v + 1 = 1001067 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001068 : ∃ u v : ℕ, u + v + 1 = 1001068 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001069 : ∃ u v : ℕ, u + v + 1 = 1001069 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1001051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001070 : ∃ u v : ℕ, u + v + 1 = 1001070 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001071 : ∃ u v : ℕ, u + v + 1 = 1001071 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1001053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001072 : ∃ u v : ℕ, u + v + 1 = 1001072 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001073 : ∃ u v : ℕ, u + v + 1 = 1001073 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001074 : ∃ u v : ℕ, u + v + 1 = 1001074 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001075 : ∃ u v : ℕ, u + v + 1 = 1001075 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001076 : ∃ u v : ℕ, u + v + 1 = 1001076 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001075, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001077 : ∃ u v : ℕ, u + v + 1 = 1001077 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001076, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001078 : ∃ u v : ℕ, u + v + 1 = 1001078 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001076, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001079 : ∃ u v : ℕ, u + v + 1 = 1001079 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001076, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001080 : ∃ u v : ℕ, u + v + 1 = 1001080 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001076, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001081 : ∃ u v : ℕ, u + v + 1 = 1001081 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001080, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001082 : ∃ u v : ℕ, u + v + 1 = 1001082 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001080, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001083 : ∃ u v : ℕ, u + v + 1 = 1001083 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001080, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001084 : ∃ u v : ℕ, u + v + 1 = 1001084 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001080, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001085 : ∃ u v : ℕ, u + v + 1 = 1001085 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001080, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001086 : ∃ u v : ℕ, u + v + 1 = 1001086 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001076, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001087 : ∃ u v : ℕ, u + v + 1 = 1001087 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001080, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001088 : ∃ u v : ℕ, u + v + 1 = 1001088 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001080, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001089 : ∃ u v : ℕ, u + v + 1 = 1001089 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001080, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001090 : ∃ u v : ℕ, u + v + 1 = 1001090 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001080, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001091 : ∃ u v : ℕ, u + v + 1 = 1001091 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001090, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001092 : ∃ u v : ℕ, u + v + 1 = 1001092 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001090, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001093 : ∃ u v : ℕ, u + v + 1 = 1001093 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001090, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001094 : ∃ u v : ℕ, u + v + 1 = 1001094 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001090, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001095 : ∃ u v : ℕ, u + v + 1 = 1001095 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001090, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001096 : ∃ u v : ℕ, u + v + 1 = 1001096 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨24, 1001071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001097 : ∃ u v : ℕ, u + v + 1 = 1001097 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001090, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001098 : ∃ u v : ℕ, u + v + 1 = 1001098 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001090, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001099 : ∃ u v : ℕ, u + v + 1 = 1001099 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001090, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001100 : ∃ u v : ℕ, u + v + 1 = 1001100 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001090, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001101 : ∃ u v : ℕ, u + v + 1 = 1001101 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001102 : ∃ u v : ℕ, u + v + 1 = 1001102 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001103 : ∃ u v : ℕ, u + v + 1 = 1001103 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001104 : ∃ u v : ℕ, u + v + 1 = 1001104 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001105 : ∃ u v : ℕ, u + v + 1 = 1001105 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001106 : ∃ u v : ℕ, u + v + 1 = 1001106 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001107 : ∃ u v : ℕ, u + v + 1 = 1001107 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001108 : ∃ u v : ℕ, u + v + 1 = 1001108 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001109 : ∃ u v : ℕ, u + v + 1 = 1001109 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001108, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001110 : ∃ u v : ℕ, u + v + 1 = 1001110 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001108, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001111 : ∃ u v : ℕ, u + v + 1 = 1001111 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001108, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001112 : ∃ u v : ℕ, u + v + 1 = 1001112 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001108, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001113 : ∃ u v : ℕ, u + v + 1 = 1001113 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001108, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001114 : ∃ u v : ℕ, u + v + 1 = 1001114 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001115 : ∃ u v : ℕ, u + v + 1 = 1001115 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001116 : ∃ u v : ℕ, u + v + 1 = 1001116 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001117 : ∃ u v : ℕ, u + v + 1 = 1001117 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001118 : ∃ u v : ℕ, u + v + 1 = 1001118 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001119 : ∃ u v : ℕ, u + v + 1 = 1001119 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001120 : ∃ u v : ℕ, u + v + 1 = 1001120 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001121 : ∃ u v : ℕ, u + v + 1 = 1001121 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001120, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001122 : ∃ u v : ℕ, u + v + 1 = 1001122 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001123 : ∃ u v : ℕ, u + v + 1 = 1001123 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001124 : ∃ u v : ℕ, u + v + 1 = 1001124 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001125 : ∃ u v : ℕ, u + v + 1 = 1001125 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001126 : ∃ u v : ℕ, u + v + 1 = 1001126 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001127 : ∃ u v : ℕ, u + v + 1 = 1001127 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001128 : ∃ u v : ℕ, u + v + 1 = 1001128 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001129 : ∃ u v : ℕ, u + v + 1 = 1001129 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001130 : ∃ u v : ℕ, u + v + 1 = 1001130 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001131 : ∃ u v : ℕ, u + v + 1 = 1001131 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001132 : ∃ u v : ℕ, u + v + 1 = 1001132 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001133 : ∃ u v : ℕ, u + v + 1 = 1001133 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001134 : ∃ u v : ℕ, u + v + 1 = 1001134 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001135 : ∃ u v : ℕ, u + v + 1 = 1001135 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001136 : ∃ u v : ℕ, u + v + 1 = 1001136 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001137 : ∃ u v : ℕ, u + v + 1 = 1001137 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001138 : ∃ u v : ℕ, u + v + 1 = 1001138 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001139 : ∃ u v : ℕ, u + v + 1 = 1001139 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001140 : ∃ u v : ℕ, u + v + 1 = 1001140 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001141 : ∃ u v : ℕ, u + v + 1 = 1001141 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001142 : ∃ u v : ℕ, u + v + 1 = 1001142 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001143 : ∃ u v : ℕ, u + v + 1 = 1001143 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001144 : ∃ u v : ℕ, u + v + 1 = 1001144 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001145 : ∃ u v : ℕ, u + v + 1 = 1001145 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001146 : ∃ u v : ℕ, u + v + 1 = 1001146 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001147 : ∃ u v : ℕ, u + v + 1 = 1001147 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001148 : ∃ u v : ℕ, u + v + 1 = 1001148 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001149 : ∃ u v : ℕ, u + v + 1 = 1001149 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001150 : ∃ u v : ℕ, u + v + 1 = 1001150 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001151 : ∃ u v : ℕ, u + v + 1 = 1001151 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001152 : ∃ u v : ℕ, u + v + 1 = 1001152 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1001138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001153 : ∃ u v : ℕ, u + v + 1 = 1001153 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001154 : ∃ u v : ℕ, u + v + 1 = 1001154 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001155 : ∃ u v : ℕ, u + v + 1 = 1001155 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001156 : ∃ u v : ℕ, u + v + 1 = 1001156 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001155, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001157 : ∃ u v : ℕ, u + v + 1 = 1001157 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001155, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001158 : ∃ u v : ℕ, u + v + 1 = 1001158 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001159 : ∃ u v : ℕ, u + v + 1 = 1001159 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001160 : ∃ u v : ℕ, u + v + 1 = 1001160 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001161 : ∃ u v : ℕ, u + v + 1 = 1001161 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001162 : ∃ u v : ℕ, u + v + 1 = 1001162 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001163 : ∃ u v : ℕ, u + v + 1 = 1001163 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001155, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001164 : ∃ u v : ℕ, u + v + 1 = 1001164 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001165 : ∃ u v : ℕ, u + v + 1 = 1001165 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001166 : ∃ u v : ℕ, u + v + 1 = 1001166 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001167 : ∃ u v : ℕ, u + v + 1 = 1001167 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001168 : ∃ u v : ℕ, u + v + 1 = 1001168 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1001146, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001169 : ∃ u v : ℕ, u + v + 1 = 1001169 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001170 : ∃ u v : ℕ, u + v + 1 = 1001170 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1001155, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001171 : ∃ u v : ℕ, u + v + 1 = 1001171 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001172 : ∃ u v : ℕ, u + v + 1 = 1001172 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001173 : ∃ u v : ℕ, u + v + 1 = 1001173 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001174 : ∃ u v : ℕ, u + v + 1 = 1001174 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001175 : ∃ u v : ℕ, u + v + 1 = 1001175 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001176 : ∃ u v : ℕ, u + v + 1 = 1001176 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001177 : ∃ u v : ℕ, u + v + 1 = 1001177 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1001155, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001178 : ∃ u v : ℕ, u + v + 1 = 1001178 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001179 : ∃ u v : ℕ, u + v + 1 = 1001179 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1001171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001180 : ∃ u v : ℕ, u + v + 1 = 1001180 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1001171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001181 : ∃ u v : ℕ, u + v + 1 = 1001181 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1001171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001182 : ∃ u v : ℕ, u + v + 1 = 1001182 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨24, 1001157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001183 : ∃ u v : ℕ, u + v + 1 = 1001183 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1001171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001184 : ∃ u v : ℕ, u + v + 1 = 1001184 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001185 : ∃ u v : ℕ, u + v + 1 = 1001185 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001186 : ∃ u v : ℕ, u + v + 1 = 1001186 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001187 : ∃ u v : ℕ, u + v + 1 = 1001187 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001188 : ∃ u v : ℕ, u + v + 1 = 1001188 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001189 : ∃ u v : ℕ, u + v + 1 = 1001189 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1001171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001190 : ∃ u v : ℕ, u + v + 1 = 1001190 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1001183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001191 : ∃ u v : ℕ, u + v + 1 = 1001191 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001190, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001192 : ∃ u v : ℕ, u + v + 1 = 1001192 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001190, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001193 : ∃ u v : ℕ, u + v + 1 = 1001193 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001192, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001194 : ∃ u v : ℕ, u + v + 1 = 1001194 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001192, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001195 : ∃ u v : ℕ, u + v + 1 = 1001195 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001192, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001196 : ∃ u v : ℕ, u + v + 1 = 1001196 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1001192, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001197 : ∃ u v : ℕ, u + v + 1 = 1001197 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1001192, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001198 : ∃ u v : ℕ, u + v + 1 = 1001198 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1001197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001199 : ∃ u v : ℕ, u + v + 1 = 1001199 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1001197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001200 : ∃ u v : ℕ, u + v + 1 = 1001200 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1001197, by norm_num, by norm_num, by norm_num⟩

private theorem block_1001051_1001075 (k : ℕ) (hlo : 1001051 ≤ k) (hhi : k ≤ 1001075) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001051
  · exact exists_1001052
  · exact exists_1001053
  · exact exists_1001054
  · exact exists_1001055
  · exact exists_1001056
  · exact exists_1001057
  · exact exists_1001058
  · exact exists_1001059
  · exact exists_1001060
  · exact exists_1001061
  · exact exists_1001062
  · exact exists_1001063
  · exact exists_1001064
  · exact exists_1001065
  · exact exists_1001066
  · exact exists_1001067
  · exact exists_1001068
  · exact exists_1001069
  · exact exists_1001070
  · exact exists_1001071
  · exact exists_1001072
  · exact exists_1001073
  · exact exists_1001074
  · exact exists_1001075
private theorem block_1001076_1001100 (k : ℕ) (hlo : 1001076 ≤ k) (hhi : k ≤ 1001100) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001076
  · exact exists_1001077
  · exact exists_1001078
  · exact exists_1001079
  · exact exists_1001080
  · exact exists_1001081
  · exact exists_1001082
  · exact exists_1001083
  · exact exists_1001084
  · exact exists_1001085
  · exact exists_1001086
  · exact exists_1001087
  · exact exists_1001088
  · exact exists_1001089
  · exact exists_1001090
  · exact exists_1001091
  · exact exists_1001092
  · exact exists_1001093
  · exact exists_1001094
  · exact exists_1001095
  · exact exists_1001096
  · exact exists_1001097
  · exact exists_1001098
  · exact exists_1001099
  · exact exists_1001100
private theorem block_1001101_1001125 (k : ℕ) (hlo : 1001101 ≤ k) (hhi : k ≤ 1001125) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001101
  · exact exists_1001102
  · exact exists_1001103
  · exact exists_1001104
  · exact exists_1001105
  · exact exists_1001106
  · exact exists_1001107
  · exact exists_1001108
  · exact exists_1001109
  · exact exists_1001110
  · exact exists_1001111
  · exact exists_1001112
  · exact exists_1001113
  · exact exists_1001114
  · exact exists_1001115
  · exact exists_1001116
  · exact exists_1001117
  · exact exists_1001118
  · exact exists_1001119
  · exact exists_1001120
  · exact exists_1001121
  · exact exists_1001122
  · exact exists_1001123
  · exact exists_1001124
  · exact exists_1001125
private theorem block_1001126_1001150 (k : ℕ) (hlo : 1001126 ≤ k) (hhi : k ≤ 1001150) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001126
  · exact exists_1001127
  · exact exists_1001128
  · exact exists_1001129
  · exact exists_1001130
  · exact exists_1001131
  · exact exists_1001132
  · exact exists_1001133
  · exact exists_1001134
  · exact exists_1001135
  · exact exists_1001136
  · exact exists_1001137
  · exact exists_1001138
  · exact exists_1001139
  · exact exists_1001140
  · exact exists_1001141
  · exact exists_1001142
  · exact exists_1001143
  · exact exists_1001144
  · exact exists_1001145
  · exact exists_1001146
  · exact exists_1001147
  · exact exists_1001148
  · exact exists_1001149
  · exact exists_1001150
private theorem block_1001151_1001175 (k : ℕ) (hlo : 1001151 ≤ k) (hhi : k ≤ 1001175) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001151
  · exact exists_1001152
  · exact exists_1001153
  · exact exists_1001154
  · exact exists_1001155
  · exact exists_1001156
  · exact exists_1001157
  · exact exists_1001158
  · exact exists_1001159
  · exact exists_1001160
  · exact exists_1001161
  · exact exists_1001162
  · exact exists_1001163
  · exact exists_1001164
  · exact exists_1001165
  · exact exists_1001166
  · exact exists_1001167
  · exact exists_1001168
  · exact exists_1001169
  · exact exists_1001170
  · exact exists_1001171
  · exact exists_1001172
  · exact exists_1001173
  · exact exists_1001174
  · exact exists_1001175
private theorem block_1001176_1001200 (k : ℕ) (hlo : 1001176 ≤ k) (hhi : k ≤ 1001200) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1001176
  · exact exists_1001177
  · exact exists_1001178
  · exact exists_1001179
  · exact exists_1001180
  · exact exists_1001181
  · exact exists_1001182
  · exact exists_1001183
  · exact exists_1001184
  · exact exists_1001185
  · exact exists_1001186
  · exact exists_1001187
  · exact exists_1001188
  · exact exists_1001189
  · exact exists_1001190
  · exact exists_1001191
  · exact exists_1001192
  · exact exists_1001193
  · exact exists_1001194
  · exact exists_1001195
  · exact exists_1001196
  · exact exists_1001197
  · exact exists_1001198
  · exact exists_1001199
  · exact exists_1001200

private theorem of_range (k : ℕ) (hlo : 1001051 ≤ k) (hN : k ≤ 1001200) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  rcases Nat.lt_or_ge k 1001076 with h1001076 | h1001076
  · exact block_1001051_1001075 k hlo (Nat.lt_succ_iff.mp h1001076)
  rcases Nat.lt_or_ge k 1001101 with h1001101 | h1001101
  · exact block_1001076_1001100 k h1001076 (Nat.lt_succ_iff.mp h1001101)
  rcases Nat.lt_or_ge k 1001126 with h1001126 | h1001126
  · exact block_1001101_1001125 k h1001101 (Nat.lt_succ_iff.mp h1001126)
  rcases Nat.lt_or_ge k 1001151 with h1001151 | h1001151
  · exact block_1001126_1001150 k h1001126 (Nat.lt_succ_iff.mp h1001151)
  rcases Nat.lt_or_ge k 1001176 with h1001176 | h1001176
  · exact block_1001151_1001175 k h1001151 (Nat.lt_succ_iff.mp h1001176)
  exact block_1001176_1001200 k h1001176 hN

def H1 : Prop := ∀ k : ℕ, 1001050 < k → k ≤ 1001200 → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

def H2 : Prop := ∀ k : ℕ, 1001200 < k → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1001051 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1001200
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
