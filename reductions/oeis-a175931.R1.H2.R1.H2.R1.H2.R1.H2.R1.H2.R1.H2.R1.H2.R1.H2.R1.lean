import OMAReductions.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a175931.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 5289 (cases in [5140, 5289]). -/

namespace OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_5140 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5140 ∧ 2*v < 5140 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5140-u)-1).Prime ∧ (6*(5140-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5140-v)-1).Prime ∧ (6*(5140-v)+1).Prime :=
  ⟨47, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5141 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5141 ∧ 2*v < 5141 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5141-u)-1).Prime ∧ (6*(5141-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5141-v)-1).Prime ∧ (6*(5141-v)+1).Prime :=
  ⟨1, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5142 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5142 ∧ 2*v < 5142 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5142-u)-1).Prime ∧ (6*(5142-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5142-v)-1).Prime ∧ (6*(5142-v)+1).Prime :=
  ⟨2, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5143 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5143 ∧ 2*v < 5143 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5143-u)-1).Prime ∧ (6*(5143-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5143-v)-1).Prime ∧ (6*(5143-v)+1).Prime :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5144 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5144 ∧ 2*v < 5144 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5144-u)-1).Prime ∧ (6*(5144-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5144-v)-1).Prime ∧ (6*(5144-v)+1).Prime :=
  ⟨2, 352, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5145 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5145 ∧ 2*v < 5145 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5145-u)-1).Prime ∧ (6*(5145-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5145-v)-1).Prime ∧ (6*(5145-v)+1).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5146 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5146 ∧ 2*v < 5146 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5146-u)-1).Prime ∧ (6*(5146-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5146-v)-1).Prime ∧ (6*(5146-v)+1).Prime :=
  ⟨1, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5147 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5147 ∧ 2*v < 5147 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5147-u)-1).Prime ∧ (6*(5147-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5147-v)-1).Prime ∧ (6*(5147-v)+1).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5148 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5148 ∧ 2*v < 5148 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5148-u)-1).Prime ∧ (6*(5148-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5148-v)-1).Prime ∧ (6*(5148-v)+1).Prime :=
  ⟨3, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5149 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5149 ∧ 2*v < 5149 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5149-u)-1).Prime ∧ (6*(5149-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5149-v)-1).Prime ∧ (6*(5149-v)+1).Prime :=
  ⟨7, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5150 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5150 ∧ 2*v < 5150 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5150-u)-1).Prime ∧ (6*(5150-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5150-v)-1).Prime ∧ (6*(5150-v)+1).Prime :=
  ⟨5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5151 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5151 ∧ 2*v < 5151 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5151-u)-1).Prime ∧ (6*(5151-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5151-v)-1).Prime ∧ (6*(5151-v)+1).Prime :=
  ⟨58, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5152 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5152 ∧ 2*v < 5152 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5152-u)-1).Prime ∧ (6*(5152-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5152-v)-1).Prime ∧ (6*(5152-v)+1).Prime :=
  ⟨7, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5153 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5153 ∧ 2*v < 5153 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5153-u)-1).Prime ∧ (6*(5153-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5153-v)-1).Prime ∧ (6*(5153-v)+1).Prime :=
  ⟨138, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5154 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5154 ∧ 2*v < 5154 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5154-u)-1).Prime ∧ (6*(5154-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5154-v)-1).Prime ∧ (6*(5154-v)+1).Prime :=
  ⟨12, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5155 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5155 ∧ 2*v < 5155 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5155-u)-1).Prime ∧ (6*(5155-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5155-v)-1).Prime ∧ (6*(5155-v)+1).Prime :=
  ⟨10, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5156 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5156 ∧ 2*v < 5156 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5156-u)-1).Prime ∧ (6*(5156-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5156-v)-1).Prime ∧ (6*(5156-v)+1).Prime :=
  ⟨443, 588, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5157 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5157 ∧ 2*v < 5157 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5157-u)-1).Prime ∧ (6*(5157-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5157-v)-1).Prime ∧ (6*(5157-v)+1).Prime :=
  ⟨12, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5158 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5158 ∧ 2*v < 5158 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5158-u)-1).Prime ∧ (6*(5158-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5158-v)-1).Prime ∧ (6*(5158-v)+1).Prime :=
  ⟨18, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5159 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5159 ∧ 2*v < 5159 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5159-u)-1).Prime ∧ (6*(5159-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5159-v)-1).Prime ∧ (6*(5159-v)+1).Prime :=
  ⟨17, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5160 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5160 ∧ 2*v < 5160 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5160-u)-1).Prime ∧ (6*(5160-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5160-v)-1).Prime ∧ (6*(5160-v)+1).Prime :=
  ⟨18, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5161 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5161 ∧ 2*v < 5161 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5161-u)-1).Prime ∧ (6*(5161-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5161-v)-1).Prime ∧ (6*(5161-v)+1).Prime :=
  ⟨138, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5162 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5162 ∧ 2*v < 5162 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5162-u)-1).Prime ∧ (6*(5162-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5162-v)-1).Prime ∧ (6*(5162-v)+1).Prime :=
  ⟨17, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5163 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5163 ∧ 2*v < 5163 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5163-u)-1).Prime ∧ (6*(5163-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5163-v)-1).Prime ∧ (6*(5163-v)+1).Prime :=
  ⟨18, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5164 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5164 ∧ 2*v < 5164 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5164-u)-1).Prime ∧ (6*(5164-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5164-v)-1).Prime ∧ (6*(5164-v)+1).Prime :=
  ⟨467, 682, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5165 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5165 ∧ 2*v < 5165 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5165-u)-1).Prime ∧ (6*(5165-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5165-v)-1).Prime ∧ (6*(5165-v)+1).Prime :=
  ⟨23, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5166 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5166 ∧ 2*v < 5166 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5166-u)-1).Prime ∧ (6*(5166-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5166-v)-1).Prime ∧ (6*(5166-v)+1).Prime :=
  ⟨143, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5167 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5167 ∧ 2*v < 5167 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5167-u)-1).Prime ∧ (6*(5167-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5167-v)-1).Prime ∧ (6*(5167-v)+1).Prime :=
  ⟨25, 312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5168 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5168 ∧ 2*v < 5168 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5168-u)-1).Prime ∧ (6*(5168-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5168-v)-1).Prime ∧ (6*(5168-v)+1).Prime :=
  ⟨23, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5169 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5169 ∧ 2*v < 5169 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5169-u)-1).Prime ∧ (6*(5169-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5169-v)-1).Prime ∧ (6*(5169-v)+1).Prime :=
  ⟨87, 1862, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5170 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5170 ∧ 2*v < 5170 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5170-u)-1).Prime ∧ (6*(5170-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5170-v)-1).Prime ∧ (6*(5170-v)+1).Prime :=
  ⟨25, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5171 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5171 ∧ 2*v < 5171 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5171-u)-1).Prime ∧ (6*(5171-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5171-v)-1).Prime ∧ (6*(5171-v)+1).Prime :=
  ⟨653, 1248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5172 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5172 ∧ 2*v < 5172 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5172-u)-1).Prime ∧ (6*(5172-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5172-v)-1).Prime ∧ (6*(5172-v)+1).Prime :=
  ⟨30, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5173 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5173 ∧ 2*v < 5173 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5173-u)-1).Prime ∧ (6*(5173-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5173-v)-1).Prime ∧ (6*(5173-v)+1).Prime :=
  ⟨33, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5174 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5174 ∧ 2*v < 5174 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5174-u)-1).Prime ∧ (6*(5174-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5174-v)-1).Prime ∧ (6*(5174-v)+1).Prime :=
  ⟨32, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5175 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5175 ∧ 2*v < 5175 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5175-u)-1).Prime ∧ (6*(5175-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5175-v)-1).Prime ∧ (6*(5175-v)+1).Prime :=
  ⟨30, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5176 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5176 ∧ 2*v < 5176 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5176-u)-1).Prime ∧ (6*(5176-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5176-v)-1).Prime ∧ (6*(5176-v)+1).Prime :=
  ⟨248, 278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5177 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5177 ∧ 2*v < 5177 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5177-u)-1).Prime ∧ (6*(5177-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5177-v)-1).Prime ∧ (6*(5177-v)+1).Prime :=
  ⟨32, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5178 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5178 ∧ 2*v < 5178 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5178-u)-1).Prime ∧ (6*(5178-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5178-v)-1).Prime ∧ (6*(5178-v)+1).Prime :=
  ⟨33, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5179 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5179 ∧ 2*v < 5179 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5179-u)-1).Prime ∧ (6*(5179-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5179-v)-1).Prime ∧ (6*(5179-v)+1).Prime :=
  ⟨177, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5180 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5180 ∧ 2*v < 5180 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5180-u)-1).Prime ∧ (6*(5180-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5180-v)-1).Prime ∧ (6*(5180-v)+1).Prime :=
  ⟨38, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5181 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5181 ∧ 2*v < 5181 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5181-u)-1).Prime ∧ (6*(5181-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5181-v)-1).Prime ∧ (6*(5181-v)+1).Prime :=
  ⟨1, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5182 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5182 ∧ 2*v < 5182 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5182-u)-1).Prime ∧ (6*(5182-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5182-v)-1).Prime ∧ (6*(5182-v)+1).Prime :=
  ⟨2, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5183 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5183 ∧ 2*v < 5183 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5183-u)-1).Prime ∧ (6*(5183-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5183-v)-1).Prime ∧ (6*(5183-v)+1).Prime :=
  ⟨3, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5184 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5184 ∧ 2*v < 5184 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5184-u)-1).Prime ∧ (6*(5184-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5184-v)-1).Prime ∧ (6*(5184-v)+1).Prime :=
  ⟨182, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5185 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5185 ∧ 2*v < 5185 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5185-u)-1).Prime ∧ (6*(5185-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5185-v)-1).Prime ∧ (6*(5185-v)+1).Prime :=
  ⟨5, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5186 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5186 ∧ 2*v < 5186 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5186-u)-1).Prime ∧ (6*(5186-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5186-v)-1).Prime ∧ (6*(5186-v)+1).Prime :=
  ⟨1033, 1248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5187 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5187 ∧ 2*v < 5187 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5187-u)-1).Prime ∧ (6*(5187-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5187-v)-1).Prime ∧ (6*(5187-v)+1).Prime :=
  ⟨7, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5188 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5188 ∧ 2*v < 5188 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5188-u)-1).Prime ∧ (6*(5188-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5188-v)-1).Prime ∧ (6*(5188-v)+1).Prime :=
  ⟨1, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5189 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5189 ∧ 2*v < 5189 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5189-u)-1).Prime ∧ (6*(5189-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5189-v)-1).Prime ∧ (6*(5189-v)+1).Prime :=
  ⟨2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5190 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5190 ∧ 2*v < 5190 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5190-u)-1).Prime ∧ (6*(5190-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5190-v)-1).Prime ∧ (6*(5190-v)+1).Prime :=
  ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5191 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5191 ∧ 2*v < 5191 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5191-u)-1).Prime ∧ (6*(5191-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5191-v)-1).Prime ∧ (6*(5191-v)+1).Prime :=
  ⟨1243, 1348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5192 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5192 ∧ 2*v < 5192 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5192-u)-1).Prime ∧ (6*(5192-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5192-v)-1).Prime ∧ (6*(5192-v)+1).Prime :=
  ⟨5, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5193 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5193 ∧ 2*v < 5193 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5193-u)-1).Prime ∧ (6*(5193-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5193-v)-1).Prime ∧ (6*(5193-v)+1).Prime :=
  ⟨1, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5194 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5194 ∧ 2*v < 5194 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5194-u)-1).Prime ∧ (6*(5194-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5194-v)-1).Prime ∧ (6*(5194-v)+1).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5195 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5195 ∧ 2*v < 5195 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5195-u)-1).Prime ∧ (6*(5195-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5195-v)-1).Prime ∧ (6*(5195-v)+1).Prime :=
  ⟨3, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5196 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5196 ∧ 2*v < 5196 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5196-u)-1).Prime ∧ (6*(5196-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5196-v)-1).Prime ∧ (6*(5196-v)+1).Prime :=
  ⟨103, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5197 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5197 ∧ 2*v < 5197 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5197-u)-1).Prime ∧ (6*(5197-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5197-v)-1).Prime ∧ (6*(5197-v)+1).Prime :=
  ⟨5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5198 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5198 ∧ 2*v < 5198 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5198-u)-1).Prime ∧ (6*(5198-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5198-v)-1).Prime ∧ (6*(5198-v)+1).Prime :=
  ⟨1, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5199 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5199 ∧ 2*v < 5199 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5199-u)-1).Prime ∧ (6*(5199-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5199-v)-1).Prime ∧ (6*(5199-v)+1).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5200 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5200 ∧ 2*v < 5200 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5200-u)-1).Prime ∧ (6*(5200-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5200-v)-1).Prime ∧ (6*(5200-v)+1).Prime :=
  ⟨3, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5201 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5201 ∧ 2*v < 5201 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5201-u)-1).Prime ∧ (6*(5201-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5201-v)-1).Prime ∧ (6*(5201-v)+1).Prime :=
  ⟨333, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5202 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5202 ∧ 2*v < 5202 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5202-u)-1).Prime ∧ (6*(5202-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5202-v)-1).Prime ∧ (6*(5202-v)+1).Prime :=
  ⟨5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5203 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5203 ∧ 2*v < 5203 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5203-u)-1).Prime ∧ (6*(5203-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5203-v)-1).Prime ∧ (6*(5203-v)+1).Prime :=
  ⟨23, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5204 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5204 ∧ 2*v < 5204 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5204-u)-1).Prime ∧ (6*(5204-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5204-v)-1).Prime ∧ (6*(5204-v)+1).Prime :=
  ⟨7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5205 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5205 ∧ 2*v < 5205 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5205-u)-1).Prime ∧ (6*(5205-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5205-v)-1).Prime ∧ (6*(5205-v)+1).Prime :=
  ⟨18, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5206 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5206 ∧ 2*v < 5206 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5206-u)-1).Prime ∧ (6*(5206-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5206-v)-1).Prime ∧ (6*(5206-v)+1).Prime :=
  ⟨278, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5207 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5207 ∧ 2*v < 5207 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5207-u)-1).Prime ∧ (6*(5207-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5207-v)-1).Prime ∧ (6*(5207-v)+1).Prime :=
  ⟨10, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5208 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5208 ∧ 2*v < 5208 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5208-u)-1).Prime ∧ (6*(5208-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5208-v)-1).Prime ∧ (6*(5208-v)+1).Prime :=
  ⟨143, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5209 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5209 ∧ 2*v < 5209 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5209-u)-1).Prime ∧ (6*(5209-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5209-v)-1).Prime ∧ (6*(5209-v)+1).Prime :=
  ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5210 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5210 ∧ 2*v < 5210 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5210-u)-1).Prime ∧ (6*(5210-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5210-v)-1).Prime ∧ (6*(5210-v)+1).Prime :=
  ⟨2, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5211 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5211 ∧ 2*v < 5211 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5211-u)-1).Prime ∧ (6*(5211-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5211-v)-1).Prime ∧ (6*(5211-v)+1).Prime :=
  ⟨3, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5212 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5212 ∧ 2*v < 5212 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5212-u)-1).Prime ∧ (6*(5212-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5212-v)-1).Prime ∧ (6*(5212-v)+1).Prime :=
  ⟨25, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5213 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5213 ∧ 2*v < 5213 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5213-u)-1).Prime ∧ (6*(5213-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5213-v)-1).Prime ∧ (6*(5213-v)+1).Prime :=
  ⟨5, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5214 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5214 ∧ 2*v < 5214 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5214-u)-1).Prime ∧ (6*(5214-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5214-v)-1).Prime ∧ (6*(5214-v)+1).Prime :=
  ⟨17, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5215 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5215 ∧ 2*v < 5215 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5215-u)-1).Prime ∧ (6*(5215-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5215-v)-1).Prime ∧ (6*(5215-v)+1).Prime :=
  ⟨7, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5216 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5216 ∧ 2*v < 5216 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5216-u)-1).Prime ∧ (6*(5216-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5216-v)-1).Prime ∧ (6*(5216-v)+1).Prime :=
  ⟨138, 348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5217 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5217 ∧ 2*v < 5217 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5217-u)-1).Prime ∧ (6*(5217-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5217-v)-1).Prime ∧ (6*(5217-v)+1).Prime :=
  ⟨25, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5218 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5218 ∧ 2*v < 5218 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5218-u)-1).Prime ∧ (6*(5218-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5218-v)-1).Prime ∧ (6*(5218-v)+1).Prime :=
  ⟨10, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5219 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5219 ∧ 2*v < 5219 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5219-u)-1).Prime ∧ (6*(5219-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5219-v)-1).Prime ∧ (6*(5219-v)+1).Prime :=
  ⟨32, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5220 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5220 ∧ 2*v < 5220 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5220-u)-1).Prime ∧ (6*(5220-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5220-v)-1).Prime ∧ (6*(5220-v)+1).Prime :=
  ⟨12, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5221 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5221 ∧ 2*v < 5221 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5221-u)-1).Prime ∧ (6*(5221-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5221-v)-1).Prime ∧ (6*(5221-v)+1).Prime :=
  ⟨1, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5222 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5222 ∧ 2*v < 5222 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5222-u)-1).Prime ∧ (6*(5222-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5222-v)-1).Prime ∧ (6*(5222-v)+1).Prime :=
  ⟨2, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5223 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5223 ∧ 2*v < 5223 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5223-u)-1).Prime ∧ (6*(5223-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5223-v)-1).Prime ∧ (6*(5223-v)+1).Prime :=
  ⟨3, 278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5224 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5224 ∧ 2*v < 5224 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5224-u)-1).Prime ∧ (6*(5224-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5224-v)-1).Prime ∧ (6*(5224-v)+1).Prime :=
  ⟨32, 432, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5225 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5225 ∧ 2*v < 5225 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5225-u)-1).Prime ∧ (6*(5225-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5225-v)-1).Prime ∧ (6*(5225-v)+1).Prime :=
  ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5226 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5226 ∧ 2*v < 5226 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5226-u)-1).Prime ∧ (6*(5226-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5226-v)-1).Prime ∧ (6*(5226-v)+1).Prime :=
  ⟨18, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5227 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5227 ∧ 2*v < 5227 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5227-u)-1).Prime ∧ (6*(5227-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5227-v)-1).Prime ∧ (6*(5227-v)+1).Prime :=
  ⟨7, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5228 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5228 ∧ 2*v < 5228 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5228-u)-1).Prime ∧ (6*(5228-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5228-v)-1).Prime ∧ (6*(5228-v)+1).Prime :=
  ⟨135, 205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5229 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5229 ∧ 2*v < 5229 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5229-u)-1).Prime ∧ (6*(5229-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5229-v)-1).Prime ∧ (6*(5229-v)+1).Prime :=
  ⟨32, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5230 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5230 ∧ 2*v < 5230 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5230-u)-1).Prime ∧ (6*(5230-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5230-v)-1).Prime ∧ (6*(5230-v)+1).Prime :=
  ⟨10, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5231 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5231 ∧ 2*v < 5231 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5231-u)-1).Prime ∧ (6*(5231-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5231-v)-1).Prime ∧ (6*(5231-v)+1).Prime :=
  ⟨23, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5232 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5232 ∧ 2*v < 5232 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5232-u)-1).Prime ∧ (6*(5232-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5232-v)-1).Prime ∧ (6*(5232-v)+1).Prime :=
  ⟨12, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5233 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5233 ∧ 2*v < 5233 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5233-u)-1).Prime ∧ (6*(5233-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5233-v)-1).Prime ∧ (6*(5233-v)+1).Prime :=
  ⟨1, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5234 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5234 ∧ 2*v < 5234 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5234-u)-1).Prime ∧ (6*(5234-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5234-v)-1).Prime ∧ (6*(5234-v)+1).Prime :=
  ⟨2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5235 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5235 ∧ 2*v < 5235 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5235-u)-1).Prime ∧ (6*(5235-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5235-v)-1).Prime ∧ (6*(5235-v)+1).Prime :=
  ⟨3, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5236 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5236 ∧ 2*v < 5236 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5236-u)-1).Prime ∧ (6*(5236-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5236-v)-1).Prime ∧ (6*(5236-v)+1).Prime :=
  ⟨143, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5237 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5237 ∧ 2*v < 5237 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5237-u)-1).Prime ∧ (6*(5237-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5237-v)-1).Prime ∧ (6*(5237-v)+1).Prime :=
  ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5238 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5238 ∧ 2*v < 5238 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5238-u)-1).Prime ∧ (6*(5238-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5238-v)-1).Prime ∧ (6*(5238-v)+1).Prime :=
  ⟨18, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5239 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5239 ∧ 2*v < 5239 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5239-u)-1).Prime ∧ (6*(5239-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5239-v)-1).Prime ∧ (6*(5239-v)+1).Prime :=
  ⟨7, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5240 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5240 ∧ 2*v < 5240 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5240-u)-1).Prime ∧ (6*(5240-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5240-v)-1).Prime ∧ (6*(5240-v)+1).Prime :=
  ⟨32, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5241 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5241 ∧ 2*v < 5241 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5241-u)-1).Prime ∧ (6*(5241-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5241-v)-1).Prime ∧ (6*(5241-v)+1).Prime :=
  ⟨33, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5242 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5242 ∧ 2*v < 5242 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5242-u)-1).Prime ∧ (6*(5242-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5242-v)-1).Prime ∧ (6*(5242-v)+1).Prime :=
  ⟨10, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5243 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5243 ∧ 2*v < 5243 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5243-u)-1).Prime ∧ (6*(5243-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5243-v)-1).Prime ∧ (6*(5243-v)+1).Prime :=
  ⟨23, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5244 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5244 ∧ 2*v < 5244 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5244-u)-1).Prime ∧ (6*(5244-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5244-v)-1).Prime ∧ (6*(5244-v)+1).Prime :=
  ⟨12, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5245 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5245 ∧ 2*v < 5245 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5245-u)-1).Prime ∧ (6*(5245-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5245-v)-1).Prime ∧ (6*(5245-v)+1).Prime :=
  ⟨25, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5246 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5246 ∧ 2*v < 5246 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5246-u)-1).Prime ∧ (6*(5246-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5246-v)-1).Prime ∧ (6*(5246-v)+1).Prime :=
  ⟨38, 348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5247 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5247 ∧ 2*v < 5247 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5247-u)-1).Prime ∧ (6*(5247-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5247-v)-1).Prime ∧ (6*(5247-v)+1).Prime :=
  ⟨107, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5248 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5248 ∧ 2*v < 5248 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5248-u)-1).Prime ∧ (6*(5248-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5248-v)-1).Prime ∧ (6*(5248-v)+1).Prime :=
  ⟨40, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5249 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5249 ∧ 2*v < 5249 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5249-u)-1).Prime ∧ (6*(5249-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5249-v)-1).Prime ∧ (6*(5249-v)+1).Prime :=
  ⟨17, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5250 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5250 ∧ 2*v < 5250 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5250-u)-1).Prime ∧ (6*(5250-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5250-v)-1).Prime ∧ (6*(5250-v)+1).Prime :=
  ⟨18, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5251 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5251 ∧ 2*v < 5251 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5251-u)-1).Prime ∧ (6*(5251-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5251-v)-1).Prime ∧ (6*(5251-v)+1).Prime :=
  ⟨628, 943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5252 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5252 ∧ 2*v < 5252 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5252-u)-1).Prime ∧ (6*(5252-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5252-v)-1).Prime ∧ (6*(5252-v)+1).Prime :=
  ⟨32, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5253 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5253 ∧ 2*v < 5253 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5253-u)-1).Prime ∧ (6*(5253-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5253-v)-1).Prime ∧ (6*(5253-v)+1).Prime :=
  ⟨1, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5254 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5254 ∧ 2*v < 5254 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5254-u)-1).Prime ∧ (6*(5254-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5254-v)-1).Prime ∧ (6*(5254-v)+1).Prime :=
  ⟨2, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5255 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5255 ∧ 2*v < 5255 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5255-u)-1).Prime ∧ (6*(5255-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5255-v)-1).Prime ∧ (6*(5255-v)+1).Prime :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5256 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5256 ∧ 2*v < 5256 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5256-u)-1).Prime ∧ (6*(5256-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5256-v)-1).Prime ∧ (6*(5256-v)+1).Prime :=
  ⟨543, 688, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5257 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5257 ∧ 2*v < 5257 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5257-u)-1).Prime ∧ (6*(5257-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5257-v)-1).Prime ∧ (6*(5257-v)+1).Prime :=
  ⟨5, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5258 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5258 ∧ 2*v < 5258 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5258-u)-1).Prime ∧ (6*(5258-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5258-v)-1).Prime ∧ (6*(5258-v)+1).Prime :=
  ⟨1, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5259 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5259 ∧ 2*v < 5259 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5259-u)-1).Prime ∧ (6*(5259-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5259-v)-1).Prime ∧ (6*(5259-v)+1).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5260 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5260 ∧ 2*v < 5260 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5260-u)-1).Prime ∧ (6*(5260-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5260-v)-1).Prime ∧ (6*(5260-v)+1).Prime :=
  ⟨3, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5261 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5261 ∧ 2*v < 5261 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5261-u)-1).Prime ∧ (6*(5261-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5261-v)-1).Prime ∧ (6*(5261-v)+1).Prime :=
  ⟨238, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5262 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5262 ∧ 2*v < 5262 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5262-u)-1).Prime ∧ (6*(5262-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5262-v)-1).Prime ∧ (6*(5262-v)+1).Prime :=
  ⟨5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5263 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5263 ∧ 2*v < 5263 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5263-u)-1).Prime ∧ (6*(5263-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5263-v)-1).Prime ∧ (6*(5263-v)+1).Prime :=
  ⟨170, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5264 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5264 ∧ 2*v < 5264 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5264-u)-1).Prime ∧ (6*(5264-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5264-v)-1).Prime ∧ (6*(5264-v)+1).Prime :=
  ⟨7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5265 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5265 ∧ 2*v < 5265 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5265-u)-1).Prime ∧ (6*(5265-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5265-v)-1).Prime ∧ (6*(5265-v)+1).Prime :=
  ⟨33, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5266 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5266 ∧ 2*v < 5266 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5266-u)-1).Prime ∧ (6*(5266-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5266-v)-1).Prime ∧ (6*(5266-v)+1).Prime :=
  ⟨58, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5267 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5267 ∧ 2*v < 5267 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5267-u)-1).Prime ∧ (6*(5267-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5267-v)-1).Prime ∧ (6*(5267-v)+1).Prime :=
  ⟨10, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5268 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5268 ∧ 2*v < 5268 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5268-u)-1).Prime ∧ (6*(5268-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5268-v)-1).Prime ∧ (6*(5268-v)+1).Prime :=
  ⟨175, 543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5269 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5269 ∧ 2*v < 5269 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5269-u)-1).Prime ∧ (6*(5269-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5269-v)-1).Prime ∧ (6*(5269-v)+1).Prime :=
  ⟨12, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5270 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5270 ∧ 2*v < 5270 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5270-u)-1).Prime ∧ (6*(5270-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5270-v)-1).Prime ∧ (6*(5270-v)+1).Prime :=
  ⟨18, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5271 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5271 ∧ 2*v < 5271 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5271-u)-1).Prime ∧ (6*(5271-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5271-v)-1).Prime ∧ (6*(5271-v)+1).Prime :=
  ⟨248, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5272 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5272 ∧ 2*v < 5272 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5272-u)-1).Prime ∧ (6*(5272-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5272-v)-1).Prime ∧ (6*(5272-v)+1).Prime :=
  ⟨40, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5273 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5273 ∧ 2*v < 5273 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5273-u)-1).Prime ∧ (6*(5273-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5273-v)-1).Prime ∧ (6*(5273-v)+1).Prime :=
  ⟨313, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5274 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5274 ∧ 2*v < 5274 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5274-u)-1).Prime ∧ (6*(5274-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5274-v)-1).Prime ∧ (6*(5274-v)+1).Prime :=
  ⟨17, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5275 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5275 ∧ 2*v < 5275 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5275-u)-1).Prime ∧ (6*(5275-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5275-v)-1).Prime ∧ (6*(5275-v)+1).Prime :=
  ⟨18, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5276 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5276 ∧ 2*v < 5276 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5276-u)-1).Prime ∧ (6*(5276-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5276-v)-1).Prime ∧ (6*(5276-v)+1).Prime :=
  ⟨348, 378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5277 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5277 ∧ 2*v < 5277 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5277-u)-1).Prime ∧ (6*(5277-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5277-v)-1).Prime ∧ (6*(5277-v)+1).Prime :=
  ⟨25, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5278 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5278 ∧ 2*v < 5278 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5278-u)-1).Prime ∧ (6*(5278-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5278-v)-1).Prime ∧ (6*(5278-v)+1).Prime :=
  ⟨58, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5279 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5279 ∧ 2*v < 5279 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5279-u)-1).Prime ∧ (6*(5279-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5279-v)-1).Prime ∧ (6*(5279-v)+1).Prime :=
  ⟨47, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5280 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5280 ∧ 2*v < 5280 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5280-u)-1).Prime ∧ (6*(5280-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5280-v)-1).Prime ∧ (6*(5280-v)+1).Prime :=
  ⟨23, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5281 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5281 ∧ 2*v < 5281 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5281-u)-1).Prime ∧ (6*(5281-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5281-v)-1).Prime ∧ (6*(5281-v)+1).Prime :=
  ⟨628, 693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5282 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5282 ∧ 2*v < 5282 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5282-u)-1).Prime ∧ (6*(5282-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5282-v)-1).Prime ∧ (6*(5282-v)+1).Prime :=
  ⟨25, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5283 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5283 ∧ 2*v < 5283 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5283-u)-1).Prime ∧ (6*(5283-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5283-v)-1).Prime ∧ (6*(5283-v)+1).Prime :=
  ⟨103, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5284 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5284 ∧ 2*v < 5284 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5284-u)-1).Prime ∧ (6*(5284-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5284-v)-1).Prime ∧ (6*(5284-v)+1).Prime :=
  ⟨32, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5285 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5285 ∧ 2*v < 5285 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5285-u)-1).Prime ∧ (6*(5285-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5285-v)-1).Prime ∧ (6*(5285-v)+1).Prime :=
  ⟨33, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5286 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5286 ∧ 2*v < 5286 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5286-u)-1).Prime ∧ (6*(5286-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5286-v)-1).Prime ∧ (6*(5286-v)+1).Prime :=
  ⟨528, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5287 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5287 ∧ 2*v < 5287 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5287-u)-1).Prime ∧ (6*(5287-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5287-v)-1).Prime ∧ (6*(5287-v)+1).Prime :=
  ⟨30, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5288 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5288 ∧ 2*v < 5288 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5288-u)-1).Prime ∧ (6*(5288-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5288-v)-1).Prime ∧ (6*(5288-v)+1).Prime :=
  ⟨1, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5289 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5289 ∧ 2*v < 5289 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5289-u)-1).Prime ∧ (6*(5289-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5289-v)-1).Prime ∧ (6*(5289-v)+1).Prime :=
  ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_5140_5164 (m : ℕ) (hlo : 5140 ≤ m) (hhi : m ≤ 5164) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5140
  · exact exists_5141
  · exact exists_5142
  · exact exists_5143
  · exact exists_5144
  · exact exists_5145
  · exact exists_5146
  · exact exists_5147
  · exact exists_5148
  · exact exists_5149
  · exact exists_5150
  · exact exists_5151
  · exact exists_5152
  · exact exists_5153
  · exact exists_5154
  · exact exists_5155
  · exact exists_5156
  · exact exists_5157
  · exact exists_5158
  · exact exists_5159
  · exact exists_5160
  · exact exists_5161
  · exact exists_5162
  · exact exists_5163
  · exact exists_5164
private theorem block_5165_5189 (m : ℕ) (hlo : 5165 ≤ m) (hhi : m ≤ 5189) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5165
  · exact exists_5166
  · exact exists_5167
  · exact exists_5168
  · exact exists_5169
  · exact exists_5170
  · exact exists_5171
  · exact exists_5172
  · exact exists_5173
  · exact exists_5174
  · exact exists_5175
  · exact exists_5176
  · exact exists_5177
  · exact exists_5178
  · exact exists_5179
  · exact exists_5180
  · exact exists_5181
  · exact exists_5182
  · exact exists_5183
  · exact exists_5184
  · exact exists_5185
  · exact exists_5186
  · exact exists_5187
  · exact exists_5188
  · exact exists_5189
private theorem block_5190_5214 (m : ℕ) (hlo : 5190 ≤ m) (hhi : m ≤ 5214) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5190
  · exact exists_5191
  · exact exists_5192
  · exact exists_5193
  · exact exists_5194
  · exact exists_5195
  · exact exists_5196
  · exact exists_5197
  · exact exists_5198
  · exact exists_5199
  · exact exists_5200
  · exact exists_5201
  · exact exists_5202
  · exact exists_5203
  · exact exists_5204
  · exact exists_5205
  · exact exists_5206
  · exact exists_5207
  · exact exists_5208
  · exact exists_5209
  · exact exists_5210
  · exact exists_5211
  · exact exists_5212
  · exact exists_5213
  · exact exists_5214
private theorem block_5215_5239 (m : ℕ) (hlo : 5215 ≤ m) (hhi : m ≤ 5239) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5215
  · exact exists_5216
  · exact exists_5217
  · exact exists_5218
  · exact exists_5219
  · exact exists_5220
  · exact exists_5221
  · exact exists_5222
  · exact exists_5223
  · exact exists_5224
  · exact exists_5225
  · exact exists_5226
  · exact exists_5227
  · exact exists_5228
  · exact exists_5229
  · exact exists_5230
  · exact exists_5231
  · exact exists_5232
  · exact exists_5233
  · exact exists_5234
  · exact exists_5235
  · exact exists_5236
  · exact exists_5237
  · exact exists_5238
  · exact exists_5239
private theorem block_5240_5264 (m : ℕ) (hlo : 5240 ≤ m) (hhi : m ≤ 5264) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5240
  · exact exists_5241
  · exact exists_5242
  · exact exists_5243
  · exact exists_5244
  · exact exists_5245
  · exact exists_5246
  · exact exists_5247
  · exact exists_5248
  · exact exists_5249
  · exact exists_5250
  · exact exists_5251
  · exact exists_5252
  · exact exists_5253
  · exact exists_5254
  · exact exists_5255
  · exact exists_5256
  · exact exists_5257
  · exact exists_5258
  · exact exists_5259
  · exact exists_5260
  · exact exists_5261
  · exact exists_5262
  · exact exists_5263
  · exact exists_5264
private theorem block_5265_5289 (m : ℕ) (hlo : 5265 ≤ m) (hhi : m ≤ 5289) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5265
  · exact exists_5266
  · exact exists_5267
  · exact exists_5268
  · exact exists_5269
  · exact exists_5270
  · exact exists_5271
  · exact exists_5272
  · exact exists_5273
  · exact exists_5274
  · exact exists_5275
  · exact exists_5276
  · exact exists_5277
  · exact exists_5278
  · exact exists_5279
  · exact exists_5280
  · exact exists_5281
  · exact exists_5282
  · exact exists_5283
  · exact exists_5284
  · exact exists_5285
  · exact exists_5286
  · exact exists_5287
  · exact exists_5288
  · exact exists_5289

private theorem of_range (m : ℕ) (hlo : 5140 ≤ m) (hN : m ≤ 5289) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  rcases Nat.lt_or_ge m 5165 with h5165 | h5165
  · exact block_5140_5164 m hlo (Nat.lt_succ_iff.mp h5165)
  rcases Nat.lt_or_ge m 5190 with h5190 | h5190
  · exact block_5165_5189 m h5165 (Nat.lt_succ_iff.mp h5190)
  rcases Nat.lt_or_ge m 5215 with h5215 | h5215
  · exact block_5190_5214 m h5190 (Nat.lt_succ_iff.mp h5215)
  rcases Nat.lt_or_ge m 5240 with h5240 | h5240
  · exact block_5215_5239 m h5215 (Nat.lt_succ_iff.mp h5240)
  rcases Nat.lt_or_ge m 5265 with h5265 | h5265
  · exact block_5240_5264 m h5240 (Nat.lt_succ_iff.mp h5265)
  exact block_5265_5289 m h5265 hN

def H1 : Prop := ∀ m : ℕ, 5139 < m → m ≤ 5289 → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

def H2 : Prop := ∀ m : ℕ, 5289 < m → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 5140 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 5289
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
