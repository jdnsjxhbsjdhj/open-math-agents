import OMAReductions.R_oeis_a109863_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a109863.R1.H1.R1.H2.R1 at B = 7; witness X = 7, palindromes 7 and 11. -/

namespace OMA.R_oeis_a109863_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a109863

def H1 : Prop := ∀ B : ℕ, 6 < B → B ≤ 7 → ∃ X ≥ B,
    let S := (Finset.Ico X (2 * X)).filter fun p =>
      (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ (tensComplement p).Prime ∧ p < p.minFac ^ 3
    X.sqrt.sqrt < S.card

def H2 : Prop := ∀ B : ℕ, 7 < B → ∃ X ≥ B,
    let S := (Finset.Ico X (2 * X)).filter fun p =>
      (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ (tensComplement p).Prime ∧ p < p.minFac ^ 3
    X.sqrt.sqrt < S.card

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨7, by omega, ?_⟩
  dsimp only
  have hsq6 : Nat.sqrt 7 = 2 := by
    have h1 : 2 ≤ Nat.sqrt 7 := Nat.le_sqrt.mpr (by norm_num)
    have h2 : Nat.sqrt 7 < 3 := Nat.sqrt_lt'.mpr (by norm_num)
    omega
  have hsq2 : Nat.sqrt 2 = 1 := by
    have h1 : 1 ≤ Nat.sqrt 2 := Nat.le_sqrt.mpr (by norm_num)
    have h2 : Nat.sqrt 2 < 2 := Nat.sqrt_lt'.mpr (by norm_num)
    omega
  rw [hsq6, hsq2]
  let T : Finset ℕ := {7, 11}
  have hcard : T.card = 2 := by decide
  have hsub : T ⊆ (Finset.Ico 7 (2 * 7)).filter (fun p =>
      (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ (tensComplement p).Prime ∧ p < p.minFac ^ 3) := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by norm_num, by norm_num⟩, by decide, ?_, ?_⟩
      · have htc : tensComplement 7 = 3 := by decide
        rw [htc]; norm_num
      · rw [(by norm_num : Nat.Prime 7).minFac_eq]; norm_num
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by norm_num, by norm_num⟩, by decide, ?_, ?_⟩
      · have htc : tensComplement 11 = 89 := by decide
        rw [htc]; norm_num
      · rw [(by norm_num : Nat.Prime 11).minFac_eq]; norm_num
  have := Finset.card_le_card hsub
  omega

theorem main : H1 → H2 → OMA.R_oeis_a109863_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 7
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a109863_R1_H1_R1_H2_R1_H2_R1
