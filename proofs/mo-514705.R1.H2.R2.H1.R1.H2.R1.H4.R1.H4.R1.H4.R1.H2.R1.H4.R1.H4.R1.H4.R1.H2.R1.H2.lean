import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1

-- Step mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2: hypothesis H2 of reduction mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1
-- Credit: @huurou
-- H2 := ∀ m b : ℕ, 300 < m → m = 10 ∧ b = 1062 →   ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (M : Finset (Fin n)),     (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → M ∈ F → M.card = m →     (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →     (∀ U : Finset (Fin n), U.card = 7 → (F.filter (fun A => A ⊆ U ∧ A.card = 3)).card ≤ 3) →     (∀ U : Finset (Fin n), U.card = 5 → (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 4) →     (∀ U : Finset (Fin n), U.card = 6 → (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 6) →     (∀ U : Finset (Fin n), U.card = 7 → (F.filter (fun A => A ⊆ U ∧ A.card = 5)).card ≤ 16) →     F.card < 2 * (F.filter (· ⊆ M)).card → b ≤ F.card →     ∃ k, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro m b hm hmb
  have hmEq := hmb.1
  omega
