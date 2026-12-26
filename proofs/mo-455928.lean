import OMAStatements.S_mo_455928
import Mathlib

open OMA.S_mo_455928

private lemma regsum {α : Type*} [Fintype α] (f : α → ℕ) (r : ℕ) (h : ∀ i, f i = 0 ∨ f i = r) : ∑ i, f i = (Finset.univ.filter (fun i => 0 < f i)).card * r := by
  classical
  calc
    ∑ i, f i = ∑ i, (if 0 < f i then r else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      split <;> rcases h i with H | H <;> omega
    _ = _ := by rw [← Finset.sum_filter]; simp

private lemma balance {m k : ℕ} (s : Edges m k) : ∑ i, leftDeg s i = ∑ j, rightDeg s j := by
  classical
  simp only [leftDeg, rightDeg, Finset.card_filter]
  exact Finset.sum_comm

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hr
  constructor
  · simp [pow_two, mul_left_comm]
  · intro s hL hR
    have H := balance s
    rw [regsum _ r hL, regsum _ r hR] at H
    have E := Nat.eq_of_mul_eq_mul_right hr H
    have B := (Finset.univ : Finset (Fin m)).card_filter_le (fun i => 0 < leftDeg s i)
    simp only [Finset.card_univ, Fintype.card_fin] at B
    omega
