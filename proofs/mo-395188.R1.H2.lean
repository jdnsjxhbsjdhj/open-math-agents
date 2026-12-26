import OMAReductions.R_mo_395188_R1
import Mathlib

namespace OMA.P_mo_395188_R1_H2

open OMA.S_mo_395188

private lemma evalAt_sum_sq {k m : ℕ} (Ps : Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (x : ℚ) (y : Fin k → ℚ) :
    evalAt (∑ i : Fin m, (Ps i) ^ 2) x y = ∑ i : Fin m, (evalAt (Ps i) x y) ^ 2 := by
  simp [evalAt]

end OMA.P_mo_395188_R1_H2

theorem OMA.solution : OMA.R_mo_395188_R1.H2 := by
  open OMA.S_mo_395188 OMA.P_mo_395188_R1_H2 in
  intro k m M Ps
  let P : MvPolynomial (Option (Fin k)) ℤ := ∑ i : Fin m, (Ps i) ^ 2
  have hiff : ∀ (x : ℚ) (y : Fin k → ℚ),
      evalAt P x y = 0 ↔ ∀ i : Fin m, evalAt (Ps i) x y = 0 := by
    intro x y
    rw [evalAt_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    simp
  refine ⟨P, hiff, ?_⟩
  let F : Set ℚ → Set ℚ := fun allowed =>
    {q | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = q) ∨
      ((M : ℚ) < q ∧ ∃ y : Fin k → ℚ, (∀ j, y j ∈ allowed) ∧
        ∀ i : Fin m, evalAt (Ps i) q y = 0)}
  have hstep : ∀ allowed : Set ℚ, restrictWitnesses P M allowed = F allowed := by
    intro allowed
    ext q
    simp only [restrictWitnesses, F, Set.mem_ofPred_eq, hiff]
  intro n
  change stages P M n = F^[n + 1] Set.univ
  induction n with
  | zero =>
    rw [stages, Function.iterate_one]
    exact hstep Set.univ
  | succ n ih =>
    rw [stages, hstep, ih, ← Function.iterate_succ_apply' F (n + 1) Set.univ]
