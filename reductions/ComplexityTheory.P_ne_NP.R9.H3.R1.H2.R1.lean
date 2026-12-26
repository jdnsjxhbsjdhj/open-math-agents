import OMAReductions.R_ComplexityTheory_P_ne_NP_R9_H3_R1

-- Credit: @Zauberio

/-!
# Polynomial Hierarchy Complementation Asymmetry: `(∃ k, Σₖᴾ ≠ Πₖᴾ) ⇒ PH ⊄ P`

`OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1` reduced `Σ₂ᴾ ⊄ P` to `PH ⊄ P`, where the levels
`Σₖᴾ` (`inSigma k`) of the polynomial hierarchy are defined inductively via `BitstringEncoding.delimit`.

This reduction shows that if `PH ⊆ P`, then every level `Σₖᴾ` coincides with `P` and is therefore
closed under complementation (`Σₖᴾ = Πₖᴾ`). Contrapositively, complementation asymmetry at *any*
level of the polynomial hierarchy (`∃ k L, inSigma k L ∧ ¬ inSigma k Lᶜ`, strictly weaker than
both `NP ≠ coNP` and non-collapse of `PH`) implies `PH ⊄ P` (`R9.H3.R1.H2`).

* `H1` (true, TM closure): `P` is closed under complementation (`coP = P`), and for every
  `L ∈ P` there exists a polynomial-time decider `M` satisfying `M (delimit x ++ w) = !L x`
  (undelimiting the first component and negating `L`).
* `H2` (open core): some level `Σₖᴾ` of the polynomial hierarchy is not closed under complement,
  i.e., `∃ k L, inSigma k L ∧ ¬ inSigma k Lᶜ`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1

open ComplexityTheory BitstringEncoding

/-- Polynomial-time closure under complementation and under projecting out the first delimited
component followed by negation. -/
def H1 : Prop :=
  (∀ L : DecisionProblem, IsPolyTime L → IsPolyTime Lᶜ) ∧
  (∀ L : DecisionProblem, IsPolyTime L →
    ∃ M : DecisionProblem, IsPolyTime M ∧
      ∀ x w : List Bool, M (delimit x ++ w) = !L x)

/-- Complementation asymmetry at some level of the polynomial hierarchy (`∃ k, Σₖᴾ ≠ Πₖᴾ`). -/
def H2 : Prop :=
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  ∃ (k : ℕ) (L : DecisionProblem), inSigma k L ∧ ¬ inSigma k Lᶜ

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1.H2 := by
  rintro ⟨hCompl, hPadNeg⟩ ⟨k, L, hLk, hNotCompl⟩
  by_contra hAllP
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  have hP_sub : ∀ (m : ℕ) (A : DecisionProblem), IsPolyTime A → inSigma m A := by
    intro m
    induction m with
    | zero =>
      intro A hA
      exact hA
    | succ m ih =>
      intro A hA
      obtain ⟨M, hMP, hMeq⟩ := hPadNeg A hA
      refine ⟨0, M, ih M hMP, fun x => ?_⟩
      constructor
      · intro hAx
        refine ⟨[], by simp, ?_⟩
        rw [hMeq, hAx]
        rfl
      · rintro ⟨w, _, hMw⟩
        rw [hMeq] at hMw
        cases hAx : A x <;> simp [hAx] at hMw ⊢
  have hLP : L ∈ P := by
    by_contra hLnotP
    exact hAllP ⟨k, L, hLk, hLnotP⟩
  exact hNotCompl (hP_sub k Lᶜ (hCompl L hLP))

end OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1
