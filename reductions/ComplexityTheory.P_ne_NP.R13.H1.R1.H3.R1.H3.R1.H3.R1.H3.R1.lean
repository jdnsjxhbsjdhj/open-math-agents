import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1

-- Reduction ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @aasper03
--
-- Reduces `∃ k ≥ 2, Σₖᴾ ⊊ Σₖ₊₁ᴾ` (`R13.H1.R1.H3.R1.H3.R1.H3.R1.H3`) to
-- `∃ k ≥ 2, Σₖᴾ ≠ Πₖᴾ` (some level `k ≥ 2` of the polynomial hierarchy is not closed
-- under complementation).
--
-- Proof of `main`:
--   Given `(k, L)` with `2 ≤ k`, `inSigma k L`, and `¬ inSigma k (fun x => !L x)`,
--   we prove `inSigma (k + 1) (fun x => !L x)` using witness bound `p = 0` and
--   verifier `M u := match undelimit u with | none => false | some (x, _) => L x`,
--   which lies in `inSigma k` by `H1`.

namespace OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1

open ComplexityTheory BitstringEncoding

/-- `inSigma k` is closed under extracting the first self-delimiting block `undelimit u`
(defaulting to `false` on malformed inputs). -/
def H1 : Prop :=
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  ∀ (k : ℕ) (L : DecisionProblem), inSigma k L →
    inSigma k (fun u : List Bool =>
      match undelimit u with
      | none => false
      | some (x, _) => L x)

/-- `∃ k ≥ 2, Σₖᴾ ≠ Πₖᴾ`: some level `k ≥ 2` of the polynomial hierarchy is not closed
under complementation. -/
def H2 : Prop :=
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  ∃ (k : ℕ) (L : DecisionProblem), 2 ≤ k ∧ inSigma k L ∧ ¬ inSigma k (fun x => !L x)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hLift hSep
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  obtain ⟨k, L, hk2, hLk, hNotCoLk⟩ := hSep
  refine ⟨k, fun x => !L x, hk2, ?_, hNotCoLk⟩
  refine ⟨0, fun u => match undelimit u with | none => false | some (x, _) => L x,
    hLift k L hLk, ?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨[], by simp, ?_⟩
    rw [List.append_nil]
    have hu := BitstringEncoding.undelimit_delimit x []
    rw [List.append_nil] at hu
    simp only [hu]
    cases hLx : L x <;> simp_all
  · rintro ⟨w, hw, hfalse⟩
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    subst hw0
    rw [List.append_nil] at hfalse
    have hu := BitstringEncoding.undelimit_delimit x []
    rw [List.append_nil] at hu
    simp only [hu] at hfalse
    simp [hfalse]

end OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
