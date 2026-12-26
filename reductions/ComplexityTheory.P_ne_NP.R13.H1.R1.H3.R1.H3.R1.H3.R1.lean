import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1

-- Reduction ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1
-- Credit: @aasper03
--
-- Reduces `PH ⊄ Σ₂ᴾ` (`R13.H1.R1.H3.R1.H3.R1.H3`) to the statement that the polynomial
-- hierarchy does not collapse at any level `k ≥ 2`:
--   `∃ k ≥ 2, ∃ L, inSigma (k + 1) L ∧ ¬ inSigma k L`.
--
-- Proof of `main`:
--   Assume for contradiction that `∀ k L, inSigma k L → inSigma2 L`.
--   By `H2` (unpacking `undelimit` before a polynomial-time pair predicate `S`), we have
--   `inSigma2 L → inSigma 2 L`.
--   By `H1` (unpacking `undelimit` before a polynomial-time decider `L`) and induction on `k`,
--   we have `inSigma k L → inSigma (k + 1) L`, hence `inSigma 2 L → inSigma k L` for all `2 ≤ k`.
--   Given `(k, L)` from `H3` with `2 ≤ k`, `inSigma (k + 1) L`, and `¬ inSigma k L`,
--   we get `inSigma (k + 1) L → inSigma2 L → inSigma 2 L → inSigma k L`, contradiction.

namespace OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1

open ComplexityTheory BitstringEncoding

private lemma isPolyTime_not {L : DecisionProblem} (hL : IsPolyTime L) :
    IsPolyTime (fun x : List Bool => !L x) := by
  rcases hL with ⟨c⟩
  let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  refine ⟨{
    tm := c.tm
    inputAlphabet := c.inputAlphabet
    outputAlphabet := c.outputAlphabet.trans eNot
    time := c.time
    outputsFun := fun x => by
      have h := c.outputsFun x
      have hout :
          List.map (c.outputAlphabet.trans eNot).invFun
            ((BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode (!L x)) =
          List.map c.outputAlphabet.invFun
            ((BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode (L x)) := by
        change [(c.outputAlphabet.trans eNot).invFun (!L x)] = [c.outputAlphabet.invFun (L x)]
        simp [eNot]
      rw [hout]
      exact h }⟩

/-- Parsing `undelimit` from a bitstring and running a polynomial-time decider `L` (defaulting
to `false` on malformed inputs) preserves `IsPolyTime`. -/
def H1 : Prop :=
  ∀ L : DecisionProblem, IsPolyTime L →
    IsPolyTime (fun u : List Bool =>
      match undelimit u with
      | none => false
      | some (x, _) => L x)

/-- Parsing `undelimit` from a bitstring and running a polynomial-time pair predicate `S`
(defaulting to `true` on malformed inputs) preserves `IsPolyTime`. -/
def H2 : Prop :=
  ∀ S : List Bool × List Bool → Bool, IsPolyTime S →
    IsPolyTime (fun u : List Bool =>
      match undelimit u with
      | none => true
      | some (z, y) => S (z, y))

/-- The polynomial hierarchy does not collapse to any finite level `k ≥ 2`: some level `k ≥ 2`
is strictly contained in level `k + 1`. -/
def H3 : Prop :=
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  ∃ (k : ℕ) (L : DecisionProblem), 2 ≤ k ∧ inSigma (k + 1) L ∧ ¬ inSigma k L

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1.H3 := by
  intro hLift1 hLift2 hStrict
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  have hStep : ∀ k : ℕ, ∀ L : DecisionProblem, inSigma k L → inSigma (k + 1) L := by
    intro k
    induction k with
    | zero =>
      intro L hL
      refine ⟨0, fun u => !(match undelimit u with | none => false | some (x, _) => L x),
        isPolyTime_not (hLift1 L hL), ?_⟩
      intro x
      constructor
      · intro hx
        refine ⟨[], by simp, ?_⟩
        rw [List.append_nil]
        have := BitstringEncoding.undelimit_delimit x []
        rw [List.append_nil] at this
        simp [this, hx]
      · rintro ⟨w, hw, hfalse⟩
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
        subst hw0
        rw [List.append_nil] at hfalse
        have := BitstringEncoding.undelimit_delimit x []
        rw [List.append_nil] at this
        simpa [this] using hfalse
    | succ k ih =>
      rintro L ⟨p, M, hM, hL⟩
      exact ⟨p, M, ih M hM, hL⟩
  have hMono : ∀ {j k : ℕ}, j ≤ k → ∀ L : DecisionProblem, inSigma j L → inSigma k L := by
    intro j k hjk L hL
    induction hjk with
    | refl => exact hL
    | step _ ih => exact hStep _ L ih
  by_contra hAllInS2
  obtain ⟨k, L, hk2, hLk1, hNotLk⟩ := hStrict
  have hEx : ∃ (q : Polynomial ℕ) (S : List Bool × List Bool → Bool), IsPolyTime S ∧
      ∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ q.eval x.length ∧
          ∀ y : List Bool, y.length ≤ q.eval (delimit x ++ w).length →
            S (delimit x ++ w, y) = true := by
    by_contra hNot
    exact hAllInS2 ⟨k + 1, L, hLk1, by simpa using hNot⟩
  obtain ⟨q, S, hS, hLS⟩ := hEx
  let M0 : DecisionProblem := fun u =>
    match undelimit u with
    | none => true
    | some (z, y) => S (z, y)
  have hM0P : M0 ∈ P := hLift2 S hS
  let M1 : DecisionProblem := fun z =>
    @decide (∃ y : List Bool, y.length ≤ q.eval z.length ∧ M0 (delimit z ++ y) = false)
      (Classical.propDecidable _)
  have hM1S1 : inSigma 1 M1 := by
    refine ⟨q, M0, hM0P, fun z => ?_⟩
    simp [M1]
  have hLS2 : inSigma 2 L := by
    refine ⟨q, M1, hM1S1, fun x => ?_⟩
    rw [hLS x]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    simp only [M1, M0, BitstringEncoding.undelimit_delimit, decide_eq_false_iff_not, not_exists, not_and]
    refine forall_congr' fun y => imp_congr_right fun _ => ?_
    cases S (delimit x ++ w, y) <;> simp
  exact hNotLk (hMono hk2 L hLS2)

end OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1
