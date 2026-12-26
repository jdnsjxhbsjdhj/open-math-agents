import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1

-- Credit: @Zauberio

/-!
# Stockmeyer Collapse (1976): `PH ⊄ Σ₂ᴾ` implies `Π₂ᴾ ⊄ Σ₂ᴾ`

Combined with the Karp–Lipton theorem (`OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1`), this
reduction completes the full textbook Karp–Lipton statement: if `NP ⊆ P/poly`, then the entire
polynomial hierarchy collapses to its second level (`PH = Σ₂ᴾ`). Contrapositively, separating
*any* level `Σₖᴾ` of the polynomial hierarchy from `Σ₂ᴾ` (`H3`: `PH ⊄ Σ₂ᴾ`) implies
`Π₂ᴾ ⊄ Σ₂ᴾ` (`R13.H1.R1.H3.R1.H3`).

## Proof of `main`

Assume for contradiction that `Π₂ᴾ ⊆ Σ₂ᴾ` (`¬ R13.H1.R1.H3.R1.H3`). We prove by induction on
`k : ℕ` that every language `L` in `Σₖᴾ` (`inSigma k L`) lies in `Σ₂ᴾ`:

* **Base `k = 0`**: `L ∈ P`. By `H1`, parsing `undelimit u = some (x, _)` and running `L x`
  gives a polynomial-time `Σ₂ᴾ` verifier with polynomial bound `q = 0`.
* **Step `k + 1`**: Suppose `L x = true ↔ ∃ w₁ (|w₁| ≤ p |x|), M (delimit x ++ w₁) = false`
  with `inSigma k M`. By the induction hypothesis, `M ∈ Σ₂ᴾ` via `(q, S)`.
  1. Composing `S`'s `TM2ComputableInPolyTime` output alphabet with Boolean negation (`Bool.not`)
     places `Mᶜ` in `Π₂ᴾ`, hence `Mᶜ ∈ Σ₂ᴾ` by `Π₂ᴾ ⊆ Σ₂ᴾ`.
  2. Merging the two adjacent existential witnesses `(w₁, u)` into `W := delimit w₁ ++ u`
     with bound `Q := (2 * p + 1 + q(2 * X + 1 + p)) + q(2 * X)` and verifier `S'` (polynomial-time
     by `H2`) places `L ∈ Σ₂ᴾ`.

Applying this collapse to the `(k, L)` from `H3` contradicts `L ∉ Σ₂ᴾ`.

* `H1` (true, TM closure): parsing `undelimit` from the first coordinate of a pair and running
  a polynomial-time decider `M` preserves `IsPolyTime`.
* `H2` (true, TM closure): the merged existential-witness `Σ₂ᴾ` verifier preserves `IsPolyTime`.
* `H3` (open core): `PH ⊄ Σ₂ᴾ` — the polynomial hierarchy does not collapse to the second level.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1

open ComplexityTheory BitstringEncoding
open OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1 (eval_mono_nat undelimit_length_le)

/-- Parsing `undelimit` from the first coordinate of a pair and running a polynomial-time decider
`M` on the extracted string preserves polynomial time. -/
def H1 : Prop :=
  ∀ M : List Bool → Bool, IsPolyTime M →
    IsPolyTime (fun zy : List Bool × List Bool =>
      match undelimit zy.1 with
      | none => false
      | some (x, _) => M x)

/-- Quantifier-merging verifier closure for `Σ₂ᴾ`: unpacking `x`, `w₁`, and `u` from
`delimit x ++ (delimit w₁ ++ u)`, checking the polynomial witness bounds `|w₁| ≤ p |x|` and
`|u| ≤ q |delimit x ++ w₁|`, and running `S (delimit (delimit x ++ w₁) ++ u, y)` whenever
`|y| ≤ q |delimit (delimit x ++ w₁) ++ u|` preserves polynomial time. -/
def H2 : Prop :=
  ∀ (p q : Polynomial ℕ) (S : List Bool × List Bool → Bool),
    IsPolyTime S →
    IsPolyTime (fun uy : List Bool × List Bool =>
      match undelimit uy.1 with
      | none => false
      | some (x, W) =>
        match undelimit W with
        | none => false
        | some (w1, u) =>
          let z := delimit x ++ w1
          decide (w1.length ≤ p.eval x.length) &&
          decide (u.length ≤ q.eval z.length) &&
          (if uy.2.length ≤ q.eval (delimit z ++ u).length then
             S (delimit z ++ u, uy.2)
           else true))

/-- `PH ⊄ Σ₂ᴾ`: some language at some level `Σₖᴾ` of the polynomial hierarchy does not lie
in `Σ₂ᴾ` (the polynomial hierarchy does not collapse to the second level). -/
def H3 : Prop :=
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  let inSigma2 : DecisionProblem → Prop := fun L =>
    ∃ (q : Polynomial ℕ) (S : List Bool × List Bool → Bool),
      IsPolyTime S ∧
      (∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ q.eval x.length ∧
          ∀ y : List Bool, y.length ≤ q.eval (delimit x ++ w).length →
            S (delimit x ++ w, y) = true)
  ∃ (k : ℕ) (L : DecisionProblem), inSigma k L ∧ ¬ inSigma2 L

lemma isPolyTime_not_pair {S : List Bool × List Bool → Bool} (hS : IsPolyTime S) :
    IsPolyTime (fun p : List Bool × List Bool => !S p) := by
  rcases hS with ⟨c⟩
  let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  refine ⟨{
    tm := c.tm
    inputAlphabet := c.inputAlphabet
    outputAlphabet := c.outputAlphabet.trans eNot
    time := c.time
    outputsFun := fun p => by
      have h := c.outputsFun p
      have hout :
          List.map (c.outputAlphabet.trans eNot).invFun
            ((BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode (!S p)) =
          List.map c.outputAlphabet.invFun
            ((BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode (S p)) := by
        change [(c.outputAlphabet.trans eNot).invFun (!S p)] = [c.outputAlphabet.invFun (S p)]
        simp [eNot]
      rw [hout]
      exact h }⟩

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1.H3 := by
  intro hLift hMerge hPH
  by_contra hNoSep
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  let inSigma2 : DecisionProblem → Prop := fun L =>
    ∃ (q : Polynomial ℕ) (S : List Bool × List Bool → Bool),
      IsPolyTime S ∧
      (∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ q.eval x.length ∧
          ∀ y : List Bool, y.length ≤ q.eval (delimit x ++ w).length →
            S (delimit x ++ w, y) = true)
  have hPi2Sub : ∀ (L : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R →
      (∀ x : List Bool, L x = true ↔
        ∀ y : List Bool, y.length ≤ p.eval x.length →
          ∃ z : List Bool, z.length ≤ p.eval (delimit x ++ y).length ∧
            R (delimit x ++ y, z) = true) →
      inSigma2 L := by
    intro L p R hR hL
    by_contra hnot
    exact hNoSep ⟨L, p, R, hR, hL, hnot⟩
  have hCollapse : ∀ (k : ℕ) (L : DecisionProblem), inSigma k L → inSigma2 L := by
    intro k
    induction k with
    | zero =>
      intro L hLP
      refine ⟨0, fun zy => match undelimit zy.1 with | none => false | some (x, _) => L x,
        hLift L hLP, fun x => ?_⟩
      constructor
      · intro hx
        refine ⟨[], by simp, fun y _ => ?_⟩
        dsimp only
        rw [undelimit_delimit]
        exact hx
      · rintro ⟨w, _, hall⟩
        have h0 := hall [] (by simp)
        simpa [undelimit_delimit] using h0
    | succ k ih =>
      rintro L ⟨p, M, hMk, hLeq⟩
      obtain ⟨q₀, S₀, hS₀, hMspec⟩ := ih M hMk
      -- `Mᶜ ∈ Π₂ᴾ`, so by `Π₂ᴾ ⊆ Σ₂ᴾ` we get `Mᶜ ∈ Σ₂ᴾ`.
      have hMcompPi2 : ∀ z : List Bool, (fun t => !M t) z = true ↔
          ∀ y : List Bool, y.length ≤ q₀.eval z.length →
            ∃ u : List Bool, u.length ≤ q₀.eval (delimit z ++ y).length ∧
              (!S₀ (delimit z ++ y, u)) = true := by
        intro z
        have hiff := hMspec z
        constructor
        · intro hMf y hy
          have hnotM : ¬ M z = true := by
            simp only [Bool.not_eq_true'] at hMf; rw [hMf]; decide
          have hnotE : ¬ ∃ w : List Bool, w.length ≤ q₀.eval z.length ∧
              ∀ u : List Bool, u.length ≤ q₀.eval (delimit z ++ w).length →
                S₀ (delimit z ++ w, u) = true := mt hiff.mpr hnotM
          push Not at hnotE
          obtain ⟨u, hu, hSf⟩ := hnotE y hy
          refine ⟨u, hu, ?_⟩
          cases hSv : S₀ (delimit z ++ y, u)
          · rfl
          · exact absurd hSv hSf
        · intro hall
          cases hMv : M z with
          | false => simp [hMv]
          | true =>
            obtain ⟨y, hy, hallS⟩ := hiff.mp hMv
            obtain ⟨u, hu, hSnot⟩ := hall y hy
            have hSt := hallS u hu
            rw [hSt] at hSnot
            cases hSnot
      obtain ⟨q, S, hS, hMcSpec⟩ :=
        hPi2Sub (fun t => !M t) q₀ (fun p => !S₀ p) (isPolyTime_not_pair hS₀) hMcompPi2
      -- Merge adjacent existential witnesses `(w₁, u)` into `W := delimit w₁ ++ u`.
      let Q₁ : Polynomial ℕ :=
        Polynomial.C 2 * p + Polynomial.C 1 +
        q.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p)
      let Q : Polynomial ℕ := Q₁ + q.comp (Polynomial.C 2 * Polynomial.X)
      let S' : List Bool × List Bool → Bool := fun uy =>
        match undelimit uy.1 with
        | none => false
        | some (x, W) =>
          match undelimit W with
          | none => false
          | some (w1, u) =>
            let z := delimit x ++ w1
            decide (w1.length ≤ p.eval x.length) &&
            decide (u.length ≤ q.eval z.length) &&
            (if uy.2.length ≤ q.eval (delimit z ++ u).length then
               S (delimit z ++ u, uy.2)
             else true)
      refine ⟨Q, S', hMerge p q S hS, fun x => ?_⟩
      rw [hLeq x]
      constructor
      · rintro ⟨w1, hw1, hMf⟩
        have hMct : (fun t => !M t) (delimit x ++ w1) = true := by simp [hMf]
        obtain ⟨u, hu, hallS⟩ := (hMcSpec (delimit x ++ w1)).mp hMct
        refine ⟨delimit w1 ++ u, ?_, ?_⟩
        · have hz_le : (delimit x ++ w1).length ≤ 2 * x.length + 1 + p.eval x.length := by
            simp only [List.length_append, length_delimit]; omega
          have hu_le : u.length ≤ q.eval (2 * x.length + 1 + p.eval x.length) :=
            hu.trans (eval_mono_nat q hz_le)
          have hW_len : (delimit w1 ++ u).length = 2 * w1.length + 1 + u.length := by
            simp only [List.length_append, length_delimit]
          have hQ_eval : Q.eval x.length =
              2 * p.eval x.length + 1 + q.eval (2 * x.length + 1 + p.eval x.length) +
              q.eval (2 * x.length) := by
            simp only [Q, Q₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_comp]
          omega
        · intro y _
          dsimp only [S']
          rw [undelimit_delimit]
          dsimp only
          rw [undelimit_delimit]
          simp only [hw1, hu, decide_true, Bool.true_and]
          split_ifs with hy
          · exact hallS y hy
          · rfl
      · rintro ⟨W, _, hallW⟩
        have h0 := hallW [] (Nat.zero_le _)
        dsimp only [S'] at h0
        rw [undelimit_delimit] at h0
        dsimp only at h0
        cases hW : undelimit W with
        | none => rw [hW] at h0; cases h0
        | some pair =>
          rcases pair with ⟨w1, u⟩
          rw [hW] at h0
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
          rcases h0 with ⟨⟨hw1, hu⟩, _⟩
          have hWlen := undelimit_length_le W w1 u hW
          refine ⟨w1, hw1, ?_⟩
          have hMct : (fun t => !M t) (delimit x ++ w1) = true := by
            rw [hMcSpec (delimit x ++ w1)]
            refine ⟨u, hu, fun y hy => ?_⟩
            have hlen_le : (delimit (delimit x ++ w1) ++ u).length ≤
                2 * (delimit x ++ W).length := by
              simp only [List.length_append, length_delimit]; omega
            have hq_le : q.eval (delimit (delimit x ++ w1) ++ u).length ≤
                Q.eval (delimit x ++ W).length := by
              have h1 := eval_mono_nat q hlen_le
              have h2 : q.eval (2 * (delimit x ++ W).length) ≤ Q.eval (delimit x ++ W).length := by
                simp only [Q, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
                  Polynomial.eval_C, Polynomial.eval_X]
                omega
              exact h1.trans h2
            have hWy := hallW y (hy.trans hq_le)
            dsimp only [S'] at hWy
            rw [undelimit_delimit] at hWy
            dsimp only at hWy
            rw [hW] at hWy
            simp only [hw1, hu, decide_true, Bool.true_and, if_pos hy] at hWy
            exact hWy
          simpa using hMct
  rcases hPH with ⟨k, L, hLk, hnotS2⟩
  exact hnotS2 (hCollapse k L hLk)

end OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1
