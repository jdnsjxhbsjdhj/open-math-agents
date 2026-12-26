import OMAReductions.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1

-- Credit: @Zauberio

/-!
# Meyer–Stockmeyer Collapse (1972): `(∃ k ≥ 1, Σₖ₊₁ᴾ ⊄ Σₖᴾ) ⇒ (∃ k, Σₖᴾ ≠ Πₖᴾ)`

This reduction formalizes the classical Polynomial Hierarchy Collapse Theorem (Meyer–Stockmeyer 1972,
Wrathall 1976) on top of `OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1.H2`: if every level `Σₖᴾ`
of the polynomial hierarchy is closed under complementation (`Σₖᴾ = Πₖᴾ`), then for every `k ≥ 1`,
`Σₖ₊₁ᴾ = Σₖᴾ` (collapsing the entire hierarchy down to `NP = Σ₁ᴾ`).

Contrapositively, strict separation `Σₖ₊₁ᴾ ⊄ Σₖᴾ` at any level `k ≥ 1` (`H3`) implies
complementation asymmetry `∃ k, Σₖᴾ ≠ Πₖᴾ` (`R9.H3.R1.H2.R1.H2`).

## Proof of `main`

Assume for contradiction that `∀ k L, inSigma k L → inSigma k Lᶜ`, and take `k = m + 1 ≥ 1` and
`L ∈ Σₘ₊₂ᴾ \ Σₘ₊₁ᴾ` from `H3`.
1. Write `L x = true ↔ ∃ w₁, |w₁| ≤ p₁(|x|) ∧ M (delimit x ++ w₁) = false` with `M ∈ Σₘ₊₁ᴾ`.
2. By complement closure at level `m + 1`, `Mᶜ ∈ Σₘ₊₁ᴾ`, so
   `M u = false ↔ ∃ w₂, |w₂| ≤ p₂(|u|) ∧ N (delimit u ++ w₂) = false` with `N ∈ Σₘᴾ`.
3. Combine the two existential witnesses `(w₁, w₂)` into a single witness `w = delimit w₁ ++ w₂`
   bounded by `q(|x|) = 2 * p₁(|x|) + 1 + p₂(2 * |x| + 1 + p₁(|x|))`, using:
   - `reassoc`, which unpacks `undelimit z = some (x, w)` and `undelimit w = some (w₁, w₂)` and
     reassociates to `delimit (delimit x ++ w₁) ++ w₂`, and
   - `pairGuard p₁ p₂`, which checks both `undelimit` steps and the length bounds
     `|w₁| ≤ p₁(|x|)` and `|w₂| ≤ p₂(|delimit x ++ w₁|)`.
4. By `H1` (closure of `inSigma m` under guarded polynomial-time precomposition) and `H2`
   (`IsPolyTime reassoc` and `IsPolyTime (pairGuard p₁ p₂)`), the language
   `N' z := if pairGuard p₁ p₂ z then N (reassoc z) else true` belongs to `Σₘᴾ`.
5. Then `L x = true ↔ ∃ w, |w| ≤ q(|x|) ∧ N' (delimit x ++ w) = false`, placing `L ∈ Σₘ₊₁ᴾ`,
   contradicting `L ∉ Σₘ₊₁ᴾ`.

## Subgoals

* `H1` (true, TM closure): `inSigma m` is closed under guarded polynomial-time precomposition
  (`fun u => if pred u then L (g u) else pol`).
* `H2` (true, TM construction): the witness-pair reassociation map `reassoc` and bounded-pair
  guard `pairGuard p₁ p₂` are computable in polynomial time (`IsPolyTime`).
* `H3` (open core): the polynomial hierarchy does not collapse at any level `k ≥ 1`
  (`∃ k L, 1 ≤ k ∧ inSigma (k + 1) L ∧ ¬ inSigma k L`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1_H2_R1

open ComplexityTheory BitstringEncoding

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [Polynomial.eval_add]; exact Nat.add_le_add h₁ h₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma delimit_len (xs : List Bool) : (delimit xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: delimit t).length = 2 * (t.length + 1) + 1
    simp only [List.length_cons, ih]; omega

/-- Every level `inSigma m` of the polynomial hierarchy is closed under guarded polynomial-time
precomposition. -/
def H1 : Prop :=
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  ∀ (m : ℕ) (L : DecisionProblem) (pred : List Bool → Bool) (g : List Bool → List Bool) (pol : Bool),
    IsPolyTime pred → IsPolyTime g → inSigma m L →
    inSigma m (fun u => if pred u then L (g u) else pol)

/-- The delimited witness-pair reassociation map `reassoc` and polynomial length-bound guard
`pairGuard p₁ p₂` are computable in polynomial time. -/
def H2 : Prop :=
  let reassoc : List Bool → List Bool := fun z =>
    match undelimit z with
    | none => []
    | some (x, w) =>
      match undelimit w with
      | none => []
      | some (w1, w2) => delimit (delimit x ++ w1) ++ w2
  let pairGuard : Polynomial ℕ → Polynomial ℕ → List Bool → Bool := fun p1 p2 z =>
    match undelimit z with
    | none => false
    | some (x, w) =>
      match undelimit w with
      | none => false
      | some (w1, w2) =>
        decide (w1.length ≤ p1.eval x.length) &&
        decide (w2.length ≤ p2.eval (delimit x ++ w1).length)
  IsPolyTime reassoc ∧ ∀ (p1 p2 : Polynomial ℕ), IsPolyTime (pairGuard p1 p2)

/-- Strict separation of consecutive levels of the polynomial hierarchy at some level `k ≥ 1`. -/
def H3 : Prop :=
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  ∃ (k : ℕ) (L : DecisionProblem), 1 ≤ k ∧ inSigma (k + 1) L ∧ ¬ inSigma k L

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1.H2 := by
  rintro hGuard ⟨hReassoc, hPairGuard⟩ ⟨k, L, hk1, hLk1, hNotLk⟩
  by_contra hSym
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  have hSym' : ∀ (j : ℕ) (A : DecisionProblem), inSigma j A → inSigma j Aᶜ :=
    fun j A hA => Classical.byContradiction fun hnc => hSym ⟨j, A, hA, hnc⟩
  let reassoc : List Bool → List Bool := fun z =>
    match undelimit z with
    | none => []
    | some (x, w) =>
      match undelimit w with
      | none => []
      | some (w1, w2) => delimit (delimit x ++ w1) ++ w2
  let pairGuard : Polynomial ℕ → Polynomial ℕ → List Bool → Bool := fun p1 p2 z =>
    match undelimit z with
    | none => false
    | some (x, w) =>
      match undelimit w with
      | none => false
      | some (w1, w2) =>
        decide (w1.length ≤ p1.eval x.length) &&
        decide (w2.length ≤ p2.eval (delimit x ++ w1).length)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨p1, M, hM, hLM⟩ := hLk1
  have hMc : inSigma (m + 1) Mᶜ := hSym' (m + 1) M hM
  obtain ⟨p2, N, hN, hMcN⟩ := hMc
  have hMfalse_iff : ∀ u : List Bool, M u = false ↔
      ∃ w2 : List Bool, w2.length ≤ p2.eval u.length ∧ N (delimit u ++ w2) = false := by
    intro u
    have hc := hMcN u
    have hcomp : Mᶜ u = !M u := rfl
    rw [hcomp] at hc
    cases hMu : M u <;> simpa [hMu] using hc
  let N' : DecisionProblem := fun z => if pairGuard p1 p2 z then N (reassoc z) else true
  have hN' : inSigma m N' :=
    hGuard m N (pairGuard p1 p2) reassoc true (hPairGuard p1 p2) hReassoc hN
  let q : Polynomial ℕ :=
    Polynomial.C 2 * p1 + Polynomial.C 1 +
      p2.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p1)
  have hLSigma : inSigma (m + 1) L := by
    refine ⟨q, N', hN', fun x => ?_⟩
    rw [hLM x]
    constructor
    · rintro ⟨w1, hw1, hMf⟩
      obtain ⟨w2, hw2, hNf⟩ := (hMfalse_iff (delimit x ++ w1)).mp hMf
      refine ⟨delimit w1 ++ w2, ?_, ?_⟩
      · have hdw1 : (delimit w1 ++ w2).length = 2 * w1.length + 1 + w2.length := by
          rw [List.length_append, delimit_len]
        have hdxw1 : (delimit x ++ w1).length ≤ 2 * x.length + 1 + p1.eval x.length := by
          rw [List.length_append, delimit_len]; omega
        have hp2_le : p2.eval (delimit x ++ w1).length ≤ p2.eval (2 * x.length + 1 + p1.eval x.length) :=
          poly_eval_mono p2 hdxw1
        have hqeval : q.eval x.length =
            2 * p1.eval x.length + 1 + p2.eval (2 * x.length + 1 + p1.eval x.length) := by
          simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_comp]
        omega
      · simp only [N', pairGuard, reassoc, BitstringEncoding.undelimit_delimit, hw1, hw2,
          decide_true, Bool.and_self, ite_true]
        exact hNf
    · rintro ⟨w, _, hN'f⟩
      simp only [N', pairGuard, reassoc, BitstringEncoding.undelimit_delimit] at hN'f
      cases huw : undelimit w with
      | none => simp [huw] at hN'f
      | some w12 =>
        rcases w12 with ⟨w1, w2⟩
        simp only [huw] at hN'f
        by_cases hgd : (decide (w1.length ≤ p1.eval x.length) &&
            decide (w2.length ≤ p2.eval (delimit x ++ w1).length)) = true
        · rw [if_pos hgd] at hN'f
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hgd
          exact ⟨w1, hgd.1, (hMfalse_iff (delimit x ++ w1)).mpr ⟨w2, hgd.2, hN'f⟩⟩
        · rw [if_neg hgd] at hN'f; cases hN'f
  exact hNotLk hLSigma

end OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1_H2_R1
