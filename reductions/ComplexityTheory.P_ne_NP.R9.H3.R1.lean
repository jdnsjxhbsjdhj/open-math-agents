import OMAReductions.R_ComplexityTheory_P_ne_NP_R9

-- Credit: @Zauberio

/-!
# Full Meyer–Stockmeyer Collapse (1972): `PH ⊄ P` implies `Σ₂ᴾ ⊄ P`

`OMA.R_ComplexityTheory_P_ne_NP_R9` reduced `P ≠ NP` to `Σ₂ᴾ ⊄ P` (`R9.H3`), proving the first
step of the Meyer–Stockmeyer collapse. This reduction completes the full collapse theorem: if
every `Σ₂ᴾ` language lies in `P` (`¬ R9.H3`), then every level `Σₖᴾ` of the polynomial hierarchy
`PH = ⋃ₖ Σₖᴾ` collapses into `P`. Contrapositively, separating *any* level `Σₖᴾ` of the polynomial
hierarchy from `P` (`H2`: `PH ⊄ P`) implies `Σ₂ᴾ ⊄ P` (`R9.H3`).

## Definition of `Σₖᴾ`

We define the levels `inSigma : ℕ → DecisionProblem → Prop` of the polynomial hierarchy
inductively using the exact same `BitstringEncoding.delimit` pairing convention as `R9`:
* `inSigma 0 L ↔ L ∈ P`,
* `inSigma (k + 1) L ↔ ∃ p M, inSigma k M ∧ ∀ x, L x = true ↔ ∃ w, |w| ≤ p |x| ∧ M (delimit x ++ w) = false`.

Thus `inSigma 1 = NP`, `inSigma 2 = Σ₂ᴾ`, `inSigma 3 = Σ₃ᴾ`, and `⋃ k, inSigma k = PH`.

## Proof of `main`

Assume for contradiction that `Σ₂ᴾ ⊆ P` (`¬ R9.H3`). We show by induction on `k` that every
language `L` with `inSigma k L` lies in `P`:
* Base `k = 0`: `inSigma 0 L` is definitionally `L ∈ P`.
* Step `k + 1`: Given `inSigma (k + 1) L` witnessed by `(p, M)` with `inSigma k M`, the induction
  hypothesis gives `M ∈ P` (i.e., `IsPolyTime M`). By `H1`, the verifier
  `R (z, y) := !M z` (ignoring `y`) is polynomial-time. Because `y = []` always satisfies
  `y.length ≤ p.eval (delimit x ++ w).length`, `L` satisfies the exact `Σ₂ᴾ` characterization of
  `R9.H3` with `(p, R)`. Hence `L ∈ P` by `¬ R9.H3`.

Applying this collapse to the `(k, L)` from `H2` contradicts `L ∉ P`.

* `H1` (true, TM closure): projecting to the first coordinate of a pair and negating a
  polynomial-time decider preserves polynomial time.
* `H2` (open core): `PH ⊄ P` — some language at some level `Σₖᴾ` of the polynomial hierarchy is
  not in `P`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1

open ComplexityTheory BitstringEncoding

/-- Projecting to the first coordinate of a pair and negating a polynomial-time decider preserves
polynomial time. -/
def H1 : Prop :=
  ∀ M : List Bool → Bool, IsPolyTime M →
    IsPolyTime (fun zy : List Bool × List Bool => !M zy.1)

/-- Some language in the polynomial hierarchy `PH = ⋃ₖ Σₖᴾ` is not in `P`, where `Σ₀ᴾ = P` and
`L ∈ Σ_{k+1}ᴾ` iff there exist a polynomial `p` and `M ∈ Σₖᴾ` such that
`L x = true ↔ ∃ w, |w| ≤ p |x| ∧ M (delimit x ++ w) = false`. -/
def H2 : Prop :=
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  ∃ (k : ℕ) (L : DecisionProblem), inSigma k L ∧ L ∉ P

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R9.H3 := by
  intro hProjNeg hPH
  by_contra hNoSigma2
  let inSigma : ℕ → DecisionProblem → Prop :=
    Nat.rec (fun L => L ∈ P)
      (fun _ prev L =>
        ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          prev M ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)
  have hCollapse : ∀ (k : ℕ) (L : DecisionProblem), inSigma k L → L ∈ P := by
    intro k
    induction k with
    | zero =>
      intro L hL
      exact hL
    | succ k ih =>
      rintro L ⟨p, M, hMk, hLeq⟩
      have hMP : IsPolyTime M := ih M hMk
      have hR : IsPolyTime (fun zy : List Bool × List Bool => !M zy.1) := hProjNeg M hMP
      have hLSpec : ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ p.eval x.length ∧
            ∀ y : List Bool, y.length ≤ p.eval (delimit x ++ w).length →
              (!M (delimit x ++ w)) = true := by
        intro x
        rw [hLeq x]
        constructor
        · rintro ⟨w, hw, hMf⟩
          exact ⟨w, hw, fun _ _ => by simp [hMf]⟩
        · rintro ⟨w, hw, hall⟩
          refine ⟨w, hw, ?_⟩
          have h0 := hall [] (Nat.zero_le _)
          simpa using h0
      by_contra hLnotP
      exact hNoSigma2 ⟨L, p, fun zy => !M zy.1, hR, hLSpec, hLnotP⟩
  rcases hPH with ⟨k, L, hLk, hLnotP⟩
  exact hLnotP (hCollapse k L hLk)

end OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1
