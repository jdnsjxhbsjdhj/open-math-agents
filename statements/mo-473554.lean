import Mathlib

/-!
# Connecting Projective Calabi-Yau / Minimal Models and Non-Projective Moishezon Manifolds by Flops (MathOverflow 473554)

Source: https://mathoverflow.net/questions/473554

Kawamata proved that any two projective minimal models of the same variety are connected by a
finite sequence of flops. MathOverflow 473554 asks whether this remains true when `X` is
projective and `X'` is only a proper algebraic space / Moishezon manifold with trivial canonical
class, using the general (non-projective) definition of a `D`-flop.

We formalize four core birational-geometric and convex-geometric theorems governing this problem
in the Néron-Severi / Mori curve-cone pairing `N¹(X)_ℝ × N₁(X)_ℝ → ℝ`:

1. **Kleiman Ampleness Obstruction & Calabi-Yau Invariance**:
   - If a finite set of effective curve classes `C₁, …, C_m ∈ ℝ^d` satisfies a nontrivial
     nonnegative linear relation `∑ a_i C_i = 0`, then the ample cone `{H | ∀ i, ⟨H, C_i⟩ > 0}`
     is empty (Kleiman obstruction to projectivity, as in Hironaka's Moishezon 3-fold).
   - Any flop transformation replacing `C_k ↦ -λ C_k` (`λ > 0`) and `C_j ↦ C_j + c_j C_k`
     preserves numerical triviality of `K` (`⟨K, C_i⟩ = 0` for all `i`).

2. **Projectivity Invariance of Projective `D`-Flops**:
   - If a curve class `C_k` admits a projective small contraction (a supporting nef divisor `H_Y`
     with `⟨H_Y, C_k⟩ = 0` and `⟨H_Y, C_j⟩ > 0` for all `j ≠ k`) and `D` is a flopping divisor
     (`⟨D, C_k⟩ < 0`), then for sufficiently large `M > 0`, `H' = M H_Y + D` is strictly positive
     on the entire flopped curve cone (`C'_k = -λ C_k`, `C'_j = C_j + c_j C_k`).
   - Consequently, a finite chain of projective `D$-flops` starting from a projective model can
     never reach a non-projective Moishezon manifold: non-projective contractions are strictly
     necessary.

3. **Explicit Non-Projective Algebraic-Space `D`-Flop Exiting Projectivity**:
   - Starting from the projective cone `C₀ = (1, 0)`, `C₁ = (0, 1)`, `C₂ = (1, 1)` in `ℝ²`, the
     interior curve `C₂` admits no projective contraction, yet performing a non-projective
     `D`-flop (`D = (-1, -1)`, replacing `C₂ ↦ -C₂`) yields a model with `C₀ + C₁ + (-C₂) = 0`
     whose ample cone is empty.

4. **Kawamata Wall-Crossing / Elementary Flop-Chain Theorem for Projective Chambers**:
   - Given any finite family of pairwise non-proportional flopping walls `W₁, …, W_r ∈ ℝ^d \ {0}`
     and any two ample classes `a, b ∈ ℝ^d` lying in chambers separated by `k` walls, there exists
     a chain of `k + 1` chamber points `p₀ = a, p₁, …, p_k` with `p_k` in the same chamber as `b`
     such that each consecutive step `p_m → p_{m+1}` crosses a unique wall (an elementary flop).
-/

namespace OMA.S_mo_473554

section Pairing

/-- Standard Euclidean pairing `⟨H, C⟩ = ∑ i, H i * C i` between `N¹(X)_ℝ` and `N₁(X)_ℝ`. -/
def pairDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

/-- A divisor `H` is strictly ample on a finite family of curve classes `C` (Kleiman criterion). -/
def IsAmpleOn {d m : ℕ} (H : Fin d → ℝ) (C : Fin m → (Fin d → ℝ)) : Prop :=
  ∀ i : Fin m, 0 < pairDot H (C i)

/-- A curve cone `C` is projective if its ample cone is nonempty. -/
def IsProjectiveCone {d m : ℕ} (C : Fin m → (Fin d → ℝ)) : Prop :=
  ∃ H : Fin d → ℝ, IsAmpleOn H C

/-- A curve class `C k` admits a projective small contraction if there is a supporting nef divisor
`H_Y` vanishing on `C k` and strictly positive on all other generators `C j` (`j ≠ k`). -/
def HasProjectiveContraction {d m : ℕ} (C : Fin m → (Fin d → ℝ)) (k : Fin m) : Prop :=
  ∃ H_Y : Fin d → ℝ, pairDot H_Y (C k) = 0 ∧ ∀ j : Fin m, j ≠ k → 0 < pairDot H_Y (C j)

/-- Elementary flop transformation on a family of curve classes `C` along index `k`:
`C k` is negated with scale `λ > 0`, and every other curve `C j` shifts by `c j • C k`. -/
def flopCurves {d m : ℕ} (C : Fin m → (Fin d → ℝ)) (k : Fin m) (lam : ℝ) (c : Fin m → ℝ) :
    Fin m → (Fin d → ℝ) :=
  fun j => if j = k then (-lam) • C k else C j + c j • C k

/-- A finite sequence of projective `D`-flops of length `n` connecting curve cone `C_start` to
`C_end`. -/
inductive ProjectiveFlopChain {d m : ℕ} : (Fin m → (Fin d → ℝ)) → (Fin m → (Fin d → ℝ)) → Prop
  | refl (C : Fin m → (Fin d → ℝ)) : ProjectiveFlopChain C C
  | step {C₁ C₂ C₃ : Fin m → (Fin d → ℝ)} (k : Fin m) (lam : ℝ) (c : Fin m → ℝ) (D : Fin d → ℝ) :
      0 < lam →
      HasProjectiveContraction C₁ k →
      pairDot D (C₁ k) < 0 →
      C₂ = flopCurves C₁ k lam c →
      ProjectiveFlopChain C₂ C₃ →
      ProjectiveFlopChain C₁ C₃

/-- The explicit initial projective cone `C₀ = (1, 0)`, `C₁ = (0, 1)`, `C₂ = (1, 1)` in `ℝ²`. -/
def hironakaInit : Fin 3 → (Fin 2 → ℝ)
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![1, 1]

/-- The set of walls separating two chamber points `a` and `b`. -/
noncomputable def separatingWalls {d r : ℕ} (W : Fin r → (Fin d → ℝ)) (a b : Fin d → ℝ) :
    Finset (Fin r) :=
  letI := Classical.decPred (fun i : Fin r => pairDot a (W i) * pairDot b (W i) < 0)
  Finset.univ.filter (fun i : Fin r => pairDot a (W i) * pairDot b (W i) < 0)

end Pairing

theorem main :
    -- Part 1: Kleiman non-projectivity obstruction & Calabi-Yau K-triviality invariance under flops
    (∀ (d m : ℕ) (C : Fin m → (Fin d → ℝ)),
      ((∃ a : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i) ∧ (∑ i : Fin m, a i • C i) = 0) →
        ¬ IsProjectiveCone C) ∧
      (∀ (K : Fin d → ℝ) (k : Fin m) (lam : ℝ) (c : Fin m → ℝ),
        (∀ i : Fin m, pairDot K (C i) = 0) →
        ∀ j : Fin m, pairDot K (flopCurves C k lam c j) = 0)) ∧
    -- Part 2: Projectivity invariance under projective D-flops and arbitrary projective flop chains
    (∀ (d m : ℕ) (C : Fin m → (Fin d → ℝ)) (k : Fin m) (lam : ℝ) (c : Fin m → ℝ) (D : Fin d → ℝ),
      0 < lam →
      HasProjectiveContraction C k →
      pairDot D (C k) < 0 →
      IsProjectiveCone (flopCurves C k lam c)) ∧
    (∀ (d m : ℕ) (C₁ C₂ : Fin m → (Fin d → ℝ)),
      IsProjectiveCone C₁ → ProjectiveFlopChain C₁ C₂ → IsProjectiveCone C₂) ∧
    -- Part 3: Explicit non-projective algebraic-space D-flop exiting projectivity
    (IsProjectiveCone hironakaInit ∧
     ¬ HasProjectiveContraction hironakaInit ⟨2, by omega⟩ ∧
     (let D : Fin 2 → ℝ := ![-1, -1]
      let C' := flopCurves hironakaInit ⟨2, by omega⟩ 1 (fun _ => 0)
      pairDot D (hironakaInit ⟨2, by omega⟩) < 0 ∧
      0 < pairDot D (C' ⟨2, by omega⟩) ∧
      ¬ IsProjectiveCone C')) ∧
    -- Part 4: Kawamata chamber wall-crossing / elementary flop-chain theorem
    (∀ (d r : ℕ) (W : Fin r → (Fin d → ℝ)),
      (∀ i : Fin r, W i ≠ 0) →
      (∀ i j : Fin r, i ≠ j → ∀ c : ℝ, W i ≠ c • W j) →
      ∀ (a b : Fin d → ℝ),
        (∀ i : Fin r, pairDot a (W i) ≠ 0) →
        (∀ i : Fin r, pairDot b (W i) ≠ 0) →
        let k := (separatingWalls W a b).card
        ∃ p : Fin (k + 1) → (Fin d → ℝ),
          p ⟨0, Nat.zero_lt_succ k⟩ = a ∧
          (∀ i : Fin r, 0 < pairDot (p ⟨k, Nat.lt_succ_self k⟩) (W i) * pairDot b (W i)) ∧
          (∀ (m : Fin (k + 1)) (i : Fin r), pairDot (p m) (W i) ≠ 0) ∧
          (∀ m : Fin k, ∃! i : Fin r,
            pairDot (p ⟨m.1, by omega⟩) (W i) * pairDot (p ⟨m.1 + 1, by omega⟩) (W i) < 0)) := by
  sorry

end OMA.S_mo_473554
