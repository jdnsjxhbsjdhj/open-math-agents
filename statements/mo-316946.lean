import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The k-rank numerical range of T + T*: the easy inclusion

Source: https://mathoverflow.net/questions/316946
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For a bounded operator `T` on a complex Hilbert space and `k ∈ ℕ`, the question defines the
`k`-rank numerical range `Λ_k(T)` as the set of `λ ∈ ℂ` for which there is an orthonormal family
`f_1, ..., f_k` with `⟨T f_j, f_r⟩ = λ δ_{j,r}`, and asks whether
`Λ_k(T + T*) = {λ + conj λ : λ ∈ Λ_k(T)}`. It remarks that the inclusion
`{λ + conj λ : λ ∈ Λ_k(T)} ⊆ Λ_k(T + T*)` "is easy to see".

The original theorem `main` states this inclusion for every complex Hilbert space `H`, every bounded
`T : H →L[ℂ] H` and every finite `k`. Here `Λ_k` is the set of `λ` such that some orthonormal
family `f : Fin k → H` satisfies `⟪f r, T (f j)⟫ = λ * δ_{j,r}` (Mathlib's inner product is linear
in the second slot, so this is the question's `⟨T f_j, f_r⟩`), and `T*` is `ContinuousLinearMap.adjoint`.
The question does not assume `H` is separable, which plays no role in this inclusion.

The companion results in the proof file show equality at rank one and disprove the
reverse inclusion for every finite rank at least two and for infinite rank.
The same normal operator on a separable Hilbert space works at all these ranks.
See `Strict.rank_one`, `Strict.finite_strict` and `Strict.infinite_strict`.
-/

namespace OMA.S_mo_316946

open scoped InnerProductSpace ComplexConjugate

/-- The `k`-rank numerical range `Λ_k(T)`. -/
def Lambda {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (k : ℕ)
    (T : H →L[ℂ] H) : Set ℂ :=
  {lam | ∃ f : Fin k → H, Orthonormal ℂ f ∧
    ∀ j r : Fin k, ⟪f r, T (f j)⟫_ℂ = if j = r then lam else 0}

namespace Strict

/-- Two countable blocks of coordinates. -/
abbrev Index := ℕ ⊕ ℕ
noncomputable abbrev Space := lp (fun _ : Index => ℂ) 2

def InfiniteRange (T : Space →L[ℂ] Space) : Set ℂ :=
  {lam | ∃ f : ℕ → Space, Orthonormal ℂ f ∧
    ∀ j r : ℕ, ⟪f r, T (f j)⟫_ℂ = if j = r then lam else 0}

noncomputable def level (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
noncomputable def a : Index → ℝ
  | .inl j => level j
  | .inr _ => -1

/-- The diagonal lies on a parabola. The sum of real and imaginary parts
vanishes on the second block and tends to zero on the first. -/
noncomputable def value (i : Index) : ℂ :=
  ↑(a i) + ↑((a i)^2) * Complex.I

end Strict

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (k : ℕ),
    (fun lam : ℂ => lam + conj lam) '' Lambda k T ⊆ Lambda k (T + ContinuousLinearMap.adjoint T) := by
  sorry

end OMA.S_mo_316946
