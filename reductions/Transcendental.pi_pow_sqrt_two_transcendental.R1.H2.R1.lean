import OMAReductions.R_Transcendental_pi_pow_sqrt_two_transcendental_R1

/-!
# Injectivity/Nonvanishing Extraction and Algebraic-Coordinate vs. Purely Transcendental Split for `Transcendental.pi_pow_sqrt_two_transcendental.R1.H2`

For any `ℚ`-linearly independent triple `z : Fin 3 → ℂ`, unconditionally extracts:
1. `∀ i, z i ≠ 0` (`LinearIndependent.ne_zero`), and
2. `Function.Injective z` (`LinearIndependent.injective`).

Splits the `n = 3` Schanuel step cleanly by whether at least one coordinate is algebraic over `ℚ`:
- `H1`: at least one coordinate `z i` is algebraic over `ℚ` (`∃ i, IsAlgebraic ℚ (z i)`);
- `H2`: all three coordinates are transcendental over `ℚ` (`∀ i, Transcendental ℚ (z i)`).
-/

namespace OMA.R_Transcendental_pi_pow_sqrt_two_transcendental_R1_H2_R1

open IntermediateField

/-- `n = 3` Schanuel's conjecture when at least one coordinate is algebraic over `ℚ`. -/
def H1 : Prop :=
  ∀ z : Fin 3 → ℂ, LinearIndependent ℚ z → (∀ i, z i ≠ 0) → Function.Injective z →
    (∃ i : Fin 3, IsAlgebraic ℚ (z i)) →
    ((3 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- `n = 3` Schanuel's conjecture when all three coordinates are transcendental over `ℚ`. -/
def H2 : Prop :=
  ∀ z : Fin 3 → ℂ, LinearIndependent ℚ z → (∀ i, z i ≠ 0) → Function.Injective z →
    (∀ i : Fin 3, Transcendental ℚ (z i)) →
    ((3 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_sqrt_two_transcendental_R1.H2 := by
  intro h1 h2 z hz
  have hne : ∀ i : Fin 3, z i ≠ 0 := fun i => hz.ne_zero i
  have hinj : Function.Injective z := hz.injective
  by_cases halg : ∃ i : Fin 3, IsAlgebraic ℚ (z i)
  · exact h1 z hz hne hinj halg
  · push Not at halg
    exact h2 z hz hne hinj halg

end OMA.R_Transcendental_pi_pow_sqrt_two_transcendental_R1_H2_R1
