import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.EReal.Basic

/-!
# MathOverflow 489825, first question on the counting function

Source: https://mathoverflow.net/questions/489825

A subset of the ray class group is represented by its preimage among the
nonzero integral ideals coprime to the finite part of the modulus.
-/

open NumberField

namespace OMA.S_mo_489825

def admissible {K : Type} [Field K] (m I : Ideal (𝓞 K)) : Prop :=
  I ≠ ⊥ ∧ I ⊔ m = ⊤

def sameRayClass {K : Type} [Field K] (m : Ideal (𝓞 K))
    (realPart : Set (K →+* ℝ)) (I J : Ideal (𝓞 K)) : Prop :=
  ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧
    Ideal.span {a} ⊔ m = ⊤ ∧ Ideal.span {b} ⊔ m = ⊤ ∧ a - b ∈ m ∧
    (∀ σ ∈ realPart, 0 < σ (a : K) / σ (b : K)) ∧
    I * Ideal.span {b} = J * Ideal.span {a}

noncomputable def count {K : Type} [Field K] [NumberField K]
    (S : Set (Ideal (𝓞 K))) (x : ℝ) : ℝ :=
  (Nat.card {I : Ideal (𝓞 K) // I ∈ S ∧ (Ideal.absNorm I : ℝ) ≤ x} : ℝ)

noncomputable def errorExponent (e : ℝ → ℝ) : EReal :=
  sInf ((fun r : ℝ => (r : EReal)) ''
    {r : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → e x ≤ C * x ^ r})

/-- Is the absolute-error exponent equal to both one-sided exponents? -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K]
      (m : Ideal (𝓞 K)) (realPart : Set (K →+* ℝ))
      (S : Set (Ideal (𝓞 K))) (c : ℝ),
      m ≠ ⊥ → S.Nonempty → (∀ I ∈ S, admissible m I) →
      (∀ I J, admissible m I → admissible m J → sameRayClass m realPart I J →
        (I ∈ S ↔ J ∈ S)) →
      (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
        |count S x - c * x| ≤ C * x ^ (1 - 1 / (Module.finrank ℚ K : ℝ))) →
      errorExponent (fun x => |count S x - c * x|) =
          errorExponent (fun x => count S x - c * x) ∧
      errorExponent (fun x => count S x - c * x) =
          errorExponent (fun x => c * x - count S x) := by
  sorry

end OMA.S_mo_489825
