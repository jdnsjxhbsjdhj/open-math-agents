import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1
import Mathlib

/- The original mean value estimate and a uniform reciprocal-phase estimate. -/
open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ContDiff
open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1

def H1 : Prop :=
  (∃ a > (0:ℝ), ∀ A > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {x : ℕ}, 2 ≤ x → (q:ℝ) ≤ (log x)^A →
      ‖∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n:ZMod q)‖ ≤
        C*((x:ℝ)*exp (-(a*sqrt (log x))))) →
  ∀ t : ℝ, t < 1/2 → ∀ A : ℝ, 1 ≤ A → ∃ C > (0:ℝ), ∀ {X : ℝ}, 3 ≤ X →
    (∑ q ∈ Icc 1 ⌊X^t⌋₊, ⨆ a : (ZMod q)ˣ, ⨆ y : Fin (⌊X⌋₊+1),
      |(∑ n ∈ Icc 1 y.val, if (a:ZMod q)=(n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
        (∑ n ∈ Icc 1 y.val, ArithmeticFunction.vonMangoldt n)/(q.totient:ℝ)|) ≤
      C*(X/(log X)^A)

def H2 : Prop :=
  ∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)+Nat.find (σ e b)≤N

section
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1.H3 := by
  intro mean phases
  exact ⟨mean, phases⟩
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1
