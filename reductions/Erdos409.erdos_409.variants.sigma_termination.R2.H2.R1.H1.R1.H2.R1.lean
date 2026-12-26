import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1

/-!
Split H2 at D = 300.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
open Classical in
open Real
open Classical in
open Classical in

def H1 : Prop :=
  ∀ D E : ℕ, D ≤ 300 → ∃ L₀ : ℕ, ∀ L≥L₀, ∀ c p : ℕ → ℕ,
      (∀ i<L, 1<c i ∧ c i≤D ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧ (c i).Coprime (p i)) →
      (∀ i, i+1<L → c (i+1)*p (i+1)+1=σ 1 (c i)*(p i+1)) →
      2^(E*L) ≤ c 0*p 0

open Real

set_option maxHeartbeats 4000000 in

def H2 : Prop :=
  ∀ D E : ℕ, 300 < D → ∃ L₀ : ℕ, ∀ L≥L₀, ∀ c p : ℕ → ℕ,
      (∀ i<L, 1<c i ∧ c i≤D ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧ (c i).Coprime (p i)) →
      (∀ i, i+1<L → c (i+1)*p (i+1)+1=σ 1 (c i)*(p i+1)) →
      2^(E*L) ≤ c 0*p 0

open Real

set_option maxHeartbeats 4000000 in

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 D E
  by_cases hle : D ≤ 300
  · exact h1 D E hle
  · exact h2 D E (by omega)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1
