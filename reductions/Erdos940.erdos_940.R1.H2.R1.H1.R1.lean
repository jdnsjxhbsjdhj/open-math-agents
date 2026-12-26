import OMAReductions.R_Erdos940_erdos_940_R1_H2_R1

/-!
Split H1 (r ≥ 3) at r = 303.
-/

namespace OMA.R_Erdos940_erdos_940_R1_H2_R1_H1_R1

open Finset Filter
open scoped Topology

def H1 : Prop :=
  ∀ r : ℕ, r ≥ 3 → r ≤ 303 → ∀ d : ℕ, 1 < d → (∀ p, d.factorization p < r) →
    ∀ I : Finset (Fin r), I.Nonempty → Iᶜ.Nonempty → Iᶜ.card ≤ I.card →
    {n : ℕ | ∃ x : Fin r → ℕ, n = (∑ i ∈ I, (x i)^r) +
      d * ∑ i ∈ Iᶜ, (x i)^r}.HasDensity 0

def H2 : Prop :=
  ∀ r : ℕ, 303 < r → ∀ d : ℕ, 1 < d → (∀ p, d.factorization p < r) →
    ∀ I : Finset (Fin r), I.Nonempty → Iᶜ.Nonempty → Iᶜ.card ≤ I.card →
    {n : ℕ | ∃ x : Fin r → ℕ, n = (∑ i ∈ I, (x i)^r) +
      d * ∑ i ∈ Iᶜ, (x i)^r}.HasDensity 0

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_R1_H2_R1.H1 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 303
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos940_erdos_940_R1_H2_R1_H1_R1
