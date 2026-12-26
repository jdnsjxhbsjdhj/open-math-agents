import OMAReductions.R_arxiv_1908_03801_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_arxiv_1908_03801_R1_H2_R1

def H1 : Prop :=
  ∀ (r : ℕ), r ≤ 300 → 2 ≤ r → ∀ w₁ w₂ : FreeGroup (Fin r),
    w₁ ≠ 1 → w₂ ≠ 1 →
    Finset.univ.gcd (fun i : Fin r =>
      (Multiplicative.toAdd
        (FreeGroup.lift
          (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
          w₁)).natAbs) =
    Finset.univ.gcd (fun i : Fin r =>
      (Multiplicative.toAdd
        (FreeGroup.lift
          (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
          w₂)).natAbs) →
    (∀ (G : Type) [Group G] [Finite G] (g : G),
      Nat.card {x : Fin r → G // FreeGroup.lift x w₁ = g} =
        Nat.card {x : Fin r → G // FreeGroup.lift x w₂ = g}) →
    ∃ φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r), φ w₁ = w₂

def H2 : Prop :=
  ∀ (r : ℕ), 300 < r → 2 ≤ r → ∀ w₁ w₂ : FreeGroup (Fin r),
    w₁ ≠ 1 → w₂ ≠ 1 →
    Finset.univ.gcd (fun i : Fin r =>
      (Multiplicative.toAdd
        (FreeGroup.lift
          (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
          w₁)).natAbs) =
    Finset.univ.gcd (fun i : Fin r =>
      (Multiplicative.toAdd
        (FreeGroup.lift
          (fun j : Fin r => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
          w₂)).natAbs) →
    (∀ (G : Type) [Group G] [Finite G] (g : G),
      Nat.card {x : Fin r → G // FreeGroup.lift x w₁ = g} =
        Nat.card {x : Fin r → G // FreeGroup.lift x w₂ = g}) →
    ∃ φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r), φ w₁ = w₂

theorem main : H1 → H2 → OMA.R_arxiv_1908_03801_R1.H2 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_arxiv_1908_03801_R1_H2_R1
