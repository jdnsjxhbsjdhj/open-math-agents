import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/drdedge/open-math-agents/blob/7af75a4dcf404c216f48f146f5f16aaffabd843f/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean

/-!
# The cubic and quadratic steps in octahedral descent

The preimage of a Sylow 2-subgroup has index one or three. Inside it
a subgroup of index at most two preserves an eigenline. The restriction
of the Artin trace there is a sum of two characters. The remaining
question concerns automorphic descent from this tower of fields.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups

def H1 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ))) →
    (∀ v : Fin 2 → ℂ, v ≠ 0 →
      ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v) →
    (∃ H : Subgroup (L ≃ₐ[ℚ] L), H.index ∣ 3 ∧
      ∃ K : Subgroup H, K.Normal ∧ K.index ∣ 2 ∧
      ∃ χ ψ : K →* ℂ, ∀ g : K,
        (ρ g.val.val).val.trace = χ g + ψ g ∧ (ρ g.val.val).val.det = χ g * ψ g) →
    ∃ M T : ℕ, 0 < M ∧ 0 < T ∧
      ∃ f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1,
        (∀ γ ∈ Gamma0 M,
          (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
            (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) ∧
        (qExpansion 1 f).coeff 1 = 1 ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ T → ∀ n : ℕ,
          (qExpansion 1 f).coeff (p*n) +
            (if p % 3 = 1 then (1 : ℂ) else -1) *
              (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0) =
            (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ T →
          ∀ (P : Ideal (integralClosure ℤ L)), P.IsMaximal →
            ((p : ℤ) : integralClosure ℤ L) ∈ P →
            (∀ τ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) →
            ∀ σ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) →
              (qExpansion 1 f).coeff p = Matrix.trace (ρ σ).1)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (π : G →* Equiv.Perm (Fin 4)),
    (∀ g : G, π g = 1 ↔ ∃ z : ℂ, (ρ g).val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
    ∃ H : Subgroup G, H.index ∣ 3 ∧
      ∃ K : Subgroup H, K.Normal ∧ K.index ∣ 2 ∧
      ∃ χ ψ : K →* ℂ, ∀ g : K,
        (ρ g.val.val).val.trace = χ g + ψ g ∧ (ρ g.val.val).val.det = χ g * ψ g

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro descent tower L _ _ ρ hd hi hs
  obtain ⟨π,hπ⟩ := hs
  exact descent L ρ hd hi (tower _ ρ (π.comp ρ.rangeRestrict)
    (fun g => hπ (ρ.rangeRestrict g)))

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
