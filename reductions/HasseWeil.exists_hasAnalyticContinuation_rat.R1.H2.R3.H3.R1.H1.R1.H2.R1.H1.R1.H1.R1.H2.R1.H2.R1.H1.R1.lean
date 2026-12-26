import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/drdedge/open-math-agents/blob/1aad24ee1f36a0612c1412d4d88e35202895dc55/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean
-- The modularity conclusions use the parent formulation.

/-!
# Solvable two-dimensional images

The last noncentral term in the derived series commutes projectively.
If it commutes linearly it gives a pair of lines. Otherwise it supplies
three axes permuted by conjugation. Acting on the four diagonals then
embeds the projective image into the symmetric group on four letters.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups

/-- Weight one for representations preserving a pair of distinct lines. -/
def H1 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ))) →
    (∀ v : Fin 2 → ℂ, v ≠ 0 →
      ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v) →
    (let Γ := MonoidHom.range ρ
      ∃ u v : Fin 2 → ℂ, LinearIndependent ℂ ![u, v] ∧ ∀ g : Γ,
      ((∃ z : ℂ, g.val.val.mulVec u = z • u) ∨ (∃ z : ℂ, g.val.val.mulVec u = z • v)) ∧
      ((∃ z : ℂ, g.val.val.mulVec v = z • u) ∨ (∃ z : ℂ, g.val.val.mulVec v = z • v))) →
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

/-- Weight one for projective images inside the symmetric group on four letters. -/
def H2 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ))) →
    (∀ v : Fin 2 → ℂ, v ≠ 0 →
      ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v) →
    (let Γ := MonoidHom.range ρ
      ∃ τ : Γ →* Equiv.Perm (Fin 4), ∀ g : Γ,
        τ g = 1 ↔ ∃ z : ℂ, g.val.val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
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

/-- The last noncentral derived term gives a pair of lines or three axes. -/
def H3 : Prop :=
  ∀ (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ)) [Group.IsSolvable Γ],
    (∀ w ≠ (0 : Fin 2 → ℂ), ∃ g : Γ, ∀ z : ℂ, g.val.val.mulVec w ≠ z • w) →
    (∃ u v : Fin 2 → ℂ, LinearIndependent ℂ ![u, v] ∧ ∀ g : Γ,
      ((∃ z : ℂ, g.val.val.mulVec u = z • u) ∨ (∃ z : ℂ, g.val.val.mulVec u = z • v)) ∧
      ((∃ z : ℂ, g.val.val.mulVec v = z • u) ∨ (∃ z : ℂ, g.val.val.mulVec v = z • v))) ∨
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit A ∧ IsUnit B ∧ A * B = -(B * A) ∧
      ∀ (g : Γ) X, X ∈ ({A, B, A * B} : Set (Matrix (Fin 2) (Fin 2) ℂ)) →
      ∃ Y ∈ ({A, B, A * B} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
        ∃ z : ℂ, g.val.val * X = z • (Y * g.val.val))

/-- The normaliser of three anticommuting axes modulo scalars acts faithfully
on four points. -/
def H4 : Prop :=
  ∀ Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit A ∧ IsUnit B ∧ A * B = -(B * A) ∧
      ∀ (g : Γ) X, X ∈ ({A, B, A * B} : Set (Matrix (Fin 2) (Fin 2) ℂ)) →
      ∃ Y ∈ ({A, B, A * B} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
        ∃ z : ℂ, g.val.val * X = z • (Y * g.val.val)) →
    ∃ τ : Γ →* Equiv.Perm (Fin 4), ∀ g : Γ,
        τ g = 1 ↔ ∃ z : ℂ, g.val.val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro pair four classify axes L _ _ _ ρ _ hdet hirr _ hs
  have irr : ∀ w ≠ (0 : Fin 2 → ℂ), ∃ g : MonoidHom.range ρ,
      ∀ z : ℂ, g.val.val.mulVec w ≠ z • w := by
    intro w hw
    obtain ⟨σ, hσ⟩ := hirr w hw
    exact ⟨⟨ρ σ, σ, rfl⟩, hσ⟩
  rcases classify (MonoidHom.range ρ) irr with h | h
  · exact pair L ρ hdet hirr h
  · exact four L ρ hdet hirr (axes _ h)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
