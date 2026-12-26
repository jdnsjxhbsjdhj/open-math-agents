import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/drdedge/open-math-agents/blob/1aad24ee1f36a0612c1412d4d88e35202895dc55/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean

/-!
# From two invariant lines to a quadratic character sum

The stabiliser of either line has index two. Its character and the
conjugate character give the two summands of a trace on the subgroup.
The trace vanishes on the other coset. We recover the determinant by
taking the difference between the squared trace and the trace of the square.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups

def H1 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) [H.Normal] (r : L ≃ₐ[ℚ] L) (χ : H →* ℂ),
    H.index = 2 → r ∉ H → (∃ h : H, χ h ≠ χ (MulAut.conjNormal r h)) →
    let t := fun g : L ≃ₐ[ℚ] L =>
      if hg : g ∈ H then χ ⟨g, hg⟩ + χ (MulAut.conjNormal r (⟨g, hg⟩ : H)) else 0
    (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ g : L ≃ₐ[ℚ] L,
        2 * (g ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          (t g ^ 2 - t (g*g)) * (Complex.I * (Real.sqrt 3 : ℂ))) →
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
              (qExpansion 1 f).coeff p = t σ)

def H2 : Prop :=
  ∀ (G : Type) [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∀ v : Fin 2 → ℂ, v ≠ 0 →
      ∃ σ : G, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v) →
    (let Γ := MonoidHom.range ρ
      ∃ u v : Fin 2 → ℂ, LinearIndependent ℂ ![u, v] ∧ ∀ g : Γ,
      ((∃ z : ℂ, g.val.val.mulVec u = z • u) ∨ (∃ z : ℂ, g.val.val.mulVec u = z • v)) ∧
      ((∃ z : ℂ, g.val.val.mulVec v = z • u) ∨ (∃ z : ℂ, g.val.val.mulVec v = z • v))) →
    ∃ (H : Subgroup G) (_ : H.Normal) (r : G) (χ : H →* ℂ),
      H.index = 2 ∧ r ∉ H ∧ (∃ h : H, χ h ≠ χ (MulAut.conjNormal r h)) ∧
      ∀ g : G, (ρ g).val.trace =
        if hg : g ∈ H then χ ⟨g, hg⟩ + χ (MulAut.conjNormal r (⟨g, hg⟩ : H)) else 0

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro theta induce L _ _ ρ hdet hirr hpair
  obtain ⟨H,hn,r,χ,hindex,hr,hchi,htr⟩ := induce _ ρ hirr hpair
  obtain ⟨h3,h3g⟩ := hdet
  have hform := theta L H r χ hindex hr hchi
  dsimp only at hform
  have ht (g : L ≃ₐ[ℚ] L) :
      2 * (g ⟨Complex.I * (Real.sqrt 3 : ℂ), h3⟩ : ℂ) =
        ((ρ g).val.trace ^ 2 - (ρ (g*g)).val.trace) * (Complex.I * (Real.sqrt 3 : ℂ)) := by
    rw [h3g, map_mul, Units.val_mul]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h := hform ⟨h3,fun g => by rw [← htr, ← htr]; exact ht g⟩
  obtain ⟨M,T,hM,hT,f,he,hf,hq,hp⟩ := h
  refine ⟨M,T,hM,hT,f,he,hf,hq,?_⟩
  intro p hpr hpt P hP hmem hu σ hσ
  rw [htr]
  exact hp p hpr hpt P hP hmem hu σ hσ

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
