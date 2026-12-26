import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Credit: @drdedge

/-! # Rational structure from Galois stability, a Sturm bound and descent for subspaces -/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-- Galois stability (Shimura, Thm 3.52 / q-expansion principle): applying a field
automorphism of ℂ to the q-coefficients of a weight-2 cusp form on Γ₀(M) gives the
q-coefficients of another such cusp form. -/
def H1 : Prop :=
  ∀ M : ℕ, 0 < M → Squarefree M →
    ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∀ σ : ℂ ≃+* ℂ,
    ∃ h : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n, (UpperHalfPlane.qExpansion 1 h).coeff n = σ ((UpperHalfPlane.qExpansion 1 g).coeff n)

/-- Sturm-type bound: a cusp form whose first coefficients agree with those of a
ℂ-combination of cusp forms agrees with it in every coefficient. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M → Squarefree M → ∃ B : ℕ,
    ∀ r : ℕ, ∀ f : Fin r → CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∀ c : Fin r → ℂ, ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      (∀ n ≤ B, (UpperHalfPlane.qExpansion 1 g).coeff n =
        ∑ i, c i * (UpperHalfPlane.qExpansion 1 (f i)).coeff n) →
      ∀ n, (UpperHalfPlane.qExpansion 1 g).coeff n =
        ∑ i, c i * (UpperHalfPlane.qExpansion 1 (f i)).coeff n

/-- Descent for subspaces: a subspace of ℂⁿ stable under every field automorphism of ℂ
is spanned by finitely many of its vectors whose entries are fixed by every automorphism. -/
def H3 : Prop :=
  ∀ n : ℕ, ∀ W : Submodule ℂ (Fin n → ℂ),
    (∀ σ : ℂ ≃+* ℂ, ∀ w ∈ W, (fun j => σ (w j)) ∈ W) →
    ∃ r : ℕ, ∃ u : Fin r → Fin n → ℂ, (∀ i, u i ∈ W) ∧
      (∀ i j, ∀ σ : ℂ ≃+* ℂ, σ (u i j) = u i j) ∧
      ∀ w ∈ W, ∃ c : Fin r → ℂ, ∀ j, w j = ∑ i, c i * u i j

/-- The fixed field of all automorphisms of ℂ is ℚ. -/
def H4 : Prop :=
  ∀ z : ℂ, (∀ σ : ℂ ≃+* ℂ, σ z = z) → ∃ q : ℚ, z = q

private lemma coeff_add {M : ℕ} (f g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (f + g)).coeff n =
      (UpperHalfPlane.qExpansion 1 f).coeff n + (UpperHalfPlane.qExpansion 1 g).coeff n := by
  rw [ModularForm.qExpansion_add one_pos (by simp) f g, map_add]

private lemma coeff_smul {M : ℕ} (a : ℂ) (f : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (a • f)).coeff n =
      a * (UpperHalfPlane.qExpansion 1 f).coeff n := by
  rw [ModularForm.qExpansion_smul one_pos (by simp) a f,
    PowerSeries.coeff_smul, smul_eq_mul]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hA hS hD hF M hM hsq g
  obtain ⟨B, hB⟩ := hS M hM hsq
  let τ : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 →ₗ[ℂ] (Fin (B + 1) → ℂ) :=
    { toFun := fun f j => (UpperHalfPlane.qExpansion 1 f).coeff j
      map_add' := fun f g => funext fun j => coeff_add f g j
      map_smul' := fun a f => funext fun j => coeff_smul a f j }
  have hτ (f : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (j : Fin (B + 1)) : τ f j = (UpperHalfPlane.qExpansion 1 f).coeff j := rfl
  obtain ⟨r, u, huW, hfix, hspan⟩ := hD (B + 1) (LinearMap.range τ) (by
    rintro σ _ ⟨f, rfl⟩
    obtain ⟨h, hh⟩ := hA M hM hsq f σ
    exact ⟨h, funext fun j => by rw [hτ, hh, hτ]⟩)
  choose h hh using huW
  obtain ⟨c, hc⟩ := hspan (τ g) ⟨g, rfl⟩
  refine ⟨r, h, c, fun i n => hF _ fun σ => ?_, hB r h c g fun m hm => ?_⟩
  · obtain ⟨h', hh'⟩ := hA M hM hsq (h i) σ
    have key := hB 1 (fun _ => h i) (fun _ => 1) h' (fun m hm => by
      have := congrFun (hh i) ⟨m, Nat.lt_succ_of_le hm⟩
      rw [hτ] at this
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
      rw [hh' m, this, hfix])
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at key
    rw [← hh' n, key n]
  · have := hc ⟨m, Nat.lt_succ_of_le hm⟩
    simp only [hτ, ← hh] at this
    exact this

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1