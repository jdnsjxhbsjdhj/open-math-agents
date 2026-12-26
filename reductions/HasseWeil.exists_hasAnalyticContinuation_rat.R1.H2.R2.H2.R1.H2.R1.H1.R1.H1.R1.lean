import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @drdedge

/-! # Finite generation of the coefficient lattice from a rational structure with bounded denominators -/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-- Rational structure (Shimura, Thm 3.52): the q-expansion of every weight-2 cusp form on
`Γ₀(M)` is a finite `ℂ`-combination of q-expansions of cusp forms with rational coefficients. -/
def H1 : Prop :=
  ∀ M : ℕ, 0 < M → Squarefree M →
    ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∃ r : ℕ, ∃ f : Fin r →
        CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∃ c : Fin r → ℂ,
        (∀ i n, ∃ x : ℚ, (UpperHalfPlane.qExpansion 1 (f i)).coeff n = x) ∧
        ∀ n, (UpperHalfPlane.qExpansion 1 g).coeff n =
          ∑ i, c i * (UpperHalfPlane.qExpansion 1 (f i)).coeff n

/-- Bounded denominators: a weight-2 cusp form on `Γ₀(M)` with rational q-coefficients has
a positive integer multiple with integral q-coefficients. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M → Squarefree M →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    (∀ n, ∃ x : ℚ, (UpperHalfPlane.qExpansion 1 f).coeff n = x) →
    ∃ N : ℕ, 0 < N ∧ ∀ n, ∃ z : ℤ, (N : ℂ) * (UpperHalfPlane.qExpansion 1 f).coeff n = z

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro rat den M hM hsq g _ _
  obtain ⟨r, f, c, hf, hg⟩ := rat M hM hsq g
  choose N hN z hz using fun i => den M hM hsq (f i) (hf i)
  apply Submodule.FG.of_le (Submodule.fg_span (Set.finite_range fun i => c i / (N i : ℂ)))
  rw [Submodule.span_le]
  rintro _ ⟨n, -, rfl⟩
  change (UpperHalfPlane.qExpansion 1 g).coeff n ∈ _
  rw [hg n]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hNi : (N i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hN i).ne'
  have : c i * (UpperHalfPlane.qExpansion 1 (f i)).coeff n = (z i n) • (c i / (N i : ℂ)) := by
    rw [zsmul_eq_mul, ← hz i n]; field_simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
