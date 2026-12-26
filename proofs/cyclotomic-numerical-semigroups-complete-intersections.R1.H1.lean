import OMAReductions.R_cyclotomic_numerical_semigroups_complete_intersections_R1
import Mathlib

-- Proof of cyclotomic-numerical-semigroups-complete-intersections.R1.H1
-- Credit: @zebramaster

/-!
# The Trivial Numerical Semigroup `ℕ` Is a Complete Intersection

We prove `OMA.R_cyclotomic_numerical_semigroups_complete_intersections_R1.H1`:
`IsCompleteIntersection (⊤ : AddSubmonoid ℕ)`.

Since `minGens ⊤ = {1}`, the embedding dimension is `1`, so `embeddingDim ⊤ - 1 = 0`.
The empty family generates the equality congruence on `minGens ⊤ →₀ ℕ`, which coincides with
`AddCon.ker (phi ⊤)` because `phi ⊤` evaluates a finitely supported function at the unique
minimal generator `1`.
-/

namespace OMA.P_cyclotomic_numerical_semigroups_complete_intersections_R1_H1

open OMA.S_cyclotomic_numerical_semigroups_complete_intersections

private lemma addConGen_le_of {M : Type*} [Add M] {r : M → M → Prop} {c : AddCon M}
    (h : ∀ x y, r x y → c x y) : addConGen r ≤ c := by
  intro x y hxy
  induction hxy with
  | of a b hab => exact h a b hab
  | refl a => exact c.refl a
  | symm _ ih => exact c.symm ih
  | trans _ _ ih1 ih2 => exact c.trans ih1 ih2
  | add _ _ ih1 ih2 => exact c.add ih1 ih2

private lemma minGens_top : minGens (⊤ : AddSubmonoid ℕ) = {1} := by
  ext x
  constructor
  · rintro ⟨hxpos, _, hnot⟩
    change x = 1
    by_contra hne
    exact hnot ⟨1, x - 1, by omega, by omega, trivial, trivial, by omega⟩
  · intro hx
    have hx1 : x = 1 := Set.mem_singleton_iff.mp hx
    subst hx1
    refine ⟨by omega, trivial, ?_⟩
    rintro ⟨a, b, ha, hb, _, _, hab⟩
    omega

private lemma embeddingDim_top : embeddingDim (⊤ : AddSubmonoid ℕ) = 1 := by
  unfold embeddingDim
  rw [minGens_top, Set.ncard_singleton]

private theorem top_isCompleteIntersection : IsCompleteIntersection (⊤ : AddSubmonoid ℕ) := by
  have hdim : embeddingDim (⊤ : AddSubmonoid ℕ) - 1 = 0 := by
    rw [embeddingDim_top]
  refine ⟨fun i => Fin.elim0 (hdim ▸ i), ?_⟩
  apply le_antisymm
  · refine addConGen_le_of ?_
    rintro a b ⟨i, _⟩
    exact Fin.elim0 (hdim ▸ i)
  · intro a b hab
    change phi (⊤ : AddSubmonoid ℕ) a = phi (⊤ : AddSubmonoid ℕ) b at hab
    have h1 : (1 : ℕ) ∈ minGens (⊤ : AddSubmonoid ℕ) := by
      rw [minGens_top]
      exact Set.mem_singleton 1
    have hsub : ∀ n : minGens (⊤ : AddSubmonoid ℕ), n = ⟨1, h1⟩ := by
      intro n
      apply Subtype.ext
      have hn : (n : ℕ) ∈ ({1} : Set ℕ) := minGens_top ▸ n.2
      exact Set.mem_singleton_iff.mp hn
    have hphi_eq : ∀ c : minGens (⊤ : AddSubmonoid ℕ) →₀ ℕ, phi (⊤ : AddSubmonoid ℕ) c = c ⟨1, h1⟩ := by
      intro c
      unfold phi
      rw [Finsupp.linearCombination_apply]
      have hsupp : c.support ⊆ {⟨1, h1⟩} := by
        intro n _
        exact Finset.mem_singleton.mpr (hsub n)
      rw [Finsupp.sum, Finset.sum_subset hsupp]
      · simp
      · intro n _ hnot
        simp [Finsupp.notMem_support_iff.mp hnot]
    have hval : a ⟨1, h1⟩ = b ⟨1, h1⟩ := by
      rw [← hphi_eq a, ← hphi_eq b]
      exact hab
    have heq : a = b := by
      ext n
      rw [hsub n]
      exact hval
    rw [heq]
    exact (addConGen _).refl b

end OMA.P_cyclotomic_numerical_semigroups_complete_intersections_R1_H1

theorem OMA.solution : OMA.R_cyclotomic_numerical_semigroups_complete_intersections_R1.H1 :=
  OMA.P_cyclotomic_numerical_semigroups_complete_intersections_R1_H1.top_isCompleteIntersection
