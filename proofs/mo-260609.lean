import OMAStatements.S_mo_260609
import Mathlib

namespace OMA_Helpers

theorem fin_adj (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (s : Set Ω) (hs : s.Finite) : Module.Finite K (Algebra.adjoin K s) :=
  Module.Finite.iff_fg.mpr
    (fg_adjoin_of_finite hs fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)

theorem exists_fun (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (T : ∀ (A : Type) [CommRing A] [Algebra K A] [Module.Finite K A], Equiv.Perm (A →ₐ[K] Ω))
    (hT : OMA.S_mo_260609.IsNatural K Ω T) :
    ∃ g : Ω → Ω, ∀ (A : Type) [CommRing A] [Algebra K A] [Module.Finite K A]
      (φ : A →ₐ[K] Ω) (a : A), T A φ a = g (φ a) := by
  haveI := fun x : Ω => fin_adj K Ω {x} (Set.finite_singleton x)
  refine ⟨fun x => T (Algebra.adjoin K {x}) (Algebra.adjoin K {x}).val
    ⟨x, Algebra.self_mem_adjoin_singleton K x⟩, ?_⟩
  intro A _ _ _ φ a
  haveI : Module.Finite K φ.range := Module.Finite.of_surjective φ.rangeRestrict.toLinearMap
    φ.rangeRestrict_surjective
  have hle : Algebra.adjoin K {φ a} ≤ φ.range :=
    Algebra.adjoin_le (by rintro _ rfl; exact ⟨a, rfl⟩)
  have h1 := hT A φ.range φ.rangeRestrict φ.range.val
  have h2 := hT (Algebra.adjoin K {φ a}) φ.range (Subalgebra.inclusion hle) φ.range.val
  have e1 : φ.range.val.comp φ.rangeRestrict = φ := by ext; rfl
  have e2 : φ.range.val.comp (Subalgebra.inclusion hle) = (Algebra.adjoin K {φ a}).val := by
    ext; rfl
  rw [e1] at h1
  rw [e2] at h2
  show T A φ a = T (Algebra.adjoin K {φ a}) (Algebra.adjoin K {φ a}).val _
  rw [h1, h2]
  rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_260609.main := by
  intro K Ω _ _ _ _ T
  constructor
  · intro hT
    obtain ⟨g, hg⟩ := OMA_Helpers.exists_fun K Ω T hT
    have key : ∀ x y : Ω, g (x + y) = g x + g y ∧ g (x * y) = g x * g y := by
      intro x y
      haveI := OMA_Helpers.fin_adj K Ω {x, y} (Set.toFinite _)
      have hx : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
      have hy : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
      have h := hg (Algebra.adjoin K {x, y}) (Algebra.adjoin K {x, y}).val
      have h1 := h ⟨x, hx⟩
      have h2 := h ⟨y, hy⟩
      have h3 := h (⟨x, hx⟩ + ⟨y, hy⟩)
      have h4 := h (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_add, h1, h2] at h3
      rw [map_mul, h1, h2] at h4
      exact ⟨h3.symm, h4.symm⟩
    have hc : ∀ k : K, g (algebraMap K Ω k) = algebraMap K Ω k := by
      intro k
      have h := hg K (Algebra.ofId K Ω) k
      exact h.symm.trans ((T K (Algebra.ofId K Ω)).commutes k)
    let s : Ω →ₐ[K] Ω :=
      { toFun := g
        map_one' := by simpa using hc 1
        map_zero' := by simpa using hc 0
        map_add' := fun x y => (key x y).1
        map_mul' := fun x y => (key x y).2
        commutes' := hc }
    refine ⟨AlgEquiv.ofBijective s (Algebra.IsAlgebraic.algHom_bijective s), ?_, ?_⟩
    · intro A _ _ _ φ
      ext a
      exact hg A φ a
    · intro τ hτ
      ext x
      haveI := OMA_Helpers.fin_adj K Ω {x} (Set.finite_singleton x)
      have h1 := hg (Algebra.adjoin K {x}) (Algebra.adjoin K {x}).val
        ⟨x, Algebra.self_mem_adjoin_singleton K x⟩
      rw [hτ] at h1
      exact h1
  · rintro ⟨σ, hσ, -⟩ A B _ _ _ _ _ _ f φ
    rw [hσ, hσ]
    rfl
