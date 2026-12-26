import OMAStatements.S_mo_354144
import Mathlib

open OMA.S_mo_354144

theorem OMA.solution : type_of% @OMA.S_mo_354144.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X X' m D pi
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro I J hIJ x hx
      simp only [stratum, Set.mem_iInter] at hx ⊢
      exact fun i hi => hx i (hIJ hi)
    · intro I J
      ext x
      simp only [stratum, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ i (hi | hi)
        · exact h1 i hi
        · exact h2 i hi
      · intro h
        exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
    · intro I
      ext x
      simp [stratum]
    · ext x
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, stratum, Set.mem_iInter]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨{i}, Finset.singleton_nonempty i, fun j hj => by
          rw [Finset.mem_singleton.mp hj]; exact hi⟩
      · rintro ⟨I, ⟨i, hi⟩, hI⟩
        exact ⟨i, hI i hi⟩
  · intro X X' Y Y' f f' pi phi D U' D0 UY UY' hD hcomm
    have hdisj_iff : D ⊆ U'ᶜ ↔ Disjoint U' D := by
      rw [Set.disjoint_iff]
      constructor
      · rintro h x ⟨hxU, hxD⟩
        exact h hxD hxU
      · intro h x hxD hxU
        exact h ⟨hxU, hxD⟩
    refine ⟨hdisj_iff, ?_, ?_, ?_⟩
    · intro m Dc hD0 hsub I ⟨i, hi⟩
      rw [Set.disjoint_iff]
      rintro x ⟨hxU, hxS⟩
      have hxD : x ∈ D := by
        rw [hD, hD0]
        exact Set.mem_iUnion.mpr ⟨i, by
          simp only [Set.mem_preimage, stratum, Set.mem_iInter] at hxS
          exact hxS i hi⟩
      exact hsub hxD hxU
    · intro hsurj
      exact Set.image_preimage_eq UY' hsurj
    · intro hsubU hsubD himg
      rw [Set.disjoint_iff]
      rintro x ⟨hxU, hxD0⟩
      rw [← himg] at hxU
      obtain ⟨x', hx'pre, rfl⟩ := hxU
      have hx'U' : x' ∈ U' := hsubU hx'pre
      have hx'D : x' ∈ D := by
        rw [hD]
        exact hxD0
      exact hsubD hx'D hx'U'
  · intro a b c M1 M2
    constructor
    · apply AddMonoidHom.ext; intro v; funext i
      change (M2.mulVec (M1.mulVec v)) i = ((M2 * M1).mulVec v) i
      rw [Matrix.mulVec_mulVec]
    · apply AddMonoidHom.ext; intro v; funext i
      change ((1 : Matrix (Fin a) (Fin a) ℕ).mulVec v) i = v i
      rw [Matrix.one_mulVec]
