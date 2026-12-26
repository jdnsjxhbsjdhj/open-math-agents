import OMAStatements.S_mo_272722
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272722.main := by
  intro R _ _ _ η s
  have hne : η ≠ s := by
    intro h
    exact IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal h).symm
  have hall : ∀ p : PrimeSpectrum R, p = η ∨ p = s := by
    intro p
    by_cases hp : p.asIdeal = ⊥
    · exact Or.inl (PrimeSpectrum.ext hp)
    · exact Or.inr (PrimeSpectrum.ext
        (IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal hp)))
  have hs : IsClosed ({s} : Set (PrimeSpectrum R)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).2 (IsLocalRing.maximalIdeal.isMaximal R)
  refine ⟨hne, hall, hs, ?_, ?_⟩
  · have h : ({η} : Set (PrimeSpectrum R)) = {s}ᶜ := by
      ext p
      simp only [Set.mem_singleton_iff, Set.mem_compl_iff]
      constructor
      · rintro rfl
        exact hne
      · intro h
        exact (hall p).resolve_right h
    rw [h]
    exact hs.isOpen_compl
  · rw [PrimeSpectrum.closure_singleton]
    ext p
    simp [η]
