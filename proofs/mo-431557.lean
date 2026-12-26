import OMAStatements.S_mo_431557

open OMA.S_mo_431557

open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_431557.main := by
  intro R A _ _ _ _ x D hd
  let B := Algebra.adjoin R ({x} : Set A)
  have test (N : Submodule R A) : B.toSubmodule ≤ N ↔ ∀ n : ℕ, x ^ n ∈ N := by
    unfold B
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, span_le]
    constructor
    · exact fun h n => h ⟨n, rfl⟩
    · rintro h _ ⟨n,rfl⟩
      exact h n
  constructor
  · intro hx
    have hf : Module.Finite R B := Algebra.finite_adjoin_simple_of_isIntegral hx
    have fg : B.toSubmodule.FG := Module.Finite.iff_fg.mp hf
    obtain ⟨t, ht⟩ := fg
    have leD := (test (span R D)).mpr hd
    rw [← ht, span_le] at leD
    obtain ⟨s, hs, hts⟩ := subset_span_finite_of_subset_span leD
    refine ⟨s, hs, (test _).mp ?_⟩
    rw [← ht, span_le]
    exact hts
  · rintro ⟨s, _, hs⟩
    have := isNoetherian_span_of_finite R s.finite_toSet
    exact isIntegral_of_submodule_noetherian B (isNoetherian_of_le ((test _).mpr hs))
      x (Algebra.subset_adjoin (Set.mem_singleton x))
