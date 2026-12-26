import OMAStatements.S_mo_461781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461781.main := by
  intro W T _ _ _ q
  have key : ∀ t : T, Nat.card (MulAction.orbit W t) * Nat.card (MulAction.stabilizer W t) = Nat.card W := by
    intro t
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup W t)
  have hq : ∀ t₁ t₂ : T, q t₁ = q t₂ ↔ t₁ ∈ MulAction.orbit W t₂ := by
    intro t₁ t₂
    exact Quotient.eq (r := MulAction.orbitRel W T)
  refine ⟨Quotient.mk_surjective, ?_, ?_⟩
  · intro t₁ t₂
    rw [hq, MulAction.mem_orbit_symm]
    exact Iff.rfl
  · intro t
    refine ⟨?_, key t, ?_, ?_⟩
    · ext s
      exact hq s t
    · intro h
      have h1 := key t
      rw [h, Subgroup.card_bot, mul_one] at h1
      exact h1
    · intro h
      ext s
      constructor
      · rintro ⟨w, rfl⟩
        exact h w
      · intro hs
        rw [Set.mem_singleton_iff.mp hs]
        exact MulAction.mem_orbit_self t
