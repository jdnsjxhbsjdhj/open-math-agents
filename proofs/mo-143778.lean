import OMAStatements.S_mo_143778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143778.main := by
  intro G _ H T hH hT hsup
  have key : ∀ g : G, ∃ t ∈ T, (g : G ⧸ H) = (t : G ⧸ H) := by
    intro g
    have hg : g ∈ ((T ⊔ H : Subgroup G) : Set G) := by
      rw [sup_comm, hsup]
      trivial
    rw [Subgroup.mul_normal] at hg
    obtain ⟨t, ht, h, hh, rfl⟩ := Set.mem_mul.mp hg
    refine ⟨t, ht, ?_⟩
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h).mpr hh, mul_one]
  have hle : commutator G ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨s, hs, has⟩ := key a
    obtain ⟨t, ht, hbt⟩ := key b
    rw [← QuotientGroup.eq_one_iff, commutatorElement_def]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, has, hbt]
    rw [← QuotientGroup.mk_mul, hT s hs t ht, QuotientGroup.mk_mul]
    group
  exact ⟨hle, fun h => le_antisymm h hle⟩
