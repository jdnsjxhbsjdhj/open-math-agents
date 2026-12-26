import OMAStatements.S_mo_110274
import Mathlib

open OMA.S_mo_110274 in
theorem OMA.solution : type_of% @OMA.S_mo_110274.main := by
  intro L _ m hc hd ho
  have mono : ∀ x y z, y ≤ z → m x y ≤ m x z := by
    intro x y z h
    have h1 := hd x {y, z}
    rw [sSup_pair, sup_eq_right.mpr h] at h1
    rw [h1]
    exact le_sSup ⟨y, by simp, rfl⟩
  have kill : ∀ x, m x (bcomp m x) = ⊥ := by
    intro x
    unfold bcomp
    rw [hd, sSup_eq_bot]
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have key : ∀ x z, z ≤ bcomp m x ↔ m x z = ⊥ := by
    intro x z
    constructor
    · intro h
      exact le_bot_iff.mp ((mono x _ _ h).trans (kill x).le)
    · intro h
      exact le_sSup h
  have gal : ∀ x z, z ≤ bcomp m x ↔ x ≤ bcomp m z := by
    intro x z
    rw [key, key, hc]
  have inv : ∀ x, bcomp m (bcomp m x) = x := by
    intro x
    apply le_antisymm
    · apply ho
      intro z hz
      exact le_bot_iff.mp ((mono _ _ _ ((key x z).mpr hz)).trans
        ((hc _ _).trans (kill (bcomp m x))).le)
    · exact (gal _ _).mp le_rfl
  have joins : ∀ S : Set L, bcomp m (sSup S) = sInf (bcomp m '' S) := by
    intro S
    apply eq_of_forall_le_iff
    intro z
    rw [gal, sSup_le_iff, le_sInf_iff, Set.forall_mem_image]
    exact forall₂_congr fun s _ => (gal s z).symm
  refine ⟨kill, inv, joins, ?_⟩
  intro S
  rw [← inv (sSup (bcomp m '' S)), joins, Set.image_image]
  simp [inv]
