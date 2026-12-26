import OMAStatements.S_mo_495512
import Mathlib

open OMA.S_mo_495512

theorem OMA.solution : type_of% @OMA.S_mo_495512.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exactness: eta surjective iff sigma = 0
    intro S N L _ _ _ η σ hex
    constructor
    · intro hsurj y
      exact (hex y).mpr (hsurj y)
    · intro hzero y
      exact (hex y).mp (hzero y)
  · -- (2) Finite cardinality |S| = |ker eta| * |range eta|
    intro S N _ _ _ _ η
    have hmul : η.ker.index * Nat.card η.ker = Nat.card S := AddSubgroup.index_mul_card η.ker
    have hidx : η.ker.index = Nat.card η.range := by
      rw [AddSubgroup.index]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange η).toEquiv
    rw [← Nat.card_eq_fintype_card, ← hmul, hidx, mul_comm]
  · -- (3) Splitting equivalence from right inverse section s
    intro S N _ _ η s hsec
    refine ⟨{
      toFun := fun x => (⟨x - s (η x), by
        change η (x - s (η x)) = 0
        rw [map_sub, hsec, sub_self]⟩, η x)
      invFun := fun p => p.1.val + s p.2
      left_inv := fun x => by simp [sub_add_cancel]
      right_inv := fun ⟨⟨k, hk⟩, y⟩ => by
        change η k = 0 at hk
        apply Prod.ext
        · apply Subtype.ext; simp [map_add, hk, hsec]
        · simp [map_add, hk, hsec]
      map_add' := fun x₁ x₂ => by
        apply Prod.ext
        · apply Subtype.ext; simp [map_add]; abel
        · simp [map_add]
    }⟩
  · -- (4) Pinch-map vanishing puts p in ker eta
    intro S N _ _ η p hp x
    exact ⟨by rw [map_add, hp, add_zero], hp⟩
  · -- (5) Z[Z/2] multiplication, characters, and involution
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
    refine ⟨by simp [mulZZ2], by simp [mulZZ2]; exact ⟨by ring, by ring⟩,
      by simp [mulZZ2]; exact ⟨by ring, by ring⟩, by simp [mulZZ2, epsZZ2]; ring,
      by simp [mulZZ2, chiZZ2]; ring, by simp [epsZZ2, chiZZ2]; ring,
      by simp [epsZZ2, chiZZ2]; ring, rfl⟩
