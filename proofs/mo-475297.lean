import OMAStatements.S_mo_475297
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475297.main := by
  classical
  intro S eqv five e he a b ha hb
  have key : ∀ c : S, Function.Surjective
      (fun i : ℕ => if i = Nat.sqrt i * Nat.sqrt i then e (Nat.sqrt i) else c) := by
    intro c s
    obtain ⟨k, hk⟩ := he s
    refine ⟨k * k, ?_⟩
    simp [Nat.sqrt_eq, hk]
  refine ⟨_, _, key a, key b, ?_⟩
  intro n
  refine ⟨(Finset.range n).image (fun k => k * k), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro i hi hE
    have h : ¬ i = Nat.sqrt i * Nat.sqrt i := by
      intro h
      apply hE
      refine Finset.mem_image.mpr ⟨Nat.sqrt i, ?_, h.symm⟩
      exact Finset.mem_range.mpr (Nat.sqrt_lt'.mpr hi)
    rw [if_neg h, if_neg h]
    exact ⟨ha, hb⟩
