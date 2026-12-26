import OMAStatements.S_mo_25328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_25328.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have hx : x ^ 2 ≤ 1 := by nlinarith
      have hy : y ^ 2 ≤ 1 := by nlinarith
      have hx' : x = 0 ∨ x = 1 ∨ x = -1 := by have : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
      have hy' : y = 0 ∨ y = 1 ∨ y = -1 := by have : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · intro D x y hD
    constructor
    · intro h
      have hy0 : y = 0 := by nlinarith
      subst hy0
      have hx2 : x ^ 2 = 1 := by linarith
      exact (sq_eq_one_iff.mp hx2).elim (fun hx ↦ Or.inl ⟨hx, rfl⟩) (fun hx ↦ Or.inr ⟨hx, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · intro D x y hD hlt
    by_contra hy
    have hy1 : 1 ≤ y ^ 2 := by rcases lt_or_gt_of_ne hy with h | h <;> nlinarith
    nlinarith [sq_nonneg x]
  · intro p D r hp hp2 hndvd hr
    refine ⟨by simpa [neg_sq] using hr, ?_⟩
    intro heq
    let : Fact p.Prime := ⟨hp⟩
    have h2r : (2 : ZMod p) * r = 0 := by linear_combination heq
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h0
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
    have hr0 : r = 0 := (mul_eq_zero.mp h2r).resolve_left h2ne
    rw [hr0, zero_pow (by decide : 2 ≠ 0), zero_add] at hr
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hr)
