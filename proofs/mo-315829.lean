import OMAStatements.S_mo_315829
import Mathlib

namespace OMA_Helpers

theorem order_div {A : Type*} [AddCommGroup A] (x : A) (m ν : ℕ) (hm : 0 < m) (hν : 0 < ν)
    (h : ν ∣ m) (hx : addOrderOf x = m) : addOrderOf (ν • x) = m / ν := by
  rw [addOrderOf_nsmul' x hν.ne', hx, Nat.gcd_eq_right h]

theorem range_eq (m ν : ℕ) :
    (OMA.S_mo_315829.mulByHom m ν).range = AddSubgroup.zmultiples (ν • (1 : ZMod m)) := by
  ext y
  rw [AddSubgroup.mem_zmultiples_iff, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨k, by simp [OMA.S_mo_315829.mulByHom, mul_comm]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ZMod m), by simp [OMA.S_mo_315829.mulByHom, mul_comm]⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_315829.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m ν hm hν h φ
    have hr : Nat.card φ.range = m / ν := by
      change Nat.card (OMA.S_mo_315829.mulByHom m ν).range = _
      rw [OMA_Helpers.range_eq, Nat.card_zmultiples]
      exact OMA_Helpers.order_div _ m ν hm hν h (ZMod.addOrderOf_one m)
    have hmul : Nat.card φ.ker * Nat.card φ.range = m := by
      have := AddSubgroup.card_mul_index φ.ker
      rwa [AddSubgroup.index_ker, Nat.card_zmod] at this
    refine ⟨?_, hr, hmul, ?_⟩
    · rw [hr] at hmul
      have h1 : ν * (m / ν) = m := Nat.mul_div_cancel' h
      exact Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd hm h) hν) (hmul.trans h1.symm)
    · have hc : IsAddCyclic φ.range := inferInstance
      rw [← hr]
      exact ⟨(zmodAddCyclicAddEquiv hc).symm⟩
  · intro A _ x m ν hm hν h hx
    exact OMA_Helpers.order_div x m ν hm hν h hx
  · intro A B _ _ x m ν hm hν h hx
    rw [Prod.addOrderOf_mk, addOrderOf_zero, Nat.lcm_one_left]
    exact OMA_Helpers.order_div x m ν hm hν h hx
