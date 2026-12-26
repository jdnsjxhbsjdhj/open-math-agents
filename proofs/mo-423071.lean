import OMAStatements.S_mo_423071
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_423071

theorem cext {W H : Type*} [Group W] [Group H] {σ : W →* MulAut H}
    {a b : Cocycle W H σ} (h : ∀ w, a.toFun w = b.toFun w) : a = b := by
  cases a; cases b
  congr
  exact funext h

end OMA_Helpers

open OMA.S_mo_423071 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_423071.main := by
  intro W H _ _ σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    apply cext
    intro w
    simp [coboundaryAct]
  · intro g₁ g₂ c
    apply cext
    intro w
    simp [coboundaryAct, mul_assoc]
  · intro P _ hP σbar infl
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      apply cext
      intro w
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
      exact congrFun (congrArg Cocycle.toFun hab) w
    · intro g c
      apply cext
      intro w
      rfl
    · ext c
      constructor
      · rintro ⟨d, rfl⟩ p hp
        have h1 : d.toFun 1 = 1 := by
          have h := d.map_mul' 1 1
          simpa using h
        change d.toFun (QuotientGroup.mk p) = 1
        rw [(QuotientGroup.eq_one_iff p).2 hp, h1]
      · intro hc
        have key : ∀ a b : W, (QuotientGroup.leftRel P) a b → c.toFun a = c.toFun b := by
          intro a b hab
          have hm := QuotientGroup.leftRel_apply.1 hab
          have h := c.map_mul' a (a⁻¹ * b)
          rw [hc _ hm, map_one, mul_one, mul_inv_cancel_left] at h
          exact h.symm
        refine ⟨⟨fun q => Quotient.lift c.toFun key q, ?_⟩, ?_⟩
        · intro x y
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
          obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
          exact c.map_mul' x y
        · apply cext
          intro w
          rfl
  · intro K _ n g c w
    change Matrix.trace ((g * c.toFun w * g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K)).val = _
    rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, inv_mul_cancel_left]
