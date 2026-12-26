import OMAStatements.S_mo_3840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_3840.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro B W E _ _ _ src dst
    classical
    constructor
    · let e1 : E ≃ Σ b : B, {e : E // src e = b} :=
        { toFun := fun e ↦ ⟨src e, ⟨e, rfl⟩⟩
          invFun := fun p ↦ p.2.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨b, ⟨e, he⟩⟩ ↦ by subst he; rfl }
      rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun b _ ↦ Nat.card_eq_fintype_card
    · let e2 : E ≃ Σ w : W, {e : E // dst e = w} :=
        { toFun := fun e ↦ ⟨dst e, ⟨e, rfl⟩⟩
          invFun := fun p ↦ p.2.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨w, ⟨e, he⟩⟩ ↦ by subst he; rfl }
      rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun w _ ↦ Nat.card_eq_fintype_card
  · intro b w e f hf heul; omega
  · intro G X P _ _ _ inv hinv x
    constructor
    · have eorb : MulAction.orbit G x ≃ G ⧸ MulAction.stabilizer G x :=
        MulAction.orbitEquivQuotientStabilizer G x
      rw [Nat.card_congr eorb]
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G x)
      exact hlag.symm
    · rintro y ⟨g, rfl⟩
      exact hinv g x
