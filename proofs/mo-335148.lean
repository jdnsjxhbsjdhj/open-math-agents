import OMAStatements.S_mo_335148
import Mathlib

open OMA.S_mo_335148

theorem OMA.solution : type_of% @OMA.S_mo_335148.main := by
  have htors : ∀ (Pic : Type _) [AddCommGroup Pic] (r : ℕ) (omega L0 : Pic),
      L0 ∈ rSpinFiber r omega → Nonempty (rTorsion Pic r ≃ rSpinFiber r omega) := by
    intro Pic _ r omega L0 hL0
    have hmem : ∀ T : rTorsion Pic r, L0 + T.1 ∈ rSpinFiber r omega := fun T => by
      change r • (L0 + T.1) = omega
      rw [smul_add, hL0, T.2, add_zero]
    have hinv : ∀ L : rSpinFiber r omega, L.1 - L0 ∈ rTorsion Pic r := fun L => by
      change r • (L.1 - L0) = 0
      rw [smul_sub, L.2, hL0, sub_self]
    refine ⟨{ toFun := fun T => ⟨L0 + T.1, hmem T⟩
              invFun := fun L => ⟨L.1 - L0, hinv L⟩
              left_inv := fun T => Subtype.ext (add_sub_cancel_left L0 T.1)
              right_inv := fun L => Subtype.ext (add_sub_cancel L0 L.1) }⟩
  refine ⟨?_, ?_, htors, ?_⟩
  · intro g n
    constructor
    · omega
    · intro h; omega
  · intro g
    constructor
    · rintro ⟨d, hd⟩; omega
    · intro hg
      refine ⟨(2 * (g : ℤ) - 2) / 3, by omega⟩
  · intro Pic _ g r _ omega L0 hL0 ⟨e⟩
    obtain ⟨et⟩ := htors Pic r omega L0 hL0
    rw [Nat.card_congr (et.symm.trans e), Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
