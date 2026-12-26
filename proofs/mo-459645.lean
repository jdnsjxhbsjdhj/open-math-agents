import OMAStatements.S_mo_459645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_459645.main := by
  refine ⟨⟨RingEquiv.piCongrLeft (fun _ => ℂ)
    (Fintype.equivOfCardEq (by simp [ZMod.card]) : ZMod 4 ≃ ZMod 2 × ZMod 2)⟩, ?_⟩
  rintro ⟨e, he⟩
  have hadd : ∀ x y, e (x + y) = e x + e y := by
    intro x y
    by_contra hne
    have h := he (fun z => if z = e x + e y then 1 else 0) x y
    simp [hne] at h
  have h0 : e 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hk : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
  have h1 := hadd (e.symm 1) (e.symm 1)
  rw [hk, h0, Equiv.apply_symm_apply] at h1
  exact absurd h1 (by decide)
