import OMAStatements.S_mo_476720
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476720.main := by
  constructor
  · dsimp only
    let ι : ZMod 2 →+ ZMod 4 :=
      { toFun := fun x ↦ (2 * x.val : ZMod 4), map_zero' := by decide, map_add' := by decide }
    let π : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
    refine ⟨?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · have hι0 : ι 0 = 0 := map_zero ι
      have hι1 : ι 1 = 2 := by change (2 * (1 : ZMod 2).val : ZMod 4) = 2; rw [ZMod.val_one]; norm_num
      have hπ1 : π 1 ≠ 0 := by change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 1 ≠ 0; simp [map_one]
      have hπ2 : π 2 = 0 := by
        change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0
        rw [map_ofNat]; exact ZMod.natCast_self 2
      have hπ3 : π 3 ≠ 0 := by
        change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 3 ≠ 0
        rw [map_ofNat]; decide
      have hcases2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h01 : (0 : ZMod 4) ≠ 1 := by decide
      have h21 : (2 : ZMod 4) ≠ 1 := by decide
      have h03 : (0 : ZMod 4) ≠ 3 := by decide
      have h23 : (2 : ZMod 4) ≠ 3 := by decide
      ext x
      fin_cases x
      · exact ⟨fun _ ↦ map_zero π, fun _ ↦ ⟨0, hι0⟩⟩
      · constructor
        · rintro ⟨a, ha⟩
          rcases hcases2 a with rfl | rfl
          · rw [hι0] at ha; exact absurd ha h01
          · rw [hι1] at ha; exact absurd ha h21
        · exact fun h ↦ absurd h hπ1
      · exact ⟨fun _ ↦ hπ2, fun _ ↦ ⟨1, hι1⟩⟩
      · constructor
        · rintro ⟨a, ha⟩
          rcases hcases2 a with rfl | rfl
          · rw [hι0] at ha; exact absurd ha h03
          · rw [hι1] at ha; exact absurd ha h23
        · exact fun h ↦ absurd h hπ3
    · rintro ⟨s, hs⟩
      have h1 : π (s 1) = 1 := congrArg (fun f : ZMod 2 →+ ZMod 2 ↦ f 1) hs
      have h2 : s 1 + s 1 = 0 :=
        calc s 1 + s 1 = s (1 + 1) := (map_add s 1 1).symm
          _ = s 0 := congrArg s (by decide)
          _ = 0 := map_zero s
      have h11 : (1 : ZMod 4) + 1 ≠ 0 := by decide
      have h33 : (3 : ZMod 4) + 3 ≠ 0 := by decide
      have hcases : s 1 = 0 ∨ s 1 = 2 := by
        generalize s 1 = y at h2 ⊢
        fin_cases y
        · exact Or.inl rfl
        · exact absurd h2 h11
        · exact Or.inr rfl
        · exact absurd h2 h33
      have hπ0 : π 0 = 0 := map_zero π
      have hπ2 : π 2 = 0 := by
        change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0
        rw [map_ofNat]; exact ZMod.natCast_self 2
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      rcases hcases with h | h
      · rw [h, hπ0] at h1; exact absurd h1 h01
      · rw [h, hπ2] at h1; exact absurd h1 h01
  · intro R _ _ _
    dsimp only
    intro x
    change x ^ 2 - x = 0 ↔ x = 0 ∨ x = 1
    rw [show x ^ 2 - x = x * (x - 1) by ring, mul_eq_zero, sub_eq_zero]
