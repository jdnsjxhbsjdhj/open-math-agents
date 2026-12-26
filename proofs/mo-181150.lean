import OMAStatements.S_mo_181150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181150.main := by
  intro A K _ _ _ B hsym
  have hscale : ∀ (n : ℤ) (x : A), B (n • x) (n • x) = (n : K) ^ 2 * B x x := by
    intro n x
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, AddMonoidHom.zsmul_apply, zsmul_eq_mul]
    ring
  have htor : ∀ (n : ℕ) (x : A), 0 < n → n • x = 0 → (∀ y : A, B x y = 0) ∧ B x x = 0 := by
    intro n x hn hx
    have hrad : ∀ y : A, B x y = 0 := fun y ↦ by
      have h0 : (n : K) * B x y = 0 := by
        rw [← nsmul_eq_mul, ← AddMonoidHom.nsmul_apply, ← map_nsmul, hx, map_zero,
          AddMonoidHom.zero_apply]
      exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    exact ⟨hrad, hrad x⟩
  refine ⟨hscale, ?_, htor, ?_⟩
  · intro x y
    simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, hsym y x]
    ring
  · intro hker x hnt
    have hne : B x x ≠ 0 := by
      intro h0
      obtain ⟨n, hn, hnx⟩ := hker x h0
      exact hnt n hn hnx
    refine ⟨hne, fun m ↦ ?_⟩
    rw [hscale m x, mul_eq_zero]
    simp [hne]
