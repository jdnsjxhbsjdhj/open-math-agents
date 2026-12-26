import OMAStatements.S_mo_284040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284040.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _
    exact ⟨AddMonoidHom.id A, AddMonoidHom.id A, 1, le_rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩
  · rintro A B _ _ ⟨f, g, n, hn, hgf, hfg⟩
    exact ⟨g, f, n, hn, hfg, hgf⟩
  · rintro A B C _ _ _ ⟨f₁, g₁, n₁, h1, hgf1, hfg1⟩ ⟨f₂, g₂, n₂, h2, hgf2, hfg2⟩
    refine ⟨f₂.comp f₁, g₁.comp g₂, n₂ * n₁, Nat.mul_pos h2 h1, ?_, ?_⟩
    · intro a
      change g₁ (g₂ (f₂ (f₁ a))) = (n₂ * n₁) • a
      rw [hgf2, map_nsmul, hgf1, mul_smul]
    · intro c
      change f₂ (f₁ (g₁ (g₂ c))) = (n₂ * n₁) • c
      rw [hfg1, map_nsmul, hfg2, mul_comm, mul_smul]
  · intro A B _ _ f g n m hgf hcop a hm hfa
    have hn : n • a = 0 := by rw [← hgf a, hfa, map_zero]
    have hbez : (1 : ℤ) = (n : ℤ) * Int.gcdA n m + (m : ℤ) * Int.gcdB n m := by
      have hg := Int.gcd_eq_gcd_ab (n : ℤ) (m : ℤ)
      have hgcd : Int.gcd (n : ℤ) (m : ℤ) = 1 := by
        simpa [Int.gcd_natCast_natCast] using hcop.gcd_eq_one
      rw [hgcd] at hg
      exact_mod_cast hg
    calc a = (1 : ℤ) • a := (one_zsmul a).symm
      _ = ((n : ℤ) * Int.gcdA n m + (m : ℤ) * Int.gcdB n m) • a := by rw [← hbez]
      _ = Int.gcdA n m • ((n : ℤ) • a) + Int.gcdB n m • ((m : ℤ) • a) := by
          rw [add_zsmul, mul_comm (n : ℤ), mul_comm (m : ℤ), mul_smul, mul_smul]
      _ = 0 := by rw [natCast_zsmul, natCast_zsmul, hn, hm, zsmul_zero, zsmul_zero, add_zero]
