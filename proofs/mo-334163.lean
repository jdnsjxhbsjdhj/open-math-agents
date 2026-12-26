import OMAStatements.S_mo_334163
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334163.main := by
  constructor
  · intro V W _ _ _ _ pull KX B KY BY MY hinj hcbf ⟨n, hn, h0⟩
    have hKXB : KX + B = 0 := by
      have h1 : (n : ℚ) • (KX + B) = 0 := by rwa [Nat.cast_smul_eq_nsmul]
      have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      exact (smul_eq_zero.mp h1).resolve_left hne
    have hsum0 : KY + BY + MY = 0 := hinj (by rw [← hcbf, hKXB, map_zero])
    have hMY : MY = -(KY + BY) := eq_neg_of_add_eq_zero_right hsum0
    refine ⟨hMY, by rw [hMY, neg_eq_zero], fun hne hM0 ↦ hne (by rwa [hMY, neg_eq_zero] at hM0)⟩
  · intro degBY hlt
    dsimp only
    exact ⟨by linarith, by linarith⟩
