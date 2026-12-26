import OMAStatements.S_mo_70591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_70591.main := by
  constructor
  · intro R M _ _ _ p F V hFV hVF
    have hpow : ∀ k : ℕ, F ^ k * V ^ k = p ^ k • 1 ∧ V ^ k * F ^ k = p ^ k • 1 := by
      intro k; induction k with
      | zero => simp
      | succ m ih =>
        constructor
        · calc F ^ (m + 1) * V ^ (m + 1) = F ^ m * (F * V) * V ^ m := by
                rw [pow_succ, pow_succ']; simp only [mul_assoc]
            _ = F ^ m * (p • 1) * V ^ m := by rw [hFV]
            _ = p • (F ^ m * V ^ m) := by rw [mul_smul_comm, mul_one, smul_mul_assoc]
            _ = p • (p ^ m • 1) := by rw [ih.1]
            _ = p ^ (m + 1) • 1 := by rw [smul_smul, ← pow_succ']
        · calc V ^ (m + 1) * F ^ (m + 1) = V ^ m * (V * F) * F ^ m := by
                rw [pow_succ, pow_succ']; simp only [mul_assoc]
            _ = V ^ m * (p • 1) * F ^ m := by rw [hVF]
            _ = p • (V ^ m * F ^ m) := by rw [mul_smul_comm, mul_one, smul_mul_assoc]
            _ = p • (p ^ m • 1) := by rw [ih.2]
            _ = p ^ (m + 1) • 1 := by rw [smul_smul, ← pow_succ']
    refine ⟨hpow, fun n hn ↦ ?_, fun hp0 ↦ ?_⟩
    · refine ⟨by rw [(hpow n).1, hn], by rw [(hpow n).2, hn], ?_⟩
      rw [hFV, smul_pow, one_pow, hn]
    · constructor
      · rintro _ ⟨m, rfl⟩
        change (F * V) m = 0
        rw [hFV, hp0]; rfl
      · rintro _ ⟨m, rfl⟩
        change (V * F) m = 0
        rw [hVF, hp0]; rfl
  · intro K M _ _ _ _ F V hker
    rw [hker]
    exact LinearMap.finrank_range_add_finrank_ker F
