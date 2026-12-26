import OMAStatements.S_mo_436282
import Mathlib

open OMA.S_mo_436282 Real Finset in
theorem OMA.solution : type_of% @OMA.S_mo_436282.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n s₀ s₁ θ ξ
    unfold besselWt
    have hb : 0 < 1 + ∑ i : Fin n, (ξ i) ^ 2 := by positivity
    rw [← rpow_mul hb.le, ← rpow_mul hb.le, ← rpow_add hb]
    congr 1; ring
  · intro m w a s₀ s₁ θ hw h0 h1
    have hn : ∀ (s : ℝ) k, 0 ≤ w k ^ s * a k ^ 2 := fun s k => by have := hw k; positivity
    have key : ∀ k, w k ^ ((1 - θ) * s₀ + θ * s₁) * (a k) ^ 2
        = (w k ^ s₀ * (a k) ^ 2) ^ (1 - θ) * (w k ^ s₁ * (a k) ^ 2) ^ θ := by
      intro k
      have hk := (hw k).le
      have ha := sq_nonneg (a k)
      rw [mul_rpow (rpow_nonneg hk _) ha, mul_rpow (rpow_nonneg hk _) ha,
        ← rpow_mul hk, ← rpow_mul hk, rpow_add (hw k), mul_mul_mul_comm,
        ← rpow_add' ha (by linarith), mul_comm s₀, mul_comm s₁]
      simp
    have := inner_le_Lp_mul_Lq_of_nonneg univ (p := (1 - θ)⁻¹) (q := θ⁻¹)
      (f := fun k => (w k ^ s₀ * a k ^ 2) ^ (1 - θ)) (g := fun k => (w k ^ s₁ * a k ^ 2) ^ θ)
      (holderConjugate_iff.2 ⟨one_lt_inv_iff₀.2 ⟨by linarith, by linarith⟩, by simp⟩)
      (fun k _ => rpow_nonneg (hn _ k) _) (fun k _ => rpow_nonneg (hn _ k) _)
    simp only [fun s k => rpow_rpow_inv (hn s k) (sub_pos.2 h1).ne',
      fun s k => rpow_rpow_inv (hn s k) h0.ne', one_div, inv_inv] at this
    simp only [key]
    exact this
  · intro m a M θ ha haM hM h0 h1
    have hθ : 0 < 1 / θ - 1 := by rw [sub_pos, lt_div_iff₀ h0]; linarith
    have h1' : ∑ k : Fin m, (a k) ^ (1 / θ) ≤ M ^ (1 / θ - 1) * ∑ k : Fin m, a k := by
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      have : (a k) ^ (1 / θ) = (a k) ^ (1 / θ - 1) * a k := by
        rw [← rpow_add_one' (ha k) (by linarith)]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow (ha k) (haM k) hθ.le) (ha k)
    refine ⟨h1', (rpow_le_rpow (sum_nonneg fun k _ => rpow_nonneg (ha k) _) h1' h0.le).trans_eq ?_⟩
    rw [mul_rpow (rpow_nonneg hM _) (sum_nonneg fun k _ => ha k), ← rpow_mul hM,
      show (1 / θ - 1) * θ = 1 - θ by field_simp, mul_comm]
  · intro n m s₀ s₁ ξ w a h hw
    exact ⟨rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg _)) (by linarith),
      sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (hw k) h) (sq_nonneg _)⟩
