import OMAStatements.S_mo_319341
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_319341

theorem OMA.solution : type_of% @OMA.S_mo_319341.main := by
  intro lam hlam
  have pos (k : ℕ) : 0 < 1 + lam k := by linarith [hlam k]
  have coeff (s : ℝ) (u : ℕ → ℝ) (k : ℕ) :
      sobolevInner lam s u (spectralBasis lam s k) =
        (1 + lam k) ^ (s / 2) * u k := by
    unfold sobolevInner
    rw [tsum_eq_single k (fun j hj => by simp [spectralBasis, hj])]
    simp only [spectralBasis, if_pos rfl, if_true]
    calc
      _ = ((1 + lam k) ^ s * (1 + lam k) ^ (-s / 2)) * u k := by ring
      _ = _ := by
        rw [← Real.rpow_add (pos k)]
        rw [show s + -s / 2 = s / 2 by ring]
  refine ⟨?_, ?_, ?_⟩
  · intro s j k
    rw [coeff]
    by_cases h : j = k
    · subst j
      simp only [spectralBasis, if_pos rfl, if_true]
      rw [← Real.rpow_add (pos k), show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
    · simp [spectralBasis, h, Ne.symm h]
  · intro s u
    refine ⟨coeff s u, ?_, ?_⟩
    · unfold sobolevInner at ⊢
      change (∑' k : ℕ, (sobolevInner lam s u (spectralBasis lam s k)) ^ 2) =
        ∑' k : ℕ, (1 + lam k) ^ s * (u k * u k)
      apply congrArg (fun f : ℕ → ℝ => ∑' k, f k)
      funext k
      rw [coeff, mul_pow, ← Real.rpow_two, ← Real.rpow_mul (pos k).le,
        show s / 2 * 2 = s by ring, pow_two (u k)]
    · intro hz
      funext k
      have hk := hz k
      rw [coeff] at hk
      exact (mul_eq_zero.mp hk).resolve_left (Real.rpow_pos_of_pos (pos k) _).ne'
  · intro s₁ s₂ k j
    by_cases h : j = k
    · subst j
      simp only [spectralBasis, if_pos rfl, if_true]
      rw [← Real.rpow_add (pos k), show (s₁ - s₂) / 2 + -s₁ / 2 = -s₂ / 2 by ring]
    · simp [spectralBasis, h]
