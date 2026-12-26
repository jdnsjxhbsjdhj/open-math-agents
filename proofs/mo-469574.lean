import OMAStatements.S_mo_469574
import Mathlib

open OMA.S_mo_469574
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_469574.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Closure of u(n) under commutator bracket
    intro n A B hA hB
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hA, hB, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  · -- (2) Algebraic gauge covariance of curvature
    intro n g dA A₁ A₂
    have hg : g.inv * g.val = 1 := g.inv_mul
    have hmul : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
        (g.val * X * g.inv) * (g.val * Y * g.inv) = g.val * (X * Y) * g.inv := fun X Y => by
      calc (g.val * X * g.inv) * (g.val * Y * g.inv)
          = g.val * X * (g.inv * g.val) * Y * g.inv := by simp only [Matrix.mul_assoc]
        _ = g.val * X * 1 * Y * g.inv := by rw [hg]
        _ = g.val * (X * Y) * g.inv := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul A₁ A₂, hmul A₂ A₁, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  · -- (3) Smooth odd cutoff function f : R -> [-1, 1] with f(x) = 1 for x >= eps
    intro ε hε
    have hsm : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    have hlin1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x / ε) := contDiff_id.div_const ε
    have hlin2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => -x / ε) := contDiff_neg.div_const ε
    refine ⟨(hsm.comp hlin1).sub (hsm.comp hlin2), ?_, ?_, ?_, ?_, ?_⟩
    · intro x; unfold oddCutoff; rw [neg_neg]; ring
    · simp [oddCutoff]
    · intro x
      unfold oddCutoff
      have h1_0 : 0 ≤ Real.smoothTransition (x / ε) := Real.smoothTransition.nonneg _
      have h1_1 : Real.smoothTransition (x / ε) ≤ 1 := Real.smoothTransition.le_one _
      have h2_0 : 0 ≤ Real.smoothTransition (-x / ε) := Real.smoothTransition.nonneg _
      have h2_1 : Real.smoothTransition (-x / ε) ≤ 1 := Real.smoothTransition.le_one _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro x hx
      unfold oddCutoff
      have hge1 : 1 ≤ x / ε := (one_le_div hε).mpr hx
      have hle0 : -x / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      rw [Real.smoothTransition.one_of_one_le hge1,
          Real.smoothTransition.zero_of_nonpos hle0, sub_zero]
    · intro x hx
      unfold oddCutoff
      have hle0 : x / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      have hge1 : 1 ≤ -x / ε := (one_le_div hε).mpr (by linarith)
      rw [Real.smoothTransition.zero_of_nonpos hle0,
          Real.smoothTransition.one_of_one_le hge1, zero_sub]
  · -- (4) Mehta-Seshadri parabolic slope seesaw
    intro dF dQ rF rQ hrF hrQ
    dsimp only
    have hF : (0 : ℝ) < (rF : ℝ) := Nat.cast_pos.mpr (by omega)
    have hQ : (0 : ℝ) < (rQ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hE : (0 : ℝ) < ((rF + rQ : ℕ) : ℝ) := by push_cast; linarith
    have h1 : dF / (rF : ℝ) < (dF + dQ) / ((rF + rQ : ℕ) : ℝ) ↔ dF * (rQ : ℝ) < dQ * (rF : ℝ) := by
      rw [div_lt_div_iff₀ hF hE]; push_cast; constructor <;> intro h <;> linarith
    have h2 : (dF + dQ) / ((rF + rQ : ℕ) : ℝ) < dQ / (rQ : ℝ) ↔ dF * (rQ : ℝ) < dQ * (rF : ℝ) := by
      rw [div_lt_div_iff₀ hE hQ]; push_cast; constructor <;> intro h <;> linarith
    have h3 : dF / (rF : ℝ) < dQ / (rQ : ℝ) ↔ dF * (rQ : ℝ) < dQ * (rF : ℝ) := by
      rw [div_lt_div_iff₀ hF hQ]
    exact ⟨h1.trans h2.symm, h2.trans h3.symm⟩
