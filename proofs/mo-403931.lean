import OMAStatements.S_mo_403931
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_403931 Matrix

lemma energy (n : ℕ) (U : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ))
    (q p : ℝ → Fin n → ℝ) (hU : ∀ x, HasFDerivAt U (dotCLM (g x)) x)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-g (q t)) t) (t : ℝ) :
    U (q t) + (1 / 2 : ℝ) * ∑ i : Fin n, (p t i) ^ 2 =
      U (q 0) + (1 / 2 : ℝ) * ∑ i : Fin n, (p 0 i) ^ 2 := by
  have key : ∀ s, HasDerivAt
      (fun s => U (q s) + (1 / 2 : ℝ) * ∑ i : Fin n, (p s i) ^ 2) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => U (q s)) (dotCLM (g (q s)) (p s)) s :=
      (hU (q s)).comp_hasDerivAt s (hq s)
    have h2 : HasDerivAt (fun s => ∑ i : Fin n, (p s i) ^ 2)
        (∑ i : Fin n, 2 * p s i * (-g (q s) i)) s := by
      apply HasDerivAt.fun_sum
      intro i _
      have h3 := ((hasDerivAt_pi.1 (hp s)) i).fun_pow 2
      simpa using h3
    refine (h1.fun_add (h2.const_mul (1 / 2 : ℝ))).congr_deriv ?_
    have h5 : dotCLM (g (q s)) (p s) = ∑ i : Fin n, g (q s) i * p s i := by
      simp [dotCLM]
    rw [h5, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    ring
  exact is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt)
    (fun s => (key s).deriv) t 0

lemma flip_step {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    leapfrog g ε (momFlip (leapfrog g ε x)) = momFlip x := by
  obtain ⟨q, p⟩ := x
  have h : q + ε • (p - (ε / 2) • g q) + ε • (-(p - (ε / 2) • g q -
      (ε / 2) • g (q + ε • (p - (ε / 2) • g q))) -
      (ε / 2) • g (q + ε • (p - (ε / 2) • g q))) = q := by
    module
  simp only [leapfrog, kick, drift, momFlip, h]
  refine Prod.ext rfl ?_
  dsimp only
  module

lemma flip_iter {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ) (L : ℕ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    (leapfrog g ε)^[L] (momFlip ((leapfrog g ε)^[L] x)) = momFlip x := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [Function.iterate_succ_apply' _ L x, Function.iterate_succ_apply, flip_step, ih]

lemma kick_symp {n : ℕ} (h : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.transpose = H) :
    (kickMat h H).transpose * stdJ n * kickMat h H = stdJ n := by
  simp [kickMat, stdJ, fromBlocks_transpose, fromBlocks_multiply, hH]

lemma drift_symp (n : ℕ) (ε : ℝ) :
    (driftMat n ε).transpose * stdJ n * driftMat n ε = stdJ n := by
  simp [driftMat, stdJ, fromBlocks_transpose, fromBlocks_multiply]

lemma symp_mul {n : ℕ} {A B J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.transpose * J * A = J) (hB : B.transpose * J * B = J) :
    (A * B).transpose * J * (A * B) = J := by
  calc (A * B).transpose * J * (A * B) = B.transpose * (A.transpose * J * A) * B := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = J := by rw [hA, hB]

lemma mh (a b : ℝ) : Real.exp (-a) * min 1 (Real.exp (a - b)) =
    min (Real.exp (-a)) (Real.exp (-b)) := by
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
  congr 2
  ring

end OMA_Helpers

open OMA.S_mo_403931 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_403931.main := by
  refine ⟨energy, ?_, ?_, ?_⟩
  · intro n g ε L qp
    simp only [Function.comp_apply, flip_iter]
    simp [momFlip]
  · intro n ε H₁ H₂ h₁ h₂
    refine ⟨symp_mul (symp_mul (kick_symp _ _ h₂) (drift_symp n ε)) (kick_symp _ _ h₁), ?_⟩
    simp [leapfrogMat, kickMat, driftMat, Matrix.det_mul]
  · intro X H T hT x
    simp only [mhAccept, hT, mh]
    exact min_comm _ _
