import OMAStatements.S_mo_40199

namespace OMA.Proof_mo_40199

open OMA.S_mo_40199

lemma dist_shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) (t : ℝ)
    (ht : t ≤ 1) (x y : E) :
    dist (shrink c t x) (shrink c t y) = (1 - t) * dist x y := by
  unfold shrink
  rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

lemma polyLen_shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) (t : ℝ)
    (ht : t ≤ 1) (n : ℕ) (γ : ℕ → E) :
    polyLen n (fun i => shrink c t (γ i)) = (1 - t) * polyLen n γ := by
  unfold polyLen
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => dist_shrink c t ht _ _

lemma polyLen_nonneg {E : Type} [NormedAddCommGroup E] (n : ℕ) (γ : ℕ → E) :
    0 ≤ polyLen n γ :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

end OMA.Proof_mo_40199

open OMA.S_mo_40199 OMA.Proof_mo_40199 in
theorem OMA.solution : type_of% @OMA.S_mo_40199.main := by
  intro E _ _ D c hD hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    exact hD hx hc (by linarith [ht.2]) ht.1 (by ring)
  · intro t ht x y hxy
    have h := dist_shrink c t ht.le x y
    rw [hxy, dist_self] at h
    have h1 : (1 - t) ≠ 0 := by linarith
    rcases mul_eq_zero.mp h.symm with h2 | h2
    · exact absurd h2 h1
    · exact dist_eq_zero.mp h2
  · intro x
    simp [shrink]
  · intro t ht n γ
    exact polyLen_shrink c t ht.2 n γ
  · intro s hs t ht hst n γ
    rw [polyLen_shrink c t ht.2, polyLen_shrink c s hs.2]
    exact mul_le_mul_of_nonneg_right (by linarith) (polyLen_nonneg n γ)
