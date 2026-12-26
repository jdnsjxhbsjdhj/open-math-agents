import OMAStatements.S_arxiv_2608_14410

open OMA.S_arxiv_2608_14410

namespace OMA.P_arxiv_2608_14410

theorem rodSum_succ {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    rodSum (k.val + 1) f = rodSum k.val f + 2 * f k := by
  classical
  unfold rodSum
  calc
    _ = ∑ i : Fin n, ((if i.val < k.val then f i else -f i) +
        (if i = k then 2 * f k else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = k
      · subst i
        simp
        ring
      · have hval : i.val ≠ k.val := fun e => h (Fin.val_injective e)
        by_cases hlt : i.val < k.val
        · have hs : i.val < k.val + 1 := by omega
          simp [h, hlt, hs]
        · have hs : ¬ i.val < k.val + 1 := by omega
          simp [h, hlt, hs]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem rodSum_difference {n : ℕ} (k : Fin n) (α z : Fin n → ℝ) :
    rodSum k.val (fun i => α i * (z k - z i)) =
      z k * rodSum k.val α - rodSum k.val (fun i => α i * z i) := by
  unfold rodSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < k.val <;> simp [h] <;> ring

end OMA.P_arxiv_2608_14410

open OMA.P_arxiv_2608_14410

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14410.main := by
  intro n α z β k₁ k₂ k
  dsimp only [rodDirection]
  rw [Matrix.det_fin_two_of, rodSum_succ k α, rodSum_succ k (fun i => α i * z i),
    rodSum_succ k (fun i => α i * z i ^ 2), rodSum_difference]
  simp only [div_eq_mul_inv]
  ring
