import OMAStatements.S_mo_123022

open MeasureTheory Metric
open scoped ENNReal BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_123022.main := by
  refine ⟨⟨by decide, ?_⟩, ?_, ?_, by simp⟩
  · intro n hn
    have h : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    linarith
  · intro k x hx hd
    let E := EuclideanSpace ℝ (Fin 3)
    let c : Option (Fin k) → E := fun i => i.elim 0 x
    let B : Option (Fin k) → Set E := fun i => ball (c i) 1
    have sep : Pairwise (fun i j => 2 ≤ dist (c i) (c j)) := by
      intro i j hij
      cases i with
      | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some j =>
          change 2 ≤ dist (0 : E) (x j)
          rw [dist_comm, dist_eq_norm, sub_zero, hx j]
      | some i =>
        cases j with
        | none => simpa [c, dist_eq_norm] using (hx i).ge
        | some j =>
          change 2 ≤ dist (x i) (x j)
          rw [dist_eq_norm]
          exact hd i j (fun h => hij (congrArg some h))
    have disj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      intro p hi hj
      have h := dist_triangle (c i) p (c j)
      have hi' : dist p (c i) < 1 := hi
      have hj' : dist p (c j) < 1 := hj
      rw [dist_comm (c i) p] at h
      linarith [sep hij]
    have sub : (⋃ i, B i) ⊆ ball (0 : E) 3 := by
      intro p hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      have hi' : dist p (c i) < 1 := hi
      have hcen : dist (c i) (0 : E) ≤ 2 := by
        cases i with
        | none => simp [c]
        | some i => simp [c, dist_eq_norm, hx i]
      exact mem_ball.mpr (by linarith [dist_triangle p (c i) (0 : E)])
    have h := measure_mono (μ := volume) sub
    rw [measure_iUnion disj (fun _ => measurableSet_ball)] at h
    let a : ℝ := Real.pi * 4 / 3
    have ha : 0 < a := by dsimp [a]; positivity
    have hv (i : Option (Fin k)) : volume (B i) = ENNReal.ofReal a := by
      change volume (ball (c i : EuclideanSpace ℝ (Fin 3)) 1) = ENNReal.ofReal a
      rw [EuclideanSpace.volume_ball_fin_three]
      norm_num [a]
    rw [EuclideanSpace.volume_ball_fin_three (0 : EuclideanSpace ℝ (Fin 3)) 3] at h
    simp only [hv, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_option, Fintype.card_fin, EuclideanSpace.volume_ball_fin_three] at h
    have h' : ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * a) ≤ ENNReal.ofReal (27 * a) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 27)]
      norm_num [a] at h ⊢
      exact h
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'
    have hk : ((k + 1 : ℕ) : ℝ) ≤ 27 := le_of_mul_le_mul_right hreal ha
    have : k + 1 ≤ 27 := by exact_mod_cast hk
    omega
  · intro g L hg hL
    have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
    refine ⟨by ring, ?_⟩
    exact mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)) hL
