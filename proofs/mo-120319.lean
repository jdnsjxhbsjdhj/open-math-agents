import OMAStatements.S_mo_120319

open OMA.S_mo_120319
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_120319.main := by
  have h_abel : ∀ (k : ℕ) (w b : Fin k → ℝ) (r : ℕ → ℝ),
      Antitone b →
      (∀ j : Fin k, 0 ≤ b j) →
      r 0 = 0 →
      (∀ m : ℕ, m ≤ k →
        (∑ j : Fin k, if j.val < m then w j else 0) ≤ r m) →
      (∑ j : Fin k, w j * b j) ≤
        ∑ j : Fin k, (r (j.val + 1) - r j.val) * b j := by
    intro k
    induction k with
    | zero =>
      intro w b r _ _ _ _
      simp
    | succ k ih =>
      intro w b r hb hbn hr0 hpref
      -- Rewrite prefix sum using the last entry b (Fin.last k)
      let b' : Fin k → ℝ := fun j => b j.castSucc - b (Fin.last k)
      have hb'_anti : Antitone b' := fun i j hij =>
        sub_le_sub_right (hb (Fin.castSucc_le_castSucc_iff.mpr hij)) _
      have hb'_nonneg : ∀ j : Fin k, 0 ≤ b' j := fun j =>
        sub_nonneg.mpr (hb (Fin.le_last j.castSucc))
      have hpref' : ∀ m : ℕ, m ≤ k →
          (∑ j : Fin k, if j.val < m then w j.castSucc else 0) ≤ r m := by
        intro m hm
        have h := hpref m (by omega)
        rw [Fin.sum_univ_castSucc] at h
        have hlast : ¬ (k < m) := by omega
        simpa [Fin.val_last, hlast] using h
      have h_ih := ih (fun j => w j.castSucc) b' r hb'_anti hb'_nonneg hr0 hpref'
      have h_last_pref : (∑ j : Fin (k + 1), w j) ≤ r (k + 1) := by
        have h := hpref (k + 1) le_rfl
        have hsum_eq : (∑ j : Fin (k + 1), if j.val < k + 1 then w j else 0) =
            ∑ j : Fin (k + 1), w j :=
          Finset.sum_congr rfl fun j _ => if_pos j.isLt
        rw [hsum_eq] at h
        exact h
      have h_tele : (∑ j : Fin (k + 1), (r (j.val + 1) - r j.val)) = r (k + 1) := by
        have : (∑ j : Fin (k + 1), (r (j.val + 1) - r j.val)) =
            ∑ i ∈ Finset.range (k + 1), (r (i + 1) - r i) :=
          Fin.sum_univ_eq_sum_range (fun i => r (i + 1) - r i) (k + 1)
        rw [this, Finset.sum_range_sub (fun i => r i) (k + 1), hr0, sub_zero]
      have hlhs : (∑ j : Fin (k + 1), w j * b j) =
          (∑ j : Fin k, w j.castSucc * b' j) + (∑ j : Fin (k + 1), w j) * b (Fin.last k) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [b', mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
        ring
      have hrhs : (∑ j : Fin (k + 1), (r (j.val + 1) - r j.val) * b j) =
          (∑ j : Fin k, (r (j.val + 1) - r j.val) * b' j) +
          r (k + 1) * b (Fin.last k) := by
        have h1 : (∑ j : Fin (k + 1), (r (j.val + 1) - r j.val) * b j) =
            (∑ j : Fin k, (r (j.val + 1) - r j.val) * b' j) +
            (∑ j : Fin (k + 1), (r (j.val + 1) - r j.val)) * b (Fin.last k) := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [b', Fin.val_castSucc, sub_mul, mul_sub, Finset.sum_sub_distrib,
            add_mul, Finset.sum_mul, Fin.val_last]
          ring
        rw [h1, h_tele]
      rw [hlhs, hrhs]
      exact add_le_add h_ih (mul_le_mul_of_nonneg_right h_last_pref (hbn (Fin.last k)))
  refine ⟨h_abel, ?_, ?_, ?_⟩
  · intro k w a r ha ha1 hr0 hpref
    have hpos : ∀ j : Fin k, 0 < a j := fun j => lt_of_lt_of_le zero_lt_one (ha1 j)
    let b : Fin k → ℝ := fun j => Real.log (a j)
    have hb_anti : Antitone b := fun i j hij => Real.log_le_log (hpos j) (ha hij)
    have hb_nn : ∀ j : Fin k, 0 ≤ b j := fun j => Real.log_nonneg (ha1 j)
    have h_ineq := h_abel k w b r hb_anti hb_nn hr0 hpref
    have hlhs : (∏ j : Fin k, (a j) ^ (w j)) = Real.exp (∑ j : Fin k, w j * b j) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Real.rpow_def_of_pos (hpos j), mul_comm]
    have hrhs : (∏ j : Fin k, (a j) ^ (r (j.val + 1) - r j.val)) =
        Real.exp (∑ j : Fin k, (r (j.val + 1) - r j.val) * b j) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Real.rpow_def_of_pos (hpos j), mul_comm]
    rw [hlhs, hrhs]
    exact Real.exp_le_exp.mpr h_ineq
  · intro q N n θ w hθ hw heq
    have hsum : (∑ j : Fin q, w j) ≤ (q : ℝ) * θ⁻¹ := by
      calc (∑ j : Fin q, w j)
          ≤ ∑ _j : Fin q, θ⁻¹ := Finset.sum_le_sum fun j _ => hw j
        _ = (q : ℝ) * θ⁻¹ := by simp
    have hmul : θ * (∑ j : Fin q, w j) ≤ (q : ℝ) := by
      calc θ * (∑ j : Fin q, w j)
          ≤ θ * ((q : ℝ) * θ⁻¹) := mul_le_mul_of_nonneg_left hsum hθ.le
        _ = (q : ℝ) := by field_simp [hθ.ne']
    have hlin : θ * ((n : ℝ) + 1) ≤ 2 * (N : ℝ) - n + 1 := by
      linarith [heq, hmul]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact (le_div_iff₀ hpos).mpr hlin
  · intro n N hn
    dsimp only
    have hnum_pos : (0 : ℝ) < 2 * (N : ℝ) - n + 1 := by
      have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨div_pos hnum_pos hden_pos, div_pos hden_pos hnum_pos, ?_, ?_, ?_⟩
    · field_simp [hnum_pos.ne', hden_pos.ne']
    · rw [one_le_div hden_pos]
      have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
      linarith
    · rw [mul_div_assoc', div_le_iff₀ hnum_pos]
      have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
      nlinarith
