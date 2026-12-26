import OMAReductions.R_Erdos1052_erdos_1052_R30_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R30_H2_R1

private noncomputable def factor (q : ℕ) : ℝ := (q : ℝ) / (1 + q)

private lemma gap (k : ℕ) (x : ℝ) (hx : 1 / 2 < x) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.card ≤ k →
      1 / 2 < x * ∏ i ∈ s, factor (f i) →
      1 / 2 + d ≤ x * ∏ i ∈ s, factor (f i) := by
  induction k generalizing x with
  | zero =>
    refine ⟨x - 1 / 2, by linarith, ?_⟩
    intro s f hs _
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    rw [he, prod_empty, mul_one]
    linarith
  | succ k ih =>
    have xp : 0 < x := by linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (x * (↑(k + 1 : ℕ) : ℝ) / (x - 1 / 2) + 1)
    have hm' : x * (↑(k + 1 : ℕ) : ℝ) / (x - 1 / 2) < (m : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((m : ℝ) - 1)]
    rw [div_lt_iff₀ (by linarith : 0 < x - 1 / 2)] at hm'
    let d := x - 1 / 2 - x * (↑(k + 1 : ℕ) : ℝ) / (m : ℝ) ^ 2
    have mp : 0 < (m : ℝ) ^ 2 := by
      exact lt_of_le_of_lt (div_nonneg (by positivity) (by linarith : 0 ≤ x - 1 / 2))
        (show x * (↑(k + 1 : ℕ) : ℝ) / (x - 1 / 2) < (m : ℝ) ^ 2 from
          (div_lt_iff₀ (by linarith : 0 < x - 1 / 2)).mpr hm')
    have dp : 0 < d := sub_pos.mpr ((div_lt_iff₀ mp).mpr (by linarith))
    have uniform (t : Finset ℕ) : ∃ e : ℝ, 0 < e ∧ e ≤ d ∧
        ∀ q ∈ t, ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.card ≤ k →
          1 / 2 < x * factor q * ∏ i ∈ s, factor (f i) →
          1 / 2 + e ≤ x * factor q * ∏ i ∈ s, factor (f i) := by
      induction t using Finset.induction_on with
      | empty => exact ⟨d, dp, le_rfl, by simp⟩
      | @insert q t _ ht =>
        obtain ⟨e, ep, ed, he⟩ := ht
        by_cases hq : 1 / 2 < x * factor q
        · obtain ⟨a, ap, ha⟩ := ih _ hq
          refine ⟨min a e, lt_min ap ep, (min_le_right _ _).trans ed, ?_⟩
          intro r hr s f hs h
          rcases mem_insert.mp hr with rfl | hr
          · exact le_trans (add_le_add_right (min_le_left _ _) _) (ha s f hs h)
          · exact le_trans (add_le_add_right (min_le_right _ _) _) (he r hr s f hs h)
        · refine ⟨e, ep, ed, ?_⟩
          intro r hr s f hs h
          rcases mem_insert.mp hr with rfl | hr
          · exact (hq (h.trans_le (mul_le_of_le_one_right
              (mul_nonneg xp.le (bounds _).1)
              (prod_le_one (fun _ _ => (bounds _).1) (fun _ _ => (bounds _).2.le))))).elim
          · exact he r hr s f hs h
    obtain ⟨e, ep, ed, he⟩ := uniform (Iic (m ^ 2))
    refine ⟨e, ep, ?_⟩
    intro s f hs h
    by_cases small : ∃ i ∈ s, f i ≤ m ^ 2
    · obtain ⟨i, hi, hi'⟩ := small
      rw [← mul_prod_erase _ _ hi, ← mul_assoc] at h ⊢
      exact he _ (mem_Iic.mpr hi') _ f (by rw [card_erase_of_mem hi]; omega) h
    · have hl : (1 - ∏ i ∈ s, factor (f i)) * (m : ℝ) ^ 2 ≤ (↑(k + 1 : ℕ) : ℝ) :=
        (loss s f m (fun i hi => lt_of_not_ge fun hle => small ⟨i, hi, hle⟩)).trans
          (by exact_mod_cast hs)
      have hu : x * (1 - ∏ i ∈ s, factor (f i)) ≤
          x * (↑(k + 1 : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
        rw [le_div_iff₀ mp, mul_assoc]
        exact mul_le_mul_of_nonneg_left hl xp.le
      unfold d at ed
      linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R30_H2_R1.H1 := by
  intro k
  obtain ⟨d, hd, h⟩ := gap k 1 (by norm_num)
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / d)
  refine ⟨b, ?_⟩
  intro s f hs hp
  have hb' : 1 / ((b : ℝ) + 1) ≤ d := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd] at hb
    linarith
  simp only [one_mul] at h
  exact (add_le_add_right hb' _).trans (h s f hs hp)
