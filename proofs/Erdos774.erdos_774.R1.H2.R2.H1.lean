import OMAReductions.R_Erdos774_erdos_774_R1_H2_R2

/-! Adapted from @bennybuoy's greedy proof in #285190. Incidence is binary,
so the worst squared increment is exactly the larger of the two endpoint costs. -/

open Filter

private lemma deficit_step (a d b : ℝ) (hb : b = 0 ∨ b = 1) :
    max (a + (d - b)) 0 ^ 2 ≤ max a 0 ^ 2 + max (d^2) ((d-1)^2) +
      2 * (d * max a 0 - b * max a 0) := by
  have h : max (a + (d - b)) 0 ^ 2 ≤ (max a 0 + (d - b)) ^ 2 := by
    rcases le_total (a + (d - b)) 0 with h | h
    · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_left h]
    exact pow_le_pow_left₀ h (add_le_add_left (le_max_left a 0) _) 2
  have cost : (d-b)^2 ≤ max (d^2) ((d-1)^2) := by
    rcases hb with rfl | rfl
    · rw [sub_zero]; exact le_max_left ..
    · exact le_max_right ..
  linarith only [h, cost]

private def hits {k : ℕ} (D : Fin k → Finset ℕ) (x : ℕ) : ℝ :=
  ∑ i, if x ∈ D i then (1 : ℝ) else 0

theorem OMA.solution : OMA.R_Erdos774_erdos_774_R1_H2_R2.H1 := by
  intro d hd F hw N
  let C : ℝ := F.card * max (d^2) ((d-1)^2)
  have hc : 0 ≤ C := by unfold C; positivity
  have build (k : ℕ) : ∃ D : Fin k → Finset ℕ,
      (∀ i, D i ⊆ F ∧ Set.IsDissociated (↑(D i) : Set ℕ)) ∧
      ∑ x ∈ F, max (d * k - hits D x) 0 ^ 2 ≤ k * C := by
    induction k with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [hits]⟩
    | succ k ih =>
      obtain ⟨D, hD, hsum⟩ := ih
      let w := fun x => max (d * k - hits D x) 0
      obtain ⟨S, hs, hdis, hwt⟩ := hw w (fun _ _ => le_max_right _ _)
      let E : Fin (k+1) → Finset ℕ := Fin.cons S D
      refine ⟨E, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa [E] using And.intro hs hdis
        | succ j => simpa [E] using hD j
      let b := fun x => if x ∈ S then (1 : ℝ) else 0
      have eq : ∑ x ∈ F, b x * w x = ∑ x ∈ S, w x := by
        simp [b, ite_mul,
          Finset.inter_eq_right.mpr hs]
      calc
        _ ≤ ∑ x ∈ F, (w x ^ 2 + max (d^2) ((d-1)^2) + 2 * (d * w x - b x * w x)) := by
          apply Finset.sum_le_sum
          intro x _
          have he : hits E x = b x + hits D x := by
            unfold hits
            rw [Fin.sum_univ_succ]
            simp [E, b]
          rw [he, Nat.cast_succ, show d * ((k : ℝ) + 1) - (b x + hits D x) =
            d * k - hits D x + (d - b x) by ring]
          exact deficit_step _ _ (b x) (by unfold b; split <;> simp)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_sub_distrib, ← Finset.mul_sum, eq, Finset.sum_const,
            nsmul_eq_mul, Nat.cast_succ]
          change ∑ x ∈ F, w x ^ 2 ≤ (k : ℝ) * C at hsum
          unfold C at *
          linarith
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1 : ℝ) < 2)).mul_const (16 * C)
  rw [zero_mul] at lim
  obtain ⟨n, hn, hn1, small⟩ := ((eventually_ge_atTop N).and
    ((eventually_ge_atTop 1).and (lim.eventually (gt_mem_nhds (by positivity : 0 < d^2))))).exists
  change (n : ℝ)^2 / 2^n * (16*C) < d^2 at small
  obtain ⟨D, hD, hsum⟩ := build (2^n)
  push_cast at hsum
  refine ⟨n, hn, D, hD, ?_⟩
  intro x hx
  have bound := (Finset.single_le_sum (fun y _ => sq_nonneg
    (max (d * (2 : ℝ)^n - hits D y) 0)) hx).trans hsum
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hp : (0 : ℝ) < 2^n := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp] at small
  have aux : (2 * ((n : ℝ)+1))^2 * C ≤ d^2 * 2^n := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ((n : ℝ)+1))
      (show 2 * ((n : ℝ)+1) ≤ 4*n by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_right h hc]
  have err : max (d * (2 : ℝ)^n - hits D x) 0 ≤ d * 2^n / (2 * ((n : ℝ)+1)) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * ((n : ℝ)+1))]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right bound (sq_nonneg _)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left aux hp.le])
  have h := (le_max_left _ _).trans err
  change _ ≤ hits D x
  rw [show d * (1 - 1 / (2 * ((n : ℝ)+1))) * 2^n =
    d * 2^n - d * 2^n / (2 * ((n : ℝ)+1)) by ring]
  linarith
