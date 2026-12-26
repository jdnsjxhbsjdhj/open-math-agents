import OMAStatements.S_mo_270169

open OMA.S_mo_270169

private theorem scalar_trace (n : ℕ) (c : ℝ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = (n : ℝ) * c := by
  simp [Matrix.trace, Matrix.diag, Matrix.one_apply, nsmul_eq_mul]

private theorem frob_nonneg (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ frobSq n H := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private theorem frob_zero (n : ℕ) : frobSq n 0 = 0 := by
  simp [frobSq]

private theorem frob_expand (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    frobSq n (H - c • 1) = frobSq n H - 2 * c * H.trace + (n : ℝ) * c ^ 2 := by
  have row (i : Fin n) :
      (∑ j : Fin n, ((H - c • 1) i j) ^ 2) =
        (∑ j : Fin n, (H i j) ^ 2) + ((-2 * c) * H i i + c ^ 2) := by
    calc
      _ = ∑ j : Fin n, ((H i j) ^ 2 +
          if i = j then (-2 * c) * H i i + c ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j
        · subst j
          simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
          ring
        · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hij]
      _ = _ := by simp [Finset.sum_add_distrib]
  unfold frobSq
  simp_rw [row, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  simp [Matrix.trace, Matrix.diag, nsmul_eq_mul]
  ring

private theorem trace_bound (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) :
    H.trace ^ 2 ≤ (n : ℝ) * frobSq n H ∧
      (1 ≤ n → (H.trace ^ 2 = (n : ℝ) * frobSq n H ↔
        ∃ c : ℝ, H = c • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  by_cases hn : 1 ≤ n
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let c : ℝ := H.trace / (n : ℝ)
    have hc : (n : ℝ) * c = H.trace := by
      dsimp [c]
      field_simp
    have gap : (n : ℝ) * frobSq n (H - c • 1) =
        (n : ℝ) * frobSq n H - H.trace ^ 2 := by
      rw [frob_expand]
      calc
        _ = (n : ℝ) * frobSq n H - 2 * ((n : ℝ) * c) * H.trace +
            ((n : ℝ) * c) ^ 2 := by ring
        _ = _ := by rw [hc]; ring
    constructor
    · have h := mul_nonneg hnpos.le (frob_nonneg n (H - c • 1))
      linarith
    · intro _
      constructor
      · intro heq
        have hz : frobSq n (H - c • 1) = 0 := by
          have hp : (n : ℝ) * frobSq n (H - c • 1) = 0 := by linarith
          exact (mul_eq_zero.mp hp).resolve_left hnpos.ne'
        refine ⟨c, ?_⟩
        ext i j
        have hrows := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ((H - c • 1) i j))).mp hz
        have hrow := hrows i (Finset.mem_univ i)
        have hentry := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => sq_nonneg ((H - c • 1) i j))).mp hrow j (Finset.mem_univ j)
        have hzentry : (H - c • 1) i j = 0 := by nlinarith
        exact sub_eq_zero.mp hzentry
      · rintro ⟨d, hd⟩
        have hcd : c = d := by
          apply mul_left_cancel₀ hnpos.ne'
          rw [hc, hd, scalar_trace]
        rw [hcd, hd, sub_self, frob_zero, mul_zero] at gap
        rw [hd]
        linarith
  · have hz : n = 0 := by omega
    subst n
    simp [Matrix.trace]

private theorem trace_div (n : ℕ) (hn : 1 ≤ n) (H : Matrix (Fin n) (Fin n) ℝ) :
    H.trace ^ 2 / (n : ℝ) ≤ frobSq n H := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact (div_le_iff₀ hp).2 (by simpa [mul_comm] using (trace_bound n H).1)

theorem OMA.solution : type_of% @OMA.S_mo_270169.main := by
  refine ⟨trace_bound, ?_, ?_, ?_, ?_⟩
  · intro n K H v ricV hn hRic
    exact add_le_add (trace_div n hn H) hRic
  · intro K K' N N' Δu Γu Γ2u hK hN hNN' hΓ hCD
    have hDiv : Δu ^ 2 / N' ≤ Δu ^ 2 / N :=
      div_le_div_of_nonneg_left (sq_nonneg _) hN hNN'
    exact (add_le_add hDiv (mul_le_mul_of_nonneg_right hK hΓ)).trans hCD
  · intro n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have ht : (1 : Matrix (Fin n) (Fin n) ℝ).trace = n := by
      simpa using scalar_trace n 1
    have hf := frob_expand n (1 : Matrix (Fin n) (Fin n) ℝ) 1
    rw [one_smul, sub_self, frob_zero, ht] at hf
    have hv : frobSq n 1 = (n : ℝ) := by linarith
    refine ⟨?_, hv⟩
    rw [ht, hv]
    field_simp
  · intro n k H v hn
    exact add_le_add (trace_div n hn H) le_rfl
