import OMAStatements.S_mo_75849

open OMA.S_mo_75849

theorem OMA.solution : type_of% @OMA.S_mo_75849.main := by
  intro V _ _ I m Γ hsym _ hneg
  let N : (Fin m → ℝ) → V := fun c => ∑ i, c i • Γ i
  have hpair (H : V) (c : Fin m → ℝ) :
      I H (N c) = ∑ i, c i * I H (Γ i) := by
    simp [N, map_sum, map_smul, smul_eq_mul]
  have horth (H : V) (c : Fin m → ℝ)
      (h : ∀ i, c i ≠ 0 → I H (Γ i) = 0) : I H (N c) = 0 := by
    rw [hpair]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : c i = 0
    · simp [hi]
    · simp [h i hi]
  have hnonneg (H : V) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
      (hH : ∀ i, 0 ≤ I H (Γ i)) : 0 ≤ I H (N c) := by
    rw [hpair]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hH i)
  constructor
  · intro H1 H2 a b hD ha hb h1 h2 hoa hob
    change H1 + N a = H2 + N b at hD
    have hd : N (a - b) = N a - N b := by
      simp [N, sub_smul, Finset.sum_sub_distrib]
    have he : N a - N b = H2 - H1 := by
      calc
        N a - N b = (H1 + N a) - (H1 + N b) := by abel
        _ = H2 - H1 := by rw [hD]; abel
    have hq : 0 ≤ I (N (a - b)) (N (a - b)) := by
      calc
        0 ≤ I H2 (N a) + I H1 (N b) :=
          add_nonneg (hnonneg H2 a ha h2) (hnonneg H1 b hb h1)
        _ = I (H2 - H1) (N a - N b) := by
          simp [map_sub, LinearMap.sub_apply, horth H1 a hoa, horth H2 b hob]
        _ = I (N (a - b)) (N (a - b)) :=
          congrArg₂ (fun x y => I x y) (hd.trans he).symm hd.symm
    have hab : a = b := sub_eq_zero.mp (hneg (a - b) hq)
    exact ⟨hab, add_right_cancel (hab ▸ hD)⟩
  · intro H a ha
    change I (H + N a) (H + N a) = I H H + I (N a) (N a) ∧
      I (H + N a) (H + N a) ≤ I H H
    have hz := horth H a ha
    have hz' : I (N a) H = 0 := (hsym _ _).trans hz
    have he : I (H + N a) (H + N a) = I H H + I (N a) (N a) := by
      simp [map_add, LinearMap.add_apply, hz, hz']
    refine ⟨he, ?_⟩
    have hn : I (N a) (N a) ≤ 0 := by
      by_contra! h
      have hzero := hneg a h.le
      have hN : N a = 0 := by simp [hzero, N]
      simpa [hN] using h
    rw [he]
    linarith
