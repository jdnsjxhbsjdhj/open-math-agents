import OMAStatements.S_mo_36461

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_36461.main := by
  classical
  intro V _ _ _ P B hnn hsym hrow hirr
  have vm : ∀ (y : V → ℝ) (w : V), Matrix.vecMul y P w = ∑ u, y u * P u w := fun _ _ => rfl
  -- uniqueness of the stationary law by the maximum principle
  have stat : ∀ π : V → ℝ, ∑ v, π v = 1 → Matrix.vecMul π P = π →
      ∀ v, π v = 1 / (Fintype.card V : ℝ) := by
    intro π hs hst
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ π Finset.univ_nonempty
    have hconst : ∀ v, π v = π m := by
      by_contra hne
      obtain ⟨z, hz⟩ := not_forall.mp hne
      set S := Finset.univ.filter (fun v => π v = π m) with hS
      have hSne : S.Nonempty := ⟨m, by simp [hS]⟩
      have hSu : S ≠ Finset.univ := by
        intro h
        have : z ∈ S := h ▸ Finset.mem_univ z
        exact hz (by simpa [hS] using this)
      obtain ⟨v, hv, u, hu, hvu⟩ := hirr S hSne hSu
      have hvm : π v = π m := by simpa [hS] using hv
      have hum : π u < π m := lt_of_le_of_ne (hm u (Finset.mem_univ u))
        (fun e => hu (by simp [hS, e]))
      have hpos : 0 < P v u := lt_of_le_of_ne (hnn v u) (Ne.symm hvu)
      have e1 : π v = ∑ w, P v w * π w := by
        rw [← congrFun hst v, vm]
        exact Finset.sum_congr rfl fun w _ => by rw [hsym w v, mul_comm]
      have e2 : ∑ w, P v w * π w < ∑ w, P v w * π m :=
        Finset.sum_lt_sum (fun w _ => mul_le_mul_of_nonneg_left (hm w (Finset.mem_univ w)) (hnn v w))
          ⟨u, Finset.mem_univ u, mul_lt_mul_of_pos_left hum hpos⟩
      have e3 : ∑ w, P v w * π m = π m := by rw [← Finset.sum_mul, hrow, one_mul]
      linarith
    have hc : (Fintype.card V : ℝ) ≠ 0 := by
      have := Fintype.card_pos (α := V); positivity
    have hsum : (Fintype.card V : ℝ) * π m = 1 := by
      rw [← hs, Finset.sum_congr rfl fun v _ => hconst v, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    intro v
    rw [hconst v, eq_div_iff hc]
    linarith
  refine ⟨stat, ?_⟩
  intro μ hμ0 hμ1
  obtain ⟨x, hx⟩ : ∃ x : ℕ → V → ℝ, x = fun k => Matrix.vecMul μ (P ^ k) := ⟨_, rfl⟩
  have xs : ∀ k v, x (k + 1) v = ∑ w, x k w * P w v := by
    intro k v
    rw [hx, ← vm]
    dsimp only
    rw [pow_succ, Matrix.vecMul_vecMul]
  have x0 : x 0 = μ := by rw [hx]; dsimp only; rw [pow_zero, Matrix.vecMul_one]
  set K : Set (V → ℝ) := {y | (∀ v, 0 ≤ y v) ∧ ∑ v, y v = 1} with hK
  have le1 : ∀ y ∈ K, ∀ v, y v ≤ 1 := by
    intro y hy v
    calc y v = ∑ w ∈ {v}, y w := by simp
      _ ≤ ∑ w, y w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun w _ _ => hy.1 w)
      _ = 1 := hy.2
  have mem : ∀ k, x k ∈ K := by
    intro k
    induction k with
    | zero => rw [x0]; exact ⟨hμ0, hμ1⟩
    | succ k ih =>
      refine ⟨fun v => ?_, ?_⟩
      · rw [xs]; exact Finset.sum_nonneg fun w _ => mul_nonneg (ih.1 w) (hnn w v)
      · calc ∑ v, x (k + 1) v = ∑ v, ∑ w, x k w * P w v := Finset.sum_congr rfl fun v _ => xs k v
          _ = ∑ w, ∑ v, x k w * P w v := Finset.sum_comm
          _ = ∑ w, x k w := Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum, hrow, mul_one]
          _ = 1 := ih.2
  have Kc : IsCompact K := by
    have hsub : K ⊆ Set.univ.pi (fun _ : V => Set.Icc (0 : ℝ) 1) :=
      fun y hy v _ => ⟨hy.1 v, le1 y hy v⟩
    refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
    have h1 : IsClosed {y : V → ℝ | ∀ v, 0 ≤ y v} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed {y : V → ℝ | ∑ v, y v = 1} :=
      isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
    exact h1.inter h2
  obtain ⟨a, ha⟩ : ∃ a : ℕ → V → ℝ, ∀ n v,
      a n v = 1 / ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1), x k v :=
    ⟨fun n v => 1 / ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1), x k v, fun _ _ => rfl⟩
  have memK : ∀ n, a n ∈ K := by
    intro n
    refine ⟨fun v => ?_, ?_⟩
    · rw [ha]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (mem k).1 v)
    · rw [Finset.sum_congr rfl (fun v _ => ha n v), ← Finset.mul_sum, Finset.sum_comm,
        Finset.sum_congr rfl (fun k _ => (mem k).2)]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      field_simp
  obtain ⟨G, hG⟩ : ∃ G : (V → ℝ) → V → ℝ, G = fun y v => ∑ w, y w * P w v - y v := ⟨_, rfl⟩
  have Gc : Continuous G := by
    rw [hG]
    exact continuous_pi fun v => (continuous_finsetSum _ fun w _ =>
      (continuous_apply w).mul continuous_const).sub (continuous_apply v)
  have Ga : ∀ n v, G (a n) v = 1 / ((n : ℝ) + 1) * (x (n + 1) v - x 0 v) := by
    intro n v
    have hsw : ∑ w, a n w * P w v
        = 1 / ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1), ∑ w, x k w * P w v := by
      simp only [ha, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hG]
    dsimp only
    rw [hsw, ha, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_range_sub (fun k => x k v)]
    simp only [xs]
  have Gt : Tendsto (fun n => G (a n)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun v => ?_
    refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have cpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [Ga, Real.norm_eq_abs, abs_mul, abs_of_pos cpos]
    have h1 := (mem (n + 1)).1 v
    have h2 := le1 _ (mem (n + 1)) v
    have h3 := (mem 0).1 v
    have h4 := le1 _ (mem 0) v
    exact mul_le_of_le_one_right cpos.le (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
  have conv : Tendsto a atTop (𝓝 (fun _ => 1 / (Fintype.card V : ℝ))) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨y, hyK, φ, hφ, hlim⟩ := Kc.tendsto_subseq (fun n => memK (ns n))
    refine ⟨φ, ?_⟩
    have h1 : Tendsto (fun n => G (a (ns (φ n)))) atTop (𝓝 (G y)) := (Gc.tendsto y).comp hlim
    have h2 : Tendsto (fun n => G (a (ns (φ n)))) atTop (𝓝 0) :=
      Gt.comp (hns.comp hφ.tendsto_atTop)
    have h3 : G y = 0 := tendsto_nhds_unique h1 h2
    have hst : Matrix.vecMul y P = y := by
      funext w
      have := congrFun h3 w
      rw [hG] at this
      simp only [Pi.zero_apply] at this
      rw [vm]
      linarith
    have hy : y = fun _ => 1 / (Fintype.card V : ℝ) := funext (stat y hyK.2 hst)
    rw [hy] at hlim
    exact hlim
  have key : Tendsto (fun n => ∑ v ∈ B, a n v) atTop
      (𝓝 ((B.card : ℝ) / (Fintype.card V : ℝ))) := by
    have := ((continuous_finsetSum B fun v _ => continuous_apply v).tendsto _).comp conv
    have hval : (∑ v ∈ B, (fun _ : V => 1 / (Fintype.card V : ℝ)) v)
        = (B.card : ℝ) / (Fintype.card V : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]; ring
    rw [← hval]
    exact this
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine key.congr' (Filter.Eventually.of_forall fun n => ?_)
  show ∑ v ∈ B, a n v = 1 / ((n + 1 : ℕ) : ℝ) *
    ∑ k ∈ Finset.range (n + 1), ∑ v ∈ B, Matrix.vecMul μ (P ^ k) v
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ha, hx]
  push_cast
  rfl
