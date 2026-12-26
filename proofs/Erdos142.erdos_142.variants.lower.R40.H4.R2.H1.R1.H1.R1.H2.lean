import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H1_R1

/-!
Varnavides averaging. Put `D = N / M`. For a step `d ≤ D` and an offset `a < N + M D` let
`B d a` be the set of `i ∈ [1, M]` with `a + i d - M d ∈ A`. Each point of `A` lies in exactly
`M` of these windows, so `M |A| ≤ ∑ a, |B d a|`. A window with `|B d a| ≤ δ M` is sparse, so more
than `|A| - 2 δ N > 6 δ N` offsets are dense for each `d`. A dense window contains a three-term
progression `i < i' < 2 i' - i`, which gives the progression `(a + i d - M d, a + i' d - M d)` in
`A`. The data `(x, y, i, i')` determines `(d, a)`, so the number of dense windows is at most
`M ^ 2` times the number of progressions. Then `M ^ 6 T ≥ M ^ 4 * 6 δ N D > N ^ 2`.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H1_R1.H2 := by
  intro M N δ hMN hδM hloc A hA hdens
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hδM; norm_num at hδM
    · exact h
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hNpos : 0 < N := lt_of_lt_of_le hMpos hMN
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hδ : 0 < δ := by
    by_contra h
    have h1 : δ * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hMr.le
    linarith
  have hδMpos : 0 < δ * M := mul_pos hδ hMr
  have hAbig : 8 * δ * N < (A.card : ℝ) := (lt_div_iff₀ hNr).mp hdens
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = N / M := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hDdef]; exact Nat.div_pos hMN hMpos
  have hMD : M * D ≤ N := by rw [hDdef]; exact Nat.mul_div_le N M
  have hDN : N < M * D + M := by
    rw [hDdef]
    have h := Nat.lt_mul_div_succ N hMpos
    rw [Nat.mul_add, Nat.mul_one] at h
    exact h
  obtain ⟨Tset, hT⟩ : ∃ Tset : Finset (ℕ × ℕ), Tset =
      Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A) (A ×ˢ A) := ⟨_, rfl⟩
  have hTmem : ∀ x y : ℕ, x ∈ A → y ∈ A → x < y → 2 * y - x ∈ A → (x, y) ∈ Tset := by
    intro x y hx hy hxy h
    rw [hT, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx, hy⟩, hxy, h⟩
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℕ → ℕ → Finset ℕ, Bs = fun d a =>
      (Finset.Icc 1 M).filter (fun i => M * d + 1 ≤ a + i * d ∧ a + i * d - M * d ∈ A) :=
    ⟨_, rfl⟩
  have hBsmem : ∀ d a i, i ∈ Bs d a ↔
      (1 ≤ i ∧ i ≤ M) ∧ M * d + 1 ≤ a + i * d ∧ a + i * d - M * d ∈ A := by
    intro d a i
    rw [hBs]
    simp only [Finset.mem_filter, Finset.mem_Icc]
  have hBsub : ∀ d a, Bs d a ⊆ Finset.Icc 1 M := by
    intro d a i hi
    exact Finset.mem_Icc.mpr ((hBsmem d a i).mp hi).1
  have hBcard : ∀ d a, (Bs d a).card ≤ M := by
    intro d a
    have h := Finset.card_le_card (hBsub d a)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact h
  -- Step A: every point of `A` lies in `M` windows.
  have hstepA : ∀ d, 1 ≤ d → d ≤ D →
      M * A.card ≤ ∑ a ∈ Finset.range (N + M * D), (Bs d a).card := by
    intro d hd1 hdD
    have hMdD : M * d ≤ M * D := Nat.mul_le_mul_left M hdD
    have hswap : ∑ a ∈ Finset.range (N + M * D), (Bs d a).card =
        ∑ i ∈ Finset.Icc 1 M, ((Finset.range (N + M * D)).filter
          (fun a => M * d + 1 ≤ a + i * d ∧ a + i * d - M * d ∈ A)).card := by
      rw [hBs]
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ i ∈ Finset.Icc 1 M, A.card ≤ ((Finset.range (N + M * D)).filter
        (fun a => M * d + 1 ≤ a + i * d ∧ a + i * d - M * d ∈ A)).card := by
      intro i hi
      obtain ⟨hi1, hiM⟩ := Finset.mem_Icc.mp hi
      have hid : i * d ≤ M * d := Nat.mul_le_mul_right d hiM
      have hd' : d ≤ i * d := Nat.le_mul_of_pos_left d (by omega)
      apply Finset.card_le_card_of_injOn (fun z => z + M * d - i * d)
      · intro z hz
        have hz' : z ∈ A := hz
        obtain ⟨hz1, hzN⟩ := Finset.mem_Icc.mp (hA hz')
        have hgoal : z + M * d - i * d ∈ (Finset.range (N + M * D)).filter
            (fun a => M * d + 1 ≤ a + i * d ∧ a + i * d - M * d ∈ A) := by
          rw [Finset.mem_filter, Finset.mem_range]
          have e : z + M * d - i * d + i * d - M * d = z := by omega
          refine ⟨by omega, by omega, ?_⟩
          rw [e]
          exact hz'
        exact hgoal
      · intro z hz z' hz' h
        have h' : z + M * d - i * d = z' + M * d - i * d := h
        omega
    calc M * A.card = ∑ _i ∈ Finset.Icc 1 M, A.card := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
      _ ≤ _ := Finset.sum_le_sum hinner
  have hR2 : ((N + M * D : ℕ) : ℝ) ≤ 2 * N := by
    have h : N + M * D ≤ 2 * N := by omega
    exact_mod_cast h
  -- Step B: for each step more than `|A| - 2 δ N` offsets are dense.
  have hstepB : ∀ d, 1 ≤ d → d ≤ D → (A.card : ℝ) - 2 * δ * N ≤
      (((Finset.range (N + M * D)).filter
        (fun a => δ * M < ((Bs d a).card : ℝ))).card : ℝ) := by
    intro d hd1 hdD
    have h1 := hstepA d hd1 hdD
    have h1r : (M : ℝ) * A.card ≤ ∑ a ∈ Finset.range (N + M * D), ((Bs d a).card : ℝ) := by
      exact_mod_cast h1
    have h2 : ∀ a ∈ Finset.range (N + M * D), ((Bs d a).card : ℝ) ≤
        δ * M + (M : ℝ) * (if δ * M < ((Bs d a).card : ℝ) then (1 : ℝ) else 0) := by
      intro a _
      have hc : ((Bs d a).card : ℝ) ≤ M := by exact_mod_cast hBcard d a
      split_ifs with hgood
      · linarith
      · linarith [not_lt.mp hgood]
    have e1 : ∑ a ∈ Finset.range (N + M * D),
        (δ * M + (M : ℝ) * (if δ * M < ((Bs d a).card : ℝ) then (1 : ℝ) else 0)) =
        ∑ _a ∈ Finset.range (N + M * D), (δ * (M : ℝ)) +
        (M : ℝ) * ∑ a ∈ Finset.range (N + M * D),
          (if δ * M < ((Bs d a).card : ℝ) then (1 : ℝ) else 0) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have e2 : ∑ _a ∈ Finset.range (N + M * D), (δ * (M : ℝ)) =
        ((N + M * D : ℕ) : ℝ) * (δ * M) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e3 : ∑ a ∈ Finset.range (N + M * D),
        (if δ * M < ((Bs d a).card : ℝ) then (1 : ℝ) else 0) =
        (((Finset.range (N + M * D)).filter
          (fun a => δ * M < ((Bs d a).card : ℝ))).card : ℝ) := by
      rw [Finset.sum_boole]
    have h3 := Finset.sum_le_sum h2
    rw [e1, e2, e3] at h3
    have h5 := mul_le_mul_of_nonneg_right hR2 hδMpos.le
    have h4 : (M : ℝ) * A.card ≤ (M : ℝ) * (2 * δ * N + (((Finset.range (N + M * D)).filter
        (fun a => δ * M < ((Bs d a).card : ℝ))).card : ℝ)) := by
      calc (M : ℝ) * A.card ≤ ∑ a ∈ Finset.range (N + M * D), ((Bs d a).card : ℝ) := h1r
        _ ≤ ((N + M * D : ℕ) : ℝ) * (δ * M) + (M : ℝ) * (((Finset.range (N + M * D)).filter
            (fun a => δ * M < ((Bs d a).card : ℝ))).card : ℝ) := h3
        _ ≤ 2 * N * (δ * M) + (M : ℝ) * (((Finset.range (N + M * D)).filter
            (fun a => δ * M < ((Bs d a).card : ℝ))).card : ℝ) := by linarith
        _ = (M : ℝ) * (2 * δ * N + (((Finset.range (N + M * D)).filter
            (fun a => δ * M < ((Bs d a).card : ℝ))).card : ℝ)) := by ring
    have h6 := le_of_mul_le_mul_left h4 hMr
    linarith
  -- Step C: the dense windows.
  obtain ⟨Good, hGooddef⟩ : ∃ Good : Finset (ℕ × ℕ), Good =
      (Finset.Icc 1 D ×ˢ Finset.range (N + M * D)).filter
        (fun p => δ * M < ((Bs p.1 p.2).card : ℝ)) := ⟨_, rfl⟩
  have hGcard : Good.card = ∑ d ∈ Finset.Icc 1 D, ((Finset.range (N + M * D)).filter
      (fun a => δ * M < ((Bs d a).card : ℝ))).card := by
    rw [hGooddef, Finset.card_filter, Finset.sum_product]
    simp only [Finset.card_filter]
  have hGood : (D : ℝ) * ((A.card : ℝ) - 2 * δ * N) ≤ (Good.card : ℝ) := by
    rw [hGcard]
    push_cast
    calc (D : ℝ) * ((A.card : ℝ) - 2 * δ * N)
        = ∑ _d ∈ Finset.Icc 1 D, ((A.card : ℝ) - 2 * δ * N) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      _ ≤ _ := Finset.sum_le_sum (fun d hd =>
          hstepB d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2)
  -- Step D: a dense window is determined by a progression and two indices.
  have hsub : Good ⊆ (Tset ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)).image
      (fun w : (ℕ × ℕ) × (ℕ × ℕ) => ((w.1.2 - w.1.1) / (w.2.2 - w.2.1),
        w.1.1 + M * ((w.1.2 - w.1.1) / (w.2.2 - w.2.1)) -
          w.2.1 * ((w.1.2 - w.1.1) / (w.2.2 - w.2.1)))) := by
    intro p hp
    obtain ⟨d, a⟩ := p
    rw [hGooddef, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hd, _⟩, hgood⟩ := hp
    have hd' : d ∈ Finset.Icc 1 D := hd
    have hgood' : δ * M < ((Bs d a).card : ℝ) := hgood
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd'
    obtain ⟨i, hi, i', hi', hlt, h3⟩ := hloc (Bs d a) (hBsub d a) hgood'
    obtain ⟨⟨hi1, hiM⟩, hic, hiA⟩ := (hBsmem d a i).mp hi
    obtain ⟨⟨hi'1, hi'M⟩, hi'c, hi'A⟩ := (hBsmem d a i').mp hi'
    obtain ⟨⟨hj1, hjM⟩, hjc, hjA⟩ := (hBsmem d a (2 * i' - i)).mp h3
    have hidlt : i * d < i' * d := mul_lt_mul_of_pos_right hlt (by omega)
    have hjd : (2 * i' - i) * d = 2 * (i' * d) - i * d := by
      rw [Nat.sub_mul, Nat.mul_assoc]
    refine Finset.mem_image.mpr
      ⟨((a + i * d - M * d, a + i' * d - M * d), (i, i')), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_product]
      refine ⟨hTmem _ _ hiA hi'A (by omega) ?_, Finset.mem_Icc.mpr ⟨hi1, hiM⟩,
        Finset.mem_Icc.mpr ⟨hi'1, hi'M⟩⟩
      have e : 2 * (a + i' * d - M * d) - (a + i * d - M * d) =
          a + (2 * i' - i) * d - M * d := by
        rw [hjd]; omega
      rw [e]
      exact hjA
    · have hdiff : a + i' * d - M * d - (a + i * d - M * d) = (i' - i) * d := by
        rw [Nat.sub_mul]; omega
      have hdiv : (i' - i) * d / (i' - i) = d := Nat.mul_div_cancel_left d (by omega)
      have e2 : a + i * d - M * d + M * d - i * d = a := by omega
      show ((a + i' * d - M * d - (a + i * d - M * d)) / (i' - i),
        a + i * d - M * d + M * ((a + i' * d - M * d - (a + i * d - M * d)) / (i' - i)) -
          i * ((a + i' * d - M * d - (a + i * d - M * d)) / (i' - i))) = (d, a)
      rw [hdiff, hdiv, e2]
  have hcardD : Good.card ≤ Tset.card * (M * M) :=
    le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (le_of_eq (by
      rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel])))
  -- Step E: arithmetic.
  have hGr : (Good.card : ℝ) ≤ (Tset.card : ℝ) * ((M : ℝ) * M) := by exact_mod_cast hcardD
  have hDr : (N : ℝ) ≤ 2 * (D : ℝ) * M := by
    have h : N ≤ 2 * D * M := by
      have hMle : M ≤ M * D := Nat.le_mul_of_pos_right M (by omega)
      have e : 2 * D * M = M * D + M * D := by ring
      omega
    exact_mod_cast h
  have hD0 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hX : 6 * δ * N < (A.card : ℝ) - 2 * δ * N := by linarith
  have hG1 : (D : ℝ) * (6 * δ * N) < (Good.card : ℝ) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hX (by linarith)) hGood
  have hreal : (N : ℝ) ^ 2 < (M : ℝ) ^ 6 * (Tset.card : ℝ) := by
    have h1 : (M : ℝ) ^ 4 * ((D : ℝ) * (6 * δ * N)) <
        (M : ℝ) ^ 4 * ((Tset.card : ℝ) * ((M : ℝ) * M)) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hG1 hGr) (pow_pos hMr 4)
    have h2 : (M : ℝ) ^ 4 * ((D : ℝ) * (6 * δ * N)) =
        3 * (δ * M) * (M : ℝ) ^ 2 * N * (2 * D * M) := by ring
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
    have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1
    have hc : (1 : ℝ) ≤ 3 * (δ * M) * (M : ℝ) ^ 2 := by
      calc (1 : ℝ) ≤ 3 * 100 * 1 := by norm_num
        _ ≤ 3 * (δ * M) * (M : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hδM (by norm_num)) hM2 (by norm_num)
            (mul_nonneg (by norm_num) hδMpos.le)
    have h3 : (N : ℝ) ^ 2 ≤ 3 * (δ * M) * (M : ℝ) ^ 2 * N * (2 * D * M) := by
      calc (N : ℝ) ^ 2 = 1 * N * N := by ring
        _ ≤ 3 * (δ * M) * (M : ℝ) ^ 2 * N * (2 * D * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc hNr.le) hDr hNr.le
            (mul_nonneg (le_trans zero_le_one hc) hNr.le)
    calc (N : ℝ) ^ 2 ≤ 3 * (δ * M) * (M : ℝ) ^ 2 * N * (2 * D * M) := h3
      _ = (M : ℝ) ^ 4 * ((D : ℝ) * (6 * δ * N)) := h2.symm
      _ < (M : ℝ) ^ 4 * ((Tset.card : ℝ) * ((M : ℝ) * M)) := h1
      _ = (M : ℝ) ^ 6 * (Tset.card : ℝ) := by ring
  have hnat : N ^ 2 < M ^ 6 * Tset.card := by exact_mod_cast hreal
  rw [hT] at hnat
  exact hnat
