import OMAStatements.S_mo_394014

open OMA.S_mo_394014

theorem OMA.solution : type_of% @OMA.S_mo_394014.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M F _ act d lam hid hcomp hd
    refine ⟨by simp [hid], ?_, ?_⟩
    · intro φ ψ f g hf hg
      have comm := DFunLike.congr_fun (hd φ) g
      change act φ (d g) = d (act φ g) at comm
      have h := congrArg (act φ) hg
      rw [map_sub, comm] at h
      rw [hcomp, AddMonoidHom.comp_apply, map_add]
      abel_nf at hf h ⊢
      rw [← hf, ← h]
      abel
    · intro φ φinv f _ hinv hf
      have comm := DFunLike.congr_fun (hd φinv) f
      change act φinv (d f) = d (act φinv f) at comm
      have hc : act φinv (act φ lam) = lam := by
        have hh := DFunLike.congr_fun (hcomp φinv φ) lam
        simpa [hinv, hid] using hh.symm
      have h := congrArg (act φinv) hf
      rw [map_sub, comm, hc] at h
      rw [map_neg, ← h, neg_sub]
  · intro f hd hc hp
    let P := 2 * Real.pi
    have hP : 0 < P := by dsimp [P]; positivity
    have hp0 : f P = f 0 := by simpa using hp 0
    constructor
    · rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x), hp0, sub_self]
      exact hc.intervalIntegrable _ _
    · have hne : (Set.Icc 0 P).Nonempty := ⟨0, le_rfl, hP.le⟩
      obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
      obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
      have cover (x : ℝ) : ∃ y ∈ Set.Ico 0 P, f y = f x := by
        let n : ℤ := ⌊x / P⌋
        refine ⟨x - (n : ℝ) * P, ⟨?_, ?_⟩, ?_⟩
        · have h := (le_div_iff₀ hP).mp (Int.floor_le (x / P))
          linarith
        · have h := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / P))
          linarith
        · exact hp.sub_int_mul_eq n
      obtain ⟨u, hu, huv⟩ := cover a
      obtain ⟨v, hv, hvv⟩ := cover b
      have hU (x : ℝ) : f u ≤ f x := by
        obtain ⟨y, hy, he⟩ := cover x
        rw [huv, ← he]
        exact hmin ⟨hy.1, hy.2.le⟩
      have hV (x : ℝ) : f x ≤ f v := by
        obtain ⟨y, hy, he⟩ := cover x
        rw [hvv, ← he]
        exact hmax ⟨hy.1, hy.2.le⟩
      have du (x : ℝ) (h : ∀ y, f x ≤ f y) : deriv f x = 0 := by
        have hm : IsLocalMin f x := Filter.Eventually.of_forall h
        exact hm.deriv_eq_zero
      have dv : deriv f v = 0 := by
        have hm : IsLocalMax f v := Filter.Eventually.of_forall hV
        exact hm.deriv_eq_zero
      by_cases h : u = v
      · have const (x : ℝ) : f x = f u := le_antisymm (h ▸ hV x) (hU x)
        refine ⟨0, P / 2, ⟨le_rfl, hP⟩, ⟨by linarith, by linarith⟩,
          by linarith, du _ ?_, du _ ?_⟩
        all_goals intro y; rw [const y, const _]
      · exact ⟨u, v, hu, hv, h, du _ hU, dv⟩
  · intro a b c d hab hcd
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [← mul_sub]
    exact mul_pos (sub_pos.mpr hcd) (sub_pos.mpr hab)
  · intro k hk
    refine ⟨by simp [Matrix.det_fin_two], ?_, ?_⟩
    · intro r
      have hP : (2 * Real.pi) ≠ 0 := ne_of_gt (by positivity)
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m, by rw [mul_assoc, hm]⟩
      · rintro ⟨m, hm⟩
        exact ⟨m, mul_left_cancel₀ hP (by simpa only [mul_assoc] using hm)⟩
    · have h : (Finset.range k).filter (fun j => 0 < j ∧ j < k) =
          (Finset.range k).erase 0 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
        omega
      rw [h, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
