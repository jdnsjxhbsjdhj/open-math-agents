import OMAStatements.S_mo_450743

open OMA.S_mo_450743

theorem OMA.solution : type_of% @OMA.S_mo_450743.main := by
  have bnd : ∀ (K : Set V) (M : ℝ), IsClosed K → (∀ p ∈ K, ∀ i, |p i| ≤ M) → IsCompact K := by
    intro K M hK h
    refine (isCompact_univ_pi (fun _ : Fin 5 => isCompact_Icc (a := -M) (b := M))).of_isClosed_subset
      hK (fun p hp i _ => abs_le.mp (h p hp i))
  have sq_le : ∀ x M : ℝ, 0 ≤ M → x ^ 2 ≤ M ^ 2 → |x| ≤ M := by
    intro x M hM h
    exact abs_le_of_sq_le_sq h hM
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine bnd _ 1 ?_ ?_
    · refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq (continuous_apply 0) continuous_const)
      unfold η; fun_prop
    · rintro p ⟨h, h0⟩ i
      have h' : η p p = 1 := h
      unfold η at h'
      rw [h0] at h'
      have q : ∀ x : ℝ, x ^ 2 ≤ 1 → |x| ≤ 1 := fun x hx => sq_le x 1 zero_le_one (by simpa using hx)
      have n1 := sq_nonneg (p 1)
      have n2 := sq_nonneg (p 2)
      have n3 := sq_nonneg (p 3)
      have n4 := sq_nonneg (p 4)
      have c1 : |p 1| ≤ 1 := q _ (by nlinarith)
      have c2 : |p 2| ≤ 1 := q _ (by nlinarith)
      have c3 : |p 3| ≤ 1 := q _ (by nlinarith)
      have c4 : |p 4| ≤ 1 := q _ (by nlinarith)
      have c0 : |p 0| ≤ 1 := by rw [h0, abs_zero]; exact zero_le_one
      fin_cases i
      exacts [c0, c1, c2, c3, c4]
  · refine ⟨![0, 1, 0, 0, 0], ?_, rfl⟩
    show η _ _ = 1
    simp [η]
  · intro p k hp hk hpk hk0
    have hp' : η p p = 1 := hp
    have hmem : ∀ s : ℝ, p + s • k ∈ dS := by
      intro s
      show η _ _ = 1
      unfold η at *
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hp' + 2 * s * hpk + s ^ 2 * hk
    have hk00 : k 0 ≠ 0 := by
      intro h
      apply hk0
      unfold η at hk
      rw [h] at hk
      have z : ∀ i, k i ^ 2 ≤ 0 → k i = 0 := fun i hi => by
        exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hi (sq_nonneg _))
      funext i
      fin_cases i
      · exact h
      all_goals
        apply z
        simp
        nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3), sq_nonneg (k 4)]
    refine ⟨hmem, -p 0 / k 0, ⟨hmem _, ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    · rintro s ⟨_, hs⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs
      rw [eq_div_iff hk00]
      linarith
  · intro p u hp hu hpu hu0
    have hp' : η p p = 1 := hp
    have hmem : ∀ s : ℝ, Real.cosh s • p + Real.sinh s • u ∈ dS := by
      intro s
      show η _ _ = 1
      unfold η at *
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (Real.cosh s) ^ 2 * hp' + 2 * Real.cosh s * Real.sinh s * hpu +
        (Real.sinh s) ^ 2 * hu + Real.cosh_sq_sub_sinh_sq s
    have hlt : p 0 ^ 2 < u 0 ^ 2 := by
      unfold η at hp' hu hpu
      have cs : (p 1 * u 1 + p 2 * u 2 + p 3 * u 3 + p 4 * u 4) ^ 2 ≤
          (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + p 4 ^ 2) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2) := by
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          ![p 1, p 2, p 3, p 4] ![u 1, u 2, u 3, u 4]
        simpa [Fin.sum_univ_four] using this
      have e1 : p 1 * u 1 + p 2 * u 2 + p 3 * u 3 + p 4 * u 4 = p 0 * u 0 := by linarith
      have e2 : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + p 4 ^ 2 = 1 + p 0 ^ 2 := by nlinarith
      have e3 : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 = u 0 ^ 2 - 1 := by nlinarith
      rw [e1, e2, e3] at cs
      nlinarith
    have habs := abs_lt_of_sq_lt_sq hlt hu0.le
    obtain ⟨h1, h2⟩ := abs_lt.mp habs
    have hA : 0 < u 0 + p 0 := by linarith
    have hB : 0 < u 0 - p 0 := by linarith
    have key : ∀ s : ℝ, Real.cosh s * p 0 + Real.sinh s * u 0 = 0 ↔
        s = Real.log ((u 0 - p 0) / (u 0 + p 0)) / 2 := by
      intro s
      have e : Real.cosh s * p 0 + Real.sinh s * u 0 =
          Real.exp (-s) / 2 * (Real.exp (2 * s) * (u 0 + p 0) - (u 0 - p 0)) := by
        have h3 : Real.exp (-s) * Real.exp (2 * s) = Real.exp s := by
          rw [← Real.exp_add]; congr 1; ring
        rw [Real.cosh_eq, Real.sinh_eq]
        linear_combination (-(u 0 + p 0) / 2) * h3
      rw [e, mul_eq_zero]
      have hne : Real.exp (-s) / 2 ≠ 0 := by positivity
      simp only [hne, false_or, sub_eq_zero]
      constructor
      · intro h
        have : Real.exp (2 * s) = (u 0 - p 0) / (u 0 + p 0) := by
          rw [eq_div_iff hA.ne']; exact h
        rw [← this, Real.log_exp]; ring
      · intro h
        have : 2 * s = Real.log ((u 0 - p 0) / (u 0 + p 0)) := by rw [h]; ring
        rw [this, Real.exp_log (div_pos hB hA)]
        field_simp
    refine ⟨hmem, Real.log ((u 0 - p 0) / (u 0 + p 0)) / 2, ⟨hmem _, ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (key _).mpr rfl
    · rintro s ⟨_, hs⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs
      exact (key s).mp hs
  · intro T hT
    have hR : (0 : ℝ) < 1 + T ^ 2 := by positivity
    set R := Real.sqrt (1 + T ^ 2) with hRdef
    have hR0 : 0 < R := Real.sqrt_pos.mpr hR
    have hR2 : R ^ 2 = 1 + T ^ 2 := Real.sq_sqrt hR.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro p ⟨h0, h4, h⟩
      show η p p = 1
      unfold η
      rw [h0, h4]
      linear_combination h
    · refine bnd _ (|T| + R) ?_ ?_
      · refine IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const)
          (IsClosed.inter (isClosed_eq (continuous_apply 4) continuous_const)
            (isClosed_eq (by fun_prop) continuous_const))
      · rintro p ⟨h0, h4, h⟩ i
        have hM : 0 ≤ |T| + R := by positivity
        have hle : ∀ x : ℝ, x ^ 2 ≤ 1 + T ^ 2 → |x| ≤ |T| + R := by
          intro x hx
          have := sq_le x R hR0.le (by rw [hR2]; exact hx)
          linarith [abs_nonneg T]
        have n1 := sq_nonneg (p 1)
        have n2 := sq_nonneg (p 2)
        have n3 := sq_nonneg (p 3)
        have c0 : |p 0| ≤ |T| + R := by rw [h0]; linarith
        have c1 : |p 1| ≤ |T| + R := hle (p 1) (by linarith)
        have c2 : |p 2| ≤ |T| + R := hle (p 2) (by linarith)
        have c3 : |p 3| ≤ |T| + R := hle (p 3) (by linarith)
        have c4 : |p 4| ≤ |T| + R := by rw [h4, abs_zero]; exact hM
        fin_cases i
        exacts [c0, c1, c2, c3, c4]
    · refine ⟨![T, R, 0, 0, 0], rfl, rfl, ?_⟩
      simp [hR2]
    · rintro p ⟨h0, h4, h⟩
      have mk : ∀ e : ℝ, e ^ 2 = R ^ 2 →
          FutureNullNormal T p ![1 + T ^ 2, T * p 1, T * p 2, T * p 3, e] := by
        intro e he
        refine ⟨by simpa using hR, ?_, ?_, ?_⟩
        · simp [η]
          linear_combination (T ^ 2) * h + he + hR2
        · simp [η, h0, h4]
          linear_combination T * h
        · intro v v0 v4 hv
          unfold η at hv ⊢
          rw [v0] at hv
          rw [v4] at hv
          simp [v0, v4]
          linear_combination T * hv
      refine ⟨⟨_, _, mk R rfl, mk (-R) (by ring), ?_⟩, ?_⟩
      · rintro ⟨c, hc⟩
        have a := congrFun hc 0
        have b := congrFun hc 4
        simp at a b
        have : c = 1 := by
          have h' : (c - 1) * (1 + T ^ 2) = 0 := by linear_combination -a
          rcases mul_eq_zero.mp h' with h'' | h''
          · linarith
          · exact absurd h'' hR.ne'
        rw [this, one_mul] at b
        linarith
      · rintro k ⟨hk0, hkk, hpk, hv⟩ γ γ' a hγ hγ0 hd hd2 hunit
        have comp : ∀ i : Fin 5, ∀ s, HasDerivAt (fun s => γ s i) (γ' s i) s :=
          fun i s => (hasDerivAt_pi.mp (hd s)) i
        have comp2 : ∀ i : Fin 5, HasDerivAt (fun s => γ' s i) (a i) 0 :=
          fun i => (hasDerivAt_pi.mp hd2) i
        have const : ∀ i : Fin 5, ∀ c : ℝ, (∀ s, γ s i = c) → (∀ s, γ' s i = 0) ∧ a i = 0 := by
          intro i c hc
          have h1 : ∀ s, γ' s i = 0 := by
            intro s
            have e : (fun s => γ s i) = fun _ => c := funext hc
            have := comp i s
            rw [e] at this
            exact this.unique (hasDerivAt_const s c)
          refine ⟨h1, ?_⟩
          have e : (fun s => γ' s i) = fun _ => (0 : ℝ) := funext h1
          have := comp2 i
          rw [e] at this
          exact this.unique (hasDerivAt_const 0 0)
        obtain ⟨g0, a0⟩ := const 0 T (fun s => (hγ s).1)
        obtain ⟨g4, a4⟩ := const 4 0 (fun s => (hγ s).2.1)
        have d1 : ∀ s, γ s 1 * γ' s 1 + γ s 2 * γ' s 2 + γ s 3 * γ' s 3 = 0 := by
          intro s
          have hs := (((comp 1 s).pow 2).add ((comp 2 s).pow 2)).add ((comp 3 s).pow 2)
          have e : ((fun s => γ s 1) ^ 2 + (fun s => γ s 2) ^ 2 + (fun s => γ s 3) ^ 2) =
              fun _ => 1 + T ^ 2 := funext fun s => (hγ s).2.2
          rw [e] at hs
          have := hs.unique (hasDerivAt_const s _)
          push_cast at this
          linear_combination this / 2
        have d2 : γ' 0 1 * γ' 0 1 + p 1 * a 1 + (γ' 0 2 * γ' 0 2 + p 2 * a 2) +
            (γ' 0 3 * γ' 0 3 + p 3 * a 3) = 0 := by
          have hs := (((comp 1 0).mul (comp2 1)).add ((comp 2 0).mul (comp2 2))).add
            ((comp 3 0).mul (comp2 3))
          have e : ((fun s => γ s 1) * (fun s => γ' s 1) + (fun s => γ s 2) * (fun s => γ' s 2) +
              (fun s => γ s 3) * (fun s => γ' s 3)) = fun _ => (0 : ℝ) := funext d1
          rw [e] at hs
          have := hs.unique (hasDerivAt_const 0 0)
          rwa [hγ0] at this
        have unit : γ' 0 1 * γ' 0 1 + γ' 0 2 * γ' 0 2 + γ' 0 3 * γ' 0 3 = 1 := by
          unfold η at hunit
          rw [g0 0, g4 0] at hunit
          linarith
        have hpa : p 1 * a 1 + p 2 * a 2 + p 3 * a 3 = -1 := by linarith
        -- the spatial part of a null normal is parallel to the radial direction
        set m := k 1 * p 1 + k 2 * p 2 + k 3 * p 3 with hm
        have hmk : m = k 0 * T := by
          unfold η at hpk
          rw [h0, h4] at hpk
          rw [hm]; linarith
        have radial : (1 + T ^ 2) * (k 1 * a 1 + k 2 * a 2 + k 3 * a 3) =
            m * (p 1 * a 1 + p 2 * a 2 + p 3 * a 3) := by
          have := hv ![0, (1 + T ^ 2) * a 1 - (p 1 * a 1 + p 2 * a 2 + p 3 * a 3) * p 1,
            (1 + T ^ 2) * a 2 - (p 1 * a 1 + p 2 * a 2 + p 3 * a 3) * p 2,
            (1 + T ^ 2) * a 3 - (p 1 * a 1 + p 2 * a 2 + p 3 * a 3) * p 3, 0] rfl rfl (by
              simp [η]
              linear_combination (-(p 1 * a 1 + p 2 * a 2 + p 3 * a 3)) * h)
          simp [η] at this
          rw [hm]
          linear_combination this
        rw [hpa, hmk] at radial
        have val : η a k = k 1 * a 1 + k 2 * a 2 + k 3 * a 3 := by
          unfold η
          rw [a0, a4]
          ring
        rw [val]
        have : 0 < (1 + T ^ 2) * (k 1 * a 1 + k 2 * a 2 + k 3 * a 3) := by
          rw [radial]
          have := mul_neg_of_pos_of_neg hk0 hT
          linarith
        exact pos_of_mul_pos_right this hR.le
  · intro B S _ _ _ _ _ _ hS f hf ho
    have hcl : IsClopen (Set.range f) :=
      ⟨(isCompact_range hf).isClosed, ho.isOpen_range⟩
    have := hcl.eq_univ (Set.range_nonempty f)
    exact hS ⟨this ▸ isCompact_range hf⟩
