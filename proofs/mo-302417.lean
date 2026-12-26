import OMAStatements.S_mo_302417

theorem OMA.solution : type_of% @OMA.S_mo_302417.main := by
  constructor
  · intro n W _ _ deg w J h
    have key : ∀ i, deg i ≠ ⊥ → 2 * i = n ∧ Even i := by
      intro i hi
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hi
      have hp := h.positive i u hu hu0
      have hJ := h.J_deg i u hu
      have h2 : 2 * i = n := by
        by_contra hne
        rw [h.pairing i i (by omega) u hu _ hJ] at hp
        exact lt_irrefl _ hp
      refine ⟨h2, ?_⟩
      rcases Int.even_or_odd i with he | ho
      · exact he
      exfalso
      have hsgn : (i * i).negOnePow = -1 := Int.negOnePow_odd _ (ho.mul ho)
      have a := h.antisymm i i u hu _ hJ
      rw [hsgn] at a
      have b : w (J u) u = -(w u (J u)) := by
        have c := h.J_inv (J u) u
        rw [h.J_sq] at c
        rw [← c]
        simp
      simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
        neg_neg, one_mul] at a
      rw [b] at a
      linarith
    refine ⟨key, fun ⟨i, hi⟩ => ?_⟩
    obtain ⟨h2, r, hr⟩ := key i hi
    exact ⟨r, by omega⟩
  · intro n hn
    let w : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun u v => u.1 * v.2 - u.2 * v.1)
        (by intros; simp; ring) (by intros; simp; ring)
        (by intros; simp; ring) (by intros; simp; ring)
    let J : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      (-LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)
    let deg : ℤ → Submodule ℝ (ℝ × ℝ) := fun i => if 2 * i = n then ⊤ else ⊥
    have hw : ∀ u v, w u v = u.1 * v.2 - u.2 * v.1 := fun _ _ => rfl
    have hJ : ∀ u, J u = (-u.2, u.1) := fun _ => rfl
    have hdeg : ∀ i (u : ℝ × ℝ), u ∈ deg i → u ≠ 0 → 2 * i = n := by
      intro i u hu hu0
      by_contra hne
      simp only [deg, if_neg hne, Submodule.mem_bot] at hu
      exact hu0 hu
    refine ⟨deg, w, J, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j hij u hu v hv
      by_cases hu0 : u = 0
      · simp [hu0]
      by_cases hv0 : v = 0
      · simp [hv0]
      have h1 := hdeg i u hu hu0
      have h2 := hdeg j v hv hv0
      omega
    · intro i j u hu v hv
      by_cases hu0 : u = 0
      · simp [hu0]
      have h1 := hdeg i u hu hu0
      have hi : Even i := by
        obtain ⟨k, hk⟩ := hn
        exact ⟨k, by omega⟩
      have hs : (i * j).negOnePow = 1 := Int.negOnePow_even _ (hi.mul_right j)
      rw [hs, hw, hw]
      simp
      ring
    · intro i u hu
      by_cases h : 2 * i = n
      · simp [deg, h]
      · simp only [deg, if_neg h, Submodule.mem_bot] at hu ⊢
        simp [hu]
    · intro u
      rw [hJ, hJ]
      rfl
    · intro u v
      simp only [hJ, hw]
      ring
    · intro i u _ hu0
      rw [hJ, hw]
      have : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hu0 (Prod.ext hc.1 hc.2)
      rcases this with h | h
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg u.2]
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg u.1]
    · have : 2 * (n / 2) = n := by
        obtain ⟨k, hk⟩ := hn
        omega
      simp [deg, this]
    · intro u hu0
      refine ⟨J u, ?_⟩
      rw [hJ, hw]
      intro h
      apply hu0
      have h1 : u.1 = 0 := by nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2]
      have h2 : u.2 = 0 := by nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2]
      exact Prod.ext h1 h2
