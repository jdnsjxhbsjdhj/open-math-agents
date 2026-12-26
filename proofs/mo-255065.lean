import OMAStatements.S_mo_255065

open OMA.S_mo_255065

theorem OMA.solution : type_of% @OMA.S_mo_255065.main := by
  have gauge : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → ((∃ f, Gauge a b f) ↔ 0 < a * b) := by
    intro a b ha hb
    constructor
    · rintro ⟨f, hf, h0, he⟩
      have hs : 0 < f 0 * f 1 := by
        rcases lt_or_gt_of_ne (mul_ne_zero (h0 0) (h0 1)) with hlt | hlt
        swap
        · exact hlt
        exfalso
        have : (0 : ℝ) ∈ Set.uIcc (f 0) (f 1) := by
          rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Set.uIcc_of_ge (by linarith)]; exact ⟨h2.le, h1.le⟩
          · rw [Set.uIcc_of_le (by linarith)]; exact ⟨h1.le, h2.le⟩
        obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hf.continuousOn this
        exact h0 t ht
      have e := he 0
      rw [zero_add] at e
      have : a * b * f 0 ^ 2 = a ^ 2 * (f 0 * f 1) := by
        linear_combination (-(a * f 0)) * e
      have h2 : 0 < a ^ 2 * (f 0 * f 1) := mul_pos (by positivity) hs
      rw [← this] at h2
      exact pos_of_mul_pos_left h2 (sq_nonneg _)
    · intro hab
      have hr : 0 < b / a := by
        have : b / a = a * b / a ^ 2 := by field_simp
        rw [this]; exact div_pos hab (by positivity)
      refine ⟨fun t => (b / a) ^ t, ?_, fun t => (Real.rpow_pos_of_pos hr t).ne', fun t => ?_⟩
      · exact continuous_const.rpow continuous_id (fun _ => Or.inl hr.ne')
      · show (b / a) ^ (t + 1) * a = b * (b / a) ^ t
        rw [Real.rpow_add hr, Real.rpow_one]
        field_simp
  refine ⟨gauge, ?_, ?_, ?_⟩
  · intro a b
    constructor
    · rintro ⟨g, hg, he⟩
      exact mul_left_cancel₀ hg (by rw [he, mul_comm])
    · rintro rfl
      exact ⟨1, one_ne_zero, by ring⟩
  · intro a ha
    have key : ∀ (t : ℝ) (n : ℤ), a ^ (t + (n : ℝ)) = a ^ t * a ^ n := by
      intro t n
      rw [Real.rpow_add ha, Real.rpow_intCast]
    have hc : Continuous (fun t : ℝ => a ^ t) :=
      continuous_const.rpow continuous_id (fun _ => Or.inl ha.ne')
    have hp : ∀ t : ℝ, a ^ t ≠ 0 := fun t => (Real.rpow_pos_of_pos ha t).ne'
    let F : Total 1 → Total a := Quot.lift (fun p => Quot.mk _ (p.1, a ^ p.1 * p.2)) (by
      rintro p q ⟨n, h1, h2⟩
      apply Quot.sound
      refine ⟨n, h1, ?_⟩
      simp only [one_zpow, one_mul] at h2
      simp only [h1, h2, key]
      ring)
    let B : Total a → Total 1 := Quot.lift (fun p => Quot.mk _ (p.1, (a ^ p.1)⁻¹ * p.2)) (by
      rintro p q ⟨n, h1, h2⟩
      apply Quot.sound
      refine ⟨n, h1, ?_⟩
      have hz : a ^ n ≠ 0 := zpow_ne_zero _ ha.ne'
      simp only [h1, h2, key, one_zpow, one_mul]
      field_simp)
    refine ⟨{ toFun := F, invFun := B, left_inv := ?_, right_inv := ?_,
              continuous_toFun := ?_, continuous_invFun := ?_ }, fun t v => rfl⟩
    · intro x
      induction x using Quot.ind with
      | mk p =>
        show Quot.mk _ (p.1, (a ^ p.1)⁻¹ * (a ^ p.1 * p.2)) = Quot.mk _ p
        rw [inv_mul_cancel_left₀ (hp _)]
    · intro x
      induction x using Quot.ind with
      | mk p =>
        show Quot.mk _ (p.1, a ^ p.1 * ((a ^ p.1)⁻¹ * p.2)) = Quot.mk _ p
        rw [mul_inv_cancel_left₀ (hp _)]
    · refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
      exact continuous_fst.prodMk ((hc.comp continuous_fst).mul continuous_snd)
    · refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
      exact continuous_fst.prodMk (((hc.comp continuous_fst).inv₀ (fun p => hp p.1)).mul continuous_snd)
  · intro G X V _ _ _ _ _ χ h _ he hχ
    refine ⟨{ toFun := fun p => (p.1, Real.exp (h p.1) • p.2),
              invFun := fun p => (p.1, Real.exp (-h p.1) • p.2),
              left_inv := ?_, right_inv := ?_ }, fun x v => rfl, fun g x v => ?_⟩
    · intro p
      simp [smul_smul, ← Real.exp_add]
    · intro p
      simp [smul_smul, ← Real.exp_add]
    · show (g • x, Real.exp (h (g • x)) • v) = (g • x, χ g • Real.exp (h x) • v)
      rw [he, Real.exp_add, Real.exp_log (hχ g), mul_comm, smul_smul]
