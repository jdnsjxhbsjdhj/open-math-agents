import OMAStatements.S_mo_155363

open OMA.S_mo_155363 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_155363.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Building / finite fixed-point set criterion for compact centraliser
    classical
    intro G X _ _ _ _ _ g hne hfin hstab
    let C : Set G := (Subgroup.centralizer ({g} : Set G) : Set G)
    have hclosed : IsClosed C := by
      have : C = {h : G | g * h = h * g} := by
        ext h
        simp [C, Subgroup.mem_centralizer_iff]
      rw [this]
      exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    obtain ⟨x0, hx0⟩ := hne
    let S : Set X := {y ∈ fixSet (X := X) g | ∃ h ∈ C, h • x0 = y}
    have hSfin : S.Finite := hfin.subset (fun _ hy => hy.1)
    let pick : X → G := fun y =>
      if hy : ∃ h ∈ C, h • x0 = y then hy.choose else 1
    have hpick_spec : ∀ y ∈ S, pick y ∈ C ∧ pick y • x0 = y := by
      intro y hy
      simp only [pick, dif_pos hy.2]
      exact hy.2.choose_spec
    have hsub : C ⊆ ⋃ y ∈ S, (fun k => pick y * k) '' (MulAction.stabilizer G x0 : Set G) := by
      intro h hh
      have hfix : h • x0 ∈ fixSet (X := X) g := by
        change g • (h • x0) = h • x0
        rw [← mul_smul]
        have hcomm : g * h = h * g := by
          simpa [C, Subgroup.mem_centralizer_iff] using hh
        rw [hcomm, mul_smul, hx0]
      have hyS : h • x0 ∈ S := ⟨hfix, h, hh, rfl⟩
      refine Set.mem_biUnion hyS ⟨(pick (h • x0))⁻¹ * h, ?_, ?_⟩
      · change ((pick (h • x0))⁻¹ * h) • x0 = x0
        have hp := (hpick_spec (h • x0) hyS).2
        rw [mul_smul]
        nth_rw 2 [← hp]
        exact inv_smul_smul (pick (h • x0)) x0
      · simp
    have hUcomp : IsCompact (⋃ y ∈ S, (fun k => pick y * k) '' (MulAction.stabilizer G x0 : Set G)) := by
      refine hSfin.isCompact_biUnion (fun y _ => ?_)
      exact (hstab x0).image (continuous_const.mul continuous_id)
    exact hUcomp.of_isClosed_subset hclosed hsub
  · -- Part 2: Explicit centraliser of elliptic element [[0, -1], [1, 0]] in SL(2, K)
    intro K _ h
    constructor
    · rintro ⟨hdet, hcomm⟩
      have h00 := congr_fun (congr_fun hcomm 0) 0
      have h01 := congr_fun (congr_fun hcomm 0) 1
      have h10 := congr_fun (congr_fun hcomm 1) 0
      have h11 := congr_fun (congr_fun hcomm 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        mul_zero, mul_one, mul_neg, zero_add, add_zero] at h00 h01 h10 h11
      have ha : h 1 1 = h 0 0 := by linear_combination h01
      have hb : h 0 1 = -h 1 0 := by linear_combination h00
      refine ⟨h 0 0, h 1 0, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [ha, hb]
      · rw [Matrix.det_fin_two, ha, hb] at hdet
        linear_combination hdet
    · rintro ⟨a, b, rfl, hab⟩
      constructor
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        linear_combination hab
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
  · -- Part 3: Boundedness of elliptic centraliser under anisotropic valuation
    intro K Γ₀ _ _ v haniso a b hab
    have hmax : max (v (a ^ 2)) (v (b ^ 2)) = 1 := by
      rw [← haniso a b, hab, map_one]
    have ha2 : v a ^ 2 ≤ 1 := by
      rw [← map_pow]
      exact le_of_max_le_left hmax.le
    have hb2 : v b ^ 2 ≤ 1 := by
      rw [← map_pow]
      exact le_of_max_le_right hmax.le
    constructor
    · by_contra hlt
      push_neg at hlt
      have : 1 < v a ^ 2 := by
        rw [sq]
        have h1 : v a ≤ v a * v a := by
          simpa using mul_le_mul_of_nonneg_left hlt.le (zero_le' (a := v a))
        exact lt_of_lt_of_le hlt h1
      exact not_lt_of_ge ha2 this
    · by_contra hlt
      push_neg at hlt
      have : 1 < v b ^ 2 := by
        rw [sq]
        have h1 : v b ≤ v b * v b := by
          simpa using mul_le_mul_of_nonneg_left hlt.le (zero_le' (a := v b))
        exact lt_of_lt_of_le hlt h1
      exact not_lt_of_ge hb2 this
  · -- Part 4: Over F_p with p = 3 mod 4, a^2 + b^2 = 0 -> a = 0 and b = 0
    intro p _ hp a b hab
    have hnsq : ¬ IsSquare (-1 : ZMod p) := by
      intro hsq
      have hmod := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
      omega
    by_contra hnot
    push_neg at hnot
    by_cases hb : b = 0
    · have ha : a = 0 := by
        rw [hb] at hab
        have : a ^ 2 = 0 := by linear_combination hab
        exact eq_zero_of_pow_eq_zero this
      exact hnot ha hb
    · apply hnsq
      refine ⟨a * b⁻¹, ?_⟩
      field_simp [hb]
      linear_combination -hab
  · -- Part 5: Explicit centraliser of hyperbolic element diag(lam, lam^-1) in SL(2, K)
    intro K _ lam hlam hsq h
    constructor
    · rintro ⟨hdet, hcomm⟩
      have h01 := congr_fun (congr_fun hcomm 0) 1
      have h10 := congr_fun (congr_fun hcomm 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        mul_zero, zero_mul, add_zero, zero_add] at h01 h10
      have hne : lam - lam⁻¹ ≠ 0 := by
        intro heq
        apply hsq
        have : lam * (lam - lam⁻¹) = 0 := by rw [heq, mul_zero]
        have : lam ^ 2 - 1 = 0 := by
          rw [mul_sub, mul_inv_cancel₀ hlam] at this
          simpa [sq] using this
        linear_combination this
      have hb0 : h 0 1 = 0 := by
        have : h 0 1 * (lam⁻¹ - lam) = 0 := by linear_combination h01
        rcases mul_eq_zero.mp this with hb | hlam'
        · exact hb
        · exfalso; apply hne; linear_combination -hlam'
      have hc0 : h 1 0 = 0 := by
        have : h 1 0 * (lam - lam⁻¹) = 0 := by linear_combination h10
        rcases mul_eq_zero.mp this with hc | hlam'
        · exact hc
        · exact absurd hlam' hne
      rw [Matrix.det_fin_two, hb0, hc0] at hdet
      have haa : h 0 0 * h 1 1 = 1 := by linear_combination hdet
      have ha0 : h 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one haa
      have hd : h 1 1 = (h 0 0)⁻¹ := eq_inv_of_mul_eq_one_right haa
      refine ⟨h 0 0, ha0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb0, hc0, hd]
    · rintro ⟨a, ha, rfl⟩
      constructor
      · rw [Matrix.det_fin_two]
        simp [mul_inv_cancel₀ ha]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · -- Part 6: Unboundedness of hyperbolic centraliser
    intro K Γ₀ _ _ v pi hpi n
    have hpi0 : pi ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hpi
      exact not_lt_of_ge (zero_le_one' Γ₀) hpi
    refine ⟨!![pi ^ n, 0; 0, (pi ^ n)⁻¹], ?_, ?_, map_pow v pi n, ?_⟩
    · rw [Matrix.det_fin_two]
      simp [mul_inv_cancel₀ (pow_ne_zero n hpi0)]
    · intro lam
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · intro hn
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.head_cons, map_pow]
      exact one_lt_pow' hpi hn.ne'
