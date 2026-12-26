import OMAReductions.R_mo_450079_R1

private def InQuadRing (lam mu x y : ℝ) : Prop :=
  ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * lam ∧ y = (a : ℝ) + (b : ℝ) * mu

private lemma inQuadRing_zero (lam mu : ℝ) : InQuadRing lam mu 0 0 :=
  ⟨0, 0, by simp, by simp⟩

private lemma inQuadRing_one (lam mu : ℝ) : InQuadRing lam mu 1 1 :=
  ⟨1, 0, by simp, by simp⟩

private lemma inQuadRing_gen (lam mu : ℝ) : InQuadRing lam mu lam mu :=
  ⟨0, 1, by simp, by simp⟩

private lemma inQuadRing_add {lam mu x₁ y₁ x₂ y₂ : ℝ}
    (h₁ : InQuadRing lam mu x₁ y₁) (h₂ : InQuadRing lam mu x₂ y₂) :
    InQuadRing lam mu (x₁ + x₂) (y₁ + y₂) := by
  rcases h₁ with ⟨a₁, b₁, hx₁, hy₁⟩
  rcases h₂ with ⟨a₂, b₂, hx₂, hy₂⟩
  exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; linarith, by push_cast; linarith⟩

private lemma inQuadRing_neg {lam mu x y : ℝ} (h : InQuadRing lam mu x y) :
    InQuadRing lam mu (-x) (-y) := by
  rcases h with ⟨a, b, hx, hy⟩
  exact ⟨-a, -b, by push_cast; linarith, by push_cast; linarith⟩

private lemma inQuadRing_sub {lam mu x₁ y₁ x₂ y₂ : ℝ}
    (h₁ : InQuadRing lam mu x₁ y₁) (h₂ : InQuadRing lam mu x₂ y₂) :
    InQuadRing lam mu (x₁ - x₂) (y₁ - y₂) := by
  simpa [sub_eq_add_neg] using inQuadRing_add h₁ (inQuadRing_neg h₂)

private lemma inQuadRing_mul {lam mu : ℝ} {t d : ℤ}
    (hsum : lam + mu = (t : ℝ)) (hprod : lam * mu = (d : ℝ))
    {x₁ y₁ x₂ y₂ : ℝ}
    (h₁ : InQuadRing lam mu x₁ y₁) (h₂ : InQuadRing lam mu x₂ y₂) :
    InQuadRing lam mu (x₁ * x₂) (y₁ * y₂) := by
  rcases h₁ with ⟨a₁, b₁, hx₁, hy₁⟩
  rcases h₂ with ⟨a₂, b₂, hx₂, hy₂⟩
  have hlam2 : lam * lam = (t : ℝ) * lam - (d : ℝ) := by
    linear_combination lam * hsum - hprod
  have hmu2 : mu * mu = (t : ℝ) * mu - (d : ℝ) := by
    linear_combination mu * hsum - hprod
  refine ⟨a₁ * a₂ - b₁ * b₂ * d, a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * t, ?_, ?_⟩
  · rw [hx₁, hx₂]; push_cast; linear_combination (b₁ : ℝ) * (b₂ : ℝ) * hlam2
  · rw [hy₁, hy₂]; push_cast; linear_combination (b₁ : ℝ) * (b₂ : ℝ) * hmu2

private lemma int_eq_zero_of_abs_lt_one {z : ℤ} (h : |(z : ℝ)| < 1) : z = 0 := by
  have h' : (-1 : ℝ) < (z : ℝ) ∧ (z : ℝ) < 1 := abs_lt.mp h
  have h1 : (-1 : ℤ) < z := by exact_mod_cast h'.1
  have h2 : z < (1 : ℤ) := by exact_mod_cast h'.2
  omega

private lemma inQuadRing_eq_zero_of_abs_lt_one {lam mu : ℝ} {t d : ℤ}
    (hsum : lam + mu = (t : ℝ)) (hprod : lam * mu = (d : ℝ))
    {x y : ℝ} (h : InQuadRing lam mu x y) (hx : |x| < 1) (hy : |y| < 1) :
    x = 0 ∧ y = 0 := by
  rcases h with ⟨a, b, rfl, rfl⟩
  have hmul : ((a : ℝ) + (b : ℝ) * lam) * ((a : ℝ) + (b : ℝ) * mu) =
      ((a * a + a * b * t + b * b * d : ℤ) : ℝ) := by
    push_cast
    linear_combination (a : ℝ) * (b : ℝ) * hsum + (b : ℝ) * (b : ℝ) * hprod
  have habs_mul : |((a * a + a * b * t + b * b * d : ℤ) : ℝ)| < 1 := by
    rw [← hmul, abs_mul]
    nlinarith [abs_nonneg ((a : ℝ) + (b : ℝ) * lam), abs_nonneg ((a : ℝ) + (b : ℝ) * mu)]
  have hnorm0 : a * a + a * b * t + b * b * d = 0 := int_eq_zero_of_abs_lt_one habs_mul
  have hxy0 : ((a : ℝ) + (b : ℝ) * lam) * ((a : ℝ) + (b : ℝ) * mu) = 0 := by
    rw [hmul, hnorm0]; simp
  have hadd : ((a : ℝ) + (b : ℝ) * lam) + ((a : ℝ) + (b : ℝ) * mu) =
      ((2 * a + b * t : ℤ) : ℝ) := by
    push_cast
    linear_combination (b : ℝ) * hsum
  rcases mul_eq_zero.mp hxy0 with hx0 | hy0
  · have hy_int : (a : ℝ) + (b : ℝ) * mu = ((2 * a + b * t : ℤ) : ℝ) := by linarith
    have hz0 : 2 * a + b * t = 0 := int_eq_zero_of_abs_lt_one (by rwa [← hy_int])
    exact ⟨hx0, by rw [hy_int, hz0]; simp⟩
  · have hx_int : (a : ℝ) + (b : ℝ) * lam = ((2 * a + b * t : ℤ) : ℝ) := by linarith
    have hz0 : 2 * a + b * t = 0 := int_eq_zero_of_abs_lt_one (by rwa [← hx_int])
    exact ⟨by rw [hx_int, hz0]; simp, hy0⟩

private def HasQuadEntries (lam mu : ℝ) (g : OMA.S_mo_450079.SL2 × OMA.S_mo_450079.SL2) : Prop :=
  ∀ i j : Fin 2,
    InQuadRing lam mu ((g.1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
      ((g.2 : Matrix (Fin 2) (Fin 2) ℝ) i j)

theorem OMA.solution : OMA.R_mo_450079_R1.H2 := by
  intro lam mu t d hsum hprod A B hA1 hA2 hB1 hB2
  have hcl : ∀ g ∈ Subgroup.closure ({A, B} : Set (OMA.S_mo_450079.SL2 × OMA.S_mo_450079.SL2)),
      HasQuadEntries lam mu g := by
    intro g hg
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · intro i j
        rw [hA1, hA2]
        fin_cases i <;> fin_cases j <;> simp [inQuadRing_one, inQuadRing_zero, inQuadRing_gen]
      · intro i j
        rw [hB1, hB2]
        fin_cases i <;> fin_cases j <;> simp [inQuadRing_one, inQuadRing_zero]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [inQuadRing_one, inQuadRing_zero]
    · intro x y _ _ hx hy i j
      simp only [Prod.fst_mul, Prod.snd_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.mul_apply, Fin.sum_univ_two]
      exact inQuadRing_add (inQuadRing_mul hsum hprod (hx i 0) (hy 0 j))
        (inQuadRing_mul hsum hprod (hx i 1) (hy 1 j))
    · intro x _ hx i j
      simp only [Prod.fst_inv, Prod.snd_inv, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j
      · simpa using hx 1 1
      · simpa using inQuadRing_neg (hx 0 1)
      · simpa using inQuadRing_neg (hx 1 0)
      · simpa using hx 0 0
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  let entry1 (i j : Fin 2) : OMA.S_mo_450079.SL2 × OMA.S_mo_450079.SL2 → ℝ :=
    fun h => (h.1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  let entry2 (i j : Fin 2) : OMA.S_mo_450079.SL2 × OMA.S_mo_450079.SL2 → ℝ :=
    fun h => (h.2 : Matrix (Fin 2) (Fin 2) ℝ) i j
  have hc1 : ∀ i j : Fin 2, Continuous (entry1 i j) := fun i j =>
    ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_induced_dom.comp continuous_fst)))
  have hc2 : ∀ i j : Fin 2, Continuous (entry2 i j) := fun i j =>
    ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_induced_dom.comp continuous_snd)))
  let U : Set (OMA.S_mo_450079.SL2 × OMA.S_mo_450079.SL2) :=
    ⋂ (i : Fin 2) (j : Fin 2),
      {h | |entry1 i j h - entry1 i j g.1| < 1} ∩ {h | |entry2 i j h - entry2 i j g.1| < 1}
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt (((hc1 i j).sub continuous_const).abs) continuous_const
    · exact isOpen_lt (((hc2 i j).sub continuous_const).abs) continuous_const
  have hpre : (Subtype.val ⁻¹' U : Set (Subgroup.closure ({A, B} : Set _))) = {g} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, U, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hclose
      have hsub : HasQuadEntries lam mu h.1 := hcl h.1 h.2
      have hgsub : HasQuadEntries lam mu g.1 := hcl g.1 g.2
      have heq : ∀ i j : Fin 2,
          (h.1.1 : Matrix (Fin 2) (Fin 2) ℝ) i j = (g.1.1 : Matrix (Fin 2) (Fin 2) ℝ) i j ∧
          (h.1.2 : Matrix (Fin 2) (Fin 2) ℝ) i j = (g.1.2 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
        intro i j
        have hdiff := inQuadRing_sub (hsub i j) (hgsub i j)
        have ⟨h1, h2⟩ := hclose i j
        have ⟨hz1, hz2⟩ := inQuadRing_eq_zero_of_abs_lt_one hsum hprod hdiff h1 h2
        exact ⟨sub_eq_zero.mp hz1, sub_eq_zero.mp hz2⟩
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        ext i j
        exact (heq i j).1
      · apply Subtype.ext
        ext i j
        exact (heq i j).2
    · rintro rfl i j
      simp
  rw [← hpre]
  exact hU_open.preimage continuous_subtype_val
