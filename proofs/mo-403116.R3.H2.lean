import OMAReductions.R_mo_403116_R3

-- Step mo-403116.R3.H2: extend a partial projective resolution by resolving the kernel in degree 6
-- Credit: @longvvy

namespace OMA.R_mo_403116_R3.ProofH2

open CategoryTheory CategoryTheory.Limits

section General

variable {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞]

private noncomputable def qπ0 (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) : Q.complex.X 0 ⟶ kernel (C.d 6 5) :=
  Q.π.f 0 ≫ eqToHom (ChainComplex.single₀_obj_zero (kernel (C.d 6 5)))

private lemma qπ0_epi (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) : Epi (qπ0 C Q) := by
  unfold qπ0
  exact epi_comp _ _

private lemma qπ0_zero (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) :
    Q.complex.d 1 0 ≫ qπ0 C Q = 0 := by
  rw [qπ0, ← Category.assoc, Q.complex_d_comp_π_f_zero, zero_comp]

private lemma qπ0_exact (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) :
    (ShortComplex.mk (Q.complex.d 1 0) (qπ0 C Q) (qπ0_zero C Q)).Exact := by
  let e : ShortComplex.mk (Q.complex.d 1 0) (Q.π.f 0) Q.complex_d_comp_π_f_zero ≅
      ShortComplex.mk (Q.complex.d 1 0) (qπ0 C Q) (qπ0_zero C Q) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (eqToIso (ChainComplex.single₀_obj_zero (kernel (C.d 6 5))))
      (by simp)
      (by simp [qπ0, eqToIso])
  exact (ShortComplex.exact_iff_of_iso e).1 Q.exact₀

private noncomputable def extX (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) : ℕ → 𝒞
  | 0 => C.X 0
  | 1 => C.X 1
  | 2 => C.X 2
  | 3 => C.X 3
  | 4 => C.X 4
  | 5 => C.X 5
  | 6 => C.X 6
  | n + 7 => Q.complex.X n

private noncomputable def extD (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) :
    ∀ n : ℕ, extX C Q (n + 1) ⟶ extX C Q n
  | 0 => C.d 1 0
  | 1 => C.d 2 1
  | 2 => C.d 3 2
  | 3 => C.d 4 3
  | 4 => C.d 5 4
  | 5 => C.d 6 5
  | 6 => qπ0 C Q ≫ kernel.ι (C.d 6 5)
  | n + 7 => Q.complex.d (n + 1) n

private lemma extD_sq (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) :
    ∀ n : ℕ, extD C Q (n + 1) ≫ extD C Q n = 0
  | 0 => C.d_comp_d 2 1 0
  | 1 => C.d_comp_d 3 2 1
  | 2 => C.d_comp_d 4 3 2
  | 3 => C.d_comp_d 5 4 3
  | 4 => C.d_comp_d 6 5 4
  | 5 => by
    change (qπ0 C Q ≫ kernel.ι (C.d 6 5)) ≫ C.d 6 5 = 0
    rw [Category.assoc, kernel.condition, comp_zero]
  | 6 => by
    change Q.complex.d 1 0 ≫ (qπ0 C Q ≫ kernel.ι (C.d 6 5)) = 0
    rw [← Category.assoc, qπ0_zero C Q, zero_comp]
  | n + 7 => Q.complex.d_comp_d (n + 2) (n + 1) n

private noncomputable def extComplex (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) : ChainComplex 𝒞 ℕ :=
  ChainComplex.of (extX C Q) (extD C Q) (extD_sq C Q)

private lemma extComplex_d_eq (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) (n : ℕ) :
    (extComplex C Q).d (n + 1) n = extD C Q n :=
  ChainComplex.of_d (extX C Q) (extD C Q) n

private lemma extComplex_projective (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5)))
    (hproj : ∀ i ≤ 6, Projective (C.X i)) (n : ℕ) :
    Projective ((extComplex C Q).X n) := by
  match n with
  | 0 => exact hproj 0 (by decide)
  | 1 => exact hproj 1 (by decide)
  | 2 => exact hproj 2 (by decide)
  | 3 => exact hproj 3 (by decide)
  | 4 => exact hproj 4 (by decide)
  | 5 => exact hproj 5 (by decide)
  | 6 => exact hproj 6 (by decide)
  | k + 7 => exact Q.projective k

private lemma extComplex_exactAt_succ (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5)))
    (hC : ∀ i < 5, C.ExactAt (i + 1)) (n : ℕ) :
    (extComplex C Q).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', extComplex,
    ChainComplex.of_d]
  match n with
  | 0 =>
    have := hC 0 (by decide)
    rw [C.exactAt_iff' 2 1 0 (by simp) (by simp)] at this
    exact this
  | 1 =>
    have := hC 1 (by decide)
    rw [C.exactAt_iff' 3 2 1 (by simp) (by simp)] at this
    exact this
  | 2 =>
    have := hC 2 (by decide)
    rw [C.exactAt_iff' 4 3 2 (by simp) (by simp)] at this
    exact this
  | 3 =>
    have := hC 3 (by decide)
    rw [C.exactAt_iff' 5 4 3 (by simp) (by simp)] at this
    exact this
  | 4 =>
    have := hC 4 (by decide)
    rw [C.exactAt_iff' 6 5 4 (by simp) (by simp)] at this
    exact this
  | 5 =>
    have hz : (qπ0 C Q ≫ kernel.ι (C.d 6 5)) ≫ C.d 6 5 = 0 := by
      rw [Category.assoc, kernel.condition, comp_zero]
    let α : ShortComplex.mk (qπ0 C Q ≫ kernel.ι (C.d 6 5)) (C.d 6 5) hz ⟶
        ShortComplex.mk (kernel.ι (C.d 6 5)) (C.d 6 5) (kernel.condition _) :=
      { τ₁ := qπ0 C Q
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _ }
    have : Epi α.τ₁ := qπ0_epi C Q
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).2
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (C.d 6 5)))
  | 6 =>
    have hz : Q.complex.d 1 0 ≫ (qπ0 C Q ≫ kernel.ι (C.d 6 5)) = 0 := by
      rw [← Category.assoc, qπ0_zero C Q, zero_comp]
    let α : ShortComplex.mk (Q.complex.d 1 0) (qπ0 C Q) (qπ0_zero C Q) ⟶
        ShortComplex.mk (Q.complex.d 1 0) (qπ0 C Q ≫ kernel.ι (C.d 6 5)) hz :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := kernel.ι (C.d 6 5) }
    have : Mono α.τ₃ := by dsimp [α]; infer_instance
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).1 (qπ0_exact C Q)
  | k + 7 =>
    exact Q.exact_succ k

private noncomputable def extResolution {A : 𝒞} (C : ChainComplex 𝒞 ℕ) (a : C.X 0 ⟶ A)
    (h : C.d 1 0 ≫ a = 0) (ha : Epi a) (h0 : (ShortComplex.mk (C.d 1 0) a h).Exact)
    (hproj : ∀ i ≤ 6, Projective (C.X i)) (hC : ∀ i < 5, C.ExactAt (i + 1))
    (Q : ProjectiveResolution (kernel (C.d 6 5))) : ProjectiveResolution A :=
  let a' : (extComplex C Q).X 0 ⟶ A := a
  let ha' : (extComplex C Q).d 1 0 ≫ a' = 0 := by
    rw [extComplex_d_eq C Q 0]
    exact h
  { complex := extComplex C Q
    projective := extComplex_projective C Q hproj
    π := (ChainComplex.toSingle₀Equiv (extComplex C Q) A).symm ⟨a', ha'⟩
    quasiIso := ⟨fun n => by
      cases n with
      | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
        · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨h0, ha⟩
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by
              have hd0 : ChainComplex.of.d (extX C Q) (extD C Q) 1 0 = extD C Q 0 :=
                ChainComplex.of_d (extX C Q) (extD C Q) 0
              change 𝟙 (extX C Q 1) ≫ extD C Q 0 =
                ChainComplex.of.d (extX C Q) (extD C Q) 1 0 ≫ 𝟙 (extX C Q 0)
              rw [hd0, Category.id_comp, Category.comp_id])
            (by
              have h0f :
                  ((ChainComplex.toSingle₀Equiv (extComplex C Q) A).symm ⟨a', ha'⟩).f 0 = a' :=
                ChainComplex.toSingle₀Equiv_symm_apply_f_zero a' ha'
              change 𝟙 ((extComplex C Q).X 0) ≫ a' =
                ((ChainComplex.toSingle₀Equiv (extComplex C Q) A).symm ⟨a', ha'⟩).f 0 ≫ 𝟙 A
              rw [h0f, Category.id_comp]
              exact (Category.comp_id a').symm)
        all_goals rfl
      | succ m =>
        rw [quasiIsoAt_iff_exactAt']
        · exact extComplex_exactAt_succ C Q hC m
        · exact ChainComplex.exactAt_succ_single_obj _ _⟩ }

private noncomputable def extE (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) :
    ∀ i : ℕ, (extComplex C Q).X i ⟶ C.X i
  | 0 => 𝟙 (C.X 0)
  | 1 => 𝟙 (C.X 1)
  | 2 => 𝟙 (C.X 2)
  | 3 => 𝟙 (C.X 3)
  | 4 => 𝟙 (C.X 4)
  | 5 => 𝟙 (C.X 5)
  | 6 => 𝟙 (C.X 6)
  | _ + 7 => 0

private lemma extE_isIso (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) :
    ∀ i ≤ 6, IsIso (extE C Q i)
  | 0, _ => by change IsIso (𝟙 (C.X 0)); infer_instance
  | 1, _ => by change IsIso (𝟙 (C.X 1)); infer_instance
  | 2, _ => by change IsIso (𝟙 (C.X 2)); infer_instance
  | 3, _ => by change IsIso (𝟙 (C.X 3)); infer_instance
  | 4, _ => by change IsIso (𝟙 (C.X 4)); infer_instance
  | 5, _ => by change IsIso (𝟙 (C.X 5)); infer_instance
  | 6, _ => by change IsIso (𝟙 (C.X 6)); infer_instance
  | _ + 7, hi => absurd hi (by omega)

private lemma extE_comm (C : ChainComplex 𝒞 ℕ)
    (Q : ProjectiveResolution (kernel (C.d 6 5))) :
    ∀ i < 6, (extComplex C Q).d (i + 1) i ≫ extE C Q i = extE C Q (i + 1) ≫ C.d (i + 1) i
  | 0, _ => by
    rw [extComplex_d_eq C Q 0]
    change C.d 1 0 ≫ 𝟙 (C.X 0) = 𝟙 (C.X 1) ≫ C.d 1 0
    rw [Category.comp_id, Category.id_comp]
  | 1, _ => by
    rw [extComplex_d_eq C Q 1]
    change C.d 2 1 ≫ 𝟙 (C.X 1) = 𝟙 (C.X 2) ≫ C.d 2 1
    rw [Category.comp_id, Category.id_comp]
  | 2, _ => by
    rw [extComplex_d_eq C Q 2]
    change C.d 3 2 ≫ 𝟙 (C.X 2) = 𝟙 (C.X 3) ≫ C.d 3 2
    rw [Category.comp_id, Category.id_comp]
  | 3, _ => by
    rw [extComplex_d_eq C Q 3]
    change C.d 4 3 ≫ 𝟙 (C.X 3) = 𝟙 (C.X 4) ≫ C.d 4 3
    rw [Category.comp_id, Category.id_comp]
  | 4, _ => by
    rw [extComplex_d_eq C Q 4]
    change C.d 5 4 ≫ 𝟙 (C.X 4) = 𝟙 (C.X 5) ≫ C.d 5 4
    rw [Category.comp_id, Category.id_comp]
  | 5, _ => by
    rw [extComplex_d_eq C Q 5]
    change C.d 6 5 ≫ 𝟙 (C.X 5) = 𝟙 (C.X 6) ≫ C.d 6 5
    rw [Category.comp_id, Category.id_comp]
  | _ + 6, hi => absurd hi (by omega)

end General

end OMA.R_mo_403116_R3.ProofH2

theorem OMA.solution : OMA.R_mo_403116_R3.H2 := by
  intro G _ _ A C a h ha h0 hproj hC
  let Q : CategoryTheory.ProjectiveResolution (CategoryTheory.Limits.kernel (C.d 6 5)) :=
    CategoryTheory.ProjectiveResolution.of _
  exact ⟨OMA.R_mo_403116_R3.ProofH2.extResolution C a h ha h0 hproj hC Q,
    OMA.R_mo_403116_R3.ProofH2.extE C Q,
    OMA.R_mo_403116_R3.ProofH2.extE_isIso C Q,
    OMA.R_mo_403116_R3.ProofH2.extE_comm C Q⟩
