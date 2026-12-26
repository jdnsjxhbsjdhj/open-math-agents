import OMAStatements.S_mo_369686
import Mathlib

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace OMA.P_mo_369686

section Horseshoe

variable {A : Type u} [Category.{v} A] [Abelian A]

private structure ResTail (K : CochainComplex A ℕ) (n : ℕ) where
  C : A
  ι : C ⟶ K.X n
  mono : Mono ι
  comp_d : ι ≫ K.d n (n + 1) = 0
  exact : (ShortComplex.mk ι (K.d n (n + 1)) comp_d).Exact

private noncomputable def ResTail.zero {Z : A} (I : InjectiveResolution Z) :
    ResTail I.cocomplex 0 where
  C := ((CochainComplex.single₀ A).obj Z).X 0
  ι := I.ι.f 0
  mono := inferInstance
  comp_d := I.ι_f_zero_comp_complex_d
  exact := (ShortComplex.mk (I.ι.f 0) (I.cocomplex.d 0 1) I.ι_f_zero_comp_complex_d).exact_of_f_is_kernel
    I.isLimitKernelFork

private noncomputable def ResTail.next {K : CochainComplex A ℕ} {n : ℕ}
    (t : ResTail K n)
    (hex : (ShortComplex.mk (K.d n (n + 1)) (K.d (n + 1) (n + 2))
      (K.d_comp_d n (n + 1) (n + 2))).Exact) :
    ResTail K (n + 1) where
  C := cokernel t.ι
  ι := cokernel.desc t.ι (K.d n (n + 1)) t.comp_d
  mono := by
    refine (Preadditive.mono_iff_cancel_zero _).2 fun T h hh => ?_
    obtain ⟨T', π, hπ, x, hx⟩ :=
      surjective_up_to_refinements_of_epi (cokernel.π t.ι) h
    have hx' : x ≫ K.d n (n + 1) = 0 := by
      have hfac : cokernel.π t.ι ≫ cokernel.desc t.ι (K.d n (n + 1)) t.comp_d = K.d n (n + 1) :=
        cokernel.π_desc _ _ _
      rw [← hfac, ← Category.assoc, ← hx, Category.assoc, hh, comp_zero]
    obtain ⟨T'', π', hπ', u, hu⟩ :=
      (ShortComplex.exact_iff_exact_up_to_refinements _).1 t.exact x hx'
    rw [← cancel_epi π, ← cancel_epi π', ← Category.assoc π' π h,
      Category.assoc π' π h, hx, ← Category.assoc π' x (cokernel.π t.ι), hu]
    change (u ≫ t.ι) ≫ cokernel.π t.ι = π' ≫ π ≫ 0
    rw [Category.assoc, cokernel.condition, comp_zero, comp_zero, comp_zero]
  comp_d := by
    rw [← cancel_epi (cokernel.π t.ι), cokernel.π_desc_assoc, K.d_comp_d, comp_zero]
  exact := by
    have hcomp : cokernel.π t.ι ≫ cokernel.desc t.ι (K.d n (n + 1)) t.comp_d = K.d n (n + 1) :=
      cokernel.π_desc _ _ _
    rw [ShortComplex.exact_iff_exact_up_to_refinements] at hex ⊢
    intro T x hx
    obtain ⟨T', π, hπ, y, hy⟩ := hex x hx
    refine ⟨T', π, hπ, y ≫ cokernel.π t.ι, ?_⟩
    rw [Category.assoc, hcomp, hy]

private noncomputable def resTailOf {Z : A} (I : InjectiveResolution Z) :
    ∀ n : ℕ, ResTail I.cocomplex n
  | 0 => ResTail.zero I
  | n + 1 => (resTailOf I n).next (I.exact_succ n)

private lemma resTailOf_next_ι {Z : A} (I : InjectiveResolution Z) (n : ℕ) :
    cokernel.π (resTailOf I n).ι ≫ (resTailOf I (n + 1)).ι = I.cocomplex.d n (n + 1) :=
  cokernel.π_desc _ _ _

private lemma mono_biprod_lift_of_shortExact {A₁ A₂ A₃ B₁ B₃ : A}
    {f : A₁ ⟶ A₂} {g : A₂ ⟶ A₃} (w : f ≫ g = 0)
    (hS : (ShortComplex.mk f g w).ShortExact)
    {i₁ : A₁ ⟶ B₁} {i₃ : A₃ ⟶ B₃} [Mono i₁] [Mono i₃]
    (e : A₂ ⟶ B₁) (he : f ≫ e = i₁) :
    Mono (biprod.lift e (g ≫ i₃)) := by
  refine (Preadditive.mono_iff_cancel_zero _).2 fun T h hh => ?_
  have h1 : h ≫ e = 0 := by
    have := congrArg (fun k => k ≫ biprod.fst) hh
    simpa [biprod.lift_fst] using this
  have h3 : h ≫ g ≫ i₃ = 0 := by
    have := congrArg (fun k => k ≫ biprod.snd) hh
    simpa [biprod.lift_snd] using this
  have hg : h ≫ g = 0 := by
    rw [← cancel_mono i₃, Category.assoc, h3, zero_comp]
  obtain ⟨T', π, hπ, u, hu⟩ :=
    (ShortComplex.exact_iff_exact_up_to_refinements _).1 hS.exact h hg
  have hui : u ≫ i₁ = 0 := by
    rw [← he, ← Category.assoc, ← hu, Category.assoc, h1, comp_zero]
  have hu0 : u = 0 := by
    rw [← cancel_mono i₁, hui, zero_comp]
  rw [← cancel_epi π, hu, hu0, zero_comp, comp_zero]

private lemma cokernel_shortExact_of_shortExact {A₁ A₂ A₃ B₁ B₃ : A}
    {f : A₁ ⟶ A₂} {g : A₂ ⟶ A₃} (w : f ≫ g = 0)
    (hS : (ShortComplex.mk f g w).ShortExact)
    {i₁ : A₁ ⟶ B₁} {i₃ : A₃ ⟶ B₃} [Mono i₁] [Mono i₃]
    (e : A₂ ⟶ B₁) (he : f ≫ e = i₁) :
    let j₂ := biprod.lift e (g ≫ i₃)
    have hf' : i₁ ≫ biprod.inl = f ≫ j₂ := by
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.inl_fst, Category.comp_id, Category.assoc, biprod.lift_fst, he]
      · rw [Category.assoc, biprod.inl_snd, comp_zero, Category.assoc, biprod.lift_snd,
          ← Category.assoc, w, zero_comp]
    have hg' : j₂ ≫ biprod.snd = g ≫ i₃ := biprod.lift_snd _ _
    let f' : cokernel i₁ ⟶ cokernel j₂ := cokernel.map i₁ j₂ f biprod.inl hf'
    let g' : cokernel j₂ ⟶ cokernel i₃ := cokernel.map j₂ i₃ g biprod.snd hg'
    have w' : f' ≫ g' = 0 := by
      rw [← cancel_epi (cokernel.π i₁)]
      change cokernel.π i₁ ≫ cokernel.map i₁ j₂ f biprod.inl hf' ≫
        cokernel.map j₂ i₃ g biprod.snd hg' = cokernel.π i₁ ≫ 0
      rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc,
        ← Category.assoc, biprod.inl_snd, zero_comp, comp_zero]
    (ShortComplex.mk f' g' w').ShortExact := by
  intro j₂ hf' hg' f' g' w'
  have : Mono j₂ := mono_biprod_lift_of_shortExact w hS e he
  let L₀ : ShortComplex A := ShortComplex.mk (0 : (0 : A) ⟶ 0) (0 : (0 : A) ⟶ 0) (by simp)
  let L₁ : ShortComplex A := ShortComplex.mk f g w
  let L₂ : ShortComplex A := ShortComplex.mk (biprod.inl : B₁ ⟶ B₁ ⊞ B₃) biprod.snd biprod.inl_snd
  let L₃ : ShortComplex A := ShortComplex.mk f' g' w'
  let v₁₂ : L₁ ⟶ L₂ :=
    { τ₁ := i₁, τ₂ := j₂, τ₃ := i₃, comm₁₂ := hf', comm₂₃ := hg' }
  let v₂₃ : L₂ ⟶ L₃ :=
    { τ₁ := cokernel.π i₁, τ₂ := cokernel.π j₂, τ₃ := cokernel.π i₃
      comm₁₂ := cokernel.π_desc _ _ _
      comm₂₃ := cokernel.π_desc _ _ _ }
  have h₀ : IsLimit (KernelFork.ofι (f := v₁₂) (0 : L₀ ⟶ L₁) (by simp)) := by
    refine Fork.IsLimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m _ => ?_)
    · exact { τ₁ := 0, τ₂ := 0, τ₃ := 0 }
    · apply ShortComplex.hom_ext
      · rw [← cancel_mono i₁]
        have h : s.ι.τ₁ ≫ i₁ = 0 := by
          have := congrArg ShortComplex.Hom.τ₁ (s.condition.trans comp_zero)
          exact this
        simpa [v₁₂] using h.symm
      · rw [← cancel_mono j₂]
        have h : s.ι.τ₂ ≫ j₂ = 0 := by
          have := congrArg ShortComplex.Hom.τ₂ (s.condition.trans comp_zero)
          exact this
        simpa [v₁₂] using h.symm
      · rw [← cancel_mono i₃]
        have h : s.ι.τ₃ ≫ i₃ = 0 := by
          have := congrArg ShortComplex.Hom.τ₃ (s.condition.trans comp_zero)
          exact this
        simpa [v₁₂] using h.symm
    · apply ShortComplex.hom_ext
      · exact (isZero_zero A).eq_of_tgt _ _
      · exact (isZero_zero A).eq_of_tgt _ _
      · exact (isZero_zero A).eq_of_tgt _ _
  have h₃ : IsColimit (CokernelCofork.ofπ (f := v₁₂) v₂₃ (by
      apply ShortComplex.hom_ext
      · exact cokernel.condition i₁
      · exact cokernel.condition j₂
      · exact cokernel.condition i₃)) := by
    refine Cofork.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)
    · let d₁ := cokernel.desc i₁ s.π.τ₁ (congrArg ShortComplex.Hom.τ₁ (s.condition.trans zero_comp))
      let d₂ := cokernel.desc j₂ s.π.τ₂ (congrArg ShortComplex.Hom.τ₂ (s.condition.trans zero_comp))
      let d₃ := cokernel.desc i₃ s.π.τ₃ (congrArg ShortComplex.Hom.τ₃ (s.condition.trans zero_comp))
      exact
        { τ₁ := d₁, τ₂ := d₂, τ₃ := d₃
          comm₁₂ := by
            rw [← cancel_epi (cokernel.π i₁)]
            have h := s.π.comm₁₂
            change cokernel.π i₁ ≫ d₁ ≫ s.pt.f = cokernel.π i₁ ≫ f' ≫ d₂
            rw [← Category.assoc (cokernel.π i₁) d₁ s.pt.f,
              show cokernel.π i₁ ≫ d₁ = s.π.τ₁ from cokernel.π_desc _ _ _,
              ← Category.assoc (cokernel.π i₁) f' d₂,
              show cokernel.π i₁ ≫ f' = biprod.inl ≫ cokernel.π j₂ from cokernel.π_desc _ _ _,
              Category.assoc,
              show cokernel.π j₂ ≫ d₂ = s.π.τ₂ from cokernel.π_desc _ _ _]
            exact h
          comm₂₃ := by
            rw [← cancel_epi (cokernel.π j₂)]
            have h := s.π.comm₂₃
            change cokernel.π j₂ ≫ d₂ ≫ s.pt.g = cokernel.π j₂ ≫ g' ≫ d₃
            rw [← Category.assoc (cokernel.π j₂) d₂ s.pt.g,
              show cokernel.π j₂ ≫ d₂ = s.π.τ₂ from cokernel.π_desc _ _ _,
              ← Category.assoc (cokernel.π j₂) g' d₃,
              show cokernel.π j₂ ≫ g' = biprod.snd ≫ cokernel.π i₃ from cokernel.π_desc _ _ _,
              Category.assoc,
              show cokernel.π i₃ ≫ d₃ = s.π.τ₃ from cokernel.π_desc _ _ _]
            exact h }
    · apply ShortComplex.hom_ext
      · exact cokernel.π_desc _ _ _
      · exact cokernel.π_desc _ _ _
      · exact cokernel.π_desc _ _ _
    · apply ShortComplex.hom_ext
      · rw [← cancel_epi (cokernel.π i₁)]
        exact (congrArg ShortComplex.Hom.τ₁ hm).trans (cokernel.π_desc _ _ _).symm
      · rw [← cancel_epi (cokernel.π j₂)]
        exact (congrArg ShortComplex.Hom.τ₂ hm).trans (cokernel.π_desc _ _ _).symm
      · rw [← cancel_epi (cokernel.π i₃)]
        exact (congrArg ShortComplex.Hom.τ₃ hm).trans (cokernel.π_desc _ _ _).symm
  have hSplit : L₂.Splitting :=
    { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd
      id := biprod.total }
  have hL₂ : L₂.ShortExact := hSplit.shortExact
  let snake : ShortComplex.SnakeInput A :=
    { L₀ := L₀, L₁ := L₁, L₂ := L₂, L₃ := L₃
      v₀₁ := 0, v₁₂ := v₁₂, v₂₃ := v₂₃
      w₀₂ := by simp, w₁₃ := by apply ShortComplex.hom_ext <;> simp [v₁₂, v₂₃]
      h₀ := h₀, h₃ := h₃
      L₁_exact := hS.exact, epi_L₁_g := hS.epi_g
      L₂_exact := hL₂.exact, mono_L₂_f := hL₂.mono_f }
  have hMono : Mono f' := (ShortComplex.exact_iff_mono snake.L₂'
    ((isZero_zero A).eq_of_src _ _)).1 snake.L₂'_exact
  have hEpi : Epi g' := by
    have hcomp : cokernel.π j₂ ≫ g' = biprod.snd ≫ cokernel.π i₃ := cokernel.π_desc _ _ _
    have : Epi (cokernel.π j₂ ≫ g') := by rw [hcomp]; infer_instance
    exact epi_of_epi (cokernel.π j₂) g'
  exact { exact := snake.L₃_exact, mono_f := hMono, epi_g := hEpi }

private structure HSStep {Z₁ Z₃ : A} (I₁ : InjectiveResolution Z₁) (I₃ : InjectiveResolution Z₃)
    (n : ℕ) where
  X₂ : A
  f : (resTailOf I₁ n).C ⟶ X₂
  g : X₂ ⟶ (resTailOf I₃ n).C
  w : f ≫ g = 0
  shortExact : (ShortComplex.mk f g w).ShortExact
  e : X₂ ⟶ I₁.cocomplex.X n
  he : f ≫ e = (resTailOf I₁ n).ι

private noncomputable def HSStep.j₂ {Z₁ Z₃ : A} {I₁ : InjectiveResolution Z₁}
    {I₃ : InjectiveResolution Z₃} {n : ℕ} (s : HSStep I₁ I₃ n) :
    s.X₂ ⟶ I₁.cocomplex.X n ⊞ I₃.cocomplex.X n :=
  biprod.lift s.e (s.g ≫ (resTailOf I₃ n).ι)

private lemma HSStep.mono_j₂ {Z₁ Z₃ : A} {I₁ : InjectiveResolution Z₁}
    {I₃ : InjectiveResolution Z₃} {n : ℕ} (s : HSStep I₁ I₃ n) :
    Mono s.j₂ := by
  have : Mono (resTailOf I₁ n).ι := (resTailOf I₁ n).mono
  have : Mono (resTailOf I₃ n).ι := (resTailOf I₃ n).mono
  exact mono_biprod_lift_of_shortExact s.w s.shortExact s.e s.he

private lemma HSStep.hf' {Z₁ Z₃ : A} {I₁ : InjectiveResolution Z₁}
    {I₃ : InjectiveResolution Z₃} {n : ℕ} (s : HSStep I₁ I₃ n) :
    (resTailOf I₁ n).ι ≫ biprod.inl = s.f ≫ s.j₂ := by
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.inl_fst, Category.comp_id, Category.assoc, HSStep.j₂,
      biprod.lift_fst, s.he]
  · rw [Category.assoc, biprod.inl_snd, comp_zero, Category.assoc, HSStep.j₂,
      biprod.lift_snd, ← Category.assoc, s.w, zero_comp]

private lemma HSStep.hg' {Z₁ Z₃ : A} {I₁ : InjectiveResolution Z₁}
    {I₃ : InjectiveResolution Z₃} {n : ℕ} (s : HSStep I₁ I₃ n) :
    s.j₂ ≫ biprod.snd = s.g ≫ (resTailOf I₃ n).ι :=
  biprod.lift_snd _ _

private noncomputable def HSStep.next {Z₁ Z₃ : A} {I₁ : InjectiveResolution Z₁}
    {I₃ : InjectiveResolution Z₃} {n : ℕ} (s : HSStep I₁ I₃ n) :
    HSStep I₁ I₃ (n + 1) :=
  letI : Mono (resTailOf I₁ n).ι := (resTailOf I₁ n).mono
  letI : Mono (resTailOf I₃ n).ι := (resTailOf I₃ n).mono
  let f' : (resTailOf I₁ (n + 1)).C ⟶ cokernel s.j₂ :=
    cokernel.map (resTailOf I₁ n).ι s.j₂ s.f biprod.inl s.hf'
  let g' : cokernel s.j₂ ⟶ (resTailOf I₃ (n + 1)).C :=
    cokernel.map s.j₂ (resTailOf I₃ n).ι s.g biprod.snd s.hg'
  have w' : f' ≫ g' = 0 := by
    have heq : cokernel.π (resTailOf I₁ n).ι ≫ f' ≫ g' =
        cokernel.π (resTailOf I₁ n).ι ≫ (0 : (resTailOf I₁ (n + 1)).C ⟶ (resTailOf I₃ (n + 1)).C) := by
      change cokernel.π (resTailOf I₁ n).ι ≫ cokernel.map (resTailOf I₁ n).ι s.j₂ s.f biprod.inl s.hf' ≫
        cokernel.map s.j₂ (resTailOf I₃ n).ι s.g biprod.snd s.hg' =
        cokernel.π (resTailOf I₁ n).ι ≫ 0
      rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc,
        ← Category.assoc, biprod.inl_snd, zero_comp, comp_zero]
    exact (cancel_epi (cokernel.π (resTailOf I₁ n).ι)).1 heq
  have hS' : (ShortComplex.mk f' g' w').ShortExact :=
    cokernel_shortExact_of_shortExact s.w s.shortExact s.e s.he
  have hfact : ∃ e : cokernel s.j₂ ⟶ I₁.cocomplex.X (n + 1), f' ≫ e = (resTailOf I₁ (n + 1)).ι := by
    have : Mono f' := hS'.mono_f
    exact (I₁.injective (n + 1)).factors (resTailOf I₁ (n + 1)).ι f'
  { X₂ := cokernel s.j₂
    f := f', g := g', w := w', shortExact := hS'
    e := hfact.choose
    he := hfact.choose_spec }

private noncomputable def hsBuild {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    ∀ n : ℕ, HSStep I₁ I₃ n
  | 0 =>
    let f0 : (resTailOf I₁ 0).C ⟶ S.X₂ := S.f
    have hfact : ∃ e : S.X₂ ⟶ I₁.cocomplex.X 0, f0 ≫ e = (resTailOf I₁ 0).ι := by
      have : Mono f0 := hS.mono_f
      exact (I₁.injective 0).factors (resTailOf I₁ 0).ι f0
    { X₂ := S.X₂, f := f0, g := S.g, w := S.zero, shortExact := hS
      e := hfact.choose
      he := hfact.choose_spec }
  | n + 1 => (hsBuild hS I₁ I₃ n).next

private lemma hsBuild_zero_X₂ {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    (hsBuild hS I₁ I₃ 0).X₂ = S.X₂ := rfl

private lemma hsBuild_succ_X₂ {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    (hsBuild hS I₁ I₃ (n + 1)).X₂ = cokernel (hsBuild hS I₁ I₃ n).j₂ := rfl

private noncomputable def hsJ {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    (hsBuild hS I₁ I₃ n).X₂ ⟶ I₁.cocomplex.X n ⊞ I₃.cocomplex.X n :=
  (hsBuild hS I₁ I₃ n).j₂

private noncomputable def hsNextJ {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    cokernel (hsJ hS I₁ I₃ n) ⟶ I₁.cocomplex.X (n + 1) ⊞ I₃.cocomplex.X (n + 1) :=
  eqToHom (hsBuild_succ_X₂ hS I₁ I₃ n).symm ≫ (hsJ hS I₁ I₃ (n + 1))

private lemma hsNextJ_mono {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    Mono (hsNextJ hS I₁ I₃ n) := by
  have hm : Mono (hsJ hS I₁ I₃ (n + 1)) := (hsBuild hS I₁ I₃ (n + 1)).mono_j₂
  dsimp only [hsNextJ]
  refine (Preadditive.mono_iff_cancel_zero _).2 fun T h hh => ?_
  have hh' : (h ≫ eqToHom (hsBuild_succ_X₂ hS I₁ I₃ n).symm) ≫ hsJ hS I₁ I₃ (n + 1) = 0 := by
    rwa [Category.assoc]
  have hz : h ≫ eqToHom (hsBuild_succ_X₂ hS I₁ I₃ n).symm = 0 := by
    rw [← cancel_mono (hsJ hS I₁ I₃ (n + 1)), hh', zero_comp]
  have h1 : (h ≫ eqToHom (hsBuild_succ_X₂ hS I₁ I₃ n).symm) ≫
      eqToHom (hsBuild_succ_X₂ hS I₁ I₃ n) = 0 := by rw [hz, zero_comp]
  have h2 : h ≫ 𝟙 (cokernel (hsJ hS I₁ I₃ n)) = 0 := by
    have hcancel : eqToHom (hsBuild_succ_X₂ hS I₁ I₃ n).symm ≫
        eqToHom (hsBuild_succ_X₂ hS I₁ I₃ n) = 𝟙 (cokernel (hsJ hS I₁ I₃ n)) :=
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    exact (congrArg (h ≫ ·) hcancel.symm).trans ((Category.assoc _ _ _).symm.trans h1)
  exact (Category.comp_id h).symm.trans h2

private lemma hsNextJ_comp_pi {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    hsNextJ hS I₁ I₃ n ≫ cokernel.π (hsJ hS I₁ I₃ (n + 1)) = 0 := by
  have hc : hsJ hS I₁ I₃ (n + 1) ≫ cokernel.π (hsJ hS I₁ I₃ (n + 1)) = 0 :=
    cokernel.condition _
  dsimp only [hsNextJ]
  rw [Category.assoc, hc, comp_zero]

private noncomputable def hsComplex {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    CochainComplex A ℕ :=
  CochainComplex.of
    (fun n => I₁.cocomplex.X n ⊞ I₃.cocomplex.X n)
    (fun n => cokernel.π (hsJ hS I₁ I₃ n) ≫ hsNextJ hS I₁ I₃ n)
    (fun n => by
      have hc := hsNextJ_comp_pi hS I₁ I₃ n
      rw [Category.assoc, reassoc_of% hc, zero_comp, comp_zero])

private lemma hsComplex_d {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    (hsComplex hS I₁ I₃).d n (n + 1) = cokernel.π (hsJ hS I₁ I₃ n) ≫ hsNextJ hS I₁ I₃ n := by
  simp [hsComplex]

private noncomputable def hsRes {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    InjectiveResolution S.X₂ :=
  let K := hsComplex hS I₁ I₃
  let j0 : S.X₂ ⟶ I₁.cocomplex.X 0 ⊞ I₃.cocomplex.X 0 :=
    eqToHom (hsBuild_zero_X₂ hS I₁ I₃).symm ≫ hsJ hS I₁ I₃ 0
  have hj0d : j0 ≫ K.d 0 1 = 0 := by
    rw [hsComplex_d]
    have hc : hsJ hS I₁ I₃ 0 ≫ cokernel.π (hsJ hS I₁ I₃ 0) = 0 := cokernel.condition _
    change (eqToHom (hsBuild_zero_X₂ hS I₁ I₃).symm ≫ hsJ hS I₁ I₃ 0) ≫
      cokernel.π (hsJ hS I₁ I₃ 0) ≫ hsNextJ hS I₁ I₃ 0 = 0
    rw [Category.assoc, reassoc_of% hc, zero_comp, comp_zero]
  let ι₂ : (CochainComplex.single₀ A).obj S.X₂ ⟶ K :=
    (CochainComplex.fromSingle₀Equiv K S.X₂).symm ⟨j0, hj0d⟩
  { cocomplex := K
    injective := fun n => by
      have := I₁.injective n
      have := I₃.injective n
      change Injective (I₁.cocomplex.X n ⊞ I₃.cocomplex.X n)
      infer_instance
    ι := ι₂
    quasiIso := by
      have hmono : ∀ n, Mono (hsJ hS I₁ I₃ n) := fun n => (hsBuild hS I₁ I₃ n).mono_j₂
      have hmonoN : ∀ n, Mono (hsNextJ hS I₁ I₃ n) := fun n => hsNextJ_mono hS I₁ I₃ n
      have : Mono (hsJ hS I₁ I₃ 0) := hmono 0
      have : Mono (hsNextJ hS I₁ I₃ 0) := hmonoN 0
      rw [quasiIso_iff]
      intro n
      cases n with
      | zero =>
        have hker : IsLimit (KernelFork.ofι (f := K.d 0 1) j0 hj0d) := by
          let sc0 := ShortComplex.mk (hsJ hS I₁ I₃ 0) (cokernel.π (hsJ hS I₁ I₃ 0))
            (cokernel.condition _)
          let hk0 : IsLimit (KernelFork.ofι (f := cokernel.π (hsJ hS I₁ I₃ 0))
              (hsJ hS I₁ I₃ 0) (cokernel.condition _)) :=
            sc0.exact_of_g_is_cokernel (cokernelIsCokernel _) |>.fIsKernel
          refine Fork.IsLimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)
          · let sι : s.pt ⟶ I₁.cocomplex.X 0 ⊞ I₃.cocomplex.X 0 := s.ι
            have hs0 : sι ≫ cokernel.π (hsJ hS I₁ I₃ 0) = 0 := by
              rw [← cancel_mono (hsNextJ hS I₁ I₃ 0), zero_comp, Category.assoc]
              have hd := congrArg (sι ≫ ·) (hsComplex_d hS I₁ I₃ 0)
              have hc : sι ≫ K.d 0 1 = 0 := s.condition.trans comp_zero
              exact hd.symm.trans hc
            exact hk0.lift (KernelFork.ofι sι hs0) ≫ eqToHom (hsBuild_zero_X₂ hS I₁ I₃)
          · let sι : s.pt ⟶ I₁.cocomplex.X 0 ⊞ I₃.cocomplex.X 0 := s.ι
            have hs0 : sι ≫ cokernel.π (hsJ hS I₁ I₃ 0) = 0 := by
              rw [← cancel_mono (hsNextJ hS I₁ I₃ 0), zero_comp, Category.assoc]
              have hd := congrArg (sι ≫ ·) (hsComplex_d hS I₁ I₃ 0)
              have hc : sι ≫ K.d 0 1 = 0 := s.condition.trans comp_zero
              exact hd.symm.trans hc
            change (hk0.lift (KernelFork.ofι sι hs0) ≫ eqToHom (hsBuild_zero_X₂ hS I₁ I₃)) ≫
              (eqToHom (hsBuild_zero_X₂ hS I₁ I₃).symm ≫ hsJ hS I₁ I₃ 0) = sι
            rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            exact hk0.fac (KernelFork.ofι sι hs0) WalkingParallelPair.zero
          · rw [← cancel_mono j0]
            have hm' : m ≫ j0 = s.ι := hm
            let sι : s.pt ⟶ I₁.cocomplex.X 0 ⊞ I₃.cocomplex.X 0 := s.ι
            have hs0 : sι ≫ cokernel.π (hsJ hS I₁ I₃ 0) = 0 := by
              rw [← cancel_mono (hsNextJ hS I₁ I₃ 0), zero_comp, Category.assoc]
              have hd := congrArg (sι ≫ ·) (hsComplex_d hS I₁ I₃ 0)
              have hc : sι ≫ K.d 0 1 = 0 := s.condition.trans comp_zero
              exact hd.symm.trans hc
            have hfacR : (hk0.lift (KernelFork.ofι sι hs0) ≫ eqToHom (hsBuild_zero_X₂ hS I₁ I₃)) ≫
                j0 = sι := by
              change (hk0.lift (KernelFork.ofι sι hs0) ≫ eqToHom (hsBuild_zero_X₂ hS I₁ I₃)) ≫
                (eqToHom (hsBuild_zero_X₂ hS I₁ I₃).symm ≫ hsJ hS I₁ I₃ 0) = sι
              rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
              exact hk0.fac (KernelFork.ofι sι hs0) WalkingParallelPair.zero
            exact hm'.trans hfacR.symm
        have hι0 : ι₂.f 0 = j0 := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
        let eH : ((CochainComplex.single₀ A).obj S.X₂).homology 0 ≅ K.homology 0 :=
          HomologicalComplex.singleObjHomologySelfIso _ 0 S.X₂ ≪≫
            (IsLimit.conePointUniqueUpToIso hker (K.cyclesIsKernel 0 1 (by simp))) ≪≫
            K.isoHomologyπ₀
        have hfac : HomologicalComplex.homologyMap ι₂ 0 = eH.hom := by
          rw [← cancel_epi (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 S.X₂).inv]
          dsimp only [eH, Iso.trans_hom]
          rw [Iso.inv_hom_id_assoc]
          rw [← cancel_mono K.isoHomologyπ₀.inv]
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rw [← cancel_mono (K.iCycles 0)]
          have hR : (hker.conePointUniqueUpToIso (K.cyclesIsKernel 0 1 (by simp))).hom ≫
              K.iCycles 0 = j0 :=
            IsLimit.conePointUniqueUpToIso_hom_comp hker (K.cyclesIsKernel 0 1 (by simp))
              WalkingParallelPair.zero
          rw [Category.assoc, hR]
          have hL1 : HomologicalComplex.homologyMap ι₂ 0 ≫ K.isoHomologyπ₀.inv =
              ((CochainComplex.single₀ A).obj S.X₂).isoHomologyπ₀.inv ≫
                HomologicalComplex.cyclesMap ι₂ 0 := by
            rw [← cancel_epi (((CochainComplex.single₀ A).obj S.X₂).homologyπ 0)]
            have h1 : ((CochainComplex.single₀ A).obj S.X₂).homologyπ 0 ≫
                ((CochainComplex.single₀ A).obj S.X₂).isoHomologyπ₀.inv = 𝟙 _ :=
              ((CochainComplex.single₀ A).obj S.X₂).isoHomologyπ₀.hom_inv_id
            have h2 : K.homologyπ 0 ≫ K.isoHomologyπ₀.inv = 𝟙 _ := K.isoHomologyπ₀.hom_inv_id
            rw [← Category.assoc (((CochainComplex.single₀ A).obj S.X₂).homologyπ 0)
              ((CochainComplex.single₀ A).obj S.X₂).isoHomologyπ₀.inv, h1, Category.id_comp]
            rw [← Category.assoc (((CochainComplex.single₀ A).obj S.X₂).homologyπ 0)
              (HomologicalComplex.homologyMap ι₂ 0) K.isoHomologyπ₀.inv,
              HomologicalComplex.homologyπ_naturality, Category.assoc, h2, Category.comp_id]
          have hzero : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 S.X₂).inv ≫
              ((CochainComplex.single₀ A).obj S.X₂).isoHomologyπ₀.inv ≫
              ((CochainComplex.single₀ A).obj S.X₂).iCycles 0 =
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 S.X₂).inv := by
            have hh1 : ((CochainComplex.single₀ A).obj S.X₂).homologyπ 0 ≫
                ((CochainComplex.single₀ A).obj S.X₂).isoHomologyπ₀.inv = 𝟙 _ :=
              ((CochainComplex.single₀ A).obj S.X₂).isoHomologyπ₀.hom_inv_id
            have hinv : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 S.X₂).inv =
                (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 S.X₂).inv ≫
                  ((CochainComplex.single₀ A).obj S.X₂).homologyπ 0 := rfl
            rw [hinv, Category.assoc, ← Category.assoc
              (((CochainComplex.single₀ A).obj S.X₂).homologyπ 0), hh1, Category.id_comp,
              HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
          have hStep1 : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 S.X₂).inv ≫
              (HomologicalComplex.homologyMap ι₂ 0 ≫ K.isoHomologyπ₀.inv) ≫ K.iCycles 0 =
              (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 S.X₂).inv ≫
              ((CochainComplex.single₀ A).obj S.X₂).isoHomologyπ₀.inv ≫
              ((CochainComplex.single₀ A).obj S.X₂).iCycles 0 ≫ ι₂.f 0 := by
            congr 1
            rw [hL1, Category.assoc, HomologicalComplex.cyclesMap_i]
          refine hStep1.trans ?_
          have hassoc : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 S.X₂).inv ≫
              ((CochainComplex.single₀ A).obj S.X₂).isoHomologyπ₀.inv ≫
              ((CochainComplex.single₀ A).obj S.X₂).iCycles 0 ≫ ι₂.f 0 =
              ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 S.X₂).inv ≫
                ((CochainComplex.single₀ A).obj S.X₂).isoHomologyπ₀.inv ≫
                ((CochainComplex.single₀ A).obj S.X₂).iCycles 0) ≫ ι₂.f 0 := by
            simp only [Category.assoc]
          exact hassoc.trans ((congrArg (· ≫ ι₂.f 0) hzero).trans (by
            rw [hι0]
            exact Category.id_comp j0))
        rw [quasiIsoAt_iff_isIso_homologyMap, hfac]
        infer_instance
      | succ m =>
        have hsz : ((CochainComplex.single₀ A).obj S.X₂).ExactAt (m + 1) := by
          rw [HomologicalComplex.exactAt_iff]
          exact ShortComplex.exact_of_isZero_X₂ _
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 S.X₂ (m + 1)
              (Nat.succ_ne_zero m))
        rw [quasiIsoAt_iff_exactAt ι₂ (m + 1) hsz]
        rw [HomologicalComplex.exactAt_iff' K m (m + 1) (m + 2) (by simp)
          (by simp only [CochainComplex.next]; rfl)]
        have hdm : K.d m (m + 1) = cokernel.π (hsJ hS I₁ I₃ m) ≫ hsNextJ hS I₁ I₃ m :=
          hsComplex_d hS I₁ I₃ m
        have hdm1 : K.d (m + 1) (m + 2) =
            cokernel.π (hsJ hS I₁ I₃ (m + 1)) ≫ hsNextJ hS I₁ I₃ (m + 1) :=
          hsComplex_d hS I₁ I₃ (m + 1)
        have : Mono (hsNextJ hS I₁ I₃ (m + 1)) := hmonoN (m + 1)
        rw [ShortComplex.exact_iff_exact_up_to_refinements]
        intro T x hx
        let x' : T ⟶ I₁.cocomplex.X (m + 1) ⊞ I₃.cocomplex.X (m + 1) := x
        have hx' : x' ≫ cokernel.π (hsJ hS I₁ I₃ (m + 1)) = 0 := by
          rw [← cancel_mono (hsNextJ hS I₁ I₃ (m + 1)), zero_comp, Category.assoc]
          exact (congrArg (x' ≫ ·) hdm1).symm.trans hx
        let scM := ShortComplex.mk (hsJ hS I₁ I₃ (m + 1))
          (cokernel.π (hsJ hS I₁ I₃ (m + 1))) (cokernel.condition _)
        have hker : scM.Exact := scM.exact_of_g_is_cokernel (cokernelIsCokernel _)
        obtain ⟨T', π, hπ, u, hu⟩ :=
          (ShortComplex.exact_iff_exact_up_to_refinements _).1 hker x' hx'
        obtain ⟨T'', π', hπ', v, hv⟩ :=
          surjective_up_to_refinements_of_epi (cokernel.π (hsJ hS I₁ I₃ m))
            (u ≫ eqToHom (hsBuild_succ_X₂ hS I₁ I₃ m))
        refine ⟨T'', π' ≫ π, epi_comp _ _, v, ?_⟩
        change (π' ≫ π) ≫ x' = v ≫ K.d m (m + 1)
        refine Eq.trans ?_ (congrArg (v ≫ ·) hdm.symm)
        rw [Category.assoc, hu]
        have hstep := (congrArg (· ≫ hsNextJ hS I₁ I₃ m) hv).trans (Category.assoc _ _ _)
        refine Eq.trans ?_ hstep
        rw [Category.assoc, Category.assoc]
        refine congrArg (π' ≫ ·) (congrArg (u ≫ ·) ?_)
        have hcancel : eqToHom (hsBuild_succ_X₂ hS I₁ I₃ m) ≫
            eqToHom (hsBuild_succ_X₂ hS I₁ I₃ m).symm = 𝟙 _ :=
          (eqToHom_trans _ _).trans (eqToHom_refl _ _)
        change hsJ hS I₁ I₃ (m + 1) = eqToHom (hsBuild_succ_X₂ hS I₁ I₃ m) ≫
          eqToHom (hsBuild_succ_X₂ hS I₁ I₃ m).symm ≫ hsJ hS I₁ I₃ (m + 1)
        rw [← Category.assoc, hcancel, Category.id_comp] }

private lemma hsRes_cocomplex {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    (hsRes hS I₁ I₃).cocomplex = hsComplex hS I₁ I₃ := rfl

private lemma hsComplex_d_next {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    (hsComplex hS I₁ I₃).d n (n + 1) =
      cokernel.π (hsBuild hS I₁ I₃ n).j₂ ≫ (hsBuild hS I₁ I₃ n).next.j₂ := by
  have hd := hsComplex_d hS I₁ I₃ n
  refine hd.trans ?_
  have h1 : hsNextJ hS I₁ I₃ n = (hsBuild hS I₁ I₃ n).next.j₂ := by
    change eqToHom (rfl : cokernel (hsBuild hS I₁ I₃ n).j₂ =
      cokernel (hsBuild hS I₁ I₃ n).j₂) ≫ (hsBuild hS I₁ I₃ n).next.j₂ = _
    rw [eqToHom_refl]
    exact Category.id_comp _
  exact congrArg (cokernel.π (hsBuild hS I₁ I₃ n).j₂ ≫ ·) h1

private lemma hs_inl_comm {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    I₁.cocomplex.d n (n + 1) ≫ (biprod.inl : I₁.cocomplex.X (n + 1) ⟶
      I₁.cocomplex.X (n + 1) ⊞ I₃.cocomplex.X (n + 1)) =
    biprod.inl ≫ (hsComplex hS I₁ I₃).d n (n + 1) := by
  let s := hsBuild hS I₁ I₃ n
  have hπ0 : cokernel.π (resTailOf I₁ n).ι ≫ s.next.f =
      biprod.inl ≫ cokernel.π s.j₂ :=
    cokernel.π_desc (resTailOf I₁ n).ι (biprod.inl ≫ cokernel.π s.j₂) (by
      rw [← Category.assoc, s.hf', Category.assoc, cokernel.condition, comp_zero])
  have hnext : (hsComplex hS I₁ I₃).d n (n + 1) = cokernel.π s.j₂ ≫ s.next.j₂ :=
    hsComplex_d_next hS I₁ I₃ n
  rw [hnext, ← resTailOf_next_ι I₁ n]
  calc (cokernel.π (resTailOf I₁ n).ι ≫ (resTailOf I₁ (n + 1)).ι) ≫ biprod.inl
      = cokernel.π (resTailOf I₁ n).ι ≫ (resTailOf I₁ (n + 1)).ι ≫ biprod.inl :=
        Category.assoc _ _ _
    _ = cokernel.π (resTailOf I₁ n).ι ≫ s.next.f ≫ s.next.j₂ := by
        exact congrArg (cokernel.π (resTailOf I₁ n).ι ≫ ·) s.next.hf'
    _ = (cokernel.π (resTailOf I₁ n).ι ≫ s.next.f) ≫ s.next.j₂ :=
        (Category.assoc _ _ _).symm
    _ = (biprod.inl ≫ cokernel.π s.j₂) ≫ s.next.j₂ :=
        congrArg (· ≫ s.next.j₂) hπ0
    _ = biprod.inl ≫ cokernel.π s.j₂ ≫ s.next.j₂ :=
        Category.assoc _ _ _

private lemma hs_snd_comm {S : ShortComplex A} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ) :
    (hsComplex hS I₁ I₃).d n (n + 1) ≫ biprod.snd =
    biprod.snd ≫ I₃.cocomplex.d n (n + 1) := by
  let s := hsBuild hS I₁ I₃ n
  have hπ0 : cokernel.π s.j₂ ≫ s.next.g =
      biprod.snd ≫ cokernel.π (resTailOf I₃ n).ι :=
    cokernel.π_desc s.j₂ (biprod.snd ≫ cokernel.π (resTailOf I₃ n).ι) (by
      rw [← Category.assoc, s.hg', Category.assoc, cokernel.condition, comp_zero])
  have hnext : (hsComplex hS I₁ I₃).d n (n + 1) = cokernel.π s.j₂ ≫ s.next.j₂ :=
    hsComplex_d_next hS I₁ I₃ n
  rw [hnext, ← resTailOf_next_ι I₃ n]
  calc (cokernel.π s.j₂ ≫ s.next.j₂) ≫ biprod.snd
      = cokernel.π s.j₂ ≫ s.next.j₂ ≫ biprod.snd :=
        Category.assoc _ _ _
    _ = cokernel.π s.j₂ ≫ s.next.g ≫ (resTailOf I₃ (n + 1)).ι :=
        congrArg (cokernel.π s.j₂ ≫ ·) s.next.hg'
    _ = (cokernel.π s.j₂ ≫ s.next.g) ≫ (resTailOf I₃ (n + 1)).ι :=
        (Category.assoc _ _ _).symm
    _ = (biprod.snd ≫ cokernel.π (resTailOf I₃ n).ι) ≫ (resTailOf I₃ (n + 1)).ι :=
        congrArg (· ≫ (resTailOf I₃ (n + 1)).ι) hπ0
    _ = biprod.snd ≫ cokernel.π (resTailOf I₃ n).ι ≫ (resTailOf I₃ (n + 1)).ι :=
        Category.assoc _ _ _

private lemma six_term_and_R1_iff {B : Type u} [Category.{v} B] [Abelian B]
    [EnoughInjectives A] (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (S : ShortComplex A) (hS : S.ShortExact) :
    ∃ (δ : F.obj S.X₃ ⟶ (F.rightDerived 1).obj S.X₁)
      (h₁ : F.map S.g ≫ δ = 0) (h₂ : δ ≫ (F.rightDerived 1).map S.f = 0),
      (ShortComplex.mk (F.map S.g) δ h₁).Exact ∧
      (ShortComplex.mk δ ((F.rightDerived 1).map S.f) h₂).Exact ∧
      (IsZero ((F.rightDerived 1).obj S.X₂) →
        (IsZero ((F.rightDerived 1).obj S.X₁) ↔ Epi (F.map S.g))) := by
  let I₁ := InjectiveResolution.of S.X₁
  let I₃ := InjectiveResolution.of S.X₃
  let K₂ := hsComplex hS I₁ I₃
  let I₂ : InjectiveResolution S.X₂ := hsRes hS I₁ I₃
  have hK₂ : I₂.cocomplex = K₂ := hsRes_cocomplex hS I₁ I₃
  let s₀ := hsBuild hS I₁ I₃ 0
  let fC : I₁.cocomplex ⟶ K₂ :=
    { f := fun n => (biprod.inl : I₁.cocomplex.X n ⟶ I₁.cocomplex.X n ⊞ I₃.cocomplex.X n)
      comm' := fun i j hij => by
        cases j with
        | zero => simp at hij
        | succ n =>
          have hi : i = n := by simpa using hij
          subst hi
          exact (hs_inl_comm hS I₁ I₃ i).symm }
  let gC : K₂ ⟶ I₃.cocomplex :=
    { f := fun n => (biprod.snd : I₁.cocomplex.X n ⊞ I₃.cocomplex.X n ⟶ I₃.cocomplex.X n)
      comm' := fun i j hij => by
        cases j with
        | zero => simp at hij
        | succ n =>
          have hi : i = n := by simpa using hij
          subst hi
          exact (hs_snd_comm hS I₁ I₃ i).symm }
  have wC : fC ≫ gC = 0 := by
    apply HomologicalComplex.hom_ext; intro n
    exact biprod.inl_snd
  let F_K := F.mapHomologicalComplex (ComplexShape.up ℕ)
  let fC' : I₁.cocomplex ⟶ I₂.cocomplex := fC
  let gC' : I₂.cocomplex ⟶ I₃.cocomplex := gC
  have wC' : fC' ≫ gC' = 0 := wC
  let SF : ShortComplex (CochainComplex B ℕ) := ShortComplex.mk (F_K.map fC') (F_K.map gC') (by
    rw [← F_K.map_comp, wC', F_K.map_zero])
  have hSF : SF.ShortExact := by
    rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
    intro n
    have sp : (SF.map (HomologicalComplex.eval B (ComplexShape.up ℕ) n)).Splitting :=
      { r := F.map (biprod.fst : I₁.cocomplex.X n ⊞ I₃.cocomplex.X n ⟶ I₁.cocomplex.X n)
        s := F.map (biprod.inr : I₃.cocomplex.X n ⟶ I₁.cocomplex.X n ⊞ I₃.cocomplex.X n)
        f_r := by
          change F.map biprod.inl ≫ F.map biprod.fst = 𝟙 _
          rw [← F.map_comp, biprod.inl_fst, F.map_id]
        s_g := by
          change F.map biprod.inr ≫ F.map biprod.snd = 𝟙 _
          rw [← F.map_comp, biprod.inr_snd, F.map_id]
        id := by
          change F.map biprod.fst ≫ F.map biprod.inl + F.map biprod.snd ≫ F.map biprod.inr =
            𝟙 (F.obj (I₁.cocomplex.X n ⊞ I₃.cocomplex.X n))
          rw [← F.map_comp, ← F.map_comp]
          exact (F.map_add).symm.trans ((congrArg F.map biprod.total).trans (F.map_id _)) }
    exact sp.shortExact
  have hf_comm : I₁.ι.f 0 ≫ fC'.f 0 = S.f ≫ I₂.ι.f 0 := by
    have h1 : I₂.ι.f 0 = eqToHom (hsBuild_zero_X₂ hS I₁ I₃).symm ≫ s₀.j₂ :=
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
    rw [h1]
    have heq : eqToHom (hsBuild_zero_X₂ hS I₁ I₃).symm ≫ (s₀.j₂ : S.X₂ ⟶ _) = (s₀.j₂ : S.X₂ ⟶ _) := by
      have hr : eqToHom (hsBuild_zero_X₂ hS I₁ I₃).symm = 𝟙 S.X₂ := eqToHom_refl _ _
      exact (congrArg (· ≫ (s₀.j₂ : S.X₂ ⟶ _)) hr).trans (Category.id_comp _)
    exact (s₀.hf').trans (congrArg (S.f ≫ ·) heq.symm)
  have hg_comm : I₂.ι.f 0 ≫ gC'.f 0 = S.g ≫ I₃.ι.f 0 := by
    have h1 : I₂.ι.f 0 = eqToHom (hsBuild_zero_X₂ hS I₁ I₃).symm ≫ s₀.j₂ :=
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
    rw [h1]
    have heq : eqToHom (hsBuild_zero_X₂ hS I₁ I₃).symm ≫ (s₀.j₂ : S.X₂ ⟶ _) = (s₀.j₂ : S.X₂ ⟶ _) := by
      have hr : eqToHom (hsBuild_zero_X₂ hS I₁ I₃).symm = 𝟙 S.X₂ := eqToHom_refl _ _
      exact (congrArg (· ≫ (s₀.j₂ : S.X₂ ⟶ _)) hr).trans (Category.id_comp _)
    exact (congrArg (· ≫ gC'.f 0) heq).trans s₀.hg'
  let H0 := HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) 0
  let H1 := HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) 1
  let e₀₂ : F.obj S.X₂ ≅ H0.obj (F_K.obj I₂.cocomplex) :=
    F.rightDerivedZeroIsoSelf.symm.app S.X₂ ≪≫ I₂.isoRightDerivedObj F 0
  let e₀₃ : F.obj S.X₃ ≅ H0.obj (F_K.obj I₃.cocomplex) :=
    F.rightDerivedZeroIsoSelf.symm.app S.X₃ ≪≫ I₃.isoRightDerivedObj F 0
  let e₁₁ : H1.obj (F_K.obj I₁.cocomplex) ≅ (F.rightDerived 1).obj S.X₁ :=
    (I₁.isoRightDerivedObj F 1).symm
  let e₁₂ : H1.obj (F_K.obj I₂.cocomplex) ≅ (F.rightDerived 1).obj S.X₂ :=
    (I₂.isoRightDerivedObj F 1).symm
  let δ₀ : H0.obj (F_K.obj I₃.cocomplex) ⟶ H1.obj (F_K.obj I₁.cocomplex) :=
    hSF.δ 0 1 (by simp)
  let δ : F.obj S.X₃ ⟶ (F.rightDerived 1).obj S.X₁ := e₀₃.hom ≫ δ₀ ≫ e₁₁.hom
  have hg_nat : F.map S.g ≫ e₀₃.hom = e₀₂.hom ≫ H0.map SF.g := by
    dsimp only [e₀₂, e₀₃, Iso.trans_hom, Iso.symm_hom]
    have hnat0 : F.map S.g ≫ (F.rightDerivedZeroIsoSelf.symm.app S.X₃).hom =
        (F.rightDerivedZeroIsoSelf.symm.app S.X₂).hom ≫ (F.rightDerived 0).map S.g :=
      F.rightDerivedZeroIsoSelf.inv.naturality S.g
    rw [← Category.assoc, hnat0, Category.assoc, Category.assoc]
    congr 1
    exact InjectiveResolution.isoRightDerivedObj_hom_naturality S.g I₂ I₃ gC' hg_comm F 0
  have hf_nat : H1.map SF.f ≫ e₁₂.hom = e₁₁.hom ≫ (F.rightDerived 1).map S.f := by
    dsimp only [e₁₁, e₁₂, Iso.symm_hom]
    exact (InjectiveResolution.isoRightDerivedObj_inv_naturality S.f I₁ I₂ fC' hf_comm F 1).symm
  have h₁ : F.map S.g ≫ δ = 0 := by
    dsimp only [δ]
    rw [reassoc_of% hg_nat]
    have hcomp : H0.map SF.g ≫ δ₀ = 0 := hSF.comp_δ 0 1 (by simp)
    rw [reassoc_of% hcomp, zero_comp, comp_zero]
  have h₂ : δ ≫ (F.rightDerived 1).map S.f = 0 := by
    dsimp only [δ]
    rw [Category.assoc, Category.assoc, ← hf_nat]
    have hcomp : δ₀ ≫ H1.map SF.f = 0 := hSF.δ_comp 0 1 (by simp)
    rw [reassoc_of% hcomp, zero_comp, comp_zero]
  have hex₁ : (ShortComplex.mk (F.map S.g) δ h₁).Exact := by
    let iso₁ : ShortComplex.mk (H0.map SF.g) δ₀
        (hSF.comp_δ 0 1 (by simp)) ≅ ShortComplex.mk (F.map S.g) δ h₁ :=
      ShortComplex.isoMk e₀₂.symm e₀₃.symm e₁₁
        (by
          dsimp only [Iso.symm_hom]
          rw [← cancel_epi e₀₂.hom, Iso.hom_inv_id_assoc]
          have := congrArg (· ≫ e₀₃.inv) hg_nat
          simpa [Category.assoc] using this)
        (by
          dsimp only [δ, Iso.symm_hom]
          rw [Iso.inv_hom_id_assoc])
    exact (ShortComplex.exact_iff_of_iso iso₁).1 (hSF.homology_exact₃ 0 1 (by simp))
  have hex₂ : (ShortComplex.mk δ ((F.rightDerived 1).map S.f) h₂).Exact := by
    let iso₂ : ShortComplex.mk δ₀ (H1.map SF.f)
        (hSF.δ_comp 0 1 (by simp)) ≅ ShortComplex.mk δ ((F.rightDerived 1).map S.f) h₂ :=
      ShortComplex.isoMk e₀₃.symm e₁₁ e₁₂
        (by dsimp [δ]; rw [Iso.inv_hom_id_assoc])
        (by dsimp; exact hf_nat.symm)
    exact (ShortComplex.exact_iff_of_iso iso₂).1 (hSF.homology_exact₁ 0 1 (by simp))
  refine ⟨δ, h₁, h₂, hex₁, hex₂, fun hZ₂ => ?_⟩
  constructor
  · intro hZ₁
    exact (ShortComplex.exact_iff_epi _ (hZ₁.eq_of_tgt δ 0)).1 hex₁
  · intro hEpi
    have hδ0 : δ = 0 := by
      rw [← cancel_epi (F.map S.g), h₁, comp_zero]
    have hf0 : (F.rightDerived 1).map S.f = 0 := hZ₂.eq_of_tgt _ 0
    exact hex₂.isZero_X₂ hδ0 hf0

end Horseshoe

end OMA.P_mo_369686

theorem OMA.solution : type_of% @OMA.S_mo_369686.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ _ _ _ F _ _ S hS
    exact OMA.P_mo_369686.six_term_and_R1_iff F S hS
  · intro X Y σ _ S hS hZ₂
    let F := TopCat.Sheaf.pushforward AddCommGrpCat σ
    have : PreservesFiniteLimits F := inferInstance
    obtain ⟨_, _, _, _, _, hiff⟩ := OMA.P_mo_369686.six_term_and_R1_iff F S hS
    exact hiff hZ₂
