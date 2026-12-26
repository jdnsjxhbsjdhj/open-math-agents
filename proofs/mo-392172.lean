import OMAStatements.S_mo_392172

open TensorProduct OMA.S_mo_392172

universe u

section
variable {R : Type u} [CommRing R] {K₀ K₁ K₂ : Type u} [AddCommGroup K₀] [Module R K₀]
  [AddCommGroup K₁] [Module R K₁] [AddCommGroup K₂] [Module R K₂]

/-- Cocycles after base change come from cocycles. -/
def Gen (A : Type u) [CommRing A] [Algebra R A] (d₁ : K₁ →ₗ[R] K₂) : Prop :=
  ∀ w : A ⊗[R] K₁, d₁.baseChange A w = 0 →
    ∃ x : A ⊗[R] LinearMap.ker d₁, (LinearMap.ker d₁).subtype.baseChange A x = w

/-- d is split near y. -/
def Reg (y : PrimeSpectrum R) (d₁ : K₁ →ₗ[R] K₂) : Prop :=
  ∃ f ∉ y.asIdeal, ∃ s : K₂ →ₗ[R] K₁, ∀ x, d₁ (s (d₁ x)) = f • d₁ x

lemma phi_tmul (A : Type u) [CommRing A] [Algebra R A] (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂)
    (x : A ⊗[R] LinearMap.ker d₁)
    (hx : (LinearMap.ker d₁).subtype.baseChange A x ∈ LinearMap.ker (d₁.baseChange A)) :
    φ A d₀ d₁ ((Submodule.mkQ _).baseChange A x) = Submodule.Quotient.mk ⟨_, hx⟩ := by
  have key : ∀ x : A ⊗[R] LinearMap.ker d₁,
      ∃ hx : (LinearMap.ker d₁).subtype.baseChange A x ∈ LinearMap.ker (d₁.baseChange A),
      φ A d₀ d₁ ((Submodule.mkQ _).baseChange A x) = Submodule.Quotient.mk ⟨_, hx⟩ := by
    intro x
    induction x with
    | zero => exact ⟨by simp, by simp only [map_zero]; exact ((Submodule.Quotient.mk_eq_zero _).2 (by simp)).symm⟩
    | tmul a z =>
      refine ⟨by simp [LinearMap.mem_ker.1 z.2], ?_⟩
      have : φ A d₀ d₁ (a ⊗ₜ Submodule.Quotient.mk z) =
          a • Submodule.Quotient.mk (cocycleMap A d₁ z) := rfl
      rw [LinearMap.baseChange_tmul, Submodule.mkQ_apply, this, ← Submodule.Quotient.mk_smul]
      congr 1
      apply Subtype.ext
      show a • ((1 : A) ⊗ₜ[R] (z : K₁)) = _
      rw [smul_tmul', smul_eq_mul, mul_one]
      rfl
    | add a b ha hb =>
      obtain ⟨h1, e1⟩ := ha
      obtain ⟨h2, e2⟩ := hb
      refine ⟨by rw [map_add]; exact add_mem h1 h2, ?_⟩
      rw [map_add, map_add, e1, e2, ← Submodule.Quotient.mk_add]
      congr 1
      apply Subtype.ext
      simp
  exact (key x).2

lemma surj_iff_gen (A : Type u) [CommRing A] [Algebra R A] (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂)
    (h : d₁ ∘ₗ d₀ = 0) : Function.Surjective (φ A d₀ d₁) ↔ Gen A d₁ := by
  have kerm : ∀ x : A ⊗[R] LinearMap.ker d₁,
      (LinearMap.ker d₁).subtype.baseChange A x ∈ LinearMap.ker (d₁.baseChange A) := by
    intro x
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have : d₁ ∘ₗ (LinearMap.ker d₁).subtype = 0 := by ext z; exact z.2
    rw [this]; simp
  have sq : Function.Surjective ((Submodule.mkQ ((LinearMap.range d₀).comap
      (LinearMap.ker d₁).subtype)).baseChange A) :=
    LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective _)
  constructor
  · intro hs w hw
    obtain ⟨q, hq⟩ := hs (Submodule.Quotient.mk ⟨w, hw⟩)
    obtain ⟨x, rfl⟩ := sq q
    rw [phi_tmul A d₀ d₁ x (kerm x), Submodule.Quotient.eq] at hq
    obtain ⟨v, hv⟩ := hq
    let d' : K₀ →ₗ[R] LinearMap.ker d₁ := d₀.codRestrict _ fun c => LinearMap.congr_fun h c
    have e : (LinearMap.ker d₁).subtype ∘ₗ d' = d₀ := by ext; rfl
    refine ⟨x - d'.baseChange A v, ?_⟩
    rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, hv]
    simp
  · intro hg q
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, rfl⟩ := hg w hw
    exact ⟨_, phi_tmul A d₀ d₁ x hw⟩

/-- The projector onto cocycles. -/
lemma exists_proj {f : R} {s : K₂ →ₗ[R] K₁} {d₁ : K₁ →ₗ[R] K₂}
    (hs : ∀ x, d₁ (s (d₁ x)) = f • d₁ x) : ∃ e : K₁ →ₗ[R] LinearMap.ker d₁,
      (∀ x, (e x : K₁) = f • x - s (d₁ x)) ∧ ∀ z : LinearMap.ker d₁, e z = f • z := by
  have hm : ∀ x, (f • (LinearMap.id : K₁ →ₗ[R] K₁) - s ∘ₗ d₁) x ∈ LinearMap.ker d₁ := fun x => by
    rw [LinearMap.mem_ker]
    simp [hs]
  refine ⟨(f • LinearMap.id - s ∘ₗ d₁).codRestrict _ hm, fun x => rfl, fun z => ?_⟩
  apply Subtype.ext
  simp [LinearMap.mem_ker.1 z.2]

lemma gen_of_split (A : Type u) [CommRing A] [Algebra R A] {f : R} {s : K₂ →ₗ[R] K₁}
    {d₁ : K₁ →ₗ[R] K₂} (hs : ∀ x, d₁ (s (d₁ x)) = f • d₁ x) (hf : IsUnit (algebraMap R A f)) :
    Gen A d₁ := by
  obtain ⟨e, he, -⟩ := exists_proj hs
  intro w hw
  obtain ⟨u, hu⟩ := hf
  refine ⟨(↑u⁻¹ : A) • e.baseChange A w, ?_⟩
  have : (LinearMap.ker d₁).subtype ∘ₗ e = f • LinearMap.id - s ∘ₗ d₁ := by ext x; exact he x
  rw [map_smul, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, this, LinearMap.baseChange_sub,
    LinearMap.baseChange_smul, LinearMap.baseChange_comp, LinearMap.sub_apply, LinearMap.comp_apply, hw,
    map_zero, sub_zero, LinearMap.smul_apply, LinearMap.baseChange_id, LinearMap.id_apply,
    ← algebraMap_smul A f, ← hu, smul_smul, Units.inv_mul, one_smul]

lemma ker_base (A : Type u) [CommRing A] [Algebra R A] (d₁ : K₁ →ₗ[R] K₂)
    (x : A ⊗[R] LinearMap.ker d₁) :
    (LinearMap.ker d₁).subtype.baseChange A x ∈ LinearMap.ker (d₁.baseChange A) := by
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  have : d₁ ∘ₗ (LinearMap.ker d₁).subtype = 0 := by ext z; exact z.2
  rw [this]; simp

lemma phi_zero (A : Type u) [CommRing A] [Algebra R A] (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂)
    (x : A ⊗[R] LinearMap.ker d₁) (h : φ A d₀ d₁ ((Submodule.mkQ _).baseChange A x) = 0) :
    ∃ v, d₀.baseChange A v = (LinearMap.ker d₁).subtype.baseChange A x := by
  rw [phi_tmul A d₀ d₁ x (ker_base A d₁ x), Submodule.Quotient.mk_eq_zero] at h
  exact h

lemma lift_eq (A : Type u) [CommRing A] [Algebra R A] {f : R}
    {d₀ : K₀ →ₗ[R] K₁} {d₁ : K₁ →ₗ[R] K₂} (d' : K₀ →ₗ[R] LinearMap.ker d₁)
    (e : K₁ →ₗ[R] LinearMap.ker d₁) (e1 : e ∘ₗ d₀ = f • d')
    (e2 : e ∘ₗ (LinearMap.ker d₁).subtype = f • LinearMap.id)
    (hf : IsUnit (algebraMap R A f)) (v : A ⊗[R] K₀) (x : A ⊗[R] LinearMap.ker d₁)
    (hv : d₀.baseChange A v = (LinearMap.ker d₁).subtype.baseChange A x) :
    d'.baseChange A v = x := by
  have h3 := congrArg (e.baseChange A) hv
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp, e1, e2, LinearMap.baseChange_smul, LinearMap.baseChange_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.baseChange_id, LinearMap.id_apply,
    ← algebraMap_smul A f, ← algebraMap_smul A f] at h3
  exact hf.smul_left_cancel.1 h3

lemma mkQ_kill (A : Type u) [CommRing A] [Algebra R A] (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂)
    (d' : K₀ →ₗ[R] LinearMap.ker d₁) (hd : ∀ c, (d' c : K₁) = d₀ c) (v : A ⊗[R] K₀) :
    (Submodule.mkQ ((LinearMap.range d₀).comap (LinearMap.ker d₁).subtype)).baseChange A
      (d'.baseChange A v) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  have : (Submodule.mkQ ((LinearMap.range d₀).comap (LinearMap.ker d₁).subtype)) ∘ₗ d' = 0 := by
    ext c
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c, (hd c).symm⟩
  rw [this]; simp

lemma bij_of_split (A : Type u) [CommRing A] [Algebra R A] {f : R} {s : K₂ →ₗ[R] K₁}
    (d₀ : K₀ →ₗ[R] K₁) {d₁ : K₁ →ₗ[R] K₂} (h : d₁ ∘ₗ d₀ = 0)
    (hs : ∀ x, d₁ (s (d₁ x)) = f • d₁ x) (hf : IsUnit (algebraMap R A f)) :
    Function.Bijective (φ A d₀ d₁) := by
  have hg := gen_of_split A hs hf
  refine ⟨?_, (surj_iff_gen A d₀ d₁ h).2 hg⟩
  obtain ⟨e, he, he'⟩ := exists_proj hs
  rw [injective_iff_map_eq_zero]
  intro q hq
  have sq : Function.Surjective ((Submodule.mkQ ((LinearMap.range d₀).comap
      (LinearMap.ker d₁).subtype)).baseChange A) :=
    LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective _)
  obtain ⟨x, rfl⟩ := sq q
  obtain ⟨v, hv⟩ := phi_zero A d₀ d₁ x hq
  let d' : K₀ →ₗ[R] LinearMap.ker d₁ := d₀.codRestrict _ fun c => LinearMap.congr_fun h c
  have e1 : e ∘ₗ d₀ = f • d' := LinearMap.ext fun c => he' (d' c)
  have e2 : e ∘ₗ (LinearMap.ker d₁).subtype = f • LinearMap.id := LinearMap.ext fun c => he' c
  rw [← lift_eq A d' e e1 e2 hf v x hv]
  exact mkQ_kill A d₀ d₁ d' (fun _ => rfl) v

lemma cancel_nat {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (T κ : Type u) [CommRing T] [Algebra R T] [CommRing κ] [Algebra R κ] [Algebra T κ]
    [IsScalarTower R T κ] (g : M →ₗ[R] N) (η : κ ⊗[T] (T ⊗[R] M)) :
    AlgebraTensorModule.cancelBaseChange R T κ κ N ((g.baseChange T).baseChange κ η) =
      g.baseChange κ (AlgebraTensorModule.cancelBaseChange R T κ κ M η) := by
  induction η with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a m =>
    induction m with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul b m => simp

lemma range_inj (T κ : Type u) [CommRing T] [Algebra R T] [CommRing κ] [Algebra R κ] [Algebra T κ]
    [IsScalarTower R T κ] (d₁ : K₁ →ₗ[R] K₂) (h : Gen κ d₁) :
    Function.Injective ((LinearMap.range (d₁.baseChange T)).subtype.lTensor κ) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  obtain ⟨η, rfl⟩ := LinearMap.lTensor_surjective κ
    (LinearMap.surjective_rangeRestrict (d₁.baseChange T)) ξ
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp] at hξ
  have h0 : d₁.baseChange κ (AlgebraTensorModule.cancelBaseChange R T κ κ K₁ η) = 0 := by
    rw [← cancel_nat]
    have : (d₁.baseChange T).baseChange κ η = 0 := hξ
    rw [this, map_zero]
  obtain ⟨x, hx⟩ := h _ h0
  have key : ∀ x : κ ⊗[R] LinearMap.ker d₁, (d₁.baseChange T).rangeRestrict.lTensor κ
      ((AlgebraTensorModule.cancelBaseChange R T κ κ K₁).symm
        ((LinearMap.ker d₁).subtype.baseChange κ x)) = 0 := by
    intro x
    induction x with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul a z =>
      have e : (d₁.baseChange T).rangeRestrict (1 ⊗ₜ[R] (z : K₁)) = 0 := by
        apply Subtype.ext
        simp [LinearMap.mem_ker.1 z.2]
      rw [LinearMap.baseChange_tmul, AlgebraTensorModule.cancelBaseChange_symm_tmul,
        LinearMap.lTensor_tmul]
      exact (congrArg (a ⊗ₜ[T] ·) e).trans (tmul_zero _ _)
  have h1 := key x
  rwa [hx, LinearEquiv.symm_apply_apply] at h1

lemma local_split (S : Type u) [CommRing S] [IsLocalRing S] {M N : Type u} [AddCommGroup M]
    [Module S M] [AddCommGroup N] [Module S N] [Module.Finite S M] [Module.Finite S N]
    [Module.Free S N] (d : M →ₗ[S] N)
    (inj : Function.Injective ((LinearMap.range d).subtype.lTensor (IsLocalRing.ResidueField S))) :
    ∃ s : N →ₗ[S] M, ∀ x, d (s (d x)) = d x := by
  have : Module.Finite S (LinearMap.range d) := Module.Finite.range d
  obtain ⟨ρ, hρ⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective _).2 inj
  have : Module.Projective S (LinearMap.range d) := Module.Projective.of_split _ _ hρ
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict d)
  refine ⟨σ ∘ₗ ρ, fun x => ?_⟩
  have h1 : ρ (d x) = d.rangeRestrict x := LinearMap.congr_fun hρ (d.rangeRestrict x)
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hσ (d.rangeRestrict x))
  rw [LinearMap.comp_apply, h1]
  exact h2

lemma clear_denom (p : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization p S]
    (d₁ : K₁ →ₗ[R] K₂) [Module.Finite R K₁] [Module.FinitePresentation R K₂]
    (s : S ⊗[R] K₂ →ₗ[S] S ⊗[R] K₁)
    (split : ∀ x, d₁.baseChange S (s (d₁.baseChange S x)) = d₁.baseChange S x) :
    ∃ f ∈ p, ∃ s : K₂ →ₗ[R] K₁, ∀ x, d₁ (s (d₁ x)) = f • d₁ x := by
  obtain ⟨g, u, hg⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule p
    (TensorProduct.mk R S K₁ 1) ((s.restrictScalars R) ∘ₗ TensorProduct.mk R S K₂ 1)
  have hg' : ∀ q, (1 : S) ⊗ₜ[R] g q = (u : R) • s (1 ⊗ₜ q) := fun q => LinearMap.congr_fun hg q
  obtain ⟨v, hv⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule p
    (TensorProduct.mk R S K₂ 1) (d₁ ∘ₗ g ∘ₗ d₁) ((u : R) • d₁) (by
      ext x
      have h1 : d₁.baseChange S ((1 : S) ⊗ₜ[R] g (d₁ x)) = (u : R) • ((1 : S) ⊗ₜ[R] d₁ x) := by
        rw [hg', LinearMap.map_smul_of_tower]
        congr 1
        exact split (1 ⊗ₜ x)
      show (1 : S) ⊗ₜ[R] d₁ (g (d₁ x)) = (1 : S) ⊗ₜ[R] ((u : R) • d₁ x)
      rw [tmul_smul]
      exact h1)
  refine ⟨v * u, (v * u).2, (v : R) • g, fun x => ?_⟩
  have := LinearMap.congr_fun hv x
  rw [LinearMap.smul_apply, map_smul, mul_smul]
  exact this

lemma reg_of_gen (y : PrimeSpectrum R) (d₁ : K₁ →ₗ[R] K₂) [Module.Finite R K₁]
    [Module.Finite R K₂] [Module.Projective R K₂]
    (h : Gen y.asIdeal.ResidueField d₁) : Reg y d₁ := by
  have : Module.Free (Localization.AtPrime y.asIdeal) (Localization.AtPrime y.asIdeal ⊗[R] K₂) :=
    Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation R K₂ := Module.finitePresentation_of_projective R K₂
  obtain ⟨s, hs⟩ := local_split (Localization.AtPrime y.asIdeal)
    (d₁.baseChange (Localization.AtPrime y.asIdeal))
    (range_inj (Localization.AtPrime y.asIdeal) y.asIdeal.ResidueField d₁ h)
  obtain ⟨f, hf, s, hs⟩ := clear_denom y.asIdeal.primeCompl _ d₁ s hs
  exact ⟨f, hf, s, hs⟩

lemma inj_of_split {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (T κ : Type u) [CommRing T] [Algebra R T] [CommRing κ] [Algebra R κ] [Algebra T κ]
    [IsScalarTower R T κ] (g : M →ₗ[R] N) (l : T ⊗[R] N →ₗ[T] T ⊗[R] M)
    (hl : l ∘ₗ g.baseChange T = LinearMap.id) : Function.Injective (g.baseChange κ) := by
  let c₁ := AlgebraTensorModule.cancelBaseChange R T κ κ M
  let c₂ := AlgebraTensorModule.cancelBaseChange R T κ κ N
  have nat : ∀ η, c₂ ((g.baseChange T).baseChange κ η) = g.baseChange κ (c₁ η) := cancel_nat T κ g
  have i1 : Function.Injective ((g.baseChange T).baseChange κ) := by
    refine Function.LeftInverse.injective (g := l.baseChange κ) fun x => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hl]
    simp
  intro a b hab
  obtain ⟨a, rfl⟩ := c₁.surjective a
  obtain ⟨b, rfl⟩ := c₁.surjective b
  rw [← nat, ← nat] at hab
  rw [i1 (c₂.injective hab)]
end

theorem OMA.solution : type_of% @OMA.S_mo_392172.main := by
  intro R _ K₀ K₁ K₂ K₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₀ d₁ d₂ h01 h12 y hs
  have reg₂ : Reg y d₂ := reg_of_gen y d₂ ((surj_iff_gen _ d₁ d₂ h12).1 hs)
  obtain ⟨f, hf, s, hfs⟩ := reg₂
  refine ⟨⟨f, hf, fun A _ _ hA => bij_of_split A d₁ h12 hfs hA⟩, ?_⟩
  rw [surj_iff_gen _ d₀ d₁ h01]
  obtain ⟨e, he, he'⟩ := exists_proj hfs
  constructor
  · intro hg
    obtain ⟨f', hf', s', hfs'⟩ := reg_of_gen y d₁ hg
    refine ⟨f * f', fun h => (y.2.mem_or_mem h).elim hf hf', ?_⟩
    let T := Localization.Away (f * f')
    let B : Submodule R (LinearMap.ker d₂) := (LinearMap.range d₁).comap (LinearMap.ker d₂).subtype
    let i : H d₁ d₂ →ₗ[R] K₂ := Submodule.liftQ B
      ((f' • (LinearMap.id : K₂ →ₗ[R] K₂) - d₁ ∘ₗ s') ∘ₗ (LinearMap.ker d₂).subtype) (by
        rintro ⟨z, hz⟩ ⟨w, hw⟩
        have hw' : d₁ w = z := hw
        simp [← hw', hfs'])
    let π : K₂ →ₗ[R] H d₁ d₂ := B.mkQ ∘ₗ e
    have comp : π ∘ₗ i = (f * f') • (LinearMap.id : H d₁ d₂ →ₗ[R] H d₁ d₂) := by
      apply Submodule.linearMap_qext
      ext z
      show (Submodule.Quotient.mk (e (f' • (z : K₂) - d₁ (s' z))) : H d₁ d₂) =
        (f * f') • (Submodule.Quotient.mk z : H d₁ d₂)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      refine ⟨-(f • s' z), ?_⟩
      have h1 : d₂ (d₁ (s' z)) = 0 := LinearMap.congr_fun h12 _
      have h2 : (e (f' • (z : K₂) - d₁ (s' z)) : K₂) = f • (f' • (z : K₂) - d₁ (s' z)) := by
        rw [he, map_sub, map_smul, h1, LinearMap.mem_ker.1 z.2]
        simp
      show d₁ (-(f • s' z)) = (e (f' • (z : K₂) - d₁ (s' z)) : K₂) - (f * f') • (z : K₂)
      rw [h2, map_neg, map_smul, smul_sub, mul_smul]
      abel
    have hu : IsUnit (algebraMap R T (f * f')) := IsLocalization.Away.algebraMap_isUnit _
    obtain ⟨u, hu⟩ := hu
    have comp' : ((↑u⁻¹ : T) • π.baseChange T) ∘ₗ i.baseChange T = LinearMap.id := by
      rw [LinearMap.smul_comp, ← LinearMap.baseChange_comp, comp, LinearMap.baseChange_smul,
        LinearMap.baseChange_id, ← algebraMap_smul T (f * f'), ← hu, smul_smul, Units.inv_mul, one_smul]
    exact ⟨Module.Finite.of_surjective ((↑u⁻¹ : T) • π.baseChange T) fun x =>
        ⟨_, LinearMap.congr_fun comp' x⟩, Module.Projective.of_split _ _ comp'⟩
  · rintro ⟨g, hg, -, hproj⟩
    let T := Localization.Away g
    let κ := y.asIdeal.ResidueField
    have hu : ∀ r ∉ y.asIdeal, IsUnit (algebraMap R κ r) := by
      intro r hr
      rw [isUnit_iff_ne_zero, Ne, Ideal.algebraMap_residueField_eq_zero]
      exact hr
    let _ : Algebra T κ := (IsLocalization.Away.lift g (hu g hg)).toAlgebra
    have : IsScalarTower R T κ := IsScalarTower.of_algebraMap_eq fun r =>
      (IsLocalization.Away.lift_eq g (hu g hg) r).symm
    let B : Submodule R (LinearMap.ker d₂) := (LinearMap.range d₁).comap (LinearMap.ker d₂).subtype
    have ex : Function.Exact (B.subtype.baseChange T) (B.mkQ.baseChange T) :=
      lTensor_exact T (LinearMap.exact_subtype_mkQ B) (Submodule.mkQ_surjective _)
    have surj : Function.Surjective (B.mkQ.baseChange T) :=
      LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective _)
    have inj : Function.Injective (B.subtype.baseChange T) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ B.subtype_injective
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (B.mkQ.baseChange T) LinearMap.id surj
    obtain ⟨-, l, hl⟩ := (ex.split_tfae'.out 0 1 :
      (Function.Injective (B.subtype.baseChange T) ∧
        ∃ l, (B.mkQ.baseChange T) ∘ₗ l = LinearMap.id) ↔
      (Function.Surjective (B.mkQ.baseChange T) ∧
        ∃ l, l ∘ₗ (B.subtype.baseChange T) = LinearMap.id)).1 ⟨inj, σ, hσ⟩
    have iB := inj_of_split T κ B.subtype l hl
    -- cocycles stay a summand
    have iZ : Function.Injective ((LinearMap.ker d₂).subtype.baseChange κ) := by
      intro a b hab
      have h := congrArg (e.baseChange κ) hab
      have e2 : e ∘ₗ (LinearMap.ker d₂).subtype = f • LinearMap.id := by
        ext c
        exact congrArg Subtype.val (he' c)
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e2,
        LinearMap.baseChange_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.baseChange_id,
        LinearMap.id_apply, LinearMap.id_apply, ← algebraMap_smul κ f, ← algebraMap_smul κ f] at h
      exact (hu f hf).smul_left_cancel.1 h
    let d'' : K₁ →ₗ[R] LinearMap.ker d₂ :=
      d₁.codRestrict (LinearMap.ker d₂) fun c => LinearMap.congr_fun h12 c
    have hB : ∀ c, d'' c ∈ B := fun c => Submodule.mem_comap.2 ⟨c, rfl⟩
    let d' : K₁ →ₗ[R] B := d''.codRestrict B hB
    have fac : (LinearMap.ker d₂).subtype ∘ₗ B.subtype ∘ₗ d' = d₁ := by ext; rfl
    have sd : Function.Surjective d' := by
      rintro ⟨⟨z, hz⟩, ⟨w, hw⟩⟩
      exact ⟨w, Subtype.ext (Subtype.ext hw)⟩
    have ex' : Function.Exact (LinearMap.ker d₁).subtype d' := by
      intro x
      constructor
      · intro hx
        refine ⟨⟨x, ?_⟩, rfl⟩
        exact congrArg (fun b : B => ((b : LinearMap.ker d₂) : K₂)) hx
      · rintro ⟨z, rfl⟩
        exact Subtype.ext (Subtype.ext z.2)
    have ex'' := lTensor_exact κ ex' sd
    intro w hw
    rw [← fac, LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hw
    have h1 : d'.baseChange κ w = 0 := iB (iZ (by simpa using hw))
    exact (ex'' w).1 h1
