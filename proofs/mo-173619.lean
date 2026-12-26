import OMAStatements.S_mo_173619

/-!
# Disproof of MathOverflow 173619

We construct a universe-polymorphic counterexample to MathOverflow 173619 over
`k = ULift ℚ` (and in fact over every field `k`), taking `B = SVect (RatFunc k)` to be the
small skeletal category of finite-dimensional vector spaces over the rational function field
`K = k(X)`, `A₁ = A₂ = SVect k`, `A₀ = SVect k × SVect k`, and `F₁ = F₂ = diagFun (SVect k)`
the exact `k`-linear diagonal functors.

- All four categories `B, A₀, A₁, A₂` are small finite-length `k`-linear abelian categories,
  and the 2-pullback `PB F = A₁ ×_{A₀} A₂` (over any field `F`) is a small finite-length
  `F`-linear abelian category equivalent to finite-dimensional `F[T, T⁻¹]`-modules via the
  distinguished automorphism `pbAut Z = Z.iso.hom.2 ≫ Z.iso.inv.1`.
- The Kelly-Lopez Franco right exact `k`-linear tensor products are `T₁ = T₂ = SVect K`,
  `T₀ = SVect K × SVect K`, and `TP = AlgPB k K`, the full subcategory of `PB K` consisting of
  objects whose distinguished automorphism `pbAut Z` is annihilated by some nonzero polynomial
  in `k[X]` (a small finite-length `k`-linear abelian category, so all four tensor products are
  also Deligne tensor products). We prove the full universal 2-equivalence `IsRexTensorProduct`
  for `svTensor`, `svProdTensor`, and `pbTensor` via companion `k[T]/(p(T))`-presentations.
- Under these identifications `G₁ = G₂ = diagFun (SVect K)` and the canonical comparison functor
  `CatPullback.lift P₁ P₂ α : AlgPB k K ⥤ PB K` is the full inclusion `algIncl k K`. It fails
  to be essentially surjective because the 1-dimensional object `Zstar` with automorphism
  multiplication by the transcendental element `X ∈ k(X)` is not annihilated by any nonzero
  polynomial over `k`.
-/

namespace Mo173619Proof

open CategoryTheory CategoryTheory.Limits OMA.S_mo_173619

universe u

/-! ### Section 1: Small skeletal category `SVect F` of finite-dimensional `F`-vector spaces -/

open scoped ZeroObject

private lemma hasZeroObj_of_finColim {E : Type u} [SmallCategory E] [Preadditive E]
    [HasFiniteColimits E] : HasZeroObject E :=
  ⟨⟨⊥_ E,
    fun _ => ⟨⟨0⟩, fun f => Subsingleton.elim f 0⟩,
    fun _ => ⟨⟨0⟩, fun f => by
      have h0 : 𝟙 (⊥_ E) = 0 := Subsingleton.elim _ _
      calc f = f ≫ 𝟙 (⊥_ E) := (Category.comp_id f).symm
        _ = 0 := by rw [h0, comp_zero]⟩⟩⟩

private lemma isEquiv_of_isos {C : Type*} [Category C] {D : Type*} [Category D]
    (F : C ⥤ D) (G : D ⥤ C) (η : 𝟭 C ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 D) : F.IsEquivalence := by
  have hFf : F.Faithful := ⟨fun {X Y} f₁ f₂ h => by
    have h1 := η.hom.naturality f₁
    have h2 := η.hom.naturality f₂
    simp only [Functor.id_map, Functor.comp_map, h] at h1 h2
    exact (cancel_mono (η.hom.app Y)).mp (h1.trans h2.symm)⟩
  have hGf : G.Faithful := ⟨fun {X Y} g₁ g₂ h => by
    have h1 := ε.hom.naturality g₁
    have h2 := ε.hom.naturality g₂
    simp only [Functor.id_map, Functor.comp_map, h] at h1 h2
    exact (cancel_epi (ε.hom.app X)).mp (h1.symm.trans h2)⟩
  have hFfull : F.Full :=
    { map_surjective := fun {X Y} g =>
        ⟨η.hom.app X ≫ G.map g ≫ η.inv.app Y, hGf.map_injective (by
          let u := η.hom.app X ≫ G.map g ≫ η.inv.app Y
          have hn : u ≫ η.hom.app Y = η.hom.app X ≫ G.map (F.map u) := η.hom.naturality u
          have hu : u ≫ η.hom.app Y = η.hom.app X ≫ G.map g := by simp [u]
          exact (cancel_epi (η.hom.app X)).mp (hn.symm.trans hu))⟩ }
  have hFess : F.EssSurj := ⟨fun Y => ⟨G.obj Y, ⟨ε.app Y⟩⟩⟩
  exact {}

private noncomputable def mapCokernelCoforkIsColimit {C D : Type u}
    [SmallCategory C] [Preadditive C]
    [SmallCategory D] [Preadditive D]
    (G : C ⥤ D) [G.Additive] {X Y Z : C} {f : X ⟶ Y} {π : Y ⟶ Z} (w : f ≫ π = 0)
    (hw : G.map f ≫ G.map π = 0)
    (hc : IsColimit (CokernelCofork.ofπ π w)) [PreservesColimit (parallelPair f 0) G] :
    IsColimit (CokernelCofork.ofπ (G.map π) hw) := by
  let w' : f ≫ π = 0 ≫ π := w.trans (zero_comp).symm
  let h1 := isColimitMapCoconeCoforkEquiv G w' (isColimitOfPreserves G hc)
  have hcond : ∀ s : Cofork (G.map f) 0, G.map f ≫ s.π = G.map 0 ≫ s.π := fun s => by
    rw [CokernelCofork.condition s, G.map_zero, zero_comp]
  exact Cofork.IsColimit.mk _
    (fun s => h1.desc (Cofork.ofπ s.π (hcond s)))
    (fun s => h1.fac (Cofork.ofπ s.π (hcond s)) WalkingParallelPair.one)
    (fun s m hm => Cofork.IsColimit.hom_ext h1
      (hm.trans (h1.fac (Cofork.ofπ s.π (hcond s)) WalkingParallelPair.one).symm))

private noncomputable def mapKernelForkIsLimit {C D : Type u}
    [SmallCategory C] [Preadditive C]
    [SmallCategory D] [Preadditive D]
    (G : C ⥤ D) [G.Additive] {W X Y : C} {f : X ⟶ Y} {ι : W ⟶ X} (w : ι ≫ f = 0)
    (hw : G.map ι ≫ G.map f = 0)
    (hc : IsLimit (KernelFork.ofι ι w)) [PreservesLimit (parallelPair f 0) G] :
    IsLimit (KernelFork.ofι (G.map ι) hw) := by
  let w' : ι ≫ f = ι ≫ 0 := w.trans (comp_zero).symm
  let h1 := isLimitMapConeForkEquiv G w' (isLimitOfPreserves G hc)
  have hcond : ∀ s : Fork (G.map f) 0, s.ι ≫ G.map f = s.ι ≫ G.map 0 := fun s => by
    rw [KernelFork.condition s, G.map_zero, comp_zero]
  exact Fork.IsLimit.mk _
    (fun s => h1.lift (Fork.ofι s.ι (hcond s)))
    (fun s => h1.fac (Fork.ofι s.ι (hcond s)) WalkingParallelPair.zero)
    (fun s m hm => Fork.IsLimit.hom_ext h1
      (hm.trans (h1.fac (Fork.ofι s.ι (hcond s)) WalkingParallelPair.zero).symm))

private lemma preservesColimitOfCokernel {C D : Type u}
    [SmallCategory C] [Preadditive C]
    [SmallCategory D] [Preadditive D]
    (G : C ⥤ D) [G.Additive] {X Y Z : C} {f : X ⟶ Y} {π : Y ⟶ Z} (w : f ≫ π = 0)
    (hc0 : IsColimit (CokernelCofork.ofπ π w))
    {hw : G.map f ≫ G.map π = 0} (hc : IsColimit (CokernelCofork.ofπ (G.map π) hw)) :
    PreservesColimit (parallelPair f 0) G := by
  have hcond : ∀ s : Cofork (G.map f) (G.map 0), G.map f ≫ s.π = 0 := fun s =>
    s.condition.trans ((congrArg (· ≫ s.π) (G.map_zero X Y)).trans zero_comp)
  exact preservesColimit_of_preserves_colimit_cocone hc0
    ((isColimitMapCoconeCoforkEquiv G (w.trans zero_comp.symm)).symm (Cofork.IsColimit.mk _
      (fun s => hc.desc (CokernelCofork.ofπ s.π (hcond s)))
      (fun s => hc.fac (CokernelCofork.ofπ s.π (hcond s)) WalkingParallelPair.one)
      (fun s m hm => Cofork.IsColimit.hom_ext hc
        (hm.trans (hc.fac (CokernelCofork.ofπ s.π (hcond s)) WalkingParallelPair.one).symm))))

private lemma preservesLimitOfKernel {C D : Type u}
    [SmallCategory C] [Preadditive C]
    [SmallCategory D] [Preadditive D]
    (G : C ⥤ D) [G.Additive] {W X Y : C} {f : X ⟶ Y} {ι : W ⟶ X} (w : ι ≫ f = 0)
    (hc0 : IsLimit (KernelFork.ofι ι w))
    {hw : G.map ι ≫ G.map f = 0} (hc : IsLimit (KernelFork.ofι (G.map ι) hw)) :
    PreservesLimit (parallelPair f 0) G := by
  have hcond : ∀ s : Fork (G.map f) (G.map 0), s.ι ≫ G.map f = 0 := fun s =>
    s.condition.trans ((congrArg (s.ι ≫ ·) (G.map_zero X Y)).trans comp_zero)
  exact preservesLimit_of_preserves_limit_cone hc0
    ((isLimitMapConeForkEquiv G (w.trans comp_zero.symm)).symm (Fork.IsLimit.mk _
      (fun s => hc.lift (KernelFork.ofι s.ι (hcond s)))
      (fun s => hc.fac (KernelFork.ofι s.ι (hcond s)) WalkingParallelPair.zero)
      (fun s m hm => Fork.IsLimit.hom_ext hc
        (hm.trans (hc.fac (KernelFork.ofι s.ι (hcond s)) WalkingParallelPair.zero).symm))))

private structure SVect (F : Type u) where
  dim : ℕ
  tag : PUnit.{u + 1} := PUnit.unit

private abbrev sv (F : Type u) (n : ℕ) : SVect F := ⟨n, PUnit.unit⟩

private instance instSmallCategorySVect (F : Type u) [Field F] : SmallCategory (SVect F) where
  Hom X Y := (Fin X.dim → F) →ₗ[F] (Fin Y.dim → F)
  id _ := LinearMap.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private instance instCoeFunSVHom {F : Type u} [Field F] (X Y : SVect F) :
    CoeFun (X ⟶ Y) (fun _ => (Fin X.dim → F) → (Fin Y.dim → F)) :=
  ⟨fun f => DFunLike.coe (F := (Fin X.dim → F) →ₗ[F] (Fin Y.dim → F)) f⟩

private abbrev svL {F : Type u} [Field F] {X Y : SVect F} (f : X ⟶ Y) :
    (Fin X.dim → F) →ₗ[F] (Fin Y.dim → F) := f

private lemma sv_hom_ext {F : Type u} [Field F] {X Y : SVect F} {f g : X ⟶ Y}
    (h : ∀ (v : Fin X.dim → F) (i : Fin Y.dim), f v i = g v i) : f = g :=
  LinearMap.ext fun v => funext fun i => h v i

private lemma sv_comp_apply {F : Type u} [Field F] {X Y Z : SVect F}
    (f : X ⟶ Y) (g : Y ⟶ Z) (v : Fin X.dim → F) : (f ≫ g) v = g (f v) := rfl

private lemma sv_id_apply {F : Type u} [Field F] (X : SVect F) (v : Fin X.dim → F) :
    (𝟙 X : X ⟶ X) v = v := rfl

private instance instPreadditiveSVect (F : Type u) [Field F] : Preadditive (SVect F) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((Fin X.dim → F) →ₗ[F] (Fin Y.dim → F)))
  add_comp _ _ _ _ _ _ := LinearMap.comp_add _ _ _
  comp_add _ _ _ _ _ _ := LinearMap.add_comp _ _ _

private instance instLinearSVect (k F : Type u) [Field k] [Field F] [Algebra k F] :
    Linear k (SVect F) where
  homModule X Y := Module.compHom ((Fin X.dim → F) →ₗ[F] (Fin Y.dim → F)) (algebraMap k F)
  smul_comp _ _ _ r f g := LinearMap.comp_smul g (algebraMap k F r) f
  comp_smul _ _ _ f r g := LinearMap.smul_comp (algebraMap k F r) g f

private lemma sv_smul_apply {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X Y : SVect F} (r : k) (f : X ⟶ Y) (v : Fin X.dim → F) :
    (r • f) v = algebraMap k F r • f v := rfl

private noncomputable def svKernelFork {F : Type u} [Field F] {X Y : SVect F} (f : X ⟶ Y) :
    KernelFork f :=
  let K := LinearMap.ker f
  let b := Module.finBasis F K
  let ι : sv F (Module.finrank F K) ⟶ X := K.subtype.comp b.equivFun.symm.toLinearMap
  KernelFork.ofι ι (sv_hom_ext fun v i => by
    exact congrFun (LinearMap.mem_ker.mp (b.equivFun.symm v).2) i)

private noncomputable def svKernelIsLimit {F : Type u} [Field F] {X Y : SVect F} (f : X ⟶ Y) :
    IsLimit (svKernelFork f) := by
  let K := LinearMap.ker f
  let b := Module.finBasis F K
  refine Fork.IsLimit.mk (svKernelFork f)
    (fun s => b.equivFun.toLinearMap.comp (LinearMap.codRestrict K s.ι fun v =>
      LinearMap.mem_ker.mpr (congrArg (fun g : s.pt ⟶ Y => g v) (KernelFork.condition s))))
    (fun s => sv_hom_ext fun v i => by
      change K.subtype (b.equivFun.symm (b.equivFun ⟨s.ι v, _⟩)) i = s.ι v i
      simp)
    (fun s m hm => sv_hom_ext fun v i => by
      have h1 : K.subtype (b.equivFun.symm (m v)) = s.ι v :=
        congrArg (fun g : s.pt ⟶ X => g v) hm
      have hs0 : f (s.ι v) = 0 :=
        congrArg (fun g : s.pt ⟶ Y => g v) (KernelFork.condition s)
      have h2 : b.equivFun.symm (m v) = ⟨s.ι v, LinearMap.mem_ker.mpr hs0⟩ := Subtype.ext h1
      have h3 : m v = b.equivFun ⟨s.ι v, LinearMap.mem_ker.mpr hs0⟩ := by
        rw [← h2]; exact (b.equivFun.apply_symm_apply (m v)).symm
      exact congrFun h3 i)

private noncomputable instance instHasKernelsSVect (F : Type u) [Field F] :
    HasKernels (SVect F) :=
  ⟨fun f => HasLimit.mk ⟨svKernelFork f, svKernelIsLimit f⟩⟩

private noncomputable def svCokernelCofork {F : Type u} [Field F] {X Y : SVect F} (f : X ⟶ Y) :
    CokernelCofork f :=
  let Q := (Fin Y.dim → F) ⧸ LinearMap.range f
  let b := Module.finBasis F Q
  let π : Y ⟶ sv F (Module.finrank F Q) := b.equivFun.toLinearMap.comp (Submodule.mkQ _)
  CokernelCofork.ofπ π (sv_hom_ext fun v i => by
    change b.equivFun (Submodule.mkQ (LinearMap.range f) (f v)) i = 0
    have h0 : Submodule.mkQ (LinearMap.range f) (f v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
    rw [h0, map_zero]; rfl)

private noncomputable def svCokernelIsColimit {F : Type u} [Field F] {X Y : SVect F}
    (f : X ⟶ Y) : IsColimit (svCokernelCofork f) := by
  let Q := (Fin Y.dim → F) ⧸ LinearMap.range f
  let b := Module.finBasis F Q
  have hle : ∀ s : Cofork f 0, LinearMap.range f ≤ LinearMap.ker s.π := by
    rintro s _ ⟨v, rfl⟩
    exact LinearMap.mem_ker.mpr (congrArg (fun g : X ⟶ s.pt => g v) (CokernelCofork.condition s))
  refine Cofork.IsColimit.mk (svCokernelCofork f)
    (fun s => (Submodule.liftQ (LinearMap.range f) s.π (hle s)).comp b.equivFun.symm.toLinearMap)
    (fun s => sv_hom_ext fun v i => by
      have h0 : Submodule.liftQ (LinearMap.range f) s.π (hle s)
          (b.equivFun.symm (b.equivFun (Submodule.mkQ (LinearMap.range f) v))) = s.π v := by
        rw [b.equivFun.symm_apply_apply]; rfl
      exact congrFun h0 i)
    (fun s m hm => sv_hom_ext fun v i => by
      let v' : Fin (Module.finrank F Q) → F := v
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (LinearMap.range f) (b.equivFun.symm v')
      have hvy : b.equivFun (Submodule.mkQ (LinearMap.range f) y) = v' := by
        rw [hy]; exact b.equivFun.apply_symm_apply v'
      have h1 : m v = s.π y := by
        change m v' = s.π y; rw [← hvy]; exact congrArg (fun g : Y ⟶ s.pt => g y) hm
      have h2 : Submodule.liftQ (LinearMap.range f) s.π (hle s) (b.equivFun.symm v') = s.π y := by
        rw [← hy]; rfl
      exact congrFun (h1.trans h2.symm) i)

private noncomputable instance instHasCokernelsSVect (F : Type u) [Field F] :
    HasCokernels (SVect F) :=
  ⟨fun f => HasColimit.mk ⟨svCokernelCofork f, svCokernelIsColimit f⟩⟩

private lemma sv_mono_iff_inj {F : Type u} [Field F] {X Y : SVect F} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  constructor
  · intro _ u v huv
    let g : sv F 1 ⟶ X := LinearMap.pi fun i =>
      (LinearMap.proj (0 : Fin 1)).smulRight ((u - v) i)
    have hgf : g ≫ f = 0 := sv_hom_ext fun w j => by
      have hw : g w = w 0 • (u - v) := funext fun i => rfl
      change f (g w) j = 0
      rw [hw, map_smul, map_sub, sub_eq_zero.mpr huv, smul_zero]; rfl
    have hg0 : g = 0 := (cancel_mono f).mp (by rw [hgf, zero_comp])
    refine sub_eq_zero.mp (funext fun i => ?_)
    have := congrFun (congrArg (fun h : sv F 1 ⟶ X => h (fun _ => 1)) hg0) i
    simpa [g] using this
  · intro hinj
    exact ⟨fun g h e => sv_hom_ext fun v i =>
      congrFun (hinj (congrArg (fun k : _ ⟶ Y => k v) e)) i⟩

private lemma sv_epi_iff_surj {F : Type u} [Field F] {X Y : SVect F} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  constructor
  · intro _
    rw [← LinearMap.range_eq_top]
    by_contra hne
    let Q := (Fin Y.dim → F) ⧸ LinearMap.range f
    have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨q, hq⟩ := exists_ne (0 : Q)
    let bQ := Module.finBasis F Q
    obtain ⟨idx, hψ⟩ : ∃ idx, bQ.equivFun q idx ≠ 0 :=
      Function.ne_iff.mp fun h0 => hq (bQ.equivFun.injective (h0.trans (map_zero _).symm))
    let ψ : Q →ₗ[F] F := (LinearMap.proj idx).comp bQ.equivFun.toLinearMap
    let g : Y ⟶ sv F 1 := LinearMap.pi fun _ => ψ.comp (Submodule.mkQ (LinearMap.range f))
    have hfg : f ≫ g = 0 := sv_hom_ext fun v _ => by
      change ψ (Submodule.mkQ (LinearMap.range f) (f v)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self f v),
        map_zero]
    have hg0 : g = 0 := (cancel_epi f).mp (by rw [hfg, comp_zero])
    apply hψ
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congrFun (congrArg (fun h : Y ⟶ sv F 1 => h y) hg0) 0
  · intro hsurj
    exact ⟨fun g h e => sv_hom_ext fun w i => by
      obtain ⟨v, rfl⟩ := hsurj w
      exact congrFun (congrArg (fun k : X ⟶ _ => k v) e) i⟩

private noncomputable instance instAbelianSVect (F : Type u) [Field F] : Abelian (SVect F) := by
  have : HasZeroObject (SVect F) :=
    ⟨⟨sv F 0,
      fun X => ⟨⟨0⟩, fun f => sv_hom_ext fun v i => by
        have hv : v = 0 := funext fun j => Fin.elim0 j
        rw [hv, map_zero]; rfl⟩,
      fun X => ⟨⟨0⟩, fun f => sv_hom_ext fun _ i => Fin.elim0 i⟩⟩⟩
  have : HasBinaryBiproducts (SVect F) := HasBinaryBiproducts.mk fun X Y => by
    let e : Fin X.dim ⊕ Fin Y.dim ≃ Fin (X.dim + Y.dim) := finSumFinEquiv
    let bc : BinaryBicone X Y :=
      { pt := sv F (X.dim + Y.dim)
        fst := { toFun := fun v i => v (e (Sum.inl i))
                 map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        snd := { toFun := fun v j => v (e (Sum.inr j))
                 map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        inl := { toFun := fun v k => Sum.elim v (fun _ => 0) (e.symm k)
                 map_add' := fun u w => funext fun k => by
                   rcases h : e.symm k with i | j <;> simp [h]
                 map_smul' := fun r u => funext fun k => by
                   rcases h : e.symm k with i | j <;> simp [h] }
        inr := { toFun := fun v k => Sum.elim (fun _ => 0) v (e.symm k)
                 map_add' := fun u w => funext fun k => by
                   rcases h : e.symm k with i | j <;> simp [h]
                 map_smul' := fun r u => funext fun k => by
                   rcases h : e.symm k with i | j <;> simp [h] }
        inl_fst := sv_hom_ext fun v i => by
          change Sum.elim v _ (e.symm (e (Sum.inl i))) = v i; simp
        inl_snd := sv_hom_ext fun v j => by
          change Sum.elim v (fun _ => 0) (e.symm (e (Sum.inr j))) = 0; simp
        inr_fst := sv_hom_ext fun v i => by
          change Sum.elim (fun _ => 0) v (e.symm (e (Sum.inl i))) = 0; simp
        inr_snd := sv_hom_ext fun v j => by
          change Sum.elim _ v (e.symm (e (Sum.inr j))) = v j; simp }
    have htot : bc.fst ≫ bc.inl + bc.snd ≫ bc.inr = 𝟙 bc.pt := sv_hom_ext fun v k => by
      change Sum.elim (fun i => v (e (Sum.inl i))) (fun _ => 0) (e.symm k) +
        Sum.elim (fun _ => 0) (fun j => v (e (Sum.inr j))) (e.symm k) = v k
      rcases hk : e.symm k with i | j
      · simp [e.eq_symm_apply.mp hk.symm]
      · simp [e.eq_symm_apply.mp hk.symm]
    exact ⟨⟨bc, BinaryBicone.isBilimitOfKernelInl bc
      (Fork.IsLimit.mk _
        (fun s => s.ι ≫ bc.fst)
        (fun s => by
          have h0 : s.ι ≫ bc.snd = 0 := KernelFork.condition s
          change (s.ι ≫ bc.fst) ≫ bc.inl = s.ι
          calc (s.ι ≫ bc.fst) ≫ bc.inl
              = s.ι ≫ (bc.fst ≫ bc.inl + bc.snd ≫ bc.inr) := by
                rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h0, zero_comp,
                  add_zero]
            _ = s.ι := by rw [htot, Category.comp_id])
        (fun s m hm => by
          have hm' : m ≫ bc.inl = s.ι := hm
          exact (Category.comp_id m).symm.trans ((congrArg (m ≫
            ·) bc.inl_fst.symm).trans ((Category.assoc m bc.inl bc.fst).symm.trans (congrArg (· ≫
            bc.fst) hm')))))⟩⟩
  have : HasFiniteProducts (SVect F) := hasFiniteProducts_of_has_binary_and_terminal
  have : IsNormalMonoCategory (SVect F) := ⟨fun {X Y} f hf => by
    have hinj := (sv_mono_iff_inj f).mp hf
    let cf := svCokernelCofork f
    have hker : ∀ y : Fin Y.dim → F, cf.π y = 0 → ∃ x, f x = y := by
      intro y hy
      let Q := (Fin Y.dim → F) ⧸ LinearMap.range f
      let b := Module.finBasis F Q
      have h0 : b.equivFun (Submodule.mkQ (LinearMap.range f) y) = 0 := hy
      exact (Submodule.Quotient.mk_eq_zero _).mp (b.equivFun.injective (by simpa using h0))
    exact ⟨{
      Z := cf.pt
      g := cf.π
      w := cf.condition
      isLimit := by
        have hs0 : ∀ (s : Fork cf.π 0) (v : Fin s.pt.dim → F), cf.π (s.ι v) = 0 := fun s v =>
          congrArg (fun g : s.pt ⟶ cf.pt => g v) (KernelFork.condition s)
        exact Fork.IsLimit.mk _
          (fun s =>
            let pick (v : Fin s.pt.dim → F) := (hker (s.ι v) (hs0 s v)).choose
            have hpick : ∀ v, f (pick v) = s.ι v := fun v => (hker (s.ι v) (hs0 s v)).choose_spec
            { toFun := pick
              map_add' := fun u w => hinj (by rw [map_add, hpick, hpick, hpick, map_add])
              map_smul' := fun r u => hinj (by rw [map_smul, hpick, hpick, map_smul]; rfl) })
          (fun s => sv_hom_ext fun v i => congrFun (hker (s.ι v) (hs0 s v)).choose_spec i)
          (fun s m hm => sv_hom_ext fun v i => congrFun (hinj (by
            change f (m v) = f (hker (s.ι v) (hs0 s v)).choose
            rw [(hker (s.ι v) (hs0 s v)).choose_spec]
            exact congrArg (fun g : s.pt ⟶ Y => g v) hm)) i) }⟩⟩
  have : IsNormalEpiCategory (SVect F) := ⟨fun {X Y} f hf => by
    have hsurj := (sv_epi_iff_surj f).mp hf
    let kf := svKernelFork f
    have hrange : ∀ x : Fin X.dim → F, f x = 0 → ∃ k, kf.ι k = x := by
      intro x hx
      let b := Module.finBasis F (LinearMap.ker f)
      exact ⟨b.equivFun ⟨x, hx⟩, by
        change (LinearMap.ker f).subtype (b.equivFun.symm (b.equivFun ⟨x, hx⟩)) = x
        simp⟩
    exact ⟨{
      W := kf.pt
      g := kf.ι
      w := kf.condition
      isColimit := Cofork.IsColimit.mk _
        (fun s =>
          { toFun := fun y => s.π (hsurj y).choose
            map_add' := fun y1 y2 => by
              have hd : f ((hsurj (y1 + y2)).choose - ((hsurj y1).choose + (hsurj y2).choose)) =
                0 := by
                rw [map_sub, map_add, (hsurj _).choose_spec, (hsurj _).choose_spec,
                  (hsurj _).choose_spec, sub_self]
              obtain ⟨k, hk⟩ := hrange _ hd
              have hsk : s.π (kf.ι k) = 0 :=
                congrArg (fun g : kf.pt ⟶ s.pt => g k) (CokernelCofork.condition s)
              rw [hk, map_sub, map_add, sub_eq_zero] at hsk
              exact hsk
            map_smul' := fun r y => by
              have hd : f ((hsurj (r • y)).choose - r • (hsurj y).choose) = 0 := by
                rw [map_sub, map_smul, (hsurj _).choose_spec, (hsurj _).choose_spec, sub_self]
              obtain ⟨k, hk⟩ := hrange _ hd
              have hsk : s.π (kf.ι k) = 0 :=
                congrArg (fun g : kf.pt ⟶ s.pt => g k) (CokernelCofork.condition s)
              rw [hk, map_sub, map_smul, sub_eq_zero] at hsk
              exact hsk })
        (fun s => sv_hom_ext fun x i => by
          have hd : f ((hsurj (f x)).choose - x) = 0 := by
            rw [map_sub, (hsurj (f x)).choose_spec, sub_self]
          obtain ⟨k, hk⟩ := hrange _ hd
          have hsk : s.π (kf.ι k) = 0 :=
            congrArg (fun g : kf.pt ⟶ s.pt => g k) (CokernelCofork.condition s)
          rw [hk, map_sub, sub_eq_zero] at hsk
          exact congrFun hsk i)
        (fun s m hm => sv_hom_ext fun y i => by
          obtain ⟨x, rfl⟩ := hsurj y
          have h1 : m (f x) = s.π x := congrArg (fun g : X ⟶ s.pt => g x) hm
          have h2 : s.π (hsurj (f x)).choose = s.π x := by
            have hd : f ((hsurj (f x)).choose - x) = 0 := by
              rw [map_sub, (hsurj (f x)).choose_spec, sub_self]
            obtain ⟨k, hk⟩ := hrange _ hd
            have hsk : s.π (kf.ι k) = 0 :=
              congrArg (fun g : kf.pt ⟶ s.pt => g k) (CokernelCofork.condition s)
            rw [hk, map_sub, sub_eq_zero] at hsk; exact hsk
          exact congrFun (h1.trans h2.symm) i) }⟩⟩
  exact {}

/-! ### Section 2: Split cokernels in `SVect`, product categories, and diagonal functor -/

private noncomputable def svLift {F : Type u} [Field F] {A B C : SVect F}
    (p : A ⟶ B) (q : C ⟶ B) (h : ∀ v, ∃ a, p a = q v) : C ⟶ A where
  toFun v := ∑ j : Fin C.dim, v j • (h (Pi.single j 1)).choose
  map_add' u w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp [mul_smul, Finset.smul_sum]

private lemma svLift_comp {F : Type u} [Field F] {A B C : SVect F}
    (p : A ⟶ B) (q : C ⟶ B) (h : ∀ v, ∃ a, p a = q v) :
    svLift p q h ≫ p = q := by
  apply sv_hom_ext; intro v i
  have hv : v = ∑ j : Fin C.dim, v j • Pi.single j (1 : F) :=
    funext fun k => by simp [Pi.single_apply]
  change p (∑ j : Fin C.dim, v j • (h (Pi.single j 1)).choose) i = q v i
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, (h _).choose_spec]

private lemma sv_split_cokernel {F : Type u} [Field F] {X Y Z : SVect F}
    (f : X ⟶ Y) (π : Y ⟶ Z) (hw : f ≫ π = 0)
    (hc : IsColimit (CokernelCofork.ofπ π hw)) :
    ∃ (s : Z ⟶ Y) (t : Y ⟶ X), s ≫ π = 𝟙 Z ∧ t ≫ f = 𝟙 Y - π ≫ s := by
  have hsurj : Function.Surjective π := (sv_epi_iff_surj π).mp (epi_of_isColimit_cofork hc)
  let s := svLift π (𝟙 Z) (fun v => hsurj v)
  have hs : s ≫ π = 𝟙 Z := svLift_comp π (𝟙 Z) _
  have hmem : ∀ v, ∃ x, f x = (𝟙 Y - π ≫ s) v := by
    intro v
    have hπ0 : π ((𝟙 Y - π ≫ s) v) = 0 := by
      have h0 : (𝟙 Y - π ≫ s) ≫ π = 0 := by
        rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self]
      exact congrArg (fun g : Y ⟶ Z => g v) h0
    by_contra hnot
    let Q := (Fin Y.dim → F) ⧸ LinearMap.range f
    have hq : (Submodule.mkQ (LinearMap.range f) ((𝟙 Y - π ≫ s) v) : Q) ≠ 0 := fun h0 =>
      hnot ((Submodule.Quotient.mk_eq_zero _).mp h0)
    let bQ := Module.finBasis F Q
    let q0 : Q := Submodule.mkQ (LinearMap.range f) ((𝟙 Y - π ≫ s) v)
    obtain ⟨idx, hψ⟩ : ∃ idx, bQ.equivFun q0 idx ≠ 0 :=
      Function.ne_iff.mp fun h0 => hq (bQ.equivFun.injective (h0.trans (map_zero _).symm))
    let ψ : Q →ₗ[F] F := (LinearMap.proj idx).comp bQ.equivFun.toLinearMap
    let g : Y ⟶ sv F 1 := LinearMap.pi fun _ => ψ.comp (Submodule.mkQ (LinearMap.range f))
    have hfg : f ≫ g = 0 := sv_hom_ext fun x _ => by
      change ψ (Submodule.mkQ (LinearMap.range f) (f x)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self f x),
        map_zero]
    let d : Z ⟶ sv F 1 := hc.desc (CokernelCofork.ofπ g hfg)
    have hπd : π ≫ d = g := hc.fac (CokernelCofork.ofπ g hfg) WalkingParallelPair.one
    have hg0 : g ((𝟙 Y - π ≫ s) v) 0 = 0 := by
      rw [← hπd]; change d (π ((𝟙 Y - π ≫ s) v)) 0 = 0; rw [hπ0, map_zero]; rfl
    exact hψ hg0
  exact ⟨s, svLift f (𝟙 Y - π ≫ s) hmem, hs, svLift_comp f (𝟙 Y - π ≫ s) hmem⟩

private noncomputable def isColimitOfSplitCokernel {C : Type u} [SmallCategory C] [Preadditive C]
    {X Y Z : C} {f : X ⟶ Y} {π : Y ⟶ Z} (w : f ≫ π = 0)
    (s : Z ⟶ Y) (t : Y ⟶ X) (hs : s ≫ π = 𝟙 Z) (ht : t ≫ f = 𝟙 Y - π ≫ s) :
    IsColimit (CokernelCofork.ofπ π w) :=
  Cofork.IsColimit.mk _ (fun c => s ≫ c.π)
    (fun c => by
      have h1 : π ≫ s = 𝟙 Y - t ≫ f := by rw [ht, sub_sub_cancel]
      have hc0 : f ≫ c.π = 0 := CokernelCofork.condition c
      calc π ≫ s ≫ c.π = (π ≫ s) ≫ c.π := (Category.assoc π s c.π).symm
        _ = c.π := by
            rw [h1, Preadditive.sub_comp, Category.id_comp, Category.assoc, hc0, comp_zero,
              sub_zero])
    (fun c m hm => by
      have hm' : π ≫ m = c.π := hm
      calc m = (s ≫ π) ≫ m := by rw [hs, Category.id_comp]
        _ = s ≫ c.π := by rw [Category.assoc, hm'])

private lemma sv_preservesFiniteColimits {F : Type u} [Field F] {E : Type u}
    [SmallCategory E] [Preadditive E] [HasFiniteColimits E]
    (G : SVect F ⥤ E) [G.Additive] : PreservesFiniteColimits G := by
  have : HasZeroObject E := hasZeroObj_of_finColim
  have : ∀ {X Y : SVect F} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) G := fun f => by
    obtain ⟨s, t, hs, ht⟩ :=
      sv_split_cokernel f (cokernel.π f) (cokernel.condition f) (cokernelIsCokernel f)
    have hw : G.map f ≫ G.map (cokernel.π f) = 0 := by
      rw [← G.map_comp, cokernel.condition, G.map_zero]
    have hc := isColimitOfSplitCokernel hw (G.map s) (G.map t)
      (by rw [← G.map_comp, hs, G.map_id])
      (by rw [← G.map_comp, ht, G.map_sub, G.map_id, G.map_comp])
    exact preservesColimitOfCokernel G (cokernel.condition f) (cokernelIsCokernel f) hc
  exact Functor.preservesFiniteColimits_of_preservesCokernels G

private instance instPreadditiveProd {C : Type u} [SmallCategory C] [Preadditive C] :
    Preadditive (C × C) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g := Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
    (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

private instance instLinearProd (k : Type u) [Field k] {C : Type u} [SmallCategory C]
    [Preadditive C] [Linear k C] : Linear k (C × C) where
  homModule X Y := inferInstanceAs (Module k ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp _ _ _ r f g := Prod.ext (Linear.smul_comp _ _ _ r f.1 g.1)
    (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g := Prod.ext (Linear.comp_smul _ _ _ f.1 r g.1)
    (Linear.comp_smul _ _ _ f.2 r g.2)

private noncomputable instance instAbelianProd {C : Type u} [SmallCategory C] [Abelian C] :
    Abelian (C × C) := by
  have : HasZeroObject (C × C) :=
    ⟨⟨(0, 0),
      fun X => ⟨⟨0⟩, fun f => Prod.ext ((isZero_zero C).eq_of_src f.1 0)
        ((isZero_zero C).eq_of_src f.2 0)⟩,
      fun X => ⟨⟨0⟩, fun f => Prod.ext ((isZero_zero C).eq_of_tgt f.1 0)
        ((isZero_zero C).eq_of_tgt f.2 0)⟩⟩⟩
  have : HasKernels (C × C) := ⟨fun {X Y} f => HasLimit.mk
    { cone := KernelFork.ofι ((kernel.ι f.1, kernel.ι f.2) : (kernel f.1, kernel f.2) ⟶ X)
        (Prod.ext (kernel.condition f.1) (kernel.condition f.2))
      isLimit := Fork.IsLimit.mk _
        (fun s => (kernel.lift f.1 s.ι.1 (congrArg Prod.fst (KernelFork.condition s)),
                   kernel.lift f.2 s.ι.2 (congrArg Prod.snd (KernelFork.condition s))))
        (fun _ => Prod.ext (kernel.lift_ι _ _ _) (kernel.lift_ι _ _ _))
        (fun _ _ hm => Prod.ext
          (equalizer.hom_ext ((congrArg Prod.fst hm).trans (kernel.lift_ι _ _ _).symm))
          (equalizer.hom_ext ((congrArg Prod.snd hm).trans (kernel.lift_ι _ _ _).symm))) }⟩
  have : HasCokernels (C × C) := ⟨fun {X Y} f => HasColimit.mk
    { cocone := CokernelCofork.ofπ
        ((cokernel.π f.1, cokernel.π f.2) : Y ⟶ (cokernel f.1, cokernel f.2))
        (Prod.ext (cokernel.condition f.1) (cokernel.condition f.2))
      isColimit := Cofork.IsColimit.mk _
        (fun s => (cokernel.desc f.1 s.π.1 (congrArg Prod.fst (CokernelCofork.condition s)),
                   cokernel.desc f.2 s.π.2 (congrArg Prod.snd (CokernelCofork.condition s))))
        (fun _ => Prod.ext (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _))
        (fun _ _ hm => Prod.ext
          (coequalizer.hom_ext ((congrArg Prod.fst hm).trans (cokernel.π_desc _ _ _).symm))
          (coequalizer.hom_ext ((congrArg Prod.snd hm).trans (cokernel.π_desc _ _ _).symm))) }⟩
  have : ∀ X Y : C × C, HasLimit (pair X Y) := fun X Y => HasLimit.mk
    { cone := BinaryFan.mk ((prod.fst, prod.fst) : (X.1 ⨯ Y.1, X.2 ⨯ Y.2) ⟶ X) (prod.snd, prod.snd)
      isLimit := BinaryFan.IsLimit.mk _
        (fun f g => (prod.lift f.1 g.1, prod.lift f.2 g.2))
        (fun _ _ => Prod.ext (prod.lift_fst _ _) (prod.lift_fst _ _))
        (fun _ _ => Prod.ext (prod.lift_snd _ _) (prod.lift_snd _ _))
        (fun _ _ _ h1 h2 => Prod.ext
          (prod.hom_ext ((congrArg Prod.fst h1).trans (prod.lift_fst _ _).symm)
            ((congrArg Prod.fst h2).trans (prod.lift_snd _ _).symm))
          (prod.hom_ext ((congrArg Prod.snd h1).trans (prod.lift_fst _ _).symm)
            ((congrArg Prod.snd h2).trans (prod.lift_snd _ _).symm))) }
  have : HasBinaryProducts (C × C) := hasBinaryProducts_of_hasLimit_pair _
  have : HasFiniteProducts (C × C) := hasFiniteProducts_of_has_binary_and_terminal
  have : IsNormalMonoCategory (C × C) := ⟨fun {X Y} f _ => by
    have : Mono f.1 := ⟨fun {Z} g h e => congrArg Prod.fst ((cancel_mono f).mp
      (show ((g, (0 : Z ⟶ X.2)) : (Z, Z) ⟶ X) ≫ f = (h, 0) ≫ f from Prod.ext e rfl))⟩
    have : Mono f.2 := ⟨fun {Z} g h e => congrArg Prod.snd ((cancel_mono f).mp
      (show (((0 : Z ⟶ X.1), g) : (Z, Z) ⟶ X) ≫ f = (0, h) ≫ f from Prod.ext rfl e))⟩
    let n1 := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f.1)
    let n2 := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f.2)
    exact ⟨{
      Z := (cokernel f.1, cokernel f.2)
      g := (cokernel.π f.1, cokernel.π f.2)
      w := Prod.ext (cokernel.condition f.1) (cokernel.condition f.2)
      isLimit := Fork.IsLimit.mk _
        (fun s => (Fork.IsLimit.lift n1 s.ι.1
            ((congrArg Prod.fst (KernelFork.condition s)).trans comp_zero.symm),
          Fork.IsLimit.lift n2 s.ι.2
            ((congrArg Prod.snd (KernelFork.condition s)).trans comp_zero.symm)))
        (fun _ => Prod.ext (Fork.IsLimit.lift_ι n1) (Fork.IsLimit.lift_ι n2))
        (fun s m hm =>
          have hl1 : Fork.IsLimit.lift n1 s.ι.1
              ((congrArg Prod.fst (KernelFork.condition s)).trans comp_zero.symm) ≫ f.1 = s.ι.1 :=
            Fork.IsLimit.lift_ι n1
          have hl2 : Fork.IsLimit.lift n2 s.ι.2
              ((congrArg Prod.snd (KernelFork.condition s)).trans comp_zero.symm) ≫ f.2 = s.ι.2 :=
            Fork.IsLimit.lift_ι n2
          have hm1 : m.1 ≫ f.1 = s.ι.1 := congrArg Prod.fst hm
          have hm2 : m.2 ≫ f.2 = s.ι.2 := congrArg Prod.snd hm
          Prod.ext ((cancel_mono f.1).mp (hm1.trans hl1.symm))
            ((cancel_mono f.2).mp (hm2.trans hl2.symm))) }⟩⟩
  have : IsNormalEpiCategory (C × C) := ⟨fun {X Y} f _ => by
    have : Epi f.1 := ⟨fun {Z} g h e => congrArg Prod.fst ((cancel_epi f).mp
      (show f ≫ ((g, (0 : Y.2 ⟶ Z)) : Y ⟶ (Z, Z)) = f ≫ (h, 0) from Prod.ext e rfl))⟩
    have : Epi f.2 := ⟨fun {Z} g h e => congrArg Prod.snd ((cancel_epi f).mp
      (show f ≫ (((0 : Y.1 ⟶ Z), g) : Y ⟶ (Z, Z)) = f ≫ (0, h) from Prod.ext rfl e))⟩
    let n1 := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f.1)
    let n2 := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f.2)
    exact ⟨{
      W := (kernel f.1, kernel f.2)
      g := (kernel.ι f.1, kernel.ι f.2)
      w := Prod.ext (kernel.condition f.1) (kernel.condition f.2)
      isColimit := Cofork.IsColimit.mk _
        (fun s => (Cofork.IsColimit.desc n1 s.π.1
            ((congrArg Prod.fst (CokernelCofork.condition s)).trans zero_comp.symm),
          Cofork.IsColimit.desc n2 s.π.2
            ((congrArg Prod.snd (CokernelCofork.condition s)).trans zero_comp.symm)))
        (fun _ => Prod.ext (Cofork.IsColimit.π_desc n1) (Cofork.IsColimit.π_desc n2))
        (fun s m hm =>
          have hd1 : f.1 ≫ Cofork.IsColimit.desc n1 s.π.1
              ((congrArg Prod.fst (CokernelCofork.condition s)).trans zero_comp.symm) = s.π.1 :=
            Cofork.IsColimit.π_desc n1
          have hd2 : f.2 ≫ Cofork.IsColimit.desc n2 s.π.2
              ((congrArg Prod.snd (CokernelCofork.condition s)).trans zero_comp.symm) = s.π.2 :=
            Cofork.IsColimit.π_desc n2
          have hm1 : f.1 ≫ m.1 = s.π.1 := congrArg Prod.fst hm
          have hm2 : f.2 ≫ m.2 = s.π.2 := congrArg Prod.snd hm
          Prod.ext ((cancel_epi f.1).mp (hm1.trans hd1.symm))
            ((cancel_epi f.2).mp (hm2.trans hd2.symm))) }⟩⟩
  exact {}

private lemma svProd_preservesFiniteColimits {F : Type u} [Field F] {E : Type u}
    [SmallCategory E] [Preadditive E] [HasFiniteColimits E]
    (G : SVect F × SVect F ⥤ E) [G.Additive] : PreservesFiniteColimits G := by
  have : HasZeroObject E := hasZeroObj_of_finColim
  have : HasBinaryBiproducts (SVect F × SVect F) := HasBinaryBiproducts.of_hasBinaryProducts
  have : ∀ {X Y : SVect F × SVect F} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) G := fun {X Y} f => by
    let π : Y ⟶ (cokernel f.1, cokernel f.2) := (cokernel.π f.1, cokernel.π f.2)
    have hw0 : f ≫ π = 0 := Prod.ext (cokernel.condition f.1) (cokernel.condition f.2)
    obtain ⟨s1, t1, hs1, ht1⟩ :=
      sv_split_cokernel f.1 (cokernel.π f.1) (cokernel.condition f.1) (cokernelIsCokernel f.1)
    obtain ⟨s2, t2, hs2, ht2⟩ :=
      sv_split_cokernel f.2 (cokernel.π f.2) (cokernel.condition f.2) (cokernelIsCokernel f.2)
    let s : (cokernel f.1, cokernel f.2) ⟶ Y := (s1, s2)
    let t : Y ⟶ X := (t1, t2)
    have hs : s ≫ π = 𝟙 _ := Prod.ext hs1 hs2
    have ht : t ≫ f = 𝟙 Y - π ≫ s := Prod.ext ht1 ht2
    have hw : G.map f ≫ G.map π = 0 := by rw [← G.map_comp, hw0, G.map_zero]
    have hc := isColimitOfSplitCokernel hw (G.map s) (G.map t)
      (by rw [← G.map_comp, hs, G.map_id])
      (by rw [← G.map_comp, ht, G.map_sub, G.map_id, G.map_comp])
    exact preservesColimitOfCokernel G hw0 (isColimitOfSplitCokernel hw0 s t hs ht) hc
  exact Functor.preservesFiniteColimits_of_preservesCokernels G

private def diagFun (C : Type u) [SmallCategory C] : C ⥤ C × C where
  obj X := (X, X)
  map f := (f, f)

private instance instAdditiveDiag {C : Type u} [SmallCategory C] [Preadditive C] :
    (diagFun C).Additive where
  map_add := rfl

private instance instLinearDiag (k : Type u) [Field k] {C : Type u} [SmallCategory C]
    [Preadditive C] [Linear k C] : (diagFun C).Linear k where
  map_smul _ _ := rfl

private noncomputable instance instPreservesFiniteLimitsDiag {C : Type u} [SmallCategory C]
    [Abelian C] : PreservesFiniteLimits (diagFun C) := by
  have : ∀ {X Y : C} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) (diagFun C) :=
      fun {X Y} f =>
    preservesLimitOfKernel (diagFun C) (kernel.condition f) (kernelIsKernel f)
      (hw := Prod.ext (kernel.condition f) (kernel.condition f))
      (Fork.IsLimit.mk _
        (fun s => (kernel.lift f s.ι.1 (congrArg Prod.fst (KernelFork.condition s)),
                   kernel.lift f s.ι.2 (congrArg Prod.snd (KernelFork.condition s))))
        (fun _ => Prod.ext (kernel.lift_ι _ _ _) (kernel.lift_ι _ _ _))
        (fun _ _ hm => Prod.ext
          (equalizer.hom_ext ((congrArg Prod.fst hm).trans (kernel.lift_ι _ _ _).symm))
          (equalizer.hom_ext ((congrArg Prod.snd hm).trans (kernel.lift_ι _ _ _).symm))))
  exact Functor.preservesFiniteLimits_of_preservesKernels (diagFun C)

private noncomputable instance instPreservesFiniteColimitsDiag {C : Type u} [SmallCategory C]
    [Abelian C] : PreservesFiniteColimits (diagFun C) := by
  have : ∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) (diagFun C) :=
      fun {X Y} f =>
    preservesColimitOfCokernel (diagFun C) (cokernel.condition f) (cokernelIsCokernel f)
      (hw := Prod.ext (cokernel.condition f) (cokernel.condition f))
      (Cofork.IsColimit.mk _
        (fun s => (cokernel.desc f s.π.1 (congrArg Prod.fst (CokernelCofork.condition s)),
                   cokernel.desc f s.π.2 (congrArg Prod.snd (CokernelCofork.condition s))))
        (fun _ => Prod.ext (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _))
        (fun _ _ hm => Prod.ext
          (coequalizer.hom_ext ((congrArg Prod.fst hm).trans (cokernel.π_desc _ _ _).symm))
          (coequalizer.hom_ext ((congrArg Prod.snd hm).trans (cokernel.π_desc _ _ _).symm))))
  exact Functor.preservesFiniteColimits_of_preservesCokernels (diagFun C)

/-! ### Section 3: Scalar extension `H₁, H₂, H₀` and their `IsRexTensorProduct` proofs -/

private def svProj (F : Type u) [Field F] (X : SVect F) (i : Fin X.dim) : X ⟶ sv F 1 where
  toFun v _ := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def svIncl (F : Type u) [Field F] (X : SVect F) (i : Fin X.dim) :
    sv F 1 ⟶ X where
  toFun v := Pi.single i (v 0)
  map_add' u w := by simp [Pi.single_add]
  map_smul' r u := funext fun j => by simp [Pi.single_apply]

private lemma sv_sum_apply {F : Type u} [Field F] {X Y : SVect F} {ι : Type*}
    (s : Finset ι) (g : ι → (X ⟶ Y)) (v : Fin X.dim → F) (j : Fin Y.dim) :
    (∑ i ∈ s, g i) v j = ∑ i ∈ s, g i v j := by
  have h1 : ((∑ i ∈ s, g i : (Fin X.dim → F) →ₗ[F] (Fin Y.dim → F)) v) = ∑ i ∈ s, g i v :=
    LinearMap.sum_apply s g v
  exact (congrFun h1 j).trans (Finset.sum_apply j s fun i => g i v)

private lemma svIncl_svProj (F : Type u) [Field F] (X : SVect F) (i j : Fin X.dim) :
    svIncl F X i ≫ svProj F X j = if i = j then 𝟙 (sv F 1) else 0 := by
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]; exact sv_hom_ext fun v t => by
      fin_cases t; change (Pi.single i (v 0) : Fin X.dim → F) i = v 0; simp
  · rw [if_neg hij]; exact sv_hom_ext fun v t => by
      fin_cases t; change (Pi.single i (v 0) : Fin X.dim → F) j = 0
      simp [Ne.symm hij]

private lemma svProj_svIncl_sum (F : Type u) [Field F] (X : SVect F) :
    ∑ i : Fin X.dim, svProj F X i ≫ svIncl F X i = 𝟙 X :=
  sv_hom_ext fun v j => by
    rw [sv_sum_apply]
    change (∑ i : Fin X.dim, (Pi.single i (v i) : Fin X.dim → F) j) = v j
    simp [Pi.single_apply]

private lemma sv_comp_proj {F : Type u} [Field F] {X Y : SVect F} (f : X ⟶ Y) (j : Fin Y.dim) :
    f ≫ svProj F Y j = ∑ i : Fin X.dim, f (Pi.single i 1) j • svProj F X i := by
  apply sv_hom_ext; intro v t; fin_cases t
  have hv : v = ∑ i : Fin X.dim, v i • Pi.single i (1 : F) :=
    funext fun r => by simp [Pi.single_apply]
  change f v j = (∑ i : Fin X.dim, f (Pi.single i 1) j • svProj F X i) v 0
  rw [sv_sum_apply]
  change f v j = ∑ i : Fin X.dim, f (Pi.single i 1) j * v i
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma sv_incl_comp {F : Type u} [Field F] {X Y : SVect F} (f : X ⟶ Y) (i : Fin X.dim) :
    svIncl F X i ≫ f = ∑ j : Fin Y.dim, f (Pi.single i 1) j • svIncl F Y j := by
  apply sv_hom_ext; intro v t
  have hv : f (Pi.single i (v 0)) = v 0 • f (Pi.single i 1) := by
    rw [← map_smul]; congr 1; funext r; simp [Pi.single_apply]
  change f (Pi.single i (v 0)) t = (∑ j : Fin Y.dim, f (Pi.single i 1) j • svIncl F Y j) v t
  rw [sv_sum_apply, hv]
  change v 0 * f (Pi.single i 1) t =
    ∑ j : Fin Y.dim, f (Pi.single i 1) j * (Pi.single j (v 0) : Fin Y.dim → F) t
  simp [Pi.single_apply, mul_comm]

private noncomputable def svTensor (k K : Type u) [Field k] [Field K] [Algebra k K] :
    SVect k × SVect K ⥤ SVect K where
  obj p := sv K (p.1.dim * p.2.dim)
  map {p q} fg :=
    { toFun := fun v idx =>
        let ij := finProdFinEquiv.symm idx
        ∑ i : Fin p.1.dim, algebraMap k K (fg.1 (Pi.single i 1) ij.1) *
          fg.2 (fun j => v (finProdFinEquiv (i, j))) ij.2
      map_add' := fun u w => funext fun idx => by
        have ha : ∀ i : Fin p.1.dim, (fun j : Fin p.2.dim => (u + w) (finProdFinEquiv (i, j))) =
            (fun j => u (finProdFinEquiv (i, j))) + (fun j => w (finProdFinEquiv (i, j))) :=
          fun _ => rfl
        simp only [Pi.add_apply]
        simp_rw [← Pi.add_apply u w, ha, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u => funext fun idx => by
        have hs : ∀ i : Fin p.1.dim, (fun j : Fin p.2.dim => (r • u) (finProdFinEquiv (i, j))) =
            r • (fun j => u (finProdFinEquiv (i, j))) := fun _ => rfl
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [← smul_eq_mul r (u _), ← Pi.smul_apply r u, hs, map_smul, Pi.smul_apply,
          smul_eq_mul]
        ring }
  map_id p := sv_hom_ext fun v idx => by
    change ∑ i : Fin p.1.dim, algebraMap k K ((Pi.single i (1 : k) : Fin p.1.dim → k)
        (finProdFinEquiv.symm idx).1) * v (finProdFinEquiv (i, (finProdFinEquiv.symm idx).2)) =
      v idx
    rcases h : finProdFinEquiv.symm idx with ⟨i', j'⟩
    rw [Finset.sum_eq_single i']
    · simp [finProdFinEquiv.eq_symm_apply.mp h.symm]
    · intro i _ hne; simp [hne]
    · intro h'; exact (h' (Finset.mem_univ i')).elim
  map_comp {p q r} fg fg' := sv_hom_ext fun v idx => by
    rcases h : finProdFinEquiv.symm idx with ⟨i'', j''⟩
    have hf : ∀ i : Fin p.1.dim, fg'.1 (fg.1 (Pi.single i 1)) i'' =
        ∑ i' : Fin q.1.dim, fg.1 (Pi.single i 1) i' * fg'.1 (Pi.single i' 1) i'' := fun i => by
      have hw : fg.1 (Pi.single i 1) =
          ∑ i' : Fin q.1.dim, fg.1 (Pi.single i 1) i' • Pi.single i' (1 : k) :=
        funext fun t => by simp [Pi.single_apply]
      conv_lhs => rw [hw]
      simp [map_sum, map_smul]
    have hg : ∀ i' : Fin q.1.dim,
        fg'.2 (fun j => ∑ i : Fin p.1.dim, algebraMap k K (fg.1 (Pi.single i 1) i') *
          fg.2 (fun j0 => v (finProdFinEquiv (i, j0))) j) j'' =
        ∑ i : Fin p.1.dim, algebraMap k K (fg.1 (Pi.single i 1) i') *
          fg'.2 (fg.2 (fun j0 => v (finProdFinEquiv (i, j0)))) j'' := fun i' => by
      have hfn : (fun j : Fin q.2.dim => ∑ i : Fin p.1.dim,
          algebraMap k K (fg.1 (Pi.single i 1) i') *
            fg.2 (fun j0 => v (finProdFinEquiv (i, j0))) j) =
          ∑ i : Fin p.1.dim, algebraMap k K (fg.1 (Pi.single i 1) i') •
            fg.2 (fun j0 => v (finProdFinEquiv (i, j0))) :=
        funext fun j => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfn, map_sum]
      simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hmid : (∑ i : Fin p.1.dim, algebraMap k K (fg'.1 (fg.1 (Pi.single i 1)) i'') *
          fg'.2 (fg.2 (fun j => v (finProdFinEquiv (i, j)))) j'') =
        ∑ i' : Fin q.1.dim, algebraMap k K (fg'.1 (Pi.single i' 1) i'') *
          fg'.2 (fun j => ∑ i : Fin p.1.dim, algebraMap k K (fg.1 (Pi.single i 1) i') *
            fg.2 (fun j0 => v (finProdFinEquiv (i, j0))) j) j'' := by
      simp only [hf, hg, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hL : (∑ i : Fin p.1.dim, algebraMap k K ((fg ≫ fg').1 (Pi.single i 1)
          (finProdFinEquiv.symm idx).1) *
        (fg ≫ fg').2 (fun j => v (finProdFinEquiv (i, j))) (finProdFinEquiv.symm idx).2) =
        ∑ i : Fin p.1.dim, algebraMap k K (fg'.1 (fg.1 (Pi.single i 1)) i'') *
          fg'.2 (fg.2 (fun j => v (finProdFinEquiv (i, j)))) j'' := by
      rw [h]; rfl
    have hR : (∑ i' : Fin q.1.dim, algebraMap k K (fg'.1 (Pi.single i' 1)
          (finProdFinEquiv.symm idx).1) *
        fg'.2 (fun j => ∑ i : Fin p.1.dim, algebraMap k K (fg.1 (Pi.single i 1)
            (finProdFinEquiv.symm (finProdFinEquiv (i', j))).1) *
          fg.2 (fun j0 => v (finProdFinEquiv (i, j0)))
            (finProdFinEquiv.symm (finProdFinEquiv (i', j))).2)
          (finProdFinEquiv.symm idx).2) =
        ∑ i' : Fin q.1.dim, algebraMap k K (fg'.1 (Pi.single i' 1) i'') *
          fg'.2 (fun j => ∑ i : Fin p.1.dim, algebraMap k K (fg.1 (Pi.single i 1) i') *
            fg.2 (fun j0 => v (finProdFinEquiv (i, j0))) j) j'' := by
      simp only [Equiv.symm_apply_apply, h]
    exact hL.trans (hmid.trans hR.symm)

private lemma isRexBilinear_svTensor (k K : Type u) [Field k] [Field K] [Algebra k K] :
    IsRexBilinear k (svTensor k K) := by
  constructor
  · intro c
    have ha : (Prod.sectR c (SVect K) ⋙ svTensor k K).Additive :=
      { map_add := fun {_ _ g1 g2} => sv_hom_ext fun v idx => by
          let ij := finProdFinEquiv.symm idx
          change ∑ i : Fin c.dim, algebraMap k K ((Pi.single i (1 : k) : Fin c.dim → k) ij.1) *
              (g1 (fun j => v (finProdFinEquiv (i, j))) ij.2 +
               g2 (fun j => v (finProdFinEquiv (i, j))) ij.2) =
            (∑ i : Fin c.dim, algebraMap k K ((Pi.single i (1 : k) : Fin c.dim → k) ij.1) *
              g1 (fun j => v (finProdFinEquiv (i, j))) ij.2) +
            (∑ i : Fin c.dim, algebraMap k K ((Pi.single i (1 : k) : Fin c.dim → k) ij.1) *
              g2 (fun j => v (finProdFinEquiv (i, j))) ij.2)
          simp only [mul_add, Finset.sum_add_distrib] }
    have hl : (Prod.sectR c (SVect K) ⋙ svTensor k K).Linear k :=
      { map_smul := fun {_ _} g r => sv_hom_ext fun v idx => by
          let ij := finProdFinEquiv.symm idx
          change ∑ i : Fin c.dim, algebraMap k K ((Pi.single i (1 : k) : Fin c.dim → k) ij.1) *
              (algebraMap k K r * g (fun j => v (finProdFinEquiv (i, j))) ij.2) =
            algebraMap k K r * ∑ i : Fin c.dim,
              algebraMap k K ((Pi.single i (1 : k) : Fin c.dim → k) ij.1) *
                g (fun j => v (finProdFinEquiv (i, j))) ij.2
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
    exact ⟨ha, hl, sv_preservesFiniteColimits _⟩
  · intro d
    have ha : (Prod.sectL (SVect k) d ⋙ svTensor k K).Additive :=
      { map_add := fun {X _ f1 f2} => sv_hom_ext fun v idx => by
          let ij := finProdFinEquiv.symm idx
          change ∑ i : Fin X.dim, algebraMap k K (f1 (Pi.single i 1) ij.1 +
              f2 (Pi.single i 1) ij.1) * v (finProdFinEquiv (i, ij.2)) =
            (∑ i : Fin X.dim, algebraMap k K (f1 (Pi.single i 1) ij.1) *
              v (finProdFinEquiv (i, ij.2))) +
            (∑ i : Fin X.dim, algebraMap k K (f2 (Pi.single i 1) ij.1) *
              v (finProdFinEquiv (i, ij.2)))
          simp only [map_add, add_mul, Finset.sum_add_distrib] }
    have hl : (Prod.sectL (SVect k) d ⋙ svTensor k K).Linear k :=
      { map_smul := fun {X _} f r => sv_hom_ext fun v idx => by
          let ij := finProdFinEquiv.symm idx
          change ∑ i : Fin X.dim, algebraMap k K (r * f (Pi.single i 1) ij.1) *
              v (finProdFinEquiv (i, ij.2)) =
            algebraMap k K r * ∑ i : Fin X.dim,
              algebraMap k K (f (Pi.single i 1) ij.1) * v (finProdFinEquiv (i, ij.2))
          simp only [map_mul, mul_assoc, Finset.mul_sum] }
    exact ⟨ha, hl, sv_preservesFiniteColimits _⟩

private lemma rb_fst_sum {k : Type u} [Field k] {C D E : Type u}
    [SmallCategory C] [Preadditive C] [Linear k C]
    [SmallCategory D] [Preadditive D] [Linear k D]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : C × D ⥤ E} (hF : IsRexBilinear k F) {c c' : C} (d : D)
    {ι : Type*} (s : Finset ι) (f : ι → (c ⟶ c')) :
    F.map ((∑ i ∈ s, f i, 𝟙 d) : (c, d) ⟶ (c', d)) =
      ∑ i ∈ s, F.map ((f i, 𝟙 d) : (c, d) ⟶ (c', d)) := by
  obtain ⟨ha, _, _⟩ := hF.2 d; have := ha
  exact map_sum (Prod.sectL C d ⋙ F).mapAddHom f s

private lemma rb_fst_smul {k : Type u} [Field k] {C D E : Type u}
    [SmallCategory C] [Preadditive C] [Linear k C]
    [SmallCategory D] [Preadditive D] [Linear k D]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : C × D ⥤ E} (hF : IsRexBilinear k F) {c c' : C} (d : D) (r : k) (f : c ⟶ c') :
    F.map ((r • f, 𝟙 d) : (c, d) ⟶ (c', d)) = r • F.map ((f, 𝟙 d) : (c, d) ⟶ (c', d)) := by
  obtain ⟨ha, hl, _⟩ := hF.2 d; have := ha; have := hl
  exact (Prod.sectL C d ⋙ F).map_smul r f

private lemma rb_fst_zero {k : Type u} [Field k] {C D E : Type u}
    [SmallCategory C] [Preadditive C] [Linear k C]
    [SmallCategory D] [Preadditive D] [Linear k D]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : C × D ⥤ E} (hF : IsRexBilinear k F) (c c' : C) (d : D) :
    F.map (((0 : c ⟶ c'), 𝟙 d) : (c, d) ⟶ (c', d)) = 0 := by
  obtain ⟨ha, _, _⟩ := hF.2 d; have := ha
  exact (Prod.sectL C d ⋙ F).map_zero c c'

private lemma rb_snd_sum {k : Type u} [Field k] {C D E : Type u}
    [SmallCategory C] [Preadditive C] [Linear k C]
    [SmallCategory D] [Preadditive D] [Linear k D]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : C × D ⥤ E} (hF : IsRexBilinear k F) (c : C) {d d' : D}
    {ι : Type*} (s : Finset ι) (g : ι → (d ⟶ d')) :
    F.map ((𝟙 c, ∑ i ∈ s, g i) : (c, d) ⟶ (c, d')) =
      ∑ i ∈ s, F.map ((𝟙 c, g i) : (c, d) ⟶ (c, d')) := by
  obtain ⟨ha, _, _⟩ := hF.1 c; have := ha
  exact map_sum (Prod.sectR c D ⋙ F).mapAddHom g s

private lemma rb_snd_smul {k : Type u} [Field k] {C D E : Type u}
    [SmallCategory C] [Preadditive C] [Linear k C]
    [SmallCategory D] [Preadditive D] [Linear k D]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : C × D ⥤ E} (hF : IsRexBilinear k F) (c : C) {d d' : D} (r : k) (g : d ⟶ d') :
    F.map ((𝟙 c, r • g) : (c, d) ⟶ (c, d')) = r • F.map ((𝟙 c, g) : (c, d) ⟶ (c, d')) := by
  obtain ⟨ha, hl, _⟩ := hF.1 c; have := ha; have := hl
  exact (Prod.sectR c D ⋙ F).map_smul r g

private lemma rb_snd_zero {k : Type u} [Field k] {C D E : Type u}
    [SmallCategory C] [Preadditive C] [Linear k C]
    [SmallCategory D] [Preadditive D] [Linear k D]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : C × D ⥤ E} (hF : IsRexBilinear k F) (c : C) (d d' : D) :
    F.map ((𝟙 c, (0 : d ⟶ d')) : (c, d) ⟶ (c, d')) = 0 := by
  obtain ⟨ha, _, _⟩ := hF.1 c; have := ha
  exact (Prod.sectR c D ⋙ F).map_zero d d'

private noncomputable def oneMulObjIso (k K : Type u) [Field k] [Field K] [Algebra k K]
    (U : SVect K) : (svTensor k K).obj (sv k 1, U) ≅ U where
  hom := { toFun := fun v j => v (finProdFinEquiv ((0 : Fin 1), j))
           map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  inv := { toFun := fun v idx => v (finProdFinEquiv.symm idx).2
           map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  hom_inv_id := sv_hom_ext fun v idx => by
    let idx' : Fin (1 * U.dim) := idx
    rcases h : finProdFinEquiv.symm idx' with ⟨i, j⟩
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    change v (finProdFinEquiv ((0 : Fin 1), (finProdFinEquiv.symm idx').2)) = v idx'
    rw [h, ← hi, finProdFinEquiv.eq_symm_apply.mp h.symm]
  inv_hom_id := sv_hom_ext fun v j => by
    change v (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 1), j))).2 = v j; simp

private noncomputable def oneMulIso (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Prod.sectR (sv k 1) (SVect K) ⋙ svTensor k K ≅ 𝟭 (SVect K) :=
  NatIso.ofComponents (oneMulObjIso k K)
    (fun {U V} g => sv_hom_ext fun v j => by
      let z0 : Fin 1 := 0
      change (∑ i : Fin 1, algebraMap k K ((Pi.single i (1 : k) : Fin 1 → k)
          (finProdFinEquiv.symm (finProdFinEquiv (z0, j))).1) *
          g (fun j0 => v (finProdFinEquiv (i, j0)))
            (finProdFinEquiv.symm (finProdFinEquiv (z0, j))).2) =
        g (fun j0 => v (finProdFinEquiv (z0, j0))) j
      simp [z0])

private noncomputable def krProj (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : SVect k) (U : SVect K) (i : Fin X.dim) : (svTensor k K).obj (X, U) ⟶ U :=
  (svTensor k K).map ((svProj k X i, 𝟙 U) : (X, U) ⟶ (sv k 1, U)) ≫ (oneMulObjIso k K U).hom

private noncomputable def krIncl (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : SVect k) (U : SVect K) (i : Fin X.dim) : U ⟶ (svTensor k K).obj (X, U) :=
  (oneMulObjIso k K U).inv ≫ (svTensor k K).map ((svIncl k X i, 𝟙 U) : (sv k 1, U) ⟶ (X, U))

private lemma krIncl_krProj (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : SVect k) (U : SVect K) (i j : Fin X.dim) :
    krIncl k K X U i ≫ krProj k K X U j = if i = j then 𝟙 U else 0 := by
  have hmid : (svTensor k K).map ((svIncl k X i, 𝟙 U) : (sv k 1, U) ⟶ (X, U)) ≫
      (svTensor k K).map ((svProj k X j, 𝟙 U) : (X, U) ⟶ (sv k 1, U)) =
      (svTensor k K).map ((if i = j then 𝟙 (sv k 1) else 0, 𝟙 U) : (sv k 1, U) ⟶ (sv k 1, U)) := by
    rw [← (svTensor k K).map_comp]
    exact congrArg (svTensor k K).map (Prod.ext (svIncl_svProj k X i j) (Category.id_comp (𝟙 U)))
  dsimp only [krIncl, krProj]
  rw [Category.assoc, ← Category.assoc ((svTensor k K).map _), hmid]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]
    have hid : (svTensor k K).map ((𝟙 (sv k 1), 𝟙 U) : (sv k 1, U) ⟶ (sv k 1, U)) = 𝟙 _ :=
      (svTensor k K).map_id (sv k 1, U)
    rw [hid, Category.id_comp]; exact (oneMulObjIso k K U).inv_hom_id
  · rw [if_neg hij, if_neg hij, rb_fst_zero (isRexBilinear_svTensor k K), zero_comp, comp_zero]

private lemma krProj_krIncl_sum (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : SVect k) (U : SVect K) :
    ∑ i : Fin X.dim, krProj k K X U i ≫ krIncl k K X U i = 𝟙 ((svTensor k K).obj (X, U)) := by
  have ht : ∀ i : Fin X.dim, krProj k K X U i ≫ krIncl k K X U i =
      (svTensor k K).map ((svProj k X i ≫ svIncl k X i, 𝟙 U) : (X, U) ⟶ (X, U)) := fun i => by
    dsimp only [krProj, krIncl]
    rw [Category.assoc, ← Category.assoc (oneMulObjIso k K U).hom,
      (oneMulObjIso k K U).hom_inv_id, Category.id_comp, ← (svTensor k K).map_comp]
    exact congrArg (svTensor k K).map (Prod.ext rfl (Category.id_comp (𝟙 U)).symm)
  simp_rw [ht, ← rb_fst_sum (isRexBilinear_svTensor k K), svProj_svIncl_sum]
  exact (svTensor k K).map_id (X, U)

private lemma krProj_nat (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X X' : SVect k} {U U' : SVect K} (f : X ⟶ X') (g : U ⟶ U') (i' : Fin X'.dim) :
    (svTensor k K).map ((f, g) : (X, U) ⟶ (X', U')) ≫ krProj k K X' U' i' =
      ∑ i : Fin X.dim, f (Pi.single i 1) i' • (krProj k K X U i ≫ g) := by
  have hT := isRexBilinear_svTensor k K
  have hnat : (svTensor k K).map ((𝟙 (sv k 1), g) : (sv k 1, U) ⟶ (sv k 1, U')) ≫
      (oneMulObjIso k K U').hom = (oneMulObjIso k K U).hom ≫ g :=
    (oneMulIso k K).hom.naturality g
  let m1 : (X, U) ⟶ (X', U') := (f, g)
  let m2 : (X', U') ⟶ (sv k 1, U') := (svProj k X' i', 𝟙 U')
  let m3 : (X, U) ⟶ (sv k 1, U) := (∑ i : Fin X.dim, f (Pi.single i 1) i' • svProj k X i, 𝟙 U)
  let m4 : (sv k 1, U) ⟶ (sv k 1, U') := (𝟙 (sv k 1), g)
  have hc : m1 ≫ m2 = m3 ≫ m4 := Prod.ext
    ((sv_comp_proj f i').trans (Category.comp_id _).symm)
    ((Category.comp_id g).trans (Category.id_comp g).symm)
  have h1 : (svTensor k K).map m1 ≫ (svTensor k K).map m2 =
      (svTensor k K).map m3 ≫ (svTensor k K).map m4 := by
    rw [← (svTensor k K).map_comp, ← (svTensor k K).map_comp, hc]
  dsimp only [krProj]
  rw [← Category.assoc, h1, Category.assoc, hnat, rb_fst_sum hT, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rb_fst_smul hT, Linear.smul_comp, Category.assoc]

private lemma prodHom_ext {C D : Type u} [SmallCategory C] [SmallCategory D]
    {p q : C × D} {f g : p ⟶ q} (h1 : f.1 = g.1) (h2 : f.2 = g.2) : f = g :=
  Prod.ext h1 h2

private lemma isRexTensor_svTensor (k K : Type u) [Field k] [Field K] [Algebra k K] :
    IsRexTensorProduct k (svTensor k K) := by
  let hH := isRexBilinear_svTensor k K
  refine ⟨hH, fun E _ _ _ _ => ?_⟩
  let e1 := oneMulIso k K
  let invF : ObjectProperty.FullSubcategory
      (IsRexBilinear k (C := SVect k) (D := SVect K) (E := E)) ⥤
      ObjectProperty.FullSubcategory (IsRexLinear k (C := SVect K) (D := E)) :=
    { obj := fun F => ⟨Prod.sectR (sv k 1) (SVect K) ⋙ F.obj, F.property.1 (sv k 1)⟩
      map := fun η => ObjectProperty.homMk (Functor.whiskerLeft _ η.hom) }
  obtain ⟨unitI⟩ : Nonempty (𝟭 _ ≅ rexPrecomp k hH E ⋙ invF) := ⟨
    NatIso.ofComponents
      (fun G => ObjectProperty.isoMk _ (Functor.isoWhiskerRight e1.symm G.obj))
      (fun η => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
        (η.hom.naturality (e1.inv.app U)).symm)))
  ⟩
  obtain ⟨counitI⟩ : Nonempty (invF ⋙ rexPrecomp k hH E ≅ 𝟭 _) := ⟨
    NatIso.ofComponents
      (fun F => ObjectProperty.isoMk _ (NatIso.ofComponents
        (fun p =>
          { hom := ∑ i : Fin p.1.dim,
              F.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1, p.2)) ≫
                F.obj.map ((svIncl k p.1 i, 𝟙 p.2) : (sv k 1, p.2) ⟶ p)
            inv := ∑ j : Fin p.1.dim,
              F.obj.map ((svProj k p.1 j, 𝟙 p.2) : p ⟶ (sv k 1, p.2)) ≫
                F.obj.map ((𝟙 (sv k 1), krIncl k K p.1 p.2 j) : (sv k 1, p.2) ⟶ (sv k 1, _))
            hom_inv_id := by
              have hmid : ∀ i j : Fin p.1.dim,
                  F.obj.map ((svIncl k p.1 i, 𝟙 p.2) : (sv k 1, p.2) ⟶ p) ≫
                    F.obj.map ((svProj k p.1 j, 𝟙 p.2) : p ⟶ (sv k 1, p.2)) =
                  if i = j then 𝟙 _ else 0 := fun i j => by
                rw [← F.obj.map_comp]
                by_cases hij : i = j
                · subst hij; rw [if_pos rfl]
                  exact (congrArg F.obj.map (Prod.ext
                    ((svIncl_svProj k p.1 i i).trans (if_pos rfl)) (Category.id_comp _))).trans
                    (F.obj.map_id (sv k 1, p.2))
                · rw [if_neg hij]
                  exact (congrArg F.obj.map (Prod.ext
                    ((svIncl_svProj k p.1 i j).trans (if_neg hij)) (Category.id_comp _))).trans
                    (rb_fst_zero F.property (sv k 1) (sv k 1) p.2)
              have h4 : ∀ i j : Fin p.1.dim,
                  (F.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1, p.2)) ≫
                    F.obj.map ((svIncl k p.1 i, 𝟙 p.2) : (sv k 1, p.2) ⟶ p)) ≫
                  (F.obj.map ((svProj k p.1 j, 𝟙 p.2) : p ⟶ (sv k 1, p.2)) ≫
                    F.obj.map ((𝟙 (sv k 1), krIncl k K p.1 p.2 j) : (sv k 1, p.2) ⟶ (sv k 1, _))) =
                  if i = j then F.obj.map ((𝟙 (sv k 1),
                    krProj k K p.1 p.2 i ≫ krIncl k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1, _))
                  else 0 := fun i j => by
                let a := F.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1,
                  p.2))
                let b := F.obj.map ((svIncl k p.1 i, 𝟙 p.2) : (sv k 1, p.2) ⟶ p)
                let c := F.obj.map ((svProj k p.1 j, 𝟙 p.2) : p ⟶ (sv k 1, p.2))
                let d := F.obj.map ((𝟙 (sv k 1), krIncl k K p.1 p.2 j) : (sv k 1, p.2) ⟶ (sv k 1,
                  _))
                change (a ≫ b) ≫ (c ≫ d) = _
                rw [Category.assoc a b, ← Category.assoc b c d, show b ≫ c = _ from hmid i j]
                by_cases hij : i = j
                · subst hij; rw [if_pos rfl, if_pos rfl, Category.id_comp]
                  exact (F.obj.map_comp _ _).symm.trans
                    (congrArg F.obj.map (prodHom_ext (Category.id_comp _) rfl))
                · rw [if_neg hij, if_neg hij, zero_comp, comp_zero]
              rw [Preadditive.sum_comp]
              trans ∑ i : Fin p.1.dim, F.obj.map ((𝟙 (sv k 1),
                krProj k K p.1 p.2 i ≫ krIncl k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1, _))
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [Preadditive.comp_sum, Finset.sum_eq_single i]
                · exact (h4 i i).trans (if_pos rfl)
                · intro j _ hji; exact (h4 i j).trans (if_neg (Ne.symm hji))
                · intro h; exact (h (Finset.mem_univ i)).elim
              · exact (rb_snd_sum F.property (sv k 1) Finset.univ
                  (fun i => krProj k K p.1 p.2 i ≫ krIncl k K p.1 p.2 i)).symm.trans
                  ((congrArg (fun u => F.obj.map ((𝟙 (sv k 1), u) : (sv k 1, _) ⟶ (sv k 1, _)))
                    (krProj_krIncl_sum k K p.1 p.2)).trans (F.obj.map_id _))
            inv_hom_id := by
              have hmid : ∀ j i : Fin p.1.dim,
                  F.obj.map ((𝟙 (sv k 1), krIncl k K p.1 p.2 j) : (sv k 1, p.2) ⟶ (sv k 1, _)) ≫
                    F.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1, p.2)) =
                  if j = i then 𝟙 _ else 0 := fun j i => by
                rw [← F.obj.map_comp]
                by_cases hji : j = i
                · subst hji; rw [if_pos rfl]
                  exact (congrArg F.obj.map (Prod.ext (Category.id_comp _)
                    ((krIncl_krProj k K p.1 p.2 j j).trans (if_pos rfl)))).trans
                    (F.obj.map_id (sv k 1, p.2))
                · rw [if_neg hji]
                  exact (congrArg F.obj.map (Prod.ext (Category.id_comp _)
                    ((krIncl_krProj k K p.1 p.2 j i).trans (if_neg hji)))).trans
                    (rb_snd_zero F.property (sv k 1) p.2 p.2)
              have h4 : ∀ j i : Fin p.1.dim,
                  (F.obj.map ((svProj k p.1 j, 𝟙 p.2) : p ⟶ (sv k 1, p.2)) ≫
                    F.obj.map ((𝟙 (sv k 1), krIncl k K p.1 p.2 j) : (sv k 1, p.2) ⟶ (sv k 1, _))) ≫
                  (F.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1, p.2)) ≫
                    F.obj.map ((svIncl k p.1 i, 𝟙 p.2) : (sv k 1, p.2) ⟶ p)) =
                  if j = i then F.obj.map ((svProj k p.1 j ≫ svIncl k p.1 j, 𝟙 p.2) : p ⟶ p)
                  else 0 := fun j i => by
                let a := F.obj.map ((svProj k p.1 j, 𝟙 p.2) : p ⟶ (sv k 1, p.2))
                let b := F.obj.map ((𝟙 (sv k 1), krIncl k K p.1 p.2 j) : (sv k 1, p.2) ⟶ (sv k 1,
                  _))
                let c := F.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1,
                  p.2))
                let d := F.obj.map ((svIncl k p.1 i, 𝟙 p.2) : (sv k 1, p.2) ⟶ p)
                change (a ≫ b) ≫ (c ≫ d) = _
                rw [Category.assoc a b, ← Category.assoc b c d, show b ≫ c = _ from hmid j i]
                by_cases hji : j = i
                · subst hji; rw [if_pos rfl, if_pos rfl, Category.id_comp]
                  exact (F.obj.map_comp _ _).symm.trans
                    (congrArg F.obj.map (Prod.ext rfl (Category.id_comp _)))
                · rw [if_neg hji, if_neg hji, zero_comp, comp_zero]
              rw [Preadditive.sum_comp]
              trans ∑ j : Fin p.1.dim,
                F.obj.map ((svProj k p.1 j ≫ svIncl k p.1 j, 𝟙 p.2) : p ⟶ p)
              · refine Finset.sum_congr rfl fun j _ => ?_
                rw [Preadditive.comp_sum, Finset.sum_eq_single j]
                · exact (h4 j j).trans (if_pos rfl)
                · intro i _ hij; exact (h4 j i).trans (if_neg (Ne.symm hij))
                · intro h; exact (h (Finset.mem_univ j)).elim
              · rw [← rb_fst_sum F.property, svProj_svIncl_sum]; exact F.obj.map_id _ })
        (fun {p q} fg => by
          change F.obj.map ((𝟙 (sv k 1), (svTensor k K).map fg) : (sv k 1, _) ⟶ (sv k 1, _)) ≫
              (∑ i' : Fin q.1.dim,
                F.obj.map ((𝟙 (sv k 1), krProj k K q.1 q.2 i') : (sv k 1, _) ⟶ (sv k 1, q.2)) ≫
                  F.obj.map ((svIncl k q.1 i', 𝟙 q.2) : (sv k 1, q.2) ⟶ q)) =
            (∑ i : Fin p.1.dim,
              F.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1, p.2)) ≫
                F.obj.map ((svIncl k p.1 i, 𝟙 p.2) : (sv k 1, p.2) ⟶ p)) ≫ F.obj.map fg
          rw [Preadditive.comp_sum, Preadditive.sum_comp]
          trans ∑ i' : Fin q.1.dim, ∑ i : Fin p.1.dim, fg.1 (Pi.single i 1) i' •
            (F.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1, p.2)) ≫
              F.obj.map ((svIncl k q.1 i', fg.2) : (sv k 1, p.2) ⟶ q))
          · refine Finset.sum_congr rfl fun i' _ => ?_
            have hcc : F.obj.map ((𝟙 (sv k 1), (svTensor k K).map fg) : (sv k 1, _) ⟶ (sv k 1, _)) ≫
                F.obj.map ((𝟙 (sv k 1), krProj k K q.1 q.2 i') : (sv k 1, _) ⟶ (sv k 1, q.2)) =
                F.obj.map ((𝟙 (sv k 1), (svTensor k K).map ((fg.1, fg.2) : (p.1, p.2) ⟶ (q.1,
                  q.2)) ≫
                  krProj k K q.1 q.2 i') : (sv k 1, _) ⟶ (sv k 1, q.2)) :=
              (F.obj.map_comp _ _).symm.trans (congrArg F.obj.map (prodHom_ext (Category.id_comp _)
                rfl))
            rw [← Category.assoc, hcc, krProj_nat k K fg.1 fg.2 i', rb_snd_sum F.property,
              Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [rb_snd_smul F.property, Linear.smul_comp]; congr 1
            have hs1 : F.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i ≫ fg.2) :
                (sv k 1, _) ⟶ (sv k 1, q.2)) =
                F.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1, p.2)) ≫
                  F.obj.map ((𝟙 (sv k 1), fg.2) : (sv k 1, p.2) ⟶ (sv k 1, q.2)) := by
              let u1 : (sv k 1, (svTensor k K).obj (p.1, p.2)) ⟶ (sv k 1, p.2) :=
                (𝟙 (sv k 1), krProj k K p.1 p.2 i)
              let u2 : (sv k 1, p.2) ⟶ (sv k 1, q.2) := (𝟙 (sv k 1), fg.2)
              exact (congrArg F.obj.map (prodHom_ext (Category.id_comp _).symm rfl)).trans
                (F.obj.map_comp u1 u2)
            have hs2 : F.obj.map ((𝟙 (sv k 1), fg.2) : (sv k 1, p.2) ⟶ (sv k 1, q.2)) ≫
                F.obj.map ((svIncl k q.1 i', 𝟙 q.2) : (sv k 1, q.2) ⟶ q) =
                F.obj.map ((svIncl k q.1 i', fg.2) : (sv k 1, p.2) ⟶ q) :=
              (F.obj.map_comp _ _).symm.trans
                (congrArg F.obj.map (prodHom_ext (Category.id_comp _) (Category.comp_id _)))
            rw [hs1, Category.assoc, hs2]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Category.assoc, ← F.obj.map_comp,
              show ((svIncl k p.1 i, 𝟙 p.2) : (sv k 1, p.2) ⟶ p) ≫ fg =
                ((∑ i' : Fin q.1.dim, fg.1 (Pi.single i 1) i' • svIncl k q.1 i', 𝟙 p.2) :
                  (sv k 1, p.2) ⟶ (q.1, p.2)) ≫ (𝟙 q.1, fg.2) from
                Prod.ext (by simp [sv_incl_comp]) (by simp),
              F.obj.map_comp, rb_fst_sum F.property, Preadditive.sum_comp, Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun i' _ => ?_
            have hs2 : F.obj.map ((svIncl k q.1 i', 𝟙 p.2) : (sv k 1, p.2) ⟶ (q.1, p.2)) ≫
                F.obj.map ((𝟙 q.1, fg.2) : (q.1, p.2) ⟶ q) =
                F.obj.map ((svIncl k q.1 i', fg.2) : (sv k 1, p.2) ⟶ q) :=
              (F.obj.map_comp _ _).symm.trans
                (congrArg F.obj.map (prodHom_ext (Category.comp_id _) (Category.id_comp _)))
            rw [rb_fst_smul F.property, Linear.smul_comp, Linear.comp_smul]
            exact congrArg (fun u => fg.1 (Pi.single i 1) i' •
              (F.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) :
                (sv k 1, _) ⟶ (sv k 1, p.2)) ≫ u)) hs2.symm)))
      (fun {F1 F2} η => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p => by
        change η.hom.app (sv k 1, _) ≫
            (∑ i : Fin p.1.dim,
              F2.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1, p.2)) ≫
                F2.obj.map ((svIncl k p.1 i, 𝟙 p.2) : (sv k 1, p.2) ⟶ p)) =
          (∑ i : Fin p.1.dim,
            F1.obj.map ((𝟙 (sv k 1), krProj k K p.1 p.2 i) : (sv k 1, _) ⟶ (sv k 1, p.2)) ≫
              F1.obj.map ((svIncl k p.1 i, 𝟙 p.2) : (sv k 1, p.2) ⟶ p)) ≫ η.hom.app p
        rw [Preadditive.comp_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Category.assoc, ← η.hom.naturality, Category.assoc, ← η.hom.naturality,
          Category.assoc])))
  ⟩
  exact isEquiv_of_isos (rexPrecomp k hH E) invF unitI counitI

/-! ### Section 3b: `svProdTensor` (`H₀`) and `IsRexTensorProduct k H₀` -/

private noncomputable def svProdTensor (k K : Type u) [Field k] [Field K] [Algebra k K] :
    (SVect k × SVect k) × SVect K ⥤ SVect K × SVect K where
  obj p := ((svTensor k K).obj (p.1.1, p.2), (svTensor k K).obj (p.1.2, p.2))
  map {p q} fg :=
    ((svTensor k K).map ((fg.1.1, fg.2) : (p.1.1, p.2) ⟶ (q.1.1, q.2)),
     (svTensor k K).map ((fg.1.2, fg.2) : (p.1.2, p.2) ⟶ (q.1.2, q.2)))
  map_id p := by
    apply Prod.ext
    · exact (svTensor k K).map_id (p.1.1, p.2)
    · exact (svTensor k K).map_id (p.1.2, p.2)
  map_comp {p q r} fg fg' := by
    apply Prod.ext
    · exact (svTensor k K).map_comp ((fg.1.1, fg.2) : (p.1.1, p.2) ⟶ (q.1.1, q.2))
        ((fg'.1.1, fg'.2) : (q.1.1, q.2) ⟶ (r.1.1, r.2))
    · exact (svTensor k K).map_comp ((fg.1.2, fg.2) : (p.1.2, p.2) ⟶ (q.1.2, q.2))
        ((fg'.1.2, fg'.2) : (q.1.2, q.2) ⟶ (r.1.2, r.2))

private lemma isRexBilinear_svProdTensor (k K : Type u) [Field k] [Field K] [Algebra k K] :
    IsRexBilinear k (svProdTensor k K) := by
  have h1 := isRexBilinear_svTensor k K
  refine ⟨fun c => ?_, fun d => ?_⟩
  · obtain ⟨ha1, hl1, _⟩ := h1.1 c.1; obtain ⟨ha2, hl2, _⟩ := h1.1 c.2
    have := ha1; have := hl1; have := ha2; have := hl2
    have ha : (Prod.sectR c (SVect K) ⋙ svProdTensor k K).Additive :=
      { map_add := Prod.ext (Prod.sectR c.1 (SVect K) ⋙ svTensor k K).map_add
          (Prod.sectR c.2 (SVect K) ⋙ svTensor k K).map_add }
    have hl : (Prod.sectR c (SVect K) ⋙ svProdTensor k K).Linear k :=
      { map_smul := fun {_ _} g r => Prod.ext
          ((Prod.sectR c.1 (SVect K) ⋙ svTensor k K).map_smul r g)
          ((Prod.sectR c.2 (SVect K) ⋙ svTensor k K).map_smul r g) }
    exact ⟨ha, hl, sv_preservesFiniteColimits _⟩
  · obtain ⟨ha0, hl0, _⟩ := h1.2 d; have := ha0; have := hl0
    have ha : (Prod.sectL (SVect k × SVect k) d ⋙ svProdTensor k K).Additive :=
      { map_add := Prod.ext (Prod.sectL (SVect k) d ⋙ svTensor k K).map_add
          (Prod.sectL (SVect k) d ⋙ svTensor k K).map_add }
    have hl : (Prod.sectL (SVect k × SVect k) d ⋙ svProdTensor k K).Linear k :=
      { map_smul := fun {_ _} f r => Prod.ext
          ((Prod.sectL (SVect k) d ⋙ svTensor k K).map_smul r f.1)
          ((Prod.sectL (SVect k) d ⋙ svTensor k K).map_smul r f.2) }
    exact ⟨ha, hl, svProd_preservesFiniteColimits _⟩

private noncomputable def prodMkG (k K : Type u) [Field k] [Field K] [Algebra k K]
    {E : Type u} [SmallCategory E] [Preadditive E] [Linear k E] [HasBinaryBiproducts E]
    (F : (SVect k × SVect k) × SVect K ⥤ E) : SVect K × SVect K ⥤ E :=
  let c1 : SVect k × SVect k := (sv k 1, sv k 0)
  let c2 : SVect k × SVect k := (sv k 0, sv k 1)
  { obj := fun u => F.obj (c1, u.1) ⊞ F.obj (c2, u.2)
    map := fun {u v} g => biprod.map (F.map ((𝟙 c1, g.1) : (c1, u.1) ⟶ (c1, v.1)))
      (F.map ((𝟙 c2, g.2) : (c2, u.2) ⟶ (c2, v.2)))
    map_id := fun u => by
      have h1 : F.map ((𝟙 c1, 𝟙 u.1) : (c1, u.1) ⟶ (c1, u.1)) = 𝟙 _ := F.map_id _
      have h2 : F.map ((𝟙 c2, 𝟙 u.2) : (c2, u.2) ⟶ (c2, u.2)) = 𝟙 _ := F.map_id _
      rw [show (𝟙 u : u ⟶ u).1 = 𝟙 u.1 from rfl, show (𝟙 u : u ⟶ u).2 = 𝟙 u.2 from rfl, h1, h2]
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
    map_comp := fun {u v w} g g' => by
      have h1 : F.map ((𝟙 c1, g.1 ≫ g'.1) : (c1, u.1) ⟶ (c1, w.1)) =
          F.map ((𝟙 c1, g.1) : (c1, u.1) ⟶ (c1, v.1)) ≫
            F.map ((𝟙 c1, g'.1) : (c1, v.1) ⟶ (c1, w.1)) := by
        rw [← F.map_comp]; exact congrArg F.map (Prod.ext (Category.id_comp _).symm rfl)
      have h2 : F.map ((𝟙 c2, g.2 ≫ g'.2) : (c2, u.2) ⟶ (c2, w.2)) =
          F.map ((𝟙 c2, g.2) : (c2, u.2) ⟶ (c2, v.2)) ≫
            F.map ((𝟙 c2, g'.2) : (c2, v.2) ⟶ (c2, w.2)) := by
        rw [← F.map_comp]; exact congrArg F.map (Prod.ext (Category.id_comp _).symm rfl)
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [h1, h2] }

private lemma prodMkG_rex (k K : Type u) [Field k] [Field K] [Algebra k K]
    {E : Type u} [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasBinaryBiproducts E] {F : (SVect k × SVect k) × SVect K ⥤ E} (hF : IsRexBilinear k F) :
    IsRexLinear k (prodMkG k K F) := by
  let c1 : SVect k × SVect k := (sv k 1, sv k 0)
  let c2 : SVect k × SVect k := (sv k 0, sv k 1)
  have ha : (prodMkG k K F).Additive :=
    { map_add := fun {u v g g'} => by
        obtain ⟨ha1, _, _⟩ := hF.1 c1; obtain ⟨ha2, _, _⟩ := hF.1 c2
        have := ha1; have := ha2
        have eL : F.map ((𝟙 c1, g.1 + g'.1) : (c1, u.1) ⟶ (c1, v.1)) =
            F.map ((𝟙 c1, g.1) : (c1, u.1) ⟶ (c1, v.1)) +
              F.map ((𝟙 c1, g'.1) : (c1, u.1) ⟶ (c1, v.1)) :=
          (Prod.sectR c1 (SVect K) ⋙ F).map_add
        have eR : F.map ((𝟙 c2, g.2 + g'.2) : (c2, u.2) ⟶ (c2, v.2)) =
            F.map ((𝟙 c2, g.2) : (c2, u.2) ⟶ (c2, v.2)) +
              F.map ((𝟙 c2, g'.2) : (c2, u.2) ⟶ (c2, v.2)) :=
          (Prod.sectR c2 (SVect K) ⋙ F).map_add
        change biprod.map (F.map ((𝟙 c1, g.1 + g'.1) : (c1, u.1) ⟶ (c1, v.1)))
            (F.map ((𝟙 c2, g.2 + g'.2) : (c2, u.2) ⟶ (c2, v.2))) =
          biprod.map (F.map (𝟙 c1, g.1)) (F.map (𝟙 c2, g.2)) +
            biprod.map (F.map (𝟙 c1, g'.1)) (F.map (𝟙 c2, g'.2))
        rw [eL, eR]
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp }
  have hl : (prodMkG k K F).Linear k :=
    { map_smul := fun {u v} g r => by
        change biprod.map (F.map ((𝟙 c1, r • g.1) : (c1, u.1) ⟶ (c1, v.1)))
            (F.map ((𝟙 c2, r • g.2) : (c2, u.2) ⟶ (c2, v.2))) =
          r • biprod.map (F.map (𝟙 c1, g.1)) (F.map (𝟙 c2, g.2))
        rw [rb_snd_smul hF c1 r g.1, rb_snd_smul hF c2 r g.2]
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp }
  exact ⟨ha, hl, svProd_preservesFiniteColimits (prodMkG k K F)⟩

private noncomputable def prodInvFun (k K : Type u) [Field k] [Field K] [Algebra k K]
    (E : Type u) [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasBinaryBiproducts E] :
    ObjectProperty.FullSubcategory
      (IsRexBilinear k (C := SVect k × SVect k) (D := SVect K) (E := E)) ⥤
    ObjectProperty.FullSubcategory (IsRexLinear k (C := SVect K × SVect K) (D := E)) where
  obj F := ⟨prodMkG k K F.obj, prodMkG_rex k K F.property⟩
  map η := ObjectProperty.homMk
    { app := fun u => biprod.map (η.hom.app ((sv k 1, sv k 0), u.1))
        (η.hom.app ((sv k 0, sv k 1), u.2))
      naturality := fun {u v} g => by
        have h1 := η.hom.naturality ((𝟙 (sv k 1, sv k 0), g.1) : (_, u.1) ⟶ (_, v.1))
        have h2 := η.hom.naturality ((𝟙 (sv k 0, sv k 1), g.2) : (_, u.2) ⟶ (_, v.2))
        dsimp only [prodMkG]
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp only [Category.assoc, biprod.map_fst, biprod.inl_map_assoc, biprod.inl_fst_assoc,
              h1]
          · simp
        · apply biprod.hom_ext
          · simp
          · simp only [Category.assoc, biprod.map_snd, biprod.inr_map_assoc, biprod.inr_snd_assoc,
              h2] }
  map_id F := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun u => by
    change biprod.map (𝟙 (F.obj.obj ((sv k 1, sv k 0), u.1)))
      (𝟙 (F.obj.obj ((sv k 0, sv k 1), u.2))) = 𝟙 _
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp))
  map_comp η θ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun u => by
    change biprod.map (η.hom.app (_, u.1) ≫ θ.hom.app (_, u.1))
        (η.hom.app (_, u.2) ≫ θ.hom.app (_, u.2)) =
      biprod.map (η.hom.app (_, u.1)) (η.hom.app (_, u.2)) ≫
        biprod.map (θ.hom.app (_, u.1)) (θ.hom.app (_, u.2))
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp))

private noncomputable def prodUnitIso (k K : Type u) [Field k] [Field K] [Algebra k K]
    (E : Type u) [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasBinaryBiproducts E] :
    𝟭 _ ≅ rexPrecomp k (isRexBilinear_svProdTensor k K) E ⋙ prodInvFun k K E := by
  have hz0 : ∀ n : ℕ, IsZero (sv K (0 * n)) := fun n =>
    (IsZero.iff_id_eq_zero _).mpr (sv_hom_ext fun _ idx => Fin.elim0 (finProdFinEquiv.symm idx).1)
  refine NatIso.ofComponents (fun G => ObjectProperty.isoMk _ (NatIso.ofComponents (fun u => ?_)
    (fun {u v} g => ?_))) (fun {G1 G2} η => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun u =>
      ?_)))
  · let v1 : SVect K × SVect K := (sv K (1 * u.1.dim), sv K (0 * u.1.dim))
    let v2 : SVect K × SVect K := (sv K (0 * u.2.dim), sv K (1 * u.2.dim))
    let q1 : u ⟶ v1 := ((oneMulObjIso k K u.1).inv, 0)
    let q2 : u ⟶ v2 := (0, (oneMulObjIso k K u.2).inv)
    let r1 : v1 ⟶ u := ((oneMulObjIso k K u.1).hom, 0)
    let r2 : v2 ⟶ u := (0, (oneMulObjIso k K u.2).hom)
    exact
      { hom := (biprod.lift (G.obj.map q1) (G.obj.map q2) :
          G.obj.obj u ⟶ G.obj.obj v1 ⊞ G.obj.obj v2)
        inv := (biprod.desc (G.obj.map r1) (G.obj.map r2) :
          G.obj.obj v1 ⊞ G.obj.obj v2 ⟶ G.obj.obj u)
        hom_inv_id := by
          obtain ⟨haG, _, _⟩ := G.property; have := haG
          have hqr : q1 ≫ r1 + q2 ≫ r2 = 𝟙 u := Prod.ext
            (show (oneMulObjIso k K u.1).inv ≫ (oneMulObjIso k K u.1).hom + 0 ≫ 0 = 𝟙 u.1 by simp)
            (show 0 ≫ 0 + (oneMulObjIso k K u.2).inv ≫ (oneMulObjIso k K u.2).hom = 𝟙 u.2 by simp)
          change biprod.lift (G.obj.map q1) (G.obj.map q2) ≫
            biprod.desc (G.obj.map r1) (G.obj.map r2) = 𝟙 (G.obj.obj u)
          rw [biprod.lift_desc, ← G.obj.map_comp, ← G.obj.map_comp, ← G.obj.map_add, hqr,
            G.obj.map_id]
        inv_hom_id := by
          obtain ⟨haG, _, _⟩ := G.property; have := haG
          have h11 : r1 ≫ q1 = 𝟙 v1 := Prod.ext (oneMulObjIso k K u.1).hom_inv_id
            ((hz0 u.1.dim).eq_of_src _ _)
          have h12 : r1 ≫ q2 = 0 := Prod.ext comp_zero zero_comp
          have h21 : r2 ≫ q1 = 0 := Prod.ext zero_comp comp_zero
          have h22 : r2 ≫ q2 = 𝟙 v2 := Prod.ext ((hz0 u.2.dim).eq_of_src _ _)
            (oneMulObjIso k K u.2).hom_inv_id
          change biprod.desc (G.obj.map r1) (G.obj.map r2) ≫
            biprod.lift (G.obj.map q1) (G.obj.map q2) = 𝟙 (G.obj.obj v1 ⊞ G.obj.obj v2)
          apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
            simp [← G.obj.map_comp, h11, h12, h21, h22] }
  · let q1u : u ⟶ (sv K (1 * u.1.dim), sv K (0 * u.1.dim)) := ((oneMulObjIso k K u.1).inv, 0)
    let q2u : u ⟶ (sv K (0 * u.2.dim), sv K (1 * u.2.dim)) := (0, (oneMulObjIso k K u.2).inv)
    let q1v : v ⟶ (sv K (1 * v.1.dim), sv K (0 * v.1.dim)) := ((oneMulObjIso k K v.1).inv, 0)
    let q2v : v ⟶ (sv K (0 * v.2.dim), sv K (1 * v.2.dim)) := (0, (oneMulObjIso k K v.2).inv)
    let m1 : (sv K (1 * u.1.dim), sv K (0 * u.1.dim)) ⟶
        (sv K (1 * v.1.dim), sv K (0 * v.1.dim)) :=
      ((svTensor k K).map ((𝟙 (sv k 1), g.1) : (sv k 1, u.1) ⟶ (sv k 1, v.1)),
       (svTensor k K).map ((𝟙 (sv k 0), g.1) : (sv k 0, u.1) ⟶ (sv k 0, v.1)))
    let m2 : (sv K (0 * u.2.dim), sv K (1 * u.2.dim)) ⟶
        (sv K (0 * v.2.dim), sv K (1 * v.2.dim)) :=
      ((svTensor k K).map ((𝟙 (sv k 0), g.2) : (sv k 0, u.2) ⟶ (sv k 0, v.2)),
       (svTensor k K).map ((𝟙 (sv k 1), g.2) : (sv k 1, u.2) ⟶ (sv k 1, v.2)))
    change G.obj.map g ≫ biprod.lift (G.obj.map q1v) (G.obj.map q2v) =
      biprod.lift (G.obj.map q1u) (G.obj.map q2u) ≫ biprod.map (G.obj.map m1) (G.obj.map m2)
    have hn1 : g.1 ≫ (oneMulObjIso k K v.1).inv = (oneMulObjIso k K u.1).inv ≫ m1.1 :=
      (oneMulIso k K).inv.naturality g.1
    have hn2 : g.2 ≫ (oneMulObjIso k K v.2).inv = (oneMulObjIso k K u.2).inv ≫ m2.2 :=
      (oneMulIso k K).inv.naturality g.2
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc,
        ← G.obj.map_comp, ← G.obj.map_comp]
      exact congrArg G.obj.map (Prod.ext hn1 ((hz0 v.1.dim).eq_of_tgt _ _))
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
        ← G.obj.map_comp, ← G.obj.map_comp]
      exact congrArg G.obj.map (Prod.ext ((hz0 v.2.dim).eq_of_tgt _ _) hn2)
  · let q1 : u ⟶ (sv K (1 * u.1.dim), sv K (0 * u.1.dim)) := ((oneMulObjIso k K u.1).inv, 0)
    let q2 : u ⟶ (sv K (0 * u.2.dim), sv K (1 * u.2.dim)) := (0, (oneMulObjIso k K u.2).inv)
    let v1 : SVect K × SVect K := (sv K (1 * u.1.dim), sv K (0 * u.1.dim))
    let v2 : SVect K × SVect K := (sv K (0 * u.2.dim), sv K (1 * u.2.dim))
    change η.hom.app u ≫ biprod.lift (G2.obj.map q1) (G2.obj.map q2) =
      biprod.lift (G1.obj.map q1) (G1.obj.map q2) ≫ biprod.map (η.hom.app v1) (η.hom.app v2)
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc,
        η.hom.naturality q1]
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
        η.hom.naturality q2]

private noncomputable def prodCounitObjIso (k K : Type u) [Field k] [Field K] [Algebra k K]
    {E : Type u} [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasBinaryBiproducts E] {F : (SVect k × SVect k) × SVect K ⥤ E} (hF : IsRexBilinear k F)
    (p : (SVect k × SVect k) × SVect K) :
    F.obj ((sv k 1, sv k 0), (svTensor k K).obj (p.1.1, p.2)) ⊞
      F.obj ((sv k 0, sv k 1), (svTensor k K).obj (p.1.2, p.2)) ≅ F.obj p := by
  let c1 : SVect k × SVect k := (sv k 1, sv k 0)
  let c2 : SVect k × SVect k := (sv k 0, sv k 1)
  let pL (i : Fin p.1.1.dim) : p.1 ⟶ c1 := (svProj k p.1.1 i, 0)
  let iL (i : Fin p.1.1.dim) : c1 ⟶ p.1 := (svIncl k p.1.1 i, 0)
  let pR (j : Fin p.1.2.dim) : p.1 ⟶ c2 := (0, svProj k p.1.2 j)
  let iR (j : Fin p.1.2.dim) : c2 ⟶ p.1 := (0, svIncl k p.1.2 j)
  have h00 : 𝟙 (sv k 0) = 0 := sv_hom_ext fun _ t => Fin.elim0 t
  let aL (i : Fin p.1.1.dim) := F.map ((𝟙 c1, krProj k K p.1.1 p.2 i) : (c1, _) ⟶ (c1, p.2))
  let bL (i : Fin p.1.1.dim) := F.map ((iL i, 𝟙 p.2) : (c1, p.2) ⟶ p)
  let cL (i : Fin p.1.1.dim) := F.map ((pL i, 𝟙 p.2) : p ⟶ (c1, p.2))
  let dL (i : Fin p.1.1.dim) := F.map ((𝟙 c1, krIncl k K p.1.1 p.2 i) : (c1, p.2) ⟶ (c1, _))
  let aR (j : Fin p.1.2.dim) := F.map ((𝟙 c2, krProj k K p.1.2 p.2 j) : (c2, _) ⟶ (c2, p.2))
  let bR (j : Fin p.1.2.dim) := F.map ((iR j, 𝟙 p.2) : (c2, p.2) ⟶ p)
  let cR (j : Fin p.1.2.dim) := F.map ((pR j, 𝟙 p.2) : p ⟶ (c2, p.2))
  let dR (j : Fin p.1.2.dim) := F.map ((𝟙 c2, krIncl k K p.1.2 p.2 j) : (c2, p.2) ⟶ (c2, _))
  refine
    { hom := biprod.desc (∑ i, aL i ≫ bL i) (∑ j, aR j ≫ bR j)
      inv := biprod.lift (∑ i, cL i ≫ dL i) (∑ j, cR j ≫ dR j)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · have hLL : (∑ i, aL i ≫ bL i) ≫ (∑ i, cL i ≫ dL i) = 𝟙 _ := by
      rw [Preadditive.sum_comp]
      trans ∑ i : Fin p.1.1.dim,
        F.map ((𝟙 c1, krProj k K p.1.1 p.2 i ≫ krIncl k K p.1.1 p.2 i) : (c1, _) ⟶ (c1, _))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Preadditive.comp_sum, Finset.sum_eq_single i]
        · have hm : bL i ≫ cL i = 𝟙 _ := (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext
            (Prod.ext ((svIncl_svProj k p.1.1 i i).trans (if_pos rfl)) (comp_zero.trans h00.symm))
            (Category.id_comp _))).trans (F.map_id _))
          rw [Category.assoc, ← Category.assoc (bL i), hm, Category.id_comp]
          exact (F.map_comp _ _).symm.trans (congrArg F.map (Prod.ext (Category.id_comp _) rfl))
        · intro i' _ hne
          have hm : bL i ≫ cL i' = 0 := (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext
            (Prod.ext ((svIncl_svProj k p.1.1 i i').trans (if_neg (Ne.symm hne))) comp_zero)
            (Category.id_comp _))).trans (rb_fst_zero hF c1 c1 p.2))
          rw [Category.assoc, ← Category.assoc (bL i), hm, zero_comp, comp_zero]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · rw [← rb_snd_sum hF, krProj_krIncl_sum]; exact F.map_id _
    have hLR : (∑ i, aL i ≫ bL i) ≫ (∑ j, cR j ≫ dR j) = 0 := by
      rw [Preadditive.sum_comp]; refine Finset.sum_eq_zero fun i _ => ?_
      rw [Preadditive.comp_sum]; refine Finset.sum_eq_zero fun j _ => ?_
      have hm : bL i ≫ cR j = 0 := (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext
        (Prod.ext comp_zero zero_comp) (Category.id_comp _))).trans (rb_fst_zero hF c1 c2 p.2))
      rw [Category.assoc, ← Category.assoc (bL i), hm, zero_comp, comp_zero]
    have hRL : (∑ j, aR j ≫ bR j) ≫ (∑ i, cL i ≫ dL i) = 0 := by
      rw [Preadditive.sum_comp]; refine Finset.sum_eq_zero fun j _ => ?_
      rw [Preadditive.comp_sum]; refine Finset.sum_eq_zero fun i _ => ?_
      have hm : bR j ≫ cL i = 0 := (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext
        (Prod.ext zero_comp comp_zero) (Category.id_comp _))).trans (rb_fst_zero hF c2 c1 p.2))
      rw [Category.assoc, ← Category.assoc (bR j), hm, zero_comp, comp_zero]
    have hRR : (∑ j, aR j ≫ bR j) ≫ (∑ j, cR j ≫ dR j) = 𝟙 _ := by
      rw [Preadditive.sum_comp]
      trans ∑ j : Fin p.1.2.dim,
        F.map ((𝟙 c2, krProj k K p.1.2 p.2 j ≫ krIncl k K p.1.2 p.2 j) : (c2, _) ⟶ (c2, _))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Preadditive.comp_sum, Finset.sum_eq_single j]
        · have hm : bR j ≫ cR j = 𝟙 _ := (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext
            (Prod.ext (comp_zero.trans h00.symm) ((svIncl_svProj k p.1.2 j j).trans (if_pos rfl)))
            (Category.id_comp _))).trans (F.map_id _))
          rw [Category.assoc, ← Category.assoc (bR j), hm, Category.id_comp]
          exact (F.map_comp _ _).symm.trans (congrArg F.map (Prod.ext (Category.id_comp _) rfl))
        · intro j' _ hne
          have hm : bR j ≫ cR j' = 0 := (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext
            (Prod.ext comp_zero ((svIncl_svProj k p.1.2 j j').trans (if_neg (Ne.symm hne))))
            (Category.id_comp _))).trans (rb_fst_zero hF c2 c2 p.2))
          rw [Category.assoc, ← Category.assoc (bR j), hm, zero_comp, comp_zero]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · rw [← rb_snd_sum hF, krProj_krIncl_sum]; exact F.map_id _
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, hLL, Category.comp_id,
          biprod.inl_fst]
      · simp only [Category.assoc, biprod.lift_snd, biprod.inl_desc_assoc, Category.id_comp,
          biprod.inl_snd, hLR]
    · apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst, biprod.inr_desc_assoc, Category.id_comp,
          biprod.inr_fst, hRL]
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, hRR, Category.comp_id,
          biprod.inr_snd]
  · rw [biprod.lift_desc]
    have h1 : (∑ i, cL i ≫ dL i) ≫ (∑ i, aL i ≫ bL i) =
        ∑ i : Fin p.1.1.dim, F.map ((pL i ≫ iL i, 𝟙 p.2) : p ⟶ p) := by
      rw [Preadditive.sum_comp]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · have hm : dL i ≫ aL i = 𝟙 _ := (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext
          (Category.id_comp _) ((krIncl_krProj k K p.1.1 p.2 i i).trans (if_pos rfl)))).trans
          (F.map_id _))
        rw [Category.assoc, ← Category.assoc (dL i), hm, Category.id_comp]
        exact (F.map_comp _ _).symm.trans (congrArg F.map (Prod.ext rfl (Category.id_comp _)))
      · intro i' _ hne
        have hm : dL i ≫ aL i' = 0 := (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext
          (Category.id_comp _) ((krIncl_krProj k K p.1.1 p.2 i i').trans (if_neg (Ne.symm
            hne))))).trans
          (rb_snd_zero hF c1 p.2 p.2))
        rw [Category.assoc, ← Category.assoc (dL i), hm, zero_comp, comp_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have h2 : (∑ j, cR j ≫ dR j) ≫ (∑ j, aR j ≫ bR j) =
        ∑ j : Fin p.1.2.dim, F.map ((pR j ≫ iR j, 𝟙 p.2) : p ⟶ p) := by
      rw [Preadditive.sum_comp]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · have hm : dR j ≫ aR j = 𝟙 _ := (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext
          (Category.id_comp _) ((krIncl_krProj k K p.1.2 p.2 j j).trans (if_pos rfl)))).trans
          (F.map_id _))
        rw [Category.assoc, ← Category.assoc (dR j), hm, Category.id_comp]
        exact (F.map_comp _ _).symm.trans (congrArg F.map (Prod.ext rfl (Category.id_comp _)))
      · intro j' _ hne
        have hm : dR j ≫ aR j' = 0 := (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext
          (Category.id_comp _) ((krIncl_krProj k K p.1.2 p.2 j j').trans (if_neg (Ne.symm
            hne))))).trans
          (rb_snd_zero hF c2 p.2 p.2))
        rw [Category.assoc, ← Category.assoc (dR j), hm, zero_comp, comp_zero]
      · intro h; exact (h (Finset.mem_univ j)).elim
    obtain ⟨haF, _, _⟩ := hF.2 p.2; have := haF
    have hsum : (∑ i, pL i ≫ iL i) + (∑ j, pR j ≫ iR j) = 𝟙 p.1 := Prod.ext
      (by simp [pL, iL, pR, iR, Prod.fst_sum, svProj_svIncl_sum])
      (by simp [pL, iL, pR, iR, Prod.snd_sum, svProj_svIncl_sum])
    have hadd : F.map ((∑ i, pL i ≫ iL i, 𝟙 p.2) : p ⟶ p) +
        F.map ((∑ j, pR j ≫ iR j, 𝟙 p.2) : p ⟶ p) =
        F.map (((∑ i, pL i ≫ iL i) + (∑ j, pR j ≫ iR j), 𝟙 p.2) : p ⟶ p) :=
      ((Prod.sectL (SVect k × SVect k) p.2 ⋙ F).map_add).symm
    rw [h1, h2, ← rb_fst_sum hF, ← rb_fst_sum hF, hadd, hsum]
    exact F.map_id p

private lemma isRexTensor_svProdTensor (k K : Type u) [Field k] [Field K] [Algebra k K] :
    IsRexTensorProduct k (svProdTensor k K) := by
  let hH := isRexBilinear_svProdTensor k K
  refine ⟨hH, fun E _ _ _ _ => ?_⟩
  have : HasBinaryBiproducts E := HasBinaryBiproducts.of_hasBinaryCoproducts
  let c1 : SVect k × SVect k := (sv k 1, sv k 0)
  let c2 : SVect k × SVect k := (sv k 0, sv k 1)
  let counitI : prodInvFun k K E ⋙ rexPrecomp k hH E ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun F => ObjectProperty.isoMk _ (NatIso.ofComponents
        (fun p => prodCounitObjIso k K F.property p)
        (fun {p q} fg => by
          let iL (c : SVect k × SVect k) (i : Fin c.1.dim) : c1 ⟶ c := (svIncl k c.1 i, 0)
          let iR (c : SVect k × SVect k) (j : Fin c.2.dim) : c2 ⟶ c := (0, svIncl k c.2 j)
          have hhom : ∀ r : (SVect k × SVect k) × SVect K,
              (prodCounitObjIso k K F.property r).hom = biprod.desc
                (∑ i : Fin r.1.1.dim, F.obj.map ((𝟙 c1, krProj k K r.1.1 r.2 i) :
                  (c1, _) ⟶ (c1, r.2)) ≫ F.obj.map ((iL r.1 i, 𝟙 r.2) : (c1, r.2) ⟶ r))
                (∑ j : Fin r.1.2.dim, F.obj.map ((𝟙 c2, krProj k K r.1.2 r.2 j) :
                  (c2, _) ⟶ (c2, r.2)) ≫ F.obj.map ((iR r.1 j, 𝟙 r.2) : (c2, r.2) ⟶ r)) :=
            fun _ => rfl
          change biprod.map
              (F.obj.map ((𝟙 c1, (svTensor k K).map ((fg.1.1, fg.2) : (p.1.1, p.2) ⟶ (q.1.1,
                q.2))) :
                (c1, _) ⟶ (c1, _)))
              (F.obj.map ((𝟙 c2, (svTensor k K).map ((fg.1.2, fg.2) : (p.1.2, p.2) ⟶ (q.1.2,
                q.2))) :
                (c2, _) ⟶ (c2, _))) ≫ (prodCounitObjIso k K F.property q).hom =
            (prodCounitObjIso k K F.property p).hom ≫ F.obj.map fg
          rw [hhom p, hhom q]
          apply biprod.hom_ext'
          · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
            change F.obj.map ((𝟙 c1, (svTensor k K).map ((fg.1.1, fg.2) :
                (p.1.1, p.2) ⟶ (q.1.1, q.2))) : (c1, _) ⟶ (c1, _)) ≫
              (∑ i' : Fin q.1.1.dim, F.obj.map ((𝟙 c1, krProj k K q.1.1 q.2 i') :
                  (c1, _) ⟶ (c1, q.2)) ≫ F.obj.map ((iL q.1 i', 𝟙 q.2) : (c1, q.2) ⟶ q)) =
              (∑ i : Fin p.1.1.dim, F.obj.map ((𝟙 c1, krProj k K p.1.1 p.2 i) :
                  (c1, _) ⟶ (c1, p.2)) ≫ F.obj.map ((iL p.1 i, 𝟙 p.2) : (c1, p.2) ⟶ p)) ≫
                F.obj.map fg
            rw [Preadditive.comp_sum, Preadditive.sum_comp]
            trans ∑ i' : Fin q.1.1.dim, ∑ i : Fin p.1.1.dim, fg.1.1 (Pi.single i 1) i' •
              (F.obj.map ((𝟙 c1, krProj k K p.1.1 p.2 i) : (c1, _) ⟶ (c1, p.2)) ≫
                F.obj.map ((iL q.1 i', fg.2) : (c1, p.2) ⟶ q))
            · refine Finset.sum_congr rfl fun i' _ => ?_
              rw [← Category.assoc, ← F.obj.map_comp,
                show ((𝟙 c1, (svTensor k K).map ((fg.1.1, fg.2) : (p.1.1, p.2) ⟶ (q.1.1, q.2))) :
                    (c1, _) ⟶ (c1, _)) ≫
                  ((𝟙 c1, krProj k K q.1.1 q.2 i') : (c1, _) ⟶ (c1, q.2)) =
                  (𝟙 c1, (svTensor k K).map ((fg.1.1, fg.2) : (p.1.1, p.2) ⟶ (q.1.1, q.2)) ≫
                    krProj k K q.1.1 q.2 i') from prodHom_ext (Category.id_comp _) rfl,
                krProj_nat k K fg.1.1 fg.2 i', rb_snd_sum F.property, Preadditive.sum_comp]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [rb_snd_smul F.property, Linear.smul_comp]; congr 1
              have hs : F.obj.map ((𝟙 c1, krProj k K p.1.1 p.2 i ≫ fg.2) : (c1, _) ⟶ (c1, q.2)) =
                  F.obj.map ((𝟙 c1, krProj k K p.1.1 p.2 i) : (c1, _) ⟶ (c1, p.2)) ≫
                    F.obj.map ((𝟙 c1, fg.2) : (c1, p.2) ⟶ (c1, q.2)) := by
                let u1 : (c1, (svTensor k K).obj (p.1.1, p.2)) ⟶ (c1, p.2) :=
                  (𝟙 c1, krProj k K p.1.1 p.2 i)
                let u2 : (c1, p.2) ⟶ (c1, q.2) := (𝟙 c1, fg.2)
                exact (congrArg F.obj.map (prodHom_ext (Category.id_comp _).symm rfl)).trans
                  (F.obj.map_comp u1 u2)
              rw [hs, Category.assoc, ← F.obj.map_comp]
              exact congrArg _ (congrArg F.obj.map (Prod.ext (Category.id_comp _)
                (Category.comp_id _)))
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              let m3 : (c1, p.2) ⟶ (q.1, p.2) :=
                (∑ i' : Fin q.1.1.dim, fg.1.1 (Pi.single i 1) i' • iL q.1 i', 𝟙 p.2)
              let m4 : (q.1, p.2) ⟶ q := (𝟙 q.1, fg.2)
              have hs : F.obj.map ((iL p.1 i, 𝟙 p.2) : (c1, p.2) ⟶ p) ≫ F.obj.map fg =
                  F.obj.map m3 ≫ F.obj.map m4 := by
                rw [← F.obj.map_comp, ← F.obj.map_comp]
                refine congrArg F.obj.map (Prod.ext (Prod.ext ?_ ?_) ?_)
                · simp [m3, m4, iL, Prod.fst_sum, sv_incl_comp]
                · simp [m3, m4, iL, Prod.snd_sum]
                · exact (Category.id_comp fg.2).trans (Category.comp_id fg.2).symm
              have hm3 : F.obj.map m3 = ∑ i' : Fin q.1.1.dim, fg.1.1 (Pi.single i 1) i' •
                  F.obj.map ((iL q.1 i', 𝟙 p.2) : (c1, p.2) ⟶ (q.1, p.2)) :=
                (rb_fst_sum F.property p.2 Finset.univ _).trans (Finset.sum_congr rfl fun i' _ =>
                  rb_fst_smul F.property p.2 _ _)
              rw [Category.assoc, hs, hm3, Preadditive.sum_comp, Preadditive.comp_sum]
              refine Finset.sum_congr rfl fun i' _ => ?_
              have hcc : F.obj.map ((iL q.1 i', 𝟙 p.2) : (c1, p.2) ⟶ (q.1, p.2)) ≫ F.obj.map m4 =
                  F.obj.map ((iL q.1 i', fg.2) : (c1, p.2) ⟶ q) :=
                (F.obj.map_comp _ _).symm.trans
                  (congrArg F.obj.map (prodHom_ext (Category.comp_id _) (Category.id_comp _)))
              rw [Linear.smul_comp, Linear.comp_smul]
              exact congrArg (fun u => fg.1.1 (Pi.single i 1) i' •
                (F.obj.map ((𝟙 c1, krProj k K p.1.1 p.2 i) : (c1, _) ⟶ (c1, p.2)) ≫ u))
                hcc.symm
          · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
            change F.obj.map ((𝟙 c2, (svTensor k K).map ((fg.1.2, fg.2) :
                (p.1.2, p.2) ⟶ (q.1.2, q.2))) : (c2, _) ⟶ (c2, _)) ≫
              (∑ j' : Fin q.1.2.dim, F.obj.map ((𝟙 c2, krProj k K q.1.2 q.2 j') :
                  (c2, _) ⟶ (c2, q.2)) ≫ F.obj.map ((iR q.1 j', 𝟙 q.2) : (c2, q.2) ⟶ q)) =
              (∑ j : Fin p.1.2.dim, F.obj.map ((𝟙 c2, krProj k K p.1.2 p.2 j) :
                  (c2, _) ⟶ (c2, p.2)) ≫ F.obj.map ((iR p.1 j, 𝟙 p.2) : (c2, p.2) ⟶ p)) ≫
                F.obj.map fg
            rw [Preadditive.comp_sum, Preadditive.sum_comp]
            trans ∑ j' : Fin q.1.2.dim, ∑ j : Fin p.1.2.dim, fg.1.2 (Pi.single j 1) j' •
              (F.obj.map ((𝟙 c2, krProj k K p.1.2 p.2 j) : (c2, _) ⟶ (c2, p.2)) ≫
                F.obj.map ((iR q.1 j', fg.2) : (c2, p.2) ⟶ q))
            · refine Finset.sum_congr rfl fun j' _ => ?_
              rw [← Category.assoc, ← F.obj.map_comp,
                show ((𝟙 c2, (svTensor k K).map ((fg.1.2, fg.2) : (p.1.2, p.2) ⟶ (q.1.2, q.2))) :
                    (c2, _) ⟶ (c2, _)) ≫
                  ((𝟙 c2, krProj k K q.1.2 q.2 j') : (c2, _) ⟶ (c2, q.2)) =
                  (𝟙 c2, (svTensor k K).map ((fg.1.2, fg.2) : (p.1.2, p.2) ⟶ (q.1.2, q.2)) ≫
                    krProj k K q.1.2 q.2 j') from prodHom_ext (Category.id_comp _) rfl,
                krProj_nat k K fg.1.2 fg.2 j', rb_snd_sum F.property, Preadditive.sum_comp]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [rb_snd_smul F.property, Linear.smul_comp]; congr 1
              have hs : F.obj.map ((𝟙 c2, krProj k K p.1.2 p.2 j ≫ fg.2) : (c2, _) ⟶ (c2, q.2)) =
                  F.obj.map ((𝟙 c2, krProj k K p.1.2 p.2 j) : (c2, _) ⟶ (c2, p.2)) ≫
                    F.obj.map ((𝟙 c2, fg.2) : (c2, p.2) ⟶ (c2, q.2)) := by
                let u1 : (c2, (svTensor k K).obj (p.1.2, p.2)) ⟶ (c2, p.2) :=
                  (𝟙 c2, krProj k K p.1.2 p.2 j)
                let u2 : (c2, p.2) ⟶ (c2, q.2) := (𝟙 c2, fg.2)
                exact (congrArg F.obj.map (prodHom_ext (Category.id_comp _).symm rfl)).trans
                  (F.obj.map_comp u1 u2)
              rw [hs, Category.assoc, ← F.obj.map_comp]
              exact congrArg _ (congrArg F.obj.map (Prod.ext (Category.id_comp _)
                (Category.comp_id _)))
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
              let m3 : (c2, p.2) ⟶ (q.1, p.2) :=
                (∑ j' : Fin q.1.2.dim, fg.1.2 (Pi.single j 1) j' • iR q.1 j', 𝟙 p.2)
              let m4 : (q.1, p.2) ⟶ q := (𝟙 q.1, fg.2)
              have hs : F.obj.map ((iR p.1 j, 𝟙 p.2) : (c2, p.2) ⟶ p) ≫ F.obj.map fg =
                  F.obj.map m3 ≫ F.obj.map m4 := by
                rw [← F.obj.map_comp, ← F.obj.map_comp]
                refine congrArg F.obj.map (Prod.ext (Prod.ext ?_ ?_) ?_)
                · simp [m3, m4, iR, Prod.fst_sum]
                · simp [m3, m4, iR, Prod.snd_sum, sv_incl_comp]
                · exact (Category.id_comp fg.2).trans (Category.comp_id fg.2).symm
              have hm3 : F.obj.map m3 = ∑ j' : Fin q.1.2.dim, fg.1.2 (Pi.single j 1) j' •
                  F.obj.map ((iR q.1 j', 𝟙 p.2) : (c2, p.2) ⟶ (q.1, p.2)) :=
                (rb_fst_sum F.property p.2 Finset.univ _).trans (Finset.sum_congr rfl fun j' _ =>
                  rb_fst_smul F.property p.2 _ _)
              rw [Category.assoc, hs, hm3, Preadditive.sum_comp, Preadditive.comp_sum]
              refine Finset.sum_congr rfl fun j' _ => ?_
              have hcc : F.obj.map ((iR q.1 j', 𝟙 p.2) : (c2, p.2) ⟶ (q.1, p.2)) ≫ F.obj.map m4 =
                  F.obj.map ((iR q.1 j', fg.2) : (c2, p.2) ⟶ q) :=
                (F.obj.map_comp _ _).symm.trans
                  (congrArg F.obj.map (prodHom_ext (Category.comp_id _) (Category.id_comp _)))
              rw [Linear.smul_comp, Linear.comp_smul]
              exact congrArg (fun u => fg.1.2 (Pi.single j 1) j' •
                (F.obj.map ((𝟙 c2, krProj k K p.1.2 p.2 j) : (c2, _) ⟶ (c2, p.2)) ≫ u))
                hcc.symm)))
      (fun {F1 F2} η => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p => by
        have hhom : ∀ (G : ObjectProperty.FullSubcategory
            (IsRexBilinear k (C := SVect k × SVect k) (D := SVect K) (E := E))),
            (prodCounitObjIso k K G.property p).hom = biprod.desc
              (∑ i : Fin p.1.1.dim, G.obj.map ((𝟙 c1, krProj k K p.1.1 p.2 i) :
                (c1, _) ⟶ (c1, p.2)) ≫ G.obj.map (((svIncl k p.1.1 i, 0), 𝟙 p.2) : (c1, p.2) ⟶ p))
              (∑ j : Fin p.1.2.dim, G.obj.map ((𝟙 c2, krProj k K p.1.2 p.2 j) :
                (c2, _) ⟶ (c2, p.2)) ≫ G.obj.map (((0, svIncl k p.1.2 j), 𝟙 p.2) : (c2,
                  p.2) ⟶ p)) :=
          fun _ => rfl
        change biprod.map (η.hom.app (c1, _)) (η.hom.app (c2, _)) ≫
            (prodCounitObjIso k K F2.property p).hom =
          (prodCounitObjIso k K F1.property p).hom ≫ η.hom.app p
        rw [hhom F1, hhom F2]
        apply biprod.hom_ext'
        · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
          change η.hom.app (c1, _) ≫ (∑ i : Fin p.1.1.dim,
              F2.obj.map ((𝟙 c1, krProj k K p.1.1 p.2 i) : (c1, _) ⟶ (c1, p.2)) ≫
                F2.obj.map (((svIncl k p.1.1 i, 0), 𝟙 p.2) : (c1, p.2) ⟶ p)) =
            (∑ i : Fin p.1.1.dim,
              F1.obj.map ((𝟙 c1, krProj k K p.1.1 p.2 i) : (c1, _) ⟶ (c1, p.2)) ≫
                F1.obj.map (((svIncl k p.1.1 i, 0), 𝟙 p.2) : (c1, p.2) ⟶ p)) ≫ η.hom.app p
          rw [Preadditive.comp_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Category.assoc, ← η.hom.naturality, Category.assoc, ← η.hom.naturality,
            Category.assoc]
        · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
          change η.hom.app (c2, _) ≫ (∑ j : Fin p.1.2.dim,
              F2.obj.map ((𝟙 c2, krProj k K p.1.2 p.2 j) : (c2, _) ⟶ (c2, p.2)) ≫
                F2.obj.map (((0, svIncl k p.1.2 j), 𝟙 p.2) : (c2, p.2) ⟶ p)) =
            (∑ j : Fin p.1.2.dim,
              F1.obj.map ((𝟙 c2, krProj k K p.1.2 p.2 j) : (c2, _) ⟶ (c2, p.2)) ≫
                F1.obj.map (((0, svIncl k p.1.2 j), 𝟙 p.2) : (c2, p.2) ⟶ p)) ≫ η.hom.app p
          rw [Preadditive.comp_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Category.assoc, ← η.hom.naturality, Category.assoc, ← η.hom.naturality,
            Category.assoc])))
  exact isEquiv_of_isos (rexPrecomp k hH E) (prodInvFun k K E) (prodUnitIso k K E) counitI

/-! ### Section 4: Abelian structure on `CatPullback`, algebraic subcategory `AlgPB`, and `HP` -/

private lemma sq_epi {C : Type u} [SmallCategory C] {W U X Y Z V : C}
    {p : W ⟶ X} (_ : Epi p) {p' : U ⟶ V} {a : X ⟶ Y} {b : V ⟶ Z}
    {s1 : W ⟶ Y} {s2 : U ⟶ Z} {i : W ⟶ U} {j : Y ⟶ Z} {k : X ⟶ V}
    (ha : p ≫ a = s1) (hb : p' ≫ b = s2) (hs : s1 ≫ j = i ≫ s2) (hk : p ≫ k = i ≫ p') :
    a ≫ j = k ≫ b :=
  (cancel_epi p).mp ((Category.assoc p a j).symm.trans ((congrArg (· ≫ j) ha).trans
    (hs.trans ((congrArg (i ≫ ·) hb.symm).trans ((Category.assoc i p' b).symm.trans
      ((congrArg (· ≫ b) hk.symm).trans (Category.assoc p k b)))))))

private lemma sq_mono {C : Type u} [SmallCategory C] {W X Y Z Z' V : C}
    {q : Y ⟶ Z} (_ : Mono q) {q' : V ⟶ Z'} {a : W ⟶ V} {b : X ⟶ Y}
    {s1 : W ⟶ Z'} {s2 : X ⟶ Z} {i : W ⟶ X} {j : V ⟶ Y} {k : Z' ⟶ Z}
    (ha : a ≫ q' = s1) (hb : b ≫ q = s2) (hs : s1 ≫ k = i ≫ s2) (hk : q' ≫ k = j ≫ q) :
    a ≫ j = i ≫ b :=
  (cancel_mono q).mp ((Category.assoc a j q).trans ((congrArg (a ≫ ·) hk.symm).trans
    ((Category.assoc a q' k).symm.trans ((congrArg (· ≫ k) ha).trans
      (hs.trans ((congrArg (i ≫ ·) hb.symm).trans (Category.assoc i b q).symm))))))

private lemma pbHom_ext {C₁ C₂ C₀ : Type u} [SmallCategory C₁] [SmallCategory C₂]
    [SmallCategory C₀] {F₁ : C₁ ⥤ C₀} {F₂ : C₂ ⥤ C₀} {X Y : CatPullback F₁ F₂}
    {f g : X ⟶ Y} (h1 : f.fst = g.fst) (h2 : f.snd = g.snd) : f = g :=
  (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨h1, h2⟩

private noncomputable def pbKernelIso {A₁ A₂ A₀ : Type u}
    [SmallCategory A₁] [Abelian A₁] [SmallCategory A₂] [Abelian A₂]
    [SmallCategory A₀] [Abelian A₀]
    {F₁ : A₁ ⥤ A₀} [F₁.Additive] [PreservesFiniteLimits F₁]
    {F₂ : A₂ ⥤ A₀} [F₂.Additive] [PreservesFiniteLimits F₂]
    {X Y : CatPullback F₁ F₂} (f : X ⟶ Y) :
    { e : F₁.obj (kernel f.fst) ≅ F₂.obj (kernel f.snd) //
      F₁.map (kernel.ι f.fst) ≫ X.iso.hom = e.hom ≫ F₂.map (kernel.ι f.snd) } := by
  let hc1 := mapKernelForkIsLimit F₁ (kernel.condition f.fst)
    (by rw [← F₁.map_comp, kernel.condition, F₁.map_zero]) (kernelIsKernel f.fst)
  let hc2 := mapKernelForkIsLimit F₂ (kernel.condition f.snd)
    (by rw [← F₂.map_comp, kernel.condition, F₂.map_zero]) (kernelIsKernel f.snd)
  let hm := Fork.IsLimit.lift hc2 (F₁.map (kernel.ι f.fst) ≫ X.iso.hom) (by
    rw [comp_zero, Category.assoc, ← f.w, ← Category.assoc, ← F₁.map_comp, kernel.condition,
      F₁.map_zero, zero_comp])
  have hhm : hm ≫ F₂.map (kernel.ι f.snd) = F₁.map (kernel.ι f.fst) ≫ X.iso.hom :=
    Fork.IsLimit.lift_ι hc2
  let iv := Fork.IsLimit.lift hc1 (F₂.map (kernel.ι f.snd) ≫ X.iso.inv) (by
    have hw' : F₂.map f.snd ≫ Y.iso.inv = X.iso.inv ≫ F₁.map f.fst := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, f.w]
    rw [comp_zero, Category.assoc, ← hw', ← Category.assoc, ← F₂.map_comp, kernel.condition,
      F₂.map_zero, zero_comp])
  have hiv : iv ≫ F₁.map (kernel.ι f.fst) = F₂.map (kernel.ι f.snd) ≫ X.iso.inv :=
    Fork.IsLimit.lift_ι hc1
  refine ⟨⟨hm, iv, Fork.IsLimit.hom_ext hc1 ?_, Fork.IsLimit.hom_ext hc2 ?_⟩, hhm.symm⟩
  · calc (hm ≫ iv) ≫ F₁.map (kernel.ι f.fst)
        = hm ≫ F₂.map (kernel.ι f.snd) ≫ X.iso.inv := by rw [Category.assoc, hiv]
      _ = (F₁.map (kernel.ι f.fst) ≫ X.iso.hom) ≫ X.iso.inv := by rw [← Category.assoc, hhm]
      _ = 𝟙 _ ≫ F₁.map (kernel.ι f.fst) := by
          rw [Category.assoc, X.iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · calc (iv ≫ hm) ≫ F₂.map (kernel.ι f.snd)
        = iv ≫ F₁.map (kernel.ι f.fst) ≫ X.iso.hom := by rw [Category.assoc, hhm]
      _ = (F₂.map (kernel.ι f.snd) ≫ X.iso.inv) ≫ X.iso.hom := by rw [← Category.assoc, hiv]
      _ = 𝟙 _ ≫ F₂.map (kernel.ι f.snd) := by
          rw [Category.assoc, X.iso.inv_hom_id, Category.comp_id, Category.id_comp]

private noncomputable instance instHasKernelsPB {A₁ A₂ A₀ : Type u}
    [SmallCategory A₁] [Abelian A₁] [SmallCategory A₂] [Abelian A₂]
    [SmallCategory A₀] [Abelian A₀]
    (F₁ : A₁ ⥤ A₀) [F₁.Additive] [PreservesFiniteLimits F₁]
    (F₂ : A₂ ⥤ A₀) [F₂.Additive] [PreservesFiniteLimits F₂] :
    HasKernels (CatPullback F₁ F₂) := by
  refine ⟨fun {X Y} f => HasLimit.mk ?_⟩
  let K : CatPullback F₁ F₂ := ⟨kernel f.fst, kernel f.snd, (pbKernelIso f).1⟩
  have hK := (pbKernelIso f).2
  let ι : K ⟶ X := ⟨kernel.ι f.fst, kernel.ι f.snd, hK⟩
  refine
    { cone := KernelFork.ofι ι (pbHom_ext (kernel.condition f.fst) (kernel.condition f.snd))
      isLimit := Fork.IsLimit.mk _
        (fun s =>
          let l1 := kernel.lift f.fst s.ι.fst (congrArg CatPullbackHom.fst (KernelFork.condition s))
          let l2 := kernel.lift f.snd s.ι.snd (congrArg CatPullbackHom.snd (KernelFork.condition s))
          ⟨l1, l2, by
            let hc2 := mapKernelForkIsLimit F₂ (kernel.condition f.snd)
              (by rw [← F₂.map_comp, kernel.condition, F₂.map_zero]) (kernelIsKernel f.snd)
            have : Mono (F₂.map (kernel.ι f.snd)) := mono_of_isLimit_fork hc2
            apply (cancel_mono (F₂.map (kernel.ι f.snd))).mp
            have he1 : F₁.map l1 ≫ F₁.map (kernel.ι f.fst) = F₁.map s.ι.fst := by
              rw [← F₁.map_comp, kernel.lift_ι]
            have he2 : F₂.map l2 ≫ F₂.map (kernel.ι f.snd) = F₂.map s.ι.snd := by
              rw [← F₂.map_comp, kernel.lift_ι]
            change (F₁.map l1 ≫ (pbKernelIso f).1.hom) ≫ F₂.map (kernel.ι f.snd) =
              (s.pt.iso.hom ≫ F₂.map l2) ≫ F₂.map (kernel.ι f.snd)
            rw [Category.assoc, ← hK, ← Category.assoc, he1, s.ι.w, ← he2, Category.assoc]⟩)
        (fun _ => pbHom_ext (kernel.lift_ι _ _ _) (kernel.lift_ι _ _ _))
        (fun _ m hm => pbHom_ext
          (equalizer.hom_ext ((congrArg CatPullbackHom.fst hm).trans (kernel.lift_ι _ _ _).symm))
          (equalizer.hom_ext ((congrArg CatPullbackHom.snd hm).trans (kernel.lift_ι _ _ _).symm))) }

private noncomputable def pbCokernelIso {A₁ A₂ A₀ : Type u}
    [SmallCategory A₁] [Abelian A₁] [SmallCategory A₂] [Abelian A₂]
    [SmallCategory A₀] [Abelian A₀]
    {F₁ : A₁ ⥤ A₀} [F₁.Additive] [PreservesFiniteColimits F₁]
    {F₂ : A₂ ⥤ A₀} [F₂.Additive] [PreservesFiniteColimits F₂]
    {X Y : CatPullback F₁ F₂} (f : X ⟶ Y) :
    { e : F₁.obj (cokernel f.fst) ≅ F₂.obj (cokernel f.snd) //
      F₁.map (cokernel.π f.fst) ≫ e.hom = Y.iso.hom ≫ F₂.map (cokernel.π f.snd) } := by
  let hc1 := mapCokernelCoforkIsColimit F₁ (cokernel.condition f.fst)
    (by rw [← F₁.map_comp, cokernel.condition, F₁.map_zero]) (cokernelIsCokernel f.fst)
  let hc2 := mapCokernelCoforkIsColimit F₂ (cokernel.condition f.snd)
    (by rw [← F₂.map_comp, cokernel.condition, F₂.map_zero]) (cokernelIsCokernel f.snd)
  let hm := Cofork.IsColimit.desc hc1 (Y.iso.hom ≫ F₂.map (cokernel.π f.snd)) (by
    rw [zero_comp, ← Category.assoc, f.w, Category.assoc, ← F₂.map_comp, cokernel.condition,
      F₂.map_zero, comp_zero])
  have hhm : F₁.map (cokernel.π f.fst) ≫ hm = Y.iso.hom ≫ F₂.map (cokernel.π f.snd) :=
    Cofork.IsColimit.π_desc hc1
  let iv := Cofork.IsColimit.desc hc2 (Y.iso.inv ≫ F₁.map (cokernel.π f.fst)) (by
    have hw' : F₂.map f.snd ≫ Y.iso.inv = X.iso.inv ≫ F₁.map f.fst := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, f.w]
    rw [zero_comp, ← Category.assoc, hw', Category.assoc, ← F₁.map_comp, cokernel.condition,
      F₁.map_zero, comp_zero])
  have hiv : F₂.map (cokernel.π f.snd) ≫ iv = Y.iso.inv ≫ F₁.map (cokernel.π f.fst) :=
    Cofork.IsColimit.π_desc hc2
  refine ⟨⟨hm, iv, Cofork.IsColimit.hom_ext hc1 ?_, Cofork.IsColimit.hom_ext hc2 ?_⟩, hhm⟩
  · calc F₁.map (cokernel.π f.fst) ≫ hm ≫ iv
        = (Y.iso.hom ≫ F₂.map (cokernel.π f.snd)) ≫ iv := by rw [← Category.assoc, hhm]
      _ = Y.iso.hom ≫ Y.iso.inv ≫ F₁.map (cokernel.π f.fst) := by rw [Category.assoc, hiv]
      _ = F₁.map (cokernel.π f.fst) ≫ 𝟙 _ := by
          rw [← Category.assoc, Y.iso.hom_inv_id, Category.id_comp, Category.comp_id]
  · calc F₂.map (cokernel.π f.snd) ≫ iv ≫ hm
        = (Y.iso.inv ≫ F₁.map (cokernel.π f.fst)) ≫ hm := by rw [← Category.assoc, hiv]
      _ = Y.iso.inv ≫ Y.iso.hom ≫ F₂.map (cokernel.π f.snd) := by rw [Category.assoc, hhm]
      _ = F₂.map (cokernel.π f.snd) ≫ 𝟙 _ := by
          rw [← Category.assoc, Y.iso.inv_hom_id, Category.id_comp, Category.comp_id]

private noncomputable instance instHasCokernelsPB {A₁ A₂ A₀ : Type u}
    [SmallCategory A₁] [Abelian A₁] [SmallCategory A₂] [Abelian A₂]
    [SmallCategory A₀] [Abelian A₀]
    (F₁ : A₁ ⥤ A₀) [F₁.Additive] [PreservesFiniteColimits F₁]
    (F₂ : A₂ ⥤ A₀) [F₂.Additive] [PreservesFiniteColimits F₂] :
    HasCokernels (CatPullback F₁ F₂) := by
  refine ⟨fun {X Y} f => HasColimit.mk ?_⟩
  let Q : CatPullback F₁ F₂ := ⟨cokernel f.fst, cokernel f.snd, (pbCokernelIso f).1⟩
  have hQ := (pbCokernelIso f).2
  let π : Y ⟶ Q := ⟨cokernel.π f.fst, cokernel.π f.snd, hQ⟩
  refine
    { cocone := CokernelCofork.ofπ π (pbHom_ext (cokernel.condition f.fst) (cokernel.condition
      f.snd))
      isColimit := Cofork.IsColimit.mk _
        (fun s =>
          let d1 := cokernel.desc f.fst s.π.fst (congrArg CatPullbackHom.fst
            (CokernelCofork.condition s))
          let d2 := cokernel.desc f.snd s.π.snd (congrArg CatPullbackHom.snd
            (CokernelCofork.condition s))
          ⟨d1, d2, by
            let hc1 := mapCokernelCoforkIsColimit F₁ (cokernel.condition f.fst)
              (by rw [← F₁.map_comp, cokernel.condition, F₁.map_zero]) (cokernelIsCokernel f.fst)
            have : Epi (F₁.map (cokernel.π f.fst)) := epi_of_isColimit_cofork hc1
            apply (cancel_epi (F₁.map (cokernel.π f.fst))).mp
            have he1 : F₁.map (cokernel.π f.fst) ≫ F₁.map d1 = F₁.map s.π.fst := by
              rw [← F₁.map_comp, cokernel.π_desc]
            have he2 : F₂.map (cokernel.π f.snd) ≫ F₂.map d2 = F₂.map s.π.snd := by
              rw [← F₂.map_comp, cokernel.π_desc]
            exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he1).trans
              (s.π.w.trans ((congrArg (_ ≫ ·) he2.symm).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ _) hQ.symm).trans (Category.assoc _ _ _)))))))⟩)
        (fun _ => pbHom_ext (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _))
        (fun _ m hm => pbHom_ext
          (coequalizer.hom_ext ((congrArg CatPullbackHom.fst hm).trans (cokernel.π_desc _ _
            _).symm))
          (coequalizer.hom_ext ((congrArg CatPullbackHom.snd hm).trans (cokernel.π_desc _ _
            _).symm))) }

private noncomputable instance instAbelianPB {A₁ A₂ A₀ : Type u}
    [SmallCategory A₁] [Abelian A₁] [SmallCategory A₂] [Abelian A₂]
    [SmallCategory A₀] [Abelian A₀]
    (F₁ : A₁ ⥤ A₀) [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    (F₂ : A₂ ⥤ A₀) [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂] :
    Abelian (CatPullback F₁ F₂) := by
  have : HasZeroObject (CatPullback F₁ F₂) :=
    ⟨⟨⟨0, 0, F₁.mapZeroObject ≪≫ F₂.mapZeroObject.symm⟩,
      fun X => ⟨⟨0⟩, fun f => pbHom_ext (IsZero.eq_of_src (isZero_zero A₁) _ _)
        (IsZero.eq_of_src (isZero_zero A₂) _ _)⟩,
      fun X => ⟨⟨0⟩, fun f => pbHom_ext (IsZero.eq_of_tgt (isZero_zero A₁) _ _)
        (IsZero.eq_of_tgt (isZero_zero A₂) _ _)⟩⟩⟩
  have mkBiprodIso : ∀ {C D : Type u} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D]
      (F : C ⥤ D) [F.Additive] (A B : C),
      ∃ e : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B,
        e.hom = biprod.lift (F.map biprod.fst) (F.map biprod.snd) ∧
        e.inv = biprod.desc (F.map biprod.inl) (F.map biprod.inr) := by
    intro C D _ _ _ _ F _ A B
    exact ⟨{
      hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
      inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
      hom_inv_id := by
        rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← F.map_comp] }, rfl, rfl⟩
  have : HasBinaryBiproducts (CatPullback F₁ F₂) :=
    HasBinaryBiproducts.mk fun X Y => by
      let e1 : F₁.obj (X.fst ⊞ Y.fst) ≅ F₁.obj X.fst ⊞ F₁.obj Y.fst :=
        (mkBiprodIso F₁ X.fst Y.fst).choose
      have he1 := (mkBiprodIso F₁ X.fst Y.fst).choose_spec
      let e2 : F₂.obj (X.snd ⊞ Y.snd) ≅ F₂.obj X.snd ⊞ F₂.obj Y.snd :=
        (mkBiprodIso F₂ X.snd Y.snd).choose
      have he2 := (mkBiprodIso F₂ X.snd Y.snd).choose_spec
      let Z : CatPullback F₁ F₂ :=
        ⟨X.fst ⊞ Y.fst, X.snd ⊞ Y.snd, e1 ≪≫ biprod.mapIso X.iso Y.iso ≪≫ e2.symm⟩
      let bc : BinaryBicone X Y :=
        { pt := Z
          fst := ⟨biprod.fst, biprod.fst, by
            have hR : e2.inv ≫ F₂.map biprod.fst = biprod.fst := by
              rw [he2.2]; apply biprod.hom_ext' <;> simp [← F₂.map_comp]
            change F₁.map biprod.fst ≫ X.iso.hom =
              (e1.hom ≫ biprod.map X.iso.hom Y.iso.hom ≫ e2.inv) ≫ F₂.map biprod.fst
            rw [Category.assoc, Category.assoc, hR, biprod.map_fst, he1.1, biprod.lift_fst_assoc]⟩
          snd := ⟨biprod.snd, biprod.snd, by
            have hR : e2.inv ≫ F₂.map biprod.snd = biprod.snd := by
              rw [he2.2]; apply biprod.hom_ext' <;> simp [← F₂.map_comp]
            change F₁.map biprod.snd ≫ Y.iso.hom =
              (e1.hom ≫ biprod.map X.iso.hom Y.iso.hom ≫ e2.inv) ≫ F₂.map biprod.snd
            rw [Category.assoc, Category.assoc, hR, biprod.map_snd, he1.1, biprod.lift_snd_assoc]⟩
          inl := ⟨biprod.inl, biprod.inl, by
            have hL : F₁.map biprod.inl ≫ e1.hom = biprod.inl := by
              rw [he1.1]; apply biprod.hom_ext <;> simp [← F₁.map_comp]
            change F₁.map biprod.inl ≫ (e1.hom ≫ biprod.map X.iso.hom Y.iso.hom ≫ e2.inv) =
              X.iso.hom ≫ F₂.map biprod.inl
            rw [← Category.assoc, hL, biprod.inl_map_assoc, he2.2, biprod.inl_desc]⟩
          inr := ⟨biprod.inr, biprod.inr, by
            have hL : F₁.map biprod.inr ≫ e1.hom = biprod.inr := by
              rw [he1.1]; apply biprod.hom_ext <;> simp [← F₁.map_comp]
            change F₁.map biprod.inr ≫ (e1.hom ≫ biprod.map X.iso.hom Y.iso.hom ≫ e2.inv) =
              Y.iso.hom ≫ F₂.map biprod.inr
            rw [← Category.assoc, hL, biprod.inr_map_assoc, he2.2, biprod.inr_desc]⟩
          inl_fst := pbHom_ext biprod.inl_fst biprod.inl_fst
          inl_snd := pbHom_ext biprod.inl_snd biprod.inl_snd
          inr_fst := pbHom_ext biprod.inr_fst biprod.inr_fst
          inr_snd := pbHom_ext biprod.inr_snd biprod.inr_snd }
      exact ⟨⟨bc, BinaryBicone.isBilimitOfKernelInl bc
        (Fork.IsLimit.mk _ (fun s => s.ι ≫ bc.fst)
          (fun s => pbHom_ext (by
            have h0 : s.ι.fst ≫ biprod.snd = 0 :=
              congrArg CatPullbackHom.fst (KernelFork.condition s)
            change (s.ι.fst ≫ biprod.fst) ≫ biprod.inl = s.ι.fst
            calc (s.ι.fst ≫ biprod.fst) ≫ biprod.inl
                = s.ι.fst ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
                  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h0, zero_comp,
                    add_zero]
              _ = s.ι.fst := by rw [biprod.total, Category.comp_id])
            (by
            have h0 : s.ι.snd ≫ biprod.snd = 0 :=
              congrArg CatPullbackHom.snd (KernelFork.condition s)
            change (s.ι.snd ≫ biprod.fst) ≫ biprod.inl = s.ι.snd
            calc (s.ι.snd ≫ biprod.fst) ≫ biprod.inl
                = s.ι.snd ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
                  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h0, zero_comp,
                    add_zero]
              _ = s.ι.snd := by rw [biprod.total, Category.comp_id]))
          (fun s m hm => by
            have hm' : m ≫ bc.inl = s.ι := hm
            exact (Category.comp_id m).symm.trans ((congrArg (m ≫ ·) bc.inl_fst.symm).trans
              ((Category.assoc m bc.inl bc.fst).symm.trans (congrArg (· ≫ bc.fst) hm')))))⟩⟩
  have : HasFiniteProducts (CatPullback F₁ F₂) := hasFiniteProducts_of_has_binary_and_terminal
  have : IsNormalMonoCategory (CatPullback F₁ F₂) := ⟨fun {X Y} f _ => by
    have : Mono f.fst := Preadditive.mono_of_kernel_zero (by
      let K0 : CatPullback F₁ F₂ := ⟨kernel f.fst, kernel f.snd, (pbKernelIso f).1⟩
      let ι0 : K0 ⟶ X := ⟨kernel.ι f.fst, kernel.ι f.snd, (pbKernelIso f).2⟩
      have h0 : ι0 = 0 := (cancel_mono f).mp
        ((pbHom_ext (kernel.condition f.fst) (kernel.condition f.snd)).trans (zero_comp).symm)
      exact congrArg CatPullbackHom.fst h0)
    have : Mono f.snd := Preadditive.mono_of_kernel_zero (by
      let K0 : CatPullback F₁ F₂ := ⟨kernel f.fst, kernel f.snd, (pbKernelIso f).1⟩
      let ι0 : K0 ⟶ X := ⟨kernel.ι f.fst, kernel.ι f.snd, (pbKernelIso f).2⟩
      have h0 : ι0 = 0 := (cancel_mono f).mp
        ((pbHom_ext (kernel.condition f.fst) (kernel.condition f.snd)).trans (zero_comp).symm)
      exact congrArg CatPullbackHom.snd h0)
    let Q : CatPullback F₁ F₂ := ⟨cokernel f.fst, cokernel f.snd, (pbCokernelIso f).1⟩
    let π : Y ⟶ Q := ⟨cokernel.π f.fst, cokernel.π f.snd, (pbCokernelIso f).2⟩
    let n1 := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f.fst)
    let n2 := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f.snd)
    exact ⟨{
      Z := Q
      g := π
      w := pbHom_ext (cokernel.condition _) (cokernel.condition _)
      isLimit := Fork.IsLimit.mk _
        (fun s =>
          let l1 := Fork.IsLimit.lift n1 s.ι.fst ((congrArg CatPullbackHom.fst (KernelFork.condition
            s)).trans comp_zero.symm)
          let l2 := Fork.IsLimit.lift n2 s.ι.snd ((congrArg CatPullbackHom.snd (KernelFork.condition
            s)).trans comp_zero.symm)
          ⟨l1, l2, by
            have : Mono (F₂.map f.snd) := inferInstance
            apply (cancel_mono (F₂.map f.snd)).mp
            have e1 : F₁.map l1 ≫ F₁.map f.fst = F₁.map s.ι.fst := by
              rw [← F₁.map_comp]; exact congrArg F₁.map (Fork.IsLimit.lift_ι n1)
            have e2 : F₂.map l2 ≫ F₂.map f.snd = F₂.map s.ι.snd := by
              rw [← F₂.map_comp]; exact congrArg F₂.map (Fork.IsLimit.lift_ι n2)
            exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f.w.symm).trans
              ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1).trans
                (s.ι.w.trans ((congrArg (_ ≫ ·) e2.symm).trans (Category.assoc _ _ _).symm)))))⟩)
        (fun _ => pbHom_ext (Fork.IsLimit.lift_ι n1) (Fork.IsLimit.lift_ι n2))
        (fun s m hm => pbHom_ext
          ((cancel_mono f.fst).mp ((congrArg CatPullbackHom.fst hm).trans
            (show Fork.IsLimit.lift n1 s.ι.fst
              ((congrArg CatPullbackHom.fst (KernelFork.condition s)).trans comp_zero.symm) ≫
              f.fst = s.ι.fst from Fork.IsLimit.lift_ι n1).symm))
          ((cancel_mono f.snd).mp ((congrArg CatPullbackHom.snd hm).trans
            (show Fork.IsLimit.lift n2 s.ι.snd
              ((congrArg CatPullbackHom.snd (KernelFork.condition s)).trans comp_zero.symm) ≫
              f.snd = s.ι.snd from Fork.IsLimit.lift_ι n2).symm))) }⟩⟩
  have : IsNormalEpiCategory (CatPullback F₁ F₂) := ⟨fun {X Y} f _ => by
    have : Epi f.fst := Preadditive.epi_of_cokernel_zero (by
      let Q0 : CatPullback F₁ F₂ := ⟨cokernel f.fst, cokernel f.snd, (pbCokernelIso f).1⟩
      let π0 : Y ⟶ Q0 := ⟨cokernel.π f.fst, cokernel.π f.snd, (pbCokernelIso f).2⟩
      have h0 : π0 = 0 := (cancel_epi f).mp
        ((pbHom_ext (cokernel.condition f.fst) (cokernel.condition f.snd)).trans (comp_zero).symm)
      exact congrArg CatPullbackHom.fst h0)
    have : Epi f.snd := Preadditive.epi_of_cokernel_zero (by
      let Q0 : CatPullback F₁ F₂ := ⟨cokernel f.fst, cokernel f.snd, (pbCokernelIso f).1⟩
      let π0 : Y ⟶ Q0 := ⟨cokernel.π f.fst, cokernel.π f.snd, (pbCokernelIso f).2⟩
      have h0 : π0 = 0 := (cancel_epi f).mp
        ((pbHom_ext (cokernel.condition f.fst) (cokernel.condition f.snd)).trans (comp_zero).symm)
      exact congrArg CatPullbackHom.snd h0)
    let K : CatPullback F₁ F₂ := ⟨kernel f.fst, kernel f.snd, (pbKernelIso f).1⟩
    let ι : K ⟶ X := ⟨kernel.ι f.fst, kernel.ι f.snd, (pbKernelIso f).2⟩
    let n1 := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f.fst)
    let n2 := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f.snd)
    exact ⟨{
      W := K
      g := ι
      w := pbHom_ext (kernel.condition _) (kernel.condition _)
      isColimit := Cofork.IsColimit.mk _
        (fun s =>
          let d1 := Cofork.IsColimit.desc n1 s.π.fst ((congrArg CatPullbackHom.fst
            (CokernelCofork.condition s)).trans zero_comp.symm)
          let d2 := Cofork.IsColimit.desc n2 s.π.snd ((congrArg CatPullbackHom.snd
            (CokernelCofork.condition s)).trans zero_comp.symm)
          ⟨d1, d2, by
            have : Epi (F₁.map f.fst) := inferInstance
            apply (cancel_epi (F₁.map f.fst)).mp
            have e1 : F₁.map f.fst ≫ F₁.map d1 = F₁.map s.π.fst := by
              rw [← F₁.map_comp]; exact congrArg F₁.map (Cofork.IsColimit.π_desc n1)
            have e2 : F₂.map f.snd ≫ F₂.map d2 = F₂.map s.π.snd := by
              rw [← F₂.map_comp]; exact congrArg F₂.map (Cofork.IsColimit.π_desc n2)
            exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1).trans
              (s.π.w.trans ((congrArg (_ ≫ ·) e2.symm).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ _) f.w.symm).trans (Category.assoc _ _ _))))))⟩)
        (fun _ => pbHom_ext (Cofork.IsColimit.π_desc n1) (Cofork.IsColimit.π_desc n2))
        (fun s m hm =>
          let d1 := Cofork.IsColimit.desc n1 s.π.fst
            ((congrArg CatPullbackHom.fst (CokernelCofork.condition s)).trans zero_comp.symm)
          let d2 := Cofork.IsColimit.desc n2 s.π.snd
            ((congrArg CatPullbackHom.snd (CokernelCofork.condition s)).trans zero_comp.symm)
          have hd1 : f.fst ≫ d1 = s.π.fst := Cofork.IsColimit.π_desc n1
          have hd2 : f.snd ≫ d2 = s.π.snd := Cofork.IsColimit.π_desc n2
          have hm1 : f.fst ≫ m.fst = s.π.fst := congrArg CatPullbackHom.fst hm
          have hm2 : f.snd ≫ m.snd = s.π.snd := congrArg CatPullbackHom.snd hm
          pbHom_ext ((cancel_epi f.fst).mp (hm1.trans hd1.symm))
            ((cancel_epi f.snd).mp (hm2.trans hd2.symm))) }⟩⟩
  exact {}

/-! ### Section 4c: `PB F`, `AlgPB k K`, `Abelian (AlgPB k K)`, and `pbTensor` -/

private abbrev PB (F : Type u) [Field F] : Type u :=
  CatPullback (diagFun (SVect F)) (diagFun (SVect F))

private def pbAut {F : Type u} [Field F] (X : PB F) : X.fst ⟶ X.fst :=
  X.iso.hom.2 ≫ X.iso.inv.1

private abbrev pbEnd {F : Type u} [Field F] (X : PB F) : Module.End F (Fin X.fst.dim → F) :=
  pbAut X

private def pbAutInv {F : Type u} [Field F] (X : PB F) : X.fst ⟶ X.fst :=
  X.iso.hom.1 ≫ X.iso.inv.2

private lemma pbAut_inv {F : Type u} [Field F] (X : PB F) :
    pbAut X ≫ pbAutInv X = 𝟙 X.fst := by
  have h1 : (X.iso.inv.1 : X.snd ⟶ X.fst) ≫ X.iso.hom.1 = 𝟙 X.snd :=
    congrArg Prod.fst X.iso.inv_hom_id
  have h2 : (X.iso.hom.2 : X.fst ⟶ X.snd) ≫ X.iso.inv.2 = 𝟙 X.fst :=
    congrArg Prod.snd X.iso.hom_inv_id
  exact sv_hom_ext fun v i => by
    change X.iso.inv.2 (X.iso.hom.1 (X.iso.inv.1 (X.iso.hom.2 v))) i = v i
    have e1 := congrArg (fun g : X.snd ⟶ X.snd => g (X.iso.hom.2 v)) h1
    change X.iso.hom.1 (X.iso.inv.1 (X.iso.hom.2 v)) = X.iso.hom.2 v at e1
    rw [e1]; exact congrFun (congrArg (fun g : X.fst ⟶ X.fst => g v) h2) i

private lemma pbInv_aut {F : Type u} [Field F] (X : PB F) :
    pbAutInv X ≫ pbAut X = 𝟙 X.fst := by
  have h1 : (X.iso.inv.2 : X.snd ⟶ X.fst) ≫ X.iso.hom.2 = 𝟙 X.snd :=
    congrArg Prod.snd X.iso.inv_hom_id
  have h2 : (X.iso.hom.1 : X.fst ⟶ X.snd) ≫ X.iso.inv.1 = 𝟙 X.fst :=
    congrArg Prod.fst X.iso.hom_inv_id
  exact sv_hom_ext fun v i => by
    change X.iso.inv.1 (X.iso.hom.2 (X.iso.inv.2 (X.iso.hom.1 v))) i = v i
    have e1 := congrArg (fun g : X.snd ⟶ X.snd => g (X.iso.hom.1 v)) h1
    change X.iso.hom.2 (X.iso.inv.2 (X.iso.hom.1 v)) = X.iso.hom.1 v at e1
    rw [e1]; exact congrFun (congrArg (fun g : X.fst ⟶ X.fst => g v) h2) i

private lemma pbAut_comm {F : Type u} [Field F] {X Y : PB F} (f : X ⟶ Y) :
    pbAut X ≫ f.fst = f.fst ≫ pbAut Y := by
  have hw1 := congrArg Prod.fst f.w
  have hw2 := congrArg Prod.snd f.w
  have hb := congrArg Prod.fst X.iso.inv_hom_id
  have hc := congrArg Prod.fst Y.iso.hom_inv_id
  exact sv_hom_ext fun v i => by
    have e2 : Y.iso.hom.2 (f.fst v) = f.snd (X.iso.hom.2 v) :=
      congrArg (fun g : X.fst ⟶ Y.snd => g v) hw2
    have e1 : ∀ u, Y.iso.hom.1 (f.fst u) = f.snd (X.iso.hom.1 u) := fun u =>
      congrArg (fun g : X.fst ⟶ Y.snd => g u) hw1
    have eb : X.iso.hom.1 (X.iso.inv.1 (X.iso.hom.2 v)) = X.iso.hom.2 v :=
      congrArg (fun g : X.snd ⟶ X.snd => g (X.iso.hom.2 v)) hb
    have ec : ∀ w, Y.iso.inv.1 (Y.iso.hom.1 w) = w := fun w =>
      congrArg (fun g : Y.fst ⟶ Y.fst => g w) hc
    let u0 := X.iso.inv.1 (X.iso.hom.2 v)
    change f.fst u0 i = Y.iso.inv.1 (Y.iso.hom.2 (f.fst v)) i
    have rhs : Y.iso.hom.2 (f.fst v) = Y.iso.hom.1 (f.fst u0) :=
      e2.trans ((congrArg f.snd eb.symm).trans (e1 u0).symm)
    rw [rhs, ec (f.fst u0)]

private lemma pbAut_aeval_comm {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : PB K} (f : X ⟶ Y) (p : Polynomial k) :
    (Polynomial.aeval (pbEnd Y) p).comp f.fst =
      f.fst.comp (Polynomial.aeval (pbEnd X) p) := by
  have hc : (pbEnd Y).comp f.fst = f.fst.comp (pbEnd X) := by
    have := (pbAut_comm f).symm
    exact this
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hp, hq]
  | monomial n a =>
    have hpow : (pbEnd Y ^ n).comp f.fst = f.fst.comp (pbEnd X ^ n) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          LinearMap.comp_assoc, hc, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]
    refine LinearMap.ext fun v => ?_
    have hsc : ∀ {d : ℕ} (r : k) (g : Module.End K (Fin d → K)) (w : Fin d → K),
        (r • g) w = algebraMap k K r • g w := fun r g w =>
      funext fun j => by
        change r • (g w j) = algebraMap k K r * g w j
        exact Algebra.smul_def r (g w j)
    have hL : (Polynomial.aeval (pbEnd Y) (Polynomial.monomial n a)) (f.fst v) =
        algebraMap k K a • (pbEnd Y ^ n) (f.fst v) := by
      rw [Polynomial.aeval_monomial]; exact hsc a (pbEnd Y ^ n) (f.fst v)
    have hR : f.fst ((Polynomial.aeval (pbEnd X) (Polynomial.monomial n a)) v) =
        algebraMap k K a • f.fst ((pbEnd X ^ n) v) := by
      rw [Polynomial.aeval_monomial]
      exact (congrArg f.fst (hsc a (pbEnd X ^ n) v)).trans
        (f.fst.map_smul (algebraMap k K a) ((pbEnd X ^ n) v))
    exact hL.trans ((congrArg (algebraMap k K a • ·) (LinearMap.congr_fun hpow v)).trans hR.symm)

private def IsAlgPB (k K : Type u) [Field k] [Field K] [Algebra k K] (Z : PB K) : Prop :=
  ∃ p : Polynomial k, p ≠ 0 ∧ Polynomial.aeval (pbEnd Z) p = 0

private lemma isAlgPB_self (k : Type u) [Field k] (X : PB k) : IsAlgPB k k X := by
  let T : Module.End k (Fin X.fst.dim → k) := (pbEnd X)
  have hint : IsIntegral k T := Algebra.IsIntegral.isIntegral T
  exact ⟨minpoly k T, minpoly.ne_zero hint, minpoly.aeval k T⟩

private lemma isAlgPB_of_mono {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : PB K} (f : X ⟶ Y) (hmono : Mono f.fst) (hY : IsAlgPB k K Y) : IsAlgPB k K X := by
  obtain ⟨p, hp0, hpY⟩ := hY
  refine ⟨p, hp0, ?_⟩
  have hinj := (sv_mono_iff_inj f.fst).mp hmono
  refine LinearMap.ext fun v => hinj ?_
  have := LinearMap.congr_fun (pbAut_aeval_comm f p) v
  have h1 : (Polynomial.aeval (pbEnd Y) p) (f.fst v) =
      f.fst ((Polynomial.aeval (pbEnd X) p) v) := this
  rw [hpY] at h1; exact h1.symm.trans (LinearMap.map_zero f.fst).symm

private lemma isAlgPB_of_epi {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : PB K} (f : X ⟶ Y) (hepi : Epi f.fst) (hX : IsAlgPB k K X) : IsAlgPB k K Y := by
  obtain ⟨p, hp0, hpX⟩ := hX
  refine ⟨p, hp0, ?_⟩
  have hsurj := (sv_epi_iff_surj f.fst).mp hepi
  refine LinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ := hsurj w
    have h : (Polynomial.aeval (pbEnd Y) p) (f.fst v) =
        f.fst ((Polynomial.aeval (pbEnd X) p) v) := LinearMap.congr_fun (pbAut_aeval_comm f p) v
    rw [hpX] at h; exact h.trans (LinearMap.map_zero f.fst)

private lemma isAlgPB_zero (k K : Type u) [Field k] [Field K] [Algebra k K]
    (Z : PB K) (hZ : IsZero Z.fst) : IsAlgPB k K Z := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [map_one]; exact (IsZero.iff_id_eq_zero Z.fst).mp hZ

private lemma isAlgPB_biprod {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y Z : PB K} (i1 : X ⟶ Z) (i2 : Y ⟶ Z) (p1 : Z ⟶ X) (p2 : Z ⟶ Y)
    (htot : p1 ≫ i1 + p2 ≫ i2 = 𝟙 Z)
    (hX : IsAlgPB k K X) (hY : IsAlgPB k K Y) : IsAlgPB k K Z := by
  obtain ⟨px, hpx0, hpx⟩ := hX
  obtain ⟨py, hpy0, hpy⟩ := hY
  refine ⟨px * py, mul_ne_zero hpx0 hpy0, ?_⟩
  have h1 : (Polynomial.aeval (pbEnd Z) px).comp i1.fst = 0 := by
    rw [pbAut_aeval_comm, hpx, LinearMap.comp_zero]
  have h2 : (Polynomial.aeval (pbEnd Z) py).comp i2.fst = 0 := by
    rw [pbAut_aeval_comm, hpy, LinearMap.comp_zero]
  have h1' : (Polynomial.aeval (pbEnd Z) (px * py)).comp i1.fst = 0 := by
    rw [mul_comm, map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc, h1, LinearMap.comp_zero]
  have h2' : (Polynomial.aeval (pbEnd Z) (px * py)).comp i2.fst = 0 := by
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc, h2, LinearMap.comp_zero]
  have hid : i1.fst.comp p1.fst + i2.fst.comp p2.fst =
      LinearMap.id := congrArg CatPullbackHom.fst htot
  calc Polynomial.aeval (pbEnd Z) (px * py)
      = (Polynomial.aeval (pbEnd Z) (px * py)).comp LinearMap.id := rfl
    _ = (Polynomial.aeval (pbEnd Z) (px * py)).comp
          (i1.fst.comp p1.fst + i2.fst.comp p2.fst) := by rw [hid]
    _ = 0 := by
        rw [LinearMap.comp_add, ← LinearMap.comp_assoc, h1', LinearMap.zero_comp,
          ← LinearMap.comp_assoc, h2', LinearMap.zero_comp, add_zero]

private abbrev AlgPB (k K : Type u) [Field k] [Field K] [Algebra k K] : Type u :=
  ObjectProperty.FullSubcategory (IsAlgPB k K)

private abbrev algIncl (k K : Type u) [Field k] [Field K] [Algebra k K] :
    AlgPB k K ⥤ PB K :=
  ObjectProperty.ι (IsAlgPB k K)

private instance instLinearScalarPB (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Linear k (PB K) := by
  have : (diagFun (SVect K)).Linear k := { map_smul := fun _ _ => rfl }
  infer_instance

private lemma algHom_fst {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : AlgPB k K} {f g : X ⟶ Y} (h : f = g) : f.hom.fst = g.hom.fst :=
  congrArg (fun u => u.hom.fst) h

private lemma algHom_snd {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : AlgPB k K} {f g : X ⟶ Y} (h : f = g) : f.hom.snd = g.hom.snd :=
  congrArg (fun u => u.hom.snd) h

private noncomputable instance instAbelianAlgPB (k K : Type u) [Field k] [Field K]
    [Algebra k K] : Abelian (AlgPB k K) := by
  have hz : IsAlgPB k K (0 : PB K) := isAlgPB_zero k K 0
    (by
      have h0 : 𝟙 (0 : PB K) = 0 := (isZero_zero (PB K)).eq_of_src _ _
      exact (IsZero.iff_id_eq_zero _).mpr (congrArg CatPullbackHom.fst h0))
  have : HasZeroObject (AlgPB k K) :=
    ⟨⟨⟨0, hz⟩,
      fun X => ⟨⟨ObjectProperty.homMk 0⟩,
        fun f => ObjectProperty.hom_ext _ ((isZero_zero (PB K)).eq_of_src f.hom 0)⟩,
      fun X => ⟨⟨ObjectProperty.homMk 0⟩,
        fun f => ObjectProperty.hom_ext _ ((isZero_zero (PB K)).eq_of_tgt f.hom 0)⟩⟩⟩
  have : HasKernels (AlgPB k K) := ⟨fun {X Y} f => by
    let K0 : PB K := ⟨kernel f.hom.fst, kernel f.hom.snd, (pbKernelIso f.hom).1⟩
    let ι0 : K0 ⟶ X.obj := ⟨kernel.ι f.hom.fst, kernel.ι f.hom.snd, (pbKernelIso f.hom).2⟩
    let Kalg : AlgPB k K := ⟨K0, isAlgPB_of_mono ι0 inferInstance X.property⟩
    let liftK : ∀ (s : KernelFork f), s.pt ⟶ Kalg := fun s =>
      let l1 := kernel.lift f.hom.fst s.ι.hom.fst (algHom_fst (KernelFork.condition s))
      let l2 := kernel.lift f.hom.snd s.ι.hom.snd (algHom_snd (KernelFork.condition s))
      have hl1 : l1 ≫ kernel.ι f.hom.fst = s.ι.hom.fst := kernel.lift_ι _ _ _
      have hl2 : l2 ≫ kernel.ι f.hom.snd = s.ι.hom.snd := kernel.lift_ι _ _ _
      have h1 : s.ι.hom.fst ≫ X.obj.iso.hom.1 = s.pt.obj.iso.hom.1 ≫ s.ι.hom.snd :=
        congrArg Prod.fst s.ι.hom.w
      have h2 : s.ι.hom.fst ≫ X.obj.iso.hom.2 = s.pt.obj.iso.hom.2 ≫ s.ι.hom.snd :=
        congrArg Prod.snd s.ι.hom.w
      have hk1 : kernel.ι f.hom.fst ≫ X.obj.iso.hom.1 = K0.iso.hom.1 ≫ kernel.ι f.hom.snd :=
        congrArg Prod.fst ι0.w
      have hk2 : kernel.ι f.hom.fst ≫ X.obj.iso.hom.2 = K0.iso.hom.2 ≫ kernel.ι f.hom.snd :=
        congrArg Prod.snd ι0.w
      have hmSnd : Mono (kernel.ι f.hom.snd) := inferInstance
      ObjectProperty.homMk ⟨l1, l2, Prod.ext
        (sq_mono hmSnd hl1 hl2 h1 hk1) (sq_mono hmSnd hl1 hl2 h2 hk2)⟩
    let cK : KernelFork f := KernelFork.ofι (Z := Kalg) (ObjectProperty.homMk ι0)
      (ObjectProperty.hom_ext _ (pbHom_ext (kernel.condition _) (kernel.condition _)))
    refine HasLimit.mk
      { cone := cK
        isLimit := Fork.IsLimit.mk cK liftK
          (fun s => ObjectProperty.hom_ext _ (pbHom_ext
            (kernel.lift_ι f.hom.fst s.ι.hom.fst (algHom_fst (KernelFork.condition s)))
            (kernel.lift_ι f.hom.snd s.ι.hom.snd (algHom_snd (KernelFork.condition s)))))
          (fun s m hm => ObjectProperty.hom_ext _ (pbHom_ext
            ((cancel_mono (kernel.ι f.hom.fst)).mp ((algHom_fst hm).trans
              (kernel.lift_ι f.hom.fst s.ι.hom.fst (algHom_fst (KernelFork.condition s))).symm))
            ((cancel_mono (kernel.ι f.hom.snd)).mp ((algHom_snd hm).trans
              (kernel.lift_ι f.hom.snd s.ι.hom.snd (algHom_snd (KernelFork.condition s))).symm))))
                }⟩
  have : HasCokernels (AlgPB k K) := ⟨fun {X Y} f => by
    let Q0 : PB K := ⟨cokernel f.hom.fst, cokernel f.hom.snd, (pbCokernelIso f.hom).1⟩
    let π0 : Y.obj ⟶ Q0 := ⟨cokernel.π f.hom.fst, cokernel.π f.hom.snd, (pbCokernelIso f.hom).2⟩
    have hQ0 : IsAlgPB k K Q0 := isAlgPB_of_epi π0 inferInstance Y.property
    refine HasColimit.mk
      { cocone := CokernelCofork.ofπ (Z := ⟨Q0, hQ0⟩) (ObjectProperty.homMk π0)
          (ObjectProperty.hom_ext _ (pbHom_ext (cokernel.condition _) (cokernel.condition _)))
        isColimit := Cofork.IsColimit.mk _
          (fun s => ObjectProperty.homMk
            ⟨cokernel.desc f.hom.fst s.π.hom.fst
               (algHom_fst (CokernelCofork.condition s)),
             cokernel.desc f.hom.snd s.π.hom.snd
               (algHom_snd (CokernelCofork.condition s)), by
              have h1 := congrArg Prod.fst s.π.hom.w
              have h2 := congrArg Prod.snd s.π.hom.w
              have hq1 := congrArg Prod.fst π0.w
              have hq2 := congrArg Prod.snd π0.w
              refine Prod.ext ?_ ?_
              · apply (cancel_epi (cokernel.π f.hom.fst)).mp
                change cokernel.π f.hom.fst ≫ _ ≫ _ = cokernel.π f.hom.fst ≫ _ ≫ _
                exact (Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ _) (cokernel.π_desc _ _ _)).trans (h1.trans
                    ((congrArg (_ ≫ ·) (cokernel.π_desc _ _ _).symm).trans
                      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hq1.symm).trans
                        (Category.assoc _ _ _))))))
              · apply (cancel_epi (cokernel.π f.hom.fst)).mp
                change cokernel.π f.hom.fst ≫ _ ≫ _ = cokernel.π f.hom.fst ≫ _ ≫ _
                exact (Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ _) (cokernel.π_desc _ _ _)).trans (h2.trans
                    ((congrArg (_ ≫ ·) (cokernel.π_desc _ _ _).symm).trans
                      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hq2.symm).trans
                        (Category.assoc _ _ _))))))⟩)
          (fun _ => ObjectProperty.hom_ext _
            (pbHom_ext (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _)))
          (fun _ m hm => ObjectProperty.hom_ext _ (pbHom_ext
            (coequalizer.hom_ext ((algHom_fst hm).trans (cokernel.π_desc _ _ _).symm))
            (coequalizer.hom_ext ((algHom_snd hm).trans (cokernel.π_desc _ _ _).symm)))) }⟩
  have : HasBinaryBiproducts (PB K) := HasBinaryBiproducts.of_hasBinaryProducts
  have : HasBinaryBiproducts (AlgPB k K) := HasBinaryBiproducts.mk fun X Y => by
    let Z0 : PB K := X.obj ⊞ Y.obj
    have hZ0 : IsAlgPB k K Z0 := isAlgPB_biprod biprod.inl biprod.inr biprod.fst biprod.snd
      biprod.total X.property Y.property
    let bc : BinaryBicone X Y :=
      { pt := ⟨Z0, hZ0⟩
        fst := ObjectProperty.homMk biprod.fst
        snd := ObjectProperty.homMk biprod.snd
        inl := ObjectProperty.homMk biprod.inl
        inr := ObjectProperty.homMk biprod.inr
        inl_fst := ObjectProperty.hom_ext _ biprod.inl_fst
        inl_snd := ObjectProperty.hom_ext _ biprod.inl_snd
        inr_fst := ObjectProperty.hom_ext _ biprod.inr_fst
        inr_snd := ObjectProperty.hom_ext _ biprod.inr_snd }
    exact ⟨⟨bc, BinaryBicone.isBilimitOfKernelInl bc
      (Fork.IsLimit.mk _ (fun s => s.ι ≫ bc.fst)
        (fun s => ObjectProperty.hom_ext _ (by
          have h0 : s.ι.hom ≫ biprod.snd = 0 := congrArg (·.hom) (KernelFork.condition s)
          change (s.ι.hom ≫ biprod.fst) ≫ biprod.inl = s.ι.hom
          calc (s.ι.hom ≫ biprod.fst) ≫ biprod.inl
              = s.ι.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
                rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h0, zero_comp,
                  add_zero]
            _ = s.ι.hom := by rw [biprod.total, Category.comp_id]))
        (fun s m hm => by
          have hm' : m ≫ bc.inl = s.ι := hm
          exact (Category.comp_id m).symm.trans ((congrArg (m ≫ ·) bc.inl_fst.symm).trans
            ((Category.assoc m bc.inl bc.fst).symm.trans (congrArg (· ≫ bc.fst) hm')))))⟩⟩
  have : HasFiniteProducts (AlgPB k K) := hasFiniteProducts_of_has_binary_and_terminal
  have : IsNormalMonoCategory (AlgPB k K) := ⟨fun {X Y} f _ => by
    let K0 : PB K := ⟨kernel f.hom.fst, kernel f.hom.snd, (pbKernelIso f.hom).1⟩
    let ι0 : K0 ⟶ X.obj := ⟨kernel.ι f.hom.fst, kernel.ι f.hom.snd, (pbKernelIso f.hom).2⟩
    have hK0 : IsAlgPB k K K0 := isAlgPB_of_mono ι0 inferInstance X.property
    have hι0 : (ObjectProperty.homMk ι0 : (⟨K0, hK0⟩ : AlgPB k K) ⟶ X) = 0 :=
      (cancel_mono f).mp ((ObjectProperty.hom_ext _
        (pbHom_ext (kernel.condition f.hom.fst) (kernel.condition f.hom.snd))).trans zero_comp.symm)
    have : Mono f.hom.fst := Preadditive.mono_of_kernel_zero (congrArg (fun u => u.hom.fst) hι0)
    have : Mono f.hom.snd := Preadditive.mono_of_kernel_zero (congrArg (fun u => u.hom.snd) hι0)
    have : Mono f.hom := ⟨fun g h e => pbHom_ext
      ((cancel_mono f.hom.fst).mp (congrArg CatPullbackHom.fst e))
      ((cancel_mono f.hom.snd).mp (congrArg CatPullbackHom.snd e))⟩
    let Q0 : PB K := ⟨cokernel f.hom.fst, cokernel f.hom.snd, (pbCokernelIso f.hom).1⟩
    let π0 : Y.obj ⟶ Q0 := ⟨cokernel.π f.hom.fst, cokernel.π f.hom.snd, (pbCokernelIso f.hom).2⟩
    have hZ : IsAlgPB k K Q0 := isAlgPB_of_epi π0 inferInstance Y.property
    let n1 := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f.hom.fst)
    let n2 := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f.hom.snd)
    exact ⟨{
      Z := ⟨Q0, hZ⟩
      g := ObjectProperty.homMk π0
      w := ObjectProperty.hom_ext _ (pbHom_ext (cokernel.condition _) (cokernel.condition _))
      isLimit := Fork.IsLimit.mk _
        (fun s =>
          let l1 := Fork.IsLimit.lift n1 s.ι.hom.fst
            ((algHom_fst (KernelFork.condition s)).trans comp_zero.symm)
          let l2 := Fork.IsLimit.lift n2 s.ι.hom.snd
            ((algHom_snd (KernelFork.condition s)).trans comp_zero.symm)
          have hl1 : l1 ≫ f.hom.fst = s.ι.hom.fst := Fork.IsLimit.lift_ι n1
          have hl2 : l2 ≫ f.hom.snd = s.ι.hom.snd := Fork.IsLimit.lift_ι n2
          have hs1 : s.ι.hom.fst ≫ Y.obj.iso.hom.1 = s.pt.obj.iso.hom.1 ≫ s.ι.hom.snd :=
            congrArg Prod.fst s.ι.hom.w
          have hs2 : s.ι.hom.fst ≫ Y.obj.iso.hom.2 = s.pt.obj.iso.hom.2 ≫ s.ι.hom.snd :=
            congrArg Prod.snd s.ι.hom.w
          have hf1 : f.hom.fst ≫ Y.obj.iso.hom.1 = X.obj.iso.hom.1 ≫ f.hom.snd :=
            congrArg Prod.fst f.hom.w
          have hf2 : f.hom.fst ≫ Y.obj.iso.hom.2 = X.obj.iso.hom.2 ≫ f.hom.snd :=
            congrArg Prod.snd f.hom.w
          ObjectProperty.homMk ⟨l1, l2, Prod.ext
            (sq_mono (by assumption) hl1 hl2 hs1 hf1) (sq_mono (by assumption) hl1 hl2 hs2 hf2)⟩)
        (fun _ => ObjectProperty.hom_ext _
          (pbHom_ext (Fork.IsLimit.lift_ι n1) (Fork.IsLimit.lift_ι n2)))
        (fun s m hm =>
          have hm1 : m.hom.fst ≫ f.hom.fst = s.ι.hom.fst := algHom_fst hm
          have hm2 : m.hom.snd ≫ f.hom.snd = s.ι.hom.snd := algHom_snd hm
          have hl1 : Fork.IsLimit.lift n1 s.ι.hom.fst
              ((algHom_fst (KernelFork.condition s)).trans comp_zero.symm) ≫ f.hom.fst =
              s.ι.hom.fst := Fork.IsLimit.lift_ι n1
          have hl2 : Fork.IsLimit.lift n2 s.ι.hom.snd
              ((algHom_snd (KernelFork.condition s)).trans comp_zero.symm) ≫ f.hom.snd =
              s.ι.hom.snd := Fork.IsLimit.lift_ι n2
          ObjectProperty.hom_ext _ (pbHom_ext
            ((cancel_mono f.hom.fst).mp (hm1.trans hl1.symm))
            ((cancel_mono f.hom.snd).mp (hm2.trans hl2.symm)))) }⟩⟩
  have : IsNormalEpiCategory (AlgPB k K) := ⟨fun {X Y} f _ => by
    let Q0 : PB K := ⟨cokernel f.hom.fst, cokernel f.hom.snd, (pbCokernelIso f.hom).1⟩
    let π0 : Y.obj ⟶ Q0 := ⟨cokernel.π f.hom.fst, cokernel.π f.hom.snd, (pbCokernelIso f.hom).2⟩
    have hQ0 : IsAlgPB k K Q0 := isAlgPB_of_epi π0 inferInstance Y.property
    have hπ0 : (ObjectProperty.homMk π0 : Y ⟶ (⟨Q0, hQ0⟩ : AlgPB k K)) = 0 :=
      (cancel_epi f).mp ((ObjectProperty.hom_ext _
        (pbHom_ext (cokernel.condition f.hom.fst) (cokernel.condition f.hom.snd))).trans
        comp_zero.symm)
    have : Epi f.hom.fst := Preadditive.epi_of_cokernel_zero (congrArg (fun u => u.hom.fst) hπ0)
    have : Epi f.hom.snd := Preadditive.epi_of_cokernel_zero (congrArg (fun u => u.hom.snd) hπ0)
    let K0 : PB K := ⟨kernel f.hom.fst, kernel f.hom.snd, (pbKernelIso f.hom).1⟩
    let ι0 : K0 ⟶ X.obj := ⟨kernel.ι f.hom.fst, kernel.ι f.hom.snd, (pbKernelIso f.hom).2⟩
    have hW : IsAlgPB k K K0 := isAlgPB_of_mono ι0 inferInstance X.property
    let n1 := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f.hom.fst)
    let n2 := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f.hom.snd)
    exact ⟨{
      W := ⟨K0, hW⟩
      g := ObjectProperty.homMk ι0
      w := ObjectProperty.hom_ext _ (pbHom_ext (kernel.condition _) (kernel.condition _))
      isColimit := Cofork.IsColimit.mk _
        (fun s =>
          let d1 := Cofork.IsColimit.desc n1 s.π.hom.fst
            ((algHom_fst (CokernelCofork.condition s)).trans zero_comp.symm)
          let d2 := Cofork.IsColimit.desc n2 s.π.hom.snd
            ((algHom_snd (CokernelCofork.condition s)).trans zero_comp.symm)
          have hd1 : f.hom.fst ≫ d1 = s.π.hom.fst := Cofork.IsColimit.π_desc n1
          have hd2 : f.hom.snd ≫ d2 = s.π.hom.snd := Cofork.IsColimit.π_desc n2
          have hs1 : s.π.hom.fst ≫ s.pt.obj.iso.hom.1 = X.obj.iso.hom.1 ≫ s.π.hom.snd :=
            congrArg Prod.fst s.π.hom.w
          have hs2 : s.π.hom.fst ≫ s.pt.obj.iso.hom.2 = X.obj.iso.hom.2 ≫ s.π.hom.snd :=
            congrArg Prod.snd s.π.hom.w
          have hf1 : f.hom.fst ≫ Y.obj.iso.hom.1 = X.obj.iso.hom.1 ≫ f.hom.snd :=
            congrArg Prod.fst f.hom.w
          have hf2 : f.hom.fst ≫ Y.obj.iso.hom.2 = X.obj.iso.hom.2 ≫ f.hom.snd :=
            congrArg Prod.snd f.hom.w
          ObjectProperty.homMk ⟨d1, d2, Prod.ext
            (sq_epi (by assumption) hd1 hd2 hs1 hf1) (sq_epi (by assumption) hd1 hd2 hs2 hf2)⟩)
        (fun _ => ObjectProperty.hom_ext _
          (pbHom_ext (Cofork.IsColimit.π_desc n1) (Cofork.IsColimit.π_desc n2)))
        (fun s m hm => ObjectProperty.hom_ext _ (pbHom_ext
          ((cancel_epi f.hom.fst).mp ((algHom_fst hm).trans
            (show f.hom.fst ≫ Cofork.IsColimit.desc n1 s.π.hom.fst
              ((algHom_fst (CokernelCofork.condition s)).trans zero_comp.symm) =
              s.π.hom.fst from Cofork.IsColimit.π_desc n1).symm))
          ((cancel_epi f.hom.snd).mp ((algHom_snd hm).trans
            (show f.hom.snd ≫ Cofork.IsColimit.desc n2 s.π.hom.snd
              ((algHom_snd (CokernelCofork.condition s)).trans zero_comp.symm) =
              s.π.hom.snd from Cofork.IsColimit.π_desc n2).symm)))) }⟩⟩
  exact {}

private noncomputable instance instHasBinaryBiproductsPB (F : Type u) [Field F] :
    HasBinaryBiproducts (PB F) := HasBinaryBiproducts.of_hasBinaryProducts

private noncomputable instance instHasBinaryBiproductsAlgPB (k K : Type u) [Field k] [Field K]
    [Algebra k K] : HasBinaryBiproducts (AlgPB k K) := HasBinaryBiproducts.of_hasBinaryProducts

private noncomputable instance instPreservesFiniteColimitsAlgIncl (k K : Type u)
    [Field k] [Field K] [Algebra k K] : PreservesFiniteColimits (algIncl k K) := by
  have : ∀ {X Y : AlgPB k K} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (algIncl k K) := by
    intro X Y f
    let Q0 : PB K := ⟨cokernel f.hom.fst, cokernel f.hom.snd, (pbCokernelIso f.hom).1⟩
    let π0 : Y.obj ⟶ Q0 := ⟨cokernel.π f.hom.fst, cokernel.π f.hom.snd, (pbCokernelIso f.hom).2⟩
    have hQ0 : IsAlgPB k K Q0 := isAlgPB_of_epi π0 inferInstance Y.property
    have hcA : IsColimit (CokernelCofork.ofπ (Z := ⟨Q0, hQ0⟩) (ObjectProperty.homMk π0)
        (ObjectProperty.hom_ext _ (pbHom_ext (cokernel.condition _) (cokernel.condition _)))) :=
      Cofork.IsColimit.mk _
        (fun s => ObjectProperty.homMk
          ⟨cokernel.desc f.hom.fst s.π.hom.fst (algHom_fst (CokernelCofork.condition s)),
           cokernel.desc f.hom.snd s.π.hom.snd (algHom_snd (CokernelCofork.condition s)), by
            refine Prod.ext ?_ ?_
            · apply (cancel_epi (cokernel.π f.hom.fst)).mp; change cokernel.π f.hom.fst ≫ _ ≫
                _ = cokernel.π f.hom.fst ≫ _ ≫
                _; exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫
                _) (cokernel.π_desc _ _ _)).trans ((congrArg Prod.fst s.π.hom.w).trans ((congrArg (_
                ≫ ·) (cokernel.π_desc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) (congrArg Prod.fst π0.w).symm).trans (Category.assoc _ _ _))))))
            · apply (cancel_epi (cokernel.π f.hom.fst)).mp; change cokernel.π f.hom.fst ≫ _ ≫
                _ = cokernel.π f.hom.fst ≫ _ ≫
                _; exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫
                _) (cokernel.π_desc _ _ _)).trans ((congrArg Prod.snd s.π.hom.w).trans ((congrArg (_
                ≫ ·) (cokernel.π_desc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫
                _) (congrArg Prod.snd π0.w).symm).trans (Category.assoc _ _ _))))))⟩)
        (fun _ => ObjectProperty.hom_ext _
          (pbHom_ext (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _)))
        (fun _ m hm => ObjectProperty.hom_ext _ (pbHom_ext
          (coequalizer.hom_ext ((algHom_fst hm).trans (cokernel.π_desc _ _ _).symm))
          (coequalizer.hom_ext ((algHom_snd hm).trans (cokernel.π_desc _ _ _).symm))))
    have hcP : IsColimit (CokernelCofork.ofπ π0
        (pbHom_ext (cokernel.condition _) (cokernel.condition _))) :=
      Cofork.IsColimit.mk _
        (fun s =>
          ⟨cokernel.desc f.hom.fst s.π.fst (congrArg CatPullbackHom.fst (CokernelCofork.condition
            s)),
           cokernel.desc f.hom.snd s.π.snd (congrArg CatPullbackHom.snd (CokernelCofork.condition
             s)), by
            refine Prod.ext ?_ ?_
            · apply (cancel_epi (cokernel.π f.hom.fst)).mp; change cokernel.π f.hom.fst ≫ _ ≫
                _ = cokernel.π f.hom.fst ≫ _ ≫
                _; exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫
                _) (cokernel.π_desc _ _ _)).trans ((congrArg Prod.fst s.π.w).trans ((congrArg (_ ≫
                ·) (cokernel.π_desc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg
                (· ≫ _) (congrArg Prod.fst π0.w).symm).trans (Category.assoc _ _ _))))))
            · apply (cancel_epi (cokernel.π f.hom.fst)).mp; change cokernel.π f.hom.fst ≫ _ ≫
                _ = cokernel.π f.hom.fst ≫ _ ≫
                _; exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫
                _) (cokernel.π_desc _ _ _)).trans ((congrArg Prod.snd s.π.w).trans ((congrArg (_ ≫
                ·) (cokernel.π_desc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg
                (· ≫ _) (congrArg Prod.snd π0.w).symm).trans (Category.assoc _ _ _))))))⟩)
        (fun _ => pbHom_ext (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _))
        (fun _ m hm => pbHom_ext
          (coequalizer.hom_ext ((congrArg CatPullbackHom.fst hm).trans (cokernel.π_desc _ _
            _).symm))
          (coequalizer.hom_ext ((congrArg CatPullbackHom.snd hm).trans (cokernel.π_desc _ _
            _).symm)))
    exact preservesColimitOfCokernel (algIncl k K) _ hcA hcP
  exact Functor.preservesFiniteColimits_of_preservesCokernels (algIncl k K)

private abbrev svEnd {F : Type u} [Field F] {X : SVect F} (T : X ⟶ X) :
    Module.End F (Fin X.dim → F) := T

private lemma kron_end_aeval (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : SVect k) (U : SVect K) (T : X ⟶ X) (p : Polynomial k) :
    Polynomial.aeval (svEnd ((svTensor k K).map ((T, 𝟙 U) : (X, U) ⟶ (X, U)))) p =
      (svTensor k K).map ((Polynomial.aeval (svEnd T) p, 𝟙 U) : (X, U) ⟶ (X, U)) := by
  let φ := Prod.sectL (SVect k) U ⋙ svTensor k K
  obtain ⟨ha, hl, _⟩ := (isRexBilinear_svTensor k K).2 U
  have : φ.Additive := ha; have : φ.Linear k := hl
  let Tk : Module.End k (Fin X.dim → k) := T
  let TK : Module.End K (Fin (X.dim * U.dim) → K) := φ.map T
  change Polynomial.aeval TK p = φ.map (Polynomial.aeval Tk p)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, map_add]
    exact (φ.map_add (f := (Polynomial.aeval Tk p : X ⟶ X))
      (g := (Polynomial.aeval Tk q : X ⟶ X))).symm
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    have hpow : ∀ m : ℕ, TK ^ m = (φ.map ((Tk ^ m : X ⟶ X)) :
        Module.End K (Fin (X.dim * U.dim) → K)) := fun m => by
      induction m with
      | zero => exact (φ.map_id X).symm
      | succ m ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, ih]
        exact (φ.map_comp (Tk ^ m : X ⟶ X) T).symm
    rw [hpow n]
    refine LinearMap.ext fun v => funext fun j => ?_
    have h1 : ((algebraMap k (Module.End K (Fin (φ.obj X).dim → K)) a *
        svEnd (φ.map (Tk ^ n : X ⟶ X))) v) j =
        algebraMap k K a * (φ.map (Tk ^ n : X ⟶ X)) v j := Algebra.smul_def a _
    have h2 : (a • φ.map (Tk ^ n : X ⟶ X)) v j =
        algebraMap k K a * (φ.map (Tk ^ n : X ⟶ X)) v j := rfl
    exact h1.trans (h2.symm.trans (congrFun (congrArg (fun g : φ.obj X ⟶ φ.obj X => g v)
      ((φ.map_smul a (Tk ^ n : X ⟶ X)).symm.trans (congrArg φ.map (by
        rw [← Algebra.smul_def])))) j))

private noncomputable def pbTensorRaw (k K : Type u) [Field k] [Field K] [Algebra k K] :
    PB k × SVect K ⥤ PB K where
  obj p :=
    { fst := (svTensor k K).obj (p.1.fst, p.2)
      snd := (svTensor k K).obj (p.1.snd, p.2)
      iso :=
        { hom := ((svTensor k K).map (p.1.iso.hom.1, 𝟙 p.2),
                  (svTensor k K).map (p.1.iso.hom.2, 𝟙 p.2))
          inv := ((svTensor k K).map (p.1.iso.inv.1, 𝟙 p.2),
                  (svTensor k K).map (p.1.iso.inv.2, 𝟙 p.2))
          hom_inv_id := Prod.ext
            (by
              have h1 : (p.1.iso.hom.1 : p.1.fst ⟶ p.1.snd) ≫ p.1.iso.inv.1 = 𝟙 p.1.fst :=
                congrArg Prod.fst p.1.iso.hom_inv_id
              have he : ((p.1.iso.hom.1, 𝟙 p.2) : (p.1.fst, p.2) ⟶ (p.1.snd, p.2)) ≫
                  ((p.1.iso.inv.1, 𝟙 p.2) : (p.1.snd, p.2) ⟶ (p.1.fst, p.2)) = 𝟙 _ :=
                prodHom_ext h1 (Category.id_comp _)
              exact ((svTensor k K).map_comp _ _).symm.trans
                ((congrArg (svTensor k K).map he).trans ((svTensor k K).map_id _)))
            (by
              have h1 : (p.1.iso.hom.2 : p.1.fst ⟶ p.1.snd) ≫ p.1.iso.inv.2 = 𝟙 p.1.fst :=
                congrArg Prod.snd p.1.iso.hom_inv_id
              have he : ((p.1.iso.hom.2, 𝟙 p.2) : (p.1.fst, p.2) ⟶ (p.1.snd, p.2)) ≫
                  ((p.1.iso.inv.2, 𝟙 p.2) : (p.1.snd, p.2) ⟶ (p.1.fst, p.2)) = 𝟙 _ :=
                prodHom_ext h1 (Category.id_comp _)
              exact ((svTensor k K).map_comp _ _).symm.trans
                ((congrArg (svTensor k K).map he).trans ((svTensor k K).map_id _)))
          inv_hom_id := Prod.ext
            (by
              have h1 : (p.1.iso.inv.1 : p.1.snd ⟶ p.1.fst) ≫ p.1.iso.hom.1 = 𝟙 p.1.snd :=
                congrArg Prod.fst p.1.iso.inv_hom_id
              have he : ((p.1.iso.inv.1, 𝟙 p.2) : (p.1.snd, p.2) ⟶ (p.1.fst, p.2)) ≫
                  ((p.1.iso.hom.1, 𝟙 p.2) : (p.1.fst, p.2) ⟶ (p.1.snd, p.2)) = 𝟙 _ :=
                prodHom_ext h1 (Category.id_comp _)
              exact ((svTensor k K).map_comp _ _).symm.trans
                ((congrArg (svTensor k K).map he).trans ((svTensor k K).map_id _)))
            (by
              have h1 : (p.1.iso.inv.2 : p.1.snd ⟶ p.1.fst) ≫ p.1.iso.hom.2 = 𝟙 p.1.snd :=
                congrArg Prod.snd p.1.iso.inv_hom_id
              have he : ((p.1.iso.inv.2, 𝟙 p.2) : (p.1.snd, p.2) ⟶ (p.1.fst, p.2)) ≫
                  ((p.1.iso.hom.2, 𝟙 p.2) : (p.1.fst, p.2) ⟶ (p.1.snd, p.2)) = 𝟙 _ :=
                prodHom_ext h1 (Category.id_comp _)
              exact ((svTensor k K).map_comp _ _).symm.trans
                ((congrArg (svTensor k K).map he).trans ((svTensor k K).map_id _))) } }
  map {p q} fg :=
    { fst := (svTensor k K).map ((fg.1.fst, fg.2) : (p.1.fst, p.2) ⟶ (q.1.fst, q.2))
      snd := (svTensor k K).map ((fg.1.snd, fg.2) : (p.1.snd, p.2) ⟶ (q.1.snd, q.2))
      w := Prod.ext
        (by
          have h1 : fg.1.fst ≫ (q.1.iso.hom.1 : q.1.fst ⟶ q.1.snd) =
              (p.1.iso.hom.1 : p.1.fst ⟶ p.1.snd) ≫ fg.1.snd := congrArg Prod.fst fg.1.w
          have he : ((fg.1.fst, fg.2) : (p.1.fst, p.2) ⟶ (q.1.fst, q.2)) ≫
              ((q.1.iso.hom.1, 𝟙 q.2) : (q.1.fst, q.2) ⟶ (q.1.snd, q.2)) =
              ((p.1.iso.hom.1, 𝟙 p.2) : (p.1.fst, p.2) ⟶ (p.1.snd, p.2)) ≫
              ((fg.1.snd, fg.2) : (p.1.snd, p.2) ⟶ (q.1.snd, q.2)) :=
            prodHom_ext h1 ((Category.comp_id fg.2).trans (Category.id_comp fg.2).symm)
          exact ((svTensor k K).map_comp _ _).symm.trans
            ((congrArg (svTensor k K).map he).trans ((svTensor k K).map_comp _ _)))
        (by
          have h1 : fg.1.fst ≫ (q.1.iso.hom.2 : q.1.fst ⟶ q.1.snd) =
              (p.1.iso.hom.2 : p.1.fst ⟶ p.1.snd) ≫ fg.1.snd := congrArg Prod.snd fg.1.w
          have he : ((fg.1.fst, fg.2) : (p.1.fst, p.2) ⟶ (q.1.fst, q.2)) ≫
              ((q.1.iso.hom.2, 𝟙 q.2) : (q.1.fst, q.2) ⟶ (q.1.snd, q.2)) =
              ((p.1.iso.hom.2, 𝟙 p.2) : (p.1.fst, p.2) ⟶ (p.1.snd, p.2)) ≫
              ((fg.1.snd, fg.2) : (p.1.snd, p.2) ⟶ (q.1.snd, q.2)) :=
            prodHom_ext h1 ((Category.comp_id fg.2).trans (Category.id_comp fg.2).symm)
          exact ((svTensor k K).map_comp _ _).symm.trans
            ((congrArg (svTensor k K).map he).trans ((svTensor k K).map_comp _ _))) }
  map_id p := pbHom_ext ((svTensor k K).map_id (p.1.fst, p.2)) ((svTensor k K).map_id (p.1.snd,
    p.2))
  map_comp {p q r} fg fg' := pbHom_ext
    ((svTensor k K).map_comp ((fg.1.fst, fg.2) : (p.1.fst, p.2) ⟶ (q.1.fst, q.2))
      ((fg'.1.fst, fg'.2) : (q.1.fst, q.2) ⟶ (r.1.fst, r.2)))
    ((svTensor k K).map_comp ((fg.1.snd, fg.2) : (p.1.snd, p.2) ⟶ (q.1.snd, q.2))
      ((fg'.1.snd, fg'.2) : (q.1.snd, q.2) ⟶ (r.1.snd, r.2)))

private lemma isAlgPB_pbTensorRaw (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : PB k) (U : SVect K) : IsAlgPB k K ((pbTensorRaw k K).obj (X, U)) := by
  obtain ⟨p, hp0, hpX⟩ := isAlgPB_self k X
  refine ⟨p, hp0, ?_⟩
  have he : pbEnd ((pbTensorRaw k K).obj (X, U)) =
      svEnd ((svTensor k K).map ((pbAut X, 𝟙 U) : (X.fst, U) ⟶ (X.fst, U))) :=
    ((svTensor k K).map_comp ((X.iso.hom.2, 𝟙 U) : (X.fst, U) ⟶ (X.snd, U))
      ((X.iso.inv.1, 𝟙 U) : (X.snd, U) ⟶ (X.fst, U))).symm.trans
      (congrArg (svTensor k K).map (Prod.ext rfl (Category.id_comp _)))
  refine (congrArg (fun T => Polynomial.aeval T p) he).trans ?_
  refine (kron_end_aeval k K X.fst U (pbAut X) p).trans ?_
  exact (congrArg (fun g : X.fst ⟶ X.fst =>
    (svTensor k K).map ((g, 𝟙 U) : (X.fst, U) ⟶ (X.fst, U))) hpX).trans
    (rb_fst_zero (isRexBilinear_svTensor k K) X.fst X.fst U)

private noncomputable def pbTensor (k K : Type u) [Field k] [Field K] [Algebra k K] :
    PB k × SVect K ⥤ AlgPB k K where
  obj p := ⟨(pbTensorRaw k K).obj p, isAlgPB_pbTensorRaw k K p.1 p.2⟩
  map fg := ObjectProperty.homMk ((pbTensorRaw k K).map fg)
  map_id p := ObjectProperty.hom_ext _ ((pbTensorRaw k K).map_id p)
  map_comp f g := ObjectProperty.hom_ext _ ((pbTensorRaw k K).map_comp f g)

private lemma isRexBilinear_pbTensor (k K : Type u) [Field k] [Field K] [Algebra k K] :
    IsRexBilinear k (pbTensor k K) := by
  have hT := isRexBilinear_svTensor k K
  constructor
  · intro X
    obtain ⟨ha1, hl1, _⟩ := hT.1 X.fst
    obtain ⟨ha2, hl2, _⟩ := hT.1 X.snd
    have := ha1; have := hl1; have := ha2; have := hl2
    let φ1 := Prod.sectR X.fst (SVect K) ⋙ svTensor k K
    let φ2 := Prod.sectR X.snd (SVect K) ⋙ svTensor k K
    have : φ1.Additive := ha1; have : φ1.Linear k := hl1
    have : φ2.Additive := ha2; have : φ2.Linear k := hl2
    have ha : (Prod.sectR X (SVect K) ⋙ pbTensor k K).Additive :=
      { map_add := fun {_ _ g1 g2} => ObjectProperty.hom_ext _ (pbHom_ext
          (show φ1.map (g1 + g2) = φ1.map g1 + φ1.map g2 from φ1.map_add)
          (show φ2.map (g1 + g2) = φ2.map g1 + φ2.map g2 from φ2.map_add)) }
    have hl : (Prod.sectR X (SVect K) ⋙ pbTensor k K).Linear k :=
      { map_smul := fun {_ _} g r => ObjectProperty.hom_ext _ (pbHom_ext
          (show φ1.map (r • g) = r • φ1.map g from φ1.map_smul r g)
          (show φ2.map (r • g) = r • φ2.map g from φ2.map_smul r g)) }
    exact ⟨ha, hl, sv_preservesFiniteColimits _⟩
  · intro U
    let φ := Prod.sectL (SVect k) U ⋙ svTensor k K
    let ψ := Prod.sectL (PB k) U ⋙ pbTensor k K
    obtain ⟨ha0, hl0, hr0⟩ := hT.2 U
    have : φ.Additive := ha0; have : φ.Linear k := hl0; have : PreservesFiniteColimits φ := hr0
    have ha : ψ.Additive :=
      { map_add := fun {_ _ f1 f2} => ObjectProperty.hom_ext _ (pbHom_ext
          (show φ.map (f1.fst + f2.fst) = φ.map f1.fst + φ.map f2.fst from φ.map_add)
          (show φ.map (f1.snd + f2.snd) = φ.map f1.snd + φ.map f2.snd from φ.map_add)) }
    have hl : ψ.Linear k :=
      { map_smul := fun {_ _} f r => ObjectProperty.hom_ext _ (pbHom_ext
          (show φ.map (r • f.fst) = r • φ.map f.fst from φ.map_smul r f.fst)
          (show φ.map (r • f.snd) = r • φ.map f.snd from φ.map_smul r f.snd)) }
    have : ∀ {X Y : PB k} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) ψ := by
      intro X Y f
      let Q : PB k := ⟨cokernel f.fst, cokernel f.snd, (pbCokernelIso f).1⟩
      let π : Y ⟶ Q := ⟨cokernel.π f.fst, cokernel.π f.snd, (pbCokernelIso f).2⟩
      have hc : IsColimit (CokernelCofork.ofπ π
          (pbHom_ext (cokernel.condition _) (cokernel.condition _))) :=
        Cofork.IsColimit.mk _
          (fun s =>
            ⟨cokernel.desc f.fst s.π.fst (congrArg CatPullbackHom.fst (CokernelCofork.condition s)),
             cokernel.desc f.snd s.π.snd (congrArg CatPullbackHom.snd (CokernelCofork.condition s)),
               by
              refine Prod.ext ?_ ?_
              · apply (cancel_epi (cokernel.π f.fst)).mp; change cokernel.π f.fst ≫ _ ≫
                  _ = cokernel.π f.fst ≫ _ ≫
                  _; exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫
                  _) (cokernel.π_desc _ _ _)).trans ((congrArg Prod.fst s.π.w).trans ((congrArg (_ ≫
                  ·) (cokernel.π_desc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ _) (congrArg Prod.fst π.w).symm).trans (Category.assoc _ _ _))))))
              · apply (cancel_epi (cokernel.π f.fst)).mp; change cokernel.π f.fst ≫ _ ≫
                  _ = cokernel.π f.fst ≫ _ ≫
                  _; exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫
                  _) (cokernel.π_desc _ _ _)).trans ((congrArg Prod.snd s.π.w).trans ((congrArg (_ ≫
                  ·) (cokernel.π_desc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫
                  _) (congrArg Prod.snd π.w).symm).trans (Category.assoc _ _ _))))))⟩)
          (fun _ => pbHom_ext (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _))
          (fun _ m hm => pbHom_ext
            (coequalizer.hom_ext ((congrArg CatPullbackHom.fst hm).trans (cokernel.π_desc _ _
              _).symm))
            (coequalizer.hom_ext ((congrArg CatPullbackHom.snd hm).trans (cokernel.π_desc _ _
              _).symm)))
      let hc1 := mapCokernelCoforkIsColimit φ (cokernel.condition f.fst)
        (by rw [← φ.map_comp, cokernel.condition, φ.map_zero]) (cokernelIsCokernel f.fst)
      let hc2 := mapCokernelCoforkIsColimit φ (cokernel.condition f.snd)
        (by rw [← φ.map_comp, cokernel.condition, φ.map_zero]) (cokernelIsCokernel f.snd)
      have hfπ : f ≫ π = 0 := pbHom_ext (cokernel.condition f.fst) (cokernel.condition f.snd)
      have hw : ψ.map f ≫ ψ.map π = 0 := by rw [← ψ.map_comp, hfπ, ψ.map_zero]
      have : Epi (φ.map (cokernel.π f.fst)) := epi_of_isColimit_cofork hc1
      have : Epi (φ.map (cokernel.π f.snd)) := epi_of_isColimit_cofork hc2
      have hcψ : IsColimit (CokernelCofork.ofπ (ψ.map π) hw) :=
        Cofork.IsColimit.mk _
          (fun s =>
            let d1 : φ.obj (cokernel f.fst) ⟶ s.pt.obj.fst :=
              hc1.desc (CokernelCofork.ofπ s.π.hom.fst (algHom_fst (CokernelCofork.condition s)))
            let d2 : φ.obj (cokernel f.snd) ⟶ s.pt.obj.snd :=
              hc2.desc (CokernelCofork.ofπ s.π.hom.snd (algHom_snd (CokernelCofork.condition s)))
            have hd1 : φ.map (cokernel.π f.fst) ≫ d1 = s.π.hom.fst :=
              hc1.fac _ WalkingParallelPair.one
            have hd2 : φ.map (cokernel.π f.snd) ≫ d2 = s.π.hom.snd :=
              hc2.fac _ WalkingParallelPair.one
            have hs1 : s.π.hom.fst ≫ s.pt.obj.iso.hom.1 = (ψ.obj Y).obj.iso.hom.1 ≫ s.π.hom.snd :=
              congrArg Prod.fst s.π.hom.w
            have hs2 : s.π.hom.fst ≫ s.pt.obj.iso.hom.2 = (ψ.obj Y).obj.iso.hom.2 ≫ s.π.hom.snd :=
              congrArg Prod.snd s.π.hom.w
            have hp1 : φ.map (cokernel.π f.fst) ≫ (ψ.obj Q).obj.iso.hom.1 =
                (ψ.obj Y).obj.iso.hom.1 ≫ φ.map (cokernel.π f.snd) :=
              congrArg Prod.fst (ψ.map π).hom.w
            have hp2 : φ.map (cokernel.π f.fst) ≫ (ψ.obj Q).obj.iso.hom.2 =
                (ψ.obj Y).obj.iso.hom.2 ≫ φ.map (cokernel.π f.snd) :=
              congrArg Prod.snd (ψ.map π).hom.w
            ObjectProperty.homMk ⟨d1, d2, Prod.ext
              (sq_epi (by assumption) hd1 hd2 hs1 hp1) (sq_epi (by assumption) hd1 hd2 hs2 hp2)⟩)
          (fun _ => ObjectProperty.hom_ext _
            (pbHom_ext (hc1.fac _ WalkingParallelPair.one) (hc2.fac _ WalkingParallelPair.one)))
          (fun s m hm =>
            have hd1 : φ.map (cokernel.π f.fst) ≫ hc1.desc
                (CokernelCofork.ofπ s.π.hom.fst (algHom_fst (CokernelCofork.condition s))) =
                s.π.hom.fst := hc1.fac _ WalkingParallelPair.one
            have hd2 : φ.map (cokernel.π f.snd) ≫ hc2.desc
                (CokernelCofork.ofπ s.π.hom.snd (algHom_snd (CokernelCofork.condition s))) =
                s.π.hom.snd := hc2.fac _ WalkingParallelPair.one
            have hm1 : φ.map (cokernel.π f.fst) ≫ m.hom.fst = s.π.hom.fst := algHom_fst hm
            have hm2 : φ.map (cokernel.π f.snd) ≫ m.hom.snd = s.π.hom.snd := algHom_snd hm
            ObjectProperty.hom_ext _ (pbHom_ext
              ((cancel_epi (φ.map (cokernel.π f.fst))).mp (hm1.trans hd1.symm))
              ((cancel_epi (φ.map (cokernel.π f.snd))).mp (hm2.trans hd2.symm))))
      exact preservesColimitOfCokernel ψ _ hc hcψ
    exact ⟨ha, hl, Functor.preservesFiniteColimits_of_preservesCokernels ψ⟩

/-! ### Section 5: Universal property `IsRexTensorProduct k (pbTensor k K)` -/

private abbrev GoodPoly (k : Type u) [Field k] : Type u :=
  {p : Polynomial k // p.Monic ∧ 1 ≤ p.natDegree ∧ p.coeff 0 ≠ 0}

private noncomputable abbrev gpMul {k : Type u} [Field k] (p q : GoodPoly k) : GoodPoly k :=
  ⟨p.1 * q.1, p.2.1.mul q.2.1,
   by rw [p.2.1.natDegree_mul q.2.1]; exact Nat.le_add_right_of_le p.2.2.1,
   by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero p.2.2.2 q.2.2.2⟩

private lemma exists_goodPoly {k K : Type u} [Field k] [Field K] [Algebra k K]
    (Z : PB K) (hZ : IsAlgPB k K Z) :
    ∃ p : GoodPoly k, Polynomial.aeval (pbEnd Z) p.1 = 0 := by
  obtain ⟨q, hq0, hqZ⟩ := hZ
  have hinj : Function.Injective (pbAut Z) := fun u v huv => by
    have h1 := congrArg (pbAutInv Z) huv
    have hu : pbAutInv Z (pbAut Z u) = u := congrArg (fun g : Z.fst ⟶ Z.fst => g u) (pbAut_inv Z)
    have hv : pbAutInv Z (pbAut Z v) = v := congrArg (fun g : Z.fst ⟶ Z.fst => g v) (pbAut_inv Z)
    exact hu.symm.trans (h1.trans hv)
  have strip : ∀ (n : ℕ) (r : Polynomial k), r.natDegree ≤ n → r ≠ 0 →
      Polynomial.aeval (pbEnd Z) r = 0 →
      ∃ s : Polynomial k, s ≠ 0 ∧ s.coeff 0 ≠ 0 ∧
        Polynomial.aeval (pbEnd Z) s = 0 := by
    intro n
    induction n with
    | zero =>
      intro r hr hr0 hrz
      refine ⟨r, hr0, ?_, hrz⟩
      rw [Polynomial.eq_C_of_natDegree_le_zero hr] at hr0 ⊢
      simpa using hr0
    | succ n ih =>
      intro r hr hr0 hrz
      by_cases hc : r.coeff 0 = 0
      · have hsplit : Polynomial.X * r.divX = r := by
          simpa [hc] using Polynomial.X_mul_divX_add r
        have hd0 : r.divX ≠ 0 := fun h => hr0 (by rw [← hsplit, h, mul_zero])
        have hdeg : r.divX.natDegree ≤ n := by
          rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
        have hdz : Polynomial.aeval (pbEnd Z) r.divX = 0 := by
          rw [← hsplit, map_mul, Polynomial.aeval_X] at hrz
          refine LinearMap.ext fun v => hinj ?_
          have hrv := LinearMap.congr_fun hrz v
          simpa [Module.End.mul_eq_comp] using hrv
        exact ih r.divX hdeg hd0 hdz
      · exact ⟨r, hr0, hc, hrz⟩
  obtain ⟨s, hs0, hsc, hsz⟩ := strip q.natDegree q le_rfl hq0 hqZ
  have hslc : s.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hs0
  let s1 : Polynomial k := Polynomial.C s.leadingCoeff⁻¹ * s
  have hs1m : s1.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hslc]
  have hs1c : s1.coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero]
    exact mul_ne_zero (inv_ne_zero hslc) hsc
  let xm1 : Polynomial k := Polynomial.X - 1
  have hxm1m : xm1.Monic := Polynomial.monic_X_sub_C 1
  have hxm1d : xm1.natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have hxm1c : xm1.coeff 0 ≠ 0 := by simp [xm1]
  refine ⟨⟨s1 * xm1, hs1m.mul hxm1m, ?_, ?_⟩, ?_⟩
  · rw [hs1m.natDegree_mul hxm1m, hxm1d]; omega
  · rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hs1c hxm1c
  · simp [s1, map_mul, hsz]

private abbrev Rp {k : Type u} [Field k] (p : GoodPoly k) : Type u := AdjoinRoot p.1

private noncomputable def pMap (K : Type u) [Field K] {k : Type u} [Field k] [Algebra k K]
    (p : GoodPoly k) : Polynomial K := p.1.map (algebraMap k K)

private lemma pMap_monic (K : Type u) [Field K] {k : Type u} [Field k] [Algebra k K]
    (p : GoodPoly k) : (pMap K p).Monic := p.2.1.map (algebraMap k K)

private lemma pMap_natDegree (K : Type u) [Field K] {k : Type u} [Field k] [Algebra k K]
    (p : GoodPoly k) : (pMap K p).natDegree = p.1.natDegree :=
  p.2.1.natDegree_map (algebraMap k K)

private abbrev RpK (K : Type u) [Field K] {k : Type u} [Field k] [Algebra k K]
    (p : GoodPoly k) : Type u := AdjoinRoot (pMap K p)

private lemma aeval_pMap_eq {k K : Type u} [Field k] [Field K] [Algebra k K]
    {A : Type u} [Ring A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
    (a : A) (f : Polynomial k) :
    Polynomial.aeval a (f.map (algebraMap k K)) = Polynomial.aeval a f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [Polynomial.map_add, map_add, hf, hg]
  | monomial n c =>
    simp [Polynomial.map_monomial, Polynomial.aeval_monomial, ← IsScalarTower.algebraMap_apply]

private noncomputable def rpToRpK (K : Type u) [Field K] {k : Type u} [Field k] [Algebra k K]
    (p : GoodPoly k) : Rp p →ₐ[k] RpK K p :=
  AdjoinRoot.liftAlgHom p.1 (Algebra.ofId k (RpK K p)) (AdjoinRoot.root (pMap K p)) (by
    change Polynomial.aeval (AdjoinRoot.root (pMap K p)) p.1 = 0
    rw [← aeval_pMap_eq (K := K), ← pMap, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])

private noncomputable def rpEquiv {k : Type u} [Field k] (p : GoodPoly k) :
    Rp p ≃ₗ[k] (Fin p.1.natDegree → k) :=
  (AdjoinRoot.powerBasis p.2.1.ne_zero).basis.equivFun.trans
    (LinearEquiv.funCongrLeft k k (finCongr (AdjoinRoot.powerBasis_dim p.2.1.ne_zero).symm))

private noncomputable def rpEnd {k : Type u} [Field k] (p : GoodPoly k) (r : Rp p) :
    sv k p.1.natDegree ⟶ sv k p.1.natDegree :=
  (rpEquiv p).toLinearMap.comp ((Algebra.lmul k (Rp p) r).comp
    (rpEquiv p).symm.toLinearMap)

private lemma rpEnd_apply {k : Type u} [Field k] (p : GoodPoly k) (r : Rp p)
    (v : Fin p.1.natDegree → k) : rpEnd p r v = rpEquiv p (r * (rpEquiv p).symm v) := rfl

private lemma rpEnd_one {k : Type u} [Field k] (p : GoodPoly k) :
    rpEnd p 1 = 𝟙 (sv k p.1.natDegree) :=
  sv_hom_ext fun v i => by change rpEquiv p (1 * (rpEquiv p).symm v) i = v i; simp

private lemma rpEnd_zero {k : Type u} [Field k] (p : GoodPoly k) : rpEnd p 0 = 0 :=
  sv_hom_ext fun v i => by change rpEquiv p (0 * (rpEquiv p).symm v) i = 0; simp

private lemma rpEnd_add {k : Type u} [Field k] (p : GoodPoly k) (r s : Rp p) :
    rpEnd p (r + s) = rpEnd p r + rpEnd p s :=
  sv_hom_ext fun v i => by
    change rpEquiv p ((r + s) * (rpEquiv p).symm v) i = _; rw [add_mul, map_add]; rfl

private lemma rpEnd_smul {k : Type u} [Field k] (p : GoodPoly k) (c : k) (r : Rp p) :
    rpEnd p (c • r) = c • rpEnd p r :=
  sv_hom_ext fun v i => by
    change rpEquiv p ((c • r) * (rpEquiv p).symm v) i = _; rw [smul_mul_assoc, map_smul]; rfl

private lemma rpEnd_mul {k : Type u} [Field k] (p : GoodPoly k) (r s : Rp p) :
    rpEnd p (r * s) = rpEnd p r ≫ rpEnd p s :=
  sv_hom_ext fun v i => by
    change rpEquiv p ((r * s) * (rpEquiv p).symm v) i =
      rpEquiv p (s * (rpEquiv p).symm (rpEquiv p (r * (rpEquiv p).symm v))) i
    simp [mul_comm r s, mul_assoc]

private noncomputable def rpRootInv {k : Type u} [Field k] (p : GoodPoly k) : Rp p :=
  -(algebraMap k (Rp p) (p.1.coeff 0)⁻¹) * AdjoinRoot.mk p.1 p.1.divX

private lemma rpRoot_mul_inv {k : Type u} [Field k] (p : GoodPoly k) :
    AdjoinRoot.root p.1 * rpRootInv p = 1 := by
  have h0 : AdjoinRoot.mk p.1 (Polynomial.X * p.1.divX + Polynomial.C (p.1.coeff 0)) = 0 := by
    rw [Polynomial.X_mul_divX_add, AdjoinRoot.mk_self]
  rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, add_eq_zero_iff_eq_neg] at h0
  calc AdjoinRoot.root p.1 * rpRootInv p
      = -(algebraMap k (Rp p) (p.1.coeff 0)⁻¹) *
          (AdjoinRoot.root p.1 * AdjoinRoot.mk p.1 p.1.divX) := by simp only [rpRootInv]; ring
    _ = algebraMap k (Rp p) ((p.1.coeff 0)⁻¹ * p.1.coeff 0) := by
        rw [h0, mul_neg, neg_mul, neg_neg]
        exact (map_mul (algebraMap k (Rp p)) _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ p.2.2.2, map_one]

private noncomputable abbrev compObj {k : Type u} [Field k] (p : GoodPoly k) : PB k where
  fst := sv k p.1.natDegree
  snd := sv k p.1.natDegree
  iso :=
    { hom := (𝟙 _, rpEnd p (AdjoinRoot.root p.1))
      inv := (𝟙 _, rpEnd p (rpRootInv p))
      hom_inv_id := Prod.ext (Category.id_comp _)
        ((rpEnd_mul p _ _).symm.trans ((congrArg (rpEnd p) (rpRoot_mul_inv p)).trans (rpEnd_one p)))
      inv_hom_id := Prod.ext (Category.id_comp _)
        ((rpEnd_mul p _ _).symm.trans ((congrArg (rpEnd p)
          ((mul_comm _ _).trans (rpRoot_mul_inv p))).trans (rpEnd_one p))) }

private noncomputable def compEnd {k : Type u} [Field k] (p : GoodPoly k) (r : Rp p) :
    compObj p ⟶ compObj p where
  fst := rpEnd p r
  snd := rpEnd p r
  w := Prod.ext (by simp [compObj])
    (by change rpEnd p r ≫ rpEnd p (AdjoinRoot.root p.1) =
          rpEnd p (AdjoinRoot.root p.1) ≫ rpEnd p r
        rw [← rpEnd_mul, ← rpEnd_mul, mul_comm])

private lemma compEnd_one {k : Type u} [Field k] (p : GoodPoly k) :
    compEnd p 1 = 𝟙 (compObj p) := pbHom_ext (rpEnd_one p) (rpEnd_one p)

private lemma compEnd_zero {k : Type u} [Field k] (p : GoodPoly k) :
    compEnd p 0 = 0 := pbHom_ext (rpEnd_zero p) (rpEnd_zero p)

private lemma compEnd_add {k : Type u} [Field k] (p : GoodPoly k) (r s : Rp p) :
    compEnd p (r + s) = compEnd p r + compEnd p s := pbHom_ext (rpEnd_add p r s) (rpEnd_add p r s)

private lemma compEnd_smul {k : Type u} [Field k] (p : GoodPoly k) (c : k) (r : Rp p) :
    compEnd p (c • r) = c • compEnd p r := pbHom_ext (rpEnd_smul p c r) (rpEnd_smul p c r)

private lemma compEnd_mul {k : Type u} [Field k] (p : GoodPoly k) (r s : Rp p) :
    compEnd p (r * s) = compEnd p r ≫ compEnd p s := pbHom_ext (rpEnd_mul p r s) (rpEnd_mul p r s)

private noncomputable def rpQuot {k : Type u} [Field k] {p q : GoodPoly k} (h : p.1 ∣ q.1) :
    Rp q →ₐ[k] Rp p :=
  AdjoinRoot.liftAlgHom q.1 (Algebra.ofId k (Rp p)) (AdjoinRoot.root p.1) (by
    rcases h with ⟨t, ht⟩
    change Polynomial.aeval (AdjoinRoot.root p.1) q.1 = 0
    rw [ht, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul])

private lemma rpQuot_mk {k : Type u} [Field k] {p q : GoodPoly k} (h : p.1 ∣ q.1)
    (f : Polynomial k) : rpQuot h (AdjoinRoot.mk q.1 f) = AdjoinRoot.mk p.1 f := by
  rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply]
  simp [rpQuot, AdjoinRoot.aeval_eq]

private lemma rpQuot_surj {k : Type u} [Field k] {p q : GoodPoly k} (h : p.1 ∣ q.1) :
    Function.Surjective (rpQuot h) := fun x => by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x; exact ⟨AdjoinRoot.mk q.1 f, rpQuot_mk h f⟩

private lemma rpQuot_ker {k : Type u} [Field k] {p q : GoodPoly k} (h : p.1 ∣ q.1) (x : Rp q) :
    rpQuot h x = 0 ↔ ∃ y : Rp q, AdjoinRoot.mk q.1 p.1 * y = x := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [rpQuot_mk, AdjoinRoot.mk_eq_zero]
  refine ⟨fun ⟨t, ht⟩ => ⟨AdjoinRoot.mk q.1 t, by rw [← map_mul, ht]⟩, fun ⟨y, hy⟩ => ?_⟩
  obtain ⟨t, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [← map_mul, AdjoinRoot.mk_eq_mk] at hy
  rcases h with ⟨u, hu⟩; rcases hy with ⟨v, hv⟩
  rw [hu] at hv
  exact ⟨t - u * v, by linear_combination -hv⟩

private noncomputable def compQuot {k : Type u} [Field k] {p q : GoodPoly k} (h : p.1 ∣ q.1) :
    compObj q ⟶ compObj p :=
  let L : sv k q.1.natDegree ⟶ sv k p.1.natDegree :=
    (rpEquiv p).toLinearMap.comp ((rpQuot h).toLinearMap.comp (rpEquiv q).symm.toLinearMap)
  have hL : ∀ v, L v = rpEquiv p (rpQuot h ((rpEquiv q).symm v)) := fun _ => rfl
  have hw2 : L ≫ rpEnd p (AdjoinRoot.root p.1) = rpEnd q (AdjoinRoot.root q.1) ≫ L :=
    sv_hom_ext fun v i => by
      change rpEnd p (AdjoinRoot.root p.1) (L v) i = L (rpEnd q (AdjoinRoot.root q.1) v) i
      rw [hL, rpEnd_apply, rpEnd_apply, hL, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, map_mul (rpQuot h)]
      simp [rpQuot]
  { fst := L
    snd := L
    w := Prod.ext ((Category.comp_id L).trans (Category.id_comp L).symm) hw2 }

private lemma compQuot_fst {k : Type u} [Field k] {p q : GoodPoly k} (h : p.1 ∣ q.1)
    (v : Fin q.1.natDegree → k) :
    (compQuot h).fst v = rpEquiv p (rpQuot h ((rpEquiv q).symm v)) := rfl

private lemma compQuot_comp {k : Type u} [Field k] {p q r : GoodPoly k}
    (hpq : p.1 ∣ q.1) (hqr : q.1 ∣ r.1) :
    compQuot hqr ≫ compQuot hpq = compQuot (dvd_trans hpq hqr) := by
  have heq : (rpQuot hpq).comp (rpQuot hqr) = rpQuot (dvd_trans hpq hqr) :=
    AdjoinRoot.algHom_ext (by simp [rpQuot])
  have hf : (compQuot hqr).fst ≫ (compQuot hpq).fst = (compQuot (dvd_trans hpq hqr)).fst :=
    sv_hom_ext fun v i => by
      change (compQuot hpq).fst ((compQuot hqr).fst v) i = (compQuot (dvd_trans hpq hqr)).fst v i
      rw [compQuot_fst, compQuot_fst, compQuot_fst, LinearEquiv.symm_apply_apply,
        ← AlgHom.comp_apply, heq]
  exact pbHom_ext hf hf

private lemma compEnd_compQuot {k : Type u} [Field k] {p q : GoodPoly k} (h : p.1 ∣ q.1)
    (x : Rp q) : compEnd q x ≫ compQuot h = compQuot h ≫ compEnd p (rpQuot h x) := by
  have hf : (compEnd q x).fst ≫ (compQuot h).fst =
      (compQuot h).fst ≫ (compEnd p (rpQuot h x)).fst :=
    sv_hom_ext fun v i => by
      change (compQuot h).fst (rpEnd q x v) i = rpEnd p (rpQuot h x) ((compQuot h).fst v) i
      rw [rpEnd_apply, compQuot_fst, rpEnd_apply, compQuot_fst, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, map_mul]
  exact pbHom_ext hf hf

private lemma compQuot_w {k : Type u} [Field k] {p q : GoodPoly k} (h : p.1 ∣ q.1) :
    compEnd q (AdjoinRoot.mk q.1 p.1) ≫ compQuot h = 0 := by
  rw [compEnd_compQuot, rpQuot_mk, AdjoinRoot.mk_self, compEnd_zero, comp_zero]

private noncomputable def pbCokernelOfFst {F : Type u} [Field F] {X Y Q : PB F}
    (f : X ⟶ Y) (π : Y ⟶ Q) (hw : f ≫ π = 0)
    (hsurj : Function.Surjective π.fst) (hexact : ∀ y, π.fst y = 0 → ∃ x, f.fst x = y) :
    IsColimit (CokernelCofork.ofπ π hw) := by
  have hdesc1 : ∀ {Z : SVect F} (g : Y.fst ⟶ Z), f.fst ≫ g = 0 →
      ∃! d : Q.fst ⟶ Z, π.fst ≫ d = g := fun {Z} g hg => by
    have hwd : ∀ y, g (hsurj (π.fst y)).choose = g y := fun y => by
      obtain ⟨x, hx⟩ := hexact ((hsurj (π.fst y)).choose - y)
        (by rw [map_sub, (hsurj _).choose_spec, sub_self])
      have h0 : g (f.fst x) = 0 := congrArg (fun m : X.fst ⟶ Z => m x) hg
      rw [hx, map_sub, sub_eq_zero] at h0; exact h0
    let d : Q.fst ⟶ Z :=
      { toFun := fun q => g (hsurj q).choose
        map_add' := fun q1 q2 => by
          obtain ⟨y1, rfl⟩ := hsurj q1; obtain ⟨y2, rfl⟩ := hsurj q2
          rw [← map_add, hwd, hwd, hwd, map_add]
        map_smul' := fun r q => by
          obtain ⟨y, rfl⟩ := hsurj q
          rw [← map_smul, hwd, hwd, map_smul]; rfl }
    refine ⟨d, sv_hom_ext fun y i => congrFun (hwd y) i, fun d' hd' => sv_hom_ext fun q i => ?_⟩
    have := congrArg (fun m : Y.fst ⟶ Z => m (hsurj q).choose) hd'
    change d' (π.fst (hsurj q).choose) = g (hsurj q).choose at this
    rw [(hsurj q).choose_spec] at this; exact congrFun this i
  have hEpi : Epi π.fst := (sv_epi_iff_surj π.fst).mpr hsurj
  let y1 : Y.fst ⟶ Y.snd := Y.iso.hom.1
  let yi1 : Y.snd ⟶ Y.fst := Y.iso.inv.1
  let q1 : Q.fst ⟶ Q.snd := Q.iso.hom.1
  let qi1 : Q.snd ⟶ Q.fst := Q.iso.inv.1
  have hpw : π.fst ≫ q1 = y1 ≫ π.snd := congrArg Prod.fst π.w
  have ha : q1 ≫ qi1 = 𝟙 Q.fst := congrArg Prod.fst Q.iso.hom_inv_id
  have hai : qi1 ≫ q1 = 𝟙 Q.snd := congrArg Prod.fst Q.iso.inv_hom_id
  have hb : yi1 ≫ y1 = 𝟙 Y.snd := congrArg Prod.fst Y.iso.inv_hom_id
  have mkD2 : ∀ {W : PB F} (g : Y ⟶ W) (d1 : Q.fst ⟶ W.fst), π.fst ≫ d1 = g.fst →
      π.snd ≫ (qi1 ≫ d1 ≫ (W.iso.hom.1 : W.fst ⟶ W.snd)) = g.snd := fun {W} g d1 hd1 => by
    let w1 : W.fst ⟶ W.snd := W.iso.hom.1
    have hsw : g.fst ≫ w1 = y1 ≫ g.snd := congrArg Prod.fst g.w
    have h1 : y1 ≫ π.snd ≫ qi1 ≫ d1 ≫ w1 = y1 ≫ g.snd := by
      rw [← Category.assoc y1, ← hpw, Category.assoc, ← Category.assoc q1, ha,
        Category.id_comp, ← Category.assoc, hd1, hsw]
    have h2 := congrArg (yi1 ≫ ·) h1
    rw [← Category.assoc yi1, ← Category.assoc yi1, hb, Category.id_comp, Category.id_comp] at h2
    exact h2
  let liftD1 {W : PB F} (g : Y ⟶ W) (hg : f ≫ g = 0) : Q.fst ⟶ W.fst :=
    (hdesc1 g.fst (congrArg CatPullbackHom.fst hg)).choose
  have liftD1_fac : ∀ {W : PB F} (g : Y ⟶ W) (hg : f ≫ g = 0), π.fst ≫ liftD1 g hg = g.fst :=
    fun g hg => (hdesc1 g.fst (congrArg CatPullbackHom.fst hg)).choose_spec.1
  have liftD1_uniq : ∀ {W : PB F} (g : Y ⟶ W) (hg : f ≫ g = 0) (m1 : Q.fst ⟶ W.fst),
      π.fst ≫ m1 = g.fst → m1 = liftD1 g hg :=
    fun g hg m1 hm1 => (hdesc1 g.fst (congrArg CatPullbackHom.fst hg)).choose_spec.2 m1 hm1
  exact Classical.choice ⟨Cofork.IsColimit.mk (CokernelCofork.ofπ π hw)
    (fun s =>
      let d1 : Q.fst ⟶ s.pt.fst := liftD1 s.π (CokernelCofork.condition s)
      have hd1 : π.fst ≫ d1 = s.π.fst := liftD1_fac s.π (CokernelCofork.condition s)
      let s1 : s.pt.fst ⟶ s.pt.snd := s.pt.iso.hom.1
      let d2 : Q.snd ⟶ s.pt.snd := qi1 ≫ d1 ≫ s1
      have hd2 : π.snd ≫ d2 = s.π.snd := mkD2 s.π d1 hd1
      have hw1 : d1 ≫ s1 = q1 ≫ d2 := by
        change d1 ≫ s1 = q1 ≫ qi1 ≫ d1 ≫ s1
        rw [← Category.assoc q1, ha, Category.id_comp]
      have hs2 : s.π.fst ≫ s.pt.iso.hom.2 = Y.iso.hom.2 ≫ s.π.snd := congrArg Prod.snd s.π.w
      have hp2 : π.fst ≫ Q.iso.hom.2 = Y.iso.hom.2 ≫ π.snd := congrArg Prod.snd π.w
      ⟨d1, d2, Prod.ext hw1 (sq_epi hEpi hd1 hd2 hs2 hp2)⟩)
    (fun s => pbHom_ext (liftD1_fac s.π (CokernelCofork.condition s))
      (mkD2 s.π _ (liftD1_fac s.π (CokernelCofork.condition s))))
    (fun s m hm => by
      have hm1 : m.fst = liftD1 s.π (CokernelCofork.condition s) :=
        liftD1_uniq s.π (CokernelCofork.condition s) m.fst (congrArg CatPullbackHom.fst hm)
      let s1 : s.pt.fst ⟶ s.pt.snd := s.pt.iso.hom.1
      have hmw : m.fst ≫ s1 = q1 ≫ m.snd := congrArg Prod.fst m.w
      have hm2 : m.snd = qi1 ≫ liftD1 s.π (CokernelCofork.condition s) ≫ s1 := by
        rw [← hm1, hmw, ← Category.assoc qi1, hai, Category.id_comp]
      exact pbHom_ext hm1 hm2)⟩

private noncomputable def compQuotIsCokernel {k : Type u} [Field k] {p q : GoodPoly k}
    (h : p.1 ∣ q.1) : IsColimit (CokernelCofork.ofπ (compQuot h) (compQuot_w h)) :=
  pbCokernelOfFst _ _ (compQuot_w h)
    (fun v => by
      obtain ⟨y, hy⟩ := rpQuot_surj h ((rpEquiv p).symm v)
      refine ⟨rpEquiv q y, ?_⟩
      rw [compQuot_fst, LinearEquiv.symm_apply_apply, hy, LinearEquiv.apply_symm_apply])
    (fun v hv => by
      rw [compQuot_fst] at hv
      have h0 : rpQuot h ((rpEquiv q).symm v) = 0 :=
        (rpEquiv p).injective (hv.trans (map_zero (rpEquiv p)).symm)
      obtain ⟨z, hz⟩ := (rpQuot_ker h _).mp h0
      refine ⟨rpEquiv q z, ?_⟩
      change rpEnd q (AdjoinRoot.mk q.1 p.1) (rpEquiv q z) = v
      rw [rpEnd_apply, LinearEquiv.symm_apply_apply, hz, LinearEquiv.apply_symm_apply])

/-! ### `RpK`-action and finite free presentations -/

private def KillBy {k K : Type u} [Field k] [Field K] [Algebra k K]
    (p : GoodPoly k) (Z : PB K) : Prop :=
  Polynomial.aeval (pbEnd Z) p.1 = 0

private noncomputable def zAct {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : PB K} (hZ : KillBy p Z) :
    RpK K p →ₐ[K] Module.End K (Fin Z.fst.dim → K) :=
  Ideal.Quotient.liftₐ (Ideal.span {pMap K p}) (Polynomial.aeval (pbEnd Z)) (fun g hg => by
    rw [Ideal.mem_span_singleton] at hg
    rcases hg with ⟨t, rfl⟩
    have hp : Polynomial.aeval (pbEnd Z) (pMap K p) = 0 := (aeval_pMap_eq (pbEnd Z) p.1).trans hZ
    rw [map_mul, hp, zero_mul])

private lemma zAct_mk {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : PB K} (hZ : KillBy p Z) (g : Polynomial K) :
    zAct hZ (AdjoinRoot.mk (pMap K p) g) = Polynomial.aeval (pbEnd Z) g := rfl

private lemma zAct_root {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : PB K} (hZ : KillBy p Z) :
    zAct hZ (AdjoinRoot.root (pMap K p)) = pbEnd Z := Polynomial.aeval_X (pbEnd Z)

private lemma zAct_comm {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z Z' : PB K} (hZ : KillBy p Z) (hZ' : KillBy p Z')
    (f : Z ⟶ Z') (r : RpK K p) (v : Fin Z.fst.dim → K) :
    f.fst (zAct hZ r v) = zAct hZ' r (f.fst v) := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective r
  rw [zAct_mk, zAct_mk]
  induction g using Polynomial.induction_on' with
  | add g1 g2 h1 h2 => simp [map_add, h1, h2]
  | monomial n c =>
    have hpow : ∀ m : ℕ, f.fst ((pbEnd Z ^ m) v) = (pbEnd Z' ^ m) (f.fst v) := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          LinearMap.comp_apply, LinearMap.comp_apply, ← ih]
        exact congrArg (fun g : Z.fst ⟶ Z'.fst => g ((pbEnd Z ^ m) v)) (pbAut_comm f)
    have h1 : ((Polynomial.aeval (pbEnd Z) (Polynomial.monomial n c)) v) =
        c • (pbEnd Z ^ n) v := by rw [Polynomial.aeval_monomial]; rfl
    have h2 : ((Polynomial.aeval (pbEnd Z') (Polynomial.monomial n c)) (f.fst v)) =
        c • (pbEnd Z' ^ n) (f.fst v) := by rw [Polynomial.aeval_monomial]; rfl
    let fL : (Fin Z.fst.dim → K) →ₗ[K] (Fin Z'.fst.dim → K) := f.fst
    have hsm : f.fst (c • (pbEnd Z ^ n) v) = c • f.fst ((pbEnd Z ^ n) v) := map_smul fL c _
    exact (congrArg f.fst h1).trans (hsm.trans ((congrArg (c • ·) (hpow n)).trans h2.symm))

private lemma killBy_of_dvd {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p q : GoodPoly k} (h : p.1 ∣ q.1) {Z : PB K} (hZ : KillBy p Z) : KillBy q Z := by
  rcases h with ⟨t, ht⟩
  change Polynomial.aeval (pbEnd Z) q.1 = 0
  rw [ht, map_mul, show Polynomial.aeval (pbEnd Z) p.1 = 0 from hZ, zero_mul]

private noncomputable def rpQuotK (K : Type u) [Field K] {k : Type u} [Field k] [Algebra k K]
    {p q : GoodPoly k} (h : p.1 ∣ q.1) : RpK K q →ₐ[K] RpK K p :=
  AdjoinRoot.liftAlgHom (pMap K q) (Algebra.ofId K _) (AdjoinRoot.root (pMap K p)) (by
    rcases h with ⟨t, ht⟩
    change Polynomial.aeval (AdjoinRoot.root (pMap K p)) (q.1.map (algebraMap k K)) = 0
    rw [ht, Polynomial.map_mul, map_mul, ← pMap, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      zero_mul])

private lemma rpQuotK_mk (K : Type u) [Field K] {k : Type u} [Field k] [Algebra k K]
    {p q : GoodPoly k} (h : p.1 ∣ q.1) (f : Polynomial K) :
    rpQuotK K h (AdjoinRoot.mk (pMap K q) f) = AdjoinRoot.mk (pMap K p) f := by
  rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply]
  simp [rpQuotK, AdjoinRoot.aeval_eq]

private lemma rpQuotK_surj (K : Type u) [Field K] {k : Type u} [Field k] [Algebra k K]
    {p q : GoodPoly k} (h : p.1 ∣ q.1) : Function.Surjective (rpQuotK K h) := fun x => by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x; exact ⟨AdjoinRoot.mk (pMap K q) f,
    rpQuotK_mk K h f⟩

private lemma rpQuotK_ker (K : Type u) [Field K] {k : Type u} [Field k] [Algebra k K]
    {p q : GoodPoly k} (h : p.1 ∣ q.1) (x : RpK K q) :
    rpQuotK K h x = 0 ↔ ∃ y : RpK K q, AdjoinRoot.mk (pMap K q) (pMap K p) * y = x := by
  have hdvd : pMap K p ∣ pMap K q := by
    rcases h with ⟨t, ht⟩
    exact ⟨t.map (algebraMap k K), by simp [pMap, ht, Polynomial.map_mul]⟩
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [rpQuotK_mk, AdjoinRoot.mk_eq_zero]
  refine ⟨fun ⟨t, ht⟩ => ⟨AdjoinRoot.mk (pMap K q) t, by rw [← map_mul, ht]⟩, fun ⟨y, hy⟩ => ?_⟩
  obtain ⟨t, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [← map_mul, AdjoinRoot.mk_eq_mk] at hy
  rcases hdvd with ⟨u, hu⟩; rcases hy with ⟨v, hv⟩
  rw [hu] at hv; exact ⟨t - u * v, by linear_combination -hv⟩

private lemma zAct_quotK {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p q : GoodPoly k} (h : p.1 ∣ q.1) {Z : PB K} (hZ : KillBy p Z) (r : RpK K q) :
    zAct (killBy_of_dvd h hZ) r = zAct hZ (rpQuotK K h r) :=
  congrArg (· r) (AdjoinRoot.algHom_ext (by simp [zAct_root, rpQuotK]) :
    zAct (killBy_of_dvd h hZ) = (zAct hZ).comp (rpQuotK K h))

private structure FPres {k K : Type u} [Field k] [Field K] [Algebra k K]
    (p : GoodPoly k) (Z : PB K) (hZ : KillBy p Z) where
  m : ℕ
  n : ℕ
  A : Fin m → Fin n → RpK K p
  gen : Fin n → (Fin Z.fst.dim → K)
  surj : ∀ v : Fin Z.fst.dim → K, ∃ u : Fin n → RpK K p, ∑ j, zAct hZ (u j) (gen j) = v
  rel_zero : ∀ l : Fin m, ∑ j, zAct hZ (A l j) (gen j) = 0
  exact : ∀ u : Fin n → RpK K p, ∑ j, zAct hZ (u j) (gen j) = 0 →
    ∃ w : Fin m → RpK K p, ∀ j, ∑ l, w l * A l j = u j

private noncomputable def FPres.pi {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ)
    (u : Fin P.n → RpK K p) : Fin Z.fst.dim → K :=
  ∑ j : Fin P.n, zAct hZ (u j) (P.gen j)

private lemma FPres.pi_add {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ)
    (u v : Fin P.n → RpK K p) : P.pi (u + v) = P.pi u + P.pi v := by
  simp [FPres.pi, map_add, Finset.sum_add_distrib]

private lemma FPres.pi_sub {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ)
    (u v : Fin P.n → RpK K p) : P.pi (u - v) = P.pi u - P.pi v := by
  simp [FPres.pi, map_sub, Finset.sum_sub_distrib]

private lemma FPres.pi_mul {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ)
    (r : RpK K p) (u : Fin P.n → RpK K p) :
    P.pi (fun j => r * u j) = zAct hZ r (P.pi u) := by
  simp [FPres.pi, map_mul, map_sum, Module.End.mul_eq_comp]

private lemma zAct_one {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : PB K} (hZ : KillBy p Z) (v : Fin Z.fst.dim → K) :
    zAct hZ 1 v = v := by rw [map_one]; rfl

private lemma zAct_alg {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : PB K} (hZ : KillBy p Z) (c : K) (v : Fin Z.fst.dim → K) :
    zAct hZ (algebraMap K (RpK K p) c) v = c • v := by rw [AlgHom.commutes]; rfl

private lemma FPres.pi_single {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ) (j : Fin P.n) :
    P.pi (Pi.single j 1) = P.gen j := by
  rw [FPres.pi, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, zAct_one]
  · intro j' _ hne; rw [Pi.single_eq_of_ne hne, map_zero]; rfl
  · intro h'; exact (h' (Finset.mem_univ j)).elim

private noncomputable def stdPres {k K : Type u} [Field k] [Field K] [Algebra k K]
    (p : GoodPoly k) (Z : PB K) (hZ : KillBy p Z) : FPres p Z hZ := by
  have : Module.Finite K (RpK K p) := (AdjoinRoot.powerBasis (pMap_monic K p).ne_zero).finite
  let piL : (Fin Z.fst.dim → RpK K p) →ₗ[K] (Fin Z.fst.dim → K) :=
    { toFun := fun u => ∑ j : Fin Z.fst.dim, zAct hZ (u j) (Pi.single j 1)
      map_add' := fun _ _ => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [map_smul, Finset.smul_sum] }
  let kerS := LinearMap.ker piL
  let b := Module.finBasis K kerS
  exact
    { m := Module.finrank K kerS
      n := Z.fst.dim
      A := fun l j => (b l).1 j
      gen := fun j => Pi.single j 1
      surj := fun v => ⟨fun j => algebraMap K (RpK K p) (v j), funext fun i => by
        simp_rw [zAct_alg]
        simp [Finset.sum_apply, Pi.single_apply]⟩
      rel_zero := fun l => (b l).2
      exact := fun u hu =>
        ⟨fun l => algebraMap K (RpK K p) (b.repr ⟨u, hu⟩ l), fun j => by
          have hb := congrFun (congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)) j
          rw [Submodule.coe_sum, Finset.sum_apply] at hb
          simpa only [SetLike.val_smul, Pi.smul_apply, Algebra.smul_def] using hb⟩ }

private noncomputable def resA {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p q : GoodPoly k} (h : p.1 ∣ q.1) {Z : PB K} {hZ : KillBy p Z}
    (P : FPres p Z hZ) : Fin (P.m + P.n) → Fin P.n → RpK K q :=
  fun idx j => match (finSumFinEquiv : Fin P.m ⊕ Fin P.n ≃ Fin (P.m + P.n)).symm idx with
    | Sum.inl l => (rpQuotK_surj K h (P.A l j)).choose
    | Sum.inr j0 => if j0 = j then AdjoinRoot.mk (pMap K q) (pMap K p) else 0

private noncomputable abbrev resPres {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p q : GoodPoly k} (h : p.1 ∣ q.1) {Z : PB K} {hZ : KillBy p Z}
    (P : FPres p Z hZ) : FPres q Z (killBy_of_dvd h hZ) :=
  let liftR (x : RpK K p) : RpK K q := (rpQuotK_surj K h x).choose
  have hlift : ∀ x : RpK K p, rpQuotK K h (liftR x) = x :=
    fun x => (rpQuotK_surj K h x).choose_spec
  let e : Fin P.m ⊕ Fin P.n ≃ Fin (P.m + P.n) := finSumFinEquiv
  let pEl : RpK K q := AdjoinRoot.mk (pMap K q) (pMap K p)
  { m := P.m + P.n
    n := P.n
    A := resA h P
    gen := P.gen
    surj := fun v => by
      obtain ⟨u, hu⟩ := P.surj v
      refine ⟨fun j => liftR (u j), ?_⟩
      simp_rw [zAct_quotK h hZ, hlift]; exact hu
    rel_zero := fun idx => by
      dsimp only [resA]
      rcases hidx : finSumFinEquiv.symm idx with l | j0
      · simp_rw [zAct_quotK h hZ, (rpQuotK_surj K h _).choose_spec]; exact P.rel_zero l
      · simp_rw [zAct_quotK h hZ]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hjj : j0 = j
        · subst hjj
          rw [if_pos rfl, (rpQuotK_ker K h pEl).mpr ⟨1, mul_one _⟩]
          simp only [map_zero, LinearMap.zero_apply]
        · rw [if_neg hjj]; simp only [map_zero, LinearMap.zero_apply]
    exact := fun u hu => by
      simp_rw [zAct_quotK h hZ] at hu
      obtain ⟨w, hw⟩ := P.exact (fun j => rpQuotK K h (u j)) hu
      have hrem : ∀ j, ∃ y : RpK K q, pEl * y = u j - ∑ l, liftR (w l) * liftR (P.A l j) :=
        fun j => (rpQuotK_ker K h _).mp
          (by simp [map_sub, map_sum, map_mul, hlift, hw j])
      refine ⟨fun idx => Sum.elim (fun l => liftR (w l)) (fun j0 => (hrem j0).choose)
        (finSumFinEquiv.symm idx), fun j => ?_⟩
      dsimp only [resA]
      rw [← (finSumFinEquiv : Fin P.m ⊕ Fin P.n ≃ Fin (P.m + P.n)).sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      have h2 : (∑ j0 : Fin P.n, (hrem j0).choose * if j0 = j then pEl else 0) =
          pEl * (hrem j).choose := by
        rw [Finset.sum_eq_single j]
        · rw [if_pos rfl, mul_comm]
        · intro j0 _ hne; rw [if_neg hne, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ j)).elim
      change (∑ l, liftR (w l) * liftR (P.A l j)) +
        (∑ j0, (hrem j0).choose * if j0 = j then pEl else 0) = u j
      rw [h2, (hrem j).choose_spec, add_sub_cancel] }

/-! ### Evaluation of free presentations in a target category `E` -/

private def kSc (K : Type u) [Field K] (c : K) : sv K 1 ⟶ sv K 1 :=
  { toFun := fun v => c • v, map_add' := fun _ _ => smul_add c _ _,
    map_smul' := fun r u => by simp [smul_comm c r u] }

private lemma kSc_one (K : Type u) [Field K] : kSc K 1 = 𝟙 (sv K 1) :=
  sv_hom_ext fun v i => one_mul (v i)

private lemma kSc_zero (K : Type u) [Field K] : kSc K 0 = 0 :=
  sv_hom_ext fun v i => zero_mul (v i)

private lemma kSc_add (K : Type u) [Field K] (c d : K) : kSc K (c + d) = kSc K c + kSc K d :=
  sv_hom_ext fun v i => add_mul c d (v i)

private lemma kSc_mul (K : Type u) [Field K] (c d : K) : kSc K (c * d) = kSc K c ≫ kSc K d :=
  sv_hom_ext fun v i => by change (c * d) * v i = d * (c * v i); ring

private lemma kSc_alg (k K : Type u) [Field k] [Field K] [Algebra k K] (a : k) :
    kSc K (algebraMap k K a) = a • 𝟙 (sv K 1) := rfl

private noncomputable def rhoAlg {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k) :
    RpK K p →+* End (F.obj (compObj p, sv K 1)) :=
  let X0 := compObj p
  let U0 := sv K 1
  have haR : (Prod.sectR X0 (SVect K) ⋙ F).Additive := (hF.1 X0).1
  have haL : (Prod.sectL (PB k) U0 ⋙ F).Additive := (hF.2 U0).1
  let φK : K →+* End (F.obj (X0, U0)) :=
    { toFun := fun c => F.map ((𝟙 X0, kSc K c) : (X0, U0) ⟶ (X0, U0))
      map_one' := by rw [kSc_one]; exact F.map_id _
      map_mul' := fun c d => by
        change F.map ((𝟙 X0, kSc K (c * d)) : (X0, U0) ⟶ (X0, U0)) =
          F.map ((𝟙 X0, kSc K d) : (X0, U0) ⟶ (X0, U0)) ≫ F.map (𝟙 X0, kSc K c)
        rw [← F.map_comp, mul_comm c d, kSc_mul]
        exact congrArg F.map (prodHom_ext (Category.id_comp _).symm rfl)
      map_zero' := by rw [kSc_zero]; exact rb_snd_zero hF X0 U0 U0
      map_add' := fun c d => by
        rw [kSc_add]; exact (Prod.sectR X0 (SVect K) ⋙ F).map_add }
  let xEl : End (F.obj (X0, U0)) :=
    F.map ((compEnd p (AdjoinRoot.root p.1), 𝟙 U0) : (X0, U0) ⟶ (X0, U0))
  have hcomm : ∀ c : K, Commute (φK c) xEl := fun c =>
    show F.map ((compEnd p (AdjoinRoot.root p.1), 𝟙 U0) : (X0, U0) ⟶ (X0, U0)) ≫
        F.map ((𝟙 X0, kSc K c) : (X0, U0) ⟶ (X0, U0)) =
      F.map ((𝟙 X0, kSc K c) : (X0, U0) ⟶ (X0, U0)) ≫
        F.map ((compEnd p (AdjoinRoot.root p.1), 𝟙 U0) : (X0, U0) ⟶ (X0, U0)) by
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map (prodHom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  let ev : Polynomial K →+* End (F.obj (X0, U0)) := Polynomial.eval₂RingHom' φK xEl hcomm
  have hpow : ∀ n : ℕ, xEl ^ n =
      F.map ((compEnd p (AdjoinRoot.root p.1 ^ n), 𝟙 U0) : (X0, U0) ⟶ (X0, U0)) := fun n => by
    induction n with
    | zero =>
      change 𝟙 _ = F.map ((compEnd p 1, 𝟙 U0) : (X0, U0) ⟶ (X0, U0))
      rw [compEnd_one]; exact (F.map_id (X0, U0)).symm
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, End.mul_def, ← F.map_comp, mul_comm (AdjoinRoot.root p.1 ^ n),
        compEnd_mul]
      exact congrArg F.map (prodHom_ext rfl (Category.id_comp _).symm)
  have hkill : ev (pMap K p) = 0 := by
    have hfk : ∀ f : Polynomial k, Polynomial.eval₂ φK xEl (f.map (algebraMap k K)) =
        F.map ((compEnd p (AdjoinRoot.mk p.1 f), 𝟙 U0) : (X0, U0) ⟶ (X0, U0)) := fun f => by
      induction f using Polynomial.induction_on' with
      | add f g hf hg =>
        rw [Polynomial.map_add, Polynomial.eval₂_add, hf, hg, map_add, compEnd_add]
        exact (Prod.sectL (PB k) U0 ⋙ F).map_add.symm
      | monomial n a =>
        rw [Polynomial.map_monomial, Polynomial.eval₂_monomial, hpow n, End.mul_def]
        change F.map ((compEnd p (AdjoinRoot.root p.1 ^ n), 𝟙 U0) : (X0, U0) ⟶ (X0, U0)) ≫
          F.map ((𝟙 X0, kSc K (algebraMap k K a)) : (X0, U0) ⟶ (X0, U0)) = _
        have hid : F.map ((𝟙 X0, 𝟙 U0) : (X0, U0) ⟶ (X0, U0)) = 𝟙 (F.obj (X0, U0)) :=
          F.map_id (X0, U0)
        rw [kSc_alg, rb_snd_smul hF, hid, Linear.comp_smul, Category.comp_id,
          ← rb_fst_smul hF, ← compEnd_smul]
        refine congrArg (fun r => F.map ((compEnd p r, 𝟙 U0) : (X0, U0) ⟶ (X0, U0))) ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
          AdjoinRoot.mk_X]
        exact (Algebra.smul_def a (AdjoinRoot.root p.1 ^ n))
    change Polynomial.eval₂ φK xEl (pMap K p) = 0
    rw [pMap, hfk p.1, AdjoinRoot.mk_self, compEnd_zero, rb_fst_zero hF]
  Ideal.Quotient.lift (Ideal.span {pMap K p}) ev (fun g hg => by
    rw [Ideal.mem_span_singleton] at hg
    rcases hg with ⟨t, rfl⟩
    rw [map_mul, hkill, zero_mul])

private lemma rhoAlg_mul {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k) (r s : RpK K p) :
    (rhoAlg hF p (r * s) : F.obj (compObj p, sv K 1) ⟶ F.obj (compObj p, sv K 1)) =
      rhoAlg hF p r ≫ rhoAlg hF p s := by
  rw [mul_comm r s, map_mul]; rfl

private lemma rhoAlg_K {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k) (c : K) :
    (rhoAlg hF p (algebraMap K (RpK K p) c) :
        F.obj (compObj p, sv K 1) ⟶ F.obj (compObj p, sv K 1)) =
      F.map ((𝟙 (compObj p), kSc K c) : (compObj p, sv K 1) ⟶ (compObj p, sv K 1)) := by
  change Polynomial.eval₂ _ _ (Polynomial.C c) = _
  exact Polynomial.eval₂_C _ _

private lemma rhoAlg_root {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k) :
    (rhoAlg hF p (AdjoinRoot.root (pMap K p)) :
        F.obj (compObj p, sv K 1) ⟶ F.obj (compObj p, sv K 1)) =
      F.map ((compEnd p (AdjoinRoot.root p.1), 𝟙 (sv K 1)) :
        (compObj p, sv K 1) ⟶ (compObj p, sv K 1)) := by
  change Polynomial.eval₂ _ _ Polynomial.X = _
  exact Polynomial.eval₂_X _ _

private lemma rhoAlg_k_smul {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k)
    (c : k) (r : RpK K p) :
    (rhoAlg hF p (algebraMap k K c • r) :
        F.obj (compObj p, sv K 1) ⟶ F.obj (compObj p, sv K 1)) =
      c • (rhoAlg hF p r : F.obj (compObj p, sv K 1) ⟶ F.obj (compObj p, sv K 1)) := by
  have hid : F.map ((𝟙 (compObj p), 𝟙 (sv K 1)) : (compObj p, sv K 1) ⟶ (compObj p, sv K 1)) =
      𝟙 (F.obj (compObj p, sv K 1)) := F.map_id _
  rw [Algebra.smul_def, rhoAlg_mul, rhoAlg_K, kSc_alg, rb_snd_smul hF, hid,
    Linear.smul_comp, Category.id_comp]

private lemma rhoAlg_rp {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k) (r : Rp p) :
    (rhoAlg hF p (rpToRpK K p r) :
        F.obj (compObj p, sv K 1) ⟶ F.obj (compObj p, sv K 1)) =
      F.map ((compEnd p r, 𝟙 (sv K 1)) : (compObj p, sv K 1) ⟶ (compObj p, sv K 1)) := by
  have haL : (Prod.sectL (PB k) (sv K 1) ⋙ F).Additive := (hF.2 (sv K 1)).1
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, map_add, compEnd_add]
    exact (congrArg₂ (· + ·) hf hg).trans (Prod.sectL (PB k) (sv K 1) ⋙ F).map_add.symm
  | monomial n a =>
    have hsm : AdjoinRoot.mk p.1 (Polynomial.monomial n a) = a • AdjoinRoot.root p.1 ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact (Algebra.smul_def a (AdjoinRoot.root p.1 ^ n)).symm
    rw [hsm, map_smul, ← IsScalarTower.algebraMap_smul K a, rhoAlg_k_smul,
      compEnd_smul, rb_fst_smul hF]; clear hsm
    congr 1
    induction n with
    | zero =>
      simp only [pow_zero, map_one, compEnd_one]
      exact (F.map_id (compObj p, sv K 1)).symm
    | succ n ih =>
      have hx : rpToRpK K p (AdjoinRoot.root p.1) = AdjoinRoot.root (pMap K p) := by simp [rpToRpK]
      rw [pow_succ, map_mul, rhoAlg_mul, ih, hx, rhoAlg_root, compEnd_mul, ← F.map_comp]
      exact congrArg F.map (prodHom_ext rfl (Category.id_comp _).symm)

private lemma rhoAlg_quot_comm {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p q : GoodPoly k} (h : p.1 ∣ q.1)
    (r : RpK K q) :
    rhoAlg hF q r ≫ F.map ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1)) =
      F.map ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1)) ≫
        rhoAlg hF p (rpQuotK K h r) := by
  let qm := F.map ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1))
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add]
    exact (Preadditive.add_comp _ _ _ _ _ qm).trans
      ((congrArg₂ (· + ·) hf hg).trans (Preadditive.comp_add _ _ _ qm _ _).symm)
  | monomial n c =>
    have hsm : AdjoinRoot.mk (pMap K q) (Polynomial.monomial n c) =
        algebraMap K (RpK K q) c * AdjoinRoot.root (pMap K q) ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rfl
    rw [hsm, map_mul (rpQuotK K h), map_pow (rpQuotK K h), AlgHom.commutes, rhoAlg_mul,
      rhoAlg_mul, Category.assoc]
    have hc : rhoAlg hF q (algebraMap K (RpK K q) c) ≫ qm =
        qm ≫ rhoAlg hF p (algebraMap K (RpK K p) c) := by
      rw [rhoAlg_K, rhoAlg_K, ← F.map_comp, ← F.map_comp]
      exact congrArg F.map (prodHom_ext
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    have hqr : rpQuotK K h (AdjoinRoot.root (pMap K q)) = AdjoinRoot.root (pMap K p) := by
      simp [rpQuotK]
    rw [hqr]
    have hpow : ∀ m : ℕ, rhoAlg hF q (AdjoinRoot.root (pMap K q) ^ m) ≫ qm =
        qm ≫ rhoAlg hF p (AdjoinRoot.root (pMap K p) ^ m) := fun m => by
      induction m with
      | zero =>
        simp only [pow_zero, map_one]
        exact (Category.id_comp qm).trans (Category.comp_id qm).symm
      | succ m ih =>
        have hcq : compEnd q (AdjoinRoot.root q.1) ≫ compQuot h =
            compQuot h ≫ compEnd p (AdjoinRoot.root p.1) := by
          have hrp : rpQuot h (AdjoinRoot.root q.1) = AdjoinRoot.root p.1 := by simp [rpQuot]
          exact (compEnd_compQuot h (AdjoinRoot.root q.1)).trans (by rw [hrp])
        have hpr : F.map ((compEnd q (AdjoinRoot.root q.1), 𝟙 (sv K 1)) :
              (compObj q, sv K 1) ⟶ (compObj q, sv K 1)) ≫ qm =
            qm ≫ F.map ((compEnd p (AdjoinRoot.root p.1), 𝟙 (sv K 1)) :
              (compObj p, sv K 1) ⟶ (compObj p, sv K 1)) := by
          dsimp only [qm]; rw [← F.map_comp, ← F.map_comp]
          exact congrArg F.map (prodHom_ext hcq
            ((Category.id_comp _).trans (Category.comp_id _).symm))
        rw [pow_succ, pow_succ, rhoAlg_mul, rhoAlg_mul, Category.assoc, rhoAlg_root, rhoAlg_root,
          hpr, ← Category.assoc, ih, Category.assoc]
    rw [hpow n, ← Category.assoc, hc, Category.assoc]

private lemma rhoAlg_nat {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E]
    {F1 F2 : PB k × SVect K ⥤ E} (h1 : IsRexBilinear k F1) (h2 : IsRexBilinear k F2)
    (η : F1 ⟶ F2) (p : GoodPoly k) (r : RpK K p) :
    rhoAlg h1 p r ≫ η.app (compObj p, sv K 1) =
      η.app (compObj p, sv K 1) ≫ rhoAlg h2 p r := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add]
    exact (Preadditive.add_comp _ _ _ _ _ (η.app _)).trans
      ((congrArg₂ (· + ·) hf hg).trans (Preadditive.comp_add _ _ _ (η.app _) _ _).symm)
  | monomial n c =>
    have hsm : AdjoinRoot.mk (pMap K p) (Polynomial.monomial n c) =
        algebraMap K (RpK K p) c * AdjoinRoot.root (pMap K p) ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rfl
    rw [hsm, rhoAlg_mul, rhoAlg_mul, Category.assoc]
    have hc : rhoAlg h1 p (algebraMap K (RpK K p) c) ≫ η.app (compObj p, sv K 1) =
        η.app (compObj p, sv K 1) ≫ rhoAlg h2 p (algebraMap K (RpK K p) c) := by
      rw [rhoAlg_K, rhoAlg_K]; exact η.naturality _
    have hp : ∀ m : ℕ, rhoAlg h1 p (AdjoinRoot.root (pMap K p) ^ m) ≫ η.app _ =
        η.app _ ≫ rhoAlg h2 p (AdjoinRoot.root (pMap K p) ^ m) := fun m => by
      induction m with
      | zero =>
        simp only [pow_zero, map_one]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      | succ m ih =>
        rw [pow_succ, rhoAlg_mul, rhoAlg_mul, Category.assoc, rhoAlg_root, rhoAlg_root,
          η.naturality, ← Category.assoc, ih, Category.assoc]
    rw [hp n, ← Category.assoc, hc, Category.assoc]

private noncomputable def matE {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k)
    {m n : ℕ} (A : Fin m → Fin n → RpK K p) :
    (⨁ fun _ : Fin m => F.obj (compObj p, sv K 1)) ⟶
      (⨁ fun _ : Fin n => F.obj (compObj p, sv K 1)) :=
  biproduct.matrix fun i j => (rhoAlg hF p (A i j) :
    F.obj (compObj p, sv K 1) ⟶ F.obj (compObj p, sv K 1))

private lemma matE_id {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k) (n : ℕ) :
    matE hF p (fun i j : Fin n => if i = j then 1 else 0) = 𝟙 _ := by
  apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
  by_cases hij : i = j
  · subst hij; simp [matE]
  · simp [matE, hij, biproduct.ι_π_ne _ hij]

private lemma matE_add {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k)
    {m n : ℕ} (A B : Fin m → Fin n → RpK K p) :
    matE hF p (fun i j => A i j + B i j) = matE hF p A + matE hF p B := by
  apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
  simp [matE, map_add, Preadditive.comp_add, Preadditive.add_comp]

private lemma matE_sub {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k)
    {m n : ℕ} (A B : Fin m → Fin n → RpK K p) :
    matE hF p (fun i j => A i j - B i j) = matE hF p A - matE hF p B := by
  apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
  simp [matE, map_sub, Preadditive.comp_sub, Preadditive.sub_comp]

private lemma matE_smul {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k)
    {m n : ℕ} (c : k) (A : Fin m → Fin n → RpK K p) :
    matE hF p (fun i j => algebraMap k K c • A i j) = c • matE hF p A := by
  apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
  simp only [matE, biproduct.ι_matrix, biproduct.lift_π, Linear.smul_comp, Linear.comp_smul]
  exact rhoAlg_k_smul hF p c (A i j)

private lemma matE_mul {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k)
    {l m n : ℕ} (A : Fin l → Fin m → RpK K p) (B : Fin m → Fin n → RpK K p) :
    matE hF p (fun i k0 => ∑ j, A i j * B j k0) = matE hF p A ≫ matE hF p B := by
  apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro k0
  have h1 : (biproduct.ι _ i ≫ matE hF p (fun i k0 => ∑ j, A i j * B j k0)) ≫ biproduct.π _ k0 =
      rhoAlg hF p (∑ j, A i j * B j k0) := by simp [matE]
  have h2 : (biproduct.ι _ i ≫ matE hF p A ≫ matE hF p B) ≫ biproduct.π _ k0 =
      (biproduct.ι _ i ≫ matE hF p A) ≫ 𝟙 _ ≫ (matE hF p B ≫ biproduct.π _ k0) := by
    simp only [Category.id_comp, Category.assoc]
  rw [h1, h2, ← biproduct.total, map_sum]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ha : biproduct.ι _ i ≫ matE hF p A ≫ biproduct.π _ j = rhoAlg hF p (A i j) := by
    simp [matE]
  have hb : biproduct.ι _ j ≫ matE hF p B ≫ biproduct.π _ k0 = rhoAlg hF p (B j k0) := by
    simp [matE]
  rw [← Category.assoc (matE hF p A), ← Category.assoc (biproduct.ι _ i), ha, hb]
  exact rhoAlg_mul hF p (A i j) (B j k0)

private lemma ι_matE {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (p : GoodPoly k)
    {m n : ℕ} (A : Fin m → Fin n → RpK K p) (i : Fin m) :
    biproduct.ι (fun _ : Fin m => F.obj (compObj p, sv K 1)) i ≫ matE hF p A =
      ∑ j : Fin n, rhoAlg hF p (A i j) ≫
        biproduct.ι (fun _ : Fin n => F.obj (compObj p, sv K 1)) j := by
  apply biproduct.hom_ext; intro j0
  simp only [matE, biproduct.ι_matrix, biproduct.lift_π, Preadditive.sum_comp, Category.assoc]
  rw [Finset.sum_eq_single j0]
  · simp
  · intro j _ hne; simp [biproduct.ι_π_ne _ hne]
  · intro h'; exact (h' (Finset.mem_univ j0)).elim

private lemma cokernel_hom_ext {E : Type u} [SmallCategory E] [Preadditive E] [HasCokernels E]
    {X Y Z : E} {f : X ⟶ Y} {g₁ g₂ : cokernel f ⟶ Z}
    (h : cokernel.π f ≫ g₁ = cokernel.π f ≫ g₂) : g₁ = g₂ :=
  coequalizer.hom_ext h

private noncomputable abbrev evalP {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p : GoodPoly k}
    {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ) : E :=
  cokernel (matE hF p P.A)

private def IsLiftMat {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z Z' : PB K} {hZ : KillBy p Z} {hZ' : KillBy p Z'}
    (P : FPres p Z hZ) (P' : FPres p Z' hZ') (f : Z ⟶ Z')
    (B : Fin P.n → Fin P'.n → RpK K p) : Prop :=
  ∀ i : Fin P.n, P'.pi (B i) = f.fst (P.gen i)

private lemma exists_liftMat {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z Z' : PB K} {hZ : KillBy p Z} {hZ' : KillBy p Z'}
    (P : FPres p Z hZ) (P' : FPres p Z' hZ') (f : Z ⟶ Z') :
    ∃ B : Fin P.n → Fin P'.n → RpK K p, IsLiftMat P P' f B :=
  ⟨fun i => (P'.surj (f.fst (P.gen i))).choose,
   fun i => (P'.surj (f.fst (P.gen i))).choose_spec⟩

private lemma liftMat_pi {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z Z' : PB K} {hZ : KillBy p Z} {hZ' : KillBy p Z'}
    {P : FPres p Z hZ} {P' : FPres p Z' hZ'} {f : Z ⟶ Z'}
    {B : Fin P.n → Fin P'.n → RpK K p} (hB : IsLiftMat P P' f B)
    (u : Fin P.n → RpK K p) :
    P'.pi (fun j => ∑ i, u i * B i j) = f.fst (P.pi u) := by
  calc P'.pi (fun j => ∑ i, u i * B i j)
      = ∑ i, P'.pi (fun j => u i * B i j) := by
        simp only [FPres.pi, map_sum, LinearMap.sum_apply]; rw [Finset.sum_comm]
    _ = ∑ i, zAct hZ' (u i) (f.fst (P.gen i)) :=
        Finset.sum_congr rfl fun i _ => by rw [P'.pi_mul, hB i]
    _ = f.fst (P.pi u) := by simp_rw [← zAct_comm hZ hZ' f]; simp [FPres.pi, map_sum]

private lemma liftMat_cond {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p : GoodPoly k}
    {Z Z' : PB K} {hZ : KillBy p Z} {hZ' : KillBy p Z'}
    {P : FPres p Z hZ} {P' : FPres p Z' hZ'} {f : Z ⟶ Z'}
    {B : Fin P.n → Fin P'.n → RpK K p} (hB : IsLiftMat P P' f B) :
    matE hF p P.A ≫ matE hF p B ≫ cokernel.π (matE hF p P'.A) = 0 := by
  have h0 : ∀ l : Fin P.m, ∃ w : Fin P'.m → RpK K p,
      ∀ j, ∑ l', w l' * P'.A l' j = ∑ i, P.A l i * B i j := fun l =>
    P'.exact (fun j => ∑ i, P.A l i * B i j) (by
      change P'.pi (fun j => ∑ i, P.A l i * B i j) = 0
      rw [liftMat_pi hB, show P.pi (P.A l) = 0 from P.rel_zero l, map_zero])
  have hmul : matE hF p P.A ≫ matE hF p B =
      matE hF p (fun l => (h0 l).choose) ≫ matE hF p P'.A := by
    rw [← matE_mul, ← matE_mul]; congr 1; funext l j; exact ((h0 l).choose_spec j).symm
  rw [← Category.assoc, hmul, Category.assoc, cokernel.condition, comp_zero]

private lemma liftMat_unique {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p : GoodPoly k}
    {Z Z' : PB K} {hZ : KillBy p Z} {hZ' : KillBy p Z'}
    {P : FPres p Z hZ} {P' : FPres p Z' hZ'} {f : Z ⟶ Z'}
    {B1 B2 : Fin P.n → Fin P'.n → RpK K p}
    (h1 : IsLiftMat P P' f B1) (h2 : IsLiftMat P P' f B2) :
    matE hF p B1 ≫ cokernel.π (matE hF p P'.A) =
      matE hF p B2 ≫ cokernel.π (matE hF p P'.A) := by
  rw [← sub_eq_zero, ← Preadditive.sub_comp, ← matE_sub]
  have h0 : ∀ i : Fin P.n, ∃ w : Fin P'.m → RpK K p,
      ∀ j, ∑ l', w l' * P'.A l' j = B1 i j - B2 i j := fun i =>
    P'.exact (B1 i - B2 i) (by change P'.pi (B1 i - B2 i) = 0; rw [P'.pi_sub, h1 i, h2 i, sub_self])
  have heq : (fun i j => B1 i j - B2 i j) = fun i j => ∑ l', (h0 i).choose l' * P'.A l' j :=
    funext fun i => funext fun j => ((h0 i).choose_spec j).symm
  rw [heq, matE_mul, Category.assoc, cokernel.condition, comp_zero]

private noncomputable def evalMap {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p : GoodPoly k}
    {Z Z' : PB K} {hZ : KillBy p Z} {hZ' : KillBy p Z'}
    (P : FPres p Z hZ) (P' : FPres p Z' hZ') (f : Z ⟶ Z') :
    evalP hF P ⟶ evalP hF P' :=
  cokernel.desc (matE hF p P.A)
    (matE hF p (exists_liftMat P P' f).choose ≫ cokernel.π (matE hF p P'.A))
    (liftMat_cond hF (exists_liftMat P P' f).choose_spec)

private lemma evalMap_spec {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p : GoodPoly k}
    {Z Z' : PB K} {hZ : KillBy p Z} {hZ' : KillBy p Z'}
    (P : FPres p Z hZ) (P' : FPres p Z' hZ') (f : Z ⟶ Z')
    {B : Fin P.n → Fin P'.n → RpK K p} (hB : IsLiftMat P P' f B) :
    cokernel.π (matE hF p P.A) ≫ evalMap hF P P' f =
      matE hF p B ≫ cokernel.π (matE hF p P'.A) :=
  (cokernel.π_desc _ _ _).trans (liftMat_unique hF (exists_liftMat P P' f).choose_spec hB)

private lemma evalMap_id {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p : GoodPoly k}
    {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ) :
    evalMap hF P P (𝟙 Z) = 𝟙 (evalP hF P) := by
  have hB : IsLiftMat P P (𝟙 Z) (fun i j => if i = j then 1 else 0) := fun i => by
    rw [← P.pi_single i]; congr 1; funext j; by_cases h : i = j <;> simp [h, eq_comm]
  apply cokernel_hom_ext
  rw [evalMap_spec hF P P (𝟙 Z) hB, matE_id, Category.id_comp, Category.comp_id]

private lemma evalMap_comp {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p : GoodPoly k}
    {Z1 Z2 Z3 : PB K} {h1 : KillBy p Z1} {h2 : KillBy p Z2} {h3 : KillBy p Z3}
    (P1 : FPres p Z1 h1) (P2 : FPres p Z2 h2) (P3 : FPres p Z3 h3)
    (f : Z1 ⟶ Z2) (g : Z2 ⟶ Z3) :
    evalMap hF P1 P2 f ≫ evalMap hF P2 P3 g = evalMap hF P1 P3 (f ≫ g) := by
  obtain ⟨B1, hB1⟩ := exists_liftMat P1 P2 f
  obtain ⟨B2, hB2⟩ := exists_liftMat P2 P3 g
  have hB12 : IsLiftMat P1 P3 (f ≫ g) (fun i k0 => ∑ j, B1 i j * B2 j k0) := fun i => by
    rw [liftMat_pi hB2, hB1 i]; rfl
  apply cokernel_hom_ext
  rw [← Category.assoc, evalMap_spec hF P1 P2 f hB1, Category.assoc,
    evalMap_spec hF P2 P3 g hB2, ← Category.assoc, ← matE_mul,
    evalMap_spec hF P1 P3 (f ≫ g) hB12]

private lemma evalMap_add {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p : GoodPoly k}
    {Z Z' : PB K} {hZ : KillBy p Z} {hZ' : KillBy p Z'}
    (P : FPres p Z hZ) (P' : FPres p Z' hZ') (f g : Z ⟶ Z') :
    evalMap hF P P' (f + g) = evalMap hF P P' f + evalMap hF P P' g := by
  obtain ⟨Bf, hBf⟩ := exists_liftMat P P' f; obtain ⟨Bg, hBg⟩ := exists_liftMat P P' g
  have hB : IsLiftMat P P' (f + g) (fun i j => Bf i j + Bg i j) := fun i => by
    change P'.pi (Bf i + Bg i) = f.fst (P.gen i) + g.fst (P.gen i)
    rw [P'.pi_add, hBf i, hBg i]
  apply cokernel_hom_ext
  rw [evalMap_spec hF P P' (f + g) hB, matE_add, Preadditive.add_comp, Preadditive.comp_add,
    evalMap_spec hF P P' f hBf, evalMap_spec hF P P' g hBg]

private lemma evalMap_smul {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p : GoodPoly k}
    {Z Z' : PB K} {hZ : KillBy p Z} {hZ' : KillBy p Z'}
    (P : FPres p Z hZ) (P' : FPres p Z' hZ') (c : k) (f : Z ⟶ Z') :
    evalMap hF P P' (c • f) = c • evalMap hF P P' f := by
  obtain ⟨B, hB⟩ := exists_liftMat P P' f
  have hBc : IsLiftMat P P' (c • f) (fun i j => algebraMap k K c • B i j) := fun i => by
    have hmul : (fun j => algebraMap k K c • B i j) =
        fun j => algebraMap K (RpK K p) (algebraMap k K c) * B i j :=
      funext fun j => Algebra.smul_def _ _
    change P'.pi (fun j => algebraMap k K c • B i j) = algebraMap k K c • f.fst (P.gen i)
    rw [hmul, P'.pi_mul, zAct_alg, hB i]
  apply cokernel_hom_ext
  rw [evalMap_spec hF P P' (c • f) hBc, matE_smul, Linear.smul_comp, Linear.comp_smul,
    evalMap_spec hF P P' f hB]

private lemma evalMap_zero {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p : GoodPoly k}
    {Z Z' : PB K} {hZ : KillBy p Z} {hZ' : KillBy p Z'}
    (P : FPres p Z hZ) (P' : FPres p Z' hZ') : evalMap hF P P' 0 = 0 := by
  simpa using evalMap_smul hF P P' 0 0

private lemma exists_horseshoePres {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z1 Z2 Z3 : PB K} {h1 : KillBy p Z1} {h2 : KillBy p Z2} {h3 : KillBy p Z3}
    (P1 : FPres p Z1 h1) (P3 : FPres p Z3 h3)
    (f : Z1 ⟶ Z2) (g : Z2 ⟶ Z3) (hfg : f ≫ g = 0)
    (hsurj : Function.Surjective g.fst) (hexact : ∀ y, g.fst y = 0 → ∃ x, f.fst x = y) :
    ∃ (PH : FPres p Z2 h2) (eB : Fin P1.n ⊕ Fin P3.n ≃ Fin PH.n)
      (r1 : ℕ) (eA : Fin r1 ⊕ Fin P3.m ≃ Fin PH.m),
      IsLiftMat P1 PH f (fun i idx => if idx = eB (Sum.inl i) then 1 else 0) ∧
      IsLiftMat PH P3 g (fun idx j => match eB.symm idx with
        | Sum.inl _ => 0
        | Sum.inr j0 => if j0 = j then 1 else 0) ∧
      ∀ (l3 : Fin P3.m) (j : Fin P3.n),
        PH.A (eA (Sum.inr l3)) (eB (Sum.inr j)) = P3.A l3 j := by
  have : Module.Finite K (RpK K p) := (AdjoinRoot.powerBasis (pMap_monic K p).ne_zero).finite
  let fL : (Fin Z1.fst.dim → K) →ₗ[K] (Fin Z2.fst.dim → K) := f.fst
  let σ : Fin P3.n → (Fin Z2.fst.dim → K) := fun j => (hsurj (P3.gen j)).choose
  have hσ : ∀ j, g.fst (σ j) = P3.gen j := fun j => (hsurj (P3.gen j)).choose_spec
  let eB : Fin P1.n ⊕ Fin P3.n ≃ Fin (P1.n + P3.n) := finSumFinEquiv
  let genH : Fin (P1.n + P3.n) → (Fin Z2.fst.dim → K) := fun idx =>
    Sum.elim (fun i => f.fst (P1.gen i)) σ (eB.symm idx)
  have hC : ∀ l : Fin P3.m, ∃ u : Fin P1.n → RpK K p,
      f.fst (P1.pi u) = -(∑ j, zAct h2 (P3.A l j) (σ j)) := fun l => by
    have hg0 : g.fst (-(∑ j, zAct h2 (P3.A l j) (σ j))) = 0 := by
      rw [map_neg, map_sum, neg_eq_zero]
      simp_rw [zAct_comm h2 h3 g, hσ]; exact P3.rel_zero l
    obtain ⟨x, hx⟩ := hexact _ hg0; obtain ⟨u, rfl⟩ := P1.surj x; exact ⟨u, hx⟩
  let pi1L : (Fin P1.n → RpK K p) →ₗ[K] (Fin Z2.fst.dim → K) :=
    { toFun := fun u => f.fst (P1.pi u)
      map_add' := fun u v => by rw [P1.pi_add, map_add]
      map_smul' := fun r u => by simp [FPres.pi, map_smul, Finset.smul_sum] }
  let ker1 := LinearMap.ker pi1L
  let b1 := Module.finBasis K ker1
  let eA : Fin (Module.finrank K ker1) ⊕ Fin P3.m ≃ Fin (Module.finrank K ker1 + P3.m) :=
    finSumFinEquiv
  let PH : FPres p Z2 h2 :=
    { m := Module.finrank K ker1 + P3.m
      n := P1.n + P3.n
      A := fun l idx => match eA.symm l, eB.symm idx with
        | Sum.inl r, Sum.inl i => (b1 r).1 i
        | Sum.inl _, Sum.inr _ => 0
        | Sum.inr l3, Sum.inl i => (hC l3).choose i
        | Sum.inr l3, Sum.inr j => P3.A l3 j
      gen := genH
      surj := fun y => by
        obtain ⟨v, hv⟩ := P3.surj (g.fst y)
        obtain ⟨x, hx⟩ := hexact (y - ∑ j, zAct h2 (v j) (σ j)) (by
          rw [map_sub, map_sum]; simp_rw [zAct_comm h2 h3 g, hσ]; exact sub_eq_zero.mpr hv.symm)
        obtain ⟨u, hux⟩ := P1.surj x
        refine ⟨fun idx => Sum.elim u v (eB.symm idx), ?_⟩
        rw [← eB.sum_comp]
        simp only [genH, Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        have hu : ∑ i, zAct h2 (u i) (f.fst (P1.gen i)) = f.fst (P1.pi u) := by
          simp_rw [← zAct_comm h1 h2 f]; simp [FPres.pi, map_sum]
        rw [hu, show P1.pi u = x from hux, hx, sub_add_cancel]
      rel_zero := fun l => by
        rw [← eB.sum_comp]
        simp only [genH, Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        rcases eA.symm l with r | l3
        · have hu : ∑ i, zAct h2 ((b1 r).1 i) (f.fst (P1.gen i)) = f.fst (P1.pi (b1 r).1) := by
            simp_rw [← zAct_comm h1 h2 f]; simp [FPres.pi, map_sum]
          have hr0 : f.fst (P1.pi (b1 r).1) = 0 := (b1 r).2
          simp [hu, hr0]
        · have hu : ∑ i, zAct h2 ((hC l3).choose i) (f.fst (P1.gen i)) =
              f.fst (P1.pi (hC l3).choose) := by
            simp_rw [← zAct_comm h1 h2 f]; simp [FPres.pi, map_sum]
          rw [hu, (hC l3).choose_spec, neg_add_cancel]
      exact := fun uv huv => by
        rw [← eB.sum_comp] at huv
        simp only [genH, Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr] at huv
        have hgf : ∀ x, g.fst (f.fst x) = 0 := fun x =>
          congrArg (fun m : Z1.fst ⟶ Z3.fst => m x) (congrArg CatPullbackHom.fst hfg)
        have hv0 : P3.pi (fun j => uv (eB (Sum.inr j))) = 0 := by
          have := congrArg g.fst huv
          rw [map_zero, map_add, map_sum, map_sum] at this
          simp_rw [← zAct_comm h1 h2 f, hgf, zAct_comm h2 h3 g, hσ] at this
          simpa [FPres.pi] using this
        obtain ⟨w3, hw3⟩ := P3.exact _ hv0
        let u0 : Fin P1.n → RpK K p := fun i =>
          uv (eB (Sum.inl i)) - ∑ l3, w3 l3 * (hC l3).choose i
        have hu0 : u0 ∈ ker1 := by
          change f.fst (P1.pi u0) = 0
          have hsub : f.fst (P1.pi u0) = ∑ i, zAct h2 (uv (eB (Sum.inl i))) (f.fst (P1.gen i)) -
              ∑ l3, zAct h2 (w3 l3) (f.fst (P1.pi (hC l3).choose)) := by
            rw [FPres.pi, map_sum]
            simp only [u0, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib,
              ← zAct_comm h1 h2 f]
            congr 1
            trans ∑ i, ∑ l3, zAct h2 (w3 l3) (zAct h2 ((hC l3).choose i) (f.fst (P1.gen i)))
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, LinearMap.sum_apply, map_sum fL]
              refine Finset.sum_congr rfl fun l3 _ => ?_
              dsimp only [fL]
              rw [zAct_comm h1 h2 f, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l3 _ => ?_
              have hfsum : f.fst (P1.pi (hC l3).choose) =
                  ∑ i, f.fst (zAct h1 ((hC l3).choose i) (P1.gen i)) := map_sum fL _ _
              rw [← map_sum, zAct_comm h1 h2 f, hfsum]
              exact congrArg (zAct h2 (w3 l3))
                (Finset.sum_congr rfl fun i _ => (zAct_comm h1 h2 f _ _).symm)
          rw [hsub]
          simp_rw [(hC _).choose_spec, map_neg, Finset.sum_neg_distrib, sub_neg_eq_add, map_sum]
          have hmul2 : ∀ (l3 : Fin P3.m) (j : Fin P3.n),
              zAct h2 (w3 l3) (zAct h2 (P3.A l3 j) (σ j)) =
                zAct h2 (w3 l3 * P3.A l3 j) (σ j) := fun l3 j => by
            rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
          simp_rw [hmul2]
          rw [Finset.sum_comm]
          have hsum2 : ∀ j : Fin P3.n, ∑ l3, zAct h2 (w3 l3 * P3.A l3 j) (σ j) =
              zAct h2 (∑ l3, w3 l3 * P3.A l3 j) (σ j) := fun j => by
            rw [map_sum, LinearMap.sum_apply]
          simp_rw [hsum2, hw3]; exact huv
        refine ⟨fun l => Sum.elim (fun r => algebraMap K _ (b1.repr ⟨u0, hu0⟩ r)) w3 (eA.symm l),
          fun idx => ?_⟩
        rw [← eA.sum_comp]
        simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        rcases hidx : eB.symm idx with i | j
        · have hb : ∑ r, algebraMap K (RpK K p) (b1.repr ⟨u0, hu0⟩ r) * (b1 r).1 i = u0 i := by
            have hb0 := congrFun (congrArg Subtype.val (b1.sum_repr ⟨u0, hu0⟩)) i
            rw [Submodule.coe_sum, Finset.sum_apply] at hb0
            simpa only [SetLike.val_smul, Pi.smul_apply, Algebra.smul_def] using hb0
          rw [hb, show idx = eB (Sum.inl i) from (eB.eq_symm_apply.mp hidx.symm).symm]
          simp [u0]
        · simp [hw3 j, (eB.eq_symm_apply.mp hidx.symm).symm] }
  have hBinl : IsLiftMat P1 PH f (fun i idx => if idx = eB (Sum.inl i) then 1 else 0) := fun i => by
    change ∑ idx, zAct h2 _ (genH idx) = f.fst (P1.gen i)
    rw [Finset.sum_eq_single (eB (Sum.inl i))]
    · simp [genH]
    · intro idx _ hne; simp [hne]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hBsnd : IsLiftMat PH P3 g (fun idx j => match eB.symm idx with
      | Sum.inl _ => 0 | Sum.inr j0 => if j0 = j then 1 else 0) := fun idx => by
    change ∑ j, zAct h3 _ (P3.gen j) = g.fst (genH idx)
    rcases hidx : eB.symm idx with i | j0
    · have hgf : g.fst (f.fst (P1.gen i)) = 0 :=
        congrArg (fun m : Z1.fst ⟶ Z3.fst => m (P1.gen i)) (congrArg CatPullbackHom.fst hfg)
      simp [genH, hidx, hgf]
    · simp only [genH, hidx, Sum.elim_inr, hσ]
      rw [Finset.sum_eq_single j0]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h'; exact (h' (Finset.mem_univ j0)).elim
  exact ⟨PH, eB, Module.finrank K ker1, eA, hBinl, hBsnd, fun l3 j => by simp [PH, eA, eB]⟩

private noncomputable def evalMapCokernel {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p : GoodPoly k}
    {Z1 Z2 Z3 : PB K} {h1 : KillBy p Z1} {h2 : KillBy p Z2} {h3 : KillBy p Z3}
    (P1 : FPres p Z1 h1) (P2 : FPres p Z2 h2) (P3 : FPres p Z3 h3)
    (f : Z1 ⟶ Z2) (g : Z2 ⟶ Z3) (hfg : f ≫ g = 0)
    (hsurj : Function.Surjective g.fst) (hexact : ∀ y, g.fst y = 0 → ∃ x, f.fst x = y) :
    IsColimit (CokernelCofork.ofπ (evalMap hF P2 P3 g)
      (by rw [evalMap_comp, hfg, evalMap_zero hF P1 P3])) :=
  let hdata := exists_horseshoePres (h2 := h2) P1 P3 f g hfg hsurj hexact
  let PH : FPres p Z2 h2 := hdata.choose
  let eB : Fin P1.n ⊕ Fin P3.n ≃ Fin PH.n := hdata.choose_spec.choose
  let r1 : ℕ := hdata.choose_spec.choose_spec.choose
  let eA : Fin r1 ⊕ Fin P3.m ≃ Fin PH.m := hdata.choose_spec.choose_spec.choose_spec.choose
  have hspec := hdata.choose_spec.choose_spec.choose_spec.choose_spec
  let Binl : Fin P1.n → Fin PH.n → RpK K p := fun i idx => if idx = eB (Sum.inl i) then 1 else 0
  have hBinl : IsLiftMat P1 PH f Binl := hspec.1
  let Bsnd : Fin PH.n → Fin P3.n → RpK K p := fun idx j => match eB.symm idx with
    | Sum.inl _ => 0
    | Sum.inr j0 => if j0 = j then 1 else 0
  have hBsnd : IsLiftMat PH P3 g Bsnd := hspec.2.1
  have hPHA : ∀ (l3 : Fin P3.m) (j : Fin P3.n),
      PH.A (eA (Sum.inr l3)) (eB (Sum.inr j)) = P3.A l3 j := hspec.2.2
  have hBinlM : ∀ i : Fin P1.n,
      biproduct.ι (fun _ : Fin P1.n => F.obj (compObj p, sv K 1)) i ≫ matE hF p Binl =
        biproduct.ι (fun _ : Fin PH.n => F.obj (compObj p, sv K 1)) (eB (Sum.inl i)) :=
    fun i => by
      apply biproduct.hom_ext; intro idx
      by_cases h : idx = eB (Sum.inl i)
      · subst h; simp [matE, Binl]
      · simp [matE, Binl, h, biproduct.ι_π_ne _ (Ne.symm h)]
  have hBsndR : ∀ j : Fin P3.n,
      biproduct.ι (fun _ : Fin PH.n => F.obj (compObj p, sv K 1)) (eB (Sum.inr j)) ≫
        matE hF p Bsnd = biproduct.ι (fun _ : Fin P3.n => F.obj (compObj p, sv K 1)) j :=
    fun j => by
      apply biproduct.hom_ext; intro j0
      by_cases h : j = j0
      · subst h; simp [matE, Bsnd]
      · simp [matE, Bsnd, h, biproduct.ι_π_ne _ h]
  let descH (s : CokernelCofork (evalMap hF P1 PH f)) : evalP hF P3 ⟶ s.pt :=
    let qH := cokernel.π (matE hF p PH.A)
    let h3 : (⨁ fun _ : Fin P3.n => F.obj (compObj p, sv K 1)) ⟶ s.pt :=
      biproduct.desc fun j =>
        biproduct.ι (fun _ : Fin PH.n => F.obj (compObj p, sv K 1)) (eB (Sum.inr j)) ≫ qH ≫ s.π
    cokernel.desc (matE hF p P3.A) h3 (by
      have hL0 : ∀ i : Fin P1.n,
          biproduct.ι (fun _ : Fin PH.n => F.obj (compObj p, sv K 1)) (eB (Sum.inl i)) ≫
            qH ≫ s.π = 0 := fun i => by
        have hs0 := congrArg
          (biproduct.ι (fun _ : Fin P1.n => F.obj (compObj p, sv K 1)) i ≫ ·)
          (show cokernel.π (matE hF p P1.A) ≫ evalMap hF P1 PH f ≫ s.π = 0 by
            rw [CokernelCofork.condition s, comp_zero])
        rw [← Category.assoc (cokernel.π _), evalMap_spec hF P1 PH f hBinl,
          ← Category.assoc, ← Category.assoc, hBinlM i, Category.assoc, comp_zero] at hs0
        exact hs0
      apply biproduct.hom_ext'; intro l3
      have hl : (biproduct.ι _ (eA (Sum.inr l3)) ≫ matE hF p PH.A) ≫ qH ≫ s.π = 0 := by
        rw [Category.assoc, ← Category.assoc (matE hF p PH.A), cokernel.condition, zero_comp,
          comp_zero]
      rw [ι_matE, Preadditive.sum_comp, ← eB.sum_comp] at hl
      simp only [Fintype.sum_sum_type, Category.assoc, hL0, comp_zero, Finset.sum_const_zero,
        zero_add] at hl
      rw [← Category.assoc, ι_matE, Preadditive.sum_comp, comp_zero]
      simpa [h3, hPHA, Category.assoc] using hl)
  have hcH_fac : ∀ (s : CokernelCofork (evalMap hF P1 PH f)),
      evalMap hF PH P3 g ≫ descH s = s.π := fun s => by
    apply cokernel_hom_ext
    rw [← Category.assoc, evalMap_spec hF PH P3 g hBsnd, Category.assoc]
    dsimp only [descH]; rw [cokernel.π_desc]
    apply biproduct.hom_ext'; intro idx
    rcases hidx : eB.symm idx with i | j
    · rw [show idx = eB (Sum.inl i) from (eB.eq_symm_apply.mp hidx.symm).symm]
      have h0 : biproduct.ι _ (eB (Sum.inl i)) ≫ matE hF p Bsnd = 0 := by
        apply biproduct.hom_ext; intro j; simp [matE, Bsnd]
      rw [← Category.assoc, h0, zero_comp]
      have hs0 := congrArg (biproduct.ι (fun _ : Fin P1.n => F.obj (compObj p, sv K 1)) i ≫ ·)
        (show cokernel.π (matE hF p P1.A) ≫ evalMap hF P1 PH f ≫ s.π = 0 by
          rw [CokernelCofork.condition s, comp_zero])
      rw [← Category.assoc (cokernel.π _), evalMap_spec hF P1 PH f hBinl,
        ← Category.assoc, ← Category.assoc, hBinlM i, Category.assoc, comp_zero] at hs0
      exact hs0.symm
    · rw [show idx = eB (Sum.inr j) from (eB.eq_symm_apply.mp hidx.symm).symm,
        ← Category.assoc, hBsndR j, biproduct.ι_desc]
  have hcH : IsColimit (CokernelCofork.ofπ (evalMap hF PH P3 g)
      (by rw [evalMap_comp, hfg, evalMap_zero hF P1 P3])) :=
    Cofork.IsColimit.mk (CokernelCofork.ofπ (evalMap hF PH P3 g) _) descH hcH_fac
      (fun s m hm => by
        have hm0 : evalMap hF PH P3 g ≫ m = s.π := hm
        have h1 : cokernel.π (matE hF p P3.A) ≫ descH s =
            biproduct.desc fun j =>
              biproduct.ι (fun _ : Fin PH.n => F.obj (compObj p, sv K 1)) (eB (Sum.inr j)) ≫
                cokernel.π (matE hF p PH.A) ≫ s.π := cokernel.π_desc _ _ _
        refine cokernel_hom_ext (?_ : cokernel.π (matE hF p P3.A) ≫ m =
          cokernel.π (matE hF p P3.A) ≫ descH s)
        rw [h1]; apply biproduct.hom_ext'; intro j
        rw [biproduct.ι_desc, ← hm0, ← Category.assoc (cokernel.π _),
          evalMap_spec hF PH P3 g hBsnd]
        simp only [← Category.assoc, hBsndR j])
  let eIso : evalP hF PH ≅ evalP hF P2 :=
    { hom := evalMap hF PH P2 (𝟙 Z2)
      inv := evalMap hF P2 PH (𝟙 Z2)
      hom_inv_id := by rw [evalMap_comp, Category.id_comp, evalMap_id]
      inv_hom_id := by rw [evalMap_comp, Category.id_comp, evalMap_id] }
  Classical.choice ⟨Cofork.IsColimit.mk (CokernelCofork.ofπ (evalMap hF P2 P3 g) _)
    (fun s => hcH.desc (CokernelCofork.ofπ (eIso.hom ≫ s.π)
      (by rw [← Category.assoc, evalMap_comp, Category.comp_id, CokernelCofork.condition s])))
    (fun s => by
      have hws : evalMap hF P1 PH f ≫ eIso.hom ≫ s.π = 0 := by
        rw [← Category.assoc, evalMap_comp, Category.comp_id, CokernelCofork.condition s]
      have hfac : evalMap hF PH P3 g ≫ hcH.desc (CokernelCofork.ofπ (eIso.hom ≫ s.π) hws) =
          eIso.hom ≫ s.π := hcH.fac (CokernelCofork.ofπ (eIso.hom ≫
            s.π) hws) WalkingParallelPair.one
      have hg' : eIso.inv ≫ evalMap hF PH P3 g = evalMap hF P2 P3 g := by
        simp [eIso, evalMap_comp]
      change evalMap hF P2 P3 g ≫ hcH.desc (CokernelCofork.ofπ (eIso.hom ≫ s.π) hws) = s.π
      rw [← hg', Category.assoc, hfac, ← Category.assoc, eIso.inv_hom_id, Category.id_comp])
    (fun s m hm => Cofork.IsColimit.hom_ext hcH (by
      have hws : evalMap hF P1 PH f ≫ eIso.hom ≫ s.π = 0 := by
        rw [← Category.assoc, evalMap_comp, Category.comp_id, CokernelCofork.condition s]
      have hm0 : evalMap hF P2 P3 g ≫ m = s.π := hm
      have hfac : evalMap hF PH P3 g ≫ hcH.desc (CokernelCofork.ofπ (eIso.hom ≫ s.π) hws) =
          eIso.hom ≫ s.π := hcH.fac (CokernelCofork.ofπ (eIso.hom ≫ s.π) hws)
            WalkingParallelPair.one
      have hcomp : eIso.hom ≫ evalMap hF P2 P3 g = evalMap hF PH P3 g := by
        simp [eIso, evalMap_comp]
      exact (congrArg (· ≫ m) hcomp.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (eIso.hom ≫ ·) hm0).trans hfac.symm))))⟩

/-! ### Change of polynomial `p ∣ q` and extension functor `extFunctor` -/

private lemma changePolyHom_w {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p q : GoodPoly k} (h : p.1 ∣ q.1)
    {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ) :
    matE hF q (resPres h P).A ≫
      biproduct.map (fun _ : Fin P.n =>
        F.map ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1))) ≫
      cokernel.π (matE hF p P.A) = 0 := by
  let qm := F.map ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1))
  let pm : F.obj (compObj q, sv K 1) ⟶ F.obj (compObj q, sv K 1) :=
    rhoAlg hF q (AdjoinRoot.mk (pMap K q) (pMap K p))
  have hpmq : pm ≫ qm = 0 := by
    have heq : AdjoinRoot.mk (pMap K q) (pMap K p) = rpToRpK K q (AdjoinRoot.mk q.1 p.1) := by
      rw [← AdjoinRoot.aeval_eq p.1, ← Polynomial.aeval_algHom_apply]
      have hx : rpToRpK K q (AdjoinRoot.root q.1) = AdjoinRoot.root (pMap K q) := by simp [rpToRpK]
      rw [hx, ← aeval_pMap_eq (K := K), ← pMap, AdjoinRoot.aeval_eq]
    have hpm : pm = F.map ((compEnd q (AdjoinRoot.mk q.1 p.1), 𝟙 (sv K 1)) :
        (compObj q, sv K 1) ⟶ (compObj q, sv K 1)) := by
      change (rhoAlg hF q _ : _ ⟶ _) = _; rw [heq, rhoAlg_rp hF q]
    have : (Prod.sectL (PB k) (sv K 1) ⋙ F).Additive := (hF.2 (sv K 1)).1
    let φ1 := Prod.sectL (PB k) (sv K 1) ⋙ F
    rw [hpm]
    change φ1.map (compEnd q (AdjoinRoot.mk q.1 p.1)) ≫ φ1.map (compQuot h) = 0
    rw [← φ1.map_comp, compQuot_w h, φ1.map_zero]
  let qn : (⨁ fun _ : Fin P.n => F.obj (compObj q, sv K 1)) ⟶
      (⨁ fun _ : Fin P.n => F.obj (compObj p, sv K 1)) := biproduct.map fun _ => qm
  let e : Fin P.m ⊕ Fin P.n ≃ Fin (P.m + P.n) := finSumFinEquiv
  apply biproduct.hom_ext'; intro idx
  rcases hidx : e.symm idx with l | j0
  · have hl : (biproduct.ι (fun _ : Fin (resPres h P).m => F.obj (compObj q, sv K 1)) idx ≫
        matE hF q (resPres h P).A) ≫ qn =
        (biproduct.ι (fun _ : Fin P.m => F.obj (compObj q, sv K 1)) l ≫
          biproduct.map (fun _ : Fin P.m => qm)) ≫ matE hF p P.A := by
      apply biproduct.hom_ext; intro j
      have h1 : resA h P idx j = (rpQuotK_surj K h (P.A l j)).choose := by simp [resA, e, hidx]
      have hL : ((biproduct.ι _ idx ≫ matE hF q (resA h P)) ≫ qn) ≫ biproduct.π _ j =
          rhoAlg hF q (resA h P idx j) ≫ qm := by simp [matE, qn]
      have hR : ((biproduct.ι _ l ≫ biproduct.map (fun _ : Fin P.m => qm)) ≫ matE hF p P.A) ≫
          biproduct.π _ j = qm ≫ rhoAlg hF p (P.A l j) := by simp [matE]
      rw [hL, hR, h1, rhoAlg_quot_comm hF h, (rpQuotK_surj K h (P.A l j)).choose_spec]
    have hassoc : biproduct.ι _ idx ≫ matE hF q (resA h P) ≫ qn ≫ cokernel.π (matE hF p P.A) =
        ((biproduct.ι _ idx ≫ matE hF q (resA h P)) ≫ qn) ≫ cokernel.π (matE hF p P.A) := by
      simp only [Category.assoc]
    exact hassoc.trans ((congrArg (· ≫ cokernel.π (matE hF p P.A)) hl).trans
      (by simp [Category.assoc, cokernel.condition]))
  · have hj : (biproduct.ι (fun _ : Fin (P.m + P.n) => F.obj (compObj q, sv K 1)) idx ≫
        matE hF q (resA h P)) ≫ qn = 0 := by
      apply biproduct.hom_ext; intro j
      have h1 : resA h P idx j =
          if j0 = j then AdjoinRoot.mk (pMap K q) (pMap K p) else 0 := by simp [resA, e, hidx]
      have hL : ((biproduct.ι _ idx ≫ matE hF q (resA h P)) ≫ qn) ≫ biproduct.π _ j =
          rhoAlg hF q (resA h P idx j) ≫ qm := by simp [matE, qn]
      rw [zero_comp, hL, h1]
      by_cases hjj : j0 = j
      · subst hjj; rw [if_pos rfl]; exact hpmq
      · rw [if_neg hjj, map_zero]; exact zero_comp
    have hassoc : biproduct.ι _ idx ≫ matE hF q (resA h P) ≫ qn ≫ cokernel.π (matE hF p P.A) =
        ((biproduct.ι _ idx ≫ matE hF q (resA h P)) ≫ qn) ≫ cokernel.π (matE hF p P.A) := by
      simp only [Category.assoc]
    exact hassoc.trans ((congrArg (· ≫ cokernel.π (matE hF p P.A)) hj).trans
      (zero_comp.trans comp_zero.symm))

private noncomputable def changePolyIso {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p q : GoodPoly k} (h : p.1 ∣ q.1)
    {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ) :
    evalP hF (resPres h P) ≅ evalP hF P :=
  let qm := F.map ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1))
  let qn : (⨁ fun _ : Fin P.n => F.obj (compObj q, sv K 1)) ⟶
      (⨁ fun _ : Fin P.n => F.obj (compObj p, sv K 1)) := biproduct.map fun _ => qm
  let hom0 : evalP hF (resPres h P) ⟶ evalP hF P :=
    cokernel.desc (matE hF q (resPres h P).A) (qn ≫ cokernel.π (matE hF p P.A))
      (changePolyHom_w hF h P)
  have hex : ∃ inv0 : evalP hF P ⟶ evalP hF (resPres h P),
      hom0 ≫ inv0 = 𝟙 _ ∧ inv0 ≫ hom0 = 𝟙 _ := by
    let pm : F.obj (compObj q, sv K 1) ⟶ F.obj (compObj q, sv K 1) :=
      rhoAlg hF q (AdjoinRoot.mk (pMap K q) (pMap K p))
    have hpm : pm = F.map ((compEnd q (AdjoinRoot.mk q.1 p.1), 𝟙 (sv K 1)) :
        (compObj q, sv K 1) ⟶ (compObj q, sv K 1)) := by
      have heq : AdjoinRoot.mk (pMap K q) (pMap K p) = rpToRpK K q (AdjoinRoot.mk q.1 p.1) := by
        rw [← AdjoinRoot.aeval_eq p.1, ← Polynomial.aeval_algHom_apply]
        have hx : rpToRpK K q (AdjoinRoot.root q.1) = AdjoinRoot.root (pMap K q) := by
          simp [rpToRpK]
        rw [hx, ← aeval_pMap_eq (K := K), ← pMap, AdjoinRoot.aeval_eq]
      change (rhoAlg hF q _ : _ ⟶ _) = _; rw [heq, rhoAlg_rp hF q]
    let φ1 := Prod.sectL (PB k) (sv K 1) ⋙ F
    have : φ1.Additive := (hF.2 (sv K 1)).1
    have : PreservesFiniteColimits φ1 := (hF.2 (sv K 1)).2.2
    have h0φ : φ1.map (compEnd q (AdjoinRoot.mk q.1 p.1)) ≫ φ1.map (compQuot h) = 0 := by
      rw [← φ1.map_comp, compQuot_w h, φ1.map_zero]
    have hqCok : IsColimit (CokernelCofork.ofπ qm (show pm ≫ qm = 0 by rw [hpm]; exact h0φ)) := by
      have hc := mapCokernelCoforkIsColimit φ1 (compQuot_w h) h0φ (compQuotIsCokernel h)
      exact Cofork.IsColimit.mk (CokernelCofork.ofπ qm (show pm ≫ qm = 0 by rw [hpm]; exact h0φ))
        (fun s => hc.desc (CokernelCofork.ofπ s.π
          ((congrArg (· ≫ s.π) hpm.symm).trans (CokernelCofork.condition s))))
        (fun s => hc.fac _ WalkingParallelPair.one)
        (fun s m hm => Cofork.IsColimit.hom_ext hc (by
          have hm0 : qm ≫ m = s.π := hm
          exact hm0.trans (hc.fac (CokernelCofork.ofπ s.π _) WalkingParallelPair.one).symm))
    let e : Fin P.m ⊕ Fin P.n ≃ Fin (P.m + P.n) := finSumFinEquiv
    let πR := cokernel.π (matE hF q (resA h P))
    have hpm0 : ∀ j : Fin P.n,
        pm ≫ biproduct.ι (fun _ : Fin P.n => F.obj (compObj q, sv K 1)) j ≫ πR = 0 :=
      fun j => by
        have hj := congrArg
          (biproduct.ι (fun _ : Fin (P.m + P.n) => F.obj (compObj q, sv K 1))
            (e (Sum.inr j)) ≫ ·)
          (cokernel.condition (matE hF q (resA h P)))
        have hrow : biproduct.ι (fun _ : Fin (P.m + P.n) => F.obj (compObj q, sv K 1))
              (e (Sum.inr j)) ≫ matE hF q (resA h P) =
            pm ≫ biproduct.ι (fun _ : Fin P.n => F.obj (compObj q, sv K 1)) j := by
          apply biproduct.hom_ext; intro j0
          have hL : (biproduct.ι _ (e (Sum.inr j)) ≫ matE hF q (resA h P)) ≫ biproduct.π _ j0 =
              rhoAlg hF q (if j = j0 then AdjoinRoot.mk (pMap K q) (pMap K p) else 0) := by
            simp [matE, resA, e]
          rw [hL, Category.assoc]
          by_cases hjj : j = j0
          · subst hjj; simp [pm]
          · simp [hjj, biproduct.ι_π_ne _ hjj]
        rw [← Category.assoc, hrow, Category.assoc, comp_zero] at hj; exact hj
    let d1 : (⨁ fun _ : Fin P.n => F.obj (compObj p, sv K 1)) ⟶ evalP hF (resPres h P) :=
      biproduct.desc fun j => hqCok.desc (CokernelCofork.ofπ _ (hpm0 j))
    have hqnd1 : qn ≫ d1 = πR := by
      apply biproduct.hom_ext'; intro j
      have h1 : (biproduct.ι _ j ≫ qn) ≫ d1 =
          qm ≫ hqCok.desc (CokernelCofork.ofπ _ (hpm0 j)) := by simp [qn, d1]
      rw [← Category.assoc, h1]
      exact hqCok.fac (CokernelCofork.ofπ _ (hpm0 j)) WalkingParallelPair.one
    have : Epi qm := epi_of_isColimit_cofork hqCok
    have hd1w : matE hF p P.A ≫ d1 = 0 := by
      apply biproduct.hom_ext'; intro l
      rw [← cancel_epi qm, comp_zero]
      have hcomm : (qm ≫ biproduct.ι (fun _ : Fin P.m => F.obj (compObj p, sv K 1)) l) ≫
            matE hF p P.A =
          (biproduct.ι (fun _ : Fin (P.m + P.n) => F.obj (compObj q, sv K 1))
            (e (Sum.inl l)) ≫ matE hF q (resA h P)) ≫ qn := by
        apply biproduct.hom_ext; intro j
        have h1 : resA h P (e (Sum.inl l)) j = (rpQuotK_surj K h (P.A l j)).choose := by
          simp [resA, e]
        have hL : ((qm ≫ biproduct.ι (fun _ : Fin P.m => F.obj (compObj p, sv K 1)) l) ≫
            matE hF p P.A) ≫ biproduct.π _ j = qm ≫ rhoAlg hF p (P.A l j) := by simp [matE]
        have hR : ((biproduct.ι _ (e (Sum.inl l)) ≫ matE hF q (resA h P)) ≫ qn) ≫
            biproduct.π _ j = rhoAlg hF q (resA h P (e (Sum.inl l)) j) ≫ qm := by
          simp [matE, qn]
        rw [hL, hR, h1, rhoAlg_quot_comm hF h, (rpQuotK_surj K h (P.A l j)).choose_spec]
      have ha1 : qm ≫ biproduct.ι (fun _ : Fin P.m => F.obj (compObj p, sv K 1)) l ≫
          matE hF p P.A ≫ d1 =
          ((qm ≫ biproduct.ι (fun _ : Fin P.m => F.obj (compObj p, sv K 1)) l) ≫
            matE hF p P.A) ≫ d1 := by simp only [Category.assoc]
      exact ha1.trans ((congrArg (· ≫ d1) hcomm).trans (by
        rw [Category.assoc, hqnd1, Category.assoc,
          show matE hF q (resA h P) ≫ πR = 0 from cokernel.condition _, comp_zero, comp_zero]))
    refine ⟨cokernel.desc (matE hF p P.A) d1 hd1w, ?_, ?_⟩
    · apply cokernel_hom_ext
      have h1 : πR ≫ hom0 = qn ≫ cokernel.π (matE hF p P.A) := cokernel.π_desc _ _ _
      have h2 : cokernel.π (matE hF p P.A) ≫ cokernel.desc (matE hF p P.A) d1 hd1w = d1 :=
        cokernel.π_desc _ _ _
      show πR ≫ hom0 ≫ _ = πR ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc, h1, Category.assoc, h2, hqnd1]
    · apply cokernel_hom_ext; apply biproduct.hom_ext'; intro j
      rw [← cancel_epi qm]
      let ιp := biproduct.ι (fun _ : Fin P.n => F.obj (compObj p, sv K 1)) j
      let ιq := biproduct.ι (fun _ : Fin P.n => F.obj (compObj q, sv K 1)) j
      have hq : qm ≫ ιp = ιq ≫ qn := by simp [ιp, ιq, qn]
      have h1 : cokernel.π (matE hF p P.A) ≫ cokernel.desc (matE hF p P.A) d1 hd1w = d1 :=
        cokernel.π_desc _ _ _
      have h2 : πR ≫ hom0 = qn ≫ cokernel.π (matE hF p P.A) := cokernel.π_desc _ _ _
      show qm ≫ ιp ≫ cokernel.π (matE hF p P.A) ≫ _ ≫ hom0 =
        qm ≫ ιp ≫ cokernel.π (matE hF p P.A) ≫ 𝟙 _
      have s1 : qm ≫ ιp ≫ cokernel.π (matE hF p P.A) ≫
          cokernel.desc (matE hF p P.A) d1 hd1w ≫ hom0 =
          (qm ≫ ιp) ≫ (cokernel.π (matE hF p P.A) ≫
            cokernel.desc (matE hF p P.A) d1 hd1w) ≫ hom0 := by simp only [Category.assoc]
      rw [s1, hq, h1, Category.comp_id, Category.assoc ιq, ← Category.assoc qn, hqnd1, h2,
        ← Category.assoc ιq, ← hq, Category.assoc]
  { hom := hom0, inv := hex.choose, hom_inv_id := hex.choose_spec.1,
    inv_hom_id := hex.choose_spec.2 }

private lemma changePolyIso_spec {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p q : GoodPoly k} (h : p.1 ∣ q.1)
    {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ) :
    cokernel.π (matE hF q (resPres h P).A) ≫ (changePolyIso hF h P).hom =
      biproduct.map (fun _ : Fin P.n =>
        F.map ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1))) ≫
        cokernel.π (matE hF p P.A) :=
  cokernel.π_desc (matE hF q (resPres h P).A) _ (changePolyHom_w hF h P)

private noncomputable def trIso {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p q : GoodPoly k} (h : p.1 ∣ q.1)
    {Z : PB K} {hZ : KillBy p Z} {hZq : KillBy q Z}
    (Pp : FPres p Z hZ) (Pq : FPres q Z hZq) : evalP hF Pq ≅ evalP hF Pp where
  hom := evalMap hF Pq (resPres h Pp) (𝟙 Z) ≫ (changePolyIso hF h Pp).hom
  inv := (changePolyIso hF h Pp).inv ≫ evalMap hF (resPres h Pp) Pq (𝟙 Z)
  hom_inv_id := by simp [Category.assoc, Iso.hom_inv_id_assoc, evalMap_comp, evalMap_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (evalMap _ _ _ _), evalMap_comp, Category.id_comp,
      evalMap_id, Category.id_comp, Iso.inv_hom_id]

private lemma trIso_nat {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p q : GoodPoly k} (h : p.1 ∣ q.1)
    {Z Z' : PB K} {hZp : KillBy p Z} {hZ'p : KillBy p Z'}
    {hZq : KillBy q Z} {hZ'q : KillBy q Z'}
    (Pp : FPres p Z hZp) (P'p : FPres p Z' hZ'p)
    (Pq : FPres q Z hZq) (P'q : FPres q Z' hZ'q) (f : Z ⟶ Z') :
    evalMap hF Pq P'q f ≫ (trIso hF h P'p P'q).hom =
      (trIso hF h Pp Pq).hom ≫ evalMap hF Pp P'p f := by
  obtain ⟨Bp, hBp⟩ := exists_liftMat Pp P'p f
  let Bq : Fin (resPres h Pp).n → Fin (resPres h P'p).n → RpK K q :=
    fun i j => (rpQuotK_surj K h (Bp i j)).choose
  have hBq : IsLiftMat (resPres h Pp) (resPres h P'p) f Bq := fun i => by
    change ∑ j, zAct (killBy_of_dvd h hZ'p) (Bq i j) (P'p.gen j) = f.fst (Pp.gen i)
    simp_rw [zAct_quotK h hZ'p, Bq, (rpQuotK_surj K h _).choose_spec]; exact hBp i
  have hmid : evalMap hF (resPres h Pp) (resPres h P'p) f ≫ (changePolyIso hF h P'p).hom =
      (changePolyIso hF h Pp).hom ≫ evalMap hF Pp P'p f := by
    apply cokernel_hom_ext
    rw [← Category.assoc, evalMap_spec hF _ _ f hBq, Category.assoc, changePolyIso_spec,
      ← Category.assoc (cokernel.π _), changePolyIso_spec, Category.assoc,
      evalMap_spec hF _ _ f hBp, ← Category.assoc, ← Category.assoc]
    congr 1; apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
    have hL : (biproduct.ι _ i ≫ matE hF q Bq ≫ biproduct.map fun _ =>
        F.map ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1))) ≫
        biproduct.π _ j = rhoAlg hF q (Bq i j) ≫ F.map (compQuot h, 𝟙 (sv K 1)) := by simp [matE]
    have hR : (biproduct.ι _ i ≫ (biproduct.map fun _ =>
        F.map ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1))) ≫
        matE hF p Bp) ≫ biproduct.π _ j =
        F.map (compQuot h, 𝟙 (sv K 1)) ≫ rhoAlg hF p (Bp i j) := by simp [matE]
    have hmid0 : (rhoAlg hF q (Bq i j) : _ ⟶ _) ≫ F.map (compQuot h, 𝟙 (sv K 1)) =
        F.map (compQuot h, 𝟙 (sv K 1)) ≫ rhoAlg hF p (Bp i j) :=
      (rhoAlg_quot_comm hF h (Bq i j)).trans
        (by rw [(rpQuotK_surj K h (Bp i j)).choose_spec])
    exact hL.trans (hmid0.trans hR.symm)
  calc evalMap hF Pq P'q f ≫ evalMap hF P'q (resPres h P'p) (𝟙 Z') ≫ (changePolyIso hF h P'p).hom
      = evalMap hF Pq (resPres h P'p) f ≫ (changePolyIso hF h P'p).hom := by
        rw [← Category.assoc, evalMap_comp, Category.comp_id]
    _ = evalMap hF Pq (resPres h Pp) (𝟙 Z) ≫ evalMap hF (resPres h Pp) (resPres h P'p) f ≫
          (changePolyIso hF h P'p).hom := by
        rw [← Category.assoc, evalMap_comp, Category.id_comp]
    _ = (evalMap hF Pq (resPres h Pp) (𝟙 Z) ≫ (changePolyIso hF h Pp).hom) ≫
          evalMap hF Pp P'p f := by rw [hmid, Category.assoc]

private lemma trIso_trans {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p q r : GoodPoly k}
    (hpq : p.1 ∣ q.1) (hqr : q.1 ∣ r.1) {Z : PB K}
    {hp : KillBy p Z} {hq : KillBy q Z} {hr : KillBy r Z}
    (Pp : FPres p Z hp) (Pq : FPres q Z hq) (Pr : FPres r Z hr) :
    (trIso hF hqr Pq Pr).hom ≫ (trIso hF hpq Pp Pq).hom =
      (trIso hF (dvd_trans hpq hqr) Pp Pr).hom := by
  have hmid : (changePolyIso hF hqr (resPres hpq Pp)).hom ≫ (changePolyIso hF hpq Pp).hom =
      evalMap hF (resPres hqr (resPres hpq Pp)) (resPres (dvd_trans hpq hqr) Pp) (𝟙 Z) ≫
        (changePolyIso hF (dvd_trans hpq hqr) Pp).hom := by
    have hId : IsLiftMat (resPres hqr (resPres hpq Pp)) (resPres (dvd_trans hpq hqr) Pp) (𝟙 Z)
        (fun i j : Fin (resPres hqr (resPres hpq Pp)).n => if i = j then 1 else 0) := fun i => by
      rw [← (resPres (dvd_trans hpq hqr) Pp).pi_single i]
      congr 1; funext j; by_cases h : i = j <;> simp [h, eq_comm]
    apply cokernel_hom_ext
    rw [← Category.assoc, changePolyIso_spec, Category.assoc, changePolyIso_spec,
      ← Category.assoc (cokernel.π _), evalMap_spec hF _ _ (𝟙 Z) hId, matE_id, Category.id_comp,
      changePolyIso_spec, ← Category.assoc]
    congr 1; apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
    by_cases hij : i = j
    · subst hij
      simp only [biproduct.ι_map_assoc, Category.assoc, biproduct.ι_map, biproduct.ι_π_self,
        Category.comp_id, ← F.map_comp]
      exact congrArg F.map (prodHom_ext (compQuot_comp hpq hqr) (Category.id_comp _))
    · simp [biproduct.ι_π_ne _ hij]
  have h1 : (trIso hF hqr Pq Pr).hom ≫ evalMap hF Pq (resPres hpq Pp) (𝟙 Z) =
      evalMap hF Pr (resPres hqr (resPres hpq Pp)) (𝟙 Z) ≫
        (changePolyIso hF hqr (resPres hpq Pp)).hom := by
    simpa [trIso, evalMap_id, evalMap_comp] using
      (trIso_nat hF hqr Pq (resPres hpq Pp) Pr (resPres hqr (resPres hpq Pp)) (𝟙 Z)).symm
  calc (trIso hF hqr Pq Pr).hom ≫ (trIso hF hpq Pp Pq).hom
      = ((trIso hF hqr Pq Pr).hom ≫ evalMap hF Pq (resPres hpq Pp) (𝟙 Z)) ≫
          (changePolyIso hF hpq Pp).hom := (Category.assoc _ _ _).symm
    _ = evalMap hF Pr (resPres hqr (resPres hpq Pp)) (𝟙 Z) ≫
          (changePolyIso hF hqr (resPres hpq Pp)).hom ≫ (changePolyIso hF hpq Pp).hom := by
        rw [h1, Category.assoc]
    _ = (trIso hF (dvd_trans hpq hqr) Pp Pr).hom := by
        rw [hmid, ← Category.assoc, evalMap_comp, Category.id_comp]; rfl

private noncomputable def evalNat {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F1 F2 : PB k × SVect K ⥤ E} (h1 : IsRexBilinear k F1) (h2 : IsRexBilinear k F2)
    (η : F1 ⟶ F2) {p : GoodPoly k} {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ) :
    evalP h1 P ⟶ evalP h2 P :=
  cokernel.desc (matE h1 p P.A)
    (biproduct.map (fun _ : Fin P.n => η.app (compObj p, sv K 1)) ≫ cokernel.π (matE h2 p P.A))
    (by
      have hcomm : matE h1 p P.A ≫ biproduct.map (fun _ : Fin P.n => η.app _) =
          biproduct.map (fun _ : Fin P.m => η.app _) ≫ matE h2 p P.A := by
        apply biproduct.hom_ext'; intro l; apply biproduct.hom_ext; intro j
        simp [matE, rhoAlg_nat h1 h2 η p]
      rw [← Category.assoc, hcomm, Category.assoc, cokernel.condition, comp_zero])

private lemma evalNat_spec {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F1 F2 : PB k × SVect K ⥤ E} (h1 : IsRexBilinear k F1) (h2 : IsRexBilinear k F2)
    (η : F1 ⟶ F2) {p : GoodPoly k} {Z : PB K} {hZ : KillBy p Z} (P : FPres p Z hZ) :
    cokernel.π (matE h1 p P.A) ≫ evalNat h1 h2 η P =
      biproduct.map (fun _ : Fin P.n => η.app (compObj p, sv K 1)) ≫
        cokernel.π (matE h2 p P.A) :=
  cokernel.π_desc _ _ _

private lemma evalNat_map {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [HasCokernels E]
    {F1 F2 : PB k × SVect K ⥤ E} (h1 : IsRexBilinear k F1) (h2 : IsRexBilinear k F2)
    (η : F1 ⟶ F2) {p : GoodPoly k} {Z Z' : PB K} {hZ : KillBy p Z} {hZ' : KillBy p Z'}
    (P : FPres p Z hZ) (P' : FPres p Z' hZ') (f : Z ⟶ Z') :
    evalMap h1 P P' f ≫ evalNat h1 h2 η P' = evalNat h1 h2 η P ≫ evalMap h2 P P' f := by
  obtain ⟨B, hB⟩ := exists_liftMat P P' f
  apply cokernel_hom_ext
  rw [← Category.assoc, evalMap_spec h1 P P' f hB, Category.assoc, evalNat_spec,
    ← Category.assoc (cokernel.π _), evalNat_spec, Category.assoc, evalMap_spec h2 P P' f hB,
    ← Category.assoc, ← Category.assoc]
  congr 1
  apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
  simp [matE, rhoAlg_nat h1 h2 η p]

private lemma evalNat_tr {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F1 F2 : PB k × SVect K ⥤ E} (h1 : IsRexBilinear k F1) (h2 : IsRexBilinear k F2)
    (η : F1 ⟶ F2) {p q : GoodPoly k} (h : p.1 ∣ q.1) {Z : PB K}
    {hp : KillBy p Z} {hq : KillBy q Z} (Pp : FPres p Z hp) (Pq : FPres q Z hq) :
    (trIso h1 h Pp Pq).hom ≫ evalNat h1 h2 η Pp =
      evalNat h1 h2 η Pq ≫ (trIso h2 h Pp Pq).hom := by
  have hch : (changePolyIso h1 h Pp).hom ≫ evalNat h1 h2 η Pp =
      evalNat h1 h2 η (resPres h Pp) ≫ (changePolyIso h2 h Pp).hom := by
    apply cokernel_hom_ext
    rw [← Category.assoc, changePolyIso_spec, Category.assoc, evalNat_spec,
      ← Category.assoc (cokernel.π _), evalNat_spec, Category.assoc, changePolyIso_spec,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
    by_cases hij : i = j
    · subst hij; simp only [biproduct.ι_map_assoc, Category.assoc, biproduct.ι_map,
        biproduct.ι_π_self, Category.comp_id]; exact η.naturality _
    · simp [biproduct.ι_π_ne _ hij]
  dsimp only [trIso]
  rw [Category.assoc, hch, ← Category.assoc, evalNat_map, Category.assoc]

private noncomputable def pChoice {k K : Type u} [Field k] [Field K] [Algebra k K]
    (Z : AlgPB k K) : GoodPoly k := (exists_goodPoly Z.obj Z.property).choose

private lemma pChoice_spec {k K : Type u} [Field k] [Field K] [Algebra k K]
    (Z : AlgPB k K) : KillBy (pChoice Z) Z.obj := (exists_goodPoly Z.obj Z.property).choose_spec

private noncomputable abbrev stdChoice {k K : Type u} [Field k] [Field K] [Algebra k K]
    (Z : AlgPB k K) : FPres (pChoice Z) Z.obj (pChoice_spec Z) :=
  stdPres (pChoice Z) Z.obj (pChoice_spec Z)

private noncomputable def extFun {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) : AlgPB k K ⥤ E := by
  let mapAt (q : GoodPoly k) {Z Z' : AlgPB k K} (h1 : (pChoice Z).1 ∣ q.1)
      (h2 : (pChoice Z').1 ∣ q.1) (f : Z ⟶ Z') :
      evalP hF (stdChoice Z) ⟶ evalP hF (stdChoice Z') :=
    let P1 := stdPres q Z.obj (killBy_of_dvd h1 (pChoice_spec Z))
    let P2 := stdPres q Z'.obj (killBy_of_dvd h2 (pChoice_spec Z'))
    (trIso hF h1 (stdChoice Z) P1).inv ≫ evalMap hF P1 P2 f.hom ≫
      (trIso hF h2 (stdChoice Z') P2).hom
  have indep : ∀ {Z Z' : AlgPB k K} (f : Z ⟶ Z') (q r : GoodPoly k)
      (hq1 : (pChoice Z).1 ∣ q.1) (hq2 : (pChoice Z').1 ∣ q.1)
      (hr1 : (pChoice Z).1 ∣ r.1) (hr2 : (pChoice Z').1 ∣ r.1) (hqr : q.1 ∣ r.1),
      mapAt q hq1 hq2 f = mapAt r hr1 hr2 f := fun f q r hq1 hq2 hr1 hr2 hqr => by
    let Pq1 := stdPres q _ (killBy_of_dvd hq1 (pChoice_spec _))
    let Pq2 := stdPres q _ (killBy_of_dvd hq2 (pChoice_spec _))
    let Pr1 := stdPres r _ (killBy_of_dvd hr1 (pChoice_spec _))
    let Pr2 := stdPres r _ (killBy_of_dvd hr2 (pChoice_spec _))
    rw [← cancel_epi (trIso hF hr1 (stdChoice _) Pr1).hom]
    dsimp only [mapAt]
    rw [Iso.hom_inv_id_assoc, ← trIso_trans hF hq1 hqr (stdChoice _) Pq1 Pr1, Category.assoc,
      Iso.hom_inv_id_assoc, ← trIso_trans hF hq2 hqr (stdChoice _) Pq2 Pr2,
      ← Category.assoc (evalMap hF Pr1 Pr2 _), trIso_nat hF hqr Pq1 Pq2 Pr1 Pr2 f.hom,
      Category.assoc]
  exact
    { obj := fun Z => evalP hF (stdChoice Z)
      map := fun {Z Z'} f =>
        mapAt (gpMul (pChoice Z) (pChoice Z')) (dvd_mul_right _ _) (dvd_mul_left _ _) f
      map_id := fun Z => by
        let R := gpMul (gpMul (pChoice Z) (pChoice Z)) (pChoice Z)
        have hr : (pChoice Z).1 ∣ R.1 := dvd_mul_left _ _
        rw [indep (𝟙 Z) _ R _ _ hr hr (dvd_mul_right _ _)]
        let PR := stdPres R Z.obj (killBy_of_dvd hr (pChoice_spec Z))
        change (trIso hF hr (stdChoice Z) PR).inv ≫ evalMap hF PR PR (𝟙 Z.obj) ≫
          (trIso hF hr (stdChoice Z) PR).hom = 𝟙 _
        rw [evalMap_id, Category.id_comp, (trIso hF hr (stdChoice Z) PR).inv_hom_id]
      map_comp := fun {Z1 Z2 Z3} f g => by
        let Q := gpMul (gpMul (pChoice Z1) (pChoice Z2)) (gpMul (pChoice Z2) (pChoice Z3))
        let R := gpMul Q (gpMul (pChoice Z1) (pChoice Z3))
        have hr1 : (pChoice Z1).1 ∣ R.1 :=
          dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) (dvd_mul_right _ _)
        have hr2 : (pChoice Z2).1 ∣ R.1 :=
          dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) (dvd_mul_right _ _)
        have hr3 : (pChoice Z3).1 ∣ R.1 :=
          dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _)) (dvd_mul_right _ _)
        rw [indep f _ R _ _ hr1 hr2 (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)),
            indep g _ R _ _ hr2 hr3 (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)),
            indep (f ≫ g) _ R _ _ hr1 hr3 (dvd_mul_left _ _)]
        dsimp only [mapAt]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc (evalMap hF _ _ f.hom), evalMap_comp]; rfl }

private noncomputable def extIso {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F)
    {q : GoodPoly k} {Z : AlgPB k K} {hq : KillBy q Z.obj} (P : FPres q Z.obj hq) :
    (extFun hF).obj Z ≅ evalP hF P :=
  let Pr := stdPres (gpMul (pChoice Z) q) Z.obj
    (killBy_of_dvd (dvd_mul_right _ _) (pChoice_spec Z))
  (trIso hF (dvd_mul_right (pChoice Z).1 q.1) (stdChoice Z) Pr).symm ≪≫
    trIso hF (dvd_mul_left q.1 (pChoice Z).1) P Pr

private lemma extIso_tr {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F)
    {p q : GoodPoly k} (h : p.1 ∣ q.1) {Z : AlgPB k K}
    {hp : KillBy p Z.obj} {hq : KillBy q Z.obj} (Pp : FPres p Z.obj hp) (Pq : FPres q Z.obj hq) :
    (extIso hF Pq).hom ≫ (trIso hF h Pp Pq).hom = (extIso hF Pp).hom := by
  let r1 := gpMul (pChoice Z) p
  let r2 := gpMul (pChoice Z) q
  let S := gpMul r1 r2
  have hspZ : (pChoice Z).1 ∣ S.1 := dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hsp : p.1 ∣ S.1 := dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)
  have hsq : q.1 ∣ S.1 := dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _)
  let PS := stdPres S Z.obj (killBy_of_dvd hspZ (pChoice_spec Z))
  have h1 : (trIso hF hspZ (stdChoice Z) PS).hom ≫ (extIso hF Pq).hom =
      (trIso hF hsq Pq PS).hom := by
    let P2 := stdPres r2 Z.obj (killBy_of_dvd (dvd_mul_right _ _) (pChoice_spec Z))
    have ht1 := trIso_trans hF (dvd_mul_right (pChoice Z).1 q.1) (dvd_mul_left r2.1 r1.1)
      (stdChoice Z) P2 PS
    have ht2 := trIso_trans hF (dvd_mul_left q.1 (pChoice Z).1) (dvd_mul_left r2.1 r1.1) Pq P2 PS
    exact ((congrArg (· ≫ (extIso hF Pq).hom) ht1.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((trIso hF _ (stdChoice Z) P2).hom_inv_id_assoc _)).trans ht2)))
  have h2 : (trIso hF hspZ (stdChoice Z) PS).hom ≫ (extIso hF Pp).hom =
      (trIso hF hsp Pp PS).hom := by
    let P1 := stdPres r1 Z.obj (killBy_of_dvd (dvd_mul_right _ _) (pChoice_spec Z))
    have ht1 := trIso_trans hF (dvd_mul_right (pChoice Z).1 p.1) (dvd_mul_right r1.1 r2.1)
      (stdChoice Z) P1 PS
    have ht2 := trIso_trans hF (dvd_mul_left p.1 (pChoice Z).1) (dvd_mul_right r1.1 r2.1) Pp P1 PS
    exact ((congrArg (· ≫ (extIso hF Pp).hom) ht1.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((trIso hF _ (stdChoice Z) P1).hom_inv_id_assoc _)).trans ht2)))
  refine (cancel_epi (trIso hF hspZ (stdChoice Z) PS).hom).mp ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h1).trans ((trIso_trans hF h hsq Pp Pq PS).trans h2.symm))

private lemma extIso_self {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) (Z : AlgPB k K) :
    (extIso hF (stdChoice Z)).hom = 𝟙 _ := by
  dsimp only [extIso, Iso.trans_hom, Iso.symm_hom]
  exact Iso.inv_hom_id _

private lemma extIso_nat {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F)
    {q : GoodPoly k} {Z Z' : AlgPB k K} {hq : KillBy q Z.obj} {hq' : KillBy q Z'.obj}
    (P : FPres q Z.obj hq) (P' : FPres q Z'.obj hq') (f : Z ⟶ Z') :
    (extFun hF).map f ≫ (extIso hF P').hom = (extIso hF P).hom ≫ evalMap hF P P' f.hom := by
  let p12 := gpMul (pChoice Z) (pChoice Z')
  let P12 := stdPres p12 Z.obj (killBy_of_dvd (dvd_mul_right _ _) (pChoice_spec Z))
  let P12' := stdPres p12 Z'.obj (killBy_of_dvd (dvd_mul_left _ _) (pChoice_spec Z'))
  let S := gpMul p12 q
  have hs12 : p12.1 ∣ S.1 := dvd_mul_right _ _
  have hsq : q.1 ∣ S.1 := dvd_mul_left _ _
  have hsZ : (pChoice Z).1 ∣ S.1 := dvd_trans (dvd_mul_right _ _) hs12
  have hsZ' : (pChoice Z').1 ∣ S.1 := dvd_trans (dvd_mul_left _ _) hs12
  let PS := stdPres S Z.obj (killBy_of_dvd hsZ (pChoice_spec Z))
  let PS' := stdPres S Z'.obj (killBy_of_dvd hsZ' (pChoice_spec Z'))
  have hmap : (extFun hF).map f = (trIso hF (dvd_mul_right _ _) (stdChoice Z) P12).inv ≫
      evalMap hF P12 P12' f.hom ≫ (trIso hF (dvd_mul_left _ _) (stdChoice Z') P12').hom := rfl
  rw [hmap]
  have he1 : (extIso hF P).hom = (extIso hF PS).hom ≫ (trIso hF hsq P PS).hom :=
    (extIso_tr hF hsq P PS).symm
  have he2 : (extIso hF P').hom = (extIso hF PS').hom ≫ (trIso hF hsq P' PS').hom :=
    (extIso_tr hF hsq P' PS').symm
  have hm1 : (extIso hF PS).hom ≫ (trIso hF hs12 P12 PS).hom ≫
      (trIso hF (dvd_mul_right _ _) (stdChoice Z) P12).hom = 𝟙 _ := by
    rw [trIso_trans, extIso_tr, extIso_self]
  have hm2 : (trIso hF (dvd_mul_left _ _) (stdChoice Z') P12').hom ≫ (extIso hF PS').hom =
      (trIso hF hs12 P12' PS').inv := by
    refine (cancel_epi (trIso hF hs12 P12' PS').hom).mp ?_
    refine (cancel_epi (extIso hF PS').hom).mp ?_
    have ha : (extIso hF PS').hom ≫ (trIso hF hs12 P12' PS').hom ≫
        (trIso hF (dvd_mul_left _ _) (stdChoice Z') P12').hom = 𝟙 _ :=
      (congrArg (_ ≫ ·) (trIso_trans hF _ hs12 (stdChoice Z') P12' PS')).trans
        ((extIso_tr hF hsZ' (stdChoice Z') PS').trans (extIso_self hF Z'))
    have hL : (extIso hF PS').hom ≫ (trIso hF hs12 P12' PS').hom ≫
        ((trIso hF (dvd_mul_left _ _) (stdChoice Z') P12').hom ≫ (extIso hF PS').hom) =
        (extIso hF PS').hom :=
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
        ((congrArg (· ≫ (extIso hF PS').hom) ha).trans (Category.id_comp _))
    exact hL.trans ((congrArg (_ ≫ ·) (trIso hF hs12 P12' PS').hom_inv_id).trans
      (Category.comp_id _)).symm
  have hi : (extIso hF PS).inv ≫ (trIso hF (dvd_mul_right _ _) (stdChoice Z) P12).inv =
      (trIso hF hs12 P12 PS).hom := by
    refine (cancel_epi (extIso hF PS).hom).mp ?_
    refine (cancel_mono (trIso hF (dvd_mul_right _ _) (stdChoice Z) P12).hom).mp ?_
    have hL : ((extIso hF PS).hom ≫ (extIso hF PS).inv ≫
        (trIso hF (dvd_mul_right _ _) (stdChoice Z) P12).inv) ≫
        (trIso hF (dvd_mul_right _ _) (stdChoice Z) P12).hom = 𝟙 _ := by
      have s1 := (extIso hF PS).hom_inv_id_assoc
        (trIso hF (dvd_mul_right _ _) (stdChoice Z) P12).inv
      exact (congrArg (· ≫ _) s1).trans
        (trIso hF (dvd_mul_right _ _) (stdChoice Z) P12).inv_hom_id
    exact hL.trans (hm1.symm.trans (Category.assoc _ _ _).symm)
  refine (cancel_epi (extIso hF PS).inv).mp ?_
  let hdZ : (pChoice Z).1 ∣ p12.1 := dvd_mul_right _ _
  let hdZ' : (pChoice Z').1 ∣ p12.1 := dvd_mul_left _ _
  have s0 : (extIso hF PS).inv ≫ ((trIso hF hdZ (stdChoice Z) P12).inv ≫
      evalMap hF P12 P12' f.hom ≫ (trIso hF hdZ' (stdChoice Z') P12').hom) ≫ (extIso hF P').hom =
      ((extIso hF PS).inv ≫ (trIso hF hdZ (stdChoice Z) P12).inv) ≫ evalMap hF P12 P12' f.hom ≫
        ((trIso hF hdZ' (stdChoice Z') P12').hom ≫ (extIso hF PS').hom) ≫
          (trIso hF hsq P' PS').hom := by
    rw [he2]
    let a1 : evalP hF PS ⟶ evalP hF (stdChoice Z) := (extIso hF PS).inv
    let a2 : evalP hF (stdChoice Z) ⟶ evalP hF P12 := (trIso hF hdZ (stdChoice Z) P12).inv
    let a3 : evalP hF P12 ⟶ evalP hF P12' := evalMap hF P12 P12' f.hom
    let a4 : evalP hF P12' ⟶ evalP hF (stdChoice Z') := (trIso hF hdZ' (stdChoice Z') P12').hom
    let a5 : evalP hF (stdChoice Z') ⟶ evalP hF PS' := (extIso hF PS').hom
    let a6 : evalP hF PS' ⟶ evalP hF P' := (trIso hF hsq P' PS').hom
    show a1 ≫ (a2 ≫ a3 ≫ a4) ≫ a5 ≫ a6 = (a1 ≫ a2) ≫ a3 ≫ (a4 ≫ a5) ≫ a6
    simp only [Category.assoc]
  refine s0.trans ?_
  rw [hi, hm2]
  calc (trIso hF hs12 P12 PS).hom ≫ evalMap hF P12 P12' f.hom ≫
          (trIso hF hs12 P12' PS').inv ≫ (trIso hF hsq P' PS').hom
      = ((trIso hF hs12 P12 PS).hom ≫ evalMap hF P12 P12' f.hom) ≫
          (trIso hF hs12 P12' PS').inv ≫ (trIso hF hsq P' PS').hom := (Category.assoc _ _ _).symm
    _ = evalMap hF PS PS' f.hom ≫ (trIso hF hsq P' PS').hom := by
        rw [← trIso_nat hF hs12 P12 P12' PS PS' f.hom, Category.assoc,
          (trIso hF hs12 P12' PS').hom_inv_id_assoc]
    _ = (trIso hF hsq P PS).hom ≫ evalMap hF P P' f.hom :=
        trIso_nat hF hsq P P' PS PS' f.hom
    _ = (extIso hF PS).inv ≫ (extIso hF P).hom ≫ evalMap hF P P' f.hom := by
        rw [he1, Category.assoc]; exact ((extIso hF PS).inv_hom_id_assoc _).symm

private noncomputable def extNatTrans {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F1 F2 : PB k × SVect K ⥤ E} (h1 : IsRexBilinear k F1) (h2 : IsRexBilinear k F2)
    (η : F1 ⟶ F2) : extFun h1 ⟶ extFun h2 where
  app Z := evalNat h1 h2 η (stdChoice Z)
  naturality {Z Z'} f := by
    let p12 := gpMul (pChoice Z) (pChoice Z')
    let P1 := stdPres p12 Z.obj (killBy_of_dvd (dvd_mul_right _ _) (pChoice_spec Z))
    let P2 := stdPres p12 Z'.obj (killBy_of_dvd (dvd_mul_left _ _) (pChoice_spec Z'))
    let t1 := trIso h1 (dvd_mul_right _ _) (stdChoice Z) P1
    let t1' := trIso h1 (dvd_mul_left _ _) (stdChoice Z') P2
    let t2 := trIso h2 (dvd_mul_right _ _) (stdChoice Z) P1
    let t2' := trIso h2 (dvd_mul_left _ _) (stdChoice Z') P2
    change (t1.inv ≫ evalMap h1 P1 P2 f.hom ≫ t1'.hom) ≫ evalNat h1 h2 η (stdChoice Z') =
      evalNat h1 h2 η (stdChoice Z) ≫ t2.inv ≫ evalMap h2 P1 P2 f.hom ≫ t2'.hom
    refine (cancel_epi t1.hom).mp ?_
    calc t1.hom ≫ (t1.inv ≫ evalMap h1 P1 P2 f.hom ≫ t1'.hom) ≫ evalNat h1 h2 η (stdChoice Z')
        = evalMap h1 P1 P2 f.hom ≫ t1'.hom ≫ evalNat h1 h2 η (stdChoice Z') := by
          simp only [Category.assoc, t1.hom_inv_id_assoc]
      _ = (evalMap h1 P1 P2 f.hom ≫ evalNat h1 h2 η P2) ≫ t2'.hom := by
          rw [evalNat_tr, Category.assoc]
      _ = evalNat h1 h2 η P1 ≫ evalMap h2 P1 P2 f.hom ≫ t2'.hom := by
          rw [evalNat_map, Category.assoc]
      _ = (t1.hom ≫ evalNat h1 h2 η (stdChoice Z)) ≫ t2.inv ≫ evalMap h2 P1 P2 f.hom ≫ t2'.hom := by
          rw [evalNat_tr, Category.assoc, t2.hom_inv_id_assoc]
      _ = t1.hom ≫ evalNat h1 h2 η (stdChoice Z) ≫ t2.inv ≫ evalMap h2 P1 P2 f.hom ≫ t2'.hom :=
          Category.assoc _ _ _

private lemma extNatTrans_iso {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F1 F2 : PB k × SVect K ⥤ E} (h1 : IsRexBilinear k F1) (h2 : IsRexBilinear k F2)
    (η : F1 ⟶ F2) {q : GoodPoly k} {Z : AlgPB k K} {hq : KillBy q Z.obj} (P : FPres q Z.obj hq) :
    (extNatTrans h1 h2 η).app Z ≫ (extIso h2 P).hom =
      (extIso h1 P).hom ≫ evalNat h1 h2 η P := by
  let hL : (pChoice Z).1 ∣ (gpMul (pChoice Z) q).1 := dvd_mul_right (pChoice Z).1 q.1
  let hR : q.1 ∣ (gpMul (pChoice Z) q).1 := dvd_mul_left q.1 (pChoice Z).1
  let Pr := stdPres (gpMul (pChoice Z) q) Z.obj (killBy_of_dvd hL (pChoice_spec Z))
  let t1 := trIso h1 hL (stdChoice Z) Pr
  let t2 := trIso h2 hL (stdChoice Z) Pr
  change evalNat h1 h2 η (stdChoice Z) ≫ t2.inv ≫ (trIso h2 hR P Pr).hom =
    (t1.inv ≫ (trIso h1 hR P Pr).hom) ≫ evalNat h1 h2 η P
  refine (cancel_epi t1.hom).mp ?_
  rw [← Category.assoc, evalNat_tr, Category.assoc, t2.hom_inv_id_assoc,
    ← Category.assoc t1.hom, ← Category.assoc t1.hom, t1.hom_inv_id, Category.id_comp,
    evalNat_tr]

private lemma extFun_additive {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) : (extFun hF).Additive where
  map_add := fun {Z Z'} {f g} => by
    let q := gpMul (pChoice Z) (pChoice Z')
    let P := stdPres q Z.obj (killBy_of_dvd (dvd_mul_right _ _) (pChoice_spec Z))
    let P' := stdPres q Z'.obj (killBy_of_dvd (dvd_mul_left _ _) (pChoice_spec Z'))
    obtain ⟨e, e', hfg, hf, hg⟩ :
        ∃ (e : (extFun hF).obj Z ≅ evalP hF P) (e' : (extFun hF).obj Z' ≅ evalP hF P'),
          (extFun hF).map (f + g) ≫ e'.hom = e.hom ≫ evalMap hF P P' (f.hom + g.hom) ∧
          (extFun hF).map f ≫ e'.hom = e.hom ≫ evalMap hF P P' f.hom ∧
          (extFun hF).map g ≫ e'.hom = e.hom ≫ evalMap hF P P' g.hom :=
      ⟨extIso hF P, extIso hF P', extIso_nat hF P P' (f + g),
       extIso_nat hF P P' f, extIso_nat hF P P' g⟩
    rw [← cancel_mono e'.hom, Preadditive.add_comp, hfg, hf, hg, evalMap_add, Preadditive.comp_add]

private lemma extFun_linear {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) :
    have := extFun_additive hF; (extFun hF).Linear k := by
  have := extFun_additive hF
  exact
    { map_smul := fun {Z Z'} f c => by
        let q := gpMul (pChoice Z) (pChoice Z')
        let P := stdPres q Z.obj (killBy_of_dvd (dvd_mul_right _ _) (pChoice_spec Z))
        let P' := stdPres q Z'.obj (killBy_of_dvd (dvd_mul_left _ _) (pChoice_spec Z'))
        obtain ⟨e, e', hcf, hf⟩ :
            ∃ (e : (extFun hF).obj Z ≅ evalP hF P) (e' : (extFun hF).obj Z' ≅ evalP hF P'),
              (extFun hF).map (c • f) ≫ e'.hom = e.hom ≫ evalMap hF P P' (c • f.hom) ∧
              (extFun hF).map f ≫ e'.hom = e.hom ≫ evalMap hF P P' f.hom :=
          ⟨extIso hF P, extIso hF P', extIso_nat hF P P' (c • f), extIso_nat hF P P' f⟩
        rw [← cancel_mono e'.hom, Linear.smul_comp, hcf, hf, evalMap_smul, Linear.comp_smul] }

private lemma pb_exists_exact_cok {K : Type u} [Field K] {X Y : PB K} (f : X ⟶ Y) :
    ∃ (Q : PB K) (π : Y ⟶ Q), f ≫ π = 0 ∧ Function.Surjective π.fst ∧
      ∀ y, π.fst y = 0 → ∃ x, f.fst x = y := by
  refine ⟨⟨cokernel f.fst, cokernel f.snd, (pbCokernelIso f).1⟩,
    ⟨cokernel.π f.fst, cokernel.π f.snd, (pbCokernelIso f).2⟩,
    pbHom_ext (cokernel.condition f.fst) (cokernel.condition f.snd),
    (sv_epi_iff_surj (cokernel.π f.fst)).mp inferInstance, fun y hy => ?_⟩
  obtain ⟨s, t, _, ht⟩ := sv_split_cokernel f.fst (cokernel.π f.fst)
    (cokernel.condition f.fst) (cokernelIsCokernel f.fst)
  refine ⟨t y, ?_⟩
  have hty := congrArg (fun m : Y.fst ⟶ Y.fst => m y) ht
  have h1 : (t ≫ f.fst) y = f.fst (t y) := rfl
  have h2 : (𝟙 Y.fst - cokernel.π f.fst ≫ s) y = y - s ((cokernel.π f.fst) y) := rfl
  rw [h1, h2, hy, map_zero, sub_zero] at hty; exact hty

private lemma extFun_presCok {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {Z1 Z2 : AlgPB k K} (f : Z1 ⟶ Z2) :
    PreservesColimit (parallelPair f 0) (extFun hF) := by
  have : (extFun hF).Additive := extFun_additive hF
  obtain ⟨Q0, π0, hw0, hsurj, hexact⟩ := pb_exists_exact_cok f.hom
  have hq3_alg : IsAlgPB k K Q0 := by
    have hEpi : Epi π0.fst := (sv_epi_iff_surj π0.fst).mpr hsurj
    exact isAlgPB_of_epi π0 hEpi Z2.property
  let Z3 : AlgPB k K := ⟨Q0, hq3_alg⟩
  let π : Z2 ⟶ Z3 := ObjectProperty.homMk π0
  have hw : f ≫ π = 0 := ObjectProperty.hom_ext _ hw0
  obtain ⟨hcA⟩ : Nonempty (IsColimit (CokernelCofork.ofπ π hw)) := by
    have hcP := pbCokernelOfFst f.hom π0 hw0 hsurj hexact
    exact ⟨Cofork.IsColimit.mk _
      (fun s => ObjectProperty.homMk (hcP.desc (CokernelCofork.ofπ s.π.hom
        (congrArg InducedCategory.Hom.hom (CokernelCofork.condition s)))))
      (fun s => ObjectProperty.hom_ext _ (hcP.fac _ WalkingParallelPair.one))
      (fun s m hm => ObjectProperty.hom_ext _
        (Cofork.IsColimit.hom_ext hcP
          ((congrArg InducedCategory.Hom.hom hm).trans
            (hcP.fac (CokernelCofork.ofπ s.π.hom _) WalkingParallelPair.one).symm)))⟩
  have hgw : (extFun hF).map f ≫ (extFun hF).map π = 0 := by
    rw [← (extFun hF).map_comp, hw, (extFun hF).map_zero]
  obtain ⟨hcG⟩ : Nonempty (IsColimit (CokernelCofork.ofπ ((extFun hF).map π) hgw)) := by
    obtain ⟨q, hq1, hq2⟩ : ∃ q : GoodPoly k, KillBy q Z1.obj ∧ KillBy q Z2.obj :=
      ⟨gpMul (pChoice Z1) (pChoice Z2),
       killBy_of_dvd (dvd_mul_right _ _) (pChoice_spec Z1),
       killBy_of_dvd (dvd_mul_left _ _) (pChoice_spec Z2)⟩
    have hq3 : KillBy q Z3.obj := LinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := hsurj w
      let πL : (Fin Z2.obj.fst.dim → K) →ₗ[K] (Fin Z3.obj.fst.dim → K) := π0.fst
      have hcomm : (Polynomial.aeval (pbEnd Z3.obj) q.1) (πL v) =
          πL ((Polynomial.aeval (pbEnd Z2.obj) q.1) v) :=
        LinearMap.congr_fun (pbAut_aeval_comm π0 q.1) v
      rw [hq2, LinearMap.zero_apply, map_zero πL] at hcomm
      exact hcomm
    obtain ⟨P1, P2, P3⟩ : Nonempty (FPres q Z1.obj hq1 × FPres q Z2.obj hq2 × FPres q Z3.obj hq3) :=
      ⟨(stdPres q Z1.obj hq1, stdPres q Z2.obj hq2, stdPres q Z3.obj hq3)⟩
    have hevw : evalMap hF P1 P2 f.hom ≫ evalMap hF P2 P3 π0 = 0 := by
      rw [evalMap_comp, hw0, evalMap_zero]
    obtain ⟨hcE⟩ : Nonempty (IsColimit (CokernelCofork.ofπ (evalMap hF P2 P3 π0) hevw)) :=
      ⟨evalMapCokernel hF P1 P2 P3 f.hom π0 hw0 hsurj hexact⟩
    obtain ⟨e1, e2, e3, he12, he23⟩ :
        ∃ (e1 : (extFun hF).obj Z1 ≅ evalP hF P1)
          (e2 : (extFun hF).obj Z2 ≅ evalP hF P2)
          (e3 : (extFun hF).obj Z3 ≅ evalP hF P3),
          (extFun hF).map f ≫ e2.hom = e1.hom ≫ evalMap hF P1 P2 f.hom ∧
          (extFun hF).map π ≫ e3.hom = e2.hom ≫ evalMap hF P2 P3 π0 :=
      ⟨extIso hF P1, extIso hF P2, extIso hF P3, extIso_nat hF P1 P2 f, extIso_nat hF P2 P3 π⟩
    have hsw : ∀ s : CokernelCofork ((extFun hF).map f),
        evalMap hF P1 P2 f.hom ≫ e2.inv ≫ s.π = 0 := fun s => by
      rw [← cancel_epi e1.hom, comp_zero, ← Category.assoc, ← he12, Category.assoc,
        e2.hom_inv_id_assoc, CokernelCofork.condition s]
    exact ⟨Cofork.IsColimit.mk _
      (fun s => e3.hom ≫ hcE.desc (CokernelCofork.ofπ (e2.inv ≫ s.π) (hsw s)))
      (fun s => by
        have hf0 : evalMap hF P2 P3 π0 ≫ hcE.desc (CokernelCofork.ofπ (e2.inv ≫ s.π) (hsw s)) =
            e2.inv ≫ s.π := hcE.fac _ WalkingParallelPair.one
        show (extFun hF).map π ≫ e3.hom ≫ hcE.desc (CokernelCofork.ofπ (e2.inv ≫ s.π) (hsw s)) =
          s.π
        rw [← Category.assoc, he23, Category.assoc, hf0, e2.hom_inv_id_assoc])
      (fun s m hm => by
        have hm0 : (extFun hF).map π ≫ m = s.π := hm
        have hf0 : evalMap hF P2 P3 π0 ≫ hcE.desc (CokernelCofork.ofπ (e2.inv ≫ s.π) (hsw s)) =
            e2.inv ≫ s.π := hcE.fac _ WalkingParallelPair.one
        have hm1 : evalMap hF P2 P3 π0 ≫ e3.inv ≫ m = e2.inv ≫ s.π := by
          rw [← cancel_epi e2.hom, e2.hom_inv_id_assoc, ← Category.assoc, ← he23,
            Category.assoc, e3.hom_inv_id_assoc, hm0]
        rw [← cancel_epi e3.inv, e3.inv_hom_id_assoc]
        exact Cofork.IsColimit.hom_ext hcE (hm1.trans hf0.symm))⟩
  exact preservesColimitOfCokernel (extFun hF) hw hcA hcG

private lemma extFun_isRex {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) : IsRexLinear k (extFun hF) :=
  have : (extFun hF).Additive := extFun_additive hF
  have : ∀ {Z1 Z2 : AlgPB k K} (f : Z1 ⟶ Z2),
      PreservesColimit (parallelPair f 0) (extFun hF) := fun f => extFun_presCok hF f
  ⟨extFun_additive hF, extFun_linear hF,
   Functor.preservesFiniteColimits_of_preservesCokernels (extFun hF)⟩

/-! ### Unit and counit isomorphisms for `rexPrecomp` on `pbTensor k K` -/

private noncomputable instance instHasFiniteBiproductsPB (F : Type u) [Field F] :
    HasFiniteBiproducts (PB F) :=
  HasFiniteBiproducts.of_hasFiniteProducts

private noncomputable instance instHasFiniteBiproductsAlgPB (k K : Type u) [Field k] [Field K]
    [Algebra k K] : HasFiniteBiproducts (AlgPB k K) :=
  HasFiniteBiproducts.of_hasFiniteProducts

private def finMulOneEquiv (d : ℕ) : Fin d ≃ Fin (d * 1) where
  toFun s := finProdFinEquiv (s, (0 : Fin 1))
  invFun idx := (finProdFinEquiv.symm idx).1
  left_inv s := by simp
  right_inv idx := by
    rcases h : finProdFinEquiv.symm idx with ⟨i, j⟩
    have hj : (0 : Fin 1) = j := Subsingleton.elim 0 j
    have hp : ((finProdFinEquiv.symm idx).1, (0 : Fin 1)) = finProdFinEquiv.symm idx := by
      rw [h, hj]
    exact (congrArg finProdFinEquiv hp).trans (finProdFinEquiv.apply_symm_apply idx)

private noncomputable def rpKEquiv (K : Type u) [Field K] {k : Type u} [Field k] [Algebra k K]
    (p : GoodPoly k) : RpK K p ≃ₗ[K] (Fin (p.1.natDegree * 1) → K) :=
  (AdjoinRoot.powerBasis (pMap_monic K p).ne_zero).basis.equivFun.trans
    (LinearEquiv.funCongrLeft K K
      ((finMulOneEquiv p.1.natDegree).symm.trans
        (finCongr ((AdjoinRoot.powerBasis_dim (pMap_monic K p).ne_zero).trans
          (pMap_natDegree K p)).symm)))

private lemma rpKEquiv_rho {k K : Type u} [Field k] [Field K] [Algebra k K]
    (p : GoodPoly k) (r x : RpK K p) :
    ((rhoAlg (isRexBilinear_pbTensor k K) p r :
      (pbTensor k K).obj (compObj p, sv K 1) ⟶ _).hom.fst) (rpKEquiv K p x) =
      rpKEquiv K p (r * x) := by
  let hH := isRexBilinear_pbTensor k K
  let pb := AdjoinRoot.powerBasis (pMap_monic K p).ne_zero
  have hdim : pb.dim = p.1.natDegree :=
    (AdjoinRoot.powerBasis_dim (pMap_monic K p).ne_zero).trans (pMap_natDegree K p)
  have hbase : ∀ (s : Fin p.1.natDegree) (c : K),
      rpKEquiv K p (c • AdjoinRoot.root (pMap K p) ^ (s : ℕ)) =
        c • (Pi.single (finProdFinEquiv (s, (0 : Fin 1))) 1 : Fin (p.1.natDegree * 1) → K) := by
    intro s c
    ext idx; rcases h : finProdFinEquiv.symm idx with ⟨i, j⟩
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    rw [show idx = finProdFinEquiv (i, 0) from finProdFinEquiv.symm_apply_eq.mp h]
    have hpb : AdjoinRoot.root (pMap K p) ^ (s : ℕ) = pb.basis (finCongr hdim.symm s) := by
      simp [pb]
    have hidx : (finMulOneEquiv p.1.natDegree).symm (finProdFinEquiv (i, (0 : Fin 1))) = i :=
      (finMulOneEquiv p.1.natDegree).left_inv i
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; congr 1
    change pb.basis.repr (AdjoinRoot.root (pMap K p) ^ (s : ℕ))
        (finCongr hdim.symm ((finMulOneEquiv p.1.natDegree).symm (finProdFinEquiv (i, 0)))) =
      (Pi.single (M := fun _ : Fin (p.1.natDegree * 1) => K)
        (finProdFinEquiv (s, (0 : Fin 1))) (1 : K)) (finProdFinEquiv (i, 0))
    rw [hidx, hpb, pb.basis.repr_self, Finsupp.single_apply]
    by_cases hsi : s = i
    · subst hsi; simp
    · have h1 : finCongr hdim.symm s ≠ finCongr hdim.symm i := fun e =>
        hsi ((finCongr hdim.symm).injective e)
      have h2 : finProdFinEquiv (i, (0 : Fin 1)) ≠ finProdFinEquiv (s, (0 : Fin 1)) := fun e =>
        hsi (congrArg Prod.fst (finProdFinEquiv.injective e)).symm
      rw [if_neg h1, Pi.single_eq_of_ne h2]
  have hroot : ∀ y : RpK K p,
      ((rhoAlg hH p (AdjoinRoot.root (pMap K p)) :
        (pbTensor k K).obj (compObj p, sv K 1) ⟶ _).hom.fst)
        (rpKEquiv K p y) = rpKEquiv K p (AdjoinRoot.root (pMap K p) * y) := fun y => by
    rw [rhoAlg_root]
    let fL : (Fin (p.1.natDegree * 1) → K) →ₗ[K] (Fin (p.1.natDegree * 1) → K) :=
      ((pbTensor k K).map ((compEnd p (AdjoinRoot.root p.1), 𝟙 (sv K 1)) :
        (compObj p, sv K 1) ⟶ (compObj p, sv K 1))).hom.fst
    change fL (rpKEquiv K p y) = rpKEquiv K p (AdjoinRoot.root (pMap K p) * y)
    have hsumy : y = ∑ s : Fin p.1.natDegree,
        pb.basis.repr y (finCongr hdim.symm s) • pb.basis (finCongr hdim.symm s) := by
      conv_lhs => rw [← pb.basis.sum_repr y]
      rw [← (finCongr hdim.symm).sum_comp]
    conv_lhs => rw [hsumy]
    conv_rhs => rw [hsumy]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    have hs : pb.basis (finCongr hdim.symm s) = AdjoinRoot.root (pMap K p) ^ (s : ℕ) := by simp [pb]
    rw [hs, ← one_smul K (AdjoinRoot.root (pMap K p) ^ (s : ℕ)), hbase s 1, one_smul]
    have hbi : ∀ i : Fin p.1.natDegree, rpEquiv p (AdjoinRoot.root p.1 ^ (i : ℕ)) =
        Pi.single i 1 := fun i => by
      let pbk := AdjoinRoot.powerBasis p.2.1.ne_zero
      let dk := finCongr (AdjoinRoot.powerBasis_dim p.2.1.ne_zero).symm
      have hbk : AdjoinRoot.root p.1 ^ (i : ℕ) = pbk.basis (dk i) := by simp [pbk, dk]
      ext t
      change pbk.basis.repr (AdjoinRoot.root p.1 ^ (i : ℕ)) (dk t) =
        (Pi.single (M := fun _ : Fin p.1.natDegree => k) i 1) t
      rw [hbk, pbk.basis.repr_self, Finsupp.single_apply]
      by_cases hit : i = t
      · subst hit; simp
      · rw [if_neg (fun e => hit (dk.injective e)), Pi.single_eq_of_ne (Ne.symm hit)]
    have hmulk : rpEnd p (AdjoinRoot.root p.1) (Pi.single s 1) =
        rpEquiv p (AdjoinRoot.root p.1 * AdjoinRoot.root p.1 ^ (s : ℕ)) := by
      change rpEquiv p (AdjoinRoot.root p.1 * (rpEquiv p).symm (Pi.single s 1)) = _
      rw [← hbi s, LinearEquiv.symm_apply_apply]
    have hdec : AdjoinRoot.root p.1 * AdjoinRoot.root p.1 ^ (s : ℕ) =
        ∑ i : Fin p.1.natDegree,
          rpEquiv p (AdjoinRoot.root p.1 * AdjoinRoot.root p.1 ^ (s : ℕ)) i •
            AdjoinRoot.root p.1 ^ (i : ℕ) := by
      apply (rpEquiv p).injective; ext i0
      simp [map_sum, map_smul, hbi, Pi.single_apply]
    have hdecK : AdjoinRoot.root (pMap K p) * AdjoinRoot.root (pMap K p) ^ (s : ℕ) =
        ∑ i : Fin p.1.natDegree,
          algebraMap k K (rpEquiv p (AdjoinRoot.root p.1 * AdjoinRoot.root p.1 ^ (s : ℕ)) i) •
            AdjoinRoot.root (pMap K p) ^ (i : ℕ) := by
      have h1 := congrArg (rpToRpK K p) hdec
      have hr : rpToRpK K p (AdjoinRoot.root p.1) = AdjoinRoot.root (pMap K p) := by simp [rpToRpK]
      rw [map_mul, map_pow, hr, map_sum] at h1
      refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_smul, map_pow, hr, Algebra.smul_def, Algebra.smul_def]; rfl
    rw [one_smul, hdecK, map_sum]; simp_rw [hbase]
    ext idx; rcases h : finProdFinEquiv.symm idx with ⟨i', j'⟩
    have hj' : j' = 0 := Subsingleton.elim j' 0; subst hj'
    rw [show idx = finProdFinEquiv (i', 0) from (finProdFinEquiv.eq_symm_apply.mp h.symm).symm]
    have hfL : fL (Pi.single (finProdFinEquiv (s, 0)) 1) (finProdFinEquiv (i', 0)) =
        ∑ i : Fin p.1.natDegree,
          algebraMap k K (rpEnd p (AdjoinRoot.root p.1) (Pi.single i 1) i') *
          ((Pi.single (M := fun _ : Fin (p.1.natDegree * 1) => K)
            (finProdFinEquiv (s, (0 : Fin 1))) (1 : K)) (finProdFinEquiv (i, 0))) := by
      change ∑ i : Fin p.1.natDegree,
        algebraMap k K (rpEnd p (AdjoinRoot.root p.1) (Pi.single i 1)
          (finProdFinEquiv.symm (finProdFinEquiv (i', (0 : Fin 1)))).1) *
        (𝟙 (sv K 1) (fun j0 => (Pi.single (M := fun _ : Fin (p.1.natDegree * 1) => K)
          (finProdFinEquiv (s, (0 : Fin 1))) (1 : K)) (finProdFinEquiv (i, j0))))
          (finProdFinEquiv.symm (finProdFinEquiv (i', (0 : Fin 1)))).2 = _
      rw [finProdFinEquiv.symm_apply_apply]; rfl
    rw [hfL, Finset.sum_eq_single s]
    · simp [hmulk, Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
    · intro i _ hne
      have : finProdFinEquiv (i, (0 : Fin 1)) ≠ finProdFinEquiv (s, 0) := fun he =>
        hne (congrArg Prod.fst (finProdFinEquiv.injective he))
      simp [this]
    · intro h'; exact (h' (Finset.mem_univ s)).elim
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, add_mul, map_add]
    exact congrArg₂ (· + ·) hf hg
  | monomial n c =>
    have hsm : AdjoinRoot.mk (pMap K p) (Polynomial.monomial n c) =
        AdjoinRoot.root (pMap K p) ^ n * algebraMap K (RpK K p) c := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        mul_comm]; rfl
    have hpow : ∀ m : ℕ,
        ((rhoAlg hH p (AdjoinRoot.root (pMap K p) ^ m) :
          (pbTensor k K).obj (compObj p, sv K 1) ⟶ _).hom.fst)
          (rpKEquiv K p x) = rpKEquiv K p (AdjoinRoot.root (pMap K p) ^ m * x) := fun m => by
      induction m with
      | zero => rw [pow_zero, map_one, one_mul]; rfl
      | succ m ih =>
        rw [pow_succ, rhoAlg_mul]
        change ((rhoAlg hH p (AdjoinRoot.root (pMap K p)) : _ ⟶ _).hom.fst)
          (((rhoAlg hH p (AdjoinRoot.root (pMap K p) ^ m) : _ ⟶ _).hom.fst) (rpKEquiv K p x)) = _
        rw [ih, hroot, ← mul_assoc, mul_comm (AdjoinRoot.root (pMap K p))]
    have hc : ∀ y : RpK K p,
        ((rhoAlg hH p (algebraMap K (RpK K p) c) :
          (pbTensor k K).obj (compObj p, sv K 1) ⟶ _).hom.fst) (rpKEquiv K p y) =
          rpKEquiv K p (algebraMap K (RpK K p) c * y) := fun y => by
      rw [rhoAlg_K, ← Algebra.smul_def, map_smul]
      ext idx
      have hval : ((svTensor k K).map
          ((𝟙 (sv k p.1.natDegree), kSc K c) :
            (sv k p.1.natDegree, sv K 1) ⟶ (sv k p.1.natDegree, sv K 1)))
          (rpKEquiv K p y) idx = c * rpKEquiv K p y idx := by
        rcases h : finProdFinEquiv.symm idx with ⟨i', j'⟩
        change (∑ i : Fin p.1.natDegree,
          algebraMap k K ((Pi.single i (1 : k) : Fin p.1.natDegree → k)
            (finProdFinEquiv.symm idx).1) *
            (c * rpKEquiv K p y (finProdFinEquiv (i, (finProdFinEquiv.symm idx).2)))) = _
        rw [h, Finset.sum_eq_single i']
        · simp [finProdFinEquiv.symm_apply_eq.mp h]
        · intro i _ hne; simp [hne]
        · intro h'; exact (h' (Finset.mem_univ i')).elim
      exact hval
    rw [hsm, rhoAlg_mul]
    change ((rhoAlg hH p (algebraMap K (RpK K p) c) : _ ⟶ _).hom.fst)
      (((rhoAlg hH p (AdjoinRoot.root (pMap K p) ^ n) : _ ⟶ _).hom.fst) (rpKEquiv K p x)) = _
    rw [hpow n, hc, ← mul_assoc, mul_comm (algebraMap K (RpK K p) c)]

private lemma pbAut_pbTensor_comp {k K : Type u} [Field k] [Field K] [Algebra k K]
    (p : GoodPoly k) :
    pbAut ((pbTensor k K).obj (compObj p, sv K 1)).obj =
      (svTensor k K).map ((rpEnd p (AdjoinRoot.root p.1), 𝟙 (sv K 1)) :
        (sv k p.1.natDegree, sv K 1) ⟶ (sv k p.1.natDegree, sv K 1)) := by
  let f2 : sv K (p.1.natDegree * 1) ⟶ sv K (p.1.natDegree * 1) :=
    (svTensor k K).map ((rpEnd p (AdjoinRoot.root p.1), 𝟙 (sv K 1)) :
      (sv k p.1.natDegree, sv K 1) ⟶ (sv k p.1.natDegree, sv K 1))
  let fi1 : sv K (p.1.natDegree * 1) ⟶ sv K (p.1.natDegree * 1) :=
    (svTensor k K).map ((𝟙 (sv k p.1.natDegree), 𝟙 (sv K 1)) :
      (sv k p.1.natDegree, sv K 1) ⟶ (sv k p.1.natDegree, sv K 1))
  have hdef : pbAut ((pbTensor k K).obj (compObj p, sv K 1)).obj = f2 ≫ fi1 := rfl
  have hid : fi1 = 𝟙 _ := (svTensor k K).map_id (sv k p.1.natDegree, sv K 1)
  rw [hdef, hid, Category.comp_id]

private noncomputable def algGenMor {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : AlgPB k K} {hZ : KillBy p Z.obj} (P : FPres p Z.obj hZ) (j : Fin P.n) :
    (pbTensor k K).obj (compObj p, sv K 1) ⟶ Z :=
  let L : sv K (p.1.natDegree * 1) ⟶ Z.obj.fst :=
    { toFun := fun v => zAct hZ ((rpKEquiv K p).symm v) (P.gen j)
      map_add' := fun _ _ => by simp [map_add]
      map_smul' := fun _ _ => by simp [map_smul] }
  let z1 : Z.obj.fst ⟶ Z.obj.snd := Z.obj.iso.hom.1
  let zi1 : Z.obj.snd ⟶ Z.obj.fst := Z.obj.iso.inv.1
  let z2 : Z.obj.fst ⟶ Z.obj.snd := Z.obj.iso.hom.2
  have hzi : zi1 ≫ z1 = 𝟙 Z.obj.snd := congrArg Prod.fst Z.obj.iso.inv_hom_id
  have hid1 : (((pbTensor k K).obj (compObj p, sv K 1)).obj.iso.hom.1 :
      sv K (p.1.natDegree * 1) ⟶ sv K (p.1.natDegree * 1)) = 𝟙 _ :=
    (svTensor k K).map_id (sv k p.1.natDegree, sv K 1)
  have hrootL : pbAut ((pbTensor k K).obj (compObj p, sv K 1)).obj ≫ L = L ≫ pbAut Z.obj :=
    sv_hom_ext fun v i => by
      have hp1 : pbAut ((pbTensor k K).obj (compObj p, sv K 1)).obj =
          (rhoAlg (isRexBilinear_pbTensor k K) p (AdjoinRoot.root (pMap K p)) :
            (pbTensor k K).obj (compObj p, sv K 1) ⟶ _).hom.fst := by
        rw [rhoAlg_root]; exact pbAut_pbTensor_comp p
      change L (pbAut ((pbTensor k K).obj (compObj p, sv K 1)).obj v) i = pbAut Z.obj (L v) i
      rw [hp1, ← (rpKEquiv K p).apply_symm_apply v, rpKEquiv_rho]
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply, map_mul,
        Module.End.mul_eq_comp, LinearMap.comp_apply, zAct_root]
  ObjectProperty.homMk
    { fst := L
      snd := L ≫ z1
      w := Prod.ext
        (by
          let t1 : sv K (p.1.natDegree * 1) ⟶ sv K (p.1.natDegree * 1) :=
            ((pbTensor k K).obj (compObj p, sv K 1)).obj.iso.hom.1
          have ht1 : t1 = 𝟙 _ := hid1
          show L ≫ z1 = t1 ≫ L ≫ z1
          rw [ht1, Category.id_comp])
        (by
          let t2 : sv K (p.1.natDegree * 1) ⟶ sv K (p.1.natDegree * 1) :=
            ((pbTensor k K).obj (compObj p, sv K 1)).obj.iso.hom.2
          have ht2 : t2 = pbAut ((pbTensor k K).obj (compObj p, sv K 1)).obj :=
            (pbAut_pbTensor_comp p).symm
          have hpbZ : pbAut Z.obj = z2 ≫ zi1 := rfl
          show L ≫ z2 = t2 ≫ L ≫ z1
          have h1 : (L ≫ pbAut Z.obj) ≫ z1 = L ≫ z2 := by
            rw [hpbZ, Category.assoc, Category.assoc, hzi, Category.comp_id]
          rw [← h1, ← hrootL, ← ht2]; exact Category.assoc t2 L z1) }

private noncomputable def algPiMor {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : AlgPB k K} {hZ : KillBy p Z.obj} (P : FPres p Z.obj hZ) :
    (⨁ fun _ : Fin P.n => (pbTensor k K).obj (compObj p, sv K 1)) ⟶ Z :=
  biproduct.desc (algGenMor P)

private lemma algPiMor_w {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : AlgPB k K} {hZ : KillBy p Z.obj} (P : FPres p Z.obj hZ) :
    matE (isRexBilinear_pbTensor k K) p P.A ≫ algPiMor P = 0 := by
  let hH := isRexBilinear_pbTensor k K
  apply biproduct.hom_ext'; intro l
  apply ObjectProperty.hom_ext _
  have hfst : (biproduct.ι _ l ≫ matE hH p P.A ≫ algPiMor P).hom.fst = 0 := sv_hom_ext fun v i => by
    rw [← Category.assoc, ι_matE, Preadditive.sum_comp]
    simp only [algPiMor, Category.assoc, biproduct.ι_desc]
    have hfsum : ∀ (s : Finset (Fin P.n))
        (fn : Fin P.n → ((pbTensor k K).obj (compObj p, sv K 1) ⟶ Z)),
        (∑ a ∈ s, fn a).hom.fst = ∑ a ∈ s, (fn a).hom.fst := fun s fn => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    rw [hfsum, LinearMap.sum_apply, Finset.sum_apply]
    have hterm : ∀ j, (rhoAlg hH p (P.A l j) ≫ algGenMor P j).hom.fst v =
        zAct hZ ((rpKEquiv K p).symm v) (zAct hZ (P.A l j) (P.gen j)) := fun j => by
      change zAct hZ ((rpKEquiv K p).symm ((rhoAlg hH p (P.A l j)).hom.fst v)) (P.gen j) = _
      conv_lhs => rw [← (rpKEquiv K p).apply_symm_apply v, rpKEquiv_rho,
        LinearEquiv.symm_apply_apply, mul_comm, map_mul]
      rfl
    simp_rw [hterm, ← Finset.sum_apply, ← map_sum, P.rel_zero l, map_zero]; rfl
  refine pbHom_ext hfst ?_
  let g0 := (biproduct.ι _ l ≫ matE hH p P.A ≫ algPiMor P).hom
  let t1 : sv K (p.1.natDegree * 1) ⟶ sv K (p.1.natDegree * 1) :=
    ((pbTensor k K).obj (compObj p, sv K 1)).obj.iso.hom.1
  have ht1 : t1 = 𝟙 _ := (svTensor k K).map_id (sv k p.1.natDegree, sv K 1)
  have hw : (g0.fst : sv K (p.1.natDegree * 1) ⟶ Z.obj.fst) ≫
      (Z.obj.iso.hom.1 : Z.obj.fst ⟶ Z.obj.snd) =
      t1 ≫ (g0.snd : sv K (p.1.natDegree * 1) ⟶ Z.obj.snd) :=
    congrArg Prod.fst g0.w
  have h01 : (g0.fst : sv K (p.1.natDegree * 1) ⟶ Z.obj.fst) ≫
      (Z.obj.iso.hom.1 : Z.obj.fst ⟶ Z.obj.snd) = 0 := by
    rw [show g0.fst = 0 from hfst]; exact zero_comp
  have h02 : t1 ≫ (g0.snd : sv K (p.1.natDegree * 1) ⟶ Z.obj.snd) = g0.snd := by
    rw [ht1]; exact Category.id_comp _
  exact (h02.symm.trans (hw.symm.trans h01))

private noncomputable def algPiIsCokernel {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {Z : AlgPB k K} {hZ : KillBy p Z.obj} (P : FPres p Z.obj hZ) :
    IsColimit (CokernelCofork.ofπ (algPiMor P) (algPiMor_w P)) := by
  let hH := isRexBilinear_pbTensor k K
  let W0 := (pbTensor k K).obj (compObj p, sv K 1)
  have hfsum : ∀ {m : ℕ} {Y Y' : AlgPB k K} (s : Finset (Fin m)) (fn : Fin m → (Y ⟶ Y')),
      (∑ a ∈ s, fn a).hom.fst = ∑ a ∈ s, (fn a).hom.fst := fun s fn => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have h1gen : ∀ (j : Fin P.n) (r : RpK K p),
      (algPiMor P).hom.fst ((biproduct.ι (fun _ : Fin P.n => W0) j).hom.fst (rpKEquiv K p r)) =
        zAct hZ r (P.gen j) := fun j r => by
    have hcomp : biproduct.ι (fun _ : Fin P.n => W0) j ≫ algPiMor P = algGenMor P j :=
      biproduct.ι_desc (algGenMor P) j
    change (biproduct.ι (fun _ : Fin P.n => W0) j ≫ algPiMor P).hom.fst (rpKEquiv K p r) = _
    rw [hcomp]
    change zAct hZ ((rpKEquiv K p).symm (rpKEquiv K p r)) (P.gen j) = _
    rw [LinearEquiv.symm_apply_apply]
  have hsurj : Function.Surjective (algPiMor P).hom.fst := fun z => by
    obtain ⟨u, hu⟩ := P.surj z
    refine ⟨∑ j, (biproduct.ι (fun _ : Fin P.n => W0) j).hom.fst (rpKEquiv K p (u j)), ?_⟩
    rw [map_sum]; simp_rw [h1gen]; exact hu
  have hexact : ∀ y, (algPiMor P).hom.fst y = 0 →
      ∃ x, (matE hH p P.A).hom.fst x = y := fun y hy => by
    let u (j : Fin P.n) : RpK K p :=
      (rpKEquiv K p).symm ((biproduct.π (fun _ : Fin P.n => W0) j).hom.fst y)
    have hsum : y = ∑ j, (biproduct.ι (fun _ : Fin P.n => W0) j).hom.fst (rpKEquiv K p (u j)) := by
      have ht := congrArg (fun g : (⨁ fun _ : Fin P.n => W0) ⟶ (⨁ fun _ : Fin P.n => W0) =>
        g.hom.fst y) (biproduct.total (f := fun _ : Fin P.n => W0))
      have hsf : (∑ j : Fin P.n, biproduct.π (fun _ : Fin P.n => W0) j ≫
          biproduct.ι (fun _ : Fin P.n => W0) j).hom.fst y =
          ∑ j : Fin P.n, (biproduct.ι (fun _ : Fin P.n => W0) j).hom.fst
            ((biproduct.π (fun _ : Fin P.n => W0) j).hom.fst y) := by
        rw [hfsum]; exact LinearMap.sum_apply _ _ _
      rw [hsf] at ht
      refine ht.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
      exact congrArg (biproduct.ι (fun _ : Fin P.n => W0) j).hom.fst
        ((rpKEquiv K p).apply_symm_apply _).symm
    have hu0 : P.pi u = 0 := by
      rw [hsum, map_sum] at hy; simp_rw [h1gen] at hy; exact hy
    obtain ⟨w, hw⟩ := P.exact u hu0
    refine ⟨∑ l, (biproduct.ι (fun _ : Fin P.m => W0) l).hom.fst (rpKEquiv K p (w l)), ?_⟩
    rw [map_sum, hsum]
    have hml : ∀ l : Fin P.m,
        (matE hH p P.A).hom.fst
          ((biproduct.ι (fun _ : Fin P.m => W0) l).hom.fst (rpKEquiv K p (w l))) =
          ∑ j : Fin P.n, (biproduct.ι (fun _ : Fin P.n => W0) j).hom.fst
            (rpKEquiv K p (w l * P.A l j)) := fun l => by
      change (biproduct.ι (fun _ : Fin P.m => W0) l ≫ matE hH p P.A).hom.fst
        (rpKEquiv K p (w l)) = _
      rw [ι_matE, hfsum]
      refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      change (biproduct.ι (fun _ : Fin P.n => W0) j).hom.fst
        ((rhoAlg hH p (P.A l j) : W0 ⟶ W0).hom.fst (rpKEquiv K p (w l))) = _
      exact congrArg (biproduct.ι (fun _ : Fin P.n => W0) j).hom.fst
        ((rpKEquiv_rho p (P.A l j) (w l)).trans (congrArg (rpKEquiv K p) (mul_comm _ _)))
    simp_rw [hml]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    let ιL : (Fin W0.obj.fst.dim → K) →ₗ[K] (Fin (⨁ fun _ : Fin P.n => W0).obj.fst.dim → K) :=
      (biproduct.ι (fun _ : Fin P.n => W0) j).hom.fst
    change ∑ l, ιL (rpKEquiv K p (w l * P.A l j)) = ιL (rpKEquiv K p (u j))
    rw [← hw j, map_sum (rpKEquiv K p)]; exact (map_sum ιL _ _).symm
  have hcP := pbCokernelOfFst (matE hH p P.A).hom (algPiMor P).hom
    (show (matE hH p P.A).hom ≫ (algPiMor P).hom = 0 from
      congrArg InducedCategory.Hom.hom (algPiMor_w P)) hsurj hexact
  exact Classical.choice ⟨Cofork.IsColimit.mk (CokernelCofork.ofπ (algPiMor P) (algPiMor_w P))
    (fun s => ObjectProperty.homMk (hcP.desc (CokernelCofork.ofπ s.π.hom
      (congrArg InducedCategory.Hom.hom (CokernelCofork.condition s)))))
    (fun s => ObjectProperty.hom_ext _ (hcP.fac _ WalkingParallelPair.one))
    (fun s m hm => ObjectProperty.hom_ext _ (Cofork.IsColimit.hom_ext hcP
      ((congrArg InducedCategory.Hom.hom hm).trans
        (hcP.fac (CokernelCofork.ofπ s.π.hom _) WalkingParallelPair.one).symm)))⟩

private lemma rhoAlg_precomp {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    (G : ObjectProperty.FullSubcategory (IsRexLinear k (C := AlgPB k K) (D := E)))
    (p : GoodPoly k) (r : RpK K p) :
    (rhoAlg ((rexPrecomp k (isRexBilinear_pbTensor k K) E).obj G).property p r :
        G.obj.obj ((pbTensor k K).obj (compObj p, sv K 1)) ⟶
          G.obj.obj ((pbTensor k K).obj (compObj p, sv K 1))) =
      G.obj.map (rhoAlg (isRexBilinear_pbTensor k K) p r :
        (pbTensor k K).obj (compObj p, sv K 1) ⟶ (pbTensor k K).obj (compObj p, sv K 1)) := by
  let hH := isRexBilinear_pbTensor k K
  let hHG := ((rexPrecomp k hH E).obj G).property
  have : G.obj.Additive := G.property.1
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, map_add]
    exact (congrArg₂ (· + ·) hf hg).trans G.obj.map_add.symm
  | monomial n c =>
    have hsm : AdjoinRoot.mk (pMap K p) (Polynomial.monomial n c) =
        algebraMap K (RpK K p) c * AdjoinRoot.root (pMap K p) ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rfl
    rw [hsm, rhoAlg_mul, rhoAlg_mul, G.obj.map_comp, rhoAlg_K, rhoAlg_K]; clear hsm; congr 1
    induction n with
    | zero => rw [pow_zero, map_one, map_one]; exact (G.obj.map_id _).symm
    | succ n ih =>
      rw [pow_succ, rhoAlg_mul, rhoAlg_mul, G.obj.map_comp, ih, rhoAlg_root, rhoAlg_root]; rfl

private noncomputable def mapBiprodIso {C D : Type u} [SmallCategory C] [SmallCategory D]
    [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    (G : C ⥤ D) [G.Additive] {n : ℕ} (f : Fin n → C) :
    (⨁ fun i => G.obj (f i)) ≅ G.obj (⨁ f) where
  hom := biproduct.desc fun i => G.map (biproduct.ι f i)
  inv := biproduct.lift fun j => G.map (biproduct.π f j)
  hom_inv_id := by
    apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, ← G.map_comp,
      Category.id_comp]
    by_cases h : i = j
    · subst h; simp
    · rw [biproduct.ι_π_ne f h, biproduct.ι_π_ne _ h, G.map_zero]
  inv_hom_id := by
    rw [biproduct.lift_desc]
    simp_rw [← G.map_comp]
    rw [← G.map_sum, biproduct.total, G.map_id]

private noncomputable def unitObjIso {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    (G : ObjectProperty.FullSubcategory (IsRexLinear k (C := AlgPB k K) (D := E)))
    {p : GoodPoly k} {Z : AlgPB k K} {hZ : KillBy p Z.obj} (P : FPres p Z.obj hZ) :
    evalP ((rexPrecomp k (isRexBilinear_pbTensor k K) E).obj G).property P ≅ G.obj.obj Z :=
  let hH := isRexBilinear_pbTensor k K
  let hHG := ((rexPrecomp k hH E).obj G).property
  have : G.obj.Additive := G.property.1
  have : PreservesFiniteColimits G.obj := G.property.2.2
  have hgw : G.obj.map (matE hH p P.A) ≫ G.obj.map (algPiMor P) = 0 := by
    rw [← G.obj.map_comp, algPiMor_w P, G.obj.map_zero]
  let hcG := mapCokernelCoforkIsColimit G.obj (algPiMor_w P) hgw (algPiIsCokernel P)
  let bI (t : ℕ) : (⨁ fun _ : Fin t => ((rexPrecomp k hH E).obj G).obj.obj (compObj p, sv K 1)) ≅
      G.obj.obj (⨁ fun _ : Fin t => (pbTensor k K).obj (compObj p, sv K 1)) :=
    mapBiprodIso G.obj (fun _ : Fin t => (pbTensor k K).obj (compObj p, sv K 1))
  have hsq : matE hHG p P.A ≫ (bI P.n).hom = (bI P.m).hom ≫ G.obj.map (matE hH p P.A) := by
    refine (cancel_mono (bI P.n).inv).mp ?_
    rw [Category.assoc, (bI P.n).hom_inv_id, Category.comp_id]
    apply biproduct.hom_ext'; intro l; apply biproduct.hom_ext; intro j
    let fH (t : ℕ) : Fin t → AlgPB k K := fun _ => (pbTensor k K).obj (compObj p, sv K 1)
    let fE (t : ℕ) : Fin t → E :=
      fun _ => ((rexPrecomp k hH E).obj G).obj.obj (compObj p, sv K 1)
    have hL : (biproduct.ι (fE P.m) l ≫ matE hHG p P.A) ≫ biproduct.π (fE P.n) j =
        rhoAlg hHG p (P.A l j) :=
      (congrArg (· ≫ _) (biproduct.ι_matrix _ l)).trans (biproduct.lift_π _ j)
    have s1 : biproduct.ι (fE P.m) l ≫ (bI P.m).hom = G.obj.map (biproduct.ι (fH P.m) l) :=
      biproduct.ι_desc _ l
    have s2 : (bI P.n).inv ≫ biproduct.π (fE P.n) j = G.obj.map (biproduct.π (fH P.n) j) :=
      biproduct.lift_π _ j
    have hR : (biproduct.ι (fE P.m) l ≫ ((bI P.m).hom ≫ G.obj.map (matE hH p P.A)) ≫
        (bI P.n).inv) ≫ biproduct.π (fE P.n) j = G.obj.map (rhoAlg hH p (P.A l j)) := by
      have ha : (biproduct.ι (fE P.m) l ≫ ((bI P.m).hom ≫ G.obj.map (matE hH p P.A)) ≫
          (bI P.n).inv) ≫ biproduct.π (fE P.n) j =
          (biproduct.ι (fE P.m) l ≫ (bI P.m).hom) ≫ G.obj.map (matE hH p P.A) ≫
            ((bI P.n).inv ≫ biproduct.π (fE P.n) j) := by simp only [Category.assoc]
      have hm : biproduct.ι (fH P.m) l ≫ matE hH p P.A ≫ biproduct.π (fH P.n) j =
          rhoAlg hH p (P.A l j) :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (biproduct.ι_matrix _ l)).trans (biproduct.lift_π _ j))
      rw [ha, s1, s2]
      exact (congrArg (G.obj.map (biproduct.ι (fH P.m) l) ≫ ·) (G.obj.map_comp _ _).symm).trans
        ((G.obj.map_comp _ _).symm.trans (congrArg G.obj.map hm))
    exact hL.trans ((rhoAlg_precomp G p (P.A l j)).trans hR.symm)
  have hhomw : matE hHG p P.A ≫ (bI P.n).hom ≫ G.obj.map (algPiMor P) = 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hsq).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hgw).trans comp_zero)))
  let hom0 : evalP hHG P ⟶ G.obj.obj Z :=
    cokernel.desc (matE hHG p P.A) ((bI P.n).hom ≫ G.obj.map (algPiMor P)) hhomw
  have hex : ∃ inv0 : G.obj.obj Z ⟶ evalP hHG P, hom0 ≫ inv0 = 𝟙 _ ∧ inv0 ≫ hom0 = 𝟙 _ := by
    have hinvw : G.obj.map (matE hH p P.A) ≫ (bI P.n).inv ≫ cokernel.π (matE hHG p P.A) = 0 :=
      (cancel_epi (bI P.m).hom).mp (by
        have s1 : (bI P.m).hom ≫ G.obj.map (matE hH p P.A) ≫ (bI P.n).inv ≫
            cokernel.π (matE hHG p P.A) =
            matE hHG p P.A ≫ ((bI P.n).hom ≫ (bI P.n).inv) ≫ cokernel.π (matE hHG p P.A) := by
          rw [← Category.assoc, ← hsq]; simp only [Category.assoc]
        rw [comp_zero, s1, (bI P.n).hom_inv_id, Category.id_comp, cokernel.condition])
    let inv0 := hcG.desc (CokernelCofork.ofπ ((bI P.n).inv ≫ cokernel.π (matE hHG p P.A)) hinvw)
    have hfac : G.obj.map (algPiMor P) ≫ inv0 =
        (bI P.n).inv ≫ cokernel.π (matE hHG p P.A) := hcG.fac _ WalkingParallelPair.one
    have h1 : cokernel.π (matE hHG p P.A) ≫ hom0 =
        (bI P.n).hom ≫ G.obj.map (algPiMor P) := cokernel.π_desc _ _ _
    exact ⟨inv0,
      cokernel_hom_ext (by
        rw [← Category.assoc, h1, Category.assoc, hfac, (bI P.n).hom_inv_id_assoc,
          Category.comp_id]),
      Cofork.IsColimit.hom_ext hcG (by
        show G.obj.map (algPiMor P) ≫ inv0 ≫ hom0 = G.obj.map (algPiMor P) ≫ 𝟙 _
        rw [← Category.assoc, hfac, Category.assoc, h1, (bI P.n).inv_hom_id_assoc,
          Category.comp_id])⟩
  { hom := hom0, inv := hex.choose, hom_inv_id := hex.choose_spec.1,
    inv_hom_id := hex.choose_spec.2 }

private lemma unitObjIso_spec {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    (G : ObjectProperty.FullSubcategory (IsRexLinear k (C := AlgPB k K) (D := E)))
    {p : GoodPoly k} {Z : AlgPB k K} {hZ : KillBy p Z.obj} (P : FPres p Z.obj hZ) :
    cokernel.π (matE ((rexPrecomp k (isRexBilinear_pbTensor k K) E).obj G).property p P.A) ≫
      (unitObjIso G P).hom =
      (biproduct.desc (f := fun _ : Fin P.n =>
          ((rexPrecomp k (isRexBilinear_pbTensor k K) E).obj G).obj.obj (compObj p, sv K 1))
        fun j : Fin P.n =>
          G.obj.map (biproduct.ι (fun _ : Fin P.n => (pbTensor k K).obj (compObj p, sv K 1)) j)) ≫
        G.obj.map (algPiMor P) :=
  cokernel.π_desc _ _ _

private lemma unitObjIso_nat {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    (G : ObjectProperty.FullSubcategory (IsRexLinear k (C := AlgPB k K) (D := E)))
    {p : GoodPoly k} {Z Z' : AlgPB k K} {hZ : KillBy p Z.obj} {hZ' : KillBy p Z'.obj}
    (P : FPres p Z.obj hZ) (P' : FPres p Z'.obj hZ') (f : Z ⟶ Z') :
    evalMap ((rexPrecomp k (isRexBilinear_pbTensor k K) E).obj G).property P P' f.hom ≫
      (unitObjIso G P').hom = (unitObjIso G P).hom ≫ G.obj.map f := by
  let hH := isRexBilinear_pbTensor k K
  let hHG := ((rexPrecomp k hH E).obj G).property
  have : G.obj.Additive := G.property.1
  obtain ⟨B, hB⟩ := exists_liftMat P P' f.hom
  have hrhoG : ∀ r : RpK K p, _ := rhoAlg_precomp G p
  have hBpi : matE hH p B ≫ algPiMor P' = algPiMor P ≫ f := by
    apply biproduct.hom_ext'; intro i; apply ObjectProperty.hom_ext _
    have hfst : (biproduct.ι _ i ≫ matE hH p B ≫ algPiMor P').hom.fst =
        (algGenMor P i ≫ f).hom.fst := sv_hom_ext fun v t => by
      rw [← Category.assoc, ι_matE, Preadditive.sum_comp]
      simp only [algPiMor, Category.assoc, biproduct.ι_desc]
      have hfsum : ∀ (s : Finset (Fin P'.n))
          (fn : Fin P'.n → ((pbTensor k K).obj (compObj p, sv K 1) ⟶ Z')),
          (∑ a ∈ s, fn a).hom.fst = ∑ a ∈ s, (fn a).hom.fst := fun s fn => by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [hfsum, LinearMap.sum_apply, Finset.sum_apply]
      have ht : ∀ j, (rhoAlg hH p (B i j) ≫ algGenMor P' j).hom.fst v =
          zAct hZ' ((rpKEquiv K p).symm v) (zAct hZ' (B i j) (P'.gen j)) := fun j => by
        change zAct hZ' ((rpKEquiv K p).symm ((rhoAlg hH p (B i j)).hom.fst v)) (P'.gen j) = _
        conv_lhs => rw [← (rpKEquiv K p).apply_symm_apply v, rpKEquiv_rho,
          LinearEquiv.symm_apply_apply, mul_comm, map_mul]
        rfl
      simp_rw [ht, ← Finset.sum_apply, ← map_sum]
      change zAct hZ' ((rpKEquiv K p).symm v) (P'.pi (B i)) t =
        f.hom.fst (zAct hZ ((rpKEquiv K p).symm v) (P.gen i)) t
      rw [hB i, zAct_comm hZ hZ' f.hom]
    simp only [algPiMor, ← Category.assoc, biproduct.ι_desc]
    refine pbHom_ext hfst ?_
    let t1 : sv K (p.1.natDegree * 1) ⟶ sv K (p.1.natDegree * 1) :=
      ((pbTensor k K).obj (compObj p, sv K 1)).obj.iso.hom.1
    have ht1 : t1 = 𝟙 _ := (svTensor k K).map_id (sv k p.1.natDegree, sv K 1)
    let m1 := (biproduct.ι (fun _ : Fin P.n => (pbTensor k K).obj (compObj p, sv K 1)) i ≫
      matE hH p B ≫ algPiMor P').hom
    let m2 := (algGenMor P i ≫ f).hom
    have hsnd : ∀ (u : ((pbTensor k K).obj (compObj p, sv K 1)).obj ⟶ Z'.obj),
        u.snd = (u.fst : sv K (p.1.natDegree * 1) ⟶ Z'.obj.fst) ≫
          (Z'.obj.iso.hom.1 : Z'.obj.fst ⟶ Z'.obj.snd) := fun u => by
      let us : sv K (p.1.natDegree * 1) ⟶ Z'.obj.snd := u.snd
      have hw : (u.fst : sv K (p.1.natDegree * 1) ⟶ Z'.obj.fst) ≫
          (Z'.obj.iso.hom.1 : Z'.obj.fst ⟶ Z'.obj.snd) = t1 ≫ us := congrArg Prod.fst u.w
      rw [ht1, Category.id_comp] at hw; exact hw.symm
    show m1.snd = m2.snd
    rw [hsnd m1, hsnd m2, show m1.fst = m2.fst from hfst]
  apply cokernel_hom_ext
  rw [← Category.assoc, evalMap_spec hHG P P' f.hom hB, Category.assoc, unitObjIso_spec,
    ← Category.assoc (cokernel.π _), unitObjIso_spec, Category.assoc, ← G.obj.map_comp, ← hBpi,
    G.obj.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1; apply biproduct.hom_ext'; intro i
  let ιH := biproduct.ι (fun _ : Fin P.n => (pbTensor k K).obj (compObj p, sv K 1))
  let ιH' := biproduct.ι (fun _ : Fin P'.n => (pbTensor k K).obj (compObj p, sv K 1))
  let fE (t : ℕ) : Fin t → E :=
    fun _ => ((rexPrecomp k hH E).obj G).obj.obj (compObj p, sv K 1)
  have hd : biproduct.ι (fE P.n) i ≫ (biproduct.desc (f := fE P.n) fun j => G.obj.map (ιH j)) ≫
      G.obj.map (matE hH p B) = G.obj.map (ιH i ≫ matE hH p B) := by
    have d0 : biproduct.ι (fE P.n) i ≫ biproduct.desc (f := fE P.n) (fun j => G.obj.map (ιH j)) =
        G.obj.map (ιH i) := biproduct.ι_desc _ i
    rw [← Category.assoc, d0]; exact (G.obj.map_comp _ _).symm
  have hLHS : biproduct.ι (fE P.n) i ≫ matE hHG p B ≫
      biproduct.desc (f := fE P'.n) (fun j => G.obj.map (ιH' j)) =
      ∑ j : Fin P'.n, G.obj.map ((rhoAlg hH p (B i j) : _ ⟶ _) ≫ ιH' j) := by
    rw [← Category.assoc, ι_matE, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    have d0 : biproduct.ι (fE P'.n) j ≫
        biproduct.desc (f := fE P'.n) (fun i0 => G.obj.map (ιH' i0)) = G.obj.map (ιH' j) :=
      biproduct.ι_desc _ j
    rw [Category.assoc, d0, rhoAlg_precomp G p]; exact (G.obj.map_comp _ _).symm
  exact hLHS.trans ((by rw [ι_matE, G.obj.map_sum] :
    G.obj.map (ιH i ≫ matE hH p B) = _).symm.trans hd.symm)

private lemma unitObjIso_tr {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    (G : ObjectProperty.FullSubcategory (IsRexLinear k (C := AlgPB k K) (D := E)))
    {p q : GoodPoly k} (h : p.1 ∣ q.1) {Z : AlgPB k K}
    {hp : KillBy p Z.obj} {hq : KillBy q Z.obj} (Pp : FPres p Z.obj hp) (Pq : FPres q Z.obj hq) :
    (trIso ((rexPrecomp k (isRexBilinear_pbTensor k K) E).obj G).property h Pp Pq).hom ≫
      (unitObjIso G Pp).hom = (unitObjIso G Pq).hom := by
  let hH := isRexBilinear_pbTensor k K
  let hHG := ((rexPrecomp k hH E).obj G).property
  have : G.obj.Additive := G.property.1
  have hch : (changePolyIso hHG h Pp).hom ≫ (unitObjIso G Pp).hom =
      (unitObjIso G (resPres h Pp)).hom := by
    apply cokernel_hom_ext
    rw [← Category.assoc, changePolyIso_spec, Category.assoc, unitObjIso_spec, unitObjIso_spec,
      ← Category.assoc]
    apply biproduct.hom_ext'; intro j
    let fEp : Fin Pp.n → E := fun _ => ((rexPrecomp k hH E).obj G).obj.obj (compObj p, sv K 1)
    let fEq : Fin Pp.n → E := fun _ => ((rexPrecomp k hH E).obj G).obj.obj (compObj q, sv K 1)
    let qH := (pbTensor k K).map
      ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1))
    have d1 : biproduct.ι fEp j ≫ (biproduct.desc (f := fEp) fun i =>
        G.obj.map (biproduct.ι (fun _ : Fin Pp.n => (pbTensor k K).obj (compObj p, sv K 1)) i)) =
        G.obj.map (biproduct.ι (fun _ : Fin Pp.n => (pbTensor k K).obj (compObj p, sv K 1)) j) :=
      biproduct.ι_desc _ j
    have d2 : biproduct.ι fEq j ≫ (biproduct.desc (f := fEq) fun i =>
        G.obj.map (biproduct.ι (fun _ : Fin Pp.n => (pbTensor k K).obj (compObj q, sv K 1)) i)) =
        G.obj.map (biproduct.ι (fun _ : Fin Pp.n => (pbTensor k K).obj (compObj q, sv K 1)) j) :=
      biproduct.ι_desc _ j
    have dm : biproduct.ι fEq j ≫ biproduct.map (f := fEq) (g := fEp) (fun _ => G.obj.map qH) =
        G.obj.map qH ≫ biproduct.ι fEp j := biproduct.ι_map _ j
    have s1 : (biproduct.ι fEq j ≫ biproduct.map (f := fEq) (g := fEp) fun _ => G.obj.map qH) ≫
        (biproduct.desc (f := fEp) fun i =>
          G.obj.map (biproduct.ι (fun _ : Fin Pp.n => (pbTensor k K).obj (compObj p, sv K 1)) i)) ≫
        G.obj.map (algPiMor Pp) = G.obj.map (qH ≫ algGenMor Pp j) := by
      rw [dm]
      calc (G.obj.map qH ≫ biproduct.ι fEp j) ≫
              (biproduct.desc (f := fEp) fun i =>
                G.obj.map (biproduct.ι
                  (fun _ : Fin Pp.n => (pbTensor k K).obj (compObj p, sv K 1)) i)) ≫
              G.obj.map (algPiMor Pp)
          = G.obj.map qH ≫ (biproduct.ι fEp j ≫
              biproduct.desc (f := fEp) fun i =>
                G.obj.map (biproduct.ι
                  (fun _ : Fin Pp.n => (pbTensor k K).obj (compObj p, sv K 1)) i)) ≫
              G.obj.map (algPiMor Pp) := by
            exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
        _ = G.obj.map (qH ≫ algGenMor Pp j) :=
            (congrArg (G.obj.map qH ≫ ·) ((congrArg (· ≫ _) d1).trans
              ((G.obj.map_comp _ _).symm.trans (congrArg G.obj.map (biproduct.ι_desc _ j))))).trans
              (G.obj.map_comp _ _).symm
    have s2 : biproduct.ι fEq j ≫ (biproduct.desc (f := fEq) fun i =>
        G.obj.map (biproduct.ι (fun _ : Fin Pp.n => (pbTensor k K).obj (compObj q, sv K 1)) i)) ≫
        G.obj.map (algPiMor (resPres h Pp)) = G.obj.map (algGenMor (resPres h Pp) j) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) d2).trans
        ((G.obj.map_comp _ _).symm.trans (congrArg G.obj.map (biproduct.ι_desc _ j))))
    have s0 : biproduct.ι fEq j ≫ ((biproduct.map (f := fEq) (g := fEp) fun _ => G.obj.map qH) ≫
        biproduct.desc (f := fEp) fun i =>
          G.obj.map (biproduct.ι (fun _ : Fin Pp.n => (pbTensor k K).obj (compObj p, sv K 1)) i)) ≫
        G.obj.map (algPiMor Pp) =
        (biproduct.ι fEq j ≫ biproduct.map (f := fEq) (g := fEp) fun _ => G.obj.map qH) ≫
          (biproduct.desc (f := fEp) fun i =>
            G.obj.map (biproduct.ι
              (fun _ : Fin Pp.n => (pbTensor k K).obj (compObj p, sv K 1)) i)) ≫
          G.obj.map (algPiMor Pp) :=
      (congrArg (biproduct.ι fEq j ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
    refine (s0.trans s1).trans (Eq.trans ?_ s2.symm)
    congr 1; apply ObjectProperty.hom_ext _
    have hqeq : ∀ v : Fin (q.1.natDegree * 1) → K,
        (rpKEquiv K p).symm (((pbTensor k K).map
          ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1))).hom.fst v) =
        rpQuotK K h ((rpKEquiv K q).symm v) := fun v => by
      obtain ⟨y, rfl⟩ := (rpKEquiv K q).surjective v
      rw [LinearEquiv.symm_apply_apply]
      apply (rpKEquiv K p).injective; refine ((rpKEquiv K p).apply_symm_apply _).trans ?_
      let pbq := AdjoinRoot.powerBasis (pMap_monic K q).ne_zero
      have hdimq : pbq.dim = q.1.natDegree :=
        (AdjoinRoot.powerBasis_dim (pMap_monic K q).ne_zero).trans (pMap_natDegree K q)
      have hy : y = ∑ s : Fin q.1.natDegree,
          pbq.basis.repr y (finCongr hdimq.symm s) • AdjoinRoot.root (pMap K q) ^ (s : ℕ) := by
        conv_lhs => rw [← pbq.basis.sum_repr y]
        rw [← (finCongr hdimq.symm).sum_comp]
        exact Finset.sum_congr rfl fun s _ => by simp [pbq]
      have hrpB : ∀ (p0 : GoodPoly k) (i : Fin p0.1.natDegree),
          rpEquiv p0 (AdjoinRoot.root p0.1 ^ (i : ℕ)) = Pi.single i 1 := fun p0 i => by
        let pb0 := AdjoinRoot.powerBasis p0.2.1.ne_zero
        let d0 := finCongr (AdjoinRoot.powerBasis_dim p0.2.1.ne_zero).symm
        have hb0 : AdjoinRoot.root p0.1 ^ (i : ℕ) = pb0.basis (d0 i) := by simp [pb0, d0]
        ext t
        change pb0.basis.repr (AdjoinRoot.root p0.1 ^ (i : ℕ)) (d0 t) =
          (Pi.single (M := fun _ : Fin p0.1.natDegree => k) i 1) t
        rw [hb0, pb0.basis.repr_self, Finsupp.single_apply]
        by_cases hit : i = t
        · subst hit; simp
        · rw [if_neg (fun e => hit (d0.injective e)), Pi.single_eq_of_ne (Ne.symm hit)]
      have hrpKB : ∀ (p0 : GoodPoly k) (i : Fin p0.1.natDegree),
          rpKEquiv K p0 (AdjoinRoot.root (pMap K p0) ^ (i : ℕ)) =
            Pi.single (finProdFinEquiv (i, (0 : Fin 1))) 1 := fun p0 i => by
        let pb0 := AdjoinRoot.powerBasis (pMap_monic K p0).ne_zero
        let d0 := finCongr ((AdjoinRoot.powerBasis_dim (pMap_monic K p0).ne_zero).trans
          (pMap_natDegree K p0)).symm
        have hb0 : AdjoinRoot.root (pMap K p0) ^ (i : ℕ) = pb0.basis (d0 i) := by simp [pb0, d0]
        ext idx; rcases hi : finProdFinEquiv.symm idx with ⟨t, j0⟩
        have hj0 : j0 = 0 := Subsingleton.elim j0 0; subst hj0
        rw [show idx = finProdFinEquiv (t, 0) from finProdFinEquiv.symm_apply_eq.mp hi]
        have hti : (finMulOneEquiv p0.1.natDegree).symm (finProdFinEquiv (t, (0 : Fin 1))) = t :=
          (finMulOneEquiv p0.1.natDegree).left_inv t
        change pb0.basis.repr (AdjoinRoot.root (pMap K p0) ^ (i : ℕ))
            (d0 ((finMulOneEquiv p0.1.natDegree).symm (finProdFinEquiv (t, 0)))) =
          (Pi.single (M := fun _ : Fin (p0.1.natDegree * 1) => K)
            (finProdFinEquiv (i, (0 : Fin 1))) (1 : K)) (finProdFinEquiv (t, 0))
        rw [hti, hb0, pb0.basis.repr_self, Finsupp.single_apply]
        by_cases hit : i = t
        · subst hit; simp
        · have h2 : finProdFinEquiv (t, (0 : Fin 1)) ≠ finProdFinEquiv (i, (0 : Fin 1)) :=
            fun e => hit (congrArg Prod.fst (finProdFinEquiv.injective e)).symm
          rw [if_neg (fun e => hit (d0.injective e)), Pi.single_eq_of_ne h2]
      let qL : (Fin (q.1.natDegree * 1) → K) →ₗ[K] (Fin (p.1.natDegree * 1) → K) := qH.hom.fst
      change qL (rpKEquiv K q y) = rpKEquiv K p (rpQuotK K h y)
      rw [hy, map_sum (rpKEquiv K q), map_sum qL, map_sum (rpQuotK K h), map_sum (rpKEquiv K p)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, map_smul, map_smul, map_smul]; congr 1
      have hqr : rpQuotK K h (AdjoinRoot.root (pMap K q)) = AdjoinRoot.root (pMap K p) := by
        simp [rpQuotK]
      rw [map_pow (rpQuotK K h), hqr, hrpKB q s]
      have hdec : AdjoinRoot.root p.1 ^ (s : ℕ) =
          ∑ i : Fin p.1.natDegree, rpEquiv p (AdjoinRoot.root p.1 ^ (s : ℕ)) i •
            AdjoinRoot.root p.1 ^ (i : ℕ) := by
        apply (rpEquiv p).injective; ext i0
        simp [map_sum, map_smul, hrpB p, Pi.single_apply]
      have hdecK : AdjoinRoot.root (pMap K p) ^ (s : ℕ) =
          ∑ i : Fin p.1.natDegree,
            algebraMap k K (rpEquiv p (AdjoinRoot.root p.1 ^ (s : ℕ)) i) •
              AdjoinRoot.root (pMap K p) ^ (i : ℕ) := by
        have h1 := congrArg (rpToRpK K p) hdec
        have hr : rpToRpK K p (AdjoinRoot.root p.1) = AdjoinRoot.root (pMap K p) := by
          simp [rpToRpK]
        rw [map_pow, hr, map_sum] at h1
        refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [map_smul, map_pow (rpToRpK K p), hr, Algebra.smul_def, Algebra.smul_def]; rfl
      rw [hdecK, map_sum]; simp_rw [map_smul, hrpKB p]
      ext idx; rcases hi : finProdFinEquiv.symm idx with ⟨i', j0⟩
      have hj0 : j0 = 0 := Subsingleton.elim j0 0; subst hj0
      rw [show idx = finProdFinEquiv (i', 0) from finProdFinEquiv.symm_apply_eq.mp hi]
      have hqL : qL (Pi.single (finProdFinEquiv (s, (0 : Fin 1))) 1) (finProdFinEquiv (i', 0)) =
          ∑ i : Fin q.1.natDegree,
            algebraMap k K ((compQuot h).fst (Pi.single i 1) i') *
            ((Pi.single (M := fun _ : Fin (q.1.natDegree * 1) => K)
              (finProdFinEquiv (s, (0 : Fin 1))) (1 : K)) (finProdFinEquiv (i, 0))) := by
        change ∑ i : Fin q.1.natDegree,
          algebraMap k K ((compQuot h).fst (Pi.single i 1)
            (finProdFinEquiv.symm (finProdFinEquiv (i', (0 : Fin 1)))).1) *
          (𝟙 (sv K 1) (fun j1 => (Pi.single (M := fun _ : Fin (q.1.natDegree * 1) => K)
            (finProdFinEquiv (s, (0 : Fin 1))) (1 : K)) (finProdFinEquiv (i, j1))))
            (finProdFinEquiv.symm (finProdFinEquiv (i', (0 : Fin 1)))).2 = _
        rw [finProdFinEquiv.symm_apply_apply]; rfl
      rw [hqL, Finset.sum_eq_single s]
      · have hcs : (compQuot h).fst (Pi.single s 1) i' =
            rpEquiv p (AdjoinRoot.root p.1 ^ (s : ℕ)) i' := by
          change rpEquiv p (rpQuot h ((rpEquiv q).symm (Pi.single s 1))) i' = _
          rw [← hrpB q s, LinearEquiv.symm_apply_apply, map_pow]; simp [rpQuot]
        rw [hcs, Pi.single_eq_same, mul_one, Finset.sum_apply, Finset.sum_eq_single i']
        · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        · intro i _ hne
          have h2 : finProdFinEquiv (i', (0 : Fin 1)) ≠ finProdFinEquiv (i, (0 : Fin 1)) :=
            fun e => hne (congrArg Prod.fst (finProdFinEquiv.injective e)).symm
          rw [Pi.smul_apply, Pi.single_eq_of_ne h2, smul_zero]
        · intro h'; exact (h' (Finset.mem_univ i')).elim
      · intro i _ hne
        have h2 : finProdFinEquiv (i, (0 : Fin 1)) ≠ finProdFinEquiv (s, (0 : Fin 1)) :=
          fun e => hne (congrArg Prod.fst (finProdFinEquiv.injective e))
        rw [Pi.single_eq_of_ne h2, mul_zero]
      · intro h'; exact (h' (Finset.mem_univ s)).elim
    have hfst : (((pbTensor k K).map (compQuot h, 𝟙 (sv K 1))) ≫ algGenMor Pp j).hom.fst =
        (algGenMor (resPres h Pp) j).hom.fst := sv_hom_ext fun v i => by
      change zAct hp ((rpKEquiv K p).symm _) (Pp.gen j) i =
        zAct (killBy_of_dvd h hp) ((rpKEquiv K q).symm v) (Pp.gen j) i
      rw [hqeq v, zAct_quotK h hp]
    refine pbHom_ext hfst ?_
    have hsnd : ∀ u : ((pbTensor k K).obj (compObj q, sv K 1)).obj ⟶ Z.obj,
        u.snd = (u.fst : sv K (q.1.natDegree * 1) ⟶ Z.obj.fst) ≫
          (Z.obj.iso.hom.1 : Z.obj.fst ⟶ Z.obj.snd) := fun u => by
      let us : sv K (q.1.natDegree * 1) ⟶ Z.obj.snd := u.snd
      let t1 : sv K (q.1.natDegree * 1) ⟶ sv K (q.1.natDegree * 1) :=
        ((pbTensor k K).obj (compObj q, sv K 1)).obj.iso.hom.1
      have ht1 : t1 = 𝟙 _ := (svTensor k K).map_id _
      have hw : (u.fst : sv K (q.1.natDegree * 1) ⟶ Z.obj.fst) ≫
          (Z.obj.iso.hom.1 : Z.obj.fst ⟶ Z.obj.snd) = t1 ≫ us := congrArg Prod.fst u.w
      rw [ht1, Category.id_comp] at hw; exact hw.symm
    rw [hsnd, hsnd, hfst]
  have hid := unitObjIso_nat G Pq (resPres h Pp) (𝟙 Z)
  rw [G.obj.map_id, Category.comp_id] at hid
  simp only [trIso, Category.assoc, hch]; exact hid

/-! ### Pure-tensor presentation and counit isomorphism -/

private noncomputable def rpFromK {k : Type u} [Field k] (p : GoodPoly k) : RpK k p →ₐ[k] Rp p :=
  AdjoinRoot.liftAlgHom (pMap k p) (Algebra.ofId k (Rp p)) (AdjoinRoot.root p.1) (by
    have hmap : pMap k p = p.1 := Polynomial.map_id
    change Polynomial.aeval (AdjoinRoot.root p.1) (pMap k p) = 0
    rw [hmap, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])

private lemma rpFromK_toK {k : Type u} [Field k] (p : GoodPoly k) (r : Rp p) :
    rpFromK p (rpToRpK k p r) = r :=
  AlgHom.congr_fun (AdjoinRoot.algHom_ext (by simp [rpFromK, rpToRpK]) :
    (rpFromK p).comp (rpToRpK k p) = AlgHom.id k (Rp p)) r

private lemma rpToK_fromK {k : Type u} [Field k] (p : GoodPoly k) (x : RpK k p) :
    rpToRpK k p (rpFromK p x) = x :=
  AlgHom.congr_fun (AdjoinRoot.algHom_ext (by simp [rpFromK, rpToRpK]) :
    (rpToRpK k p).comp (rpFromK p) = AlgHom.id k (RpK k p)) x

private noncomputable def rpKtoRpK (K : Type u) [Field K] {k : Type u} [Field k] [Algebra k K]
    (p : GoodPoly k) : RpK k p →ₐ[k] RpK K p :=
  (rpToRpK K p).comp (rpFromK p)

private lemma pbAut_pbTensorRaw (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : PB k) (U : SVect K) :
    pbAut ((pbTensorRaw k K).obj (X, U)) =
      (svTensor k K).map ((pbAut X, 𝟙 U) : (X.fst, U) ⟶ (X.fst, U)) := by
  let f2 : (X.fst, U) ⟶ (X.snd, U) := (X.iso.hom.2, 𝟙 U)
  let g1 : (X.snd, U) ⟶ (X.fst, U) := (X.iso.inv.1, 𝟙 U)
  change (svTensor k K).map f2 ≫ (svTensor k K).map g1 = _
  rw [← (svTensor k K).map_comp]
  exact congrArg (svTensor k K).map (prodHom_ext rfl (Category.id_comp _))

private lemma killBy_pbTensor {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {X : PB k} (hX : KillBy p X) (U : SVect K) :
    KillBy p ((pbTensor k K).obj (X, U)).obj := by
  change Polynomial.aeval (pbEnd ((pbTensorRaw k K).obj (X, U))) p.1 = 0
  have he : pbEnd ((pbTensorRaw k K).obj (X, U)) =
      svEnd ((svTensor k K).map ((pbAut X, 𝟙 U) : (X.fst, U) ⟶ (X.fst, U))) :=
    congrArg svEnd (pbAut_pbTensorRaw k K X U)
  have hk := kron_end_aeval k K X.fst U (pbAut X) p.1
  refine (congrArg (fun m => Polynomial.aeval m p.1) he).trans (hk.trans ?_)
  rw [show (Polynomial.aeval (pbEnd X) p.1 : X.fst ⟶ X.fst) = 0 from hX]
  exact rb_fst_zero (isRexBilinear_svTensor k K) X.fst X.fst U

private lemma zAct_embV {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {X : PB k} (hX : KillBy p X) (U : SVect K)
    (r : RpK k p) (c : K) (v : Fin X.fst.dim → k) (j : Fin U.dim) :
    zAct (killBy_pbTensor hX U) (c • rpKtoRpK K p r)
      (fun idx => if (finProdFinEquiv.symm idx).2 = j then
        algebraMap k K (v (finProdFinEquiv.symm idx).1) else 0) =
    c • (fun idx => if (finProdFinEquiv.symm idx).2 = j then
      algebraMap k K (zAct hX r v (finProdFinEquiv.symm idx).1) else 0) := by
  rw [map_smul, LinearMap.smul_apply]; congr 1
  rw [← rpToK_fromK p r]
  obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (rpFromK p r)
  rw [← hf]; clear hf r
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    have hL : (zAct (killBy_pbTensor hX U) (rpKtoRpK K p (rpToRpK k p (AdjoinRoot.mk p.1 (f + g)))))
        (fun idx => if (finProdFinEquiv.symm idx).2 = j then
          algebraMap k K (v (finProdFinEquiv.symm idx).1) else 0) =
        (fun idx => if (finProdFinEquiv.symm idx).2 = j then
          algebraMap k K (zAct hX (rpToRpK k p (AdjoinRoot.mk p.1 f)) v (finProdFinEquiv.symm
            idx).1)
          else 0) +
        (fun idx => if (finProdFinEquiv.symm idx).2 = j then
          algebraMap k K (zAct hX (rpToRpK k p (AdjoinRoot.mk p.1 g)) v (finProdFinEquiv.symm
            idx).1)
          else 0) := by
      rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, hf, hg]; rfl
    have hR : zAct hX (rpToRpK k p (AdjoinRoot.mk p.1 (f + g))) v =
        zAct hX (rpToRpK k p (AdjoinRoot.mk p.1 f)) v +
          zAct hX (rpToRpK k p (AdjoinRoot.mk p.1 g)) v := by
      rw [map_add, map_add, map_add, LinearMap.add_apply]
    let u1 : Fin (X.fst.dim * U.dim) → K := fun idx => if (finProdFinEquiv.symm idx).2 = j then
      algebraMap k K (zAct hX (rpToRpK k p (AdjoinRoot.mk p.1 f)) v (finProdFinEquiv.symm idx).1)
      else 0
    let u2 : Fin (X.fst.dim * U.dim) → K := fun idx => if (finProdFinEquiv.symm idx).2 = j then
      algebraMap k K (zAct hX (rpToRpK k p (AdjoinRoot.mk p.1 g)) v (finProdFinEquiv.symm idx).1)
      else 0
    rw [hL, hR]; funext idx
    show u1 idx + u2 idx = _
    dsimp only [u1, u2]
    by_cases h : (finProdFinEquiv.symm idx).2 = j
    · rw [if_pos h, if_pos h, if_pos h, Pi.add_apply, map_add]
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  | monomial n a =>
    have hpow : ∀ t : ℕ, zAct (killBy_pbTensor hX U) (AdjoinRoot.root (pMap K p) ^ t)
        (fun idx => if (finProdFinEquiv.symm idx).2 = j then
          algebraMap k K (v (finProdFinEquiv.symm idx).1) else 0) =
        fun idx => if (finProdFinEquiv.symm idx).2 = j then
          algebraMap k K (((pbEnd X) ^ t) v (finProdFinEquiv.symm idx).1)
        else 0 := fun t => by
      induction t with
      | zero => rw [pow_zero, pow_zero, map_one]; rfl
      | succ t ih =>
        rw [pow_succ', pow_succ', map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          LinearMap.comp_apply, LinearMap.comp_apply, ih, zAct_root]
        have hpb := pbAut_pbTensorRaw k K X U
        change pbAut ((pbTensorRaw k K).obj (X, U)) _ = _
        rw [hpb]; funext idx
        let w := ((pbEnd X) ^ t) v
        let u0 : Fin (X.fst.dim * U.dim) → K := fun idx0 =>
          if (finProdFinEquiv.symm idx0).2 = j then
            algebraMap k K (w (finProdFinEquiv.symm idx0).1) else 0
        have hstep : ((svTensor k K).map ((pbAut X, 𝟙 U) : (X.fst, U) ⟶ (X.fst, U))) u0 idx =
            if (finProdFinEquiv.symm idx).2 = j then
              algebraMap k K (pbAut X w (finProdFinEquiv.symm idx).1) else 0 := by
          rcases h : finProdFinEquiv.symm idx with ⟨i', j'⟩
          change (∑ i : Fin X.fst.dim, algebraMap k K (pbAut X (Pi.single i 1)
              (finProdFinEquiv.symm idx).1) *
            u0 (finProdFinEquiv (i, (finProdFinEquiv.symm idx).2))) = _
          rw [h]; simp only [u0, Equiv.symm_apply_apply]
          by_cases hjj : j' = j
          · simp only [hjj, ↓reduceIte, ← map_mul, ← map_sum]; congr 1
            have hw : w = ∑ i, w i • Pi.single i (1 : k) :=
              funext fun s => by simp [Pi.single_apply]
            conv_rhs => rw [hw]; simp [map_sum, map_smul, mul_comm]
          · simp [hjj]
        exact hstep
    have hsm : AdjoinRoot.mk p.1 (Polynomial.monomial n a) = a • AdjoinRoot.root p.1 ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact (Algebra.smul_def a _).symm
    have hmk : rpKtoRpK K p (rpToRpK k p (AdjoinRoot.mk p.1 (Polynomial.monomial n a))) =
        algebraMap k K a • AdjoinRoot.root (pMap K p) ^ n := by
      simp only [rpKtoRpK, AlgHom.comp_apply, rpFromK_toK, hsm, map_smul, map_pow,
        ← IsScalarTower.algebraMap_smul K a]
      simp [rpToRpK]
    have hza : zAct hX (rpToRpK k p (AdjoinRoot.mk p.1 (Polynomial.monomial n a))) v =
        a • ((pbEnd X) ^ n) v := by
      have hx : rpToRpK k p (AdjoinRoot.root p.1) = AdjoinRoot.root (pMap k p) := by simp [rpToRpK]
      rw [hsm, map_smul, map_pow, hx, map_smul, LinearMap.smul_apply, map_pow, zAct_root]
    rw [hmk, map_smul, LinearMap.smul_apply, hpow n, hza]
    funext idx
    change algebraMap k K a * (if (finProdFinEquiv.symm idx).2 = j then
        algebraMap k K (((pbEnd X) ^ n) v (finProdFinEquiv.symm idx).1) else 0) =
      if (finProdFinEquiv.symm idx).2 = j then
        algebraMap k K ((a • ((pbEnd X) ^ n) v) (finProdFinEquiv.symm idx).1) else 0
    by_cases h : (finProdFinEquiv.symm idx).2 = j
    · rw [if_pos h, if_pos h, Pi.smul_apply, smul_eq_mul, map_mul]
    · rw [if_neg h, if_neg h, mul_zero]

private noncomputable def purePres {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : GoodPoly k} {X : PB k} {hX : KillBy p X} (P : FPres p X hX) (U : SVect K) :
    FPres p ((pbTensor k K).obj (X, U)).obj (killBy_pbTensor hX U) := by
  classical
  let eM : Fin P.m × Fin U.dim ≃ Fin (P.m * U.dim) := finProdFinEquiv
  let eN : Fin P.n × Fin U.dim ≃ Fin (P.n * U.dim) := finProdFinEquiv
  let eX : Fin X.fst.dim × Fin U.dim ≃ Fin (X.fst.dim * U.dim) := finProdFinEquiv
  let embV (v : Fin X.fst.dim → k) (j : Fin U.dim) : Fin (X.fst.dim * U.dim) → K := fun idx =>
    if (eX.symm idx).2 = j then algebraMap k K (v (eX.symm idx).1) else 0
  let pbKp := AdjoinRoot.powerBasis (pMap_monic K p).ne_zero
  let dEq := finCongr ((AdjoinRoot.powerBasis_dim (pMap_monic K p).ne_zero).trans
    (pMap_natDegree K p)).symm
  have hrpDec : ∀ x : RpK K p, x = ∑ s : Fin p.1.natDegree,
      pbKp.basis.repr x (dEq s) • rpKtoRpK K p (AdjoinRoot.root (pMap k p) ^ (s : ℕ)) := fun x => by
    conv_lhs => rw [← pbKp.basis.sum_repr x]
    rw [← dEq.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp only [pbKp, rpKtoRpK, AlgHom.comp_apply, map_pow, AdjoinRoot.powerBasis_gen,
      PowerBasis.coe_basis, dEq, finCongr_apply, Fin.val_cast]
    have h1 : rpFromK p (AdjoinRoot.root (pMap k p)) = AdjoinRoot.root p.1 := by simp [rpFromK]
    have h2 : rpToRpK K p (AdjoinRoot.root p.1) = AdjoinRoot.root (pMap K p) := by simp [rpToRpK]
    rw [h1, h2]
  let bK := Module.Basis.ofVectorSpace k K
  have hsumK : ∀ (x : K) (S : Finset (Module.Basis.ofVectorSpaceIndex k K)),
      (bK.repr x).support ⊆ S → ∑ α ∈ S, bK.repr x α • bK α = x := fun x S hS => by
    conv_rhs => rw [← bK.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact (Finset.sum_subset hS fun α _ hα => by
      rw [Finsupp.mem_support_iff, not_not] at hα; rw [hα, zero_smul]).symm
  exact
    { m := P.m * U.dim
      n := P.n * U.dim
      A := fun mj nj =>
        if (eM.symm mj).2 = (eN.symm nj).2 then rpKtoRpK K p (P.A (eM.symm mj).1 (eN.symm nj).1)
        else 0
      gen := fun nj => embV (P.gen (eN.symm nj).1) (eN.symm nj).2
      surj := fun v => by
        let supp := Finset.univ.biUnion fun idx => (bK.repr (v idx)).support
        let vk (j : Fin U.dim) (α : _) : Fin X.fst.dim → k := fun i => bK.repr (v (eX (i, j))) α
        let uk (j : Fin U.dim) (α : _) := (P.surj (vk j α)).choose
        refine ⟨fun nj => ∑ α ∈ supp,
          bK α • rpKtoRpK K p (uk (eN.symm nj).2 α (eN.symm nj).1), funext fun idx => ?_⟩
        rcases hidx : eX.symm idx with ⟨i, j⟩
        rw [show idx = eX (i, j) from (eX.symm_apply_eq.mp hidx)]
        have hsum1 : (∑ nj : Fin (P.n * U.dim), zAct (killBy_pbTensor hX U)
            (∑ α ∈ supp, bK α • rpKtoRpK K p (uk (eN.symm nj).2 α (eN.symm nj).1))
            (embV (P.gen (eN.symm nj).1) (eN.symm nj).2)) (eX (i, j)) =
            ∑ n0 : Fin P.n, ∑ j0 : Fin U.dim, ∑ α ∈ supp,
              bK α * (if j = j0 then algebraMap k K (zAct hX (uk j0 α n0) (P.gen n0) i) else 0) :=
                by
          exact ((Finset.sum_apply (eX (i, j)) Finset.univ _).trans
            ((eN.sum_comp _).symm.trans (Fintype.sum_prod_type _))).trans
            (Finset.sum_congr rfl fun n0 _ => Finset.sum_congr rfl fun j0 _ => by
              change zAct (killBy_pbTensor hX U)
                (∑ α ∈ supp, bK α • rpKtoRpK K p (uk (eN.symm (eN (n0, j0))).2 α
                  (eN.symm (eN (n0, j0))).1))
                (embV (P.gen (eN.symm (eN (n0, j0))).1) (eN.symm (eN (n0, j0))).2)
                (eX (i, j)) = _
              rw [eN.symm_apply_apply, map_sum]
              refine ((congrFun (LinearMap.sum_apply _ _ _) _).trans
                (Finset.sum_apply _ _ _)).trans (Finset.sum_congr rfl fun α _ => ?_)
              have hz := congrFun (zAct_embV hX U (uk j0 α n0) (bK α) (P.gen n0) j0) (eX (i, j))
              refine hz.trans ?_
              change bK α * (if (eX.symm (eX (i, j))).2 = j0 then
                algebraMap k K (zAct hX (uk j0 α n0) (P.gen n0) (eX.symm (eX (i, j))).1)
                else 0) = _
              rw [eX.symm_apply_apply])
        rw [hsum1]
        trans ∑ α ∈ supp, bK α * algebraMap k K (P.pi (uk j α) i)
        · simp_rw [FPres.pi, Finset.sum_apply, map_sum, Finset.mul_sum]
          trans ∑ n0 : Fin P.n, ∑ α ∈ supp, bK α * algebraMap k K (zAct hX (uk j α n0) (P.gen n0) i)
          · refine Finset.sum_congr rfl fun n0 _ => ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro j0 _ hne; simp [Ne.symm hne]
            · intro h'; exact (h' (Finset.mem_univ j)).elim
          · exact Finset.sum_comm
        · have huk : ∀ α, P.pi (uk j α) = vk j α := fun α => (P.surj (vk j α)).choose_spec
          simp_rw [huk, vk]
          have hkv := hsumK (v (eX (i, j))) supp fun α hα =>
            Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hα⟩
          refine (Finset.sum_congr rfl fun α _ => ?_).trans hkv
          rw [mul_comm, ← Algebra.smul_def]
      rel_zero := fun mj => by
        rcases hmj : eM.symm mj with ⟨l, j0⟩
        funext idx; rcases hidx : eX.symm idx with ⟨i, j⟩
        refine ((Finset.sum_apply idx Finset.univ _).trans
          ((eN.sum_comp _).symm.trans (Fintype.sum_prod_type _))).trans ?_
        trans ∑ n0 : Fin P.n,
          (if j = j0 then algebraMap k K (zAct hX (P.A l n0) (P.gen n0) i) else 0)
        · refine Finset.sum_congr rfl fun n0 _ => ?_
          rw [Finset.sum_eq_single j0]
          · simp only [Equiv.symm_apply_apply, ↓reduceIte]
            have hz1 := congrFun (zAct_embV hX U (P.A l n0) 1 (P.gen n0) j0) idx
            simp only [one_smul] at hz1
            refine hz1.trans ?_
            change (if (eX.symm idx).2 = j0 then
              algebraMap k K (zAct hX (P.A l n0) (P.gen n0) (eX.symm idx).1) else 0) = _
            rw [hidx]
          · intro j1 _ hne
            have h0c : (if j0 = j1 then rpKtoRpK K p (P.A l n0) else 0) = 0 :=
              if_neg (Ne.symm hne)
            simp only [Equiv.symm_apply_apply]
            change zAct (killBy_pbTensor hX U)
              (if j0 = j1 then rpKtoRpK K p (P.A l n0) else 0) (embV (P.gen n0) j1) idx = 0
            rw [h0c, map_zero]; rfl
          · intro h'; exact (h' (Finset.mem_univ j0)).elim
        · by_cases hjj : j = j0
          · simp only [hjj, ↓reduceIte]; rw [← map_sum, ← Finset.sum_apply, P.rel_zero l]; simp
          · simp [hjj]
      exact := fun u hu => by
        have hwj : ∀ j : Fin U.dim, ∃ w : Fin P.m → RpK K p,
            ∀ n0, ∑ l, w l * rpKtoRpK K p (P.A l n0) = u (eN (n0, j)) := fun j => by
          let c (n0 : Fin P.n) (s : Fin p.1.natDegree) : K :=
            pbKp.basis.repr (u (eN (n0, j))) (dEq s)
          let supp := Finset.univ.biUnion fun n0 : Fin P.n =>
            Finset.univ.biUnion fun s : Fin p.1.natDegree => (bK.repr (c n0 s)).support
          let uk (α : _) (n0 : Fin P.n) : RpK k p :=
            ∑ s : Fin p.1.natDegree, bK.repr (c n0 s) α • AdjoinRoot.root (pMap k p) ^ (s : ℕ)
          have huk0 : ∀ α, P.pi (uk α) = 0 := fun α => funext fun i => by
            have hslice : ∑ n0 : Fin P.n, ∑ s : Fin p.1.natDegree,
                c n0 s * algebraMap k K
                  (zAct hX (AdjoinRoot.root (pMap k p) ^ (s : ℕ)) (P.gen n0) i) = 0 := by
              have h0 : (∑ nj, zAct (killBy_pbTensor hX U) (u nj)
                (embV (P.gen (eN.symm nj).1) (eN.symm nj).2)) (eX (i, j)) = 0 :=
                congrFun hu (eX (i, j))
              have h0' : ∑ n0 : Fin P.n, ∑ j0 : Fin U.dim,
                  zAct (killBy_pbTensor hX U) (u (eN (n0, j0)))
                    (embV (P.gen (eN.symm (eN (n0, j0))).1) (eN.symm (eN (n0, j0))).2)
                    (eX (i, j)) = 0 :=
                (((Finset.sum_apply (eX (i, j)) Finset.univ _).trans
                  ((eN.sum_comp _).symm.trans (Fintype.sum_prod_type _))).symm).trans h0
              rw [← h0']; symm; refine Finset.sum_congr rfl fun n0 _ => ?_
              rw [Finset.sum_eq_single j]
              · simp only [Equiv.symm_apply_apply]
                conv_lhs => rw [hrpDec (u (eN (n0, j)))]
                rw [map_sum]
                refine ((congrFun (LinearMap.sum_apply _ _ _) _).trans
                  (Finset.sum_apply _ _ _)).trans (Finset.sum_congr rfl fun s _ => ?_)
                have hz := congrFun (zAct_embV hX U (AdjoinRoot.root (pMap k p) ^ (s : ℕ))
                  (c n0 s) (P.gen n0) j) (eX (i, j))
                refine hz.trans ?_
                change c n0 s * (if (eX.symm (eX (i, j))).2 = j then
                  algebraMap k K (zAct hX (AdjoinRoot.root (pMap k p) ^ (s : ℕ)) (P.gen n0)
                    (eX.symm (eX (i, j))).1) else 0) = _
                rw [eX.symm_apply_apply, if_pos rfl]
              · intro j0 _ hne
                let c0 (s : Fin p.1.natDegree) : K := pbKp.basis.repr (u (eN (n0, j0))) (dEq s)
                simp only [Equiv.symm_apply_apply]
                conv_lhs => rw [hrpDec (u (eN (n0, j0)))]
                rw [map_sum]
                refine ((congrFun (LinearMap.sum_apply _ _ _) _).trans
                  (Finset.sum_apply _ _ _)).trans (Finset.sum_eq_zero fun s _ => ?_)
                have hz := congrFun (zAct_embV hX U (AdjoinRoot.root (pMap k p) ^ (s : ℕ))
                  (c0 s) (P.gen n0) j0) (eX (i, j))
                refine hz.trans ?_
                change c0 s * (if (eX.symm (eX (i, j))).2 = j0 then
                  algebraMap k K (zAct hX (AdjoinRoot.root (pMap k p) ^ (s : ℕ)) (P.gen n0)
                    (eX.symm (eX (i, j))).1) else 0) = 0
                rw [eX.symm_apply_apply, if_neg (Ne.symm hne), mul_zero]
              · intro h'; exact (h' (Finset.mem_univ j)).elim
            have hi : ∑ n0 : Fin P.n, ∑ s : Fin p.1.natDegree,
                bK.repr (c n0 s * algebraMap k K
                  (zAct hX (AdjoinRoot.root (pMap k p) ^ (s : ℕ)) (P.gen n0) i)) α = 0 := by
              have h1 := congrArg (fun x : K => bK.repr x α) hslice
              simp only [map_zero, Finsupp.zero_apply, map_sum, Finsupp.coe_finsetSum,
                Finset.sum_apply] at h1
              exact h1
            change (∑ n0, zAct hX (uk α n0) (P.gen n0)) i = 0
            simp only [uk, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine (Finset.sum_congr rfl fun n0 _ => Finset.sum_congr rfl fun s _ => ?_).trans hi
            have hsc : c n0 s * algebraMap k K
                (zAct hX (AdjoinRoot.root (pMap k p) ^ (s : ℕ)) (P.gen n0) i) =
                (zAct hX (AdjoinRoot.root (pMap k p) ^ (s : ℕ)) (P.gen n0) i) • c n0 s := by
              rw [Algebra.smul_def, mul_comm]
            rw [hsc, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
          have hwk : ∀ α, ∃ wk : Fin P.m → RpK k p, ∀ n0, ∑ l, wk l * P.A l n0 = uk α n0 :=
            fun α => P.exact (uk α) (huk0 α)
          refine ⟨fun l => ∑ α ∈ supp, bK α • rpKtoRpK K p ((hwk α).choose l), fun n0 => ?_⟩
          calc ∑ l, (∑ α ∈ supp, bK α • rpKtoRpK K p ((hwk α).choose l)) * rpKtoRpK K p (P.A l n0)
              = ∑ α ∈ supp, bK α • rpKtoRpK K p (∑ l, (hwk α).choose l * P.A l n0) := by
                simp_rw [Finset.sum_mul, smul_mul_assoc, ← map_mul, map_sum, Finset.smul_sum]
                rw [Finset.sum_comm]
            _ = ∑ s : Fin p.1.natDegree, (∑ α ∈ supp, bK.repr (c n0 s) α • bK α) •
                  rpKtoRpK K p (AdjoinRoot.root (pMap k p) ^ (s : ℕ)) := by
                have hws : ∀ α, ∑ l, (hwk α).choose l * P.A l n0 = uk α n0 :=
                  fun α => (hwk α).choose_spec n0
                simp_rw [hws, uk, map_sum, Finset.smul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.sum_smul]
                refine Finset.sum_congr rfl fun α _ => ?_
                let r0 := bK.repr (c n0 s) α
                let y0 := rpKtoRpK K p (AdjoinRoot.root (pMap k p) ^ (s : ℕ))
                change bK α • rpKtoRpK K p (r0 • AdjoinRoot.root (pMap k p) ^ (s : ℕ)) =
                  (r0 • bK α) • y0
                rw [map_smul]
                change bK α • (r0 • y0) = (r0 • bK α) • y0
                rw [Algebra.smul_def (bK α), Algebra.smul_def (r0 • bK α),
                  Algebra.smul_def r0 y0, Algebra.smul_def r0 (bK α), map_mul,
                  ← IsScalarTower.algebraMap_apply k K (RpK K p) r0]
                ring
            _ = u (eN (n0, j)) := by
                conv_rhs => rw [hrpDec (u (eN (n0, j)))]
                refine Finset.sum_congr rfl fun s _ => congrArg (· • _)
                  (hsumK (c n0 s) supp fun α hα => Finset.mem_biUnion.mpr ⟨n0, Finset.mem_univ _,
                    Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hα⟩⟩)
        refine ⟨fun mj => (hwj (eM.symm mj).2).choose (eM.symm mj).1, fun nj => ?_⟩
        rcases hnj : eN.symm nj with ⟨n0, j⟩
        dsimp only
        rw [← eM.sum_comp, Fintype.sum_prod_type]
        trans ∑ l : Fin P.m, (hwj j).choose l * rpKtoRpK K p (P.A l n0)
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_eq_single j]
          · have he : eM.symm (eM (l, j)) = (l, j) := eM.symm_apply_apply (l, j)
            change (hwj (eM.symm (eM (l, j))).2).choose (eM.symm (eM (l, j))).1 *
              (if (eM.symm (eM (l, j))).2 = j then rpKtoRpK K p (P.A (eM.symm (eM (l, j))).1 n0)
               else 0) = _
            rw [he, if_pos rfl]
          · intro j0 _ hne
            simp only [Equiv.symm_apply_apply, if_neg hne, mul_zero]
          · intro h'; exact (h' (Finset.mem_univ j)).elim
        · rw [(hwj j).choose_spec n0, show nj = eN (n0, j) from eN.symm_apply_eq.mp hnj] }

private noncomputable def pbGenMor {k : Type u} [Field k] {p : GoodPoly k} {X : PB k}
    {hX : KillBy p X} (P : FPres p X hX) (n0 : Fin P.n) : compObj p ⟶ X :=
  let L : sv k p.1.natDegree ⟶ X.fst :=
    { toFun := fun v => zAct hX (rpToRpK k p ((rpEquiv p).symm v)) (P.gen n0)
      map_add' := fun _ _ => by simp [map_add]
      map_smul' := fun _ _ => by simp [map_smul] }
  let x1 : X.fst ⟶ X.snd := X.iso.hom.1
  let xi1 : X.snd ⟶ X.fst := X.iso.inv.1
  let x2 : X.fst ⟶ X.snd := X.iso.hom.2
  have hxi : xi1 ≫ x1 = 𝟙 X.snd := congrArg Prod.fst X.iso.inv_hom_id
  have hL : rpEnd p (AdjoinRoot.root p.1) ≫ L = L ≫ pbAut X := sv_hom_ext fun v i => by
    have hx : rpToRpK k p (AdjoinRoot.root p.1) = AdjoinRoot.root (pMap k p) := by simp [rpToRpK]
    change zAct hX (rpToRpK k p ((rpEquiv p).symm (rpEnd p (AdjoinRoot.root p.1) v)))
      (P.gen n0) i = pbAut X (L v) i
    rw [rpEnd_apply, LinearEquiv.symm_apply_apply, map_mul, hx, map_mul, Module.End.mul_eq_comp,
      LinearMap.comp_apply, zAct_root]; rfl
  { fst := L
    snd := L ≫ x1
    w := Prod.ext (Category.id_comp _).symm
      (show L ≫ x2 = rpEnd p (AdjoinRoot.root p.1) ≫ L ≫ x1 by
        have hpb : pbAut X = x2 ≫ xi1 := rfl
        calc L ≫ x2 = L ≫ (x2 ≫ xi1) ≫ x1 := by rw [Category.assoc x2, hxi, Category.comp_id]
          _ = (L ≫ pbAut X) ≫ x1 := by rw [← hpb, Category.assoc]
          _ = rpEnd p (AdjoinRoot.root p.1) ≫ L ≫ x1 := by rw [← hL, Category.assoc]) }

private noncomputable def pbPiMor {k : Type u} [Field k] {p : GoodPoly k} {X : PB k}
    {hX : KillBy p X} (P : FPres p X hX) : (⨁ fun _ : Fin P.n => compObj p) ⟶ X :=
  biproduct.desc (pbGenMor P)

private noncomputable def pbMatK {k : Type u} [Field k] {p : GoodPoly k} {X : PB k}
    {hX : KillBy p X} (P : FPres p X hX) :
    (⨁ fun _ : Fin P.m => compObj p) ⟶ (⨁ fun _ : Fin P.n => compObj p) :=
  biproduct.matrix fun l n0 => compEnd p (rpFromK p (P.A l n0))

private lemma pbPiMor_w {k : Type u} [Field k] {p : GoodPoly k} {X : PB k}
    {hX : KillBy p X} (P : FPres p X hX) : pbMatK P ≫ pbPiMor P = 0 := by
  apply biproduct.hom_ext'; intro l
  have hfst : (biproduct.ι _ l ≫ pbMatK P ≫ pbPiMor P).fst = 0 := sv_hom_ext fun v i => by
    have hexp : biproduct.ι (fun _ : Fin P.m => compObj p) l ≫ pbMatK P =
        ∑ n0 : Fin P.n, compEnd p (rpFromK p (P.A l n0)) ≫
          biproduct.ι (fun _ : Fin P.n => compObj p) n0 := by
      apply biproduct.hom_ext; intro n1
      simp only [pbMatK, biproduct.ι_matrix, biproduct.lift_π, Preadditive.sum_comp, Category.assoc]
      rw [Finset.sum_eq_single n1]
      · simp
      · intro n0 _ hne; simp [biproduct.ι_π_ne _ hne]
      · intro h'; exact (h' (Finset.mem_univ n1)).elim
    rw [← Category.assoc, hexp, Preadditive.sum_comp]
    simp only [pbPiMor, Category.assoc, biproduct.ι_desc]
    have hfsum : ∀ (s : Finset (Fin P.n)) (fn : Fin P.n → (compObj p ⟶ X)),
        (∑ a ∈ s, fn a).fst = ∑ a ∈ s, (fn a).fst := fun s fn => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    rw [hfsum, LinearMap.sum_apply, Finset.sum_apply]
    have ht : ∀ n0, (compEnd p (rpFromK p (P.A l n0)) ≫ pbGenMor P n0).fst v =
        zAct hX (rpToRpK k p ((rpEquiv p).symm v)) (zAct hX (P.A l n0) (P.gen n0)) := fun n0 => by
      change zAct hX (rpToRpK k p ((rpEquiv p).symm (rpEnd p (rpFromK p (P.A l n0)) v)))
        (P.gen n0) = _
      rw [rpEnd_apply, LinearEquiv.symm_apply_apply, map_mul, rpToK_fromK, mul_comm, map_mul]; rfl
    simp_rw [ht, ← Finset.sum_apply, ← map_sum, P.rel_zero l, map_zero]; rfl
  refine pbHom_ext hfst ?_
  let g0 := biproduct.ι (fun _ : Fin P.m => compObj p) l ≫ pbMatK P ≫ pbPiMor P
  let gf : sv k p.1.natDegree ⟶ X.fst := g0.fst
  let gs : sv k p.1.natDegree ⟶ X.snd := g0.snd
  have hw : gf ≫ (X.iso.hom.1 : X.fst ⟶ X.snd) = 𝟙 (sv k p.1.natDegree) ≫ gs :=
    congrArg Prod.fst g0.w
  have hgf : gf = 0 := hfst
  rw [hgf, Category.id_comp] at hw
  exact hw.symm.trans (zero_comp (X := sv k p.1.natDegree) (f := (X.iso.hom.1 : X.fst ⟶ X.snd)))

private noncomputable def pbPiIsCokernel {k : Type u} [Field k] {p : GoodPoly k} {X : PB k}
    {hX : KillBy p X} (P : FPres p X hX) :
    IsColimit (CokernelCofork.ofπ (pbPiMor P) (pbPiMor_w P)) := by
  have hfsum : ∀ {m : ℕ} {Y Y' : PB k} (s : Finset (Fin m)) (fn : Fin m → (Y ⟶ Y')),
      (∑ a ∈ s, fn a).fst = ∑ a ∈ s, (fn a).fst := fun s fn => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have h1gen : ∀ (n0 : Fin P.n) (r : RpK k p),
      (pbPiMor P).fst ((biproduct.ι (fun _ : Fin P.n => compObj p) n0).fst
        (rpEquiv p (rpFromK p r))) = zAct hX r (P.gen n0) := fun n0 r => by
    have hcomp : biproduct.ι (fun _ : Fin P.n => compObj p) n0 ≫ pbPiMor P = pbGenMor P n0 :=
      biproduct.ι_desc (pbGenMor P) n0
    change (biproduct.ι (fun _ : Fin P.n => compObj p) n0 ≫ pbPiMor P).fst _ = _
    rw [hcomp]
    change zAct hX (rpToRpK k p ((rpEquiv p).symm (rpEquiv p (rpFromK p r)))) (P.gen n0) = _
    rw [LinearEquiv.symm_apply_apply, rpToK_fromK]
  refine Classical.choice ⟨pbCokernelOfFst (pbMatK P) (pbPiMor P) (pbPiMor_w P)
    (fun z => by
      obtain ⟨u, hu⟩ := P.surj z
      refine ⟨∑ n0, (biproduct.ι (fun _ : Fin P.n => compObj p) n0).fst
        (rpEquiv p (rpFromK p (u n0))), ?_⟩
      rw [map_sum]; simp_rw [h1gen]; exact hu)
    (fun y hy => by
      let u (n0 : Fin P.n) : RpK k p :=
        rpToRpK k p ((rpEquiv p).symm ((biproduct.π (fun _ : Fin P.n => compObj p) n0).fst y))
      have hsum : y = ∑ n0, (biproduct.ι (fun _ : Fin P.n => compObj p) n0).fst
          (rpEquiv p (rpFromK p (u n0))) := by
        have ht := congrArg
          (fun g : (⨁ fun _ : Fin P.n => compObj p) ⟶ (⨁ fun _ : Fin P.n => compObj p) => g.fst y)
          (biproduct.total (f := fun _ : Fin P.n => compObj p))
        have hsf : (∑ n0 : Fin P.n, biproduct.π (fun _ : Fin P.n => compObj p) n0 ≫
            biproduct.ι (fun _ : Fin P.n => compObj p) n0).fst y =
            ∑ n0 : Fin P.n, (biproduct.ι (fun _ : Fin P.n => compObj p) n0).fst
              ((biproduct.π (fun _ : Fin P.n => compObj p) n0).fst y) := by
          rw [hfsum]; exact LinearMap.sum_apply _ _ _
        rw [hsf] at ht
        refine ht.symm.trans (Finset.sum_congr rfl fun n0 _ => ?_)
        exact congrArg (biproduct.ι (fun _ : Fin P.n => compObj p) n0).fst (by simp [u,
          rpFromK_toK])
      have hu0 : P.pi u = 0 := by rw [hsum, map_sum] at hy; simp_rw [h1gen] at hy; exact hy
      obtain ⟨w, hw⟩ := P.exact u hu0
      refine ⟨∑ l, (biproduct.ι (fun _ : Fin P.m => compObj p) l).fst
        (rpEquiv p (rpFromK p (w l))), ?_⟩
      rw [map_sum, hsum]
      have hml : ∀ l : Fin P.m,
          (pbMatK P).fst ((biproduct.ι (fun _ : Fin P.m => compObj p) l).fst
            (rpEquiv p (rpFromK p (w l)))) =
          ∑ n0 : Fin P.n, (biproduct.ι (fun _ : Fin P.n => compObj p) n0).fst
            (rpEquiv p (rpFromK p (w l * P.A l n0))) := fun l => by
        have hexp : biproduct.ι (fun _ : Fin P.m => compObj p) l ≫ pbMatK P =
            ∑ n0 : Fin P.n, compEnd p (rpFromK p (P.A l n0)) ≫
              biproduct.ι (fun _ : Fin P.n => compObj p) n0 := by
          apply biproduct.hom_ext; intro n1
          simp only [pbMatK, biproduct.ι_matrix, biproduct.lift_π, Preadditive.sum_comp,
            Category.assoc]
          rw [Finset.sum_eq_single n1]
          · simp
          · intro n0 _ hne; simp [biproduct.ι_π_ne _ hne]
          · intro h'; exact (h' (Finset.mem_univ n1)).elim
        change (biproduct.ι (fun _ : Fin P.m => compObj p) l ≫ pbMatK P).fst _ = _
        rw [hexp, hfsum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun n0 _ => ?_
        change (biproduct.ι (fun _ : Fin P.n => compObj p) n0).fst
          (rpEnd p (rpFromK p (P.A l n0)) (rpEquiv p (rpFromK p (w l)))) = _
        rw [rpEnd_apply, LinearEquiv.symm_apply_apply, ← map_mul, mul_comm]
      simp_rw [hml]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n0 _ => ?_
      let ιL : (Fin p.1.natDegree → k) →ₗ[k]
          (Fin (⨁ fun _ : Fin P.n => compObj p).fst.dim → k) :=
        (biproduct.ι (fun _ : Fin P.n => compObj p) n0).fst
      change ∑ l, ιL (rpEquiv p (rpFromK p (w l * P.A l n0))) =
        ιL (rpEquiv p (rpFromK p (u n0)))
      rw [← hw n0, map_sum (rpFromK p), map_sum (rpEquiv p), map_sum ιL])⟩

private noncomputable def evalPureBiprodIso {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F)
    (p : GoodPoly k) (U : SVect K) (t : ℕ) :
    (⨁ fun _ : Fin (t * U.dim) => F.obj (compObj p, sv K 1)) ≅
      F.obj (⨁ fun _ : Fin t => compObj p, U) :=
  let X0 : PB k := compObj p
  let U0 : SVect K := sv K 1
  let fX : Fin t → PB k := fun _ => X0
  { hom := biproduct.desc fun idx : Fin (t * U.dim) =>
      F.map ((biproduct.ι fX (finProdFinEquiv.symm idx).1,
              svIncl K U (finProdFinEquiv.symm idx).2) : (X0, U0) ⟶ (⨁ fX, U))
    inv := biproduct.lift fun idx : Fin (t * U.dim) =>
      F.map ((biproduct.π fX (finProdFinEquiv.symm idx).1,
              svProj K U (finProdFinEquiv.symm idx).2) : (⨁ fX, U) ⟶ (X0, U0))
    hom_inv_id := by
      apply biproduct.hom_ext'; intro a; apply biproduct.hom_ext; intro b
      simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
      rw [← F.map_comp]
      let ia := (finProdFinEquiv.symm a).1; let ja := (finProdFinEquiv.symm a).2
      let ib := (finProdFinEquiv.symm b).1; let jb := (finProdFinEquiv.symm b).2
      by_cases hab : a = b
      · subst hab
        have hid : ((biproduct.ι fX ia, svIncl K U ja) : (X0, U0) ⟶ (⨁ fX, U)) ≫
            (biproduct.π fX ia, svProj K U ja) = 𝟙 (X0, U0) :=
          prodHom_ext (biproduct.ι_π_self fX ia)
            ((svIncl_svProj K U ja ja).trans (if_pos rfl))
        rw [hid, F.map_id, biproduct.ι_π_self]
      · rw [biproduct.ι_π_ne _ hab]
        by_cases h1 : ia = ib
        · have h2 : ja ≠ jb := fun h2 =>
            hab (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
          have hsp : ((biproduct.ι fX ia, svIncl K U ja) : (X0, U0) ⟶ (⨁ fX, U)) ≫
              ((biproduct.π fX ib, svProj K U jb) : (⨁ fX, U) ⟶ (X0, U0)) =
              ((biproduct.ι fX ia ≫ biproduct.π fX ib, 𝟙 U0) : (X0, U0) ⟶ (X0, U0)) ≫
                ((𝟙 X0, 0) : (X0, U0) ⟶ (X0, U0)) :=
            prodHom_ext (Category.comp_id _).symm
              (((svIncl_svProj K U ja jb).trans (if_neg h2)).trans (Category.id_comp _).symm)
          rw [hsp, F.map_comp, rb_snd_zero hF, comp_zero]
        · have hsp : ((biproduct.ι fX ia, svIncl K U ja) : (X0, U0) ⟶ (⨁ fX, U)) ≫
              ((biproduct.π fX ib, svProj K U jb) : (⨁ fX, U) ⟶ (X0, U0)) =
              ((0, 𝟙 U0) : (X0, U0) ⟶ (X0, U0)) ≫
                ((𝟙 X0, svIncl K U ja ≫ svProj K U jb) : (X0, U0) ⟶ (X0, U0)) :=
            prodHom_ext ((biproduct.ι_π_ne fX h1).trans zero_comp.symm) (Category.id_comp _).symm
          rw [hsp, F.map_comp, rb_fst_zero hF, zero_comp]
    inv_hom_id := by
      rw [biproduct.lift_desc, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      trans ∑ i : Fin t, F.map ((biproduct.π fX i ≫ biproduct.ι fX i, 𝟙 U) :
        (⨁ fX, U) ⟶ (⨁ fX, U))
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hsp : ∀ j : Fin U.dim,
            F.map ((biproduct.π fX (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1,
                    svProj K U (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) :
              (⨁ fX, U) ⟶ (X0, U0)) ≫
              F.map ((biproduct.ι fX (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1,
                      svIncl K U (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) :
                (X0, U0) ⟶ (⨁ fX, U)) =
            F.map ((biproduct.π fX i ≫ biproduct.ι fX i, 𝟙 U) : (⨁ fX, U) ⟶ (⨁ fX, U)) ≫
              F.map ((𝟙 (⨁ fX), svProj K U j ≫ svIncl K U j) : (⨁ fX, U) ⟶ (⨁ fX, U)) :=
          fun j => by
            rw [finProdFinEquiv.symm_apply_apply, ← F.map_comp, ← F.map_comp]
            exact congrArg F.map (prodHom_ext (Category.comp_id _).symm (Category.id_comp _).symm)
        simp_rw [hsp, ← Preadditive.comp_sum, ← rb_snd_sum hF, svProj_svIncl_sum]
        have hid : F.map ((𝟙 (⨁ fX), 𝟙 U) : (⨁ fX, U) ⟶ (⨁ fX, U)) = 𝟙 _ := F.map_id (⨁ fX, U)
        rw [hid, Category.comp_id]
      · rw [← rb_fst_sum hF, biproduct.total]; exact F.map_id (⨁ fX, U) }

private lemma evalPure_sq {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F)
    {p : GoodPoly k} {X : PB k} {hX : KillBy p X} (P : FPres p X hX) (U : SVect K) :
    matE hF p (purePres P U).A ≫ (evalPureBiprodIso hF p U P.n).hom =
      (evalPureBiprodIso hF p U P.m).hom ≫
        F.map ((pbMatK P, 𝟙 U) :
          (⨁ fun _ : Fin P.m => compObj p, U) ⟶ (⨁ fun _ : Fin P.n => compObj p, U)) := by
  let X0 : PB k := compObj p; let U0 : SVect K := sv K 1
  let fM : Fin P.m → PB k := fun _ => X0
  let fN : Fin P.n → PB k := fun _ => X0
  let fE (t : ℕ) : Fin (t * U.dim) → E := fun _ => F.obj (X0, U0)
  let bN : (⨁ fE P.n) ≅ F.obj (⨁ fN, U) := evalPureBiprodIso hF p U P.n
  let bM : (⨁ fE P.m) ≅ F.obj (⨁ fM, U) := evalPureBiprodIso hF p U P.m
  let mA : (⨁ fE P.m) ⟶ (⨁ fE P.n) := matE hF p (purePres P U).A
  refine (cancel_mono bN.inv).mp ?_
  have hcancel : (mA ≫ bN.hom) ≫ bN.inv = mA := by
    rw [Category.assoc, bN.hom_inv_id, Category.comp_id]
  refine hcancel.trans ?_
  apply biproduct.hom_ext'; intro mj; apply biproduct.hom_ext; intro nj
  let l := (finProdFinEquiv.symm mj).1; let jm := (finProdFinEquiv.symm mj).2
  let n0 := (finProdFinEquiv.symm nj).1; let jn := (finProdFinEquiv.symm nj).2
  have hL : (biproduct.ι (fE P.m) mj ≫ mA) ≫ biproduct.π (fE P.n) nj =
      rhoAlg hF p (if jm = jn then rpKtoRpK K p (P.A l n0) else 0) :=
    (congrArg (· ≫ _) (biproduct.ι_matrix _ mj)).trans (biproduct.lift_π _ nj)
  have hR : (biproduct.ι (fE P.m) mj ≫ (bM.hom ≫
      F.map ((pbMatK P, 𝟙 U) : (⨁ fM, U) ⟶ (⨁ fN, U))) ≫ bN.inv) ≫ biproduct.π (fE P.n) nj =
      F.map ((compEnd p (rpFromK p (P.A l n0)),
              svIncl K U jm ≫ svProj K U jn) : (X0, U0) ⟶ (X0, U0)) := by
    have s1 : biproduct.ι (fE P.m) mj ≫ bM.hom =
        F.map ((biproduct.ι fM l, svIncl K U jm) : (X0, U0) ⟶ (⨁ fM, U)) :=
      biproduct.ι_desc _ mj
    have s2 : bN.inv ≫ biproduct.π (fE P.n) nj =
        F.map ((biproduct.π fN n0, svProj K U jn) : (⨁ fN, U) ⟶ (X0, U0)) :=
      biproduct.lift_π _ nj
    have hM : (biproduct.ι fM l ≫ pbMatK P) ≫ biproduct.π fN n0 =
        compEnd p (rpFromK p (P.A l n0)) :=
      (congrArg (· ≫ _) (biproduct.ι_matrix _ l)).trans (biproduct.lift_π _ n0)
    have ha : (biproduct.ι (fE P.m) mj ≫ (bM.hom ≫
        F.map ((pbMatK P, 𝟙 U) : (⨁ fM, U) ⟶ (⨁ fN, U))) ≫ bN.inv) ≫ biproduct.π (fE P.n) nj =
        (biproduct.ι (fE P.m) mj ≫ bM.hom) ≫
          F.map ((pbMatK P, 𝟙 U) : (⨁ fM, U) ⟶ (⨁ fN, U)) ≫
          (bN.inv ≫ biproduct.π (fE P.n) nj) := by simp only [Category.assoc]
    rw [ha, s1, s2, ← F.map_comp, ← F.map_comp]
    exact congrArg F.map (prodHom_ext
      (show biproduct.ι fM l ≫ pbMatK P ≫ biproduct.π fN n0 = _ from
        (Category.assoc _ _ _).symm.trans hM)
      (show svIncl K U jm ≫ 𝟙 U ≫ svProj K U jn = svIncl K U jm ≫ svProj K U jn from
        congrArg (svIncl K U jm ≫ ·) (Category.id_comp (svProj K U jn))))
  have hmid : (rhoAlg hF p (if jm = jn then rpKtoRpK K p (P.A l n0) else 0) :
      F.obj (X0, U0) ⟶ F.obj (X0, U0)) =
      F.map ((compEnd p (rpFromK p (P.A l n0)),
              svIncl K U jm ≫ svProj K U jn) : (X0, U0) ⟶ (X0, U0)) := by
    by_cases hj : jm = jn
    · rw [if_pos hj, hj, svIncl_svProj, if_pos rfl]; exact rhoAlg_rp hF p _
    · rw [if_neg hj, map_zero, svIncl_svProj, if_neg hj]
      let z0 : U0 ⟶ U0 := 0
      let uA : (X0, U0) ⟶ (X0, U0) := (compEnd p (rpFromK p (P.A l n0)), 𝟙 U0)
      let uB : (X0, U0) ⟶ (X0, U0) := (𝟙 X0, z0)
      have hsp : ((compEnd p (rpFromK p (P.A l n0)), z0) : (X0, U0) ⟶ (X0, U0)) = uA ≫ uB :=
        prodHom_ext (Category.comp_id _).symm (Category.id_comp z0).symm
      rw [hsp, F.map_comp, rb_snd_zero hF, comp_zero]
  exact hL.trans (hmid.trans hR.symm)

private noncomputable def evalPureIso {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F)
    {p : GoodPoly k} {X : PB k} {hX : KillBy p X} (P : FPres p X hX) (U : SVect K) :
    evalP hF (purePres P U) ≅ F.obj (X, U) :=
  have : (Prod.sectL (PB k) U ⋙ F).Additive := (hF.2 U).1
  have : PreservesFiniteColimits (Prod.sectL (PB k) U ⋙ F) := (hF.2 U).2.2
  let φU := Prod.sectL (PB k) U ⋙ F
  let fE (t : ℕ) : Fin (t * U.dim) → E := fun _ => F.obj (compObj p, sv K 1)
  let bN : (⨁ fE P.n) ≅ F.obj (⨁ fun _ : Fin P.n => compObj p, U) :=
    evalPureBiprodIso hF p U P.n
  let bM : (⨁ fE P.m) ≅ F.obj (⨁ fun _ : Fin P.m => compObj p, U) :=
    evalPureBiprodIso hF p U P.m
  let mA : (⨁ fE P.m) ⟶ (⨁ fE P.n) := matE hF p (purePres P U).A
  let piF : F.obj (⨁ fun _ : Fin P.n => compObj p, U) ⟶ F.obj (X, U) := φU.map (pbPiMor P)
  let matF : F.obj (⨁ fun _ : Fin P.m => compObj p, U) ⟶
      F.obj (⨁ fun _ : Fin P.n => compObj p, U) := φU.map (pbMatK P)
  have hsq : mA ≫ bN.hom = bM.hom ≫ matF := evalPure_sq hF P U
  have hgw : φU.map (pbMatK P) ≫ φU.map (pbPiMor P) = 0 := by
    rw [← φU.map_comp, pbPiMor_w P, φU.map_zero]
  have hhomw : mA ≫ bN.hom ≫ piF = 0 := by
    rw [← Category.assoc, hsq, Category.assoc]
    exact (congrArg (bM.hom ≫ ·) hgw).trans comp_zero
  let hom0 : evalP hF (purePres P U) ⟶ F.obj (X, U) :=
    cokernel.desc (matE hF p (purePres P U).A) (bN.hom ≫ piF) hhomw
  have hex : ∃ inv0 : F.obj (X, U) ⟶ evalP hF (purePres P U),
      hom0 ≫ inv0 = 𝟙 _ ∧ inv0 ≫ hom0 = 𝟙 _ := by
    let hcFU := mapCokernelCoforkIsColimit φU (pbPiMor_w P) hgw (pbPiIsCokernel P)
    let πA : (⨁ fE P.n) ⟶ evalP hF (purePres P U) := cokernel.π (matE hF p (purePres P U).A)
    have hinvw : matF ≫ bN.inv ≫ πA = 0 := by
      refine (cancel_epi bM.hom).mp ?_
      rw [comp_zero, ← Category.assoc, ← hsq, Category.assoc, bN.hom_inv_id_assoc]
      exact cokernel.condition (matE hF p (purePres P U).A)
    let inv0 : F.obj (X, U) ⟶ evalP hF (purePres P U) :=
      hcFU.desc (CokernelCofork.ofπ (bN.inv ≫ πA) hinvw)
    have hfac : piF ≫ inv0 = bN.inv ≫ πA := hcFU.fac _ WalkingParallelPair.one
    have hdesc : πA ≫ hom0 = bN.hom ≫ piF := cokernel.π_desc _ _ _
    exact ⟨inv0,
      cokernel_hom_ext (by
        show πA ≫ hom0 ≫ inv0 = πA ≫ 𝟙 _
        rw [← Category.assoc, hdesc, Category.assoc, hfac, bN.hom_inv_id_assoc, Category.comp_id]),
      Cofork.IsColimit.hom_ext hcFU (by
        show piF ≫ inv0 ≫ hom0 = piF ≫ 𝟙 _
        rw [← Category.assoc, hfac, Category.assoc, hdesc, bN.inv_hom_id_assoc, Category.comp_id])⟩
  { hom := hom0, inv := hex.choose, hom_inv_id := hex.choose_spec.1,
    inv_hom_id := hex.choose_spec.2 }

private lemma evalPureIso_spec {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F)
    {p : GoodPoly k} {X : PB k} {hX : KillBy p X} (P : FPres p X hX) (U : SVect K) :
    cokernel.π (matE hF p (purePres P U).A) ≫ (evalPureIso hF P U).hom =
      (evalPureBiprodIso hF p U P.n).hom ≫
        F.map ((pbPiMor P, 𝟙 U) : (⨁ fun _ : Fin P.n => compObj p, U) ⟶ (X, U)) :=
  cokernel.π_desc _ _ _

private lemma evalPureIso_nat {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F)
    {p : GoodPoly k} {X X' : PB k} {hX : KillBy p X} {hX' : KillBy p X'}
    (P : FPres p X hX) (P' : FPres p X' hX') {U U' : SVect K}
    (f : X ⟶ X') (g : U ⟶ U') :
    evalMap hF (purePres P U) (purePres P' U')
        ((pbTensor k K).map ((f, g) : (X, U) ⟶ (X', U'))).hom ≫ (evalPureIso hF P' U').hom =
      (evalPureIso hF P U).hom ≫ F.map ((f, g) : (X, U) ⟶ (X', U')) := by
  obtain ⟨Bk, hBk⟩ := exists_liftMat P P' f
  let eN : Fin P.n × Fin U.dim ≃ Fin (P.n * U.dim) := finProdFinEquiv
  let eN' : Fin P'.n × Fin U'.dim ≃ Fin (P'.n * U'.dim) := finProdFinEquiv
  let B : Fin (P.n * U.dim) → Fin (P'.n * U'.dim) → RpK K p := fun nj nj' =>
    g (Pi.single (eN.symm nj).2 1) (eN'.symm nj').2 •
      rpKtoRpK K p (Bk (eN.symm nj).1 (eN'.symm nj').1)
  have hB : IsLiftMat (purePres P U) (purePres P' U')
      ((pbTensor k K).map ((f, g) : (X, U) ⟶ (X', U'))).hom B := fun nj => by
    rcases hnj : eN.symm nj with ⟨n0, j⟩
    funext idx; rcases hidx : finProdFinEquiv.symm idx with ⟨i', j'⟩
    change (∑ nj' : Fin (P'.n * U'.dim),
      zAct (killBy_pbTensor hX' U') (B nj nj') ((purePres P' U').gen nj')) idx = _
    have hact : ∀ (n0' : Fin P'.n) (j0 : Fin U'.dim),
        zAct (killBy_pbTensor hX' U') (g (Pi.single j 1) j0 • rpKtoRpK K p (Bk n0 n0'))
          ((purePres P' U').gen (eN' (n0', j0))) idx =
        g (Pi.single j 1) j0 *
          (if j' = j0 then algebraMap k K (zAct hX' (Bk n0 n0') (P'.gen n0') i') else 0) :=
      fun n0' j0 => by
        have hgen0 : (purePres P' U').gen (eN' (n0', j0)) =
            fun idx0 : Fin (X'.fst.dim * U'.dim) =>
              if (finProdFinEquiv.symm idx0).2 = j0 then
                algebraMap k K (P'.gen n0' (finProdFinEquiv.symm idx0).1) else 0 := by
          funext idx0
          change (if (finProdFinEquiv.symm idx0).2 = (eN'.symm (eN' (n0', j0))).2 then
            algebraMap k K (P'.gen (eN'.symm (eN' (n0', j0))).1 (finProdFinEquiv.symm idx0).1)
            else 0) = _
          rw [eN'.symm_apply_apply]
        rw [hgen0]
        have hz := congrFun
          (zAct_embV hX' U' (Bk n0 n0') (g (Pi.single j 1) j0) (P'.gen n0') j0) idx
        refine hz.trans ?_
        change g (Pi.single j 1) j0 *
          (if (finProdFinEquiv.symm idx).2 = j0 then
            algebraMap k K (zAct hX' (Bk n0 n0') (P'.gen n0') (finProdFinEquiv.symm idx).1)
           else 0) = _
        rw [hidx]
    rw [← eN'.sum_comp]
    simp only [Fintype.sum_prod_type, Finset.sum_apply, B, hnj, Equiv.symm_apply_apply, hact]
    trans g (Pi.single j 1) j' * algebraMap k K (P'.pi (Bk n0) i')
    · simp only [FPres.pi, Finset.sum_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n0' _ => ?_
      rw [Finset.sum_eq_single j']
      · rw [if_pos rfl]
      · intro j0 _ hne; rw [if_neg (Ne.symm hne), mul_zero]
      · intro h'; exact (h' (Finset.mem_univ j')).elim
    · rw [hBk n0]
      let gL : (Fin U.dim → K) →ₗ[K] (Fin U'.dim → K) := g
      let fL : (Fin X.fst.dim → k) →ₗ[k] (Fin X'.fst.dim → k) := f.fst
      have hRHS : (((pbTensor k K).map ((f, g) : (X, U) ⟶ (X', U'))).hom.fst
          ((purePres P U).gen nj)) idx =
          ∑ i : Fin X.fst.dim, algebraMap k K (fL (Pi.single i 1) i') *
            gL (fun j0 => if j0 = j then algebraMap k K (P.gen n0 i) else 0) j' := by
        change ∑ i : Fin X.fst.dim,
          algebraMap k K (fL (Pi.single i 1) (finProdFinEquiv.symm idx).1) *
            gL (fun j0 => (purePres P U).gen nj (finProdFinEquiv (i, j0)))
              (finProdFinEquiv.symm idx).2 = _
        rw [hidx]
        refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (congrFun (congrArg gL
          (funext fun j0 => ?_)) j')
        change (if (finProdFinEquiv.symm (finProdFinEquiv (i, j0))).2 = (eN.symm nj).2 then
          algebraMap k K (P.gen (eN.symm nj).1 (finProdFinEquiv.symm (finProdFinEquiv (i, j0))).1)
          else 0) = _
        rw [finProdFinEquiv.symm_apply_apply, hnj]
      rw [hRHS]
      have hgj : ∀ i, (fun j0 : Fin U.dim => if j0 = j then algebraMap k K (P.gen n0 i) else 0) =
          algebraMap k K (P.gen n0 i) • Pi.single j (1 : K) := fun _ =>
        funext fun _ => by simp [Pi.single_apply]
      simp_rw [hgj, map_smul gL, Pi.smul_apply, smul_eq_mul]
      have hf1 : f.fst (P.gen n0) i' = ∑ i, P.gen n0 i * fL (Pi.single i 1) i' := by
        have hw : P.gen n0 = ∑ i, P.gen n0 i • Pi.single i (1 : k) :=
          funext fun _ => by simp [Pi.single_apply]
        change fL (P.gen n0) i' = _
        conv_lhs => rw [hw]
        simp [map_sum fL, map_smul fL]
      rw [hf1, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  have hgen : ∀ n0 : Fin P.n,
      ∑ n0' : Fin P'.n, compEnd p (rpFromK p (Bk n0 n0')) ≫ pbGenMor P' n0' =
        pbGenMor P n0 ≫ f := fun n0 => by
    have hfsum : ∀ (s : Finset (Fin P'.n)) (fn : Fin P'.n → (compObj p ⟶ X')),
        (∑ a ∈ s, fn a).fst = ∑ a ∈ s, (fn a).fst := fun s fn => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    have hfst : (∑ n0' : Fin P'.n, compEnd p (rpFromK p (Bk n0 n0')) ≫ pbGenMor P' n0').fst =
        (pbGenMor P n0 ≫ f).fst := sv_hom_ext fun v i => by
      rw [hfsum, LinearMap.sum_apply, Finset.sum_apply]
      have ht : ∀ n0', (compEnd p (rpFromK p (Bk n0 n0')) ≫ pbGenMor P' n0').fst v =
          zAct hX' (rpToRpK k p ((rpEquiv p).symm v))
            (zAct hX' (Bk n0 n0') (P'.gen n0')) := fun n0' => by
        change zAct hX' (rpToRpK k p ((rpEquiv p).symm
          (rpEnd p (rpFromK p (Bk n0 n0')) v))) (P'.gen n0') = _
        rw [rpEnd_apply, LinearEquiv.symm_apply_apply, map_mul, rpToK_fromK, mul_comm, map_mul]; rfl
      simp_rw [ht, ← Finset.sum_apply, ← map_sum]
      change zAct hX' (rpToRpK k p ((rpEquiv p).symm v)) (P'.pi (Bk n0)) i =
        f.fst (zAct hX (rpToRpK k p ((rpEquiv p).symm v)) (P.gen n0)) i
      rw [hBk n0, zAct_comm hX hX' f]
    refine pbHom_ext hfst ?_
    have hsnd : ∀ u : compObj p ⟶ X',
        u.snd = (u.fst : sv k p.1.natDegree ⟶ X'.fst) ≫ (X'.iso.hom.1 : X'.fst ⟶ X'.snd) :=
      fun u => by
        have hw : (u.fst : sv k p.1.natDegree ⟶ X'.fst) ≫ (X'.iso.hom.1 : X'.fst ⟶ X'.snd) =
            𝟙 (sv k p.1.natDegree) ≫ (u.snd : sv k p.1.natDegree ⟶ X'.snd) := congrArg Prod.fst u.w
        rw [Category.id_comp] at hw; exact hw.symm
    rw [hsnd, hsnd, hfst]
  have hgu : ∀ j : Fin U.dim,
      ∑ j' : Fin U'.dim, kSc K (g (Pi.single j 1) j') ≫ svIncl K U' j' = svIncl K U j ≫ g :=
    fun j => by
      rw [sv_incl_comp]; refine Finset.sum_congr rfl fun j' _ => sv_hom_ext fun v t => ?_
      change (Pi.single (M := fun _ : Fin U'.dim => K) j' (g (Pi.single j 1) j' * v 0)) t =
        g (Pi.single j 1) j' * (Pi.single (M := fun _ : Fin U'.dim => K) j' (v 0)) t
      by_cases h : t = j'
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
  apply cokernel_hom_ext
  have hLHS : cokernel.π _ ≫ evalMap hF (purePres P U) (purePres P' U')
      ((pbTensor k K).map ((f, g) : (X, U) ⟶ (X', U'))).hom ≫ (evalPureIso hF P' U').hom =
      matE hF p B ≫ (evalPureBiprodIso hF p U' P'.n).hom ≫
        F.map ((pbPiMor P', 𝟙 U') : (⨁ fun _ : Fin P'.n => compObj p, U') ⟶ (X', U')) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (evalMap_spec hF _ _ _ hB)).trans
        ((Category.assoc _ _ _).trans (congrArg _ (evalPureIso_spec hF P' U'))))
  have hRHS : cokernel.π _ ≫ (evalPureIso hF P U).hom ≫ F.map ((f, g) : (X, U) ⟶ (X', U')) =
      ((evalPureBiprodIso hF p U P.n).hom ≫
        F.map ((pbPiMor P, 𝟙 U) : (⨁ fun _ : Fin P.n => compObj p, U) ⟶ (X, U))) ≫
        F.map ((f, g) : (X, U) ⟶ (X', U')) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (evalPureIso_spec hF P U))
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  apply biproduct.hom_ext'; intro nj
  rcases hnj : eN.symm nj with ⟨n0, j⟩
  rw [← Category.assoc, ι_matE, Preadditive.sum_comp, ← eN'.sum_comp]
  have hrho : ∀ (n0' : Fin P'.n) (j' : Fin U'.dim),
      (rhoAlg hF p (g (Pi.single j 1) j' • rpKtoRpK K p (Bk n0 n0')) :
        F.obj (compObj p, sv K 1) ⟶ F.obj (compObj p, sv K 1)) =
      F.map ((compEnd p (rpFromK p (Bk n0 n0')), kSc K (g (Pi.single j 1) j')) :
        (compObj p, sv K 1) ⟶ (compObj p, sv K 1)) := fun n0' j' => by
    have hrp : (rhoAlg hF p (rpKtoRpK K p (Bk n0 n0')) :
        F.obj (compObj p, sv K 1) ⟶ F.obj (compObj p, sv K 1)) =
        F.map ((compEnd p (rpFromK p (Bk n0 n0')), 𝟙 (sv K 1)) :
          (compObj p, sv K 1) ⟶ (compObj p, sv K 1)) := rhoAlg_rp hF p _
    rw [Algebra.smul_def, rhoAlg_mul, rhoAlg_K, hrp, ← F.map_comp]
    exact congrArg F.map (prodHom_ext (Category.id_comp _) (Category.comp_id _))
  simp only [Fintype.sum_prod_type, evalPureBiprodIso, Category.assoc, biproduct.ι_desc_assoc,
    Equiv.symm_apply_apply, B, eN, eN', hnj, hrho]
  trans ∑ n0' : Fin P'.n,
    F.map ((compEnd p (rpFromK p (Bk n0 n0')) ≫ pbGenMor P' n0', svIncl K U j ≫ g) :
      (compObj p, sv K 1) ⟶ (X', U'))
  · refine Finset.sum_congr rfl fun n0' _ => ?_
    have hsp : ∀ j' : Fin U'.dim,
        F.map ((compEnd p (rpFromK p (Bk n0 n0')), kSc K (g (Pi.single j 1) j')) :
          (compObj p, sv K 1) ⟶ (compObj p, sv K 1)) ≫
          F.map ((biproduct.ι (fun _ : Fin P'.n => compObj p) n0', svIncl K U' j') :
            (compObj p, sv K 1) ⟶ (⨁ fun _ : Fin P'.n => compObj p, U')) ≫
          F.map ((pbPiMor P', 𝟙 U') : (⨁ fun _ : Fin P'.n => compObj p, U') ⟶ (X', U')) =
        F.map ((compEnd p (rpFromK p (Bk n0 n0')) ≫ pbGenMor P' n0', 𝟙 (sv K 1)) :
          (compObj p, sv K 1) ⟶ (X', sv K 1)) ≫
          F.map ((𝟙 X', kSc K (g (Pi.single j 1) j') ≫ svIncl K U' j') :
            (X', sv K 1) ⟶ (X', U')) := fun j' => by
      rw [← F.map_comp, ← F.map_comp, ← F.map_comp]
      refine congrArg F.map (prodHom_ext ?_ ?_)
      · change compEnd p (rpFromK p (Bk n0 n0')) ≫
            biproduct.ι (fun _ : Fin P'.n => compObj p) n0' ≫ pbPiMor P' =
          (compEnd p (rpFromK p (Bk n0 n0')) ≫ pbGenMor P' n0') ≫ 𝟙 X'
        rw [Category.comp_id, pbPiMor, biproduct.ι_desc]
      · change kSc K (g (Pi.single j 1) j') ≫ svIncl K U' j' ≫ 𝟙 U' =
          𝟙 (sv K 1) ≫ kSc K (g (Pi.single j 1) j') ≫ svIncl K U' j'
        rw [Category.comp_id, Category.id_comp]
    simp_rw [hsp, ← Preadditive.comp_sum, ← rb_snd_sum hF, hgu j, ← F.map_comp]
    exact congrArg F.map (prodHom_ext (Category.comp_id _) (Category.id_comp _))
  · rw [← F.map_comp]
    have hsp2 : ∀ n0' : Fin P'.n,
        F.map ((compEnd p (rpFromK p (Bk n0 n0')) ≫ pbGenMor P' n0', svIncl K U j ≫ g) :
          (compObj p, sv K 1) ⟶ (X', U')) =
        F.map ((compEnd p (rpFromK p (Bk n0 n0')) ≫ pbGenMor P' n0', 𝟙 (sv K 1)) :
          (compObj p, sv K 1) ⟶ (X', sv K 1)) ≫
          F.map ((𝟙 X', svIncl K U j ≫ g) : (X', sv K 1) ⟶ (X', U')) := fun _ => by
      rw [← F.map_comp]
      exact congrArg F.map (prodHom_ext (Category.comp_id _).symm (Category.id_comp _).symm)
    simp_rw [hsp2, ← Preadditive.sum_comp, ← rb_fst_sum hF, hgen n0, ← F.map_comp]
    refine congrArg F.map (prodHom_ext ?_ ?_)
    · change pbGenMor P n0 ≫ f =
        (biproduct.ι (fun _ : Fin P.n => compObj p) n0 ≫ pbPiMor P) ≫ f
      rw [pbPiMor, biproduct.ι_desc]
    · change 𝟙 (sv K 1) ≫ svIncl K U j ≫ g = (svIncl K U j ≫ 𝟙 U) ≫ g
      rw [Category.id_comp, Category.comp_id]

private lemma evalPureIso_tr {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [HasFiniteBiproducts E] [HasCokernels E]
    {F : PB k × SVect K ⥤ E} (hF : IsRexBilinear k F) {p q : GoodPoly k} (h : p.1 ∣ q.1)
    {X : PB k} {hp : KillBy p X} {hq : KillBy q X}
    (Pp : FPres p X hp) (Pq : FPres q X hq) (U : SVect K) :
    (trIso hF h (purePres Pp U) (purePres Pq U)).hom ≫ (evalPureIso hF Pp U).hom =
      (evalPureIso hF Pq U).hom := by
  have hch : (changePolyIso hF h (purePres Pp U)).hom ≫ (evalPureIso hF Pp U).hom =
      evalMap hF (resPres h (purePres Pp U)) (purePres (resPres h Pp) U) (𝟙 _) ≫
        (evalPureIso hF (resPres h Pp) U).hom := by
    have hId : IsLiftMat (resPres h (purePres Pp U)) (purePres (resPres h Pp) U) (𝟙 _)
        (fun i j : Fin (Pp.n * U.dim) => if i = j then (1 : RpK K q) else 0) :=
      fun i : Fin (Pp.n * U.dim) => by
      have hps := (purePres (resPres h Pp) U).pi_single i
      have hfe : (fun j : Fin (Pp.n * U.dim) => if i = j then (1 : RpK K q) else 0) =
          Pi.single (M := fun _ => RpK K q) i 1 := funext fun j => by
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl]; exact (Pi.single_eq_same (M := fun _ => RpK K q) i 1).symm
        · rw [if_neg hij]; exact (Pi.single_eq_of_ne (M := fun _ => RpK K q) (Ne.symm hij) 1).symm
      exact (congrArg (purePres (resPres h Pp) U).pi hfe).trans hps
    apply cokernel_hom_ext
    have hL : cokernel.π _ ≫ (changePolyIso hF h (purePres Pp U)).hom ≫
        (evalPureIso hF Pp U).hom =
        biproduct.map (fun _ : Fin (Pp.n * U.dim) =>
          F.map ((compQuot h, 𝟙 (sv K 1)) : (compObj q, sv K 1) ⟶ (compObj p, sv K 1))) ≫
        (evalPureBiprodIso hF p U Pp.n).hom ≫
        F.map ((pbPiMor Pp, 𝟙 U) : (⨁ fun _ : Fin Pp.n => compObj p, U) ⟶ (X, U)) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (changePolyIso_spec hF h _)).trans
        ((Category.assoc _ _ _).trans (congrArg _ (evalPureIso_spec hF Pp U))))
    have hR : cokernel.π _ ≫
        evalMap hF (resPres h (purePres Pp U)) (purePres (resPres h Pp) U) (𝟙 _) ≫
        (evalPureIso hF (resPres h Pp) U).hom =
        (evalPureBiprodIso hF q U Pp.n).hom ≫
        F.map ((pbPiMor (resPres h Pp), 𝟙 U) :
          (⨁ fun _ : Fin Pp.n => compObj q, U) ⟶ (X, U)) := by
      have hm1 := evalMap_spec hF (resPres h (purePres Pp U)) (purePres (resPres h Pp) U) (𝟙 _) hId
      have hm2 : matE hF q (fun i j : Fin (Pp.n * U.dim) => if i = j then (1 : RpK K q) else 0) ≫
          cokernel.π (matE hF q (purePres (resPres h Pp) U).A) =
          cokernel.π (matE hF q (purePres (resPres h Pp) U).A) :=
        (congrArg (· ≫ _) (matE_id hF q (Pp.n * U.dim))).trans (Category.id_comp _)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hm1.trans hm2)).trans (evalPureIso_spec hF (resPres h Pp) U))
    refine hL.trans (Eq.trans ?_ hR.symm)
    apply biproduct.hom_ext'; intro nj
    let n0 := (finProdFinEquiv.symm nj).1
    let j0 := (finProdFinEquiv.symm nj).2
    simp only [evalPureBiprodIso, biproduct.ι_map_assoc, biproduct.ι_desc_assoc]
    rw [← F.map_comp, ← F.map_comp, ← F.map_comp]
    refine congrArg F.map (prodHom_ext ?_ ?_)
    · change compQuot h ≫ biproduct.ι (fun _ : Fin Pp.n => compObj p) n0 ≫ pbPiMor Pp =
        biproduct.ι (fun _ : Fin Pp.n => compObj q) n0 ≫ pbPiMor (resPres h Pp)
      rw [pbPiMor, biproduct.ι_desc, pbPiMor, biproduct.ι_desc]
      have hfst : (compQuot h ≫ pbGenMor Pp n0).fst = (pbGenMor (resPres h Pp) n0).fst :=
        sv_hom_ext fun v i => by
          have hl : (compQuot h ≫ pbGenMor Pp n0).fst v i =
              zAct hp (rpToRpK k p (rpQuot h ((rpEquiv q).symm v))) (Pp.gen n0) i := by
            change zAct hp (rpToRpK k p ((rpEquiv p).symm
              (rpEquiv p (rpQuot h ((rpEquiv q).symm v))))) (Pp.gen n0) i = _
            rw [LinearEquiv.symm_apply_apply]
          have hr : (pbGenMor (resPres h Pp) n0).fst v i =
              zAct (killBy_of_dvd h hp) (rpToRpK k q ((rpEquiv q).symm v)) (Pp.gen n0) i := rfl
          have heq : (rpToRpK k p).comp (rpQuot h) = (rpQuotK k h).comp (rpToRpK k q) :=
            AdjoinRoot.algHom_ext (by simp [rpToRpK, rpQuot, rpQuotK])
          have heqv := AlgHom.congr_fun heq ((rpEquiv q).symm v)
          simp only [AlgHom.comp_apply] at heqv
          rw [hl, hr, zAct_quotK h hp, heqv]
      refine pbHom_ext hfst ?_
      have hsnd : ∀ u : compObj q ⟶ X,
          u.snd = (u.fst : sv k q.1.natDegree ⟶ X.fst) ≫ (X.iso.hom.1 : X.fst ⟶ X.snd) :=
        fun u => by
          have hw : (u.fst : sv k q.1.natDegree ⟶ X.fst) ≫ (X.iso.hom.1 : X.fst ⟶ X.snd) =
              𝟙 (sv k q.1.natDegree) ≫ (u.snd : sv k q.1.natDegree ⟶ X.snd) :=
            congrArg Prod.fst u.w
          rw [Category.id_comp] at hw; exact hw.symm
      rw [hsnd, hsnd, hfst]
    · change 𝟙 (sv K 1) ≫ svIncl K U j0 ≫ 𝟙 U = svIncl K U j0 ≫ 𝟙 U
      rw [Category.id_comp]
  have hid := evalPureIso_nat hF (resPres h Pp) Pq (𝟙 X) (𝟙 U)
  have hpid : ((pbTensor k K).map ((𝟙 X, 𝟙 U) : (X, U) ⟶ (X, U))).hom = 𝟙 _ :=
    congrArg InducedCategory.Hom.hom ((pbTensor k K).map_id (X, U))
  have hfid : F.map ((𝟙 X, 𝟙 U) : (X, U) ⟶ (X, U)) = 𝟙 _ := F.map_id (X, U)
  rw [hpid, hfid, Category.comp_id] at hid
  calc (evalMap hF (purePres Pq U) (resPres h (purePres Pp U)) (𝟙 _) ≫
          (changePolyIso hF h (purePres Pp U)).hom) ≫ (evalPureIso hF Pp U).hom
      = evalMap hF (purePres Pq U) (resPres h (purePres Pp U)) (𝟙 _) ≫
          evalMap hF (resPres h (purePres Pp U)) (purePres (resPres h Pp) U) (𝟙 _) ≫
          (evalPureIso hF (resPres h Pp) U).hom := by rw [Category.assoc, hch]
    _ = evalMap hF (purePres Pq U) (purePres (resPres h Pp) U) (𝟙 _) ≫
          (evalPureIso hF (resPres h Pp) U).hom := by
        rw [← Category.assoc, evalMap_comp, Category.id_comp]
    _ = (evalPureIso hF Pq U).hom := by
        rw [← hid, ← Category.assoc, evalMap_comp, Category.id_comp, evalMap_id, Category.id_comp]

private lemma isRexTensor_pbTensor (k K : Type u) [Field k] [Field K] [Algebra k K] :
    IsRexTensorProduct k (pbTensor k K) := by
  let hH := isRexBilinear_pbTensor k K
  refine ⟨hH, fun E _ _ _ _ => ?_⟩
  have : HasFiniteBiproducts E := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : HasCokernels E := hasCokernels_of_hasCoequalizers E
  let invPB : ObjectProperty.FullSubcategory
      (IsRexBilinear k (C := PB k) (D := SVect K) (E := E)) ⥤
      ObjectProperty.FullSubcategory (IsRexLinear k (C := AlgPB k K) (D := E)) :=
    { obj := fun F => ⟨extFun F.property, extFun_isRex F.property⟩
      map := fun {F1 F2} η => ObjectProperty.homMk (extNatTrans F1.property F2.property η.hom)
      map_id := fun F => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Z => by
        apply cokernel_hom_ext
        have : biproduct.map (fun _ : Fin (stdChoice Z).n =>
            𝟙 (F.obj.obj (compObj (pChoice Z), sv K 1))) = 𝟙 _ := by
          apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
          by_cases h : i = j
          · subst h; simp
          · simp [biproduct.ι_π_ne _ h]
        change cokernel.π _ ≫ evalNat F.property F.property (𝟙 F.obj) (stdChoice Z) =
          cokernel.π _ ≫ 𝟙 (evalP F.property (stdChoice Z))
        have hd : cokernel.π _ ≫ evalNat F.property F.property (𝟙 F.obj) (stdChoice Z) =
            biproduct.map (fun _ : Fin (stdChoice Z).n =>
              𝟙 (F.obj.obj (compObj (pChoice Z), sv K 1))) ≫ cokernel.π _ :=
          cokernel.π_desc _ _ _
        rw [hd, this, Category.id_comp, Category.comp_id]))
      map_comp := fun {F1 F2 F3} η θ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Z => by
        apply cokernel_hom_ext
        have hd13 : cokernel.π _ ≫ evalNat F1.property F3.property (η.hom ≫ θ.hom) (stdChoice Z) =
            biproduct.map (fun _ : Fin (stdChoice Z).n =>
              (η.hom ≫ θ.hom).app (compObj (pChoice Z), sv K 1)) ≫ cokernel.π _ :=
          cokernel.π_desc _ _ _
        have hd12 : cokernel.π _ ≫ evalNat F1.property F2.property η.hom (stdChoice Z) =
            biproduct.map (fun _ : Fin (stdChoice Z).n =>
              η.hom.app (compObj (pChoice Z), sv K 1)) ≫ cokernel.π _ :=
          cokernel.π_desc _ _ _
        have hd23 : cokernel.π _ ≫ evalNat F2.property F3.property θ.hom (stdChoice Z) =
            biproduct.map (fun _ : Fin (stdChoice Z).n =>
              θ.hom.app (compObj (pChoice Z), sv K 1)) ≫ cokernel.π _ :=
          cokernel.π_desc _ _ _
        change cokernel.π _ ≫ evalNat F1.property F3.property (η.hom ≫ θ.hom) (stdChoice Z) =
          cokernel.π _ ≫ evalNat F1.property F2.property η.hom (stdChoice Z) ≫
            evalNat F2.property F3.property θ.hom (stdChoice Z)
        rw [hd13, ← Category.assoc, hd12, Category.assoc, hd23, ← Category.assoc]
        refine congrArg (· ≫ _) ?_
        apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
        by_cases h : i = j
        · subst h; simp
        · simp [biproduct.ι_π_ne _ h])) }
  let unitI : 𝟭 _ ≅ rexPrecomp k hH E ⋙ invPB :=
    NatIso.ofComponents
      (fun G => ObjectProperty.isoMk _ (NatIso.ofComponents
        (fun Z => (unitObjIso G (stdChoice Z)).symm)
        (fun {Z Z'} f => by
          let q := gpMul (pChoice Z) (pChoice Z')
          let P := stdPres q Z.obj (killBy_of_dvd (dvd_mul_right _ _) (pChoice_spec Z))
          let P' := stdPres q Z'.obj (killBy_of_dvd (dvd_mul_left _ _) (pChoice_spec Z'))
          let hHG := ((rexPrecomp k hH E).obj G).property
          have hu : ∀ (W : AlgPB k K) (hq : (pChoice W).1 ∣ q.1),
              (unitObjIso G (stdChoice W)).hom =
              (extIso hHG (stdPres q W.obj (killBy_of_dvd hq (pChoice_spec W)))).hom ≫
                (unitObjIso G (stdPres q W.obj (killBy_of_dvd hq (pChoice_spec W)))).hom := by
            intro W hq
            let PW := stdPres q W.obj (killBy_of_dvd hq (pChoice_spec W))
            have h1 := extIso_tr hHG hq (stdChoice W) PW
            rw [extIso_self] at h1
            have hid : (𝟙 (evalP hHG (stdChoice W)) : evalP hHG (stdChoice W) ⟶ _) ≫
                (unitObjIso G (stdChoice W)).hom = (unitObjIso G (stdChoice W)).hom :=
              Category.id_comp _
            rw [← unitObjIso_tr G hq (stdChoice W) PW, ← Category.assoc, h1]; exact hid.symm
          let uZ : evalP hHG (stdChoice Z) ≅ G.obj.obj Z := unitObjIso G (stdChoice Z)
          let uZ' : evalP hHG (stdChoice Z') ≅ G.obj.obj Z' := unitObjIso G (stdChoice Z')
          let ef : evalP hHG (stdChoice Z) ⟶ evalP hHG (stdChoice Z') := (extFun hHG).map f
          show G.obj.map f ≫ uZ'.inv = uZ.inv ≫ ef
          refine (cancel_epi uZ.hom).mp ((cancel_mono uZ'.hom).mp ?_)
          have sL : (uZ.hom ≫ G.obj.map f ≫ uZ'.inv) ≫ uZ'.hom = uZ.hom ≫ G.obj.map f := by
            simp only [Category.assoc, uZ'.inv_hom_id, Category.comp_id]
          have sR : (uZ.hom ≫ uZ.inv ≫ ef) ≫ uZ'.hom = ef ≫ uZ'.hom := by
            rw [uZ.hom_inv_id_assoc]
          rw [sL, sR]
          change (unitObjIso G (stdChoice Z)).hom ≫ G.obj.map f =
            (extFun hHG).map f ≫ (unitObjIso G (stdChoice Z')).hom
          rw [hu Z (dvd_mul_right _ _), hu Z' (dvd_mul_left _ _)]
          calc ((extIso hHG P).hom ≫ (unitObjIso G P).hom) ≫ G.obj.map f
              = (extIso hHG P).hom ≫ evalMap hHG P P' f.hom ≫ (unitObjIso G P').hom := by
                rw [Category.assoc, unitObjIso_nat G P P' f]
            _ = (extFun hHG).map f ≫ (extIso hHG P').hom ≫ (unitObjIso G P').hom := by
                rw [← Category.assoc, ← extIso_nat hHG P P' f, Category.assoc])))
      (fun {G1 G2} η => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Z => by
        let hHG1 := ((rexPrecomp k hH E).obj G1).property
        let hHG2 := ((rexPrecomp k hH E).obj G2).property
        let u1 : evalP hHG1 (stdChoice Z) ≅ G1.obj.obj Z := unitObjIso G1 (stdChoice Z)
        let u2 : evalP hHG2 (stdChoice Z) ≅ G2.obj.obj Z := unitObjIso G2 (stdChoice Z)
        let en : evalP hHG1 (stdChoice Z) ⟶ evalP hHG2 (stdChoice Z) :=
          evalNat hHG1 hHG2 (Functor.whiskerLeft (pbTensor k K) η.hom) (stdChoice Z)
        let fH : Fin (stdChoice Z).n → AlgPB k K :=
          fun _ => (pbTensor k K).obj (compObj (pChoice Z), sv K 1)
        let fE1 : Fin (stdChoice Z).n → E := fun _ => G1.obj.obj ((pbTensor k K).obj
          (compObj (pChoice Z), sv K 1))
        let fE2 : Fin (stdChoice Z).n → E := fun _ => G2.obj.obj ((pbTensor k K).obj
          (compObj (pChoice Z), sv K 1))
        show η.hom.app Z ≫ u2.inv = u1.inv ≫ en
        refine (cancel_epi u1.hom).mp ((cancel_mono u2.hom).mp ?_)
        have sL : (u1.hom ≫ η.hom.app Z ≫ u2.inv) ≫ u2.hom = u1.hom ≫ η.hom.app Z := by
          simp only [Category.assoc, u2.inv_hom_id, Category.comp_id]
        have sR : (u1.hom ≫ u1.inv ≫ en) ≫ u2.hom = en ≫ u2.hom := by rw [u1.hom_inv_id_assoc]
        rw [sL, sR]; apply cokernel_hom_ext
        have hev : cokernel.π _ ≫ en =
            biproduct.map (fun _ : Fin (stdChoice Z).n =>
              η.hom.app ((pbTensor k K).obj (compObj (pChoice Z), sv K 1))) ≫ cokernel.π _ :=
          cokernel.π_desc _ _ _
        have h1 : cokernel.π _ ≫ u1.hom ≫ η.hom.app Z =
            ((biproduct.desc (f := fE1) fun j => G1.obj.map (biproduct.ι fH j)) ≫
              G1.obj.map (algPiMor (stdChoice Z))) ≫ η.hom.app Z :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (unitObjIso_spec G1 (stdChoice Z)))
        have h2 : cokernel.π _ ≫ en ≫ u2.hom =
            biproduct.map (fun _ : Fin (stdChoice Z).n =>
              η.hom.app ((pbTensor k K).obj (compObj (pChoice Z), sv K 1))) ≫
            (biproduct.desc (f := fE2) fun j => G2.obj.map (biproduct.ι fH j)) ≫
              G2.obj.map (algPiMor (stdChoice Z)) :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hev).trans
            ((Category.assoc _ _ _).trans (congrArg _ (unitObjIso_spec G2 (stdChoice Z)))))
        refine h1.trans (Eq.trans ?_ h2.symm)
        apply biproduct.hom_ext'; intro j
        have d1 : biproduct.ι fE1 j ≫ biproduct.desc (f := fE1)
            (fun i => G1.obj.map (biproduct.ι fH i)) = G1.obj.map (biproduct.ι fH j) :=
          biproduct.ι_desc _ j
        have d2 : biproduct.ι fE2 j ≫ biproduct.desc (f := fE2)
            (fun i => G2.obj.map (biproduct.ι fH i)) = G2.obj.map (biproduct.ι fH j) :=
          biproduct.ι_desc _ j
        have p1 : biproduct.ι fE1 j ≫
            ((biproduct.desc (f := fE1) fun i => G1.obj.map (biproduct.ι fH i)) ≫
              G1.obj.map (algPiMor (stdChoice Z))) ≫ η.hom.app Z =
            (G1.obj.map (biproduct.ι fH j) ≫
              G1.obj.map (algPiMor (stdChoice Z))) ≫ η.hom.app Z := by
          simp only [← Category.assoc, d1]
        have p2 : biproduct.ι fE1 j ≫
            biproduct.map (fun _ : Fin (stdChoice Z).n =>
              η.hom.app ((pbTensor k K).obj (compObj (pChoice Z), sv K 1))) ≫
            (biproduct.desc (f := fE2) fun i => G2.obj.map (biproduct.ι fH i)) ≫
              G2.obj.map (algPiMor (stdChoice Z)) =
            η.hom.app (fH j) ≫ G2.obj.map (biproduct.ι fH j) ≫
              G2.obj.map (algPiMor (stdChoice Z)) := by
          rw [biproduct.ι_map_assoc, ← Category.assoc (biproduct.ι fE2 j), d2]
        rw [p1, p2]
        rw [Category.assoc, η.hom.naturality, ← Category.assoc, η.hom.naturality, Category.assoc])))
  let pX (X : PB k) : GoodPoly k := (exists_goodPoly X (isAlgPB_self k X)).choose
  have hpX : ∀ X : PB k, KillBy (pX X) X := fun X =>
    (exists_goodPoly X (isAlgPB_self k X)).choose_spec
  let PX (X : PB k) : FPres (pX X) X (hpX X) := stdPres (pX X) X (hpX X)
  let counitI : invPB ⋙ rexPrecomp k hH E ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun F => ObjectProperty.isoMk _ (NatIso.ofComponents
        (fun a => extIso F.property (purePres (PX a.1) a.2) ≪≫ evalPureIso F.property (PX a.1) a.2)
        (fun {a b} fg => by
          let q := gpMul (pX a.1) (pX b.1)
          let Qa := stdPres q a.1 (killBy_of_dvd (dvd_mul_right _ _) (hpX a.1))
          let Qb := stdPres q b.1 (killBy_of_dvd (dvd_mul_left _ _) (hpX b.1))
          have hcmp : ∀ (X : PB k) (U : SVect K) (hq : (pX X).1 ∣ q.1),
              (extIso F.property (purePres (PX X) U)).hom ≫ (evalPureIso F.property (PX X) U).hom =
              (extIso F.property
                (purePres (stdPres q X (killBy_of_dvd hq (hpX X))) U)).hom ≫
                (evalPureIso F.property (stdPres q X (killBy_of_dvd hq (hpX X))) U).hom := by
            intro X U hq
            rw [← extIso_tr F.property hq (purePres (PX X) U)
              (purePres (stdPres q X (killBy_of_dvd hq (hpX X))) U), Category.assoc,
              evalPureIso_tr F.property hq (PX X) _ U]
          change (extFun F.property).map ((pbTensor k K).map fg) ≫
              (extIso F.property (purePres (PX b.1) b.2)).hom ≫
              (evalPureIso F.property (PX b.1) b.2).hom =
            ((extIso F.property (purePres (PX a.1) a.2)).hom ≫
              (evalPureIso F.property (PX a.1) a.2).hom) ≫ F.obj.map fg
          rw [hcmp a.1 a.2 (dvd_mul_right _ _), hcmp b.1 b.2 (dvd_mul_left _ _),
            ← Category.assoc, extIso_nat F.property (purePres Qa a.2) (purePres Qb b.2),
            Category.assoc]
          have hfg : evalMap F.property (purePres Qa a.2) (purePres Qb b.2)
              ((pbTensor k K).map fg).hom ≫ (evalPureIso F.property Qb b.2).hom =
              (evalPureIso F.property Qa a.2).hom ≫ F.obj.map fg :=
            evalPureIso_nat F.property Qa Qb fg.1 fg.2
          rw [hfg, Category.assoc])))
      (fun {F1 F2} η => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => by
        change (extNatTrans F1.property F2.property η.hom).app ((pbTensor k K).obj a) ≫
            (extIso F2.property (purePres (PX a.1) a.2)).hom ≫
            (evalPureIso F2.property (PX a.1) a.2).hom =
          ((extIso F1.property (purePres (PX a.1) a.2)).hom ≫
            (evalPureIso F1.property (PX a.1) a.2).hom) ≫ η.hom.app a
        rw [← Category.assoc, extNatTrans_iso F1.property F2.property η.hom (purePres (PX a.1) a.2),
          Category.assoc, Category.assoc]; congr 1
        apply cokernel_hom_ext
        have hL : cokernel.π _ ≫ evalNat F1.property F2.property η.hom (purePres (PX a.1) a.2) ≫
            (evalPureIso F2.property (PX a.1) a.2).hom =
            biproduct.map (fun _ : Fin ((PX a.1).n * a.2.dim) =>
              η.hom.app (compObj (pX a.1), sv K 1)) ≫
              (evalPureBiprodIso F2.property (pX a.1) a.2 (PX a.1).n).hom ≫
              F2.obj.map ((pbPiMor (PX a.1), 𝟙 a.2) :
                (⨁ fun _ : Fin (PX a.1).n => compObj (pX a.1), a.2) ⟶ (a.1, a.2)) :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (cokernel.π_desc _ _ _)).trans
              ((Category.assoc _ _ _).trans
                (congrArg _ (evalPureIso_spec F2.property (PX a.1) a.2))))
        have hR : cokernel.π _ ≫ (evalPureIso F1.property (PX a.1) a.2).hom ≫ η.hom.app a =
            ((evalPureBiprodIso F1.property (pX a.1) a.2 (PX a.1).n).hom ≫
              F1.obj.map ((pbPiMor (PX a.1), 𝟙 a.2) :
                (⨁ fun _ : Fin (PX a.1).n => compObj (pX a.1), a.2) ⟶ (a.1, a.2))) ≫
              η.hom.app a :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (evalPureIso_spec F1.property (PX a.1) a.2))
        refine hL.trans (Eq.trans ?_ hR.symm)
        apply biproduct.hom_ext'; intro nj
        let u1 : (compObj (pX a.1), sv K 1) ⟶
            (⨁ fun _ : Fin (PX a.1).n => compObj (pX a.1), a.2) :=
          (biproduct.ι (fun _ : Fin (PX a.1).n => compObj (pX a.1))
            (finProdFinEquiv.symm nj).1, svIncl K a.2 (finProdFinEquiv.symm nj).2)
        let u2 : (⨁ fun _ : Fin (PX a.1).n => compObj (pX a.1), a.2) ⟶ a :=
          (pbPiMor (PX a.1), 𝟙 a.2)
        simp only [evalPureBiprodIso, Category.assoc, biproduct.ι_map_assoc,
          biproduct.ι_desc_assoc]
        show η.hom.app _ ≫ F2.obj.map u1 ≫ F2.obj.map u2 =
          F1.obj.map u1 ≫ F1.obj.map u2 ≫ η.hom.app a
        symm
        rw [η.hom.naturality u2, ← Category.assoc, η.hom.naturality u1, Category.assoc])))
  exact isEquiv_of_isos (rexPrecomp k hH E) invPB unitI counitI

/-! ### Section 6: Transcendental automorphism counterexample and `OMA.disproof` -/

private lemma pb_fst_snd_presColim (K : Type u) [Field K] :
    PreservesFiniteColimits (CatPullback.fstFunctor (diagFun (SVect K)) (diagFun (SVect K))) ∧
      PreservesFiniteColimits
        (CatPullback.sndFunctor (diagFun (SVect K)) (diagFun (SVect K))) := by
  let G := diagFun (SVect K)
  let fstK := CatPullback.fstFunctor G G
  let sndK := CatPullback.sndFunctor G G
  have : fstK.Additive := { map_add := rfl }
  have : sndK.Additive := { map_add := rfl }
  have hex : ∀ {X Y : PB K} (f : X ⟶ Y) (y : Fin Y.fst.dim → K),
      (cokernel.π f.fst) y = 0 → ∃ x, f.fst x = y := fun {X Y} f y hy => by
    obtain ⟨s, t, _, ht⟩ := sv_split_cokernel f.fst (cokernel.π f.fst)
      (cokernel.condition f.fst) (cokernelIsCokernel f.fst)
    refine ⟨t y, ?_⟩
    have hty := congrArg (fun m : Y.fst ⟶ Y.fst => m y) ht
    have h1 : (t ≫ f.fst) y = f.fst (t y) := rfl
    have h2 : (𝟙 Y.fst - cokernel.π f.fst ≫ s) y = y - s ((cokernel.π f.fst) y) := rfl
    rw [h1, h2, hy, map_zero, sub_zero] at hty; exact hty
  have : ∀ {X Y : PB K} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) fstK := fun {X Y} f => by
    let Q : PB K := ⟨cokernel f.fst, cokernel f.snd, (pbCokernelIso f).1⟩
    let π : Y ⟶ Q := ⟨cokernel.π f.fst, cokernel.π f.snd, (pbCokernelIso f).2⟩
    have hw : f ≫ π = 0 := pbHom_ext (cokernel.condition f.fst) (cokernel.condition f.snd)
    have hwf : fstK.map f ≫ fstK.map π = 0 := cokernel.condition f.fst
    exact preservesColimitOfCokernel (hw := hwf) fstK hw
      (pbCokernelOfFst f π hw ((sv_epi_iff_surj (cokernel.π f.fst)).mp inferInstance) (hex f))
      (cokernelIsCokernel f.fst)
  have : ∀ {X Y : PB K} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) sndK := fun {X Y} f => by
    let Q : PB K := ⟨cokernel f.fst, cokernel f.snd, (pbCokernelIso f).1⟩
    let π : Y ⟶ Q := ⟨cokernel.π f.fst, cokernel.π f.snd, (pbCokernelIso f).2⟩
    have hw : f ≫ π = 0 := pbHom_ext (cokernel.condition f.fst) (cokernel.condition f.snd)
    have hws : sndK.map f ≫ sndK.map π = 0 := cokernel.condition f.snd
    exact preservesColimitOfCokernel (hw := hws) sndK hw
      (pbCokernelOfFst f π hw ((sv_epi_iff_surj (cokernel.π f.fst)).mp inferInstance) (hex f))
      (cokernelIsCokernel f.snd)
  exact ⟨Functor.preservesFiniteColimits_of_preservesCokernels fstK,
         Functor.preservesFiniteColimits_of_preservesCokernels sndK⟩

private lemma not_main_of_field (k : Type u) [Field k] : ¬ (∀ (k : Type u) [Field k]
    (B A₀ A₁ A₂ : Type u)
    [SmallCategory B] [Abelian B] [Linear k B]
    [SmallCategory A₀] [Abelian A₀] [Linear k A₀]
    [SmallCategory A₁] [Abelian A₁] [Linear k A₁]
    [SmallCategory A₂] [Abelian A₂] [Linear k A₂]
    (F₁ : A₁ ⥤ A₀) [F₁.Additive] [F₁.Linear k]
      [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    (F₂ : A₂ ⥤ A₀) [F₂.Additive] [F₂.Linear k]
      [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
    [HasFiniteColimits (CatPullback F₁ F₂)]
    (TP T₀ T₁ T₂ : Type u)
    [SmallCategory TP] [Preadditive TP] [Linear k TP] [HasFiniteColimits TP]
    [SmallCategory T₀] [Preadditive T₀] [Linear k T₀] [HasFiniteColimits T₀]
    [SmallCategory T₁] [Preadditive T₁] [Linear k T₁] [HasFiniteColimits T₁]
    [SmallCategory T₂] [Preadditive T₂] [Linear k T₂] [HasFiniteColimits T₂]
    (HP : CatPullback F₁ F₂ × B ⥤ TP)
    (H₀ : A₀ × B ⥤ T₀) (H₁ : A₁ × B ⥤ T₁) (H₂ : A₂ × B ⥤ T₂),
    IsRexTensorProduct k HP →
    IsRexTensorProduct k H₀ →
    IsRexTensorProduct k H₁ →
    IsRexTensorProduct k H₂ →
    ∀ (G₁ : T₁ ⥤ T₀) [G₁.Additive] [G₁.Linear k] [PreservesFiniteColimits G₁]
      (e₁ : F₁.prod (𝟭 B) ⋙ H₀ ≅ H₁ ⋙ G₁)
      (G₂ : T₂ ⥤ T₀) [G₂.Additive] [G₂.Linear k] [PreservesFiniteColimits G₂]
      (e₂ : F₂.prod (𝟭 B) ⋙ H₀ ≅ H₂ ⋙ G₂)
      (P₁ : TP ⥤ T₁) [P₁.Additive] [P₁.Linear k] [PreservesFiniteColimits P₁]
      (d₁ : (CatPullback.fstFunctor F₁ F₂).prod (𝟭 B) ⋙ H₁ ≅ HP ⋙ P₁)
      (P₂ : TP ⥤ T₂) [P₂.Additive] [P₂.Linear k] [PreservesFiniteColimits P₂]
      (d₂ : (CatPullback.sndFunctor F₁ F₂).prod (𝟭 B) ⋙ H₂ ≅ HP ⋙ P₂)
      (α : P₁ ⋙ G₁ ≅ P₂ ⋙ G₂),
      (∀ (X : CatPullback F₁ F₂) (b : B),
        G₁.map (d₁.hom.app (X, b)) ≫ α.hom.app (HP.obj (X, b)) =
          e₁.inv.app (X.fst, b) ≫
            H₀.map ((X.iso.hom, 𝟙 b) : (F₁.obj X.fst, b) ⟶ (F₂.obj X.snd, b)) ≫
            e₂.hom.app (X.snd, b) ≫ G₂.map (d₂.hom.app (X, b))) →
      (CatPullback.lift P₁ P₂ α).IsEquivalence) := by
  intro hAll
  let F := diagFun (SVect k)
  let G := diagFun (SVect (RatFunc k))
  let fstK := CatPullback.fstFunctor G G
  let sndK := CatPullback.sndFunctor G G
  have : fstK.Additive := { map_add := rfl }
  have : sndK.Additive := { map_add := rfl }
  have : fstK.Linear k := { map_smul := fun _ _ => rfl }
  have : sndK.Linear k := { map_smul := fun _ _ => rfl }
  have : PreservesFiniteColimits fstK := (pb_fst_snd_presColim (RatFunc k)).1
  have : PreservesFiniteColimits sndK := (pb_fst_snd_presColim (RatFunc k)).2
  let P₁ : AlgPB k (RatFunc k) ⥤ SVect (RatFunc k) := algIncl k (RatFunc k) ⋙ fstK
  let P₂ : AlgPB k (RatFunc k) ⥤ SVect (RatFunc k) := algIncl k (RatFunc k) ⋙ sndK
  have : P₁.Additive := { map_add := rfl }
  have : P₂.Additive := { map_add := rfl }
  have : P₁.Linear k := { map_smul := fun _ _ => rfl }
  have : P₂.Linear k := { map_smul := fun _ _ => rfl }
  have : PreservesFiniteColimits P₁ := comp_preservesFiniteColimits (algIncl k (RatFunc k)) fstK
  have : PreservesFiniteColimits P₂ := comp_preservesFiniteColimits (algIncl k (RatFunc k)) sndK
  let α : P₁ ⋙ G ≅ P₂ ⋙ G := NatIso.ofComponents (fun Z => Z.obj.iso) (fun f => f.hom.w)
  have hEq : (CatPullback.lift P₁ P₂ α).IsEquivalence :=
    hAll k (SVect (RatFunc k)) (SVect k × SVect k) (SVect k) (SVect k) F F
      (AlgPB k (RatFunc k)) (SVect (RatFunc k) × SVect (RatFunc k))
      (SVect (RatFunc k)) (SVect (RatFunc k))
      (pbTensor k (RatFunc k)) (svProdTensor k (RatFunc k))
      (svTensor k (RatFunc k)) (svTensor k (RatFunc k))
      (isRexTensor_pbTensor k (RatFunc k)) (isRexTensor_svProdTensor k (RatFunc k))
      (isRexTensor_svTensor k (RatFunc k)) (isRexTensor_svTensor k (RatFunc k))
      G (Iso.refl _) G (Iso.refl _)
      P₁ (Iso.refl _) P₂ (Iso.refl _) α
      (fun X b => by
        let h1 : (svTensor k (RatFunc k)).obj (X.fst, b) ⟶
            (svTensor k (RatFunc k)).obj (X.snd, b) :=
          (svTensor k (RatFunc k)).map ((X.iso.hom.1, 𝟙 b) : (X.fst, b) ⟶ (X.snd, b))
        let h2 : (svTensor k (RatFunc k)).obj (X.fst, b) ⟶
            (svTensor k (RatFunc k)).obj (X.snd, b) :=
          (svTensor k (RatFunc k)).map ((X.iso.hom.2, 𝟙 b) : (X.fst, b) ⟶ (X.snd, b))
        refine prodHom_ext ?_ ?_
        · show 𝟙 _ ≫ h1 = 𝟙 _ ≫ h1 ≫ 𝟙 _ ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
        · show 𝟙 _ ≫ h2 = 𝟙 _ ≫ h2 ≫ 𝟙 _ ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp])
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  let Zstar : PB (RatFunc k) :=
    { fst := sv (RatFunc k) 1
      snd := sv (RatFunc k) 1
      iso :=
        { hom := (𝟙 (sv (RatFunc k) 1), kSc (RatFunc k) RatFunc.X)
          inv := (𝟙 (sv (RatFunc k) 1), kSc (RatFunc k) (RatFunc.X)⁻¹)
          hom_inv_id := prodHom_ext (Category.id_comp _)
            (show kSc (RatFunc k) RatFunc.X ≫ kSc (RatFunc k) (RatFunc.X)⁻¹ = 𝟙 _ by
              rw [← kSc_mul, mul_inv_cancel₀ hX0, kSc_one])
          inv_hom_id := prodHom_ext (Category.id_comp _)
            (show kSc (RatFunc k) (RatFunc.X)⁻¹ ≫ kSc (RatFunc k) RatFunc.X = 𝟙 _ by
              rw [← kSc_mul, inv_mul_cancel₀ hX0, kSc_one]) } }
  have : (CatPullback.lift P₁ P₂ α).EssSurj := hEq.essSurj
  let W : AlgPB k (RatFunc k) := (CatPullback.lift P₁ P₂ α).objPreimage Zstar
  let φ0 : (CatPullback.lift P₁ P₂ α).obj W ≅ Zstar :=
    (CatPullback.lift P₁ P₂ α).objObjPreimageIso Zstar
  let fφ : W.obj ⟶ Zstar := ⟨φ0.hom.fst, φ0.hom.snd, φ0.hom.w⟩
  have hZalg : IsAlgPB k (RatFunc k) Zstar := by
    have : Epi fφ.fst :=
      ⟨fun g1 g2 e => by
        have hi : (φ0.inv.fst : Zstar.fst ⟶ W.obj.fst) ≫ fφ.fst = 𝟙 Zstar.fst :=
          congrArg CatPullbackHom.fst φ0.inv_hom_id
        calc g1 = (φ0.inv.fst ≫ fφ.fst) ≫ g1 := by rw [hi, Category.id_comp]
          _ = φ0.inv.fst ≫ (fφ.fst ≫ g1) := Category.assoc _ _ _
          _ = φ0.inv.fst ≫ (fφ.fst ≫ g2) := congrArg _ e
          _ = g2 := by rw [← Category.assoc, hi, Category.id_comp]⟩
    exact isAlgPB_of_epi fφ this W.property
  obtain ⟨p, hp0, hpZ⟩ := hZalg
  have hpow : ∀ n : ℕ, ((pbEnd Zstar) ^ n) (fun _ => 1) 0 =
      (RatFunc.X : RatFunc k) ^ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      have hfn : ((pbEnd Zstar) ^ n) (fun _ => 1) =
          fun _ => (RatFunc.X : RatFunc k) ^ n := funext fun t => by fin_cases t; exact ih
      rw [hfn]
      change (kSc (RatFunc k) RatFunc.X ≫ 𝟙 (sv (RatFunc k) 1)) (fun _ => RatFunc.X ^ n) 0 = _
      simp [kSc]
  have hev : Polynomial.aeval (RatFunc.X : RatFunc k) p = 0 := by
    have h0 : (Polynomial.aeval (pbEnd Zstar) p) (fun _ => 1) 0 = 0 := by
      rw [hpZ]; rfl
    rw [← h0]; clear h0 hpZ hp0
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        ← Algebra.smul_def a ((pbEnd Zstar) ^ n), LinearMap.smul_apply, Pi.smul_apply,
        Algebra.smul_def, hpow n]
  have hmap : algebraMap (Polynomial k) (RatFunc k) p = 0 := by
    rw [← hev]; clear hev hpZ hp0
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        RatFunc.algebraMap_X, RatFunc.algebraMap_C]; rfl
  exact hp0 (IsFractionRing.injective (Polynomial k) (RatFunc k)
    (hmap.trans (map_zero (algebraMap (Polynomial k) (RatFunc k))).symm))

theorem not_main : ¬ (∀ (k : Type u) [Field k]
    (B A₀ A₁ A₂ : Type u)
    [SmallCategory B] [Abelian B] [Linear k B]
    [SmallCategory A₀] [Abelian A₀] [Linear k A₀]
    [SmallCategory A₁] [Abelian A₁] [Linear k A₁]
    [SmallCategory A₂] [Abelian A₂] [Linear k A₂]
    (F₁ : A₁ ⥤ A₀) [F₁.Additive] [F₁.Linear k]
      [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    (F₂ : A₂ ⥤ A₀) [F₂.Additive] [F₂.Linear k]
      [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
    [HasFiniteColimits (CatPullback F₁ F₂)]
    (TP T₀ T₁ T₂ : Type u)
    [SmallCategory TP] [Preadditive TP] [Linear k TP] [HasFiniteColimits TP]
    [SmallCategory T₀] [Preadditive T₀] [Linear k T₀] [HasFiniteColimits T₀]
    [SmallCategory T₁] [Preadditive T₁] [Linear k T₁] [HasFiniteColimits T₁]
    [SmallCategory T₂] [Preadditive T₂] [Linear k T₂] [HasFiniteColimits T₂]
    (HP : CatPullback F₁ F₂ × B ⥤ TP)
    (H₀ : A₀ × B ⥤ T₀) (H₁ : A₁ × B ⥤ T₁) (H₂ : A₂ × B ⥤ T₂),
    IsRexTensorProduct k HP →
    IsRexTensorProduct k H₀ →
    IsRexTensorProduct k H₁ →
    IsRexTensorProduct k H₂ →
    ∀ (G₁ : T₁ ⥤ T₀) [G₁.Additive] [G₁.Linear k] [PreservesFiniteColimits G₁]
      (e₁ : F₁.prod (𝟭 B) ⋙ H₀ ≅ H₁ ⋙ G₁)
      (G₂ : T₂ ⥤ T₀) [G₂.Additive] [G₂.Linear k] [PreservesFiniteColimits G₂]
      (e₂ : F₂.prod (𝟭 B) ⋙ H₀ ≅ H₂ ⋙ G₂)
      (P₁ : TP ⥤ T₁) [P₁.Additive] [P₁.Linear k] [PreservesFiniteColimits P₁]
      (d₁ : (CatPullback.fstFunctor F₁ F₂).prod (𝟭 B) ⋙ H₁ ≅ HP ⋙ P₁)
      (P₂ : TP ⥤ T₂) [P₂.Additive] [P₂.Linear k] [PreservesFiniteColimits P₂]
      (d₂ : (CatPullback.sndFunctor F₁ F₂).prod (𝟭 B) ⋙ H₂ ≅ HP ⋙ P₂)
      (α : P₁ ⋙ G₁ ≅ P₂ ⋙ G₂),
      (∀ (X : CatPullback F₁ F₂) (b : B),
        G₁.map (d₁.hom.app (X, b)) ≫ α.hom.app (HP.obj (X, b)) =
          e₁.inv.app (X.fst, b) ≫
            H₀.map ((X.iso.hom, 𝟙 b) : (F₁.obj X.fst, b) ⟶ (F₂.obj X.snd, b)) ≫
            e₂.hom.app (X.snd, b) ≫ G₂.map (d₂.hom.app (X, b))) →
      (CatPullback.lift P₁ P₂ α).IsEquivalence) :=
  @not_main_of_field (ULift.{u} ℚ) ULift.field

end Mo173619Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173619.main) :=
  Mo173619Proof.not_main
