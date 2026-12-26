import OMAStatements.S_mo_232743

/-!
# Disproof of MO 232743

We construct a finite-type smooth groupoid `R ⇉ U` over `Spec ℂ` whose quotient stack `[U/R]`
contains `Spec ℂ` as an open dense substack, yet whose mapping stack `Hom^0(ℙ¹, [U/R])` is not
representable by a scheme because a `ℂ`-point of `Hom^0(ℙ¹, [U/R])` admits two distinct
2-automorphisms.

Specifically, take `U = 𝔸¹_ℂ`, let `𝒢` be the affine line with doubled origin glued from two
copies of `𝔸¹_ℂ` along `𝔾_m`, and set `R = 𝔾_m ×_{Spec ℂ} 𝒢` with `s(λ, g) = π(g)`,
`t(λ, g) = λ · π(g)`, and groupoid multiplication multiplying `𝔾_m`-coordinates and toggling
the sheet at the origin via Boolean `xor`. Over `U₀ = 𝔾_m ⊂ 𝔸¹_ℂ`, the stabilizer is trivial
and `(s₀, t₀) : R₀ ≅ U₀ ×_{Spec ℂ} U₀`. On `ℙ¹_ℂ = D₊(X₀) ∪ D₊(X₁)`, the cocycle `u₀ = X₁/X₀`,
`u₁ = 1` with transition `λ₀₁ = (X₁/X₀)⁻¹` lands generically in `U₀`, and carries a nontrivial
2-automorphism toggling the sheet at `(1 : 0) ∈ D₊(X₀)` while acting as the identity on `D₊(X₁)`.
-/

namespace MO232743Proof

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_232743

/-! ## Part 1: Abstract Quotient-Stack Automorphism Obstruction -/

lemma cocycle_diag {B X : Scheme.{0}} {G : SmoothGroupoid B} {pX : X ⟶ B}
    (c : Cocycle G pX) {Z : Scheme.{0}} (w : Z ⟶ c.W) :
    pullback.lift w w rfl ≫ c.r = w ≫ c.u ≫ G.e := by
  let d : Z ⟶ G.R := pullback.lift w w rfl ≫ c.r
  have hds : d ≫ G.s = w ≫ c.u := by
    dsimp only [d]; rw [Category.assoc, c.r_s, pullback.lift_fst_assoc]
  have hdt : d ≫ G.t = w ≫ c.u := by
    dsimp only [d]; rw [Category.assoc, c.r_t, pullback.lift_snd_assoc]
  have hdd : d ≫ G.s = d ≫ G.t := hds.trans hdt.symm
  have hsq : pullback.lift d d hdd ≫ G.comp = d := c.r_cocycle w w w rfl rfl rfl hdd
  have hinv_s : (d ≫ G.inv) ≫ G.s = d ≫ G.t := by rw [Category.assoc, G.inv_s]
  have hL : (pullback.lift (d ≫ G.inv) d hinv_s ≫ G.comp) ≫ G.s = d ≫ G.t := by
    rw [Category.assoc, G.comp_s, pullback.lift_snd_assoc, hdd]
  have hR : (d ≫ G.inv) ≫ G.s = (pullback.lift d d hdd ≫ G.comp) ≫ G.t := by
    rw [hinv_s, hsq]
  have hassoc := G.comp_assoc (d ≫ G.inv) d d hinv_s hdd hL hR
  have h1 : pullback.lift (d ≫ G.inv) d hinv_s ≫ G.comp = d ≫ G.s ≫ G.e := G.inv_comp d hinv_s
  have hLHS : pullback.lift (pullback.lift (d ≫ G.inv) d hinv_s ≫ G.comp) d hL ≫ G.comp = d := by
    have hte : (d ≫ G.t ≫ G.e) ≫ G.s = d ≫ G.t := by
      simp only [Category.assoc, G.e_s, Category.comp_id]
    have hEq : pullback.lift (pullback.lift (d ≫ G.inv) d hinv_s ≫ G.comp) d hL =
        pullback.lift (d ≫ G.t ≫ G.e) d hte := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, h1, ← Category.assoc, hdd, Category.assoc]
      · rw [pullback.lift_snd, pullback.lift_snd]
    rw [hEq]
    exact G.id_comp d hte
  have hRHS : pullback.lift (d ≫ G.inv) (pullback.lift d d hdd ≫ G.comp) hR ≫ G.comp =
      d ≫ G.s ≫ G.e := by
    have hEq : pullback.lift (d ≫ G.inv) (pullback.lift d d hdd ≫ G.comp) hR =
        pullback.lift (d ≫ G.inv) d hinv_s := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst]
      · rw [pullback.lift_snd, pullback.lift_snd, hsq]
    rw [hEq]
    exact h1
  calc
    d = pullback.lift (pullback.lift (d ≫ G.inv) d hinv_s ≫ G.comp) d hL ≫ G.comp := hLHS.symm
    _ = pullback.lift (d ≫ G.inv) (pullback.lift d d hdd ≫ G.comp) hR ≫ G.comp := hassoc
    _ = d ≫ G.s ≫ G.e := hRHS
    _ = w ≫ c.u ≫ G.e := by rw [← Category.assoc, hds, Category.assoc]

lemma cocycleHom_eq_of_pullback {B X : Scheme.{0}} {G : SmoothGroupoid B} {pX : X ⟶ B}
    {c : Cocycle G pX} (f : CocycleHom c c) :
    pullback.fst f.q f.q ≫ f.h = pullback.snd f.q f.q ≫ f.h := by
  let a := pullback.fst f.q f.q
  let b := pullback.snd f.q f.q
  have hq : a ≫ f.q = b ≫ f.q := pullback.condition
  have h1 : a ≫ f.q ≫ pullback.fst c.p c.p = b ≫ f.q ≫ pullback.fst c.p c.p := by
    rw [← Category.assoc, hq, Category.assoc]
  have h2 : a ≫ f.q ≫ pullback.snd c.p c.p = b ≫ f.q ≫ pullback.snd c.p c.p := by
    rw [← Category.assoc, hq, Category.assoc]
  have hab₁ : (a ≫ f.q ≫ pullback.fst c.p c.p) ≫ c.p = (b ≫ f.q ≫ pullback.fst c.p c.p) ≫ c.p :=
    congrArg (· ≫ c.p) h1
  have hab₂ : (a ≫ f.q ≫ pullback.snd c.p c.p) ≫ c.p = (b ≫ f.q ≫ pullback.snd c.p c.p) ≫ c.p :=
    congrArg (· ≫ c.p) h2
  have hcL : (pullback.lift (a ≫ f.q ≫ pullback.snd c.p c.p)
      (b ≫ f.q ≫ pullback.snd c.p c.p) hab₂ ≫ c.r) ≫ G.s = (a ≫ f.h) ≫ G.t := by
    simp only [Category.assoc, c.r_s, pullback.lift_fst_assoc, f.h_t]
  have hcR : (b ≫ f.h) ≫ G.s = (pullback.lift (a ≫ f.q ≫ pullback.fst c.p c.p)
      (b ≫ f.q ≫ pullback.fst c.p c.p) hab₁ ≫ c.r) ≫ G.t := by
    simp only [Category.assoc, f.h_s, c.r_t, pullback.lift_snd_assoc]
  have hcomp := f.h_compat a b hab₁ hab₂ hcL hcR
  have hr2 : pullback.lift (a ≫ f.q ≫ pullback.snd c.p c.p)
      (b ≫ f.q ≫ pullback.snd c.p c.p) hab₂ ≫ c.r = (a ≫ f.h) ≫ G.t ≫ G.e := by
    have hEq : pullback.lift (a ≫ f.q ≫ pullback.snd c.p c.p)
        (b ≫ f.q ≫ pullback.snd c.p c.p) hab₂ =
        pullback.lift (a ≫ f.q ≫ pullback.snd c.p c.p)
          (a ≫ f.q ≫ pullback.snd c.p c.p) rfl := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst]
      · rw [pullback.lift_snd, pullback.lift_snd, h2]
    rw [hEq, cocycle_diag]
    have hft : (a ≫ f.h) ≫ G.t = a ≫ f.q ≫ pullback.snd c.p c.p ≫ c.u := by
      rw [Category.assoc, f.h_t]
    rw [← Category.assoc (a ≫ f.h), hft]
    simp only [Category.assoc]
  have hr1 : pullback.lift (a ≫ f.q ≫ pullback.fst c.p c.p)
      (b ≫ f.q ≫ pullback.fst c.p c.p) hab₁ ≫ c.r = (b ≫ f.h) ≫ G.s ≫ G.e := by
    have hEq : pullback.lift (a ≫ f.q ≫ pullback.fst c.p c.p)
        (b ≫ f.q ≫ pullback.fst c.p c.p) hab₁ =
        pullback.lift (b ≫ f.q ≫ pullback.fst c.p c.p)
          (b ≫ f.q ≫ pullback.fst c.p c.p) rfl := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, h1]
      · rw [pullback.lift_snd, pullback.lift_snd]
    rw [hEq, cocycle_diag]
    have hfs : (b ≫ f.h) ≫ G.s = b ≫ f.q ≫ pullback.fst c.p c.p ≫ c.u := by
      rw [Category.assoc, f.h_s]
    rw [← Category.assoc (b ≫ f.h), hfs]
    simp only [Category.assoc]
  have hLHS : pullback.lift
      (pullback.lift (a ≫ f.q ≫ pullback.snd c.p c.p)
        (b ≫ f.q ≫ pullback.snd c.p c.p) hab₂ ≫ c.r)
      (a ≫ f.h) hcL ≫ G.comp = a ≫ f.h := by
    have hte : ((a ≫ f.h) ≫ G.t ≫ G.e) ≫ G.s = (a ≫ f.h) ≫ G.t := by
      simp only [Category.assoc, G.e_s, Category.comp_id]
    have hEq : pullback.lift
        (pullback.lift (a ≫ f.q ≫ pullback.snd c.p c.p)
          (b ≫ f.q ≫ pullback.snd c.p c.p) hab₂ ≫ c.r)
        (a ≫ f.h) hcL =
        pullback.lift ((a ≫ f.h) ≫ G.t ≫ G.e) (a ≫ f.h) hte := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, hr2]
      · rw [pullback.lift_snd, pullback.lift_snd]
    rw [hEq]
    exact G.id_comp (a ≫ f.h) hte
  have hRHS : pullback.lift (b ≫ f.h)
      (pullback.lift (a ≫ f.q ≫ pullback.fst c.p c.p)
        (b ≫ f.q ≫ pullback.fst c.p c.p) hab₁ ≫ c.r) hcR ≫ G.comp = b ≫ f.h := by
    have hse : (b ≫ f.h) ≫ G.s = ((b ≫ f.h) ≫ G.s ≫ G.e) ≫ G.t := by
      simp only [Category.assoc, G.e_t, Category.comp_id]
    have hEq : pullback.lift (b ≫ f.h)
        (pullback.lift (a ≫ f.q ≫ pullback.fst c.p c.p)
          (b ≫ f.q ≫ pullback.fst c.p c.p) hab₁ ≫ c.r) hcR =
        pullback.lift (b ≫ f.h) ((b ≫ f.h) ≫ G.s ≫ G.e) hse := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst]
      · rw [pullback.lift_snd, pullback.lift_snd, hr1]
    rw [hEq]
    exact G.comp_id (b ≫ f.h) hse
  exact hLHS.symm.trans (hcomp.trans hRHS)

lemma not_isRepresentable_of_distinct_aut {G : SmoothGroupoid Base} {P : HasOpenDensePoint G}
    (c : Hom0Obj G P (𝟙 Base))
    (y₀ : ↥(pullback c.cocycle.p c.cocycle.p))
    (f₁ f₂ : CocycleHom c.cocycle c.cocycle)
    (z₁ : f₁.W') (z₂ : f₂.W')
    (hz₁ : f₁.q.base z₁ = y₀) (hz₂ : f₂.q.base z₂ = y₀)
    (hdiff : f₁.h.base z₁ ≠ f₂.h.base z₂) :
    ¬ IsRepresentableByScheme G P := by
  intro ⟨M, pM, hM⟩
  obtain ⟨Φ, _, _, hsub⟩ := hM Base (𝟙 Base)
  have hss : Subsingleton (Quot (@CocycleHomRel _ _ _ _ c.cocycle c.cocycle)) := hsub c c
  let evalAt : CocycleHom c.cocycle c.cocycle → G.R := fun f =>
    f.h.base (f.q_surj.surj y₀).choose
  have heval_eq : ∀ (f : CocycleHom c.cocycle c.cocycle) (z : f.W'),
      f.q.base z = y₀ → f.h.base z = evalAt f := by
    intro f z hz
    let z' := (f.q_surj.surj y₀).choose
    have hz' : f.q.base z' = y₀ := (f.q_surj.surj y₀).choose_spec
    obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback z z' (hz.trans hz'.symm)
    have hEq := cocycleHom_eq_of_pullback f
    have hpt : (pullback.fst f.q f.q ≫ f.h).base w = (pullback.snd f.q f.q ≫ f.h).base w :=
      congrArg (fun m => m.base w) hEq
    simpa [Scheme.Hom.comp_apply, hw1, hw2, evalAt] using hpt
  have hrel : ∀ g₁ g₂ : CocycleHom c.cocycle c.cocycle,
      CocycleHomRel g₁ g₂ → evalAt g₁ = evalAt g₂ := by
    intro g₁ g₂ ⟨W'', w, hw_surj, hw_eq⟩
    have : Surjective g₁.q := g₁.q_surj
    have : Surjective g₂.q := g₂.q_surj
    have : Surjective w := hw_surj
    have hcomp_surj : Surjective (w ≫ pullback.fst g₁.q g₂.q ≫ g₁.q) := inferInstance
    obtain ⟨z, hz⟩ := hcomp_surj.surj y₀
    have hz1 : g₁.q.base ((w ≫ pullback.fst g₁.q g₂.q).base z) = y₀ := by
      simpa [Scheme.Hom.comp_apply, Category.assoc] using hz
    have hz2 : g₂.q.base ((w ≫ pullback.snd g₁.q g₂.q).base z) = y₀ := by
      have hcomm : w ≫ pullback.snd g₁.q g₂.q ≫ g₂.q = w ≫ pullback.fst g₁.q g₂.q ≫ g₁.q :=
        congrArg (w ≫ ·) (pullback.condition (f := g₁.q) (g := g₂.q)).symm
      have hpt := congrArg (fun m => m.base z) hcomm
      simpa [Scheme.Hom.comp_apply, Category.assoc] using hpt.trans hz
    have h1 := heval_eq g₁ _ hz1
    have h2 := heval_eq g₂ _ hz2
    have h3 : g₁.h.base ((w ≫ pullback.fst g₁.q g₂.q).base z) =
        g₂.h.base ((w ≫ pullback.snd g₁.q g₂.q).base z) := by
      simpa [Scheme.Hom.comp_apply, Category.assoc] using congrArg (fun m => m.base z) hw_eq
    exact h1.symm.trans (h3.trans h2)
  have hqeq : Quot.mk (@CocycleHomRel _ _ _ _ c.cocycle c.cocycle) f₁ =
      Quot.mk (@CocycleHomRel _ _ _ _ c.cocycle c.cocycle) f₂ := Subsingleton.elim _ _
  have hev : evalAt f₁ = evalAt f₂ := congrArg (Quot.lift evalAt hrel) hqeq
  exact hdiff ((heval_eq f₁ z₁ hz₁).trans (hev.trans (heval_eq f₂ z₂ hz₂).symm))

/-! ## Part 2: Affine Line `A1`, `Gm`, Coordinate API, and Doubled Origin `DoubleOrigin` -/

noncomputable abbrev R_A1 : CommRingCat.{0} := CommRingCat.of (Polynomial ℂ)
noncomputable abbrev R_Gm : CommRingCat.{0} :=
  CommRingCat.of (Localization.Away (Polynomial.X : Polynomial ℂ))

noncomputable abbrev A1 : Scheme.{0} := Spec R_A1
noncomputable abbrev Gm : Scheme.{0} := Spec R_Gm

noncomputable def pA1 : A1 ⟶ Base :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

noncomputable def jGm : Gm ⟶ A1 :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (Polynomial ℂ) (Localization.Away (Polynomial.X : Polynomial ℂ))))

noncomputable def pGm : Gm ⟶ Base :=
  jGm ≫ pA1

instance instIsOpenImmersion_jGm : IsOpenImmersion jGm := by
  show IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap R_A1 (Localization.Away (Polynomial.X : R_A1)))))
  exact AlgebraicGeometry.Scheme.isOpenImmersion_SpecMap_localizationAway (R := R_A1) Polynomial.X

instance instSmooth_pA1 : Smooth pA1 := by
  dsimp [pA1]
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  rw [RingHom.smooth_def]
  refine ⟨?_, ?_⟩
  · change RingHom.FormallySmooth (algebraMap ℂ (Polynomial ℂ))
    rw [RingHom.formallySmooth_algebraMap]
    infer_instance
  · change RingHom.FinitePresentation (algebraMap ℂ (Polynomial ℂ))
    rw [RingHom.finitePresentation_algebraMap]
    infer_instance

instance instSmooth_pGm : Smooth pGm := by dsimp [pGm]; infer_instance
instance instLFT_pA1 : LocallyOfFiniteType pA1 := inferInstance
instance instQC_pA1 : QuasiCompact pA1 := inferInstance
instance instQS_pA1 : QuasiSeparated pA1 := inferInstance
instance instLFT_pGm : LocallyOfFiniteType pGm := inferInstance
instance instQC_pGm : QuasiCompact pGm := inferInstance
instance instQS_pGm : QuasiSeparated pGm := inferInstance

/-- Coordinate API for morphisms into `A1` and `Gm` over `Base`. -/
noncomputable def baseRingHom {X : Scheme.{0}} (pX : X ⟶ Base) : ℂ →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ pX.appTop).hom

noncomputable def coordA1 {X : Scheme.{0}} (f : X ⟶ A1) : Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso R_A1).inv ≫ f.appTop).hom Polynomial.X

lemma comp_appTop_eq {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).appTop = g.appTop ≫ f.appTop :=
  Scheme.Hom.comp_appTop f g

lemma coordA1_comp {X Y : Scheme.{0}} (h : X ⟶ Y) (f : Y ⟶ A1) :
    coordA1 (h ≫ f) = h.appTop.hom (coordA1 f) := by
  unfold coordA1
  rw [comp_appTop_eq, ← Category.assoc]
  rfl

lemma baseRingHom_comp {X Y : Scheme.{0}} (h : X ⟶ Y) (pY : Y ⟶ Base) (c : ℂ) :
    baseRingHom (h ≫ pY) c = h.appTop.hom (baseRingHom pY c) := by
  unfold baseRingHom
  rw [comp_appTop_eq, ← Category.assoc]
  rfl

lemma appTop_SpecMap_inv {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop = φ ≫ (Scheme.ΓSpecIso S).inv :=
  (Scheme.ΓSpecIso_inv_naturality φ).symm

lemma hom_ext_A1 {X : Scheme.{0}} {f₁ f₂ : X ⟶ A1}
    (hover : f₁ ≫ pA1 = f₂ ≫ pA1) (hcoord : coordA1 f₁ = coordA1 f₂) :
    f₁ = f₂ := by
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso R_A1).inv ≫ f₁.appTop = (Scheme.ΓSpecIso R_A1).inv ≫ f₂.appTop
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · ext c
    have h1 := congrArg (fun m : X ⟶ Base => baseRingHom m c) hover
    have h2 : ∀ f : X ⟶ A1,
        baseRingHom (f ≫ pA1) c =
          ((Scheme.ΓSpecIso R_A1).inv ≫ f.appTop).hom (Polynomial.C c) := by
      intro f
      unfold baseRingHom pA1
      rw [comp_appTop_eq, ← Category.assoc, appTop_SpecMap_inv, Category.assoc]
      rfl
    rw [h2 f₁, h2 f₂] at h1
    exact h1
  · exact hcoord

noncomputable def mkA1 {X : Scheme.{0}} (pX : X ⟶ Base) (x : Γ(X, ⊤)) : X ⟶ A1 :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (baseRingHom pX) x))

lemma mkA1_appTop {X : Scheme.{0}} (pX : X ⟶ Base) (x : Γ(X, ⊤)) :
    (Scheme.ΓSpecIso R_A1).inv ≫ (mkA1 pX x).appTop =
      CommRingCat.ofHom (Polynomial.eval₂RingHom (baseRingHom pX) x) := by
  unfold mkA1
  rw [comp_appTop_eq, ← Category.assoc, appTop_SpecMap_inv,
    Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]

@[simp]
lemma coordA1_mkA1 {X : Scheme.{0}} (pX : X ⟶ Base) (x : Γ(X, ⊤)) :
    coordA1 (mkA1 pX x) = x := by
  rw [coordA1, mkA1_appTop]
  simp

@[simp]
lemma mkA1_pA1 {X : Scheme.{0}} (pX : X ⟶ Base) (x : Γ(X, ⊤)) :
    mkA1 pX x ≫ pA1 = pX := by
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (mkA1 pX x ≫ pA1).appTop =
    (Scheme.ΓSpecIso (.of ℂ)).inv ≫ pX.appTop
  unfold pA1
  rw [comp_appTop_eq, ← Category.assoc, appTop_SpecMap_inv, Category.assoc, mkA1_appTop]
  apply CommRingCat.hom_ext
  ext c
  simp [baseRingHom]

lemma eq_mkA1 {X : Scheme.{0}} (f : X ⟶ A1) :
    f = mkA1 (f ≫ pA1) (coordA1 f) := by
  apply hom_ext_A1
  · rw [mkA1_pA1]
  · rw [coordA1_mkA1]

noncomputable def mkGm {X : Scheme.{0}} (pX : X ⟶ Base) (u : Γ(X, ⊤)) (hu : IsUnit u) : X ⟶ Gm :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (IsLocalization.Away.lift (Polynomial.X : Polynomial ℂ)
      (g := Polynomial.eval₂RingHom (baseRingHom pX) u) (by simpa using hu)))

@[simp]
lemma mkGm_jGm {X : Scheme.{0}} (pX : X ⟶ Base) (u : Γ(X, ⊤)) (hu : IsUnit u) :
    mkGm pX u hu ≫ jGm = mkA1 pX u := by
  unfold mkGm mkA1 jGm
  rw [Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact IsLocalization.lift_comp (M := Submonoid.powers (Polynomial.X : Polynomial ℂ)) _

@[simp]
lemma mkGm_pGm {X : Scheme.{0}} (pX : X ⟶ Base) (u : Γ(X, ⊤)) (hu : IsUnit u) :
    mkGm pX u hu ≫ pGm = pX := by
  rw [pGm, ← Category.assoc, mkGm_jGm, mkA1_pA1]

lemma hom_ext_Gm {X : Scheme.{0}} {g₁ g₂ : X ⟶ Gm}
    (hover : g₁ ≫ pGm = g₂ ≫ pGm)
    (hcoord : coordA1 (g₁ ≫ jGm) = coordA1 (g₂ ≫ jGm)) :
    g₁ = g₂ := by
  have : Mono jGm := inferInstance
  apply (cancel_mono jGm).mp
  apply hom_ext_A1
  · simpa [pGm, Category.assoc] using hover
  · exact hcoord

lemma isUnit_coordA1_jGm {X : Scheme.{0}} (g : X ⟶ Gm) :
    IsUnit (coordA1 (g ≫ jGm)) := by
  have h1 : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away (Polynomial.X : Polynomial ℂ))
      Polynomial.X) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Polynomial.X : Polynomial ℂ))
      Polynomial.X
  have h2 := h1.map ((Scheme.ΓSpecIso R_Gm).inv ≫ g.appTop).hom
  convert h2 using 1
  unfold coordA1 jGm
  rw [comp_appTop_eq, ← Category.assoc, appTop_SpecMap_inv, Category.assoc]
  rfl

lemma eq_mkGm_jGm_of_isUnit {X : Scheme.{0}} (f : X ⟶ A1) (hf : IsUnit (coordA1 f)) :
    f = mkGm (f ≫ pA1) (coordA1 f) hf ≫ jGm := by
  rw [mkGm_jGm]
  exact eq_mkA1 f

/-- Gluing data for the affine line with doubled origin `𝒢`. -/
noncomputable abbrev doubleOriginV : Bool × Bool → Scheme.{0}
  | (false, false) => A1
  | (true, true) => A1
  | (false, true) => Gm
  | (true, false) => Gm

noncomputable abbrev doubleOriginF : ∀ i j : Bool, doubleOriginV (i, j) ⟶ A1
  | false, false => 𝟙 A1
  | true, true => 𝟙 A1
  | false, true => jGm
  | true, false => jGm

noncomputable abbrev doubleOriginT : ∀ i j : Bool, doubleOriginV (i, j) ⟶ doubleOriginV (j, i)
  | false, false => 𝟙 A1
  | true, true => 𝟙 A1
  | false, true => 𝟙 Gm
  | true, false => 𝟙 Gm

noncomputable abbrev doubleOriginT' :
    ∀ i j k : Bool,
      pullback (doubleOriginF i j) (doubleOriginF i k) ⟶
        pullback (doubleOriginF j k) (doubleOriginF j i)
  | false, false, false => (pullbackSymmetry (𝟙 A1) (𝟙 A1)).hom
  | true, true, true => (pullbackSymmetry (𝟙 A1) (𝟙 A1)).hom
  | false, false, true => (pullbackSymmetry (𝟙 A1) jGm).hom
  | true, true, false => (pullbackSymmetry (𝟙 A1) jGm).hom
  | false, true, false =>
      pullback.lift (pullback.fst jGm (𝟙 A1)) (pullback.fst jGm (𝟙 A1)) rfl
  | true, false, true =>
      pullback.lift (pullback.fst jGm (𝟙 A1)) (pullback.fst jGm (𝟙 A1)) rfl
  | false, true, true =>
      pullback.lift (pullback.fst jGm jGm ≫ jGm) (pullback.fst jGm jGm) (Category.comp_id _)
  | true, false, false =>
      pullback.lift (pullback.fst jGm jGm ≫ jGm) (pullback.fst jGm jGm) (Category.comp_id _)

noncomputable def doubleOriginGlueData : Scheme.GlueData.{0} where
  J := Bool
  U _ := A1
  V := doubleOriginV
  f := doubleOriginF
  f_mono i j := by cases i <;> cases j <;> infer_instance
  f_id i := by cases i <;> infer_instance
  t := doubleOriginT
  t_id i := by cases i <;> rfl
  t' := doubleOriginT'
  t_fac i j k := by
    cases i <;> cases j <;> cases k
    · exact (pullbackSymmetry_hom_comp_snd (𝟙 A1) (𝟙 A1)).trans (Category.comp_id _).symm
    · exact (pullbackSymmetry_hom_comp_snd (𝟙 A1) jGm).trans (Category.comp_id _).symm
    · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
    · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
    · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
    · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
    · exact (pullbackSymmetry_hom_comp_snd (𝟙 A1) jGm).trans (Category.comp_id _).symm
    · exact (pullbackSymmetry_hom_comp_snd (𝟙 A1) (𝟙 A1)).trans (Category.comp_id _).symm
  cocycle i j k := by
    have h11 : pullback.snd (𝟙 A1) (𝟙 A1) = pullback.fst (𝟙 A1) (𝟙 A1) := by
      simpa using (pullback.condition (f := 𝟙 A1) (g := 𝟙 A1)).symm
    have hjj : pullback.fst jGm jGm = pullback.snd jGm jGm :=
      (cancel_mono jGm).mp pullback.condition
    have h1j : pullback.snd (𝟙 A1) jGm ≫ jGm = pullback.fst (𝟙 A1) jGm := by
      simpa using (pullback.condition (f := 𝟙 A1) (g := jGm)).symm
    have hj1 : pullback.fst jGm (𝟙 A1) ≫ jGm = pullback.snd jGm (𝟙 A1) := by
      simpa using pullback.condition (f := jGm) (g := 𝟙 A1)
    cases i <;> cases j <;> cases k <;> apply pullback.hom_ext
    all_goals simp only [Category.assoc, Category.id_comp,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
      pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc,
      h11, hjj, hj1]
  f_open i j := by cases i <;> cases j <;> infer_instance

noncomputable abbrev DoubleOrigin : Scheme.{0} := doubleOriginGlueData.glued

noncomputable def ιG (i : Bool) : A1 ⟶ DoubleOrigin := doubleOriginGlueData.ι i

instance instIsOpenImmersion_ιG (i : Bool) : IsOpenImmersion (ιG i) :=
  doubleOriginGlueData.ι_isOpenImmersion i

lemma jGm_ιG : jGm ≫ ιG false = jGm ≫ ιG true := by
  have h := doubleOriginGlueData.glue_condition false true
  change (𝟙 Gm ≫ jGm) ≫ ιG true = jGm ≫ ιG false at h
  rw [Category.id_comp] at h
  exact h.symm

lemma ιG_eq_of_isUnit {X : Scheme.{0}} (f : X ⟶ A1) (hf : IsUnit (coordA1 f)) :
    f ≫ ιG false = f ≫ ιG true := by
  rw [eq_mkGm_jGm_of_isUnit f hf, Category.assoc, Category.assoc, jGm_ιG]

noncomputable abbrev G_openCover : DoubleOrigin.OpenCover where
  I₀ := Bool
  X _ := A1
  f := ιG
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨doubleOriginGlueData.ι_jointly_surjective, fun _ => inferInstance⟩

lemma πG_glue (i j : Bool) :
    pullback.fst (ιG i) (ιG j) ≫ 𝟙 A1 = pullback.snd (ιG i) (ιG j) ≫ 𝟙 A1 := by
  rw [Category.comp_id, Category.comp_id]
  let e := (doubleOriginGlueData.vPullbackConeIsLimit i j).conePointUniqueUpToIso
    (pullbackIsPullback (ιG i) (ιG j))
  have h1 : e.hom ≫ pullback.fst (ιG i) (ιG j) = doubleOriginF i j :=
    (doubleOriginGlueData.vPullbackConeIsLimit i j).conePointUniqueUpToIso_hom_comp
      (pullbackIsPullback (ιG i) (ιG j)) WalkingCospan.left
  have h2 : e.hom ≫ pullback.snd (ιG i) (ιG j) = doubleOriginT i j ≫ doubleOriginF j i :=
    (doubleOriginGlueData.vPullbackConeIsLimit i j).conePointUniqueUpToIso_hom_comp
      (pullbackIsPullback (ιG i) (ιG j)) WalkingCospan.right
  have he : Epi (e.hom : _ ⟶ pullback (ιG i) (ιG j)) := inferInstance
  apply (cancel_epi (e.hom : _ ⟶ pullback (ιG i) (ιG j))).mp
  rw [h1, h2]
  cases i <;> cases j <;> rfl

noncomputable def πG : DoubleOrigin ⟶ A1 :=
  G_openCover.glueMorphisms (fun _ : Bool => 𝟙 A1) πG_glue

@[simp]
lemma ιG_πG (i : Bool) : ιG i ≫ πG = 𝟙 A1 :=
  G_openCover.ι_glueMorphisms _ _ i

noncomputable def pG : DoubleOrigin ⟶ Base := πG ≫ pA1

instance instSmooth_πG : Smooth πG := by
  have : ∀ i : G_openCover.I₀, IsAffine (G_openCover.X i) := fun _ => inferInstance
  refine HasRingHomProperty.of_source_openCover (P := @Smooth) G_openCover ?_
  intro i
  show RingHom.Smooth (ιG i ≫ πG).appTop.hom
  rw [ιG_πG i]
  have : IsOpenImmersion (𝟙 A1) := inferInstance
  exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp (inferInstance : Smooth (𝟙 A1))

instance instSmooth_pG : Smooth pG := by dsimp [pG]; infer_instance
instance instLFT_pG : LocallyOfFiniteType pG := inferInstance

instance instCompactSpace_DoubleOrigin : CompactSpace DoubleOrigin := by
  have hcov : (Set.univ : Set DoubleOrigin) =
      Set.range (ιG false).base ∪ Set.range (ιG true).base := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    obtain ⟨b, y, rfl⟩ := doubleOriginGlueData.ι_jointly_surjective x
    cases b
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  rw [← isCompact_univ_iff, hcov]
  exact (isCompact_range (ιG false).continuous).union (isCompact_range (ιG true).continuous)

instance instQS_DoubleOrigin : QuasiSeparatedSpace DoubleOrigin := by
  have hInter : ((ιG false).opensRange : Set DoubleOrigin) ∩
      ((ιG true).opensRange : Set DoubleOrigin) = Set.range (jGm ≫ ιG false).base := by
    ext x
    simp only [Set.mem_inter_iff, Scheme.Hom.coe_opensRange, Set.mem_range, Scheme.Hom.comp_apply]
    constructor
    · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
      obtain ⟨v, hv1, _⟩ := (doubleOriginGlueData.ι_eq_iff false true a b).mp hb.symm
      exact ⟨v, congrArg (ιG false).base hv1⟩
    · rintro ⟨v, rfl⟩
      refine ⟨⟨jGm.base v, rfl⟩, ⟨jGm.base v, ?_⟩⟩
      have := congrArg (fun m => m.base v) jGm_ιG
      simpa [Scheme.Hom.comp_apply] using this.symm
  refine Scheme.quasiSeparatedSpace_of_isOpenCover
    (fun i : Bool => (ιG i).opensRange) ?_ ?_ ?_
  · refine TopologicalSpace.IsOpenCover.mk ?_
    rw [eq_top_iff]
    intro x _
    obtain ⟨b, y, rfl⟩ := doubleOriginGlueData.ι_jointly_surjective x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨b, ⟨y, rfl⟩⟩
  · intro i
    exact isAffineOpen_opensRange (ιG i)
  · intro i j
    cases i <;> cases j
    · simpa using (isAffineOpen_opensRange (ιG false)).isCompact
    · rw [hInter]; exact isCompact_range (jGm ≫ ιG false).continuous
    · rw [Set.inter_comm, hInter]; exact isCompact_range (jGm ≫ ιG false).continuous
    · simpa using (isAffineOpen_opensRange (ιG true)).isCompact

instance instQC_pG : QuasiCompact pG :=
  (quasiCompact_iff_compactSpace pG).mpr inferInstance

instance instQS_pG : QuasiSeparated pG :=
  QuasiSeparated.of_quasiSeparatedSpace pG

noncomputable def originPt : Base ⟶ A1 :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ)))

noncomputable def originA1 : A1 :=
  originPt.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)

lemma originA1_not_mem_jGm : originA1 ∉ Set.range jGm.base := by
  intro ⟨z, hz⟩
  have hmem : originA1 ∈ jGm.opensRange := ⟨z, hz⟩
  have hrange : jGm.opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℂ) :=
    Scheme.Hom.opensRange_localizationAway (R := R_A1) Polynomial.X
  rw [hrange] at hmem
  change (Polynomial.X : Polynomial ℂ) ∉ originA1.asIdeal at hmem
  apply hmem
  change Polynomial.eval (0 : ℂ) Polynomial.X = 0
  simp

lemma ιG_false_ne_true_origin : (ιG false).base originA1 ≠ (ιG true).base originA1 := by
  intro heq
  obtain ⟨v, hv, _⟩ := (doubleOriginGlueData.ι_eq_iff false true originA1 originA1).mp heq
  exact originA1_not_mem_jGm ⟨v, hv⟩

/-! ## Part 3: Smooth Groupoid `G_counter : SmoothGroupoid Base` and `HasOpenDensePoint` -/

noncomputable abbrev R_counter : Scheme.{0} := pullback pGm pG

noncomputable def pR_counter : R_counter ⟶ Base :=
  pullback.fst pGm pG ≫ pGm

noncomputable abbrev R_chart : Scheme.{0} := pullback pGm pA1

noncomputable def pR_chart : R_chart ⟶ Base :=
  pullback.fst pGm pA1 ≫ pGm

lemma ιG_pG (i : Bool) : ιG i ≫ pG = pA1 := by
  rw [pG, ← Category.assoc, ιG_πG, Category.id_comp]

noncomputable def ιR (i : Bool) : R_chart ⟶ R_counter :=
  pullback.lift (pullback.fst pGm pA1) (pullback.snd pGm pA1 ≫ ιG i) (by
    rw [Category.assoc, ιG_pG]
    exact pullback.condition)

lemma ιR_fst (i : Bool) : ιR i ≫ pullback.fst pGm pG = pullback.fst pGm pA1 :=
  pullback.lift_fst _ _ _

lemma ιR_snd (i : Bool) : ιR i ≫ pullback.snd pGm pG = pullback.snd pGm pA1 ≫ ιG i :=
  pullback.lift_snd _ _ _

lemma ιR_eq_of_isUnit {X : Scheme.{0}} (g : X ⟶ Gm) (f : X ⟶ A1)
    (h : g ≫ pGm = f ≫ pA1) (hf : IsUnit (coordA1 f)) :
    pullback.lift g f h ≫ ιR false = pullback.lift g f h ≫ ιR true := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, ιR_fst, ιR_fst]
  · rw [Category.assoc, Category.assoc, ιR_snd, ιR_snd, pullback.lift_snd_assoc,
      pullback.lift_snd_assoc]
    exact ιG_eq_of_isUnit f hf

lemma ιR_eq_of_isUnit' {X : Scheme.{0}} (m : X ⟶ R_chart)
    (hf : IsUnit (coordA1 (m ≫ pullback.snd pGm pA1))) :
    m ≫ ιR false = m ≫ ιR true := by
  have hm : m = pullback.lift (m ≫ pullback.fst pGm pA1) (m ≫ pullback.snd pGm pA1)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc]) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd]
  rw [hm]
  exact ιR_eq_of_isUnit _ _ _ hf

noncomputable def R_openCover_iso (i : Bool) :
    pullback (pullback.snd pGm pG) (ιG i) ≅ R_chart where
  hom := pullback.lift
    (pullback.fst (pullback.snd pGm pG) (ιG i) ≫ pullback.fst pGm pG)
    (pullback.snd (pullback.snd pGm pG) (ιG i))
    (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc, ιG_pG])
  inv := pullback.lift (ιR i) (pullback.snd pGm pA1) (by rw [ιR_snd])
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, ιR_fst,
          pullback.lift_fst, Category.id_comp]
      · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, ιR_snd,
          pullback.lift_snd_assoc, Category.id_comp, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, ιR_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]

instance instIsOpenImmersion_ιR (i : Bool) : IsOpenImmersion (ιR i) := by
  have h : (R_openCover_iso i).inv ≫ pullback.fst (pullback.snd pGm pG) (ιG i) = ιR i :=
    pullback.lift_fst _ _ _
  rw [← h]
  infer_instance

noncomputable abbrev R_openCover : R_counter.OpenCover where
  I₀ := Bool
  X _ := R_chart
  f := ιR
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨b, y, hy⟩ := doubleOriginGlueData.ι_jointly_surjective ((pullback.snd pGm pG).base x)
    obtain ⟨z, hz1, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    refine ⟨b, (R_openCover_iso b).hom.base z, ?_⟩
    have hfac : (R_openCover_iso b).hom ≫ ιR b = pullback.fst (pullback.snd pGm pG) (ιG b) := by
      rw [← Iso.eq_inv_comp]
      exact (pullback.lift_fst _ _ _).symm
    have hpt : (ιR b).base ((R_openCover_iso b).hom.base z) =
        (pullback.fst (pullback.snd pGm pG) (ιG b)).base z :=
      (Scheme.Hom.comp_apply (R_openCover_iso b).hom (ιR b) z).symm.trans
        (congrArg (fun m => m.base z) hfac)
    exact hpt.trans hz1

noncomputable def s_counter : R_counter ⟶ A1 :=
  pullback.snd pGm pG ≫ πG

noncomputable def scaleA1 : R_chart ⟶ A1 :=
  mkA1 pR_chart (coordA1 (pullback.fst pGm pA1 ≫ jGm) * coordA1 (pullback.snd pGm pA1))

noncomputable def t_counter : R_counter ⟶ A1 :=
  mkA1 pR_counter (coordA1 (pullback.fst pGm pG ≫ jGm) * coordA1 s_counter)

lemma s_counter_over : s_counter ≫ pA1 = pR_counter := by
  rw [s_counter, Category.assoc, ← pG, ← pullback.condition, pR_counter]

lemma t_counter_over : t_counter ≫ pA1 = pR_counter :=
  mkA1_pA1 _ _

@[simp]
lemma ιR_s (i : Bool) : ιR i ≫ s_counter = pullback.snd pGm pA1 := by
  rw [s_counter, ← Category.assoc, ιR_snd, Category.assoc, ιG_πG, Category.comp_id]

@[simp]
lemma ιR_t (i : Bool) : ιR i ≫ t_counter = scaleA1 := by
  apply hom_ext_A1
  · rw [Category.assoc, t_counter_over, scaleA1, mkA1_pA1, pR_counter, ← Category.assoc, ιR_fst,
      pR_chart]
  · rw [coordA1_comp, t_counter, coordA1_mkA1, scaleA1, coordA1_mkA1, map_mul,
      ← coordA1_comp, ← coordA1_comp, ← Category.assoc, ιR_fst, ιR_s]

instance instSmooth_s_counter : Smooth s_counter := by dsimp [s_counter]; infer_instance

lemma eq_and_isUnit_of_ιR_eq {Z : Scheme.{0}} {m₁ m₂ : Z ⟶ R_chart} {i j : Bool}
    (h : m₁ ≫ ιR i = m₂ ≫ ιR j) :
    m₁ = m₂ ∧ (i ≠ j → IsUnit (coordA1 (m₁ ≫ pullback.snd pGm pA1))) := by
  have hm : m₁ = m₂ := by
    apply pullback.hom_ext
    · have := congrArg (· ≫ pullback.fst pGm pG) h
      simpa only [Category.assoc, ιR_fst] using this
    · have := congrArg (· ≫ s_counter) h
      simpa only [Category.assoc, ιR_s] using this
  refine ⟨hm, fun hij => ?_⟩
  subst hm
  have hmem : ∀ z : Z, (m₁ ≫ pullback.snd pGm pA1).base z ∈ jGm.opensRange := by
    intro z
    have hG := congrArg (fun f => (f ≫ pullback.snd pGm pG).base z) h
    simp only [Category.assoc, ιR_snd, Scheme.Hom.comp_apply] at hG
    cases i <;> cases j
    · exact absurd rfl hij
    · obtain ⟨v, hv1, _⟩ := (doubleOriginGlueData.ι_eq_iff false true _ _).mp hG
      exact ⟨v, hv1⟩
    · obtain ⟨v, _, hv2⟩ := (doubleOriginGlueData.ι_eq_iff false true _ _).mp hG.symm
      exact ⟨v, hv2⟩
    · exact absurd rfl hij
  let gZ : Z ⟶ Gm := IsOpenImmersion.lift jGm (m₁ ≫ pullback.snd pGm pA1) (by
    rintro _ ⟨z, rfl⟩; exact hmem z)
  have hgZ : gZ ≫ jGm = m₁ ≫ pullback.snd pGm pA1 := IsOpenImmersion.lift_fac jGm _ _
  rw [← hgZ]
  exact isUnit_coordA1_jGm gZ

/-- Shear automorphism `(λ, x) ↦ (λ, λ * x)` of `R_chart`. -/
noncomputable def shearHom : R_chart ⟶ R_chart :=
  pullback.lift (pullback.fst pGm pA1) scaleA1 (by rw [scaleA1, mkA1_pA1, pR_chart])

noncomputable def shearInv : R_chart ⟶ R_chart :=
  pullback.lift (pullback.fst pGm pA1)
    (mkA1 pR_chart
      ((((isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹ : (Γ(R_chart, ⊤))ˣ) : Γ(R_chart, ⊤)) *
        coordA1 (pullback.snd pGm pA1)))
    (by rw [mkA1_pA1, pR_chart])

lemma isIso_shearHom : IsIso shearHom := by
  refine ⟨⟨shearInv, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, shearInv, pullback.lift_fst, shearHom, pullback.lift_fst,
        Category.id_comp]
    · rw [Category.assoc, shearInv, pullback.lift_snd, Category.id_comp]
      apply hom_ext_A1
      · rw [Category.assoc, mkA1_pA1, pR_chart, ← Category.assoc, shearHom, pullback.lift_fst,
          pullback.condition]
      · rw [coordA1_comp, coordA1_mkA1, map_mul, ← coordA1_comp]
        have h1 : shearHom ≫ pullback.fst pGm pA1 = pullback.fst pGm pA1 := pullback.lift_fst _ _ _
        have h2 : shearHom ≫ pullback.snd pGm pA1 = scaleA1 := pullback.lift_snd _ _ _
        rw [h2, scaleA1, coordA1_mkA1]
        have hu : shearHom.appTop.hom
            (((isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹ : (Γ(R_chart, ⊤))ˣ) :
              Γ(R_chart, ⊤)) *
            coordA1 (pullback.fst pGm pA1 ≫ jGm) = 1 := by
          have hunit :
              (((isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹ : (Γ(R_chart, ⊤))ˣ) :
                Γ(R_chart, ⊤)) *
              coordA1 (pullback.fst pGm pA1 ≫ jGm) = 1 :=
            (isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit.inv_mul
          have hm := congrArg shearHom.appTop.hom hunit
          rw [map_mul, map_one] at hm
          have hc : shearHom.appTop.hom (coordA1 (pullback.fst pGm pA1 ≫ jGm)) =
              coordA1 (pullback.fst pGm pA1 ≫ jGm) := by
            rw [← coordA1_comp, ← Category.assoc, h1]
          rwa [hc] at hm
        rw [← mul_assoc, hu, one_mul]
  · apply pullback.hom_ext
    · rw [Category.assoc, shearHom, pullback.lift_fst, shearInv, pullback.lift_fst,
        Category.id_comp]
    · rw [Category.assoc, shearHom, pullback.lift_snd, Category.id_comp]
      apply hom_ext_A1
      · rw [Category.assoc, scaleA1, mkA1_pA1, pR_chart, ← Category.assoc, shearInv,
          pullback.lift_fst, pullback.condition]
      · rw [coordA1_comp, scaleA1, coordA1_mkA1, map_mul, ← coordA1_comp, ← coordA1_comp]
        have h1 : shearInv ≫ pullback.fst pGm pA1 = pullback.fst pGm pA1 := pullback.lift_fst _ _ _
        have h2 : shearInv ≫ pullback.snd pGm pA1 =
            mkA1 pR_chart
              ((((isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹ : (Γ(R_chart, ⊤))ˣ) :
                Γ(R_chart, ⊤)) *
                coordA1 (pullback.snd pGm pA1)) := pullback.lift_snd _ _ _
        rw [← Category.assoc, h1, h2, coordA1_mkA1, ← mul_assoc]
        have hu : coordA1 (pullback.fst pGm pA1 ≫ jGm) *
            (((isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹ : (Γ(R_chart, ⊤))ˣ) :
              Γ(R_chart, ⊤)) = 1 :=
          (isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit.mul_inv
        rw [hu, one_mul]

instance instSmooth_scaleA1 : Smooth scaleA1 := by
  have h : scaleA1 = shearHom ≫ pullback.snd pGm pA1 := (pullback.lift_snd _ _ _).symm
  rw [h]
  have : IsIso shearHom := isIso_shearHom
  infer_instance

instance instSmooth_t_counter : Smooth t_counter := by
  have : ∀ i : R_openCover.I₀, IsAffine (R_openCover.X i) := fun _ => inferInstance
  refine HasRingHomProperty.of_source_openCover (P := @Smooth) R_openCover ?_
  intro i
  show RingHom.Smooth (ιR i ≫ t_counter).appTop.hom
  rw [ιR_t i]
  exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp inferInstance

instance instLFT_pR_counter : LocallyOfFiniteType pR_counter := by
  dsimp [pR_counter]; infer_instance
instance instQC_pR_counter : QuasiCompact pR_counter := by dsimp [pR_counter]; infer_instance
instance instQS_pR_counter : QuasiSeparated pR_counter := by dsimp [pR_counter]; infer_instance

/-- Identity section `e : A1 ⟶ R_counter`. -/
noncomputable def e_counter : A1 ⟶ R_counter :=
  pullback.lift (mkGm pA1 (1 : Γ(A1, ⊤)) isUnit_one) (ιG false) (by rw [mkGm_pGm, ιG_pG])

noncomputable def eChart : A1 ⟶ R_chart :=
  pullback.lift (mkGm pA1 (1 : Γ(A1, ⊤)) isUnit_one) (𝟙 A1) (by rw [mkGm_pGm, Category.id_comp])

lemma e_counter_eq : e_counter = eChart ≫ ιR false := by
  apply pullback.hom_ext
  · rw [e_counter, pullback.lift_fst, Category.assoc, ιR_fst, eChart, pullback.lift_fst]
  · rw [e_counter, pullback.lift_snd, Category.assoc, ιR_snd, eChart, pullback.lift_snd_assoc,
      Category.id_comp]

lemma e_counter_s : e_counter ≫ s_counter = 𝟙 A1 := by
  rw [s_counter, e_counter, pullback.lift_snd_assoc, ιG_πG]

lemma e_counter_t : e_counter ≫ t_counter = 𝟙 A1 := by
  apply hom_ext_A1
  · rw [Category.assoc, t_counter_over, pR_counter, e_counter, pullback.lift_fst_assoc,
      mkGm_pGm, Category.id_comp]
  · rw [coordA1_comp, t_counter, coordA1_mkA1, map_mul, ← coordA1_comp, ← coordA1_comp,
      ← Category.assoc, e_counter_s, e_counter, pullback.lift_fst, mkGm_jGm, coordA1_mkA1, one_mul]

/-- Inverse on `R_chart`: `(λ, x) ↦ (λ⁻¹, λ * x)`. -/
noncomputable def invChart : R_chart ⟶ R_chart :=
  pullback.lift
    (mkGm pR_chart
      (((isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹ : (Γ(R_chart, ⊤))ˣ) : Γ(R_chart, ⊤))
      (isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹.isUnit)
    scaleA1
    (by rw [mkGm_pGm, scaleA1, mkA1_pA1])

lemma inv_counter_glue (i j : Bool) :
    pullback.fst (ιR i) (ιR j) ≫ invChart ≫ ιR i =
      pullback.snd (ιR i) (ιR j) ≫ invChart ≫ ιR j := by
  have ⟨hm, hu⟩ := eq_and_isUnit_of_ιR_eq (pullback.condition (f := ιR i) (g := ιR j))
  rw [← Category.assoc, ← Category.assoc, hm]
  by_cases hij : i = j
  · subst hij; rfl
  · have hx : IsUnit (coordA1 (pullback.snd (ιR i) (ιR j) ≫ pullback.snd pGm pA1)) := by
      rw [← hm]; exact hu hij
    have hlam : IsUnit (coordA1 ((pullback.snd (ιR i) (ιR j) ≫ pullback.fst pGm pA1) ≫ jGm)) :=
      isUnit_coordA1_jGm _
    have hprod : IsUnit (coordA1 ((pullback.snd (ιR i) (ιR j) ≫ invChart) ≫
        pullback.snd pGm pA1)) := by
      rw [Category.assoc, invChart, pullback.lift_snd, scaleA1, coordA1_comp, coordA1_mkA1,
        map_mul, ← coordA1_comp, ← coordA1_comp, ← Category.assoc]
      exact hlam.mul hx
    have hEq := ιR_eq_of_isUnit' (pullback.snd (ιR i) (ιR j) ≫ invChart) hprod
    cases i <;> cases j
    · exact absurd rfl hij
    · exact hEq
    · exact hEq.symm
    · exact absurd rfl hij

noncomputable def inv_counter : R_counter ⟶ R_counter :=
  R_openCover.glueMorphisms (fun i : Bool => invChart ≫ ιR i) inv_counter_glue

@[simp]
lemma ιR_inv (i : Bool) : ιR i ≫ inv_counter = invChart ≫ ιR i :=
  R_openCover.ι_glueMorphisms _ _ i

lemma inv_counter_s : inv_counter ≫ s_counter = t_counter := by
  apply R_openCover.hom_ext
  intro (i : Bool)
  show ιR i ≫ inv_counter ≫ s_counter = ιR i ≫ t_counter
  rw [← Category.assoc, ιR_inv i, Category.assoc, ιR_s, ιR_t, invChart, pullback.lift_snd]

lemma inv_counter_t : inv_counter ≫ t_counter = s_counter := by
  apply R_openCover.hom_ext
  intro (i : Bool)
  show ιR i ≫ inv_counter ≫ t_counter = ιR i ≫ s_counter
  rw [← Category.assoc, ιR_inv i, Category.assoc, ιR_t, ιR_s]
  apply hom_ext_A1
  · rw [Category.assoc, scaleA1, mkA1_pA1, pR_chart, ← Category.assoc, invChart, pullback.lift_fst,
      mkGm_pGm, pR_chart, pullback.condition]
  · rw [coordA1_comp, scaleA1, coordA1_mkA1, map_mul, ← coordA1_comp, ← coordA1_comp,
      ← Category.assoc, invChart, pullback.lift_fst, pullback.lift_snd, mkGm_jGm, coordA1_mkA1,
      scaleA1, coordA1_mkA1, ← mul_assoc]
    have hu :
        (((isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹ : (Γ(R_chart, ⊤))ˣ) :
          Γ(R_chart, ⊤)) *
        coordA1 (pullback.fst pGm pA1 ≫ jGm) = 1 :=
      (isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit.inv_mul
    rw [hu, one_mul]

/-- Chart-level multiplication `compChart m₂ m₁ = (λ₂ * λ₁, x₁)` on `R_chart`. -/
noncomputable def compChart {Z : Scheme.{0}} (m₂ m₁ : Z ⟶ R_chart) : Z ⟶ R_chart :=
  pullback.lift
    (mkGm (m₁ ≫ pR_chart)
      (coordA1 ((m₂ ≫ pullback.fst pGm pA1) ≫ jGm) *
        coordA1 ((m₁ ≫ pullback.fst pGm pA1) ≫ jGm))
      ((isUnit_coordA1_jGm (m₂ ≫ pullback.fst pGm pA1)).mul
        (isUnit_coordA1_jGm (m₁ ≫ pullback.fst pGm pA1))))
    (m₁ ≫ pullback.snd pGm pA1)
    (by
      rw [mkGm_pGm, pR_chart, Category.assoc, pullback.condition, ← Category.assoc])

lemma compChart_fst {Z : Scheme.{0}} (m₂ m₁ : Z ⟶ R_chart) :
    compChart m₂ m₁ ≫ pullback.fst pGm pA1 =
      mkGm (m₁ ≫ pR_chart)
        (coordA1 ((m₂ ≫ pullback.fst pGm pA1) ≫ jGm) *
          coordA1 ((m₁ ≫ pullback.fst pGm pA1) ≫ jGm))
        ((isUnit_coordA1_jGm (m₂ ≫ pullback.fst pGm pA1)).mul
          (isUnit_coordA1_jGm (m₁ ≫ pullback.fst pGm pA1))) :=
  pullback.lift_fst _ _ _

lemma compChart_snd {Z : Scheme.{0}} (m₂ m₁ : Z ⟶ R_chart) :
    compChart m₂ m₁ ≫ pullback.snd pGm pA1 = m₁ ≫ pullback.snd pGm pA1 :=
  pullback.lift_snd _ _ _

lemma comp_compChart {Z' Z : Scheme.{0}} (h : Z' ⟶ Z) (m₂ m₁ : Z ⟶ R_chart) :
    h ≫ compChart m₂ m₁ = compChart (h ≫ m₂) (h ≫ m₁) := by
  apply pullback.hom_ext
  · rw [Category.assoc, compChart_fst, compChart_fst]
    apply hom_ext_Gm
    · rw [Category.assoc, mkGm_pGm, mkGm_pGm, Category.assoc]
    · rw [Category.assoc, mkGm_jGm, mkGm_jGm, coordA1_comp, coordA1_mkA1, coordA1_mkA1, map_mul,
        ← coordA1_comp, ← coordA1_comp]
      simp only [Category.assoc]
  · rw [Category.assoc, compChart_snd, compChart_snd, Category.assoc]

/-- 4-chart open cover of `pullback s_counter t_counter`. -/
noncomputable abbrev Wcomp (i j : Bool) : Scheme.{0} :=
  pullback
    (pullback.fst (pullback.fst s_counter t_counter) (ιR i) ≫ pullback.snd s_counter t_counter)
    (ιR j)

noncomputable def ιW (i j : Bool) : Wcomp i j ⟶ pullback s_counter t_counter :=
  pullback.fst _ (ιR j) ≫ pullback.fst (pullback.fst s_counter t_counter) (ιR i)

noncomputable def fstChart (i j : Bool) : Wcomp i j ⟶ R_chart :=
  pullback.fst _ (ιR j) ≫ pullback.snd (pullback.fst s_counter t_counter) (ιR i)

noncomputable def sndChart (i j : Bool) : Wcomp i j ⟶ R_chart :=
  pullback.snd _ (ιR j)

lemma fstChart_ιR (i j : Bool) :
    fstChart i j ≫ ιR i = ιW i j ≫ pullback.fst s_counter t_counter := by
  unfold fstChart ιW
  rw [Category.assoc, Category.assoc, ← pullback.condition]

lemma sndChart_ιR (i j : Bool) :
    sndChart i j ≫ ιR j = ιW i j ≫ pullback.snd s_counter t_counter := by
  unfold sndChart ιW
  rw [Category.assoc, ← pullback.condition]

instance instIsOpenImmersion_ιW (i j : Bool) : IsOpenImmersion (ιW i j) := by
  unfold ιW
  infer_instance

noncomputable abbrev Wcomp_openCover : (pullback s_counter t_counter).OpenCover where
  I₀ := Bool × Bool
  X p := Wcomp p.1 p.2
  f p := ιW p.1 p.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨i, a, ha⟩ := R_openCover.exists_eq ((pullback.fst s_counter t_counter).base x)
    obtain ⟨u, hu1, _⟩ := Scheme.Pullback.exists_preimage_pullback x a ha.symm
    obtain ⟨j, b, hb⟩ := R_openCover.exists_eq
      ((pullback.fst (pullback.fst s_counter t_counter) (ιR i) ≫
        pullback.snd s_counter t_counter).base u)
    obtain ⟨v, hv1, _⟩ := Scheme.Pullback.exists_preimage_pullback u b hb.symm
    refine ⟨(i, j), v, ?_⟩
    change (pullback.fst _ (ιR j) ≫
      pullback.fst (pullback.fst s_counter t_counter) (ιR i)).base v = x
    rw [Scheme.Hom.comp_apply, hv1, hu1]

lemma comp_counter_glue (p₁ p₂ : Bool × Bool) :
    pullback.fst (ιW p₁.1 p₁.2) (ιW p₂.1 p₂.2) ≫
        compChart (fstChart p₁.1 p₁.2) (sndChart p₁.1 p₁.2) ≫ ιR (xor p₁.1 p₁.2) =
      pullback.snd (ιW p₁.1 p₁.2) (ιW p₂.1 p₂.2) ≫
        compChart (fstChart p₂.1 p₂.2) (sndChart p₂.1 p₂.2) ≫ ιR (xor p₂.1 p₂.2) := by
  rcases p₁ with ⟨i₁, j₁⟩
  rcases p₂ with ⟨i₂, j₂⟩
  let a := pullback.fst (ιW i₁ j₁) (ιW i₂ j₂)
  let b := pullback.snd (ιW i₁ j₁) (ιW i₂ j₂)
  have hab : a ≫ ιW i₁ j₁ = b ≫ ιW i₂ j₂ := pullback.condition
  have hfst_eq : (a ≫ fstChart i₁ j₁) ≫ ιR i₁ = (b ≫ fstChart i₂ j₂) ≫ ιR i₂ := by
    rw [Category.assoc, fstChart_ιR, Category.assoc, fstChart_ιR,
      ← Category.assoc, hab, Category.assoc]
  have hsnd_eq : (a ≫ sndChart i₁ j₁) ≫ ιR j₁ = (b ≫ sndChart i₂ j₂) ≫ ιR j₂ := by
    rw [Category.assoc, sndChart_ιR, Category.assoc, sndChart_ιR,
      ← Category.assoc, hab, Category.assoc]
  have ⟨hm1, hu1⟩ := eq_and_isUnit_of_ιR_eq hfst_eq
  have ⟨hm2, hu2⟩ := eq_and_isUnit_of_ιR_eq hsnd_eq
  change a ≫ compChart (fstChart i₁ j₁) (sndChart i₁ j₁) ≫ ιR (xor i₁ j₁) =
    b ≫ compChart (fstChart i₂ j₂) (sndChart i₂ j₂) ≫ ιR (xor i₂ j₂)
  rw [← Category.assoc, ← Category.assoc, comp_compChart, comp_compChart, hm1, hm2]
  by_cases hxor : xor i₁ j₁ = xor i₂ j₂
  · rw [hxor]
  · have hx1_unit : IsUnit (coordA1 ((b ≫ sndChart i₂ j₂) ≫ pullback.snd pGm pA1)) := by
      by_cases hj : j₁ = j₂
      · have hi : i₁ ≠ i₂ := fun hi => hxor (by rw [hi, hj])
        have hx2 : IsUnit (coordA1 ((b ≫ fstChart i₂ j₂) ≫ pullback.snd pGm pA1)) := by
          rw [← hm1]; exact hu1 hi
        have hst : (b ≫ fstChart i₂ j₂) ≫ pullback.snd pGm pA1 =
            (b ≫ sndChart i₂ j₂) ≫ scaleA1 := by
          calc (b ≫ fstChart i₂ j₂) ≫ pullback.snd pGm pA1
              = b ≫ (fstChart i₂ j₂ ≫ ιR i₂) ≫ s_counter := by
                rw [Category.assoc, Category.assoc, ιR_s]
            _ = b ≫ (ιW i₂ j₂ ≫ pullback.fst s_counter t_counter) ≫ s_counter := by
                rw [fstChart_ιR]
            _ = b ≫ (ιW i₂ j₂ ≫ pullback.snd s_counter t_counter) ≫ t_counter := by
                rw [Category.assoc, Category.assoc, pullback.condition]
            _ = b ≫ (sndChart i₂ j₂ ≫ ιR j₂) ≫ t_counter := by
                rw [sndChart_ιR]
            _ = (b ≫ sndChart i₂ j₂) ≫ scaleA1 := by
                rw [Category.assoc, Category.assoc, ιR_t]
        rw [hst, scaleA1, coordA1_comp, coordA1_mkA1, map_mul,
          ← coordA1_comp, ← coordA1_comp] at hx2
        exact (IsUnit.mul_iff.mp hx2).2
      · rw [← hm2]; exact hu2 hj
    have hEq := ιR_eq_of_isUnit' (compChart (b ≫ fstChart i₂ j₂) (b ≫ sndChart i₂ j₂)) (by
      rw [compChart_snd]; exact hx1_unit)
    cases hx1 : xor i₁ j₁ <;> cases hx2 : xor i₂ j₂
    · exact absurd (hx1.trans hx2.symm) hxor
    · exact hEq
    · exact hEq.symm
    · exact absurd (hx1.trans hx2.symm) hxor

noncomputable def comp_counter : pullback s_counter t_counter ⟶ R_counter :=
  Wcomp_openCover.glueMorphisms
    (fun p : Bool × Bool => compChart (fstChart p.1 p.2) (sndChart p.1 p.2) ≫ ιR (xor p.1 p.2))
    comp_counter_glue

lemma ιW_comp (i j : Bool) :
    ιW i j ≫ comp_counter = compChart (fstChart i j) (sndChart i j) ≫ ιR (xor i j) :=
  Wcomp_openCover.ι_glueMorphisms _ _ (i, j)

lemma lift_ιR_comp {Z : Scheme.{0}} (m₂ m₁ : Z ⟶ R_chart) (i j : Bool)
    (h : (m₂ ≫ ιR i) ≫ s_counter = (m₁ ≫ ιR j) ≫ t_counter) :
    pullback.lift (m₂ ≫ ιR i) (m₁ ≫ ιR j) h ≫ comp_counter =
      compChart m₂ m₁ ≫ ιR (xor i j) := by
  let g1 : Z ⟶ pullback (pullback.fst s_counter t_counter) (ιR i) :=
    pullback.lift (pullback.lift (m₂ ≫ ιR i) (m₁ ≫ ιR j) h) m₂ (pullback.lift_fst _ _ _)
  let g2 : Z ⟶ Wcomp i j :=
    pullback.lift g1 m₁ (by
      show g1 ≫ pullback.fst _ _ ≫ pullback.snd _ _ = m₁ ≫ ιR j
      rw [← Category.assoc, show g1 ≫ pullback.fst _ _ = pullback.lift (m₂ ≫ ιR i) (m₁ ≫ ιR j) h
        from pullback.lift_fst _ _ _, pullback.lift_snd])
  have hg2_W : g2 ≫ ιW i j = pullback.lift (m₂ ≫ ιR i) (m₁ ≫ ιR j) h := by
    unfold ιW
    rw [← Category.assoc, show g2 ≫ pullback.fst _ _ = g1 from pullback.lift_fst _ _ _,
      pullback.lift_fst]
  have hg2_fst : g2 ≫ fstChart i j = m₂ := by
    unfold fstChart
    rw [← Category.assoc, show g2 ≫ pullback.fst _ _ = g1 from pullback.lift_fst _ _ _,
      pullback.lift_snd]
  have hg2_snd : g2 ≫ sndChart i j = m₁ := pullback.lift_snd _ _ _
  rw [← hg2_W, Category.assoc, ιW_comp, ← Category.assoc, comp_compChart, hg2_fst, hg2_snd]

lemma comp_counter_s : comp_counter ≫ s_counter = pullback.snd s_counter t_counter ≫ s_counter := by
  apply Wcomp_openCover.hom_ext
  rintro ⟨i, j⟩
  change ιW i j ≫ comp_counter ≫ s_counter = ιW i j ≫ pullback.snd s_counter t_counter ≫ s_counter
  rw [← Category.assoc, ιW_comp, Category.assoc, ιR_s, compChart_snd,
    ← Category.assoc, ← sndChart_ιR, Category.assoc, ιR_s]

lemma comp_counter_t : comp_counter ≫ t_counter = pullback.fst s_counter t_counter ≫ t_counter := by
  apply Wcomp_openCover.hom_ext
  rintro ⟨i, j⟩
  change ιW i j ≫ comp_counter ≫ t_counter = ιW i j ≫ pullback.fst s_counter t_counter ≫ t_counter
  rw [← Category.assoc, ιW_comp, Category.assoc, ιR_t,
    ← Category.assoc, ← fstChart_ιR, Category.assoc, ιR_t]
  have hst : fstChart i j ≫ pullback.snd pGm pA1 = sndChart i j ≫ scaleA1 := by
    rw [← ιR_s i, ← ιR_t j, ← Category.assoc, ← Category.assoc, fstChart_ιR, sndChart_ιR,
      Category.assoc, Category.assoc, pullback.condition]
  apply hom_ext_A1
  · rw [Category.assoc, scaleA1, mkA1_pA1, Category.assoc, mkA1_pA1,
      pR_chart, ← Category.assoc, compChart_fst, mkGm_pGm]
    show sndChart i j ≫ pullback.fst pGm pA1 ≫ pGm = fstChart i j ≫ pullback.fst pGm pA1 ≫ pGm
    rw [pullback.condition]
    have h1 : fstChart i j ≫ pullback.snd pGm pA1 ≫ pA1 =
        sndChart i j ≫ pullback.snd pGm pA1 ≫ pA1 := by
      rw [← Category.assoc, hst, Category.assoc, scaleA1, mkA1_pA1, pR_chart, pullback.condition]
    exact h1.symm
  · rw [coordA1_comp, scaleA1, coordA1_mkA1, map_mul, ← coordA1_comp, ← coordA1_comp,
      ← Category.assoc, compChart_fst, compChart_snd, mkGm_jGm, coordA1_mkA1,
      coordA1_comp (fstChart i j) (mkA1 _ _), coordA1_mkA1, map_mul, ← coordA1_comp, ← coordA1_comp,
      hst, scaleA1, coordA1_comp (sndChart i j) (mkA1 _ _), coordA1_mkA1, map_mul,
      ← coordA1_comp, ← coordA1_comp]
    simp only [Category.assoc, mul_assoc]

/-- Pullback of `R_openCover` along any `r : T ⟶ R_counter`. -/
noncomputable def pullbackR_openCover {T : Scheme.{0}} (r : T ⟶ R_counter) : T.OpenCover where
  I₀ := Bool
  X i := pullback r (ιR i)
  f i := pullback.fst r (ιR i)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨i, a, ha⟩ := R_openCover.exists_eq (r.base x)
    obtain ⟨z, hz1, _⟩ := Scheme.Pullback.exists_preimage_pullback x a ha.symm
    exact ⟨i, z, hz1⟩

lemma pullback_openCover_hom_ext {T : Scheme.{0}} (r : T ⟶ R_counter)
    {Y : Scheme.{0}} (f₁ f₂ : T ⟶ Y)
    (H : ∀ (i : Bool) (Z : Scheme.{0}) (q : Z ⟶ T) (m : Z ⟶ R_chart),
      q ≫ r = m ≫ ιR i → q ≫ f₁ = q ≫ f₂) :
    f₁ = f₂ := by
  apply (pullbackR_openCover r).hom_ext
  intro (i : Bool)
  exact H i _ (pullback.fst r (ιR i)) (pullback.snd r (ιR i)) pullback.condition

lemma G_id_comp {T : Scheme.{0}} (r : T ⟶ R_counter)
    (h : (r ≫ t_counter ≫ e_counter) ≫ s_counter = r ≫ t_counter) :
    pullback.lift (r ≫ t_counter ≫ e_counter) r h ≫ comp_counter = r := by
  apply pullback_openCover_hom_ext r
  intro i Z q m hqm
  have hst : ((m ≫ scaleA1 ≫ eChart) ≫ ιR false) ≫ s_counter = (m ≫ ιR i) ≫ t_counter := by
    simp only [Category.assoc, ιR_s, ιR_t, eChart, pullback.lift_snd, Category.comp_id]
  have h1 : q ≫ pullback.lift (r ≫ t_counter ≫ e_counter) r h =
      pullback.lift ((m ≫ scaleA1 ≫ eChart) ≫ ιR false) (m ≫ ιR i) hst := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, hqm,
        e_counter_eq, Category.assoc, ← Category.assoc (ιR i), ιR_t]
      simp only [Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hqm]
  rw [← Category.assoc, h1, lift_ιR_comp, hqm, Bool.false_xor]
  congr 1
  apply pullback.hom_ext
  · rw [compChart_fst]
    apply hom_ext_Gm
    · rw [mkGm_pGm, pR_chart, Category.assoc]
    · rw [mkGm_jGm, coordA1_mkA1, Category.assoc, Category.assoc, Category.assoc,
        eChart, pullback.lift_fst_assoc, mkGm_jGm, coordA1_comp, coordA1_comp, coordA1_mkA1,
        map_one, map_one, one_mul, Category.assoc]
  · rw [compChart_snd]

lemma G_comp_id {T : Scheme.{0}} (r : T ⟶ R_counter)
    (h : r ≫ s_counter = (r ≫ s_counter ≫ e_counter) ≫ t_counter) :
    pullback.lift r (r ≫ s_counter ≫ e_counter) h ≫ comp_counter = r := by
  apply pullback_openCover_hom_ext r
  intro i Z q m hqm
  have he : eChart ≫ scaleA1 = 𝟙 A1 := by
    have := congrArg (· ≫ t_counter) e_counter_eq
    rw [e_counter_t, Category.assoc, ιR_t] at this
    exact this.symm
  have hst : (m ≫ ιR i) ≫ s_counter =
      ((m ≫ pullback.snd pGm pA1 ≫ eChart) ≫ ιR false) ≫ t_counter := by
    simp only [Category.assoc, ιR_s, ιR_t, he, Category.comp_id]
  have h1 : q ≫ pullback.lift r (r ≫ s_counter ≫ e_counter) h =
      pullback.lift (m ≫ ιR i) ((m ≫ pullback.snd pGm pA1 ≫ eChart) ≫ ιR false) hst := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hqm]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, hqm,
        e_counter_eq, Category.assoc, ← Category.assoc (ιR i), ιR_s]
      simp only [Category.assoc]
  rw [← Category.assoc, h1, lift_ιR_comp, hqm, Bool.xor_false]
  congr 1
  apply pullback.hom_ext
  · rw [compChart_fst]
    apply hom_ext_Gm
    · rw [mkGm_pGm, pR_chart]
      have he2 : eChart ≫ pullback.snd pGm pA1 ≫ pA1 = pA1 := by
        rw [← Category.assoc, eChart, pullback.lift_snd, Category.id_comp]
      simp only [Category.assoc, pullback.condition, he2]
    · rw [mkGm_jGm, coordA1_mkA1]
      have he1 : eChart ≫ pullback.fst pGm pA1 ≫ jGm = mkA1 pA1 1 := by
        rw [← Category.assoc, eChart, pullback.lift_fst, mkGm_jGm]
      simp only [Category.assoc, he1, coordA1_comp, coordA1_mkA1, map_one, mul_one]
  · rw [compChart_snd, Category.assoc, Category.assoc, eChart, pullback.lift_snd, Category.comp_id]

lemma G_inv_comp {T : Scheme.{0}} (r : T ⟶ R_counter)
    (h : (r ≫ inv_counter) ≫ s_counter = r ≫ t_counter) :
    pullback.lift (r ≫ inv_counter) r h ≫ comp_counter = r ≫ s_counter ≫ e_counter := by
  apply pullback_openCover_hom_ext r
  intro i Z q m hqm
  have hst : ((m ≫ invChart) ≫ ιR i) ≫ s_counter = (m ≫ ιR i) ≫ t_counter := by
    simp only [Category.assoc, ιR_s, ιR_t, invChart, pullback.lift_snd]
  have h1 : q ≫ pullback.lift (r ≫ inv_counter) r h =
      pullback.lift ((m ≫ invChart) ≫ ιR i) (m ≫ ιR i) hst := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, hqm,
        Category.assoc, ιR_inv, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hqm]
  rw [← Category.assoc, h1, lift_ιR_comp, Bool.xor_self, ← Category.assoc, hqm,
    Category.assoc, ← Category.assoc (ιR i), ιR_s, e_counter_eq, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [compChart_fst]
    apply hom_ext_Gm
    · rw [mkGm_pGm, pR_chart]
      have he1 : eChart ≫ pullback.fst pGm pA1 = mkGm pA1 1 isUnit_one := pullback.lift_fst _ _ _
      simp only [Category.assoc, he1, mkGm_pGm, pullback.condition]
    · rw [mkGm_jGm, coordA1_mkA1]
      have he1 : eChart ≫ pullback.fst pGm pA1 ≫ jGm = mkA1 pA1 1 := by
        rw [← Category.assoc, eChart, pullback.lift_fst, mkGm_jGm]
      have hinvFst : invChart ≫ pullback.fst pGm pA1 ≫ jGm =
          mkA1 pR_chart
            (((isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹ : (Γ(R_chart, ⊤))ˣ) :
              Γ(R_chart, ⊤)) := by
        rw [← Category.assoc, invChart, pullback.lift_fst, mkGm_jGm]
      simp only [Category.assoc, he1, hinvFst, coordA1_comp, coordA1_mkA1, map_one]
      have hunit :
          (((isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹ : (Γ(R_chart, ⊤))ˣ) :
            Γ(R_chart, ⊤)) *
          coordA1 (pullback.fst pGm pA1 ≫ jGm) = 1 :=
        (isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit.inv_mul
      have hm := congrArg m.appTop.hom hunit
      rw [map_mul, map_one, ← coordA1_comp] at hm
      exact hm
  · rw [compChart_snd, Category.assoc, Category.assoc, eChart, pullback.lift_snd, Category.comp_id]

lemma G_comp_inv {T : Scheme.{0}} (r : T ⟶ R_counter)
    (h : r ≫ s_counter = (r ≫ inv_counter) ≫ t_counter) :
    pullback.lift r (r ≫ inv_counter) h ≫ comp_counter = r ≫ t_counter ≫ e_counter := by
  apply pullback_openCover_hom_ext r
  intro i Z q m hqm
  have hinv_scale : invChart ≫ scaleA1 = pullback.snd pGm pA1 := by
    have h2 := congrArg (· ≫ t_counter) (ιR_inv i)
    rw [Category.assoc, inv_counter_t, ιR_s, Category.assoc, ιR_t] at h2
    exact h2.symm
  have hst : (m ≫ ιR i) ≫ s_counter = ((m ≫ invChart) ≫ ιR i) ≫ t_counter := by
    simp only [Category.assoc, ιR_s, ιR_t, hinv_scale]
  have h1 : q ≫ pullback.lift r (r ≫ inv_counter) h =
      pullback.lift (m ≫ ιR i) ((m ≫ invChart) ≫ ιR i) hst := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hqm]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, hqm,
        Category.assoc, ιR_inv, Category.assoc]
  rw [← Category.assoc, h1, lift_ιR_comp, Bool.xor_self, ← Category.assoc, hqm,
    Category.assoc, ← Category.assoc (ιR i), ιR_t, e_counter_eq, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [compChart_fst]
    apply hom_ext_Gm
    · rw [mkGm_pGm, pR_chart]
      have he1 : eChart ≫ pullback.fst pGm pA1 ≫ pGm = pA1 := by
        rw [← Category.assoc, eChart, pullback.lift_fst, mkGm_pGm]
      have hi1 : invChart ≫ pullback.fst pGm pA1 ≫ pGm = pR_chart := by
        rw [← Category.assoc, invChart, pullback.lift_fst, mkGm_pGm]
      simp only [Category.assoc, he1, hi1, scaleA1, mkA1_pA1, pR_chart]
    · rw [mkGm_jGm, coordA1_mkA1]
      have he1 : eChart ≫ pullback.fst pGm pA1 ≫ jGm = mkA1 pA1 1 := by
        rw [← Category.assoc, eChart, pullback.lift_fst, mkGm_jGm]
      have hinvFst : invChart ≫ pullback.fst pGm pA1 ≫ jGm =
          mkA1 pR_chart
            (((isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹ : (Γ(R_chart, ⊤))ˣ) :
              Γ(R_chart, ⊤)) := by
        rw [← Category.assoc, invChart, pullback.lift_fst, mkGm_jGm]
      simp only [Category.assoc, he1, hinvFst, coordA1_comp, coordA1_mkA1, map_one]
      have hunit : coordA1 (pullback.fst pGm pA1 ≫ jGm) *
          (((isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit⁻¹ : (Γ(R_chart, ⊤))ˣ) :
            Γ(R_chart, ⊤)) = 1 :=
        (isUnit_coordA1_jGm (pullback.fst pGm pA1)).unit.mul_inv
      have hm := congrArg m.appTop.hom hunit
      rw [map_mul, map_one, ← coordA1_comp] at hm
      exact hm
  · rw [compChart_snd, Category.assoc, invChart, pullback.lift_snd,
      Category.assoc, Category.assoc, eChart, pullback.lift_snd, Category.comp_id]

lemma G_comp_assoc {T : Scheme.{0}} (r₃ r₂ r₁ : T ⟶ R_counter)
    (h₃₂ : r₃ ≫ s_counter = r₂ ≫ t_counter) (h₂₁ : r₂ ≫ s_counter = r₁ ≫ t_counter)
    (hL : (pullback.lift r₃ r₂ h₃₂ ≫ comp_counter) ≫ s_counter = r₁ ≫ t_counter)
    (hR : r₃ ≫ s_counter = (pullback.lift r₂ r₁ h₂₁ ≫ comp_counter) ≫ t_counter) :
    pullback.lift (pullback.lift r₃ r₂ h₃₂ ≫ comp_counter) r₁ hL ≫ comp_counter =
      pullback.lift r₃ (pullback.lift r₂ r₁ h₂₁ ≫ comp_counter) hR ≫ comp_counter := by
  apply pullback_openCover_hom_ext r₃
  intro i₃ Z₃ q₃ m₃ hq₃
  apply pullback_openCover_hom_ext (q₃ ≫ r₂)
  intro i₂ Z₂ q₂ m₂ hq₂
  apply pullback_openCover_hom_ext (q₂ ≫ q₃ ≫ r₁)
  intro i₁ Z₁ q₁ m₁ hq₁
  let q : Z₁ ⟶ T := q₁ ≫ q₂ ≫ q₃
  let n₃ : Z₁ ⟶ R_chart := q₁ ≫ q₂ ≫ m₃
  let n₂ : Z₁ ⟶ R_chart := q₁ ≫ m₂
  let n₁ : Z₁ ⟶ R_chart := m₁
  have hn₃ : q ≫ r₃ = n₃ ≫ ιR i₃ := by
    show (q₁ ≫ q₂ ≫ q₃) ≫ r₃ = (q₁ ≫ q₂ ≫ m₃) ≫ ιR i₃
    simp only [Category.assoc, hq₃]
  have hn₂ : q ≫ r₂ = n₂ ≫ ιR i₂ := by
    show (q₁ ≫ q₂ ≫ q₃) ≫ r₂ = (q₁ ≫ m₂) ≫ ιR i₂
    simp only [Category.assoc, hq₂]
  have hn₁ : q ≫ r₁ = n₁ ≫ ιR i₁ := by
    show (q₁ ≫ q₂ ≫ q₃) ≫ r₁ = m₁ ≫ ιR i₁
    simpa only [Category.assoc] using hq₁
  have h32' : (n₃ ≫ ιR i₃) ≫ s_counter = (n₂ ≫ ιR i₂) ≫ t_counter := by
    rw [← hn₃, ← hn₂, Category.assoc q, Category.assoc q, h₃₂]
  have h21' : (n₂ ≫ ιR i₂) ≫ s_counter = (n₁ ≫ ιR i₁) ≫ t_counter := by
    rw [← hn₂, ← hn₁, Category.assoc q, Category.assoc q, h₂₁]
  have hq32 : q ≫ pullback.lift r₃ r₂ h₃₂ ≫ comp_counter = compChart n₃ n₂ ≫ ιR (xor i₃ i₂) := by
    rw [← Category.assoc]
    have : q ≫ pullback.lift r₃ r₂ h₃₂ = pullback.lift (n₃ ≫ ιR i₃) (n₂ ≫ ιR i₂) h32' := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hn₃]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hn₂]
    rw [this, lift_ιR_comp]
  have hq21 : q ≫ pullback.lift r₂ r₁ h₂₁ ≫ comp_counter = compChart n₂ n₁ ≫ ιR (xor i₂ i₁) := by
    rw [← Category.assoc]
    have : q ≫ pullback.lift r₂ r₁ h₂₁ = pullback.lift (n₂ ≫ ιR i₂) (n₁ ≫ ιR i₁) h21' := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hn₂]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hn₁]
    rw [this, lift_ιR_comp]
  have hLHS : q ≫ pullback.lift (pullback.lift r₃ r₂ h₃₂ ≫ comp_counter) r₁ hL ≫ comp_counter =
      compChart (compChart n₃ n₂) n₁ ≫ ιR (xor (xor i₃ i₂) i₁) := by
    rw [← Category.assoc]
    have hL' : (compChart n₃ n₂ ≫ ιR (xor i₃ i₂)) ≫ s_counter = (n₁ ≫ ιR i₁) ≫ t_counter := by
      rw [← hq32, ← hn₁, Category.assoc q, Category.assoc q, hL]
    have : q ≫ pullback.lift (pullback.lift r₃ r₂ h₃₂ ≫ comp_counter) r₁ hL =
        pullback.lift (compChart n₃ n₂ ≫ ιR (xor i₃ i₂)) (n₁ ≫ ιR i₁) hL' := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hq32]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hn₁]
    rw [this, lift_ιR_comp]
  have hRHS : q ≫ pullback.lift r₃ (pullback.lift r₂ r₁ h₂₁ ≫ comp_counter) hR ≫ comp_counter =
      compChart n₃ (compChart n₂ n₁) ≫ ιR (xor i₃ (xor i₂ i₁)) := by
    rw [← Category.assoc]
    have hR' : (n₃ ≫ ιR i₃) ≫ s_counter = (compChart n₂ n₁ ≫ ιR (xor i₂ i₁)) ≫ t_counter := by
      rw [← hn₃, ← hq21, Category.assoc q, Category.assoc q, hR]
    have : q ≫ pullback.lift r₃ (pullback.lift r₂ r₁ h₂₁ ≫ comp_counter) hR =
        pullback.lift (n₃ ≫ ιR i₃) (compChart n₂ n₁ ≫ ιR (xor i₂ i₁)) hR' := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hn₃]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hq21]
    rw [this, lift_ιR_comp]
  have hqL :
      q₁ ≫ q₂ ≫ q₃ ≫ pullback.lift (pullback.lift r₃ r₂ h₃₂ ≫ comp_counter) r₁ hL ≫ comp_counter =
      q ≫ pullback.lift (pullback.lift r₃ r₂ h₃₂ ≫ comp_counter) r₁ hL ≫ comp_counter := by
    simp only [q, Category.assoc]
  have hqR :
      q₁ ≫ q₂ ≫ q₃ ≫ pullback.lift r₃ (pullback.lift r₂ r₁ h₂₁ ≫ comp_counter) hR ≫ comp_counter =
      q ≫ pullback.lift r₃ (pullback.lift r₂ r₁ h₂₁ ≫ comp_counter) hR ≫ comp_counter := by
    simp only [q, Category.assoc]
  rw [hqL, hqR, hLHS, hRHS, Bool.xor_assoc]
  congr 1
  apply pullback.hom_ext
  · rw [compChart_fst (compChart n₃ n₂) n₁, compChart_fst n₃ (compChart n₂ n₁)]
    apply hom_ext_Gm
    · rw [mkGm_pGm, mkGm_pGm, pR_chart, ← Category.assoc (compChart n₂ n₁), compChart_fst,
        mkGm_pGm, pR_chart]
    · rw [mkGm_jGm, coordA1_mkA1, mkGm_jGm, coordA1_mkA1,
        compChart_fst, mkGm_jGm, coordA1_mkA1,
        compChart_fst, mkGm_jGm, coordA1_mkA1, mul_assoc]
  · rw [compChart_snd, compChart_snd, compChart_snd]

noncomputable abbrev G_counter : SmoothGroupoid Base where
  U := A1
  R := R_counter
  pU := pA1
  pR := pR_counter
  hU_ft := inferInstance
  hU_qc := inferInstance
  hU_qs := inferInstance
  hR_ft := inferInstance
  hR_qc := inferInstance
  hR_qs := inferInstance
  s := s_counter
  t := t_counter
  s_over := s_counter_over
  t_over := t_counter_over
  s_smooth := inferInstance
  t_smooth := inferInstance
  e := e_counter
  e_s := e_counter_s
  e_t := e_counter_t
  inv := inv_counter
  inv_s := inv_counter_s
  inv_t := inv_counter_t
  comp := comp_counter
  comp_s := comp_counter_s
  comp_t := comp_counter_t
  id_comp := G_id_comp
  comp_id := G_comp_id
  inv_comp := G_inv_comp
  comp_inv := G_comp_inv
  comp_assoc := G_comp_assoc

/-- `G_counter` contains `Base = Spec ℂ` as an open dense substack via `U₀ = jGm.opensRange`. -/
lemma preimage_jGm_opensRange {X : Scheme.{0}} (f : X ⟶ A1) :
    f ⁻¹ᵁ jGm.opensRange = X.basicOpen (coordA1 f) := by
  have hrange : jGm.opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℂ) :=
    Scheme.Hom.opensRange_localizationAway (R := R_A1) Polynomial.X
  rw [eq_mkA1 f, hrange]
  unfold mkA1
  have hcomp : (X.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (baseRingHom (f ≫ pA1)) (coordA1 f)))) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℂ) =
      X.toSpecΓ ⁻¹ᵁ ((Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (baseRingHom (f ≫ pA1)) (coordA1 f)))) ⁻¹ᵁ
        PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℂ)) := rfl
  rw [hcomp]
  have h1 : (Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (baseRingHom (f ≫ pA1)) (coordA1 f)))) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℂ) =
      PrimeSpectrum.basicOpen (coordA1 f) := by
    ext p
    change (Polynomial.eval₂RingHom (baseRingHom (f ≫ pA1)) (coordA1 f)) Polynomial.X ∉ p.asIdeal ↔
      coordA1 f ∉ p.asIdeal
    simp
  rw [h1, X.toSpecΓ_preimage_basicOpen (coordA1 f)]
  have hcoord : coordA1 (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.eval₂RingHom (baseRingHom (f ≫ pA1)) (coordA1 f)))) = coordA1 f :=
    coordA1_mkA1 (f ≫ pA1) (coordA1 f)
  rw [hcoord]

noncomputable def pt_counter : Base ⟶ jGm.opensRange.toScheme :=
  IsOpenImmersion.lift jGm.opensRange.ι
    (mkGm (𝟙 Base) (1 : Γ(Base, ⊤)) isUnit_one ≫ jGm)
    (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact ⟨(mkGm (𝟙 Base) (1 : Γ(Base, ⊤)) isUnit_one).base z, rfl⟩)

noncomputable abbrev P_counter : HasOpenDensePoint G_counter where
  U₀ := jGm.opensRange
  dense := by
    have hne : (jGm.opensRange : Set A1).Nonempty := by
      refine ⟨(mkGm (𝟙 Base) (1 : Γ(Base, ⊤)) isUnit_one ≫ jGm).base
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ), ?_⟩
      exact ⟨(mkGm (𝟙 Base) (1 : Γ(Base, ⊤)) isUnit_one).base ⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
    exact jGm.opensRange.isOpen.dense hne
  invariant := by
    change s_counter ⁻¹ᵁ jGm.opensRange = t_counter ⁻¹ᵁ jGm.opensRange
    rw [preimage_jGm_opensRange, preimage_jGm_opensRange]
    have ht : coordA1 t_counter =
        coordA1 (pullback.fst pGm pG ≫ jGm) * coordA1 s_counter := by
      rw [t_counter, coordA1_mkA1]
    rw [ht, Scheme.basicOpen_mul]
    have hu : R_counter.basicOpen (coordA1 (pullback.fst pGm pG ≫ jGm)) = ⊤ := by
      obtain ⟨v, hv⟩ := (isUnit_coordA1_jGm (pullback.fst pGm pG)).exists_right_inv
      have h1 : R_counter.basicOpen (1 : Γ(R_counter, ⊤)) = ⊤ := R_counter.basicOpen_one
      apply le_antisymm le_top
      calc (⊤ : R_counter.Opens) = R_counter.basicOpen (1 : Γ(R_counter, ⊤)) := h1.symm
        _ = R_counter.basicOpen (coordA1 (pullback.fst pGm pG ≫ jGm) * v) := by rw [hv]
        _ = R_counter.basicOpen (coordA1 (pullback.fst pGm pG ≫ jGm)) ⊓ R_counter.basicOpen v :=
            Scheme.basicOpen_mul _ _ _
        _ ≤ R_counter.basicOpen (coordA1 (pullback.fst pGm pG ≫ jGm)) := inf_le_left
    rw [hu, top_inf_eq]
  pt := pt_counter
  pt_over := by
    change pt_counter ≫ jGm.opensRange.ι ≫ pA1 = 𝟙 Base
    rw [← Category.assoc, show pt_counter ≫ jGm.opensRange.ι =
        mkGm (𝟙 Base) (1 : Γ(Base, ⊤)) isUnit_one ≫ jGm from
      IsOpenImmersion.lift_fac _ _ _, Category.assoc, ← pGm, mkGm_pGm]
  iso_trivial := by
    intro s₀ t₀ hs₀ ht₀ hst
    let U₀ : A1.Opens := jGm.opensRange
    let R₀ : R_counter.Opens := s_counter ⁻¹ᵁ U₀
    let Q : Scheme.{0} := pullback (U₀.ι ≫ pA1) (U₀.ι ≫ pA1)
    let pQ : Q ⟶ Base := pullback.fst (U₀.ι ≫ pA1) (U₀.ι ≫ pA1) ≫ U₀.ι ≫ pA1
    have hU0_lift : ∀ {Z : Scheme.{0}} (f : Z ⟶ U₀.toScheme),
        IsUnit (coordA1 (f ≫ U₀.ι)) := by
      intro Z f
      let g : Z ⟶ Gm := IsOpenImmersion.lift jGm (f ≫ U₀.ι) (by
        rintro _ ⟨z, rfl⟩
        exact (f.base z).2)
      have hg : g ≫ jGm = f ≫ U₀.ι := IsOpenImmersion.lift_fac jGm _ _
      rw [← hg]
      exact isUnit_coordA1_jGm g
    have hx_unit : IsUnit (coordA1 (pullback.fst (U₀.ι ≫ pA1) (U₀.ι ≫ pA1) ≫ U₀.ι)) :=
      hU0_lift _
    have hy_unit : IsUnit (coordA1 (pullback.snd (U₀.ι ≫ pA1) (U₀.ι ≫ pA1) ≫ U₀.ι)) :=
      hU0_lift _
    let xQ : Q ⟶ A1 := pullback.fst (U₀.ι ≫ pA1) (U₀.ι ≫ pA1) ≫ U₀.ι
    let yQ : Q ⟶ A1 := pullback.snd (U₀.ι ≫ pA1) (U₀.ι ≫ pA1) ≫ U₀.ι
    let lamQ : Q ⟶ Gm :=
      mkGm pQ
        (coordA1 yQ * ((hx_unit.unit⁻¹ : (Γ(Q, ⊤))ˣ) : Γ(Q, ⊤)))
        (hy_unit.mul hx_unit.unit⁻¹.isUnit)
    let invR : Q ⟶ R_counter :=
      pullback.lift lamQ (xQ ≫ ιG false) (by
        rw [mkGm_pGm, Category.assoc, ιG_pG]; rfl)
    have hinvR_fst : invR ≫ pullback.fst pGm pG = lamQ := pullback.lift_fst _ _ _
    have hinvR_snd : invR ≫ pullback.snd pGm pG = xQ ≫ ιG false := pullback.lift_snd _ _ _
    have hinvR_s : invR ≫ s_counter = xQ := by
      rw [s_counter, ← Category.assoc, hinvR_snd, Category.assoc, ιG_πG, Category.comp_id]
    have hinvR_t : invR ≫ t_counter = yQ := by
      apply hom_ext_A1
      · rw [Category.assoc, t_counter_over, pR_counter, ← Category.assoc, hinvR_fst, mkGm_pGm]
        exact pullback.condition
      · rw [coordA1_comp, t_counter, coordA1_mkA1, map_mul, ← coordA1_comp, ← coordA1_comp,
          ← Category.assoc, hinvR_s, hinvR_fst, mkGm_jGm, coordA1_mkA1, mul_assoc]
        have hu : ((hx_unit.unit⁻¹ : (Γ(Q, ⊤))ˣ) : Γ(Q, ⊤)) * coordA1 xQ = 1 :=
          hx_unit.unit.inv_mul
        rw [hu, mul_one]
    let invMap : Q ⟶ R₀.toScheme :=
      IsOpenImmersion.lift R₀.ι invR (by
        rintro _ ⟨z, rfl⟩
        rw [Scheme.Opens.range_ι]
        change s_counter.base (invR.base z) ∈ U₀
        rw [← Scheme.Hom.comp_apply, hinvR_s]
        exact ((pullback.fst (U₀.ι ≫ pA1) (U₀.ι ≫ pA1)).base z).2)
    have hinvMap : invMap ≫ R₀.ι = invR := IsOpenImmersion.lift_fac R₀.ι invR _
    refine ⟨⟨invMap, ?_, ?_⟩⟩
    · have : Mono R₀.ι := inferInstance
      apply (cancel_mono R₀.ι).mp
      rw [Category.assoc, hinvMap, Category.id_comp]
      apply pullback_openCover_hom_ext R₀.ι
      intro i Z q m hqm
      have hxs : (q ≫ pullback.lift s₀ t₀ hst) ≫ xQ = m ≫ pullback.snd pGm pA1 := by
        show (q ≫ pullback.lift s₀ t₀ hst) ≫ pullback.fst _ _ ≫ U₀.ι = m ≫ pullback.snd pGm pA1
        rw [Category.assoc, pullback.lift_fst_assoc, hs₀, ← Category.assoc, hqm, Category.assoc,
          ιR_s]
      have hyt : (q ≫ pullback.lift s₀ t₀ hst) ≫ yQ = m ≫ scaleA1 := by
        show (q ≫ pullback.lift s₀ t₀ hst) ≫ pullback.snd _ _ ≫ U₀.ι = m ≫ scaleA1
        rw [Category.assoc, pullback.lift_snd_assoc, ht₀, ← Category.assoc, hqm, Category.assoc,
          ιR_t]
      have hmx_unit : IsUnit (coordA1 (m ≫ pullback.snd pGm pA1)) := by
        rw [← hxs]
        exact hU0_lift (q ≫ pullback.lift s₀ t₀ hst ≫ pullback.fst (U₀.ι ≫ pA1) (U₀.ι ≫ pA1))
      rw [hqm]
      have hL_eq : (q ≫ pullback.lift s₀ t₀ hst) ≫ invR = m ≫ ιR false := by
        apply pullback.hom_ext
        · rw [Category.assoc, hinvR_fst, Category.assoc m, ιR_fst]
          apply hom_ext_Gm
          · rw [Category.assoc, mkGm_pGm]
            change (q ≫ pullback.lift s₀ t₀ hst) ≫ xQ ≫ pA1 = m ≫ pullback.fst pGm pA1 ≫ pGm
            rw [← Category.assoc, hxs, Category.assoc, ← pullback.condition]
          · rw [Category.assoc, mkGm_jGm, coordA1_comp, coordA1_mkA1, map_mul,
              ← coordA1_comp, hyt, scaleA1, coordA1_comp, coordA1_mkA1, map_mul,
              ← coordA1_comp, ← coordA1_comp, mul_assoc]
            have hu : coordA1 (m ≫ pullback.snd pGm pA1) *
                (q ≫ pullback.lift s₀ t₀ hst).appTop.hom
                  ((hx_unit.unit⁻¹ : (Γ(Q, ⊤))ˣ) : Γ(Q, ⊤)) = 1 := by
              have h1 : coordA1 xQ * ((hx_unit.unit⁻¹ : (Γ(Q, ⊤))ˣ) : Γ(Q, ⊤)) = 1 :=
                hx_unit.unit.mul_inv
              have h2 := congrArg (q ≫ pullback.lift s₀ t₀ hst).appTop.hom h1
              rw [map_mul, map_one, ← coordA1_comp, hxs] at h2
              exact h2
            rw [hu, mul_one, Category.assoc]
        · rw [Category.assoc, hinvR_snd, Category.assoc m, ιR_snd, ← Category.assoc, hxs,
            Category.assoc]
      rw [← Category.assoc, hL_eq]
      cases i
      · rfl
      · exact ιR_eq_of_isUnit' m hmx_unit
    · apply pullback.hom_ext
      · have : Mono U₀.ι := inferInstance
        apply (cancel_mono U₀.ι).mp
        rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, hs₀, ← Category.assoc,
          hinvMap, hinvR_s, Category.id_comp]
      · have : Mono U₀.ι := inferInstance
        apply (cancel_mono U₀.ι).mp
        rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, ht₀, ← Category.assoc,
          hinvMap, hinvR_t, Category.id_comp]


/-! ## Part 4: Explicit `Hom0Obj G_counter P_counter (𝟙 Base)` and Non-Trivial Automorphism -/

noncomputable local instance instGradedRingP1 : GradedRing P1Grading := MvPolynomial.gradedAlgebra

noncomputable abbrev X0 : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
noncomputable abbrev X1 : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1

lemma hX0 : X0 ∈ P1Grading 1 := MvPolynomial.isHomogeneous_X ℂ 0
lemma hX1 : X1 ∈ P1Grading 1 := MvPolynomial.isHomogeneous_X ℂ 1

noncomputable abbrev R_W0 : CommRingCat.{0} :=
  CommRingCat.of (HomogeneousLocalization.Away P1Grading X0)

noncomputable abbrev R_W1 : CommRingCat.{0} :=
  CommRingCat.of (HomogeneousLocalization.Away P1Grading X1)

noncomputable abbrev W0 : Scheme.{0} := Spec R_W0
noncomputable abbrev W1 : Scheme.{0} := Spec R_W1

noncomputable def i0 : W0 ⟶ P1 := Proj.awayι P1Grading X0 hX0 Nat.zero_lt_one
noncomputable def i1 : W1 ⟶ P1 := Proj.awayι P1Grading X1 hX1 Nat.zero_lt_one

instance instIsOpenImmersion_i0 : IsOpenImmersion i0 := by unfold i0; infer_instance
instance instIsOpenImmersion_i1 : IsOpenImmersion i1 := by unfold i1; infer_instance

noncomputable abbrev chartW : Bool → Scheme.{0}
  | false => W0
  | true => W1

noncomputable abbrev chartι : ∀ b : Bool, chartW b ⟶ P1
  | false => i0
  | true => i1

lemma P1_covered_by_X0_X1 (x : P1) :
    x ∈ Proj.basicOpen P1Grading X0 ∨ x ∈ Proj.basicOpen P1Grading X1 := by
  by_contra h
  push Not at h
  have hx0 : X0 ∈ x.asHomogeneousIdeal.toIdeal := by
    by_contra h0
    exact h.1 ((Proj.mem_basicOpen P1Grading X0 x).mpr h0)
  have hx1 : X1 ∈ x.asHomogeneousIdeal.toIdeal := by
    by_contra h1
    exact h.2 ((Proj.mem_basicOpen P1Grading X1 x).mpr h1)
  apply x.not_irrelevant_le
  intro f hf
  have hg_mem : ∀ (I : Ideal (MvPolynomial (Fin 2) ℂ)),
      X0 ∈ I → X1 ∈ I → f - MvPolynomial.C (MvPolynomial.coeff 0 f) ∈ I := by
    intro I hI0 hI1
    have hsub : f - MvPolynomial.C (MvPolynomial.coeff 0 f) =
        ∑ d ∈ f.support.erase 0, MvPolynomial.monomial d (MvPolynomial.coeff d f) := by
      rw [sub_eq_iff_eq_add]
      by_cases h0 : (0 : Fin 2 →₀ ℕ) ∈ f.support
      · rw [← MvPolynomial.monomial_zero', add_comm,
          Finset.add_sum_erase f.support
            (fun d => MvPolynomial.monomial d (MvPolynomial.coeff d f)) h0]
        exact MvPolynomial.as_sum f
      · have hc0 : MvPolynomial.coeff (0 : Fin 2 →₀ ℕ) f = 0 := by
          by_contra hc
          exact h0 (MvPolynomial.mem_support_iff.mpr hc)
        rw [hc0, map_zero, add_zero, Finset.erase_eq_of_notMem h0]
        exact MvPolynomial.as_sum f
    rw [hsub]
    apply Ideal.sum_mem
    intro d hd
    have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
    have hex : ∃ k : Fin 2, 0 < d k := by
      by_contra hall
      push Not at hall
      apply hd0
      ext k
      exact Nat.eq_zero_of_le_zero (hall k)
    obtain ⟨k, hk⟩ := hex
    have hmem_k : MvPolynomial.X k ∈ I := by
      fin_cases k
      · exact hI0
      · exact hI1
    have hmul : MvPolynomial.monomial d (MvPolynomial.coeff d f) =
        MvPolynomial.monomial (d - Finsupp.single k 1) (MvPolynomial.coeff d f) *
          MvPolynomial.X k := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hk)]
    rw [hmul]
    exact I.mul_mem_left _ hmem_k
  have hg_irr : f - MvPolynomial.C (MvPolynomial.coeff 0 f) ∈
      (HomogeneousIdeal.irrelevant P1Grading).toIdeal :=
    hg_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem P1Grading Nat.zero_lt_one hX0)
      (HomogeneousIdeal.mem_irrelevant_of_mem P1Grading Nat.zero_lt_one hX1)
  have hc_irr : MvPolynomial.C (MvPolynomial.coeff 0 f) ∈
      HomogeneousIdeal.irrelevant P1Grading := by
    have hsub : f - (f - MvPolynomial.C (MvPolynomial.coeff 0 f)) =
        MvPolynomial.C (MvPolynomial.coeff 0 f) := sub_sub_cancel _ _
    change MvPolynomial.C (MvPolynomial.coeff 0 f) ∈ (HomogeneousIdeal.irrelevant P1Grading).toIdeal
    rw [← hsub]
    exact (HomogeneousIdeal.irrelevant P1Grading).toIdeal.sub_mem hf hg_irr
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_same P1Grading (MvPolynomial.isHomogeneous_C (Fin 2) _)] at hc_irr
  have hg_x := hg_mem x.asHomogeneousIdeal.toIdeal hx0 hx1
  rwa [hc_irr, sub_zero] at hg_x

noncomputable abbrev W_cov : P1.OpenCover where
  I₀ := Bool
  X := chartW
  f := chartι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun b => by cases b <;> infer_instance⟩
    rcases P1_covered_by_X0_X1 x with h0 | h1
    · rw [← Proj.opensRange_awayι P1Grading X0 hX0 Nat.zero_lt_one] at h0
      obtain ⟨y, hy⟩ := h0
      exact ⟨false, y, hy⟩
    · rw [← Proj.opensRange_awayι P1Grading X1 hX1 Nat.zero_lt_one] at h1
      obtain ⟨y, hy⟩ := h1
      exact ⟨true, y, hy⟩

noncomputable abbrev W_P1 : Scheme.{0} := ∐ chartW

noncomputable def p0_P1 : W_P1 ⟶ P1 := Sigma.desc chartι

noncomputable def eP1 : pullback pP1 (𝟙 Base) ≅ P1 :=
  asIso (pullback.fst pP1 (𝟙 Base))

lemma eP1_hom_pP1 : eP1.hom ≫ pP1 = pullback.snd pP1 (𝟙 Base) ≫ 𝟙 Base :=
  pullback.condition

noncomputable def p_P1 : W_P1 ⟶ pullback pP1 (𝟙 Base) := p0_P1 ≫ eP1.inv

lemma p_P1_pBase : p_P1 ≫ pullback.snd pP1 (𝟙 Base) ≫ 𝟙 Base = p0_P1 ≫ pP1 := by
  rw [p_P1, Category.assoc, ← eP1_hom_pP1, Iso.inv_hom_id_assoc]

instance instSmooth_p0_P1 : Smooth p0_P1 := by
  let _ : IsZariskiLocalAtSource (@Smooth.{0} : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  exact IsZariskiLocalAtSource.sigmaDesc (P := (@Smooth.{0} : MorphismProperty Scheme.{0}))
    (fun b => by cases b <;> dsimp [chartι] <;> infer_instance)

instance instSmooth_p_P1 : Smooth p_P1 := by
  unfold p_P1; infer_instance

instance instSurjective_p0_P1 : Surjective p0_P1 := by
  constructor
  intro x
  obtain ⟨b, y, hy⟩ := W_cov.exists_eq x
  refine ⟨(Sigma.ι chartW b).base y, ?_⟩
  rw [← Scheme.Hom.comp_apply, p0_P1, Sigma.ι_desc]
  exact hy

instance instSurjective_p_P1 : Surjective p_P1 := by
  unfold p_P1; infer_instance

/-- Ring hom `ℂ →+* Away P1Grading X0` and `u0 : W0 ⟶ A1` sending `X ↦ X1 / X0`. -/
noncomputable def C_to_Away0 : ℂ →+* HomogeneousLocalization.Away P1Grading X0 :=
  (algebraMap ↥(P1Grading 0) (HomogeneousLocalization.Away P1Grading X0)).comp degreeZeroHom

noncomputable def C_to_Away1 : ℂ →+* HomogeneousLocalization.Away P1Grading X1 :=
  (algebraMap ↥(P1Grading 0) (HomogeneousLocalization.Away P1Grading X1)).comp degreeZeroHom

lemma i0_pP1 : i0 ≫ pP1 = Spec.map (CommRingCat.ofHom C_to_Away0) := by
  unfold i0 pP1 C_to_Away0
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

lemma i1_pP1 : i1 ≫ pP1 = Spec.map (CommRingCat.ofHom C_to_Away1) := by
  unfold i1 pP1 C_to_Away1
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

noncomputable abbrev t0_elem : HomogeneousLocalization.Away P1Grading X0 :=
  HomogeneousLocalization.Away.isLocalizationElem hX0 hX1

noncomputable def u0 : W0 ⟶ A1 :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom C_to_Away0 t0_elem))

noncomputable def u1 : W1 ⟶ A1 :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom C_to_Away1 1))

lemma u0_over : u0 ≫ pA1 = i0 ≫ pP1 := by
  rw [i0_pP1]
  unfold u0 pA1
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext c
  simp

lemma u1_over : u1 ≫ pA1 = i1 ≫ pP1 := by
  rw [i1_pP1]
  unfold u1 pA1
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext c
  simp

lemma coordA1_u1 : coordA1 u1 = 1 := by
  unfold coordA1 u1
  rw [appTop_SpecMap_inv]
  change (Scheme.ΓSpecIso R_W1).inv.hom ((Polynomial.eval₂RingHom C_to_Away1 1) Polynomial.X) = 1
  simp

lemma u0_preimage_jGm :
    u0 ⁻¹ᵁ jGm.opensRange = PrimeSpectrum.basicOpen t0_elem := by
  have hrange : jGm.opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℂ) :=
    Scheme.Hom.opensRange_localizationAway (R := R_A1) Polynomial.X
  rw [hrange]
  ext p
  change (Polynomial.eval₂RingHom C_to_Away0 t0_elem) Polynomial.X ∉ p.asIdeal ↔
    t0_elem ∉ p.asIdeal
  simp

lemma isUnit_u0_on_overlap {Z : Scheme.{0}} (w0 : Z ⟶ W0) (w1 : Z ⟶ W1)
    (h : w0 ≫ i0 = w1 ≫ i1) :
    IsUnit (coordA1 (w0 ≫ u0)) := by
  have hmem : ∀ z : Z, (w0 ≫ u0).base z ∈ jGm.opensRange := by
    intro z
    change w0.base z ∈ u0 ⁻¹ᵁ jGm.opensRange
    rw [u0_preimage_jGm]
    have hpre := Proj.awayι_preimage_basicOpen P1Grading hX0 Nat.zero_lt_one hX1 Nat.zero_lt_one
    rw [← hpre]
    change i0.base (w0.base z) ∈ Proj.basicOpen P1Grading X1
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply,
      ← Proj.opensRange_awayι P1Grading X1 hX1 Nat.zero_lt_one]
    exact ⟨w1.base z, rfl⟩
  let g : Z ⟶ Gm := IsOpenImmersion.lift jGm (w0 ≫ u0) (by
    rintro _ ⟨z, rfl⟩; exact hmem z)
  have hg : g ≫ jGm = w0 ≫ u0 := IsOpenImmersion.lift_fac jGm _ _
  rw [← hg]
  exact isUnit_coordA1_jGm g

noncomputable abbrev chartU : ∀ b : Bool, chartW b ⟶ A1
  | false => u0
  | true => u1

noncomputable def u_P1 : W_P1 ⟶ A1 := Sigma.desc chartU

lemma u_P1_over : u_P1 ≫ pA1 = p_P1 ≫ pullback.snd pP1 (𝟙 Base) ≫ 𝟙 Base := by
  rw [p_P1_pBase]
  apply Sigma.hom_ext
  intro b
  rw [← Category.assoc, u_P1, Sigma.ι_desc, ← Category.assoc, p0_P1, Sigma.ι_desc]
  cases b
  · exact u0_over
  · exact u1_over

/-- 4-chart disjoint open cover of `pullback p_P1 p_P1` by
`Pab a b = pullback (chartι a) (chartι b)`. -/
noncomputable abbrev Pab (a b : Bool) : Scheme.{0} := pullback (chartι a) (chartι b)

noncomputable def ιPab (a b : Bool) : Pab a b ⟶ pullback p_P1 p_P1 :=
  pullback.lift
    (pullback.fst (chartι a) (chartι b) ≫ Sigma.ι chartW a)
    (pullback.snd (chartι a) (chartι b) ≫ Sigma.ι chartW b)
    (by
      unfold p_P1 p0_P1
      rw [Category.assoc, ← Category.assoc (Sigma.ι chartW a), Sigma.ι_desc,
        Category.assoc, ← Category.assoc (Sigma.ι chartW b), Sigma.ι_desc,
        ← Category.assoc, ← Category.assoc, pullback.condition])

lemma ιPab_fst (a b : Bool) :
    ιPab a b ≫ pullback.fst p_P1 p_P1 = pullback.fst (chartι a) (chartι b) ≫ Sigma.ι chartW a :=
  pullback.lift_fst _ _ _

lemma ιPab_snd (a b : Bool) :
    ιPab a b ≫ pullback.snd p_P1 p_P1 = pullback.snd (chartι a) (chartι b) ≫ Sigma.ι chartW b :=
  pullback.lift_snd _ _ _

noncomputable abbrev pA_aux (a : Bool) :
    pullback (pullback.fst p_P1 p_P1) (Sigma.ι chartW a) ⟶ W_P1 :=
  pullback.fst (pullback.fst p_P1 p_P1) (Sigma.ι chartW a) ≫ pullback.snd p_P1 p_P1

/-- `ιPab a b` is isomorphic to the double base change of the open immersions
`Sigma.ι chartW a, b`. -/
noncomputable def Pab_iso (a b : Bool) :
    Pab a b ≅ pullback (pA_aux a) (Sigma.ι chartW b) where
  hom :=
    pullback.lift
      (pullback.lift (ιPab a b) (pullback.fst (chartι a) (chartι b)) (ιPab_fst a b))
      (pullback.snd (chartι a) (chartι b))
      (by rw [pA_aux, pullback.lift_fst_assoc, ιPab_snd])
  inv :=
    pullback.lift
      (pullback.fst (pA_aux a) (Sigma.ι chartW b) ≫
        pullback.snd (pullback.fst p_P1 p_P1) (Sigma.ι chartW a))
      (pullback.snd (pA_aux a) (Sigma.ι chartW b))
      (by
        apply (cancel_mono eP1.inv).mp
        have hL : (pullback.fst (pA_aux a) (Sigma.ι chartW b) ≫
            pullback.snd (pullback.fst p_P1 p_P1) (Sigma.ι chartW a)) ≫ chartι a ≫ eP1.inv =
            (pullback.fst (pA_aux a) (Sigma.ι chartW b) ≫
              pullback.fst (pullback.fst p_P1 p_P1) (Sigma.ι chartW a)) ≫
              pullback.fst p_P1 p_P1 ≫ p_P1 := by
          rw [Category.assoc, Category.assoc, ← show Sigma.ι chartW a ≫ p_P1 = chartι a ≫ eP1.inv by
            rw [p_P1, ← Category.assoc, p0_P1, Sigma.ι_desc],
            ← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc]
        have hR : pullback.snd (pA_aux a) (Sigma.ι chartW b) ≫ chartι b ≫ eP1.inv =
            (pullback.fst (pA_aux a) (Sigma.ι chartW b) ≫
              pullback.fst (pullback.fst p_P1 p_P1) (Sigma.ι chartW a)) ≫
              pullback.snd p_P1 p_P1 ≫ p_P1 := by
          rw [← show Sigma.ι chartW b ≫ p_P1 = chartι b ≫ eP1.inv by
            rw [p_P1, ← Category.assoc, p0_P1, Sigma.ι_desc],
            ← Category.assoc (pullback.snd _ _), ← pullback.condition, pA_aux, Category.assoc,
            Category.assoc, ← Category.assoc]
        rw [Category.assoc, hL, Category.assoc (pullback.snd _ _), hR, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [Category.assoc, Category.id_comp]
          rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, ιPab_fst,
            pullback.lift_fst_assoc, Category.assoc, ← pullback.condition]
        · simp only [Category.assoc, Category.id_comp]
          rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, ιPab_snd,
            pullback.lift_snd_assoc, ← pullback.condition, pA_aux]
      · simp only [Category.assoc, Category.id_comp]
        rw [pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_fst]
    · simp only [Category.assoc, Category.id_comp]
      rw [pullback.lift_snd, pullback.lift_snd]

instance instIsOpenImmersion_ιPab (a b : Bool) : IsOpenImmersion (ιPab a b) := by
  have h : ιPab a b = (Pab_iso a b).hom ≫
      pullback.fst (pA_aux a) (Sigma.ι chartW b) ≫
        pullback.fst (pullback.fst p_P1 p_P1) (Sigma.ι chartW a) := by
    dsimp [Pab_iso]
    rw [pullback.lift_fst_assoc, pullback.lift_fst]
  rw [h]
  infer_instance

lemma sigma_jointly_surj (x : W_P1) :
    ∃ (b : Bool) (y : chartW b), (Sigma.ι chartW b).base y = x := by
  obtain ⟨⟨b, y⟩, rfl⟩ := (AlgebraicGeometry.sigmaMk chartW).surjective x
  exact ⟨b, y, (AlgebraicGeometry.sigmaMk_mk chartW b y).symm⟩

noncomputable abbrev Pab_openCover : (pullback p_P1 p_P1).OpenCover where
  I₀ := Bool × Bool
  X p := Pab p.1 p.2
  f p := ιPab p.1 p.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨a, y₁, hy₁⟩ := sigma_jointly_surj ((pullback.fst p_P1 p_P1).base x)
    obtain ⟨b, y₂, hy₂⟩ := sigma_jointly_surj ((pullback.snd p_P1 p_P1).base x)
    have hEq : (chartι a).base y₁ = (chartι b).base y₂ := by
      have h1 : (Sigma.ι chartW a ≫ p_P1).base y₁ = (Sigma.ι chartW b ≫ p_P1).base y₂ := by
        rw [Scheme.Hom.comp_apply, hy₁, Scheme.Hom.comp_apply, hy₂,
          ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
      have h2 : (chartι a ≫ eP1.inv).base y₁ = (chartι b ≫ eP1.inv).base y₂ := by
        simpa only [p_P1, p0_P1, ← Category.assoc, Sigma.ι_desc] using h1
      have h3 := congrArg eP1.hom.base h2
      simpa only [← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id,
        Category.comp_id] using h3
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback y₁ y₂ hEq
    refine ⟨(a, b), z, ?_⟩
    -- Prove ιPab a b z = x via Pab_iso!
    obtain ⟨u, hu1, hu2⟩ := Scheme.Pullback.exists_preimage_pullback x y₁ hy₁.symm
    have hv_eq : (pA_aux a).base u = (Sigma.ι chartW b).base y₂ := by
      rw [pA_aux, Scheme.Hom.comp_apply, hu1, hy₂]
    obtain ⟨v, hv1, hv2⟩ := Scheme.Pullback.exists_preimage_pullback u y₂ hv_eq
    have hinv : ((Pab_iso a b).inv).base v = z := by
      have hfst : (pullback.fst (chartι a) (chartι b)).base (((Pab_iso a b).inv).base v) = y₁ := by
        have hcomp : (Pab_iso a b).inv ≫ pullback.fst (chartι a) (chartι b) =
            pullback.fst (pA_aux a) (Sigma.ι chartW b) ≫
              pullback.snd (pullback.fst p_P1 p_P1) (Sigma.ι chartW a) :=
          pullback.lift_fst _ _ _
        rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply, hv1, hu2]
      have : IsOpenImmersion (chartι b) := by cases b <;> dsimp [chartι] <;> infer_instance
      have : IsOpenImmersion (pullback.fst (chartι a) (chartι b)) := inferInstance
      exact this.base_open.injective (hfst.trans hz1.symm)
    have hfac : (Pab_iso a b).inv ≫ ιPab a b =
        pullback.fst (pA_aux a) (Sigma.ι chartW b) ≫
          pullback.fst (pullback.fst p_P1 p_P1) (Sigma.ι chartW a) := by
      rw [Iso.inv_comp_eq]
      dsimp [Pab_iso]
      rw [pullback.lift_fst_assoc, pullback.lift_fst]
    have hpt := congrArg (fun m => m.base v) hfac
    rw [Scheme.Hom.comp_apply, hinv, Scheme.Hom.comp_apply, hv1, hu1] at hpt
    exact hpt

/-- Uniform transition chart `rChart a b : Pab a b ⟶ R_chart`. -/
noncomputable def rChart : ∀ a b : Bool, Pab a b ⟶ R_chart
  | false, false => pullback.fst i0 i0 ≫ u0 ≫ eChart
  | true, true => pullback.fst i1 i1 ≫ u1 ≫ eChart
  | false, true =>
      let hu := isUnit_u0_on_overlap (pullback.fst i0 i1) (pullback.snd i0 i1) pullback.condition
      pullback.lift
        (mkGm (pullback.fst i0 i1 ≫ u0 ≫ pA1)
          ((hu.unit⁻¹ : (Γ(Pab false true, ⊤))ˣ) : Γ(Pab false true, ⊤))
          hu.unit⁻¹.isUnit)
        (pullback.fst i0 i1 ≫ u0)
        (by rw [mkGm_pGm, Category.assoc])
  | true, false =>
      let hu := isUnit_u0_on_overlap (pullback.snd i1 i0) (pullback.fst i1 i0)
        pullback.condition.symm
      pullback.lift
        (mkGm (pullback.fst i1 i0 ≫ u1 ≫ pA1) (coordA1 (pullback.snd i1 i0 ≫ u0)) hu)
        (pullback.fst i1 i0 ≫ u1)
        (by rw [mkGm_pGm, Category.assoc])

lemma rChart_s (a b : Bool) :
    rChart a b ≫ pullback.snd pGm pA1 = pullback.fst (chartι a) (chartι b) ≫ chartU a := by
  cases a <;> cases b
  · dsimp [rChart, chartι, chartU]
    rw [Category.assoc, Category.assoc, eChart, pullback.lift_snd, Category.comp_id]
  · dsimp [rChart, chartι, chartU]
    rw [pullback.lift_snd]
  · dsimp [rChart, chartι, chartU]
    rw [pullback.lift_snd]
  · dsimp [rChart, chartι, chartU]
    rw [Category.assoc, Category.assoc, eChart, pullback.lift_snd, Category.comp_id]

lemma rChart_t (a b : Bool) :
    rChart a b ≫ scaleA1 = pullback.snd (chartι a) (chartι b) ≫ chartU b := by
  have he : eChart ≫ scaleA1 = 𝟙 A1 := by
    have := congrArg (· ≫ t_counter) e_counter_eq
    rw [e_counter_t, Category.assoc, ιR_t] at this
    exact this.symm
  cases a <;> cases b
  · dsimp [rChart, chartι, chartU]
    have hfst : pullback.fst i0 i0 = pullback.snd i0 i0 := (cancel_mono i0).mp pullback.condition
    rw [Category.assoc, Category.assoc, he, Category.comp_id, hfst]
  · dsimp [rChart, chartι, chartU]
    apply hom_ext_A1
    · rw [Category.assoc, scaleA1, mkA1_pA1, pR_chart, ← Category.assoc, pullback.lift_fst,
        mkGm_pGm, Category.assoc, u0_over, u1_over, ← Category.assoc, ← Category.assoc,
        pullback.condition]
    · rw [coordA1_comp, scaleA1, coordA1_mkA1, map_mul, ← coordA1_comp, ← coordA1_comp,
        ← Category.assoc, pullback.lift_fst, pullback.lift_snd, mkGm_jGm, coordA1_mkA1,
        coordA1_comp (pullback.snd i0 i1) u1, coordA1_u1, map_one]
      exact (isUnit_u0_on_overlap (pullback.fst i0 i1) (pullback.snd i0 i1)
        pullback.condition).unit.inv_mul
  · dsimp [rChart, chartι, chartU]
    apply hom_ext_A1
    · rw [Category.assoc, scaleA1, mkA1_pA1, pR_chart, ← Category.assoc, pullback.lift_fst,
        mkGm_pGm, Category.assoc, u1_over, u0_over, ← Category.assoc, ← Category.assoc,
        pullback.condition]
    · rw [coordA1_comp, scaleA1, coordA1_mkA1, map_mul, ← coordA1_comp, ← coordA1_comp,
        ← Category.assoc, pullback.lift_fst, pullback.lift_snd, mkGm_jGm, coordA1_mkA1,
        coordA1_comp (pullback.fst i1 i0) u1, coordA1_u1, map_one, mul_one]
  · dsimp [rChart, chartι, chartU]
    have hfst : pullback.fst i1 i1 = pullback.snd i1 i1 := (cancel_mono i1).mp pullback.condition
    rw [Category.assoc, Category.assoc, he, Category.comp_id, hfst]

lemma hom_ext_of_isEmpty {X Y : Scheme.{0}} [IsEmpty X] (f g : X ⟶ Y) : f = g := by
  obtain ⟨h⟩ := (AlgebraicGeometry.isInitial_iff_isEmpty (X := X)).mpr ‹IsEmpty X›
  exact h.hom_ext f g

lemma r_P1_glue (p₁ p₂ : Bool × Bool) :
    pullback.fst (ιPab p₁.1 p₁.2) (ιPab p₂.1 p₂.2) ≫ rChart p₁.1 p₁.2 ≫ ιR false =
      pullback.snd (ιPab p₁.1 p₁.2) (ιPab p₂.1 p₂.2) ≫ rChart p₂.1 p₂.2 ≫ ιR false := by
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  by_cases h : (a₁, b₁) = (a₂, b₂)
  · cases h
    have : Mono (ιPab a₁ b₁) := inferInstance
    rw [(cancel_mono (ιPab a₁ b₁)).mp pullback.condition]
  · have hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
      by_contra hall
      push Not at hall
      exact h (Prod.ext hall.1 hall.2)
    have hEmpty : IsEmpty (↥(pullback (ιPab a₁ b₁) (ιPab a₂ b₂))) := by
      rcases hne with ha | hb
      · exact AlgebraicGeometry.isEmpty_of_commSq_sigmaι_of_ne (g := chartW)
          (a := pullback.fst (ιPab a₁ b₁) (ιPab a₂ b₂) ≫ pullback.fst (chartι a₁) (chartι b₁))
          (b := pullback.snd (ιPab a₁ b₁) (ιPab a₂ b₂) ≫ pullback.fst (chartι a₂) (chartι b₂))
          ⟨by
            rw [Category.assoc, ← ιPab_fst, Category.assoc, ← ιPab_fst,
              ← Category.assoc, pullback.condition, Category.assoc]⟩
          ha
      · exact AlgebraicGeometry.isEmpty_of_commSq_sigmaι_of_ne (g := chartW)
          (a := pullback.fst (ιPab a₁ b₁) (ιPab a₂ b₂) ≫ pullback.snd (chartι a₁) (chartι b₁))
          (b := pullback.snd (ιPab a₁ b₁) (ιPab a₂ b₂) ≫ pullback.snd (chartι a₂) (chartι b₂))
          ⟨by
            rw [Category.assoc, ← ιPab_snd, Category.assoc, ← ιPab_snd,
              ← Category.assoc, pullback.condition, Category.assoc]⟩
          hb
    exact hom_ext_of_isEmpty _ _

noncomputable def r_P1 : pullback p_P1 p_P1 ⟶ R_counter :=
  Pab_openCover.glueMorphisms (fun p : Bool × Bool => rChart p.1 p.2 ≫ ιR false) r_P1_glue

lemma ιPab_r_P1 (a b : Bool) : ιPab a b ≫ r_P1 = rChart a b ≫ ιR false :=
  Pab_openCover.ι_glueMorphisms _ _ (a, b)

lemma r_P1_s : r_P1 ≫ s_counter = pullback.fst p_P1 p_P1 ≫ u_P1 := by
  apply Pab_openCover.hom_ext
  rintro ⟨a, b⟩
  show ιPab a b ≫ r_P1 ≫ s_counter = ιPab a b ≫ pullback.fst p_P1 p_P1 ≫ u_P1
  rw [← Category.assoc, ιPab_r_P1, Category.assoc, ιR_s, rChart_s,
    ← Category.assoc, ιPab_fst, Category.assoc, u_P1, Sigma.ι_desc]

lemma r_P1_t : r_P1 ≫ t_counter = pullback.snd p_P1 p_P1 ≫ u_P1 := by
  apply Pab_openCover.hom_ext
  rintro ⟨a, b⟩
  show ιPab a b ≫ r_P1 ≫ t_counter = ιPab a b ≫ pullback.snd p_P1 p_P1 ≫ u_P1
  rw [← Category.assoc, ιPab_r_P1, Category.assoc, ιR_t, rChart_t,
    ← Category.assoc, ιPab_snd, Category.assoc, u_P1, Sigma.ι_desc]

/-- Pullback of `Sigma.ι chartW` along any morphism `w : Z ⟶ W_P1`. -/
noncomputable def pullbackSigma_openCover {Z : Scheme.{0}} (w : Z ⟶ W_P1) : Z.OpenCover where
  I₀ := Bool
  X b := pullback w (Sigma.ι chartW b)
  f b := pullback.fst w (Sigma.ι chartW b)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z => ?_, fun _ => inferInstance⟩
    obtain ⟨b, y, hy⟩ := sigma_jointly_surj (w.base z)
    obtain ⟨u, hu1, _⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
    exact ⟨b, u, hu1⟩

lemma pullbackSigma_hom_ext {Z Y : Scheme.{0}} (w : Z ⟶ W_P1) (f₁ f₂ : Z ⟶ Y)
    (H : ∀ (b : Bool) (Z' : Scheme.{0}) (q : Z' ⟶ Z) (v : Z' ⟶ chartW b),
      q ≫ w = v ≫ Sigma.ι chartW b → q ≫ f₁ = q ≫ f₂) :
    f₁ = f₂ := by
  apply (pullbackSigma_openCover w).hom_ext
  intro (b : Bool)
  exact H b _ (pullback.fst w (Sigma.ι chartW b)) (pullback.snd w (Sigma.ι chartW b))
    pullback.condition

lemma lift_r_P1_chart {Z : Scheme.{0}} {a b : Bool}
    (v₁ : Z ⟶ chartW a) (v₂ : Z ⟶ chartW b)
    (h : (v₁ ≫ Sigma.ι chartW a) ≫ p_P1 = (v₂ ≫ Sigma.ι chartW b) ≫ p_P1) :
    pullback.lift (v₁ ≫ Sigma.ι chartW a) (v₂ ≫ Sigma.ι chartW b) h ≫ r_P1 =
      (pullback.lift v₁ v₂ (by
        apply (cancel_mono eP1.inv).mp
        simpa only [p_P1, p0_P1, Category.assoc, ← Category.assoc (Sigma.ι chartW _),
          Sigma.ι_desc] using h) ≫ rChart a b) ≫ ιR false := by
  have h12 : v₁ ≫ chartι a = v₂ ≫ chartι b := by
    apply (cancel_mono eP1.inv).mp
    simpa only [p_P1, p0_P1, Category.assoc, ← Category.assoc (Sigma.ι chartW _),
      Sigma.ι_desc] using h
  have hfac : pullback.lift (v₁ ≫ Sigma.ι chartW a) (v₂ ≫ Sigma.ι chartW b) h =
      pullback.lift v₁ v₂ h12 ≫ ιPab a b := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, ιPab_fst, pullback.lift_fst_assoc]
    · rw [pullback.lift_snd, Category.assoc, ιPab_snd, pullback.lift_snd_assoc]
  rw [hfac, Category.assoc, ιPab_r_P1, Category.assoc]

lemma r_P1_cocycle {Z : Scheme.{0}} (w₁ w₂ w₃ : Z ⟶ W_P1)
    (h₁₂ : w₁ ≫ p_P1 = w₂ ≫ p_P1) (h₂₃ : w₂ ≫ p_P1 = w₃ ≫ p_P1) (h₁₃ : w₁ ≫ p_P1 = w₃ ≫ p_P1)
    (hc : (pullback.lift w₂ w₃ h₂₃ ≫ r_P1) ≫ s_counter =
      (pullback.lift w₁ w₂ h₁₂ ≫ r_P1) ≫ t_counter) :
    pullback.lift (pullback.lift w₂ w₃ h₂₃ ≫ r_P1) (pullback.lift w₁ w₂ h₁₂ ≫ r_P1) hc ≫
        comp_counter =
      pullback.lift w₁ w₃ h₁₃ ≫ r_P1 := by
  apply pullbackSigma_hom_ext w₁
  intro a Z₁ q₁ v₁ hq₁
  apply pullbackSigma_hom_ext (q₁ ≫ w₂)
  intro b Z₂ q₂ v₂ hq₂
  apply pullbackSigma_hom_ext (q₂ ≫ q₁ ≫ w₃)
  intro c Z₃ q₃ v₃ hq₃
  let q : Z₃ ⟶ Z := q₃ ≫ q₂ ≫ q₁
  let u₁ : Z₃ ⟶ chartW a := q₃ ≫ q₂ ≫ v₁
  let u₂ : Z₃ ⟶ chartW b := q₃ ≫ v₂
  let u₃ : Z₃ ⟶ chartW c := v₃
  have hu₁ : q ≫ w₁ = u₁ ≫ Sigma.ι chartW a := by
    show (q₃ ≫ q₂ ≫ q₁) ≫ w₁ = (q₃ ≫ q₂ ≫ v₁) ≫ Sigma.ι chartW a
    simp only [Category.assoc, hq₁]
  have hu₂ : q ≫ w₂ = u₂ ≫ Sigma.ι chartW b := by
    show (q₃ ≫ q₂ ≫ q₁) ≫ w₂ = (q₃ ≫ v₂) ≫ Sigma.ι chartW b
    simp only [Category.assoc, hq₂]
  have hu₃ : q ≫ w₃ = u₃ ≫ Sigma.ι chartW c := by
    show (q₃ ≫ q₂ ≫ q₁) ≫ w₃ = v₃ ≫ Sigma.ι chartW c
    simpa only [Category.assoc] using hq₃
  have h12' : u₁ ≫ chartι a = u₂ ≫ chartι b := by
    apply (cancel_mono eP1.inv).mp
    have := congrArg (q ≫ ·) h₁₂
    rw [← Category.assoc, hu₁, ← Category.assoc, hu₂] at this
    simpa only [p_P1, p0_P1, Category.assoc, ← Category.assoc (Sigma.ι chartW _),
      Sigma.ι_desc] using this
  have h23' : u₂ ≫ chartι b = u₃ ≫ chartι c := by
    apply (cancel_mono eP1.inv).mp
    have := congrArg (q ≫ ·) h₂₃
    rw [← Category.assoc, hu₂, ← Category.assoc, hu₃] at this
    simpa only [p_P1, p0_P1, Category.assoc, ← Category.assoc (Sigma.ι chartW _),
      Sigma.ι_desc] using this
  have h13' : u₁ ≫ chartι a = u₃ ≫ chartι c := h12'.trans h23'
  let m₁₂ : Z₃ ⟶ R_chart := pullback.lift u₁ u₂ h12' ≫ rChart a b
  let m₂₃ : Z₃ ⟶ R_chart := pullback.lift u₂ u₃ h23' ≫ rChart b c
  let m₁₃ : Z₃ ⟶ R_chart := pullback.lift u₁ u₃ h13' ≫ rChart a c
  have hq12 : q ≫ pullback.lift w₁ w₂ h₁₂ ≫ r_P1 = m₁₂ ≫ ιR false := by
    have hp : (u₁ ≫ Sigma.ι chartW a) ≫ p_P1 = (u₂ ≫ Sigma.ι chartW b) ≫ p_P1 := by
      rw [← hu₁, ← hu₂, Category.assoc q, Category.assoc q, h₁₂]
    have hEq : q ≫ pullback.lift w₁ w₂ h₁₂ =
        pullback.lift (u₁ ≫ Sigma.ι chartW a) (u₂ ≫ Sigma.ι chartW b) hp := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hu₁]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hu₂]
    rw [← Category.assoc, hEq, lift_r_P1_chart]
  have hq23 : q ≫ pullback.lift w₂ w₃ h₂₃ ≫ r_P1 = m₂₃ ≫ ιR false := by
    have hp : (u₂ ≫ Sigma.ι chartW b) ≫ p_P1 = (u₃ ≫ Sigma.ι chartW c) ≫ p_P1 := by
      rw [← hu₂, ← hu₃, Category.assoc q, Category.assoc q, h₂₃]
    have hEq : q ≫ pullback.lift w₂ w₃ h₂₃ =
        pullback.lift (u₂ ≫ Sigma.ι chartW b) (u₃ ≫ Sigma.ι chartW c) hp := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hu₂]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hu₃]
    rw [← Category.assoc, hEq, lift_r_P1_chart]
  have hq13 : q ≫ pullback.lift w₁ w₃ h₁₃ ≫ r_P1 = m₁₃ ≫ ιR false := by
    have hp : (u₁ ≫ Sigma.ι chartW a) ≫ p_P1 = (u₃ ≫ Sigma.ι chartW c) ≫ p_P1 := by
      rw [← hu₁, ← hu₃, Category.assoc q, Category.assoc q, h₁₃]
    have hEq : q ≫ pullback.lift w₁ w₃ h₁₃ =
        pullback.lift (u₁ ≫ Sigma.ι chartW a) (u₃ ≫ Sigma.ι chartW c) hp := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hu₁]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hu₃]
    rw [← Category.assoc, hEq, lift_r_P1_chart]
  have hqL : q₃ ≫ q₂ ≫ q₁ ≫ pullback.lift (pullback.lift w₂ w₃ h₂₃ ≫ r_P1)
      (pullback.lift w₁ w₂ h₁₂ ≫ r_P1) hc ≫ comp_counter =
      compChart m₂₃ m₁₂ ≫ ιR false := by
    have hcm : (m₂₃ ≫ ιR false) ≫ s_counter = (m₁₂ ≫ ιR false) ≫ t_counter := by
      rw [← hq23, ← hq12, Category.assoc q, Category.assoc q, hc]
    have hEq : q ≫ pullback.lift (pullback.lift w₂ w₃ h₂₃ ≫ r_P1)
        (pullback.lift w₁ w₂ h₁₂ ≫ r_P1) hc =
        pullback.lift (m₂₃ ≫ ιR false) (m₁₂ ≫ ιR false) hcm := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hq23]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hq12]
    calc q₃ ≫ q₂ ≫ q₁ ≫ pullback.lift (pullback.lift w₂ w₃ h₂₃ ≫ r_P1)
          (pullback.lift w₁ w₂ h₁₂ ≫ r_P1) hc ≫ comp_counter
        = (q ≫ pullback.lift (pullback.lift w₂ w₃ h₂₃ ≫ r_P1)
            (pullback.lift w₁ w₂ h₁₂ ≫ r_P1) hc) ≫ comp_counter := by
          simp only [q, Category.assoc]
      _ = compChart m₂₃ m₁₂ ≫ ιR false := by
          rw [hEq, lift_ιR_comp, Bool.false_xor]
  have hqR : q₃ ≫ q₂ ≫ q₁ ≫ pullback.lift w₁ w₃ h₁₃ ≫ r_P1 = m₁₃ ≫ ιR false := by
    calc q₃ ≫ q₂ ≫ q₁ ≫ pullback.lift w₁ w₃ h₁₃ ≫ r_P1
        = q ≫ pullback.lift w₁ w₃ h₁₃ ≫ r_P1 := by simp only [q, Category.assoc]
      _ = m₁₃ ≫ ιR false := hq13
  rw [hqL, hqR]
  congr 1
  -- Prove compChart m₂₃ m₁₂ = m₁₃ in R_chart by case split on a, b, c : Bool!
  have hsnd_eq : compChart m₂₃ m₁₂ ≫ pullback.snd pGm pA1 = m₁₃ ≫ pullback.snd pGm pA1 := by
    rw [compChart_snd]
    dsimp only [m₁₂, m₁₃]
    rw [Category.assoc (pullback.lift u₁ u₂ h12'), rChart_s, ← Category.assoc, pullback.lift_fst,
      Category.assoc (pullback.lift u₁ u₃ h13'), rChart_s, ← Category.assoc, pullback.lift_fst]
  apply pullback.hom_ext _ hsnd_eq
  rw [compChart_fst]
  apply hom_ext_Gm
  · rw [mkGm_pGm, pR_chart, pullback.condition, ← Category.assoc,
      ← compChart_snd m₂₃ m₁₂, hsnd_eq, Category.assoc, ← pullback.condition]
    simp only [m₁₃, Category.assoc]
  · rw [mkGm_jGm, coordA1_mkA1]
    have hcoord_ff : ∀ (v₁' v₂' : Z₃ ⟶ W0) (hh : v₁' ≫ i0 = v₂' ≫ i0),
        coordA1 (((pullback.lift v₁' v₂' hh ≫ rChart false false) ≫
          pullback.fst pGm pA1) ≫ jGm) = 1 := by
      intro v₁' v₂' hh
      dsimp [rChart, eChart]
      simp only [Category.assoc]
      rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, mkGm_jGm, coordA1_comp, coordA1_comp,
        coordA1_mkA1, map_one, map_one]
    have hcoord_tt : ∀ (v₁' v₂' : Z₃ ⟶ W1) (hh : v₁' ≫ i1 = v₂' ≫ i1),
        coordA1 (((pullback.lift v₁' v₂' hh ≫ rChart true true) ≫
          pullback.fst pGm pA1) ≫ jGm) = 1 := by
      intro v₁' v₂' hh
      dsimp [rChart, eChart]
      simp only [Category.assoc]
      rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, mkGm_jGm, coordA1_comp, coordA1_comp,
        coordA1_mkA1, map_one, map_one]
    have hcoord_tf : ∀ (v₁' : Z₃ ⟶ W1) (v₂' : Z₃ ⟶ W0) (hh : v₁' ≫ i1 = v₂' ≫ i0),
        coordA1 (((pullback.lift v₁' v₂' hh ≫ rChart true false) ≫ pullback.fst pGm pA1) ≫ jGm) =
          coordA1 (v₂' ≫ u0) := by
      intro v₁' v₂' hh
      dsimp [rChart]
      simp only [Category.assoc]
      rw [pullback.lift_fst_assoc, mkGm_jGm, coordA1_comp, coordA1_mkA1, ← coordA1_comp,
        pullback.lift_snd_assoc]
    have hcoord_ft : ∀ (v₁' : Z₃ ⟶ W0) (v₂' : Z₃ ⟶ W1) (hh : v₁' ≫ i0 = v₂' ≫ i1),
        coordA1 (((pullback.lift v₁' v₂' hh ≫ rChart false true) ≫ pullback.fst pGm pA1) ≫ jGm) *
          coordA1 (v₁' ≫ u0) = 1 := by
      intro v₁' v₂' hh
      dsimp [rChart]
      simp only [Category.assoc]
      rw [pullback.lift_fst_assoc, mkGm_jGm, coordA1_comp, coordA1_mkA1]
      have hu := (isUnit_u0_on_overlap (pullback.fst i0 i1) (pullback.snd i0 i1)
        pullback.condition).unit.inv_mul
      rw [IsUnit.unit_spec] at hu
      have hm := congrArg (pullback.lift v₁' v₂' hh).appTop.hom hu
      rw [map_mul, map_one, ← coordA1_comp, pullback.lift_fst_assoc] at hm
      exact hm
    cases a <;> cases b <;> cases c
    · dsimp only [m₂₃, m₁₂, m₁₃]; rw [hcoord_ff, hcoord_ff, hcoord_ff, mul_one]
    · dsimp only [m₂₃, m₁₂, m₁₃]
      have h12eq : u₁ = u₂ := (cancel_mono i0).mp h12'
      rw [hcoord_ff, mul_one]
      have hEq : pullback.lift u₂ u₃ h23' = pullback.lift u₁ u₃ h13' := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst, h12eq]
        · rw [pullback.lift_snd, pullback.lift_snd]
      rw [hEq]
    · dsimp only [m₂₃, m₁₂, m₁₃]
      have h13eq : u₁ = u₃ := (cancel_mono i0).mp h13'
      rw [hcoord_ff, hcoord_tf, ← h13eq, mul_comm]
      exact hcoord_ft u₁ u₂ h12'
    · dsimp only [m₂₃, m₁₂, m₁₃]
      have h23eq : u₂ = u₃ := (cancel_mono i1).mp h23'
      rw [hcoord_tt, one_mul]
      have hEq : pullback.lift u₁ u₂ h12' = pullback.lift u₁ u₃ h13' := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst]
        · rw [pullback.lift_snd, pullback.lift_snd, h23eq]
      rw [hEq]
    · dsimp only [m₂₃, m₁₂, m₁₃]
      have h23eq : u₂ = u₃ := (cancel_mono i0).mp h23'
      rw [hcoord_ff, one_mul]
      have hEq : pullback.lift u₁ u₂ h12' = pullback.lift u₁ u₃ h13' := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst]
        · rw [pullback.lift_snd, pullback.lift_snd, h23eq]
      rw [hEq]
    · dsimp only [m₂₃, m₁₂, m₁₃]
      rw [hcoord_tt, hcoord_tf]
      exact hcoord_ft u₂ u₃ h23'
    · dsimp only [m₂₃, m₁₂, m₁₃]
      have h12eq : u₁ = u₂ := (cancel_mono i1).mp h12'
      rw [hcoord_tt, mul_one]
      have hEq : pullback.lift u₂ u₃ h23' = pullback.lift u₁ u₃ h13' := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst, h12eq]
        · rw [pullback.lift_snd, pullback.lift_snd]
      rw [hEq]
    · dsimp only [m₂₃, m₁₂, m₁₃]; rw [hcoord_tt, hcoord_tt, hcoord_tt, mul_one]

noncomputable abbrev c_cocycle : Cocycle G_counter (pullback.snd pP1 (𝟙 Base) ≫ 𝟙 Base) where
  W := W_P1
  p := p_P1
  p_smooth := inferInstance
  p_surj := inferInstance
  u := u_P1
  u_over := u_P1_over
  r := r_P1
  r_s := r_P1_s
  r_t := r_P1_t
  r_cocycle := r_P1_cocycle

/-- Evaluation points `pt10 : Base ⟶ W0` (`X0 = 1, X1 = 0`) and
`pt11 : Base ⟶ W0` (`X0 = 1, X1 = 1`). -/
noncomputable def evAway0 (v : Fin 2 → ℂ) (hv0 : v 0 ≠ 0) :
    HomogeneousLocalization.Away P1Grading X0 →+* ℂ :=
  (IsLocalization.Away.lift X0 (g := MvPolynomial.eval v)
    (by simp [X0, hv0])).comp
    (algebraMap (HomogeneousLocalization.Away P1Grading X0) (Localization.Away X0))

lemma evAway0_t0 (v : Fin 2 → ℂ) (hv0 : v 0 ≠ 0) :
    evAway0 v hv0 t0_elem = v 1 / v 0 := by
  have hmul :
      algebraMap (HomogeneousLocalization.Away P1Grading X0) (Localization.Away X0) t0_elem *
      algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.Away X0) (X0 ^ 1) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.Away X0) (X1 ^ 1) := by
    rw [HomogeneousLocalization.algebraMap_apply, t0_elem,
      HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk,
      Localization.mk_eq_mk', IsLocalization.mk'_spec_mk]
  have h1 := congrArg (IsLocalization.Away.lift X0 (g := MvPolynomial.eval v)
    (by simp [X0, hv0])) hmul
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h1
  have h1' : evAway0 v hv0 t0_elem * v 0 = v 1 := by
    simpa [evAway0, X0, X1] using h1
  exact (eq_div_iff hv0).mpr h1'

lemma evAway0_comp_C (v : Fin 2 → ℂ) (hv0 : v 0 ≠ 0) :
    (evAway0 v hv0).comp C_to_Away0 = RingHom.id ℂ := by
  ext c
  unfold evAway0 C_to_Away0 degreeZeroHom
  simp only [RingHom.comp_apply, RingHom.id_apply]
  change (IsLocalization.Away.lift X0 (g := MvPolynomial.eval v) _)
    (algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.Away X0) (MvPolynomial.C c)) = c
  rw [IsLocalization.Away.lift_eq]
  simp

lemma h10_ne : (![1, 0] : Fin 2 → ℂ) 0 ≠ 0 := by simp
lemma h11_ne : (![1, 1] : Fin 2 → ℂ) 0 ≠ 0 := by simp

noncomputable def pt10 : Base ⟶ W0 :=
  Spec.map (CommRingCat.ofHom (evAway0 ![1, 0] h10_ne))

noncomputable def pt11 : Base ⟶ W0 :=
  Spec.map (CommRingCat.ofHom (evAway0 ![1, 1] h11_ne))

lemma pt10_u0 : pt10 ≫ u0 = originPt := by
  unfold pt10 u0 originPt
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · ext c
    have hc := RingHom.congr_fun (evAway0_comp_C ![1, 0] h10_ne) c
    simpa [RingHom.comp_apply] using hc
  · simp [evAway0_t0]

lemma pt11_u0_mem :
    (pt11 ≫ u0).base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ) ∈ jGm.opensRange := by
  change pt11.base ⟨⊥, Ideal.isPrime_bot⟩ ∈ u0 ⁻¹ᵁ jGm.opensRange
  rw [u0_preimage_jGm]
  change evAway0 ![1, 1] h11_ne t0_elem ≠ 0
  rw [evAway0_t0]
  simp

lemma dense_u_P1_preimage : Dense ((u_P1 ⁻¹ᵁ jGm.opensRange : W_P1.Opens) : Set W_P1) := by
  -- Check density on each open chart `W0` and `W1` of `W_P1 = ∐ chartW`
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨b, y, rfl⟩ := sigma_jointly_surj x
  have hU_open : IsOpen ((Sigma.ι chartW b).base ⁻¹' U) := hU.preimage (Sigma.ι chartW b).continuous
  have hU_ne : ((Sigma.ι chartW b).base ⁻¹' U).Nonempty := ⟨y, hx⟩
  cases b
  · -- W0 = Spec (Away P1Grading X0), an integral domain -> irreducible space!
    have hX0_ne : X0 ≠ 0 := MvPolynomial.X_ne_zero 0
    have : IsDomain (Localization.Away X0) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away X0)
        (M := Submonoid.powers X0)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hX0_ne))
    have hinj : Function.Injective
        (algebraMap (HomogeneousLocalization.Away P1Grading X0) (Localization.Away X0)) :=
      HomogeneousLocalization.val_injective (𝒜 := P1Grading) (x := Submonoid.powers X0)
    have : Nontrivial (HomogeneousLocalization.Away P1Grading X0) :=
      ⟨⟨0, 1, fun h => (zero_ne_one (α := Localization.Away X0)) (by
        simpa using congrArg (algebraMap _ (Localization.Away X0)) h)⟩⟩
    have : NoZeroDivisors (HomogeneousLocalization.Away P1Grading X0) :=
      ⟨fun {a b} hab => by
        have h0 : algebraMap _ (Localization.Away X0) a *
            algebraMap _ (Localization.Away X0) b = 0 := by
          rw [← map_mul, hab, map_zero]
        rcases mul_eq_zero.mp h0 with ha | hb
        · exact Or.inl (hinj (ha.trans (map_zero _).symm))
        · exact Or.inr (hinj (hb.trans (map_zero _).symm))⟩
    have : IsDomain (HomogeneousLocalization.Away P1Grading X0) := {}
    have hirr : IrreducibleSpace W0 := inferInstance
    have hopen0 : IsOpen ((u0 ⁻¹ᵁ jGm.opensRange : W0.Opens) : Set W0) :=
      (u0 ⁻¹ᵁ jGm.opensRange).isOpen
    have hne0 : ((u0 ⁻¹ᵁ jGm.opensRange : W0.Opens) : Set W0).Nonempty :=
      ⟨pt11.base ⟨⊥, Ideal.isPrime_bot⟩, pt11_u0_mem⟩
    have hd0 : Dense ((u0 ⁻¹ᵁ jGm.opensRange : W0.Opens) : Set W0) := hopen0.dense hne0
    obtain ⟨w, hwU, hw0⟩ := (dense_iff_inter_open.mp hd0) _ hU_open hU_ne
    refine ⟨(Sigma.ι chartW false).base w, hwU, ?_⟩
    change u_P1.base ((Sigma.ι chartW false).base w) ∈ jGm.opensRange
    rw [← Scheme.Hom.comp_apply, u_P1, Sigma.ι_desc]
    exact hw0
  · -- On W1, u1 is constant 1, so u1 ⁻¹ᵁ jGm.opensRange = ⊤!
    refine ⟨(Sigma.ι chartW true).base y, hx, ?_⟩
    change u_P1.base ((Sigma.ι chartW true).base y) ∈ jGm.opensRange
    rw [← Scheme.Hom.comp_apply, u_P1, Sigma.ι_desc]
    have h1 : u1 ⁻¹ᵁ jGm.opensRange = ⊤ := by
      rw [preimage_jGm_opensRange, coordA1_u1]
      exact W1.basicOpen_one
    change y ∈ u1 ⁻¹ᵁ jGm.opensRange
    rw [h1]
    trivial

noncomputable abbrev c_hom0 : Hom0Obj G_counter P_counter (𝟙 Base) where
  cocycle := c_cocycle
  generic_dense := dense_u_P1_preimage
  generic_fiber := by
    intro t
    have ht : t = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
    subst ht
    refine ⟨(Sigma.ι chartW false).base (pt11.base ⟨⊥, Ideal.isPrime_bot⟩), ?_, ?_⟩
    · exact Subsingleton.elim _ _
    · change u_P1.base ((Sigma.ι chartW false).base (pt11.base ⟨⊥, Ideal.isPrime_bot⟩)) ∈
        jGm.opensRange
      rw [← Scheme.Hom.comp_apply, u_P1, Sigma.ι_desc]
      exact pt11_u0_mem

/-- The nontrivial automorphism `α_P1 : W_P1 ⟶ R_counter`: sheet `true` on `W0`, `false` on `W1`. -/
noncomputable def α_P1 : W_P1 ⟶ R_counter :=
  Sigma.desc (fun b : Bool => match b with
    | false => u0 ≫ eChart ≫ ιR true
    | true => u1 ≫ eChart ≫ ιR false)

lemma α_P1_s : α_P1 ≫ s_counter = u_P1 := by
  apply Sigma.hom_ext
  intro b
  rw [← Category.assoc, α_P1, Sigma.ι_desc, u_P1, Sigma.ι_desc]
  cases b
  · dsimp [chartU]
    rw [Category.assoc, Category.assoc, ιR_s, eChart, pullback.lift_snd, Category.comp_id]
  · dsimp [chartU]
    rw [Category.assoc, Category.assoc, ιR_s, eChart, pullback.lift_snd, Category.comp_id]

lemma α_P1_t : α_P1 ≫ t_counter = u_P1 := by
  have he : eChart ≫ scaleA1 = 𝟙 A1 := by
    have := congrArg (· ≫ t_counter) e_counter_eq
    rw [e_counter_t, Category.assoc, ιR_t] at this
    exact this.symm
  apply Sigma.hom_ext
  intro b
  rw [← Category.assoc, α_P1, Sigma.ι_desc, u_P1, Sigma.ι_desc]
  cases b
  · dsimp [chartU]; rw [Category.assoc, Category.assoc, ιR_t, he, Category.comp_id]
  · dsimp [chartU]; rw [Category.assoc, Category.assoc, ιR_t, he, Category.comp_id]

/-- `α_P1` commutes with `r_P1` on `pullback p_P1 p_P1`. -/
lemma r_P1_comm_α :
    pullback.lift r_P1 (pullback.fst p_P1 p_P1 ≫ α_P1)
        (by rw [r_P1_s, Category.assoc, α_P1_t]) ≫ comp_counter =
      pullback.lift (pullback.snd p_P1 p_P1 ≫ α_P1) r_P1
        (by rw [Category.assoc, α_P1_s, r_P1_t]) ≫ comp_counter := by
  apply Pab_openCover.hom_ext
  rintro ⟨a, b⟩
  have h1 : ιPab a b ≫ pullback.lift r_P1 (pullback.fst p_P1 p_P1 ≫ α_P1)
      (by rw [r_P1_s, Category.assoc, α_P1_t]) =
      pullback.lift (rChart a b ≫ ιR false)
        ((pullback.fst (chartι a) (chartι b) ≫ chartU a ≫ eChart) ≫ ιR (!a))
        (by
          rw [Category.assoc, ιR_s, Category.assoc, ιR_t, rChart_s]
          have he : eChart ≫ scaleA1 = 𝟙 A1 := by
            have := congrArg (· ≫ t_counter) e_counter_eq
            rw [e_counter_t, Category.assoc, ιR_t] at this
            exact this.symm
          rw [Category.assoc, Category.assoc, he, Category.comp_id]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ιPab_r_P1]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ιPab_fst,
        Category.assoc, α_P1, Sigma.ι_desc]
      cases a <;> simp [chartU, Category.assoc]
  have h2 : ιPab a b ≫ pullback.lift (pullback.snd p_P1 p_P1 ≫ α_P1) r_P1
      (by rw [Category.assoc, α_P1_s, r_P1_t]) =
      pullback.lift ((pullback.snd (chartι a) (chartι b) ≫ chartU b ≫ eChart) ≫ ιR (!b))
        (rChart a b ≫ ιR false)
        (by
          rw [Category.assoc _ (ιR _), ιR_s, Category.assoc (rChart a b), ιR_t, rChart_t]
          simp only [Category.assoc, eChart, pullback.lift_snd, Category.comp_id]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, ιPab_snd,
        Category.assoc, α_P1, Sigma.ι_desc]
      cases b <;> simp [chartU, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ιPab_r_P1]
  show ιPab a b ≫ _ = ιPab a b ≫ _
  rw [← Category.assoc (ιPab a b), h1, lift_ιR_comp, ← Category.assoc (ιPab a b), h2, lift_ιR_comp,
    Bool.false_xor, Bool.xor_false]
  -- Both chart parts equal `rChart a b`!
  have hLchart : compChart (rChart a b) (pullback.fst (chartι a) (chartι b) ≫ chartU a ≫ eChart) =
      rChart a b := by
    apply pullback.hom_ext
    · rw [compChart_fst]
      apply hom_ext_Gm
      · rw [mkGm_pGm, pR_chart]
        have he1 : eChart ≫ pullback.fst pGm pA1 ≫ pGm = pA1 := by
          rw [← Category.assoc, eChart, pullback.lift_fst, mkGm_pGm]
        rw [Category.assoc, Category.assoc, he1, ← Category.assoc, ← rChart_s,
          Category.assoc, ← pullback.condition, Category.assoc]
      · rw [mkGm_jGm, coordA1_mkA1]
        have he1 : eChart ≫ pullback.fst pGm pA1 ≫ jGm = mkA1 pA1 1 := by
          rw [← Category.assoc, eChart, pullback.lift_fst, mkGm_jGm]
        simp only [Category.assoc, he1, coordA1_comp, coordA1_mkA1, map_one, mul_one]
    · rw [compChart_snd, Category.assoc, Category.assoc, eChart, pullback.lift_snd,
        Category.comp_id, rChart_s]
  have hRchart : compChart (pullback.snd (chartι a) (chartι b) ≫ chartU b ≫ eChart) (rChart a b) =
      rChart a b := by
    apply pullback.hom_ext
    · rw [compChart_fst]
      apply hom_ext_Gm
      · rw [mkGm_pGm, pR_chart, Category.assoc]
      · rw [mkGm_jGm, coordA1_mkA1]
        have he1 : eChart ≫ pullback.fst pGm pA1 ≫ jGm = mkA1 pA1 1 := by
          rw [← Category.assoc, eChart, pullback.lift_fst, mkGm_jGm]
        simp only [Category.assoc, he1, coordA1_comp, coordA1_mkA1, map_one, one_mul]
    · rw [compChart_snd]
  rw [hLchart, hRchart]
  cases a <;> cases b
  · rfl
  · -- (false, true): rChart false true has unit A1-coord!
    symm
    apply ιR_eq_of_isUnit'
    rw [rChart_s]
    exact isUnit_u0_on_overlap (pullback.fst i0 i1) (pullback.snd i0 i1) pullback.condition
  · -- (true, false): rChart true false has A1-coord u1 = 1, a unit!
    apply ιR_eq_of_isUnit'
    rw [rChart_s, coordA1_comp, coordA1_u1, map_one]
    exact isUnit_one
  · rfl

/-- Standalone compatibility lemma for `idHom_P1`. -/
lemma idHom_P1_compat {Z : Scheme.{0}} (a b : Z ⟶ pullback p_P1 p_P1)
    (hab₁ : (a ≫ pullback.fst p_P1 p_P1) ≫ p_P1 = (b ≫ pullback.fst p_P1 p_P1) ≫ p_P1)
    (hab₂ : (a ≫ pullback.snd p_P1 p_P1) ≫ p_P1 = (b ≫ pullback.snd p_P1 p_P1) ≫ p_P1)
    (hcL : (pullback.lift (a ≫ pullback.snd p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1) hab₂ ≫ r_P1) ≫
        s_counter = (a ≫ r_P1) ≫ t_counter)
    (hcR : (b ≫ r_P1) ≫ s_counter =
        (pullback.lift (a ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.fst p_P1 p_P1) hab₁ ≫ r_P1) ≫
          t_counter) :
    pullback.lift
        (pullback.lift (a ≫ pullback.snd p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1) hab₂ ≫ r_P1)
        (a ≫ r_P1) hcL ≫ comp_counter =
      pullback.lift
        (b ≫ r_P1)
        (pullback.lift (a ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.fst p_P1 p_P1) hab₁ ≫ r_P1)
        hcR ≫ comp_counter := by
  have ha12 : (a ≫ pullback.fst p_P1 p_P1) ≫ p_P1 = (a ≫ pullback.snd p_P1 p_P1) ≫ p_P1 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hb12 : (b ≫ pullback.fst p_P1 p_P1) ≫ p_P1 = (b ≫ pullback.snd p_P1 p_P1) ≫ p_P1 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hab12 : (a ≫ pullback.fst p_P1 p_P1) ≫ p_P1 = (b ≫ pullback.snd p_P1 p_P1) ≫ p_P1 :=
    ha12.trans hab₂
  have ha : pullback.lift (a ≫ pullback.fst p_P1 p_P1) (a ≫ pullback.snd p_P1 p_P1) ha12 = a := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  have hb : pullback.lift (b ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1) hb12 = b := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  have hL : pullback.lift
      (pullback.lift (a ≫ pullback.snd p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1) hab₂ ≫ r_P1)
      (a ≫ r_P1) hcL ≫ comp_counter =
      pullback.lift (a ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1) hab12 ≫ r_P1 := by
    have h1 := r_P1_cocycle
      (a ≫ pullback.fst p_P1 p_P1) (a ≫ pullback.snd p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1)
      ha12 hab₂ hab12 (by rw [ha]; exact hcL)
    rw [← h1]
    have hEq : pullback.lift
        (pullback.lift (a ≫ pullback.snd p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1) hab₂ ≫ r_P1)
        (a ≫ r_P1) hcL =
        pullback.lift
          (pullback.lift (a ≫ pullback.snd p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1) hab₂ ≫ r_P1)
          (pullback.lift (a ≫ pullback.fst p_P1 p_P1) (a ≫ pullback.snd p_P1 p_P1) ha12 ≫ r_P1)
          (by rw [ha]; exact hcL) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst]
      · rw [pullback.lift_snd, pullback.lift_snd, ha]
    rw [hEq]
  have hR : pullback.lift
      (b ≫ r_P1)
      (pullback.lift (a ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.fst p_P1 p_P1) hab₁ ≫ r_P1) hcR ≫
        comp_counter =
      pullback.lift (a ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1) hab12 ≫ r_P1 := by
    have h1 := r_P1_cocycle
      (a ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1)
      hab₁ hb12 hab12 (by rw [hb]; exact hcR)
    rw [← h1]
    have hEq : pullback.lift
        (b ≫ r_P1)
        (pullback.lift (a ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.fst p_P1 p_P1) hab₁ ≫ r_P1) hcR =
        pullback.lift
          (pullback.lift (b ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1) hb12 ≫ r_P1)
          (pullback.lift (a ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.fst p_P1 p_P1) hab₁ ≫ r_P1)
          (by rw [hb]; exact hcR) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, hb]
      · rw [pullback.lift_snd, pullback.lift_snd]
    rw [hEq]
  exact hL.trans hR.symm

/-- Identity 2-automorphism of `c_cocycle`. -/
noncomputable def idHom_P1 : CocycleHom c_cocycle c_cocycle where
  W' := pullback p_P1 p_P1
  q := 𝟙 (pullback p_P1 p_P1)
  q_smooth := inferInstance
  q_surj := inferInstance
  h := r_P1
  h_s := by rw [Category.id_comp]; exact r_P1_s
  h_t := by rw [Category.id_comp]; exact r_P1_t
  h_compat := by
    intro Z a b hab₁ hab₂ hcL hcR
    simp only [Category.id_comp] at hab₁ hab₂ hcL hcR ⊢
    exact idHom_P1_compat a b hab₁ hab₂ hcL hcR

/-- Nontrivial 2-automorphism `flipHom_P1` of `c_cocycle`, given by `comp(r_P1, fst ≫ α_P1)`. -/
noncomputable def flipH : pullback p_P1 p_P1 ⟶ R_counter :=
  pullback.lift r_P1 (pullback.fst p_P1 p_P1 ≫ α_P1)
    (by rw [r_P1_s, Category.assoc, α_P1_t]) ≫ comp_counter

/-- Standalone compatibility lemma for `flipHom_P1`. -/
lemma flipHom_P1_compat {Z : Scheme.{0}} (a b : Z ⟶ pullback p_P1 p_P1)
    (hab₁ : (a ≫ pullback.fst p_P1 p_P1) ≫ p_P1 = (b ≫ pullback.fst p_P1 p_P1) ≫ p_P1)
    (hab₂ : (a ≫ pullback.snd p_P1 p_P1) ≫ p_P1 = (b ≫ pullback.snd p_P1 p_P1) ≫ p_P1)
    (hcL : (pullback.lift (a ≫ pullback.snd p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1) hab₂ ≫ r_P1) ≫
        s_counter = (a ≫ flipH) ≫ t_counter)
    (hcR : (b ≫ flipH) ≫ s_counter =
        (pullback.lift (a ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.fst p_P1 p_P1) hab₁ ≫ r_P1) ≫
          t_counter) :
    pullback.lift
        (pullback.lift (a ≫ pullback.snd p_P1 p_P1) (b ≫ pullback.snd p_P1 p_P1) hab₂ ≫ r_P1)
        (a ≫ flipH) hcL ≫ comp_counter =
      pullback.lift
        (b ≫ flipH)
        (pullback.lift (a ≫ pullback.fst p_P1 p_P1) (b ≫ pullback.fst p_P1 p_P1) hab₁ ≫ r_P1)
        hcR ≫ comp_counter := by
  let a₁ := a ≫ pullback.fst p_P1 p_P1
  let a₂ := a ≫ pullback.snd p_P1 p_P1
  let b₁ := b ≫ pullback.fst p_P1 p_P1
  let b₂ := b ≫ pullback.snd p_P1 p_P1
  have ha12 : a₁ ≫ p_P1 = a₂ ≫ p_P1 := by
    dsimp [a₁, a₂]; rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hb12 : b₁ ≫ p_P1 = b₂ ≫ p_P1 := by
    dsimp [b₁, b₂]; rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hab12 : a₁ ≫ p_P1 = b₂ ≫ p_P1 := ha12.trans hab₂
  have ha_eq : pullback.lift a₁ a₂ ha12 = a := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  have hb_eq : pullback.lift b₁ b₂ hb12 = b := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  have hst_a : (a ≫ r_P1) ≫ s_counter = (a₁ ≫ α_P1) ≫ t_counter := by
    rw [Category.assoc a, r_P1_s, Category.assoc a₁, α_P1_t, ← Category.assoc]
  have hst_b : (b ≫ r_P1) ≫ s_counter = (b₁ ≫ α_P1) ≫ t_counter := by
    rw [Category.assoc b, r_P1_s, Category.assoc b₁, α_P1_t, ← Category.assoc]
  have hst_ab_L : (pullback.lift a₁ b₁ hab₁ ≫ r_P1) ≫ s_counter = (a₁ ≫ α_P1) ≫ t_counter := by
    rw [Category.assoc (pullback.lift a₁ b₁ hab₁), r_P1_s, pullback.lift_fst_assoc,
      Category.assoc a₁, α_P1_t]
  have hst_ab_R : (b₁ ≫ α_P1) ≫ s_counter = (pullback.lift a₁ b₁ hab₁ ≫ r_P1) ≫ t_counter := by
    rw [Category.assoc b₁, α_P1_s, Category.assoc (pullback.lift a₁ b₁ hab₁), r_P1_t,
      pullback.lift_snd_assoc]
  have hst_target : (pullback.lift a₁ b₂ hab12 ≫ r_P1) ≫ s_counter = (a₁ ≫ α_P1) ≫ t_counter := by
    rw [Category.assoc (pullback.lift a₁ b₂ hab12), r_P1_s, pullback.lift_fst_assoc,
      Category.assoc a₁, α_P1_t]
  have hst_cocL : (pullback.lift a₂ b₂ hab₂ ≫ r_P1) ≫ s_counter = (a ≫ r_P1) ≫ t_counter := by
    rw [Category.assoc (pullback.lift a₂ b₂ hab₂), r_P1_s, pullback.lift_fst_assoc,
      Category.assoc a r_P1, r_P1_t, Category.assoc]
  have hst_cocR : (b ≫ r_P1) ≫ s_counter = (pullback.lift a₁ b₁ hab₁ ≫ r_P1) ≫ t_counter := by
    rw [Category.assoc b r_P1, r_P1_s, Category.assoc (pullback.lift a₁ b₁ hab₁), r_P1_t,
      pullback.lift_snd_assoc, Category.assoc]
  have hflip_a : a ≫ flipH = pullback.lift (a ≫ r_P1) (a₁ ≫ α_P1) hst_a ≫ comp_counter := by
    unfold flipH
    rw [← Category.assoc]
    have hEq : a ≫ pullback.lift r_P1 (pullback.fst p_P1 p_P1 ≫ α_P1)
        (by rw [r_P1_s, Category.assoc, α_P1_t]) =
        pullback.lift (a ≫ r_P1) (a₁ ≫ α_P1) hst_a := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc]
    rw [hEq]
  have hflip_b_L : b ≫ flipH = pullback.lift (b ≫ r_P1) (b₁ ≫ α_P1) hst_b ≫ comp_counter := by
    unfold flipH
    rw [← Category.assoc]
    have hEq : b ≫ pullback.lift r_P1 (pullback.fst p_P1 p_P1 ≫ α_P1)
        (by rw [r_P1_s, Category.assoc, α_P1_t]) =
        pullback.lift (b ≫ r_P1) (b₁ ≫ α_P1) hst_b := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc]
    rw [hEq]
  have hcomm_ab :
      pullback.lift (pullback.lift a₁ b₁ hab₁ ≫ r_P1) (a₁ ≫ α_P1) hst_ab_L ≫ comp_counter =
      pullback.lift (b₁ ≫ α_P1) (pullback.lift a₁ b₁ hab₁ ≫ r_P1) hst_ab_R ≫ comp_counter := by
    have h0 := congrArg (pullback.lift a₁ b₁ hab₁ ≫ ·) r_P1_comm_α
    have hEqL : pullback.lift a₁ b₁ hab₁ ≫ pullback.lift r_P1 (pullback.fst p_P1 p_P1 ≫ α_P1)
        (by rw [r_P1_s, Category.assoc, α_P1_t]) =
        pullback.lift (pullback.lift a₁ b₁ hab₁ ≫ r_P1) (a₁ ≫ α_P1) hst_ab_L := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_fst_assoc]
    have hEqR : pullback.lift a₁ b₁ hab₁ ≫ pullback.lift (pullback.snd p_P1 p_P1 ≫ α_P1) r_P1
        (by rw [Category.assoc, α_P1_s, r_P1_t]) =
        pullback.lift (b₁ ≫ α_P1) (pullback.lift a₁ b₁ hab₁ ≫ r_P1) hst_ab_R := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_snd_assoc]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [← Category.assoc, hEqL, ← Category.assoc, hEqR] at h0
    exact h0
  -- Reduce LHS to comp(r(a₁, b₂), α(a₁))
  have hLHS : pullback.lift (pullback.lift a₂ b₂ hab₂ ≫ r_P1) (a ≫ flipH) hcL ≫ comp_counter =
      pullback.lift (pullback.lift a₁ b₂ hab12 ≫ r_P1) (a₁ ≫ α_P1) hst_target ≫ comp_counter := by
    have hcL' : (pullback.lift a₂ b₂ hab₂ ≫ r_P1) ≫ s_counter =
        (pullback.lift (a ≫ r_P1) (a₁ ≫ α_P1) hst_a ≫ comp_counter) ≫ t_counter := by
      rw [← hflip_a]; exact hcL
    have hEq1 : pullback.lift (pullback.lift a₂ b₂ hab₂ ≫ r_P1) (a ≫ flipH) hcL =
        pullback.lift (pullback.lift a₂ b₂ hab₂ ≫ r_P1)
          (pullback.lift (a ≫ r_P1) (a₁ ≫ α_P1) hst_a ≫ comp_counter) hcL' := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst]
      · rw [pullback.lift_snd, pullback.lift_snd, hflip_a]
    have hmid : (pullback.lift (pullback.lift a₂ b₂ hab₂ ≫ r_P1) (a ≫ r_P1) hst_cocL ≫
        comp_counter) ≫ s_counter = (a₁ ≫ α_P1) ≫ t_counter := by
      rw [Category.assoc, comp_counter_s, pullback.lift_snd_assoc, hst_a]
    rw [hEq1, ← G_comp_assoc _ _ _ hst_cocL hst_a hmid hcL']
    have hcoc_eq : pullback.lift (pullback.lift a₂ b₂ hab₂ ≫ r_P1) (a ≫ r_P1) hst_cocL ≫
        comp_counter = pullback.lift a₁ b₂ hab12 ≫ r_P1 := by
      have hcoc := r_P1_cocycle a₁ a₂ b₂ ha12 hab₂ hab12 (by rw [ha_eq]; exact hst_cocL)
      rw [← hcoc]
      have hEq : pullback.lift (pullback.lift a₂ b₂ hab₂ ≫ r_P1) (a ≫ r_P1) hst_cocL =
          pullback.lift (pullback.lift a₂ b₂ hab₂ ≫ r_P1) (pullback.lift a₁ a₂ ha12 ≫ r_P1)
            (by rw [ha_eq]; exact hst_cocL) := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst]
        · rw [pullback.lift_snd, pullback.lift_snd, ha_eq]
      rw [hEq]
    have hEq2 : pullback.lift
        (pullback.lift (pullback.lift a₂ b₂ hab₂ ≫ r_P1) (a ≫ r_P1) hst_cocL ≫ comp_counter)
        (a₁ ≫ α_P1) hmid =
        pullback.lift (pullback.lift a₁ b₂ hab12 ≫ r_P1) (a₁ ≫ α_P1) hst_target := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, hcoc_eq]
      · rw [pullback.lift_snd, pullback.lift_snd]
    rw [hEq2]
  -- Reduce RHS to comp(r(a₁, b₂), α(a₁))
  have hRHS : pullback.lift (b ≫ flipH) (pullback.lift a₁ b₁ hab₁ ≫ r_P1) hcR ≫ comp_counter =
      pullback.lift (pullback.lift a₁ b₂ hab12 ≫ r_P1) (a₁ ≫ α_P1) hst_target ≫ comp_counter := by
    have hcR' : (pullback.lift (b ≫ r_P1) (b₁ ≫ α_P1) hst_b ≫ comp_counter) ≫ s_counter =
        (pullback.lift a₁ b₁ hab₁ ≫ r_P1) ≫ t_counter := by
      rw [← hflip_b_L]; exact hcR
    have hEq1 : pullback.lift (b ≫ flipH) (pullback.lift a₁ b₁ hab₁ ≫ r_P1) hcR =
        pullback.lift (pullback.lift (b ≫ r_P1) (b₁ ≫ α_P1) hst_b ≫ comp_counter)
          (pullback.lift a₁ b₁ hab₁ ≫ r_P1) hcR' := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, hflip_b_L]
      · rw [pullback.lift_snd, pullback.lift_snd]
    have hmid1 : (b ≫ r_P1) ≫ s_counter =
        (pullback.lift (b₁ ≫ α_P1) (pullback.lift a₁ b₁ hab₁ ≫ r_P1) hst_ab_R ≫ comp_counter) ≫
          t_counter := by
      rw [Category.assoc (pullback.lift _ _ _), comp_counter_t, pullback.lift_fst_assoc, hst_b]
    have hmid2 : (b ≫ r_P1) ≫ s_counter =
        (pullback.lift (pullback.lift a₁ b₁ hab₁ ≫ r_P1) (a₁ ≫ α_P1) hst_ab_L ≫ comp_counter) ≫
          t_counter := by
      rw [hcomm_ab]; exact hmid1
    have hmid3 : (pullback.lift (b ≫ r_P1) (pullback.lift a₁ b₁ hab₁ ≫ r_P1) hst_cocR ≫
        comp_counter) ≫ s_counter = (a₁ ≫ α_P1) ≫ t_counter := by
      rw [Category.assoc, comp_counter_s, pullback.lift_snd_assoc, hst_ab_L]
    rw [hEq1, G_comp_assoc _ _ _ hst_b hst_ab_R hcR' hmid1]
    have hEq2 : pullback.lift (b ≫ r_P1)
        (pullback.lift (b₁ ≫ α_P1) (pullback.lift a₁ b₁ hab₁ ≫ r_P1) hst_ab_R ≫ comp_counter)
        hmid1 =
        pullback.lift (b ≫ r_P1)
          (pullback.lift (pullback.lift a₁ b₁ hab₁ ≫ r_P1) (a₁ ≫ α_P1) hst_ab_L ≫ comp_counter)
          hmid2 := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst]
      · rw [pullback.lift_snd, pullback.lift_snd, hcomm_ab]
    rw [hEq2, ← G_comp_assoc _ _ _ hst_cocR hst_ab_L hmid3 hmid2]
    have hcoc_eq : pullback.lift (b ≫ r_P1) (pullback.lift a₁ b₁ hab₁ ≫ r_P1) hst_cocR ≫
        comp_counter = pullback.lift a₁ b₂ hab12 ≫ r_P1 := by
      have hcoc := r_P1_cocycle a₁ b₁ b₂ hab₁ hb12 hab12 (by rw [hb_eq]; exact hst_cocR)
      rw [← hcoc]
      have hEq : pullback.lift (b ≫ r_P1) (pullback.lift a₁ b₁ hab₁ ≫ r_P1) hst_cocR =
          pullback.lift (pullback.lift b₁ b₂ hb12 ≫ r_P1) (pullback.lift a₁ b₁ hab₁ ≫ r_P1)
            (by rw [hb_eq]; exact hst_cocR) := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst, hb_eq]
        · rw [pullback.lift_snd, pullback.lift_snd]
      rw [hEq]
    have hEq3 : pullback.lift
        (pullback.lift (b ≫ r_P1) (pullback.lift a₁ b₁ hab₁ ≫ r_P1) hst_cocR ≫ comp_counter)
        (a₁ ≫ α_P1) hmid3 =
        pullback.lift (pullback.lift a₁ b₂ hab12 ≫ r_P1) (a₁ ≫ α_P1) hst_target := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, hcoc_eq]
      · rw [pullback.lift_snd, pullback.lift_snd]
    rw [hEq3]
  exact hLHS.trans hRHS.symm

noncomputable def flipHom_P1 : CocycleHom c_cocycle c_cocycle where
  W' := pullback p_P1 p_P1
  q := 𝟙 (pullback p_P1 p_P1)
  q_smooth := inferInstance
  q_surj := inferInstance
  h := flipH
  h_s := by
    rw [Category.id_comp, flipH, Category.assoc, comp_counter_s, pullback.lift_snd_assoc,
      Category.assoc, α_P1_s]
  h_t := by
    rw [Category.id_comp, flipH, Category.assoc, comp_counter_t, pullback.lift_fst_assoc, r_P1_t]
  h_compat := by
    intro Z a b hab₁ hab₂ hcL hcR
    simp only [Category.id_comp] at hab₁ hab₂ hcL hcR ⊢
    exact flipHom_P1_compat a b hab₁ hab₂ hcL hcR

/-- Disproof of MO 232743: `idHom_P1` and `flipHom_P1` differ at the origin `(1:0) ∈ D₊(X₀)`. -/
theorem disproof_main : ¬ (∀ (G : SmoothGroupoid Base) (P : HasOpenDensePoint G),
    IsRepresentableByScheme G P) := by
  intro hall
  let pt0 : ↥Base := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  let diagPt : Base ⟶ pullback p_P1 p_P1 :=
    pullback.lift (pt10 ≫ Sigma.ι chartW false) (pt10 ≫ Sigma.ι chartW false) rfl
  let y₀ : ↥(pullback c_hom0.cocycle.p c_hom0.cocycle.p) := diagPt.base pt0
  refine not_isRepresentable_of_distinct_aut c_hom0 y₀ idHom_P1 flipHom_P1 y₀ y₀ rfl rfl ?_
    (hall G_counter P_counter)
  intro heq
  have h1 : diagPt ≫ r_P1 = originPt ≫ eChart ≫ ιR false := by
    change pullback.lift (pt10 ≫ Sigma.ι chartW false) (pt10 ≫ Sigma.ι chartW false) rfl ≫ r_P1 = _
    rw [lift_r_P1_chart (a := false) (b := false) pt10 pt10 rfl]
    have hdiag : pullback.lift pt10 pt10 rfl ≫ rChart false false = originPt ≫ eChart := by
      dsimp [rChart]
      rw [pullback.lift_fst_assoc, ← Category.assoc, pt10_u0]
    rw [hdiag, Category.assoc]
  have h2 : diagPt ≫ flipH = originPt ≫ eChart ≫ ιR true := by
    unfold flipH
    have hd : diagPt ≫ pullback.lift r_P1 (pullback.fst p_P1 p_P1 ≫ α_P1)
        (by rw [r_P1_s, Category.assoc, α_P1_t]) =
        pullback.lift ((originPt ≫ eChart) ≫ ιR false) ((originPt ≫ eChart) ≫ ιR true)
          (by
            have he : eChart ≫ scaleA1 = 𝟙 A1 := by
              have := congrArg (· ≫ t_counter) e_counter_eq
              rw [e_counter_t, Category.assoc, ιR_t] at this
              exact this.symm
            rw [Category.assoc (originPt ≫ eChart) (ιR false), ιR_s,
              Category.assoc (originPt ≫ eChart) (ιR true), ιR_t,
              Category.assoc originPt eChart scaleA1, he, Category.comp_id,
              Category.assoc originPt eChart, eChart, pullback.lift_snd, Category.comp_id]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, h1, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc,
          show diagPt ≫ pullback.fst p_P1 p_P1 = pt10 ≫ Sigma.ι chartW false from
            pullback.lift_fst _ _ _,
          Category.assoc, α_P1, Sigma.ι_desc, ← Category.assoc, pt10_u0, Category.assoc]
    rw [← Category.assoc, hd, lift_ιR_comp, Bool.false_xor,
      ← Category.assoc originPt eChart (ιR true)]
    congr 1
    apply pullback.hom_ext
    · rw [compChart_fst]
      apply hom_ext_Gm
      · rw [mkGm_pGm, pR_chart]; simp only [Category.assoc]
      · rw [mkGm_jGm, coordA1_mkA1]
        have he1 : eChart ≫ pullback.fst pGm pA1 ≫ jGm = mkA1 pA1 1 := by
          rw [← Category.assoc, eChart, pullback.lift_fst, mkGm_jGm]
        simp only [Category.assoc, he1, coordA1_comp, coordA1_mkA1, map_one, one_mul]
    · rw [compChart_snd]
  have hsnd := congrArg (pullback.snd pGm pG).base heq
  have hL : (pullback.snd pGm pG).base (idHom_P1.h.base y₀) = (ιG false).base originA1 := by
    change (pullback.snd pGm pG).base (r_P1.base (diagPt.base pt0)) = _
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc, h1,
      Category.assoc, Category.assoc, ιR_snd, eChart,
      pullback.lift_snd_assoc, Category.id_comp, Scheme.Hom.comp_apply]
    rfl
  have hR : (pullback.snd pGm pG).base (flipHom_P1.h.base y₀) = (ιG true).base originA1 := by
    change (pullback.snd pGm pG).base (flipH.base (diagPt.base pt0)) = _
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc, h2,
      Category.assoc, Category.assoc, ιR_snd, eChart,
      pullback.lift_snd_assoc, Category.id_comp, Scheme.Hom.comp_apply]
    rfl
  exact ιG_false_ne_true_origin (hL.symm.trans (hsnd.trans hR))

end MO232743Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232743.main) :=
  MO232743Proof.disproof_main
