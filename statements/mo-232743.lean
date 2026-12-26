import Mathlib

/-!
# MO 232743: Representability of the mapping stack Hom^0(P^1, S)

Source: https://mathoverflow.net/questions/232743

Let `S` be an Artin stack of finite type over `ℂ` containing a point (`Spec ℂ`) as an open dense
substack. Is it always true that the mapping stack `Hom^0(ℙ¹, S)` of sections generically in the
open dense point is representable by a scheme?

We formalize a finite-type (quasi-compact, quasi-separated, locally of finite type) Artin stack
with representable diagonal over `Spec ℂ` via a smooth groupoid presentation `R ⇉ U` of schemes
of finite type over `Spec ℂ`, the open dense point condition via an `R`-invariant dense open
subscheme `U₀ ⊆ U` with `ℂ`-point and `(s₀, t₀) : R₀ ≅ U₀ ×_{Spec ℂ} U₀`, and `Hom^0(ℙ¹, [U/R])`
via smooth descent cocycles on `ℙ¹_T` generically meeting `U₀` and their 2-isomorphism groupoids.
-/

namespace OMA.S_mo_232743

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- The base scheme `Spec ℂ`. -/
noncomputable abbrev Base : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- The homogeneous submodule grading on `ℂ[X₀, X₁]`. -/
abbrev P1Grading : ℕ → Submodule ℂ (MvPolynomial (Fin 2) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) ℂ

/-- The degree-0 embedding `ℂ →+* ℂ[X₀, X₁]₀`. -/
noncomputable def degreeZeroHom : ℂ →+* ↥(P1Grading 0) where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 2) c⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' _ _ := Subtype.ext (map_mul MvPolynomial.C _ _)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' _ _ := Subtype.ext (map_add MvPolynomial.C _ _)

/-- The projective line `ℙ¹_ℂ = Proj ℂ[X₀, X₁]`. -/
noncomputable abbrev P1 : Scheme.{0} :=
  @AlgebraicGeometry.Proj _ _ _ _ _ P1Grading MvPolynomial.gradedAlgebra

/-- The structure morphism `ℙ¹_ℂ ⟶ Spec ℂ`. -/
noncomputable def pP1 : P1 ⟶ Base :=
  @AlgebraicGeometry.Proj.toSpecZero _ _ _ _ _ P1Grading MvPolynomial.gradedAlgebra ≫
    Spec.map (CommRingCat.ofHom degreeZeroHom)

/-- A smooth groupoid of quasi-compact, quasi-separated, locally of finite type `B`-schemes,
presenting a finite-type Artin stack `[U/R]` over `B`. -/
structure SmoothGroupoid (B : Scheme.{0}) where
  U : Scheme.{0}
  R : Scheme.{0}
  pU : U ⟶ B
  pR : R ⟶ B
  hU_ft : LocallyOfFiniteType pU
  hU_qc : QuasiCompact pU
  hU_qs : QuasiSeparated pU
  hR_ft : LocallyOfFiniteType pR
  hR_qc : QuasiCompact pR
  hR_qs : QuasiSeparated pR
  s : R ⟶ U
  t : R ⟶ U
  s_over : s ≫ pU = pR
  t_over : t ≫ pU = pR
  s_smooth : Smooth s
  t_smooth : Smooth t
  e : U ⟶ R
  e_s : e ≫ s = 𝟙 U
  e_t : e ≫ t = 𝟙 U
  inv : R ⟶ R
  inv_s : inv ≫ s = t
  inv_t : inv ≫ t = s
  comp : pullback s t ⟶ R
  comp_s : comp ≫ s = pullback.snd s t ≫ s
  comp_t : comp ≫ t = pullback.fst s t ≫ t
  id_comp :
    ∀ {T : Scheme.{0}} (r : T ⟶ R) (h : (r ≫ t ≫ e) ≫ s = r ≫ t),
      pullback.lift (r ≫ t ≫ e) r h ≫ comp = r
  comp_id :
    ∀ {T : Scheme.{0}} (r : T ⟶ R) (h : r ≫ s = (r ≫ s ≫ e) ≫ t),
      pullback.lift r (r ≫ s ≫ e) h ≫ comp = r
  inv_comp :
    ∀ {T : Scheme.{0}} (r : T ⟶ R) (h : (r ≫ inv) ≫ s = r ≫ t),
      pullback.lift (r ≫ inv) r h ≫ comp = r ≫ s ≫ e
  comp_inv :
    ∀ {T : Scheme.{0}} (r : T ⟶ R) (h : r ≫ s = (r ≫ inv) ≫ t),
      pullback.lift r (r ≫ inv) h ≫ comp = r ≫ t ≫ e
  comp_assoc :
    ∀ {T : Scheme.{0}} (r₃ r₂ r₁ : T ⟶ R)
      (h₃₂ : r₃ ≫ s = r₂ ≫ t) (h₂₁ : r₂ ≫ s = r₁ ≫ t)
      (hL : (pullback.lift r₃ r₂ h₃₂ ≫ comp) ≫ s = r₁ ≫ t)
      (hR : r₃ ≫ s = (pullback.lift r₂ r₁ h₂₁ ≫ comp) ≫ t),
      pullback.lift (pullback.lift r₃ r₂ h₃₂ ≫ comp) r₁ hL ≫ comp =
        pullback.lift r₃ (pullback.lift r₂ r₁ h₂₁ ≫ comp) hR ≫ comp

/-- The quotient stack `[U/R]` contains the base point `B` as an open dense substack: an
`R`-invariant dense open `U₀ ⊆ U` with a `B`-point and `(s₀, t₀) : R₀ ≅ U₀ ×_B U₀`. -/
structure HasOpenDensePoint {B : Scheme.{0}} (G : SmoothGroupoid B) where
  U₀ : G.U.Opens
  dense : Dense (U₀ : Set G.U)
  invariant : G.s ⁻¹ᵁ U₀ = G.t ⁻¹ᵁ U₀
  pt : B ⟶ U₀.toScheme
  pt_over : pt ≫ U₀.ι ≫ G.pU = 𝟙 B
  iso_trivial :
    ∀ (s₀ t₀ : (G.s ⁻¹ᵁ U₀).toScheme ⟶ U₀.toScheme)
      (_ : s₀ ≫ U₀.ι = (G.s ⁻¹ᵁ U₀).ι ≫ G.s)
      (_ : t₀ ≫ U₀.ι = (G.s ⁻¹ᵁ U₀).ι ≫ G.t)
      (h : s₀ ≫ (U₀.ι ≫ G.pU) = t₀ ≫ (U₀.ι ≫ G.pU)),
      IsIso (pullback.lift s₀ t₀ h)

/-- A smooth descent cocycle representing an object of `[U/R](X)` over `B`. -/
structure Cocycle {B : Scheme.{0}} (G : SmoothGroupoid B) {X : Scheme.{0}} (pX : X ⟶ B) where
  W : Scheme.{0}
  p : W ⟶ X
  p_smooth : Smooth p
  p_surj : Surjective p
  u : W ⟶ G.U
  u_over : u ≫ G.pU = p ≫ pX
  r : pullback p p ⟶ G.R
  r_s : r ≫ G.s = pullback.fst p p ≫ u
  r_t : r ≫ G.t = pullback.snd p p ≫ u
  r_cocycle :
    ∀ {Z : Scheme.{0}} (w₁ w₂ w₃ : Z ⟶ W)
      (h₁₂ : w₁ ≫ p = w₂ ≫ p) (h₂₃ : w₂ ≫ p = w₃ ≫ p) (h₁₃ : w₁ ≫ p = w₃ ≫ p)
      (hc : (pullback.lift w₂ w₃ h₂₃ ≫ r) ≫ G.s = (pullback.lift w₁ w₂ h₁₂ ≫ r) ≫ G.t),
      pullback.lift (pullback.lift w₂ w₃ h₂₃ ≫ r) (pullback.lift w₁ w₂ h₁₂ ≫ r) hc ≫ G.comp =
        pullback.lift w₁ w₃ h₁₃ ≫ r

/-- A representative 2-isomorphism between two cocycles in `[U/R](X)` on a common smooth cover. -/
structure CocycleHom {B X : Scheme.{0}} {G : SmoothGroupoid B} {pX : X ⟶ B}
    (c₁ c₂ : Cocycle G pX) where
  W' : Scheme.{0}
  q : W' ⟶ pullback c₁.p c₂.p
  q_smooth : Smooth q
  q_surj : Surjective q
  h : W' ⟶ G.R
  h_s : h ≫ G.s = q ≫ pullback.fst c₁.p c₂.p ≫ c₁.u
  h_t : h ≫ G.t = q ≫ pullback.snd c₁.p c₂.p ≫ c₂.u
  h_compat :
    ∀ {Z : Scheme.{0}} (a b : Z ⟶ W')
      (hab₁ : (a ≫ q ≫ pullback.fst c₁.p c₂.p) ≫ c₁.p =
        (b ≫ q ≫ pullback.fst c₁.p c₂.p) ≫ c₁.p)
      (hab₂ : (a ≫ q ≫ pullback.snd c₁.p c₂.p) ≫ c₂.p =
        (b ≫ q ≫ pullback.snd c₁.p c₂.p) ≫ c₂.p)
      (hcL : (pullback.lift (a ≫ q ≫ pullback.snd c₁.p c₂.p)
          (b ≫ q ≫ pullback.snd c₁.p c₂.p) hab₂ ≫ c₂.r) ≫ G.s = (a ≫ h) ≫ G.t)
      (hcR : (b ≫ h) ≫ G.s = (pullback.lift (a ≫ q ≫ pullback.fst c₁.p c₂.p)
          (b ≫ q ≫ pullback.fst c₁.p c₂.p) hab₁ ≫ c₁.r) ≫ G.t),
      pullback.lift
          (pullback.lift (a ≫ q ≫ pullback.snd c₁.p c₂.p)
            (b ≫ q ≫ pullback.snd c₁.p c₂.p) hab₂ ≫ c₂.r)
          (a ≫ h) hcL ≫ G.comp =
        pullback.lift
          (b ≫ h)
          (pullback.lift (a ≫ q ≫ pullback.fst c₁.p c₂.p)
            (b ≫ q ≫ pullback.fst c₁.p c₂.p) hab₁ ≫ c₁.r) hcR ≫ G.comp

/-- Two representatives define the same 2-isomorphism in `[U/R](X)` when they agree on a common
surjective cover over `W'₁ ×_{W₁ ×_X W₂} W'₂`. -/
def CocycleHomRel {B X : Scheme.{0}} {G : SmoothGroupoid B} {pX : X ⟶ B}
    {c₁ c₂ : Cocycle G pX} (f₁ f₂ : CocycleHom c₁ c₂) : Prop :=
  ∃ (W'' : Scheme.{0}) (w : W'' ⟶ pullback f₁.q f₂.q),
    Surjective w ∧
      w ≫ pullback.fst f₁.q f₂.q ≫ f₁.h = w ≫ pullback.snd f₁.q f₂.q ≫ f₂.h

/-- A `T`-point of `Hom^0(ℙ¹, [U/R])`: a morphism `ℙ¹_T ⟶ [U/R]` generically landing in `U₀`
on every fiber over `T`. -/
structure Hom0Obj (G : SmoothGroupoid Base) (P : HasOpenDensePoint G)
    {T : Scheme.{0}} (pT : T ⟶ Base) where
  cocycle : Cocycle G (pullback.snd pP1 pT ≫ pT)
  generic_dense : Dense (cocycle.u ⁻¹ᵁ P.U₀ : Set cocycle.W)
  generic_fiber :
    ∀ t : T, ∃ w : cocycle.W,
      (cocycle.p ≫ pullback.snd pP1 pT).base w = t ∧ cocycle.u.base w ∈ P.U₀

/-- The mapping stack `Hom^0(ℙ¹, [U/R])` is representable by a `ℂ`-scheme `M`: for every
`ℂ`-scheme `T`, the groupoid `Hom^0(ℙ¹, [U/R])(T)` is equivalent to the discrete groupoid
`Hom_ℂ(T, M)`. -/
def IsRepresentableByScheme (G : SmoothGroupoid Base) (P : HasOpenDensePoint G) : Prop :=
  ∃ (M : Scheme.{0}) (pM : M ⟶ Base),
    ∀ (T : Scheme.{0}) (pT : T ⟶ Base),
      ∃ Φ : Hom0Obj G P pT → {m : T ⟶ M // m ≫ pM = pT},
        Function.Surjective Φ ∧
          (∀ c₁ c₂, Φ c₁ = Φ c₂ ↔ Nonempty (CocycleHom c₁.cocycle c₂.cocycle)) ∧
          (∀ c₁ c₂ : Hom0Obj G P pT,
            Subsingleton (Quot (@CocycleHomRel _ _ _ _ c₁.cocycle c₂.cocycle)))

/-- MO 232743: For every finite-type Artin stack `S = [U/R]` over `ℂ` containing a point as an
open dense substack, is `Hom^0(ℙ¹, S)` always representable by a scheme? -/
theorem main :
    ∀ (G : SmoothGroupoid Base) (P : HasOpenDensePoint G),
      IsRepresentableByScheme G P := by
  sorry

end OMA.S_mo_232743
