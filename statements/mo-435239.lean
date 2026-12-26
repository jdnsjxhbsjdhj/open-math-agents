import Mathlib

/-!
# `C(X)`-Fredholm operators and the Atiyah–Jänich theorem

Source: https://mathoverflow.net/questions/435239
Author: Mezzovilla

Let `X` be a compact Hausdorff topological space and `ℓ²(ℕ)` the standard separable complex
Hilbert space. Every continuous family `T ∈ C(X, ℱ(ℓ²(ℕ)))` of Fredholm operators induces an
adjointable `C(X)`-Fredholm operator `T̂ : ℋ_{C(X)} → ℋ_{C(X)}`, `(T̂ ξ)(x) = T_x(ξ(x))`, on the
standard Hilbert `C(X)`-module `ℋ_{C(X)}`. Following Exel (*A Fredholm operator approach to Morita
equivalence*, K-Theory 7, 1993, Corollary 3.17), let `F(C(X))` be the quotient of
`ℱ(ℋ_{C(X)})` identifying `C(X)`-Fredholm operators with the same Exel index in `K₀(C(X))`.
Does `T ↦ T̂` induce a well-defined map `[X, ℱ(ℓ²(ℕ))] → F(C(X))` making the square with the
Atiyah–Jänich index `[X, ℱ(ℓ²(ℕ))] → K⁰(X)`, Exel's index `F(C(X)) → K₀(C(X))`, and the
Serre–Swan map `K⁰(X) → K₀(C(X))` commute?
-/

universe u

namespace OMA.S_mo_435239

/-! ### 1. Fredholm operators on `ℓ²(ℕ)` and homotopy classes `[X, ℱ(ℓ²(ℕ))]` -/

/-- The separable complex Hilbert space `ℓ²(ℕ)`. -/
abbrev Hilb : Type := lp (fun _ : ℕ => ℂ) 2

/-- A bounded complex-linear operator on `ℓ²(ℕ)` is Fredholm if its kernel and cokernel are
finite-dimensional and its range is closed. -/
def IsFredholm (S : Hilb →L[ℂ] Hilb) : Prop :=
  Module.Finite ℂ (LinearMap.ker S.toLinearMap) ∧
  IsClosed (Set.range S) ∧
  Module.Finite ℂ (Hilb ⧸ LinearMap.range S.toLinearMap)

/-- The space `ℱ(ℓ²(ℕ))` of Fredholm operators on `ℓ²(ℕ)` with the operator-norm topology. -/
abbrev FredholmOp : Type := {S : Hilb →L[ℂ] Hilb // IsFredholm S}

/-- The homotopy setoid on `C(X, ℱ(ℓ²(ℕ)))`. -/
def fredholmHomotopySetoid (X : Type u) [TopologicalSpace X] : Setoid C(X, FredholmOp) where
  r T₁ T₂ := ContinuousMap.Homotopic T₁ T₂
  iseqv :=
    ⟨ContinuousMap.Homotopic.refl,
     fun h => ContinuousMap.Homotopic.symm h,
     fun h₁ h₂ => ContinuousMap.Homotopic.trans h₁ h₂⟩

/-- The set `[X, ℱ(ℓ²(ℕ))]` of homotopy classes of continuous maps `X → ℱ(ℓ²(ℕ))`. -/
def FredholmHomotopyClasses (X : Type u) [TopologicalSpace X] : Type u :=
  Quotient (fredholmHomotopySetoid X)

/-- The homotopy class `[T] ∈ [X, ℱ(ℓ²(ℕ))]` of `T ∈ C(X, ℱ(ℓ²(ℕ)))`. -/
def homotopyClass {X : Type u} [TopologicalSpace X] (T : C(X, FredholmOp)) :
    FredholmHomotopyClasses X :=
  Quotient.mk (fredholmHomotopySetoid X) T

/-! ### 2. `K₀(C(X))` from finitely generated projective modules -/

/-- A finitely generated projective module over a commutative ring `R`. -/
structure FGProjMod (R : Type u) [CommRing R] : Type (u + 1) where
  /-- Underlying carrier type. -/
  Carrier : Type u
  [addCommGroup : AddCommGroup Carrier]
  [module : Module R Carrier]
  [finite : Module.Finite R Carrier]
  [projective : Module.Projective R Carrier]

instance {R : Type u} [CommRing R] (P : FGProjMod R) : AddCommGroup P.Carrier := P.addCommGroup
instance {R : Type u} [CommRing R] (P : FGProjMod R) : Module R P.Carrier := P.module
instance {R : Type u} [CommRing R] (P : FGProjMod R) : Module.Finite R P.Carrier := P.finite
instance {R : Type u} [CommRing R] (P : FGProjMod R) : Module.Projective R P.Carrier :=
  P.projective

/-- Direct sum `P ⊕ Q` of finitely generated projective `R`-modules. -/
def FGProjMod.sum {R : Type u} [CommRing R] (P Q : FGProjMod R) : FGProjMod R where
  Carrier := P.Carrier × Q.Carrier

/-- The zero finitely generated projective `R`-module. -/
def FGProjMod.zero (R : Type u) [CommRing R] : FGProjMod R where
  Carrier := PUnit.{u + 1}

/-- Linear equivalence `(0 × M) ≃ₗ[R] M`. -/
def punitProdEquiv (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] :
    (PUnit.{u + 1} × M) ≃ₗ[R] M where
  toFun p := p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := (PUnit.unit, m)
  left_inv p := Prod.ext (Subsingleton.elim p.1 PUnit.unit) rfl
  right_inv _ := rfl

/-- Isomorphism setoid on finitely generated projective `R`-modules. -/
def fgProjSetoid (R : Type u) [CommRing R] : Setoid (FGProjMod R) where
  r P Q := Nonempty (P.Carrier ≃ₗ[R] Q.Carrier)
  iseqv :=
    ⟨fun P => ⟨LinearEquiv.refl R P.Carrier⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of finitely generated projective `R`-modules. -/
abbrev FGProjMonoid (R : Type u) [CommRing R] : Type (u + 1) := Quotient (fgProjSetoid R)

instance {R : Type u} [CommRing R] : AddCommMonoid (FGProjMonoid R) where
  zero := Quotient.mk (fgProjSetoid R) (FGProjMod.zero R)
  add := Quotient.map₂ FGProjMod.sum fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ => ⟨LinearEquiv.prodCongr e₁ e₂⟩
  add_assoc a b c :=
    Quotient.inductionOn₃ a b c fun P Q S =>
      Quotient.sound ⟨LinearEquiv.prodAssoc R P.Carrier Q.Carrier S.Carrier⟩
  zero_add a :=
    Quotient.inductionOn a fun P => Quotient.sound ⟨punitProdEquiv R P.Carrier⟩
  add_zero a :=
    Quotient.inductionOn a fun P =>
      Quotient.sound
        ⟨(LinearEquiv.prodComm R P.Carrier PUnit.{u + 1}).trans (punitProdEquiv R P.Carrier)⟩
  add_comm a b :=
    Quotient.inductionOn₂ a b fun P Q =>
      Quotient.sound ⟨LinearEquiv.prodComm R P.Carrier Q.Carrier⟩
  nsmul n a :=
    @nsmulRec (FGProjMonoid R) ⟨Quotient.mk (fgProjSetoid R) (FGProjMod.zero R)⟩
      ⟨Quotient.map₂ FGProjMod.sum fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ => ⟨LinearEquiv.prodCongr e₁ e₂⟩⟩ n a
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- The `K₀`-group `K₀(R)` (the Grothendieck group of finitely generated projective `R`-modules,
canonically isomorphic to operator `K₀` for every unital `C*`-algebra). -/
abbrev K0 (R : Type u) [CommRing R] : Type (u + 1) :=
  Algebra.GrothendieckAddGroup (FGProjMonoid R)

/-- Class `[P]₀ ∈ K₀(R)` of a finitely generated projective `R`-module `P`. -/
def projClass {R : Type u} [CommRing R] (P : FGProjMod R) : K0 R :=
  Algebra.GrothendieckAddGroup.of (Quotient.mk (fgProjSetoid R) P)

/-! ### 3. Topological `K`-theory `K⁰(X)`, Serre–Swan map, and the Atiyah–Jänich index -/

/-- A locally trivial finite-rank complex vector bundle over `X` (allowing locally constant
finite fiber dimension across components of `X`). -/
structure ComplexVecBundle (X : Type u) [TopologicalSpace X] : Type (u + 1) where
  /-- Fiber complex vector space over `x : X`. -/
  Fiber : X → Type u
  [addCommGroup : ∀ x, AddCommGroup (Fiber x)]
  [module : ∀ x, Module ℂ (Fiber x)]
  [topSpace : TopologicalSpace (Σ x : X, Fiber x)]
  /-- Continuity of the bundle projection `E → X`. -/
  continuous_proj : Continuous (Sigma.fst : (Σ x : X, Fiber x) → X)
  /-- Local trivializations with finite-dimensional complex fibers `ι → ℂ`. -/
  locally_trivial : ∀ x₀ : X, ∃ (ι : Type) (_ : Fintype ι) (U : Set X),
    IsOpen U ∧ x₀ ∈ U ∧
    ∃ φ : ∀ x, x ∈ U → Fiber x ≃ₗ[ℂ] (ι → ℂ),
      Continuous (fun p : {q : Σ x, Fiber x // q.1 ∈ U} => φ p.1.1 p.2 p.1.2) ∧
      Continuous (fun q : U × (ι → ℂ) =>
        (⟨q.1.1, (φ q.1.1 q.1.2).symm q.2⟩ : Σ x, Fiber x))

instance {X : Type u} [TopologicalSpace X] (E : ComplexVecBundle X) (x : X) :
    AddCommGroup (E.Fiber x) := E.addCommGroup x
instance {X : Type u} [TopologicalSpace X] (E : ComplexVecBundle X) (x : X) :
    Module ℂ (E.Fiber x) := E.module x
instance {X : Type u} [TopologicalSpace X] (E : ComplexVecBundle X) :
    TopologicalSpace (Σ x : X, E.Fiber x) := E.topSpace

/-- Isomorphism of finite-rank complex vector bundles over `X`. -/
structure VecBundleIso {X : Type u} [TopologicalSpace X]
    (E F : ComplexVecBundle X) : Type u where
  /-- Fiberwise `ℂ`-linear equivalence. -/
  equiv : ∀ x : X, E.Fiber x ≃ₗ[ℂ] F.Fiber x
  /-- Continuity of the forward bundle map. -/
  continuous_toFun :
    Continuous (fun p : Σ x, E.Fiber x => (⟨p.1, equiv p.1 p.2⟩ : Σ x, F.Fiber x))
  /-- Continuity of the inverse bundle map. -/
  continuous_invFun :
    Continuous (fun p : Σ x, F.Fiber x => (⟨p.1, (equiv p.1).symm p.2⟩ : Σ x, E.Fiber x))

/-- Pullback topology on `Σ x, PUnit` induced from `X`. -/
abbrev zeroTotalTop (X : Type u) [tX : TopologicalSpace X] :
    TopologicalSpace (Σ _ : X, PUnit.{u + 1}) :=
  TopologicalSpace.induced Sigma.fst tX

/-- The rank-`0` complex vector bundle over `X`. -/
abbrev zeroBundle (X : Type u) [TopologicalSpace X] : ComplexVecBundle X where
  Fiber _ := PUnit.{u + 1}
  topSpace := zeroTotalTop X
  continuous_proj := @continuous_induced_dom _ _ Sigma.fst _
  locally_trivial x₀ :=
    letI : TopologicalSpace (Σ _ : X, PUnit.{u + 1}) := zeroTotalTop X
    ⟨Empty, inferInstance, Set.univ, isOpen_univ, Set.mem_univ x₀,
     fun _ _ =>
       { toFun := fun _ => Empty.elim
         map_add' := fun _ _ => funext fun e => Empty.elim e
         map_smul' := fun _ _ => funext fun e => Empty.elim e
         invFun := fun _ => PUnit.unit
         left_inv := fun u => Subsingleton.elim PUnit.unit u
         right_inv := fun _ => funext fun i => Empty.elim i },
     continuous_pi (fun i => Empty.elim i),
     continuous_induced_rng.mpr (continuous_subtype_val.comp continuous_fst)⟩

/-- Direct-sum linear equivalence `((ι₁ → ℂ) × (ι₂ → ℂ)) ≃ₗ[ℂ] (ι₁ ⊕ ι₂ → ℂ)`. -/
def sumPiEquiv (ι₁ ι₂ : Type) : ((ι₁ → ℂ) × (ι₂ → ℂ)) ≃ₗ[ℂ] (ι₁ ⊕ ι₂ → ℂ) where
  toFun p := Sum.elim p.1 p.2
  map_add' _ _ := funext fun s => Sum.casesOn s (fun _ => rfl) (fun _ => rfl)
  map_smul' _ _ := funext fun s => Sum.casesOn s (fun _ => rfl) (fun _ => rfl)
  invFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  left_inv _ := rfl
  right_inv _ := funext fun s => Sum.casesOn s (fun _ => rfl) (fun _ => rfl)

/-- Pullback topology on the Whitney-sum total space `Σ x, E x × F x`. -/
abbrev whitneyTop {X : Type u} [TopologicalSpace X] (E F : ComplexVecBundle X) :
    TopologicalSpace (Σ x : X, E.Fiber x × F.Fiber x) :=
  TopologicalSpace.induced
    (fun p : Σ x : X, E.Fiber x × F.Fiber x =>
      ((⟨p.1, p.2.1⟩ : Σ x, E.Fiber x), (⟨p.1, p.2.2⟩ : Σ x, F.Fiber x)))
    instTopologicalSpaceProd

/-- Whitney sum `E ⊕ F` of two finite-rank complex vector bundles over `X`. -/
abbrev whitneySum {X : Type u} [TopologicalSpace X]
    (E F : ComplexVecBundle X) : ComplexVecBundle X where
  Fiber x := E.Fiber x × F.Fiber x
  topSpace := whitneyTop E F
  continuous_proj :=
    letI : TopologicalSpace (Σ x, E.Fiber x × F.Fiber x) := whitneyTop E F
    E.continuous_proj.comp (continuous_fst.comp
      (@continuous_induced_dom _ _
        (fun p : Σ x, E.Fiber x × F.Fiber x =>
          ((⟨p.1, p.2.1⟩ : Σ x, E.Fiber x), (⟨p.1, p.2.2⟩ : Σ x, F.Fiber x))) _))
  locally_trivial x₀ :=
    letI : TopologicalSpace (Σ x, E.Fiber x × F.Fiber x) := whitneyTop E F
    Exists.elim (E.locally_trivial x₀) fun ι₁ h₁ =>
    Exists.elim h₁ fun fι₁ h₁' =>
    Exists.elim h₁' fun U₁ hU₁ =>
    Exists.elim (F.locally_trivial x₀) fun ι₂ h₂ =>
    Exists.elim h₂ fun fι₂ h₂' =>
    Exists.elim h₂' fun U₂ hU₂ =>
    Exists.elim hU₁.2.2 fun φ₁ hφ₁ =>
    Exists.elim hU₂.2.2 fun φ₂ hφ₂ =>
    letI : Fintype ι₁ := fι₁
    letI : Fintype ι₂ := fι₂
    have hc1 : Continuous (fun p : {q : Σ x, E.Fiber x × F.Fiber x // q.1 ∈ U₁ ∩ U₂} =>
        (⟨⟨p.1.1, p.1.2.1⟩, p.2.1⟩ : {q : Σ x, E.Fiber x // q.1 ∈ U₁})) :=
      Continuous.subtype_mk
        (continuous_fst.comp (continuous_induced_dom.comp continuous_subtype_val))
        (fun p : {q : Σ x, E.Fiber x × F.Fiber x // q.1 ∈ U₁ ∩ U₂} => p.2.1)
    have hc2 : Continuous (fun p : {q : Σ x, E.Fiber x × F.Fiber x // q.1 ∈ U₁ ∩ U₂} =>
        (⟨⟨p.1.1, p.1.2.2⟩, p.2.2⟩ : {q : Σ x, F.Fiber x // q.1 ∈ U₂})) :=
      Continuous.subtype_mk
        (continuous_snd.comp (continuous_induced_dom.comp continuous_subtype_val))
        (fun p : {q : Σ x, E.Fiber x × F.Fiber x // q.1 ∈ U₁ ∩ U₂} => p.2.2)
    ⟨ι₁ ⊕ ι₂, inferInstance, U₁ ∩ U₂, hU₁.1.inter hU₂.1, ⟨hU₁.2.1, hU₂.2.1⟩,
     fun x hx => ((φ₁ x hx.1).prodCongr (φ₂ x hx.2)).trans (sumPiEquiv ι₁ ι₂),
     continuous_pi fun s => Sum.casesOn s
       (fun i => (continuous_apply i).comp (hφ₁.1.comp hc1))
       (fun j => (continuous_apply j).comp (hφ₂.1.comp hc2)),
     continuous_induced_rng.mpr (Continuous.prodMk
       (hφ₁.2.comp (Continuous.prodMk
         (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) fun q => q.1.2.1)
         (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_snd)))
       (hφ₂.2.comp (Continuous.prodMk
         (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) fun q => q.1.2.2)
         (continuous_pi fun j => (continuous_apply (Sum.inr j)).comp continuous_snd))))⟩

/-- Setoid of vector bundle isomorphism over `X`. -/
def vecBundleSetoid (X : Type u) [TopologicalSpace X] : Setoid (ComplexVecBundle X) where
  r E F := Nonempty (VecBundleIso E F)
  iseqv :=
    ⟨fun E => ⟨⟨fun x => LinearEquiv.refl ℂ (E.Fiber x), continuous_id, continuous_id⟩⟩,
     fun ⟨φ⟩ => ⟨⟨fun x => (φ.equiv x).symm, φ.continuous_invFun, φ.continuous_toFun⟩⟩,
     fun ⟨φ⟩ ⟨ψ⟩ =>
       ⟨⟨fun x => (φ.equiv x).trans (ψ.equiv x),
         ψ.continuous_toFun.comp φ.continuous_toFun,
         φ.continuous_invFun.comp ψ.continuous_invFun⟩⟩⟩

/-- Isomorphism classes of finite-rank complex vector bundles over `X`. -/
abbrev VecBundleMonoid (X : Type u) [TopologicalSpace X] : Type (u + 1) :=
  Quotient (vecBundleSetoid X)

instance {X : Type u} [tX : TopologicalSpace X] : AddCommMonoid (VecBundleMonoid X) :=
  let fstC (E F : ComplexVecBundle X) :
      @Continuous (Σ x, E.Fiber x × F.Fiber x) (Σ x, E.Fiber x) (whitneyTop E F) E.topSpace
        (fun p => ⟨p.1, p.2.1⟩) :=
    @Continuous.comp _ _ _ (whitneyTop E F) (@instTopologicalSpaceProd _ _ E.topSpace F.topSpace)
      E.topSpace _ _ (@continuous_fst _ _ E.topSpace F.topSpace)
      (@continuous_induced_dom _ _
        (fun p : Σ x, E.Fiber x × F.Fiber x =>
          ((⟨p.1, p.2.1⟩ : Σ x, E.Fiber x), (⟨p.1, p.2.2⟩ : Σ x, F.Fiber x)))
        (@instTopologicalSpaceProd _ _ E.topSpace F.topSpace))
  let sndC (E F : ComplexVecBundle X) :
      @Continuous (Σ x, E.Fiber x × F.Fiber x) (Σ x, F.Fiber x) (whitneyTop E F) F.topSpace
        (fun p => ⟨p.1, p.2.2⟩) :=
    @Continuous.comp _ _ _ (whitneyTop E F) (@instTopologicalSpaceProd _ _ E.topSpace F.topSpace)
      F.topSpace _ _ (@continuous_snd _ _ E.topSpace F.topSpace)
      (@continuous_induced_dom _ _
        (fun p : Σ x, E.Fiber x × F.Fiber x =>
          ((⟨p.1, p.2.1⟩ : Σ x, E.Fiber x), (⟨p.1, p.2.2⟩ : Σ x, F.Fiber x)))
        (@instTopologicalSpaceProd _ _ E.topSpace F.topSpace))
  let mkC {Z : Type u} {tZ : TopologicalSpace Z} (E F : ComplexVecBundle X)
      (g : Z → Σ x, E.Fiber x × F.Fiber x)
      (h₁ : @Continuous Z (Σ x, E.Fiber x) tZ E.topSpace (fun z => ⟨(g z).1, (g z).2.1⟩))
      (h₂ : @Continuous Z (Σ x, F.Fiber x) tZ F.topSpace (fun z => ⟨(g z).1, (g z).2.2⟩)) :
      @Continuous Z (Σ x, E.Fiber x × F.Fiber x) tZ (whitneyTop E F) g :=
    (@continuous_induced_rng (Σ x, E.Fiber x × F.Fiber x)
      ((Σ x, E.Fiber x) × (Σ x, F.Fiber x)) Z
      (fun p => ((⟨p.1, p.2.1⟩ : Σ x, E.Fiber x), (⟨p.1, p.2.2⟩ : Σ x, F.Fiber x)))
      g (@instTopologicalSpaceProd _ _ E.topSpace F.topSpace) tZ).mpr
      (@Continuous.prodMk _ _ _ E.topSpace F.topSpace tZ _ _ h₁ h₂)
  let addFn : VecBundleMonoid X → VecBundleMonoid X → VecBundleMonoid X :=
    Quotient.map₂ (sa := vecBundleSetoid X) (sb := vecBundleSetoid X)
      (sc := vecBundleSetoid X) whitneySum fun E₁ E₂ ⟨φ⟩ F₁ F₂ ⟨ψ⟩ =>
        ⟨{ equiv := fun x => (φ.equiv x).prodCongr (ψ.equiv x)
           continuous_toFun := mkC E₂ F₂ _
             (@Continuous.comp _ _ _ (whitneyTop E₁ F₁) E₁.topSpace E₂.topSpace _ _
               φ.continuous_toFun (fstC E₁ F₁))
             (@Continuous.comp _ _ _ (whitneyTop E₁ F₁) F₁.topSpace F₂.topSpace _ _
               ψ.continuous_toFun (sndC E₁ F₁))
           continuous_invFun := mkC E₁ F₁ _
             (@Continuous.comp _ _ _ (whitneyTop E₂ F₂) E₂.topSpace E₁.topSpace _ _
               φ.continuous_invFun (fstC E₂ F₂))
             (@Continuous.comp _ _ _ (whitneyTop E₂ F₂) F₂.topSpace F₁.topSpace _ _
               ψ.continuous_invFun (sndC E₂ F₂)) }⟩
  let commIso (E F : ComplexVecBundle X) : VecBundleIso (whitneySum E F) (whitneySum F E) :=
    { equiv := fun x => LinearEquiv.prodComm ℂ (E.Fiber x) (F.Fiber x)
      continuous_toFun := mkC F E _ (sndC E F) (fstC E F)
      continuous_invFun := mkC E F _ (sndC F E) (fstC F E) }
  let zeroAddIso (E : ComplexVecBundle X) : VecBundleIso (whitneySum (zeroBundle X) E) E :=
    { equiv := fun _ =>
        { toFun := fun p => p.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
          invFun := fun v => (PUnit.unit, v),
          left_inv := fun p => Prod.ext (Subsingleton.elim p.1 PUnit.unit) rfl,
          right_inv := fun _ => rfl }
      continuous_toFun := sndC (zeroBundle X) E
      continuous_invFun := mkC (zeroBundle X) E
        (fun p : Σ x, E.Fiber x => ⟨p.1, (PUnit.unit, p.2)⟩)
        ((@continuous_induced_rng (Σ _ : X, PUnit.{u + 1}) X (Σ x, E.Fiber x)
          Sigma.fst (fun p => ⟨p.1, PUnit.unit⟩) tX E.topSpace).mpr E.continuous_proj)
        (@continuous_id _ E.topSpace) }
  { zero := Quotient.mk (vecBundleSetoid X) (zeroBundle X)
    add := addFn
    add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun E F G => Quotient.sound
      ⟨{ equiv := fun x => LinearEquiv.prodAssoc ℂ (E.Fiber x) (F.Fiber x) (G.Fiber x)
         continuous_toFun := mkC E (whitneySum F G) _
           (@Continuous.comp _ _ _ (whitneyTop (whitneySum E F) G) (whitneyTop E F)
             E.topSpace _ _ (fstC E F) (fstC (whitneySum E F) G))
           (mkC F G _
             (@Continuous.comp _ _ _ (whitneyTop (whitneySum E F) G) (whitneyTop E F)
               F.topSpace _ _ (sndC E F) (fstC (whitneySum E F) G))
             (sndC (whitneySum E F) G))
         continuous_invFun := mkC (whitneySum E F) G _
           (mkC E F _ (fstC E (whitneySum F G))
             (@Continuous.comp _ _ _ (whitneyTop E (whitneySum F G)) (whitneyTop F G)
               F.topSpace _ _ (fstC F G) (sndC E (whitneySum F G))))
           (@Continuous.comp _ _ _ (whitneyTop E (whitneySum F G)) (whitneyTop F G)
             G.topSpace _ _ (sndC F G) (sndC E (whitneySum F G))) }⟩
    zero_add := fun a => Quotient.inductionOn a fun E => Quotient.sound ⟨zeroAddIso E⟩
    add_zero := fun a => Quotient.inductionOn a fun E =>
      Eq.trans (Quotient.sound (s := vecBundleSetoid X) ⟨commIso E (zeroBundle X)⟩)
        (Quotient.sound (s := vecBundleSetoid X) ⟨zeroAddIso E⟩)
    add_comm := fun a b => Quotient.inductionOn₂ a b fun E F => Quotient.sound ⟨commIso E F⟩
    nsmul := fun n a =>
      @nsmulRec (VecBundleMonoid X) ⟨Quotient.mk (vecBundleSetoid X) (zeroBundle X)⟩ ⟨addFn⟩ n a
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl }

/-- Topological complex `K`-theory `K⁰(X)` of a topological space `X`. -/
abbrev KTop0 (X : Type u) [TopologicalSpace X] : Type (u + 1) :=
  Algebra.GrothendieckAddGroup (VecBundleMonoid X)

/-- Class `[E] ∈ K⁰(X)` of a finite-rank complex vector bundle `E` over `X`. -/
def bundleClass {X : Type u} [TopologicalSpace X] (E : ComplexVecBundle X) : KTop0 X :=
  Algebra.GrothendieckAddGroup.of (Quotient.mk (vecBundleSetoid X) E)

/-- The `C(X)`-module `Γ(X, E)` of continuous global sections of `E`. -/
abbrev SectionSpace {X : Type u} [TopologicalSpace X] (E : ComplexVecBundle X) : Type u :=
  {s : ∀ x : X, E.Fiber x // Continuous (fun x : X => (⟨x, s x⟩ : Σ x, E.Fiber x))}

/-- A `C(X)`-linear realization of `Γ(X, E)` as a finitely generated projective `C(X)`-module:
a bijection `e : P.Carrier → Γ(X, E)` preserving addition and pointwise `C(X)`-action. -/
def IsSectionModule {X : Type u} [TopologicalSpace X]
    (E : ComplexVecBundle X) (P : FGProjMod C(X, ℂ)) : Prop :=
  ∃ e : P.Carrier → SectionSpace E,
    Function.Bijective e ∧
    (∀ (p q : P.Carrier) (x : X), (e (p + q)).1 x = (e p).1 x + (e q).1 x) ∧
    ∀ (f : C(X, ℂ)) (p : P.Carrier) (x : X), (e (f • p)).1 x = f x • (e p).1 x

/-- `IsSwanHom X swan` characterizes the Serre–Swan homomorphism `K⁰(X) →+ K₀(C(X))` sending
`[E] ↦ [Γ(X, E)]₀` for every finite-rank complex vector bundle `E` over `X`. -/
def IsSwanHom (X : Type u) [TopologicalSpace X] (swan : KTop0 X →+ K0 C(X, ℂ)) : Prop :=
  ∀ E : ComplexVecBundle X, ∃ P : FGProjMod C(X, ℂ),
    IsSectionModule E P ∧ swan (bundleClass E) = projClass P

/-- An Atiyah–Jänich index datum for `T ∈ C(X, ℱ(ℓ²(ℕ)))`: a finite-dimensional subspace
`W ⊆ ℓ²(ℕ)` transverse to `im(T_x)` for all `x ∈ X` (i.e. `im(T_x) + W = ℓ²(ℕ)`), together with
the subbundle `kerBundle = {(x, v) ∈ X × ℓ²(ℕ) | T_x v ∈ W}` (the kernel family of `q_W ∘ T`,
topologized as a subspace of `X × ℓ²(ℕ)`) and the trivial bundle `X × W`. -/
structure AtiyahJanichDatum {X : Type u} [TopologicalSpace X]
    (T : C(X, FredholmOp)) : Type (u + 1) where
  /-- Transverse finite-dimensional complex subspace `W ⊆ ℓ²(ℕ)`. -/
  W : Submodule ℂ Hilb
  finite_W : Module.Finite ℂ W
  /-- Transversality `im(T_x) + W = ℓ²(ℕ)` for every `x ∈ X`. -/
  transverse : ∀ (x : X) (y : Hilb), ∃ u : Hilb, y - (T x).1 u ∈ W
  /-- The kernel vector bundle `{(x, v) | T_x v ∈ W}` over `X`. -/
  kerBundle : ComplexVecBundle X
  /-- Fiberwise linear identification of `kerBundle.Fiber x` with `{v : ℓ²(ℕ) | T_x v ∈ W}`,
  inducing the subspace topology from `X × ℓ²(ℕ)`. -/
  kerEmbed : ∀ x : X, kerBundle.Fiber x →ₗ[ℂ] Hilb
  kerEmbed_inj : ∀ x : X, Function.Injective (kerEmbed x)
  kerEmbed_range : ∀ x : X, Set.range (kerEmbed x) = {v : Hilb | (T x).1 v ∈ W}
  kerEmbed_inducing :
    Topology.IsInducing (fun p : Σ x, kerBundle.Fiber x => (p.1, kerEmbed p.1 p.2))
  /-- The trivial bundle `X × W` over `X`. -/
  trivBundle : ComplexVecBundle X
  trivEmbed : ∀ x : X, trivBundle.Fiber x ≃ₗ[ℂ] W
  trivEmbed_inducing :
    Topology.IsInducing (fun p : Σ x, trivBundle.Fiber x => (p.1, (trivEmbed p.1 p.2 : Hilb)))

/-- `w ∈ K⁰(X)` is the Atiyah–Jänich families index `[ker(q_W ∘ T)] - [X × W]` of `T`. -/
def IsAtiyahJanichIndex {X : Type u} [TopologicalSpace X]
    (T : C(X, FredholmOp)) (w : KTop0 X) : Prop :=
  ∃ d : AtiyahJanichDatum T, w = bundleClass d.kerBundle - bundleClass d.trivBundle

/-! ### 4. Standard Hilbert `C(X)`-module `ℋ_{C(X)}`, Exel `C(X)`-Fredholm operators, and index -/

/-- The standard right Hilbert `C(X)`-module `ℋ_{C(X)} = {ξ : ℕ → C(X) | ∑_n ξ_n* ξ_n converges
in the `C*`-norm of `C(X)}` (with stabilization `ℋ_{C(X)} ⊕ C(X)^m` for Exel regularization). -/
def IsStdHilbertSeq {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ξ : ℕ → C(X, ℂ)) : Prop :=
  ∃ s : C(X, ℂ),
    Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, star (ξ n) * ξ n) Filter.atTop (nhds s)

/-- Elements of the standard Hilbert `C(X)`-module `ℋ_{C(X)}`. -/
abbrev StdHilbertMod (X : Type u) [TopologicalSpace X] [CompactSpace X] : Type u :=
  {ξ : ℕ → C(X, ℂ) // IsStdHilbertSeq ξ}

/-- Elements of the stabilized Hilbert `C(X)`-module `ℋ_{C(X)} ⊕ C(X)^m`
(`m = 0` is `ℋ_{C(X)}`). -/
abbrev ExtHilbertMod (X : Type u) [TopologicalSpace X] [CompactSpace X] (m : ℕ) : Type u :=
  StdHilbertMod X × (Fin m → C(X, ℂ))

/-- The `C(X)`-valued inner product predicate `⟨u, v⟩ = g` on `ℋ_{C(X)} ⊕ C(X)^m`. -/
def HasExtInner {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v : ExtHilbertMod X m) (g : C(X, ℂ)) : Prop :=
  Filter.Tendsto
    (fun N => (∑ n ∈ Finset.range N, star (u.1.1 n) * v.1.1 n) +
      ∑ i : Fin m, star (u.2 i) * v.2 i)
    Filter.atTop (nhds g)

/-- Predicate `‖u‖² = r` (equivalently `‖⟨u, u⟩‖ = r`) on `ℋ_{C(X)} ⊕ C(X)^m`. -/
def HasExtNormSq {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : ExtHilbertMod X m) (r : ℝ) : Prop :=
  ∃ g : C(X, ℂ), HasExtInner u u g ∧ r = ‖g‖

/-- Pointwise addition predicate `w = u + v` on `ℋ_{C(X)} ⊕ C(X)^m`. -/
def IsExtAdd {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v w : ExtHilbertMod X m) : Prop :=
  (∀ n : ℕ, w.1.1 n = u.1.1 n + v.1.1 n) ∧ ∀ i : Fin m, w.2 i = u.2 i + v.2 i

/-- Pointwise subtraction predicate `w = u - v` on `ℋ_{C(X)} ⊕ C(X)^m`. -/
def IsExtSub {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v w : ExtHilbertMod X m) : Prop :=
  (∀ n : ℕ, w.1.1 n = u.1.1 n - v.1.1 n) ∧ ∀ i : Fin m, w.2 i = u.2 i - v.2 i

/-- Right `C(X)`-module action predicate `w = u · f` on `ℋ_{C(X)} ⊕ C(X)^m`. -/
def IsExtSmul {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : ExtHilbertMod X m) (f : C(X, ℂ)) (w : ExtHilbertMod X m) : Prop :=
  (∀ n : ℕ, w.1.1 n = u.1.1 n * f) ∧ ∀ i : Fin m, w.2 i = u.2 i * f

/-- An adjointable operator on `ℋ_{C(X)} ⊕ C(X)^m` (`ℒ_{C(X)}(ℋ_{C(X)} ⊕ C(X)^m)`). -/
structure ExtAdjOp (X : Type u) [TopologicalSpace X] [CompactSpace X] (m : ℕ) : Type u where
  /-- Forward operator. -/
  toFun : ExtHilbertMod X m → ExtHilbertMod X m
  /-- Adjoint operator. -/
  adjFun : ExtHilbertMod X m → ExtHilbertMod X m
  /-- Adjoint relation `⟨u, S v⟩ = ⟨S* u, v⟩` in `C(X)`. -/
  is_adjoint : ∀ (u v : ExtHilbertMod X m) (g : C(X, ℂ)),
    HasExtInner u (toFun v) g ↔ HasExtInner (adjFun u) v g

/-- An adjointable operator on `ℋ_{C(X)}`. -/
abbrev AdjOp (X : Type u) [TopologicalSpace X] [CompactSpace X] : Type u :=
  ExtAdjOp X 0

/-- Identity adjointable operator on `ℋ_{C(X)} ⊕ C(X)^m`. -/
def ExtAdjOp.id (X : Type u) [TopologicalSpace X] [CompactSpace X] (m : ℕ) : ExtAdjOp X m where
  toFun u := u
  adjFun u := u
  is_adjoint _ _ _ := Iff.rfl

/-- Composition of adjointable operators on `ℋ_{C(X)} ⊕ C(X)^m`. -/
def ExtAdjOp.comp {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (S R : ExtAdjOp X m) : ExtAdjOp X m where
  toFun u := S.toFun (R.toFun u)
  adjFun u := R.adjFun (S.adjFun u)
  is_adjoint u v g := (S.is_adjoint u (R.toFun v) g).trans (R.is_adjoint (S.adjFun u) v g)

/-- An operator `K` is `C(X)`-finite-rank (a finite sum `∑_j θ_{a_j, b_j}`, where
`θ_{a, b}(w) = a · ⟨b, w⟩`). -/
def IsExtFiniteRank {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (K : ExtHilbertMod X m → ExtHilbertMod X m) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → ExtHilbertMod X m),
    ∀ w : ExtHilbertMod X m, ∃ g : Fin k → C(X, ℂ),
      (∀ j, HasExtInner (b j) w (g j)) ∧
      (∀ n, (K w).1.1 n = ∑ j, (a j).1.1 n * g j) ∧
      ∀ i, (K w).2 i = ∑ j, (a j).2 i * g j

/-- Operator-norm closeness `‖D₁ - D₂‖ ≤ ε` between two maps on `ℋ_{C(X)} ⊕ C(X)^m`. -/
def OpDistLe {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (D K : ExtHilbertMod X m → ExtHilbertMod X m) (ε : ℝ) : Prop :=
  ∀ (w diff : ExtHilbertMod X m) (rw rd : ℝ),
    IsExtSub (D w) (K w) diff → HasExtNormSq w rw → HasExtNormSq diff rd →
    rd ≤ ε ^ 2 * rw

/-- `D` is `C(X)`-compact if it lies in the operator-norm closure of the `C(X)`-finite-rank
operators on `ℋ_{C(X)} ⊕ C(X)^m`. -/
def IsExtCompactMap {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (D : ExtHilbertMod X m → ExtHilbertMod X m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ExtHilbertMod X m → ExtHilbertMod X m,
    IsExtFiniteRank K ∧ OpDistLe D K ε

/-- Exel's Definition 3.1: `S ∈ ℒ_{C(X)}(ℋ_{C(X)} ⊕ C(X)^m)` is `C(X)`-Fredholm if it admits a
parametrix `R` with `1 - R S` and `1 - S R` both `C(X)`-compact. -/
def IsExtFredholm {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (S : ExtAdjOp X m) : Prop :=
  ∃ R : ExtAdjOp X m,
    (∀ ε : ℝ, 0 < ε → ∃ K, IsExtFiniteRank K ∧
      ∀ (w d₁ d₂ : ExtHilbertMod X m) (rw rd : ℝ),
        IsExtSub w (R.toFun (S.toFun w)) d₁ → IsExtSub d₁ (K w) d₂ →
        HasExtNormSq w rw → HasExtNormSq d₂ rd → rd ≤ ε ^ 2 * rw) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K, IsExtFiniteRank K ∧
      ∀ (w d₁ d₂ : ExtHilbertMod X m) (rw rd : ℝ),
        IsExtSub w (S.toFun (R.toFun w)) d₁ → IsExtSub d₁ (K w) d₂ →
        HasExtNormSq w rw → HasExtNormSq d₂ rd → rd ≤ ε ^ 2 * rw)

/-- The type `ℱ(ℋ_{C(X)})` of Exel `C(X)`-Fredholm operators on `ℋ_{C(X)}`. -/
abbrev ExelFredholmOp (X : Type u) [TopologicalSpace X] [CompactSpace X] : Type u :=
  {S : AdjOp X // IsExtFredholm S}

/-- An adjointable operator `U` is regular (has closed complemented range / a pseudo-inverse `R`
satisfying `U R U = U` and `R U R = R`, Exel §2–3). -/
def IsExtRegular {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (U : ExtAdjOp X m) : Prop :=
  ∃ R : ExtAdjOp X m,
    (∀ w, U.toFun (R.toFun (U.toFun w)) = U.toFun w) ∧
    ∀ w, R.toFun (U.toFun (R.toFun w)) = R.toFun w

/-- `U` is a `C(X)`-compact perturbation of `S ⊕ 0_{C(X)^m}` on `ℋ_{C(X)} ⊕ C(X)^m`. -/
def IsCompactPerturbationOf {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (U : ExtAdjOp X m) (S : AdjOp X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K, IsExtFiniteRank K ∧
    ∀ (w d₁ d₂ : ExtHilbertMod X m) (rw rd : ℝ),
      IsExtSub (U.toFun w) ((S.toFun (w.1, Fin.elim0)).1, 0) d₁ →
      IsExtSub d₁ (K w) d₂ →
      HasExtNormSq w rw → HasExtNormSq d₂ rd → rd ≤ ε ^ 2 * rw

/-- `P` is `C(X)`-linearly isomorphic to `ker U ⊆ ℋ_{C(X)} ⊕ C(X)^m`. -/
def IsKernelModule {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (U : ExtAdjOp X m) (P : FGProjMod C(X, ℂ)) : Prop :=
  ∃ ι : P.Carrier → ExtHilbertMod X m,
    Function.Injective ι ∧
    Set.range ι = {w | (∀ n, (U.toFun w).1.1 n = 0) ∧ ∀ i, (U.toFun w).2 i = 0} ∧
    (∀ p q, IsExtAdd (ι p) (ι q) (ι (p + q))) ∧
    ∀ (f : C(X, ℂ)) p, IsExtSmul (ι p) f (ι (f • p))

/-- `Q` is `C(X)`-linearly isomorphic to `coker U = (ℋ_{C(X)} ⊕ C(X)^m) / im U`. -/
def IsCokernelModule {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (U : ExtAdjOp X m) (Q : FGProjMod C(X, ℂ)) : Prop :=
  ∃ π : ExtHilbertMod X m → Q.Carrier,
    Function.Surjective π ∧
    {w | π w = 0} = Set.range U.toFun ∧
    (∀ u v w, IsExtAdd u v w → π w = π u + π v) ∧
    ∀ u (f : C(X, ℂ)) w, IsExtSmul u f w → π w = f • π u

/-- An Exel regularization datum (Exel Lemma 3.8 & Definitions 3.4, 3.10) for `S ∈ ℱ(ℋ_{C(X)})`:
a regular `C(X)`-Fredholm compact perturbation `U` of `S ⊕ 0_{C(X)^m}` on `ℋ_{C(X)} ⊕ C(X)^m`,
with its finitely generated projective kernel and cokernel modules (for `m = 0` and regular `S`,
`U = S` gives `[ker S]₀ - [coker S]₀`). -/
structure ExelRegularization {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (S : AdjOp X) : Type (u + 1) where
  /-- Stabilization rank `m : ℕ`. -/
  m : ℕ
  /-- Regularized `C(X)`-Fredholm operator on `ℋ_{C(X)} ⊕ C(X)^m`. -/
  regOp : ExtAdjOp X m
  isFredholm : IsExtFredholm regOp
  isRegular : IsExtRegular regOp
  isPerturbation : IsCompactPerturbationOf regOp S
  /-- Finitely generated projective kernel module `ker U`. -/
  kerMod : FGProjMod C(X, ℂ)
  isKernel : IsKernelModule regOp kerMod
  /-- Finitely generated projective cokernel module `coker U`. -/
  cokerMod : FGProjMod C(X, ℂ)
  isCokernel : IsCokernelModule regOp cokerMod

/-- Exel's Fredholm index relation `ind(S) = [ker U]₀ - [coker U]₀ ∈ K₀(C(X))` (Exel 3.4, 3.10). -/
def IsExelIndex {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (S : AdjOp X) (z : K0 C(X, ℂ)) : Prop :=
  ∃ r : ExelRegularization S, z = projClass r.kerMod - projClass r.cokerMod

/-- Same-index setoid on `ℱ(ℋ_{C(X)})` (Exel Corollary 3.17). -/
def exelSetoid {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (indExel : ExelFredholmOp X → K0 C(X, ℂ)) : Setoid (ExelFredholmOp X) where
  r S₁ S₂ := indExel S₁ = indExel S₂
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- The set `F(C(X))` of same-index classes of `C(X)`-Fredholm operators on `ℋ_{C(X)}`. -/
def ExelClasses {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (indExel : ExelFredholmOp X → K0 C(X, ℂ)) : Type u :=
  Quotient (exelSetoid indExel)

/-- The class `[S] ∈ F(C(X))` of `S ∈ ℱ(ℋ_{C(X)})`. -/
def exelClass {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (indExel : ExelFredholmOp X → K0 C(X, ℂ)) (S : ExelFredholmOp X) : ExelClasses indExel :=
  Quotient.mk (exelSetoid indExel) S

/-- The induced index map `ind : F(C(X)) → K₀(C(X))`. -/
def exelClassIndex {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (indExel : ExelFredholmOp X → K0 C(X, ℂ)) : ExelClasses indExel → K0 C(X, ℂ) :=
  Quotient.lift indExel fun _ _ h => h

/-- `S ∈ ℒ_{C(X)}(ℋ_{C(X)})` is the operator `T̂ : ξ ↦ (x ↦ T_x(ξ(x)))` induced by
`T ∈ C(X, ℱ(ℓ²(ℕ)))`. -/
def IsInducedOp {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (T : C(X, FredholmOp)) (S : AdjOp X) : Prop :=
  ∀ (ξ : StdHilbertMod X) (x : X),
    ∃ hξ : Memℓp (fun k => ξ.1 k x) 2,
      ∀ n : ℕ, (S.toFun (ξ, Fin.elim0)).1.1 n x = ((T x).1 ⟨fun k => ξ.1 k x, hξ⟩) n

/-! ### 5. Main theorem -/

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      (∀ T : C(X, FredholmOp), ∃! S : ExelFredholmOp X, IsInducedOp T S.1) ∧
      (∃! indAJ : FredholmHomotopyClasses X → KTop0 X,
        ∀ T : C(X, FredholmOp), IsAtiyahJanichIndex T (indAJ (homotopyClass T))) ∧
      (∃! indExel : ExelFredholmOp X → K0 C(X, ℂ),
        ∀ S : ExelFredholmOp X, IsExelIndex S.1 (indExel S)) ∧
      (∃! swan : KTop0 X →+ K0 C(X, ℂ), IsSwanHom X swan) ∧
      ∀ (indAJ : FredholmHomotopyClasses X → KTop0 X)
        (indExel : ExelFredholmOp X → K0 C(X, ℂ))
        (swan : KTop0 X →+ K0 C(X, ℂ)),
        (∀ T, IsAtiyahJanichIndex T (indAJ (homotopyClass T))) →
        (∀ S, IsExelIndex S.1 (indExel S)) →
        IsSwanHom X swan →
        ∃ hatMap : FredholmHomotopyClasses X → ExelClasses indExel,
          (∀ (T : C(X, FredholmOp)) (S : ExelFredholmOp X),
            IsInducedOp T S.1 → hatMap (homotopyClass T) = exelClass indExel S) ∧
          ∀ c : FredholmHomotopyClasses X,
            exelClassIndex indExel (hatMap c) = swan (indAJ c) := by
  sorry

end OMA.S_mo_435239
