import Mathlib

/-!
# Contracting Fano divisors

Suppose we are given a smooth complex algebraic variety `X` with a smooth, irreducible divisor `D`
such that `D` is Fano and the normal bundle `L` to `D` is anti-ample, and we contract `D` to a
point in the category of complex analytic spaces. This file formalizes the question asking whether
the analytic isomorphism type of the resulting singularity is determined solely by `(D, L)` (as
opposed to higher-order infinitesimal information of `D` inside `X`).

Source: https://mathoverflow.net/questions/106389
-/

namespace OMA.S_mo_106389

open scoped Topology

/-! ### Complex affine and projective spaces and polynomial differentials -/

/-- Complex affine `n`-space `ℂ^n`. -/
abbrev CAff (n : ℕ) : Type := Fin n → ℂ

/-- Nonzero vectors in `ℂ^{N+1}`, whose quotient by `ℂˣ` is `ℂℙ^N`. -/
def CProjCone (N : ℕ) : Type := {v : Fin (N + 1) → ℂ // v ≠ 0}

noncomputable instance instTopCProjCone (N : ℕ) : TopologicalSpace (CProjCone N) :=
  instTopologicalSpaceSubtype

/-- Projective equivalence relation on `ℂ^{N+1} \ {0}`. -/
def cprojSetoid (N : ℕ) : Setoid (CProjCone N) where
  r u v := ∃ c : ℂ, c ≠ 0 ∧ u.1 = c • v.1
  iseqv :=
    ⟨fun u => ⟨1, one_ne_zero, (one_smul ℂ u.1).symm⟩,
     fun ⟨c, hc, h⟩ =>
       ⟨c⁻¹, inv_ne_zero hc, ((congrArg (c⁻¹ • ·) h).trans (inv_smul_smul₀ hc _)).symm⟩,
     fun ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ =>
       ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂,
        h₁.trans ((congrArg (c₁ • ·) h₂).trans (mul_smul c₁ c₂ _).symm)⟩⟩

/-- Complex projective `N`-space `ℂℙ^N` with the quotient topology. -/
def CProj (N : ℕ) : Type := Quotient (cprojSetoid N)

noncomputable instance instTopCProj (N : ℕ) : TopologicalSpace (CProj N) :=
  instTopologicalSpaceQuotient

/-- Standard homogeneous projection `ℂ^{N+1} \ {0} → ℂℙ^N`. -/
def cprojMk {N : ℕ} (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) : CProj N :=
  Quotient.mk (cprojSetoid N) ⟨v, hv⟩

/-- Standard affine open chart `U_k = {[v] ∈ ℂℙ^N | v_k ≠ 0}`. -/
def cprojChartOpen (N : ℕ) (k : Fin (N + 1)) : Set (CProj N) :=
  {p | ∀ u : CProjCone N, Quotient.mk (cprojSetoid N) u = p → u.1 k ≠ 0}

/-- Inhomogeneous coordinate ratio `v_m / v_k` on `U_k ⊆ ℂℙ^N`. -/
noncomputable def cprojRatio {N : ℕ} (k m : Fin (N + 1)) (p : CProj N) : ℂ :=
  (Quotient.out p).1 m / (Quotient.out p).1 k

/-- Formal `ℂ`-linear differential of a complex polynomial `P` at `z ∈ ℂ^n`. -/
noncomputable def polyDiff {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (z : CAff n) :
    CAff n →ₗ[ℂ] ℂ :=
  ∑ a : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv a P) • LinearMap.proj a

/-- Formal `ℂ`-linear differential of a rational function `P / Q` at `z ∈ ℂ^n`. -/
noncomputable def ratDiff {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) (z : CAff n) :
    CAff n →ₗ[ℂ] ℂ :=
  (MvPolynomial.eval z Q ^ 2)⁻¹ •
    (MvPolynomial.eval z Q • polyDiff P z - MvPolynomial.eval z P • polyDiff Q z)

/-- Jacobian linear map `ℂ^n →ₗ[ℂ] ℂ^r` of a tuple of polynomials at `z`. -/
noncomputable def polyJacobian {n r : ℕ} (eqs : Fin r → MvPolynomial (Fin n) ℂ) (z : CAff n) :
    CAff n →ₗ[ℂ] (Fin r → ℂ) :=
  LinearMap.pi (fun k => polyDiff (eqs k) z)

/-- Basic affine algebraic locus `{z ∈ ℂ^n | (∀ k, eqs k z = 0) ∧ loc z ≠ 0}`. -/
def affineLocus {n r : ℕ} (eqs : Fin r → MvPolynomial (Fin n) ℂ)
    (loc : MvPolynomial (Fin n) ℂ) : Set (CAff n) :=
  {z | (∀ k, MvPolynomial.eval z (eqs k) = 0) ∧ MvPolynomial.eval z loc ≠ 0}

/-! ### Smooth complex algebraic varieties, morphisms, and tangent spaces -/

/-- A smooth separated complex algebraic variety of pure dimension `dim`, presented by a finite
atlas of smooth affine algebraic charts satisfying the Jacobian criterion with rational regular
transition maps, endowed with the Hausdorff classical analytic topology. -/
structure SmoothComplexVariety where
  Carrier : Type
  [top : TopologicalSpace Carrier]
  [t2 : T2Space Carrier]
  dim : ℕ
  Idx : Type
  [finIdx : Fintype Idx]
  amb : Idx → ℕ
  numEq : Idx → ℕ
  domain : Idx → Set Carrier
  isOpen_domain : ∀ i, IsOpen (domain i)
  cover : ∀ x : Carrier, ∃ i, x ∈ domain i
  eqs : ∀ i, Fin (numEq i) → MvPolynomial (Fin (amb i)) ℂ
  loc : ∀ i, MvPolynomial (Fin (amb i)) ℂ
  toAff : ∀ i, Carrier → CAff (amb i)
  mapsTo : ∀ i, Set.MapsTo (toAff i) (domain i) (affineLocus (eqs i) (loc i))
  surjOn : ∀ i, Set.SurjOn (toAff i) (domain i) (affineLocus (eqs i) (loc i))
  injOn : ∀ i, Set.InjOn (toAff i) (domain i)
  continuousOn_toAff : ∀ i, ContinuousOn (toAff i) (domain i)
  isOpenMap_toAff : ∀ i (U : Set Carrier), IsOpen U → U ⊆ domain i →
    ∃ W : Set (CAff (amb i)), IsOpen W ∧ toAff i '' U = W ∩ affineLocus (eqs i) (loc i)
  jacobian_smooth : ∀ i z, z ∈ affineLocus (eqs i) (loc i) →
    ∃ S : Finset (Fin (numEq i)),
      S.card + dim = amb i ∧
      Function.Surjective (fun v : CAff (amb i) => fun k : S => polyDiff (eqs i k.1) z v) ∧
      ∃ Ω : Set (CAff (amb i)), IsOpen Ω ∧ z ∈ Ω ∧
        ∀ w ∈ Ω, (∀ k : S, MvPolynomial.eval w (eqs i k.1) = 0) →
          ∀ k : Fin (numEq i), MvPolynomial.eval w (eqs i k) = 0
  transition_reg : ∀ i j x, x ∈ domain i ∩ domain j →
    ∀ c : Fin (amb j), ∃ P Q : MvPolynomial (Fin (amb i)) ℂ,
      MvPolynomial.eval (toAff i x) Q ≠ 0 ∧
      ∀ y ∈ domain i ∩ domain j, MvPolynomial.eval (toAff i y) Q ≠ 0 →
        toAff j y c * MvPolynomial.eval (toAff i y) Q = MvPolynomial.eval (toAff i y) P

instance instVarietyTop (X : SmoothComplexVariety) : TopologicalSpace X.Carrier := X.top
instance instVarietyT2 (X : SmoothComplexVariety) : T2Space X.Carrier := X.t2
instance instVarietyFinIdx (X : SmoothComplexVariety) : Fintype X.Idx := X.finIdx

/-- Zariski-open subsets of a smooth complex algebraic variety. -/
def IsZariskiOpen (X : SmoothComplexVariety) (U : Set X.Carrier) : Prop :=
  ∀ i x, x ∈ U ∩ X.domain i →
    ∃ Q : MvPolynomial (Fin (X.amb i)) ℂ,
      MvPolynomial.eval (X.toAff i x) Q ≠ 0 ∧
      ∀ y ∈ X.domain i, MvPolynomial.eval (X.toAff i y) Q ≠ 0 → y ∈ U

/-- Irreducibility of a smooth complex algebraic variety in the Zariski topology. -/
def IsIrreducibleVariety (X : SmoothComplexVariety) : Prop :=
  Nonempty X.Carrier ∧
  ∀ U V : Set X.Carrier, IsZariskiOpen X U → IsZariskiOpen X V →
    U.Nonempty → V.Nonempty → (U ∩ V).Nonempty

/-- Regular algebraic functions `U → ℂ` on a subset `U` of `X`. -/
def IsRegularOn (X : SmoothComplexVariety) (U : Set X.Carrier) (f : X.Carrier → ℂ) : Prop :=
  ∀ x ∈ U, ∃ i, x ∈ X.domain i ∧
    ∃ P Q : MvPolynomial (Fin (X.amb i)) ℂ,
      MvPolynomial.eval (X.toAff i x) Q ≠ 0 ∧
      ∀ y ∈ U ∩ X.domain i, MvPolynomial.eval (X.toAff i y) Q ≠ 0 →
        f y * MvPolynomial.eval (X.toAff i y) Q = MvPolynomial.eval (X.toAff i y) P

/-- Zariski tangent space `T_x X` in chart `i`, given by `ker (d(eqs i)_z)`. -/
noncomputable def ChartTangent (X : SmoothComplexVariety) (i : X.Idx) (x : X.Carrier) :
    Submodule ℂ (CAff (X.amb i)) :=
  LinearMap.ker (polyJacobian (X.eqs i) (X.toAff i x))

/-- Predicate asserting that `L : T_x X →ₗ[ℂ] ℂ` is the differential at `x` (in chart `i`) of
the regular function `f` on `U`. -/
def IsRegDiffAt (X : SmoothComplexVariety) (f : X.Carrier → ℂ) (U : Set X.Carrier)
    (i : X.Idx) (x : X.Carrier) (L : ChartTangent X i x →ₗ[ℂ] ℂ) : Prop :=
  ∃ P Q : MvPolynomial (Fin (X.amb i)) ℂ,
    MvPolynomial.eval (X.toAff i x) Q ≠ 0 ∧
    (∀ y ∈ U ∩ X.domain i, MvPolynomial.eval (X.toAff i y) Q ≠ 0 →
      f y * MvPolynomial.eval (X.toAff i y) Q = MvPolynomial.eval (X.toAff i y) P) ∧
    ∀ v : ChartTangent X i x, L v = ratDiff P Q (X.toAff i x) v.1

/-- A morphism of smooth complex algebraic varieties. -/
structure VarietyHom (X Y : SmoothComplexVariety) where
  toFun : X.Carrier → Y.Carrier
  continuous_toFun : Continuous toFun
  regular_toFun : ∀ x : X.Carrier, ∀ i j, x ∈ X.domain i → toFun x ∈ Y.domain j →
    ∀ c : Fin (Y.amb j), ∃ P Q : MvPolynomial (Fin (X.amb i)) ℂ,
      MvPolynomial.eval (X.toAff i x) Q ≠ 0 ∧
      ∀ x' ∈ X.domain i, toFun x' ∈ Y.domain j → MvPolynomial.eval (X.toAff i x') Q ≠ 0 →
        Y.toAff j (toFun x') c * MvPolynomial.eval (X.toAff i x') Q =
          MvPolynomial.eval (X.toAff i x') P

/-- An isomorphism of smooth complex algebraic varieties. -/
structure VarietyIso (X Y : SmoothComplexVariety) where
  hom : VarietyHom X Y
  inv : VarietyHom Y X
  left_inv : ∀ x, inv.toFun (hom.toFun x) = x
  right_inv : ∀ y, hom.toFun (inv.toFun y) = y

/-- Identity morphism on a smooth complex algebraic variety. -/
def VarietyHom.id (X : SmoothComplexVariety) : VarietyHom X X where
  toFun x := x
  continuous_toFun := continuous_id
  regular_toFun x i j hi hj c :=
    let ⟨P, Q, hQ, hPQ⟩ := X.transition_reg i j x ⟨hi, hj⟩ c
    ⟨P, Q, hQ, fun x' hxi hxj => hPQ x' ⟨hxi, hxj⟩⟩

/-- Predicate asserting that `dφ : T_x X →ₗ[ℂ] T_{f x} Y` is the differential of `f` at `x` in
charts `i` and `j`. -/
def IsHomDiffAt {X Y : SmoothComplexVariety} (f : VarietyHom X Y) (x : X.Carrier)
    (i : X.Idx) (j : Y.Idx)
    (dφ : ChartTangent X i x →ₗ[ℂ] ChartTangent Y j (f.toFun x)) : Prop :=
  ∀ c : Fin (Y.amb j), ∃ P Q : MvPolynomial (Fin (X.amb i)) ℂ,
    MvPolynomial.eval (X.toAff i x) Q ≠ 0 ∧
    (∀ x' ∈ X.domain i, f.toFun x' ∈ Y.domain j → MvPolynomial.eval (X.toAff i x') Q ≠ 0 →
      Y.toAff j (f.toFun x') c * MvPolynomial.eval (X.toAff i x') Q =
        MvPolynomial.eval (X.toAff i x') P) ∧
    ∀ v : ChartTangent X i x, (dφ v).1 c = ratDiff P Q (X.toAff i x) v.1

/-! ### Algebraic line bundles, (anti-)ampleness, canonical bundle, Fano, and normal bundle -/

/-- An algebraic line bundle on `X`, given by a Zariski-open trivializing cover and a regular
nowhere-vanishing transition 1-cocycle `trans a b` (in the local frame convention
`e_b = trans a b • e_a`, so sections satisfy `σ_a = trans a b * σ_b`). -/
structure AlgLineBundle (X : SmoothComplexVariety) where
  Idx : Type
  coverOpen : Idx → Set X.Carrier
  isZariskiOpen_cover : ∀ a, IsZariskiOpen X (coverOpen a)
  covers : ∀ x : X.Carrier, ∃ a, x ∈ coverOpen a
  trans : Idx → Idx → X.Carrier → ℂ
  reg_trans : ∀ a b, IsRegularOn X (coverOpen a ∩ coverOpen b) (trans a b)
  trans_ne_zero : ∀ a b x, x ∈ coverOpen a ∩ coverOpen b → trans a b x ≠ 0
  trans_refl : ∀ a x, x ∈ coverOpen a → trans a a x = 1
  trans_cocycle : ∀ a b c x, x ∈ coverOpen a ∩ coverOpen b ∩ coverOpen c →
    trans a c x = trans a b x * trans b c x

/-- Isomorphism of algebraic line bundles on `X` (sending frame `e¹_a` to `gauge a b • e²_b`). -/
structure AlgLineBundleIso {X : SmoothComplexVariety} (L₁ L₂ : AlgLineBundle X) where
  gauge : L₁.Idx → L₂.Idx → X.Carrier → ℂ
  reg_gauge : ∀ a b, IsRegularOn X (L₁.coverOpen a ∩ L₂.coverOpen b) (gauge a b)
  gauge_ne_zero : ∀ a b x, x ∈ L₁.coverOpen a ∩ L₂.coverOpen b → gauge a b x ≠ 0
  gauge_left : ∀ a₁ a₂ b x,
    x ∈ L₁.coverOpen a₁ ∩ L₁.coverOpen a₂ ∩ L₂.coverOpen b →
    gauge a₂ b x = L₁.trans a₁ a₂ x * gauge a₁ b x
  gauge_right : ∀ a b₁ b₂ x,
    x ∈ L₁.coverOpen a ∩ (L₂.coverOpen b₁ ∩ L₂.coverOpen b₂) →
    gauge a b₁ x = gauge a b₂ x * L₂.trans b₁ b₂ x

/-- Pullback relation `L_X ≅ f^* L_Y` of an algebraic line bundle `L_Y` along `f : X → Y`. -/
def IsPullbackLineBundle {X Y : SmoothComplexVariety} (f : VarietyHom X Y)
    (L_Y : AlgLineBundle Y) (L_X : AlgLineBundle X) : Prop :=
  ∃ gauge : L_X.Idx → L_Y.Idx → X.Carrier → ℂ,
    (∀ a b, IsRegularOn X (L_X.coverOpen a ∩ (f.toFun ⁻¹' L_Y.coverOpen b)) (gauge a b)) ∧
    (∀ a b x, x ∈ L_X.coverOpen a ∩ (f.toFun ⁻¹' L_Y.coverOpen b) → gauge a b x ≠ 0) ∧
    (∀ a₁ a₂ b x,
      x ∈ L_X.coverOpen a₁ ∩ L_X.coverOpen a₂ ∩ (f.toFun ⁻¹' L_Y.coverOpen b) →
      gauge a₂ b x = L_X.trans a₁ a₂ x * gauge a₁ b x) ∧
    (∀ a b₁ b₂ x,
      x ∈ L_X.coverOpen a ∩ (f.toFun ⁻¹' (L_Y.coverOpen b₁ ∩ L_Y.coverOpen b₂)) →
      gauge a b₁ x = gauge a b₂ x * L_Y.trans b₁ b₂ (f.toFun x))

/-- Dual algebraic line bundle `L^∨`, with inverse transition cocycle `(trans a b)⁻¹`. -/
noncomputable def AlgLineBundle.dual {X : SmoothComplexVariety} (L : AlgLineBundle X) :
    AlgLineBundle X where
  Idx := L.Idx
  coverOpen := L.coverOpen
  isZariskiOpen_cover := L.isZariskiOpen_cover
  covers := L.covers
  trans a b x := (L.trans a b x)⁻¹
  reg_trans a b x hx :=
    let ⟨i, hi, P, Q, hQ, hPQ⟩ := L.reg_trans a b x hx
    have hP : MvPolynomial.eval (X.toAff i x) P ≠ 0 := fun h0 =>
      mul_ne_zero (L.trans_ne_zero a b x hx) hQ ((hPQ x ⟨hx, hi⟩ hQ).trans h0)
    ⟨i, hi, Q * Q, P * Q,
      fun h0 => mul_ne_zero hP hQ ((map_mul (MvPolynomial.eval (X.toAff i x)) P Q).symm.trans h0),
      fun y hy hPQy =>
        have hPQy' : MvPolynomial.eval (X.toAff i y) P *
            MvPolynomial.eval (X.toAff i y) Q ≠ 0 :=
          fun h0 => hPQy ((map_mul (MvPolynomial.eval (X.toAff i y)) P Q).trans h0)
        have hQy : MvPolynomial.eval (X.toAff i y) Q ≠ 0 := right_ne_zero_of_mul hPQy'
        have hfy : L.trans a b y ≠ 0 := L.trans_ne_zero a b y hy.1
        have hrel : L.trans a b y * MvPolynomial.eval (X.toAff i y) Q =
            MvPolynomial.eval (X.toAff i y) P := hPQ y hy hQy
        calc
          (L.trans a b y)⁻¹ * MvPolynomial.eval (X.toAff i y) (P * Q)
              = (L.trans a b y)⁻¹ *
                  ((L.trans a b y * MvPolynomial.eval (X.toAff i y) Q) *
                    MvPolynomial.eval (X.toAff i y) Q) :=
                congrArg ((L.trans a b y)⁻¹ * ·)
                  ((map_mul (MvPolynomial.eval (X.toAff i y)) P Q).trans
                    (congrArg (· * MvPolynomial.eval (X.toAff i y) Q) hrel.symm))
          _ = MvPolynomial.eval (X.toAff i y) Q * MvPolynomial.eval (X.toAff i y) Q :=
                (mul_assoc (L.trans a b y)⁻¹ _ _).symm.trans
                  (congrArg (· * MvPolynomial.eval (X.toAff i y) Q)
                    (inv_mul_cancel_left₀ hfy _))
          _ = MvPolynomial.eval (X.toAff i y) (Q * Q) :=
                (map_mul (MvPolynomial.eval (X.toAff i y)) Q Q).symm⟩
  trans_ne_zero a b x hx := inv_ne_zero (L.trans_ne_zero a b x hx)
  trans_refl a x hx := (congrArg Inv.inv (L.trans_refl a x hx)).trans inv_one
  trans_cocycle a b c x hx :=
    ((congrArg Inv.inv (L.trans_cocycle a b c x hx)).trans
      (mul_inv_rev (L.trans a b x) (L.trans b c x))).trans (mul_comm _ _)

/-- `m`-th tensor power `L^{⊗ m}` (`m : ℕ`) of an algebraic line bundle `L`. -/
def AlgLineBundle.pow {X : SmoothComplexVariety} (L : AlgLineBundle X) (m : ℕ) :
    AlgLineBundle X where
  Idx := L.Idx
  coverOpen := L.coverOpen
  isZariskiOpen_cover := L.isZariskiOpen_cover
  covers := L.covers
  trans a b x := L.trans a b x ^ m
  reg_trans a b x hx :=
    let ⟨i, hi, P, Q, hQ, hPQ⟩ := L.reg_trans a b x hx
    ⟨i, hi, P ^ m, Q ^ m,
      fun h0 => pow_ne_zero m hQ ((map_pow (MvPolynomial.eval (X.toAff i x)) Q m).symm.trans h0),
      fun y hy hQmy =>
        if hm : m = 0 then
          hm.symm ▸ (calc
            L.trans a b y ^ 0 * MvPolynomial.eval (X.toAff i y) (Q ^ 0)
                = 1 * 1 := congrArg₂ (· * ·) (pow_zero _)
                    ((map_pow (MvPolynomial.eval (X.toAff i y)) Q 0).trans (pow_zero _))
            _ = MvPolynomial.eval (X.toAff i y) (P ^ 0) :=
                  (mul_one 1).trans
                    ((map_pow (MvPolynomial.eval (X.toAff i y)) P 0).trans (pow_zero _)).symm)
        else
          have hQy : MvPolynomial.eval (X.toAff i y) Q ≠ 0 := fun h0 =>
            hQmy ((map_pow (MvPolynomial.eval (X.toAff i y)) Q m).trans
              ((congrArg (· ^ m) h0).trans (zero_pow hm)))
          calc
            L.trans a b y ^ m * MvPolynomial.eval (X.toAff i y) (Q ^ m)
                = (L.trans a b y * MvPolynomial.eval (X.toAff i y) Q) ^ m :=
                  (congrArg (L.trans a b y ^ m * ·)
                    (map_pow (MvPolynomial.eval (X.toAff i y)) Q m)).trans
                    (mul_pow (L.trans a b y) _ m).symm
            _ = MvPolynomial.eval (X.toAff i y) (P ^ m) :=
                  (congrArg (· ^ m) (hPQ y hy hQy)).trans
                    (map_pow (MvPolynomial.eval (X.toAff i y)) P m).symm⟩
  trans_ne_zero a b x hx := pow_ne_zero m (L.trans_ne_zero a b x hx)
  trans_refl a x hx := (congrArg (· ^ m) (L.trans_refl a x hx)).trans (one_pow m)
  trans_cocycle a b c x hx :=
    (congrArg (· ^ m) (L.trans_cocycle a b c x hx)).trans (mul_pow _ _ m)

/-- A global regular section `σ ∈ H^0(X, L)`. -/
structure GlobalSection {X : SmoothComplexVariety} (L : AlgLineBundle X) where
  val : L.Idx → X.Carrier → ℂ
  reg_val : ∀ a, IsRegularOn X (L.coverOpen a) (val a)
  compat : ∀ a b x, x ∈ L.coverOpen a ∩ L.coverOpen b →
    val a x = L.trans a b x * val b x

/-- Very ampleness of an algebraic line bundle `L` on `X`: a finite basepoint-free tuple of
global sections `s₀, ..., s_N ∈ H^0(X, L)` defines a closed algebraic embedding `φ : X ↪ ℂℙ^N`
(closed topological embedding, projective algebraic image cut out by homogeneous polynomials,
regular coordinates, and injective differential on Zariski tangent spaces at every point). -/
def IsVeryAmple {X : SmoothComplexVariety} (L : AlgLineBundle X) : Prop :=
  ∃ (N : ℕ) (s : Fin (N + 1) → GlobalSection L) (φ : X.Carrier → CProj N),
    (∀ a x, x ∈ L.coverOpen a →
      ∃ hne : (fun m => (s m).val a x) ≠ 0, φ x = cprojMk (fun m => (s m).val a x) hne) ∧
    Topology.IsClosedEmbedding φ ∧
    (∃ H : Set (MvPolynomial (Fin (N + 1)) ℂ),
      (∀ F ∈ H, ∃ d : ℕ, F.IsHomogeneous d) ∧
      Set.range φ = {p : CProj N | ∀ u : CProjCone N,
        Quotient.mk (cprojSetoid N) u = p → ∀ F ∈ H, MvPolynomial.eval u.1 F = 0}) ∧
    (∀ x : X.Carrier, ∀ i (k : Fin (N + 1)),
      x ∈ X.domain i → φ x ∈ cprojChartOpen N k →
      ∃ dφ : ChartTangent X i x →ₗ[ℂ] (Fin (N + 1) → ℂ),
        Function.Injective dφ ∧
        ∀ m : Fin (N + 1), IsRegDiffAt X (cprojRatio k m ∘ φ)
          (φ ⁻¹' cprojChartOpen N k) i x ((LinearMap.proj m).comp dφ))

/-- Ampleness of an algebraic line bundle `L`: `L^{⊗ m}` is very ample for some `m ≥ 1`. -/
def IsAmple {X : SmoothComplexVariety} (L : AlgLineBundle X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ IsVeryAmple (L.pow m)

/-- Anti-ampleness of an algebraic line bundle `L`: the dual bundle `L^∨` is ample. -/
def IsAntiAmple {X : SmoothComplexVariety} (L : AlgLineBundle X) : Prop :=
  IsAmple L.dual

/-- Standard coordinate alternating `d`-form `dz_{I 0} ∧ ⋯ ∧ dz_{I (d-1)}` on `ℂ^n`. -/
noncomputable def coordAltForm {n d : ℕ} (I : Fin d → Fin n) :
    (CAff n) [⋀^Fin d]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating : (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ).compLinearMap
    (LinearMap.pi (fun c : Fin d => LinearMap.proj (I c)))

/-- Predicate asserting that `K` is the canonical line bundle `ω_X = ⋀^{dim X} Ω¹_X` of `X`,
trivialized on each `K.coverOpen a` by a regular nowhere-vanishing chart-independent algebraic
top-degree differential form `ω a i x` transforming by `ω b = K.trans a b • ω a`. -/
def IsCanonicalBundle (X : SmoothComplexVariety) (K : AlgLineBundle X) : Prop :=
  ∃ ω : ∀ (_ : K.Idx) (i : X.Idx) (x : X.Carrier),
      (ChartTangent X i x) [⋀^Fin X.dim]→ₗ[ℂ] ℂ,
    (∀ a i x, x ∈ K.coverOpen a ∩ X.domain i → ω a i x ≠ 0) ∧
    (∀ a i x, x ∈ K.coverOpen a ∩ X.domain i →
      ∃ (Q : MvPolynomial (Fin (X.amb i)) ℂ)
        (P : (Fin X.dim → Fin (X.amb i)) → MvPolynomial (Fin (X.amb i)) ℂ),
        MvPolynomial.eval (X.toAff i x) Q ≠ 0 ∧
        ∀ y ∈ K.coverOpen a ∩ X.domain i, MvPolynomial.eval (X.toAff i y) Q ≠ 0 →
          ∀ v : Fin X.dim → ChartTangent X i y,
            MvPolynomial.eval (X.toAff i y) Q * ω a i y v =
              ∑ I : Fin X.dim → Fin (X.amb i),
                MvPolynomial.eval (X.toAff i y) (P I) *
                  coordAltForm I (fun r => (v r).1)) ∧
    (∀ a i j x, x ∈ K.coverOpen a ∩ (X.domain i ∩ X.domain j) →
      ∀ dτ : ChartTangent X i x →ₗ[ℂ] ChartTangent X j x,
        IsHomDiffAt (VarietyHom.id X) x i j dτ →
        ∀ v : Fin X.dim → ChartTangent X i x, ω a i x v = ω a j x (dτ ∘ v)) ∧
    (∀ a b i x, x ∈ K.coverOpen a ∩ K.coverOpen b ∩ X.domain i →
      ω b i x = K.trans a b x • ω a i x)

/-- A smooth complex algebraic variety `D` is Fano if it is complete (compact in the analytic
topology), irreducible, and its canonical line bundle `ω_D` is anti-ample (`-K_D` is ample). -/
def IsFano (D : SmoothComplexVariety) : Prop :=
  CompactSpace D.Carrier ∧
  IsIrreducibleVariety D ∧
  ∃ K : AlgLineBundle D, IsCanonicalBundle D K ∧ IsAntiAmple K

/-- Predicate asserting that `ι : D → X` embeds `D` as a smooth prime Cartier divisor in `X`
(codimension `1`, closed embedding with Zariski-closed image, immersive differential, and
transverse local regular defining equations at every point of `ι(D)`). -/
def IsSmoothDivisor {D X : SmoothComplexVariety} (ι : VarietyHom D X) : Prop :=
  D.dim + 1 = X.dim ∧
  Topology.IsClosedEmbedding ι.toFun ∧
  IsZariskiOpen X (Set.range ι.toFun)ᶜ ∧
  (∀ p : D.Carrier, ∀ i j, p ∈ D.domain i → ι.toFun p ∈ X.domain j →
    ∃ dι : ChartTangent D i p →ₗ[ℂ] ChartTangent X j (ι.toFun p),
      IsHomDiffAt ι p i j dι ∧ Function.Injective dι) ∧
  (∀ p : D.Carrier, ∃ (W : Set X.Carrier) (s : X.Carrier → ℂ),
    IsZariskiOpen X W ∧ ι.toFun p ∈ W ∧ IsRegularOn X W s ∧
    W ∩ Set.range ι.toFun = {x ∈ W | s x = 0} ∧
    ∀ j, ι.toFun p ∈ X.domain j →
      ∃ ds : ChartTangent X j (ι.toFun p) →ₗ[ℂ] ℂ,
        IsRegDiffAt X s W j (ι.toFun p) ds ∧ ds ≠ 0)

/-- Predicate asserting that `L` is isomorphic to the normal line bundle
`N_{D/X} = (ℐ_D / ℐ_D²)^∨` of the smooth divisor `ι : D ↪ X`: for a cover `{W_a}` of `ι(D)` by
Zariski opens of `X` on which `ι(D)` is cut out transversely by regular equations `s_a = 0` with
`s_a = u_{a b} * s_b`, `L` is isomorphic to the line bundle with cocycle `u_{a b} ∘ ι`. -/
def IsNormalBundle {D X : SmoothComplexVariety} (ι : VarietyHom D X)
    (L : AlgLineBundle D) : Prop :=
  ∃ (A : Type) (W : A → Set X.Carrier) (s : A → X.Carrier → ℂ)
    (u : A → A → X.Carrier → ℂ) (N_bdl : AlgLineBundle D),
    (∀ a, IsZariskiOpen X (W a)) ∧
    (∀ p : D.Carrier, ∃ a, ι.toFun p ∈ W a) ∧
    (∀ a, IsRegularOn X (W a) (s a)) ∧
    (∀ a, W a ∩ Set.range ι.toFun = {x ∈ W a | s a x = 0}) ∧
    (∀ a p j, ι.toFun p ∈ W a ∩ X.domain j →
      ∃ ds : ChartTangent X j (ι.toFun p) →ₗ[ℂ] ℂ,
        IsRegDiffAt X (s a) (W a) j (ι.toFun p) ds ∧ ds ≠ 0) ∧
    (∀ a b, IsRegularOn X (W a ∩ W b) (u a b)) ∧
    (∀ a b x, x ∈ W a ∩ W b → u a b x ≠ 0 ∧ s a x = u a b x * s b x) ∧
    N_bdl.Idx = A ∧
    (∃ e : N_bdl.Idx ≃ A,
      (∀ a, N_bdl.coverOpen a = ι.toFun ⁻¹' W (e a)) ∧
      (∀ a b p, p ∈ N_bdl.coverOpen a ∩ N_bdl.coverOpen b →
        N_bdl.trans a b p = u (e a) (e b) (ι.toFun p))) ∧
    Nonempty (AlgLineBundleIso L N_bdl)

/-! ### Complex analytic spaces (Grauert-Remmert), analytification, and contractions -/

/-- A Hausdorff `ℂ`-ringed space (sheaf of commutative `ℂ`-algebras on a Hausdorff space). -/
structure CSheafSpace where
  Carrier : Type
  [top : TopologicalSpace Carrier]
  [t2 : T2Space Carrier]
  Sec : TopologicalSpace.Opens Carrier → Type
  [commRing : ∀ U, CommRing (Sec U)]
  [algebra : ∀ U, Algebra ℂ (Sec U)]
  res : ∀ {U V : TopologicalSpace.Opens Carrier}, V ≤ U → (Sec U →ₐ[ℂ] Sec V)
  res_id : ∀ (U : TopologicalSpace.Opens Carrier) (f : Sec U), res (le_refl U) f = f
  res_comp : ∀ {U V W : TopologicalSpace.Opens Carrier} (hWV : W ≤ V) (hVU : V ≤ U)
    (f : Sec U), res hWV (res hVU f) = res (le_trans hWV hVU) f
  locality : ∀ {U : TopologicalSpace.Opens Carrier} {ι : Type}
    (V : ι → TopologicalSpace.Opens Carrier) (hVU : ∀ i, V i ≤ U),
    (∀ x ∈ U, ∃ i, x ∈ V i) →
    ∀ f g : Sec U, (∀ i, res (hVU i) f = res (hVU i) g) → f = g
  gluing : ∀ {U : TopologicalSpace.Opens Carrier} {ι : Type}
    (V : ι → TopologicalSpace.Opens Carrier) (hVU : ∀ i, V i ≤ U),
    (∀ x ∈ U, ∃ i, x ∈ V i) →
    ∀ s : ∀ i, Sec (V i),
      (∀ i j, res (inf_le_left : V i ⊓ V j ≤ V i) (s i) =
        res (inf_le_right : V i ⊓ V j ≤ V j) (s j)) →
      ∃ f : Sec U, ∀ i, res (hVU i) f = s i

instance instCSheafTop (Y : CSheafSpace) : TopologicalSpace Y.Carrier := Y.top
instance instCSheafT2 (Y : CSheafSpace) : T2Space Y.Carrier := Y.t2
instance instCSheafRing (Y : CSheafSpace) (U : TopologicalSpace.Opens Y.Carrier) :
    CommRing (Y.Sec U) := Y.commRing U
instance instCSheafAlg (Y : CSheafSpace) (U : TopologicalSpace.Opens Y.Carrier) :
    Algebra ℂ (Y.Sec U) := Y.algebra U

/-- Pushforward of an open subset of an open subspace `U ⊆ Y` into `Y`. -/
def opensMapSubtype {α : Type} [TopologicalSpace α] (U : TopologicalSpace.Opens α)
    (W : TopologicalSpace.Opens U) : TopologicalSpace.Opens α :=
  ⟨Subtype.val '' (W : Set U), U.isOpen.isOpenMap_subtype_val W W.isOpen⟩

/-- Restriction `Y|_U` of a `ℂ`-ringed space `Y` to an open subset `U`. -/
def CSheafSpace.restrict (Y : CSheafSpace) (U : TopologicalSpace.Opens Y.Carrier) :
    CSheafSpace where
  Carrier := U
  Sec W := Y.Sec (opensMapSubtype U W)
  res hWV := Y.res (Set.image_mono hWV)
  res_id W f := Y.res_id (opensMapSubtype U W) f
  res_comp hWV hVU f := Y.res_comp (Set.image_mono hWV) (Set.image_mono hVU) f
  locality V hVU hcov f g hfg :=
    Y.locality (fun i => opensMapSubtype U (V i)) (fun i => Set.image_mono (hVU i))
      (fun _ (hx : _ ∈ Subtype.val '' _) =>
        let ⟨x, hxW, hxe⟩ := hx
        let ⟨i, hi⟩ := hcov x hxW
        ⟨i, hxe ▸ Set.mem_image_of_mem Subtype.val hi⟩) f g hfg
  gluing V hVU hcov s hcompat :=
    Y.gluing (fun i => opensMapSubtype U (V i)) (fun i => Set.image_mono (hVU i))
      (fun _ (hx : _ ∈ Subtype.val '' _) =>
        let ⟨x, hxW, hxe⟩ := hx
        let ⟨i, hi⟩ := hcov x hxW
        ⟨i, hxe ▸ Set.mem_image_of_mem Subtype.val hi⟩) s
      (fun i j =>
        have hsub : (opensMapSubtype U (V i) ⊓ opensMapSubtype U (V j)) ≤
            opensMapSubtype U (V i ⊓ V j) :=
          fun _ ⟨⟨x₁, h₁, he₁⟩, ⟨x₂, h₂, he₂⟩⟩ =>
            have hx : x₂ = x₁ := Subtype.val_injective (he₂.trans he₁.symm)
            ⟨x₁, ⟨h₁, hx ▸ h₂⟩, he₁⟩
        have hL : Y.res (inf_le_left :
            opensMapSubtype U (V i) ⊓ opensMapSubtype U (V j) ≤
              opensMapSubtype U (V i)) (s i) =
            Y.res hsub (Y.res (Set.image_mono (inf_le_left : V i ⊓ V j ≤ V i)) (s i)) :=
          (Y.res_comp hsub (Set.image_mono (inf_le_left : V i ⊓ V j ≤ V i)) (s i)).symm
        have hR : Y.res (inf_le_right :
            opensMapSubtype U (V i) ⊓ opensMapSubtype U (V j) ≤
              opensMapSubtype U (V j)) (s j) =
            Y.res hsub (Y.res (Set.image_mono (inf_le_right : V i ⊓ V j ≤ V j)) (s j)) :=
          (Y.res_comp hsub (Set.image_mono (inf_le_right : V i ⊓ V j ≤ V j)) (s j)).symm
        hL.trans ((congrArg (Y.res hsub) (hcompat i j)).trans hR.symm))

/-- A morphism of `ℂ`-ringed spaces (note that for `ℂ`-algebras whose stalks have residue field
`ℂ`, every `ℂ`-algebra homomorphism on stalks is automatically a local ring homomorphism). -/
structure CSheafHom (X Y : CSheafSpace) where
  toFun : X.Carrier → Y.Carrier
  continuous_toFun : Continuous toFun
  app : ∀ W : TopologicalSpace.Opens Y.Carrier,
    Y.Sec W →ₐ[ℂ] X.Sec (W.comap ⟨toFun, continuous_toFun⟩)
  naturality : ∀ {W₁ W₂ : TopologicalSpace.Opens Y.Carrier} (h : W₁ ≤ W₂) (f : Y.Sec W₂),
    app W₁ (Y.res h f) = X.res (fun _ hx => h hx) (app W₂ f)

/-- An isomorphism of `ℂ`-ringed spaces. -/
structure CSheafIso (X Y : CSheafSpace) where
  hom : CSheafHom X Y
  inv : CSheafHom Y X
  left_inv : ∀ x, inv.toFun (hom.toFun x) = x
  right_inv : ∀ y, hom.toFun (inv.toFun y) = y
  app_left_inv : ∀ (U : TopologicalSpace.Opens X.Carrier) (f : X.Sec U),
    X.res (fun x (hx : x ∈ U) =>
        show inv.toFun (hom.toFun x) ∈ U from (left_inv x).symm ▸ hx)
      (hom.app (U.comap ⟨inv.toFun, inv.continuous_toFun⟩) (inv.app U f)) = f
  app_right_inv : ∀ (W : TopologicalSpace.Opens Y.Carrier) (g : Y.Sec W),
    Y.res (fun y (hy : y ∈ W) =>
        show hom.toFun (inv.toFun y) ∈ W from (right_inv y).symm ▸ hy)
      (inv.app (W.comap ⟨hom.toFun, hom.continuous_toFun⟩) (hom.app W g)) = g

/-- Standard `ℂ`-algebra structure on scalar germs `(𝓝 z).Germ ℂ`. -/
noncomputable instance instAlgGerm (n : ℕ) (z : CAff n) : Algebra ℂ (Filter.Germ (𝓝 z) ℂ) :=
  RingHom.toAlgebra
    { toFun := fun c => ((fun _ : CAff n => c) : Filter.Germ (𝓝 z) ℂ)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- Subalgebra of germs at `z ∈ ℂ^n` represented by holomorphic functions on open neighborhoods
of `z` (the convergent power series ring `𝒪_{ℂ^n, z}`). -/
noncomputable def holGermSubalgebra (n : ℕ) (z : CAff n) :
    Subalgebra ℂ (Filter.Germ (𝓝 z) ℂ) where
  carrier := {γ | ∃ (Ω : Set (CAff n)) (f : CAff n → ℂ),
    IsOpen Ω ∧ z ∈ Ω ∧ DifferentiableOn ℂ f Ω ∧ (f : Filter.Germ (𝓝 z) ℂ) = γ}
  mul_mem' := fun ⟨Ω₁, f₁, ho₁, hz₁, hd₁, he₁⟩ ⟨Ω₂, f₂, ho₂, hz₂, hd₂, he₂⟩ =>
    ⟨Ω₁ ∩ Ω₂, f₁ * f₂, ho₁.inter ho₂, ⟨hz₁, hz₂⟩,
      (hd₁.mono Set.inter_subset_left).mul (hd₂.mono Set.inter_subset_right),
      he₁ ▸ he₂ ▸ rfl⟩
  one_mem' := ⟨Set.univ, 1, isOpen_univ, Set.mem_univ z,
    differentiableOn_const 1, rfl⟩
  add_mem' := fun ⟨Ω₁, f₁, ho₁, hz₁, hd₁, he₁⟩ ⟨Ω₂, f₂, ho₂, hz₂, hd₂, he₂⟩ =>
    ⟨Ω₁ ∩ Ω₂, f₁ + f₂, ho₁.inter ho₂, ⟨hz₁, hz₂⟩,
      (hd₁.mono Set.inter_subset_left).add (hd₂.mono Set.inter_subset_right),
      he₁ ▸ he₂ ▸ rfl⟩
  zero_mem' := ⟨Set.univ, 0, isOpen_univ, Set.mem_univ z,
    differentiableOn_const 0, rfl⟩
  algebraMap_mem' c := ⟨Set.univ, fun _ => c, isOpen_univ, Set.mem_univ z,
    differentiableOn_const c, rfl⟩

/-- Holomorphic germ of `f` at `z ∈ Ω` when `f` is holomorphic on an open set `Ω ⊆ ℂ^n`. -/
noncomputable def mkHolGerm {n : ℕ} (f : CAff n → ℂ) {Ω : Set (CAff n)} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (z : CAff n) (hz : z ∈ Ω) : holGermSubalgebra n z :=
  Subtype.mk (f : Filter.Germ (𝓝 z) ℂ) ⟨Ω, f, hΩ, hz, hf, rfl⟩

/-- Underlying zero set `{z ∈ V | ∀ j, F j z = 0}` of a complex analytic model space. -/
abbrev ModelCarrier {n k : ℕ} (V : Set (CAff n)) (F : Fin k → CAff n → ℂ) : Type :=
  {z : CAff n // z ∈ V ∧ ∀ j : Fin k, F j z = 0}

/-- Ideal in `𝒪_{ℂ^n, z}` generated by the germs of `F 0, ..., F (k - 1)` at `z ∈ V`. -/
noncomputable def modelIdeal {n k : ℕ} {V : Set (CAff n)} (hV : IsOpen V)
    {F : Fin k → CAff n → ℂ} (hF : ∀ j, DifferentiableOn ℂ (F j) V)
    (z : CAff n) (hz : z ∈ V) : Ideal (holGermSubalgebra n z) :=
  Ideal.span (Set.range (fun j : Fin k => mkHolGerm (F j) hV (hF j) z hz))

/-- Model-space stalk `𝒪_{ℂ^n, z} / (F 0, ..., F (k - 1))` at `z ∈ V`. -/
def ModelStalk {n k : ℕ} {V : Set (CAff n)} (hV : IsOpen V) {F : Fin k → CAff n → ℂ}
    (hF : ∀ j, DifferentiableOn ℂ (F j) V) (z : CAff n) (hz : z ∈ V) : Type :=
  holGermSubalgebra n z ⧸ modelIdeal hV hF z hz

noncomputable instance instModelStalkCommRing {n k : ℕ} {V : Set (CAff n)} (hV : IsOpen V)
    {F : Fin k → CAff n → ℂ} (hF : ∀ j, DifferentiableOn ℂ (F j) V) (z : CAff n) (hz : z ∈ V) :
    CommRing (ModelStalk hV hF z hz) :=
  Ideal.Quotient.commRing (modelIdeal hV hF z hz)

noncomputable instance instModelStalkAlg {n k : ℕ} {V : Set (CAff n)} (hV : IsOpen V)
    {F : Fin k → CAff n → ℂ} (hF : ∀ j, DifferentiableOn ℂ (F j) V) (z : CAff n) (hz : z ∈ V) :
    Algebra ℂ (ModelStalk hV hF z hz) :=
  Ideal.Quotient.algebra ℂ

/-- Projection from a holomorphic function `g` on an open `Ω ⊆ ℂ^n` to `ModelStalk` at `z`. -/
noncomputable def mkModelStalk {n k : ℕ} {V : Set (CAff n)} (hV : IsOpen V)
    {F : Fin k → CAff n → ℂ} (hF : ∀ j, DifferentiableOn ℂ (F j) V) (g : CAff n → ℂ)
    {Ω : Set (CAff n)} (hΩ : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω)
    (z : CAff n) (hzV : z ∈ V) (hzΩ : z ∈ Ω) : ModelStalk hV hF z hzV :=
  Ideal.Quotient.mk (modelIdeal hV hF z hzV) (mkHolGerm g hΩ hg z hzΩ)

/-- Predicate for a stalk section on an open `W ⊆ ModelCarrier V F` to belong to `𝒪_V / (F)`. -/
def IsModelSection {n k : ℕ} {V : Set (CAff n)} (hV : IsOpen V) {F : Fin k → CAff n → ℂ}
    (hF : ∀ j, DifferentiableOn ℂ (F j) V) (W : TopologicalSpace.Opens (ModelCarrier V F))
    (σ : ∀ w : W, ModelStalk hV hF w.1.1 w.1.2.1) : Prop :=
  ∀ w₀ : W, ∃ (Ω : Set (CAff n)) (hΩ : IsOpen Ω) (g : CAff n → ℂ)
    (hg : DifferentiableOn ℂ g Ω),
    w₀.1.1 ∈ Ω ∧
    ∀ w : W, ∀ hw : w.1.1 ∈ Ω, σ w = mkModelStalk hV hF g hΩ hg w.1.1 w.1.2.1 hw

/-- Subalgebra of model-space sections `(𝒪_V / (F))(W)`. -/
noncomputable def modelSecSubalgebra {n k : ℕ} {V : Set (CAff n)} (hV : IsOpen V)
    {F : Fin k → CAff n → ℂ} (hF : ∀ j, DifferentiableOn ℂ (F j) V)
    (W : TopologicalSpace.Opens (ModelCarrier V F)) :
    Subalgebra ℂ (∀ w : W, ModelStalk hV hF w.1.1 w.1.2.1) where
  carrier := {σ | IsModelSection hV hF W σ}
  mul_mem' h₁ h₂ w₀ :=
    let ⟨Ω₁, hΩ₁, g₁, hg₁, hz₁, hs₁⟩ := h₁ w₀
    let ⟨Ω₂, hΩ₂, g₂, hg₂, hz₂, hs₂⟩ := h₂ w₀
    ⟨Ω₁ ∩ Ω₂, hΩ₁.inter hΩ₂, g₁ * g₂,
      (hg₁.mono Set.inter_subset_left).mul (hg₂.mono Set.inter_subset_right),
      ⟨hz₁, hz₂⟩, fun w hw => congrArg₂ (· * ·) (hs₁ w hw.1) (hs₂ w hw.2)⟩
  one_mem' w₀ :=
    ⟨Set.univ, isOpen_univ, 1, differentiableOn_const 1, Set.mem_univ w₀.1.1,
      fun _ _ => rfl⟩
  add_mem' h₁ h₂ w₀ :=
    let ⟨Ω₁, hΩ₁, g₁, hg₁, hz₁, hs₁⟩ := h₁ w₀
    let ⟨Ω₂, hΩ₂, g₂, hg₂, hz₂, hs₂⟩ := h₂ w₀
    ⟨Ω₁ ∩ Ω₂, hΩ₁.inter hΩ₂, g₁ + g₂,
      (hg₁.mono Set.inter_subset_left).add (hg₂.mono Set.inter_subset_right),
      ⟨hz₁, hz₂⟩, fun w hw => congrArg₂ (· + ·) (hs₁ w hw.1) (hs₂ w hw.2)⟩
  zero_mem' w₀ :=
    ⟨Set.univ, isOpen_univ, 0, differentiableOn_const 0, Set.mem_univ w₀.1.1,
      fun _ _ => rfl⟩
  algebraMap_mem' c w₀ :=
    ⟨Set.univ, isOpen_univ, fun _ => c, differentiableOn_const c, Set.mem_univ w₀.1.1,
      fun _ _ => rfl⟩

/-- The Grauert-Remmert complex analytic model space `(V(F), 𝒪_V / (F))` inside `V ⊆ ℂ^n`. -/
noncomputable def modelCSheafSpace {n k : ℕ} (V : Set (CAff n)) (hV : IsOpen V)
    (F : Fin k → CAff n → ℂ) (hF : ∀ j, DifferentiableOn ℂ (F j) V) : CSheafSpace where
  Carrier := ModelCarrier V F
  Sec W := modelSecSubalgebra hV hF W
  res hWV :=
    { toFun := fun σ => ⟨fun w => σ.1 ⟨w.1, hWV w.2⟩, fun w₀ =>
        let ⟨Ω, hΩ, g, hg, hz, hs⟩ := σ.2 ⟨w₀.1, hWV w₀.2⟩
        ⟨Ω, hΩ, g, hg, hz, fun w hw => hs ⟨w.1, hWV w.2⟩ hw⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  res_id _ _ := Subtype.ext rfl
  res_comp _ _ _ := Subtype.ext rfl
  locality _ _ hcov _ _ hfg :=
    Subtype.ext (funext fun w =>
      let ⟨i, hi⟩ := hcov w.1 w.2
      congrFun (congrArg Subtype.val (hfg i)) ⟨w.1, hi⟩)
  gluing {U ι} V' hVU hcov s hcompat :=
    let idx : U → ι := fun w => Classical.choose (hcov w.1 w.2)
    let hidx : ∀ w : U, w.1 ∈ V' (idx w) := fun w => Classical.choose_spec (hcov w.1 w.2)
    have hval : ∀ (w : U) (i : ι) (hi : w.1 ∈ V' i),
        (s (idx w)).1 ⟨w.1, hidx w⟩ = (s i).1 ⟨w.1, hi⟩ := fun w i hi =>
      congrFun (congrArg Subtype.val (hcompat (idx w) i)) ⟨w.1, hidx w, hi⟩
    ⟨⟨fun w => (s (idx w)).1 ⟨w.1, hidx w⟩, fun w₀ =>
      let i := idx w₀
      let ⟨Ω, hΩ, g, hg, hz, hs⟩ := (s i).2 ⟨w₀.1, hidx w₀⟩
      let ⟨Ω', hΩ', hV'eq⟩ := isOpen_induced_iff.mp (V' i).isOpen
      have hz' : w₀.1.1 ∈ Ω' :=
        let hmem : w₀.1 ∈ Subtype.val ⁻¹' Ω' := hV'eq.symm ▸ hidx w₀
        hmem
      ⟨Ω ∩ Ω', hΩ.inter hΩ', g, hg.mono Set.inter_subset_left, ⟨hz, hz'⟩,
        fun w hw =>
          have hwi : w.1 ∈ V' i := (Set.ext_iff.mp hV'eq w.1).mp hw.2
          (hval w i hwi).trans (hs ⟨w.1, hwi⟩ hw.1)⟩⟩,
      fun i => Subtype.ext (funext fun w => hval ⟨w.1, hVU i w.2⟩ i w.2)⟩

/-- A complex analytic space in the sense of Grauert-Remmert: a Hausdorff `ℂ`-ringed space
covered by open subspaces isomorphic to complex analytic model spaces `(V(F), 𝒪_V / (F))`. -/
structure ComplexAnalyticSpace where
  space : CSheafSpace
  locally_model : ∀ y : space.Carrier,
    ∃ U : TopologicalSpace.Opens space.Carrier, y ∈ U ∧
      ∃ (n k : ℕ) (V : Set (CAff n)) (hV : IsOpen V)
        (F : Fin k → CAff n → ℂ) (hF : ∀ j, DifferentiableOn ℂ (F j) V),
        Nonempty (CSheafIso (space.restrict U) (modelCSheafSpace V hV F hF))

/-- Holomorphic functions on an open subset `U` of a smooth complex algebraic variety `X`
(functions locally equal in charts to restrictions of ambient complex-differentiable maps). -/
def IsVarietyHolomorphic (X : SmoothComplexVariety) (U : TopologicalSpace.Opens X.Carrier)
    (f : U → ℂ) : Prop :=
  ∀ x₀ : U, ∀ i, x₀.1 ∈ X.domain i →
    ∃ (Ω : Set (CAff (X.amb i))) (g : CAff (X.amb i) → ℂ),
      IsOpen Ω ∧ X.toAff i x₀.1 ∈ Ω ∧ DifferentiableOn ℂ g Ω ∧
      ∀ x : U, x.1 ∈ X.domain i → X.toAff i x.1 ∈ Ω → f x = g (X.toAff i x.1)

/-- Subalgebra `𝒪_{X^an}(U)` of holomorphic functions on `U ⊆ X`. -/
def varietyHolSubalgebra (X : SmoothComplexVariety) (U : TopologicalSpace.Opens X.Carrier) :
    Subalgebra ℂ (U → ℂ) where
  carrier := {f | IsVarietyHolomorphic X U f}
  mul_mem' h₁ h₂ x₀ i hi :=
    let ⟨Ω₁, g₁, ho₁, hz₁, hd₁, he₁⟩ := h₁ x₀ i hi
    let ⟨Ω₂, g₂, ho₂, hz₂, hd₂, he₂⟩ := h₂ x₀ i hi
    ⟨Ω₁ ∩ Ω₂, g₁ * g₂, ho₁.inter ho₂, ⟨hz₁, hz₂⟩,
      (hd₁.mono Set.inter_subset_left).mul (hd₂.mono Set.inter_subset_right),
      fun x hxi hx => congrArg₂ (· * ·) (he₁ x hxi hx.1) (he₂ x hxi hx.2)⟩
  one_mem' x₀ i _ := ⟨Set.univ, 1, isOpen_univ, Set.mem_univ (X.toAff i x₀.1),
    differentiableOn_const 1, fun _ _ _ => rfl⟩
  add_mem' h₁ h₂ x₀ i hi :=
    let ⟨Ω₁, g₁, ho₁, hz₁, hd₁, he₁⟩ := h₁ x₀ i hi
    let ⟨Ω₂, g₂, ho₂, hz₂, hd₂, he₂⟩ := h₂ x₀ i hi
    ⟨Ω₁ ∩ Ω₂, g₁ + g₂, ho₁.inter ho₂, ⟨hz₁, hz₂⟩,
      (hd₁.mono Set.inter_subset_left).add (hd₂.mono Set.inter_subset_right),
      fun x hxi hx => congrArg₂ (· + ·) (he₁ x hxi hx.1) (he₂ x hxi hx.2)⟩
  zero_mem' x₀ i _ := ⟨Set.univ, 0, isOpen_univ, Set.mem_univ (X.toAff i x₀.1),
    differentiableOn_const 0, fun _ _ _ => rfl⟩
  algebraMap_mem' c x₀ i _ := ⟨Set.univ, fun _ => c, isOpen_univ,
    Set.mem_univ (X.toAff i x₀.1), differentiableOn_const c, fun _ _ _ => rfl⟩

/-- The underlying `ℂ`-ringed space `X^an` of the analytification of `X`. -/
noncomputable def SmoothComplexVariety.analytify (X : SmoothComplexVariety) : CSheafSpace where
  Carrier := X.Carrier
  Sec U := varietyHolSubalgebra X U
  res hVU :=
    { toFun := fun f => ⟨fun x => f.1 ⟨x.1, hVU x.2⟩, fun x₀ i hi =>
        let ⟨Ω, g, ho, hz, hd, he⟩ := f.2 ⟨x₀.1, hVU x₀.2⟩ i hi
        ⟨Ω, g, ho, hz, hd, fun x hxi hx => he ⟨x.1, hVU x.2⟩ hxi hx⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  res_id _ _ := Subtype.ext rfl
  res_comp _ _ _ := Subtype.ext rfl
  locality _ _ hcov _ _ hfg :=
    Subtype.ext (funext fun x =>
      let ⟨i, hi⟩ := hcov x.1 x.2
      congrFun (congrArg Subtype.val (hfg i)) ⟨x.1, hi⟩)
  gluing {U ι} V hVU hcov s hcompat :=
    let idx : U → ι := fun x => Classical.choose (hcov x.1 x.2)
    let hidx : ∀ x : U, x.1 ∈ V (idx x) := fun x => Classical.choose_spec (hcov x.1 x.2)
    have hval : ∀ (x : U) (k : ι) (hk : x.1 ∈ V k),
        (s (idx x)).1 ⟨x.1, hidx x⟩ = (s k).1 ⟨x.1, hk⟩ := fun x k hk =>
      congrFun (congrArg Subtype.val (hcompat (idx x) k)) ⟨x.1, hidx x, hk⟩
    ⟨⟨fun x => (s (idx x)).1 ⟨x.1, hidx x⟩, fun x₀ i hi =>
      let k := idx x₀
      let ⟨Ω, g, ho, hz, hd, he⟩ := (s k).2 ⟨x₀.1, hidx x₀⟩ i hi
      let ⟨W, hW, hWeq⟩ := X.isOpenMap_toAff i ((V k : Set X.Carrier) ∩ X.domain i)
        ((V k).isOpen.inter (X.isOpen_domain i)) Set.inter_subset_right
      have hzW : X.toAff i x₀.1 ∈ W :=
        ((Set.ext_iff.mp hWeq (X.toAff i x₀.1)).mp ⟨x₀.1, ⟨hidx x₀, hi⟩, rfl⟩).1
      ⟨Ω ∩ W, g, ho.inter hW, ⟨hz, hzW⟩, hd.mono Set.inter_subset_left,
        fun x hxi hx =>
          have hmem : X.toAff i x.1 ∈ X.toAff i '' ((V k : Set X.Carrier) ∩ X.domain i) :=
            hWeq.symm ▸ ⟨hx.2, X.mapsTo i hxi⟩
          let ⟨x', hx', hxx'⟩ := hmem
          have heqx : x.1 = x' := X.injOn i hxi hx'.2 hxx'.symm
          have hxk : x.1 ∈ V k := heqx.symm ▸ hx'.1
          (hval x k hxk).trans (he ⟨x.1, hxk⟩ hxi hx.1)⟩⟩,
      fun k => Subtype.ext (funext fun x => hval ⟨x.1, hVU k x.2⟩ k x.2)⟩

/-- A complex-analytic contraction `π : X^an → Y` contracting a smooth divisor `ι : D ↪ X` to
a point `y ∈ Y`: a proper, surjective morphism of complex analytic spaces with `π⁻¹({y}) = ι(D)`
that restricts to an isomorphism `X^an \ ι(D) ≅ Y \ {y}` and satisfies `π_* 𝒪_{X^an} ≅ 𝒪_Y`
(the canonical Grauert contraction property ensuring normality and uniqueness of `(Y, y)`). -/
def IsAnalyticContraction {D X : SmoothComplexVariety} (ι : VarietyHom D X)
    (Y : ComplexAnalyticSpace) (y : Y.space.Carrier)
    (π : CSheafHom X.analytify Y.space) : Prop :=
  IsProperMap π.toFun ∧
  Function.Surjective π.toFun ∧
  π.toFun ⁻¹' {y} = Set.range ι.toFun ∧
  (∀ W : TopologicalSpace.Opens Y.space.Carrier, Function.Bijective (π.app W)) ∧
  ∃ (hU : IsOpen (Set.range ι.toFun)ᶜ) (hV : IsOpen ({y}ᶜ : Set Y.space.Carrier))
    (e : CSheafIso (X.analytify.restrict ⟨(Set.range ι.toFun)ᶜ, hU⟩)
      (Y.space.restrict ⟨{y}ᶜ, hV⟩)),
    ∃ hbase : ∀ x : (⟨(Set.range ι.toFun)ᶜ, hU⟩ : TopologicalSpace.Opens X.Carrier),
        (e.hom.toFun x).1 = π.toFun x.1,
      ∀ (W : TopologicalSpace.Opens (⟨{y}ᶜ, hV⟩ : TopologicalSpace.Opens Y.space.Carrier))
        (g : (Y.space.restrict ⟨{y}ᶜ, hV⟩).Sec W),
        e.hom.app W g = X.analytify.res
          (fun a (hx : a ∈ Subtype.val '' _) =>
            let ⟨x, hxW, hxe⟩ := hx
            have h1 : (e.hom.toFun x).1 ∈ (opensMapSubtype ⟨{y}ᶜ, hV⟩ W : Set Y.space.Carrier) :=
              ⟨e.hom.toFun x, hxW, rfl⟩
            have h2 : π.toFun x.1 ∈ (opensMapSubtype ⟨{y}ᶜ, hV⟩ W : Set Y.space.Carrier) :=
              hbase x ▸ h1
            hxe ▸ h2)
          (π.app (opensMapSubtype ⟨{y}ᶜ, hV⟩ W) g)

/-- Analytic isomorphism of pointed complex analytic spaces (singularity germs) `(Y₁, y₁)` and
`(Y₂, y₂)`: an isomorphism `Y₁|_{U₁} ≅ Y₂|_{U₂}` of open neighborhoods sending `y₁` to `y₂`. -/
def AreAnalyticallyIsomorphicGerms (Y₁ : ComplexAnalyticSpace) (y₁ : Y₁.space.Carrier)
    (Y₂ : ComplexAnalyticSpace) (y₂ : Y₂.space.Carrier) : Prop :=
  ∃ (U₁ : TopologicalSpace.Opens Y₁.space.Carrier)
    (U₂ : TopologicalSpace.Opens Y₂.space.Carrier)
    (hy₁ : y₁ ∈ U₁) (hy₂ : y₂ ∈ U₂)
    (e : CSheafIso (Y₁.space.restrict U₁) (Y₂.space.restrict U₂)),
    e.hom.toFun ⟨y₁, hy₁⟩ = ⟨y₂, hy₂⟩

/-- Does the anti-ample normal bundle `L` of a smooth, irreducible Fano divisor `D` inside a
smooth complex algebraic variety `X` determine the complex-analytic isomorphism type of the
singularity obtained by contracting `D` to a point? -/
theorem main :
    ∀ (X₁ X₂ D₁ D₂ : SmoothComplexVariety)
      (ι₁ : VarietyHom D₁ X₁) (ι₂ : VarietyHom D₂ X₂)
      (L₁ : AlgLineBundle D₁) (L₂ : AlgLineBundle D₂)
      (Y₁ Y₂ : ComplexAnalyticSpace) (y₁ : Y₁.space.Carrier) (y₂ : Y₂.space.Carrier)
      (π₁ : CSheafHom X₁.analytify Y₁.space)
      (π₂ : CSheafHom X₂.analytify Y₂.space)
      (φ : VarietyIso D₁ D₂),
      IsIrreducibleVariety X₁ →
      IsIrreducibleVariety X₂ →
      IsIrreducibleVariety D₁ →
      IsIrreducibleVariety D₂ →
      IsSmoothDivisor ι₁ →
      IsSmoothDivisor ι₂ →
      IsFano D₁ →
      IsFano D₂ →
      IsNormalBundle ι₁ L₁ →
      IsNormalBundle ι₂ L₂ →
      IsAntiAmple L₁ →
      IsAntiAmple L₂ →
      IsPullbackLineBundle φ.hom L₂ L₁ →
      IsAnalyticContraction ι₁ Y₁ y₁ π₁ →
      IsAnalyticContraction ι₂ Y₂ y₂ π₂ →
      AreAnalyticallyIsomorphicGerms Y₁ y₁ Y₂ y₂ := by
  sorry

end OMA.S_mo_106389
