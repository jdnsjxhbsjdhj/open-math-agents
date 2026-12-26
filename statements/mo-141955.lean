import Mathlib

/-!
# An embedding theorem for a fusion ring planar algebra?

Source: https://mathoverflow.net/questions/141955

Let `A` be a finite-dimensional Kac algebra over `ℂ` with a complete family of pairwise
non-isomorphic irreducible representations `H_1, ..., H_r` of nondecreasing dimensions
`1 = n_1 ≤ n_2 ≤ ... ≤ n_r`. Via the comultiplication `Δ`, `H_i ⊗ H_j` decomposes with
multiplicity `n_{i,j}^k` of `H_k`, giving the inclusion matrix `Λ_{(i,j)}^k = n_{i,j}^k` of
`[Δ(A) ⊂ A ⊗ A]`, its bipartite graph `G(Λ)`, and its graph planar algebra `P(Λ)`. Does the
subfactor planar algebra `P(R^A ⊂ R)` always embed into `P(Λ)`?
-/

namespace OMA.S_mo_141955

open scoped TensorProduct BigOperators

/-- Conjugate-dual linear functional `x ↦ star (φ (star x))` on a complex `*-algebra`. -/
def dualConj {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (φ : A →ₗ[ℂ] ℂ) : A →ₗ[ℂ] ℂ where
  toFun x := star (φ (star x))
  map_add' x y := (congrArg (fun z => star (φ z)) (star_add x y)).trans
    ((congrArg star (φ.map_add (star x) (star y))).trans (star_add _ _))
  map_smul' c x := (congrArg (fun z => star (φ z)) (star_smul c x)).trans
    ((congrArg star (φ.map_smul (star c) (star x))).trans
      ((star_mul' (star c) (φ (star x))).trans
        (congrArg (· * star (φ (star x))) (star_star c))))

/-- Evaluation pairing `x ⊗ y ↦ φ x * ψ y` on `A ⊗[ℂ] A`. -/
def pairEval {A : Type} [Ring A] [Algebra ℂ A] (φ ψ : A →ₗ[ℂ] ℂ) : A ⊗[ℂ] A →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ φ ψ)

/-- Convolution multiplication on the linear dual `A →ₗ[ℂ] ℂ` of a complex Hopf algebra. -/
def dualMul {A : Type} [Ring A] [HopfAlgebra ℂ A] (φ ψ : A →ₗ[ℂ] ℂ) : A →ₗ[ℂ] ℂ :=
  (pairEval φ ψ).comp (Coalgebra.comul (R := ℂ))

/-- Hopf `*-algebra` involution `(star φ)(a) = star (φ (S (star a)))` on `A →ₗ[ℂ] ℂ`. -/
def dualStar {A : Type} [Ring A] [HopfAlgebra ℂ A] [StarRing A] [StarModule ℂ A]
    (φ : A →ₗ[ℂ] ℂ) : A →ₗ[ℂ] ℂ :=
  dualConj (φ.comp (HopfAlgebra.antipode (R := ℂ)))

/-- Left `A`-action `a ↦ (b ↦ φ (S(a) * b))` on `A →ₗ[ℂ] ℂ`, linear in `a`. -/
def dualLeftAct {A : Type} [Ring A] [HopfAlgebra ℂ A] (φ : A →ₗ[ℂ] ℂ) : A →ₗ[ℂ] (A →ₗ[ℂ] ℂ) :=
  (LinearMap.llcomp ℂ A A ℂ φ).comp
    ((Algebra.lmul ℂ A).toLinearMap.comp (HopfAlgebra.antipode (R := ℂ)))

/-- A finite-dimensional Kac algebra over `ℂ`: a nontrivial finite-dimensional complex Hopf
`*-algebra` whose underlying `*-algebra` is `C*`-positive and whose antipode is involutive. -/
structure IsKacAlgebra (A : Type) [Ring A] [HopfAlgebra ℂ A] [FiniteDimensional ℂ A]
    [StarRing A] [StarModule ℂ A] : Prop where
  nontrivial : Nontrivial A
  cstar_pos : ∀ a : A, star a * a = 0 → a = 0
  comul_star : ∀ (a : A) (φ ψ : A →ₗ[ℂ] ℂ),
    pairEval φ ψ (Coalgebra.comul (R := ℂ) (star a)) =
      star (pairEval (dualConj φ) (dualConj ψ) (Coalgebra.comul (R := ℂ) a))
  counit_star : ∀ a : A,
    Coalgebra.counit (R := ℂ) (star a) = star (Coalgebra.counit (R := ℂ) a)
  antipode_star_antipode : ∀ a : A,
    HopfAlgebra.antipode (R := ℂ) (star (HopfAlgebra.antipode (R := ℂ) (star a))) = a
  antipode_sq : ∀ a : A,
    HopfAlgebra.antipode (R := ℂ) (HopfAlgebra.antipode (R := ℂ) a) = a

/-- Normalized two-sided Haar integral `h` of a finite-dimensional Kac algebra `A`. -/
def IsNormalizedHaarIntegral (A : Type) [Ring A] [HopfAlgebra ℂ A] (h : A) : Prop :=
  (∀ a : A, a * h = Coalgebra.counit (R := ℂ) a • h) ∧
  (∀ a : A, h * a = Coalgebra.counit (R := ℂ) a • h) ∧
  Coalgebra.counit (R := ℂ) h = 1

/-- Normalized regular trace `φ(a) = (dim_ℂ A)⁻¹ · Tr_A(L_a)` (Haar state) of a Kac algebra. -/
noncomputable def haarTrace (A : Type) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] :
    A →ₗ[ℂ] ℂ :=
  ((Module.finrank ℂ A : ℂ)⁻¹) • ((LinearMap.trace ℂ A).comp (Algebra.lmul ℂ A).toLinearMap)

/-- The `A`-action on `M ⊗[ℂ] N` induced by comultiplication `Δ : A → A ⊗[ℂ] A`. -/
noncomputable def comulAction (A : Type) [Ring A] [HopfAlgebra ℂ A]
    (M N : Type) [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N] (a : A) :
    M ⊗[ℂ] N →ₗ[ℂ] M ⊗[ℂ] N :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ
      (fun x y => TensorProduct.map
        ((Algebra.lsmul ℂ ℂ M).toLinearMap x) ((Algebra.lsmul ℂ ℂ N).toLinearMap y))
      (fun x₁ x₂ _ => (congrArg (TensorProduct.map · _) (map_add _ x₁ x₂)).trans
        (TensorProduct.map_add_left _ _ _))
      (fun c x _ => (congrArg (TensorProduct.map · _) (map_smul _ c x)).trans
        (TensorProduct.map_smul_left _ _ _))
      (fun _ y₁ y₂ => (congrArg (TensorProduct.map _) (map_add _ y₁ y₂)).trans
        (TensorProduct.map_add_right _ _ _))
      (fun c _ y => (congrArg (TensorProduct.map _) (map_smul _ c y)).trans
        (TensorProduct.map_smul_right _ _ _)))
    (Coalgebra.comul (R := ℂ) a)

/-- The multiplicity space `Hom_A(M ⊗ N, K)` for the comultiplication action on `M ⊗[ℂ] N`. -/
noncomputable def comulHomSubmodule (A : Type) [Ring A] [HopfAlgebra ℂ A]
    (M N K : Type) [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]
    [AddCommGroup K] [Module ℂ K] [Module A K] [IsScalarTower ℂ A K] :
    Submodule ℂ (M ⊗[ℂ] N →ₗ[ℂ] K) :=
  ⨅ a : A, LinearMap.ker
    (LinearMap.llcomp ℂ (M ⊗[ℂ] N) K K ((Algebra.lsmul ℂ ℂ K).toLinearMap a) -
      (LinearMap.llcomp ℂ (M ⊗[ℂ] N) (M ⊗[ℂ] N) K).flip (comulAction A M N a))

/-- A complete family `H_1, ..., H_r` of pairwise non-isomorphic finite-dimensional irreducible
`A`-representations ordered by nondecreasing dimension with `n_1 = 1`. -/
structure IsCompleteOrderedIrrepFamily (A : Type) [Ring A] [Algebra ℂ A]
    (r : ℕ) (H : Fin r → Type)
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    [∀ i, Module A (H i)] [∀ i, IsScalarTower ℂ A (H i)] : Prop where
  simple : ∀ i : Fin r, IsSimpleModule A (H i)
  pairwise_noniso : ∀ i j : Fin r, Nonempty (H i ≃ₗ[A] H j) → i = j
  complete : ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [Module A M] [IsScalarTower ℂ A M],
    IsSimpleModule A M → ∃ i : Fin r, Nonempty (M ≃ₗ[A] H i)
  dim_mono : Monotone (fun i : Fin r => Module.finrank ℂ (H i))
  has_unit_dim : ∃ i₀ : Fin r, i₀.1 = 0 ∧ Module.finrank ℂ (H i₀) = 1

/-- Fusion multiplicity `Λ_{(i,j)}^k = n_{i,j}^k = dim_ℂ Hom_A(H_i ⊗ H_j, H_k)`. -/
noncomputable def fusionMult (A : Type) [Ring A] [HopfAlgebra ℂ A]
    {r : ℕ} (H : Fin r → Type)
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    [∀ i, Module A (H i)] [∀ i, IsScalarTower ℂ A (H i)]
    (i j k : Fin r) : ℕ :=
  Module.finrank ℂ (comulHomSubmodule A (H i) (H j) (H k))

/-- A shaded finite-dimensional `C*` planar `*-algebra` of loop modulus `modulus > 0` in Jones's
presentation via shaded box `*-algebras`, left and right strand inclusions, left and right capping
maps (unnormalized conditional expectations), and unnormalized Temperley-Lieb generators. -/
structure ShadedPlanarStarAlgebra : Type 1 where
  modulus : ℝ
  modulus_pos : 0 < modulus
  box : ℕ → Bool → Type
  ring : ∀ n b, Ring (box n b)
  algebra : ∀ n b, Algebra ℂ (box n b)
  finDim : ∀ n b, FiniteDimensional ℂ (box n b)
  starRing : ∀ n b, StarRing (box n b)
  starModule : ∀ n b, StarModule ℂ (box n b)
  cstar_pos : ∀ n b (x : box n b), star x * x = 0 → x = 0
  inclR : ∀ n b, StarAlgHom ℂ (box n b) (box (n + 1) b)
  inclL : ∀ n b, StarAlgHom ℂ (box n b) (box (n + 1) (!b))
  capR : ∀ n b, box (n + 1) b →ₗ[ℂ] box n b
  capL : ∀ n b, box (n + 1) (!b) →ₗ[ℂ] box n b
  jones : ∀ n b, box (n + 2) b
  capR_star : ∀ n b (x : box (n + 1) b), capR n b (star x) = star (capR n b x)
  capL_star : ∀ n b (x : box (n + 1) (!b)), capL n b (star x) = star (capL n b x)
  capR_one : ∀ n b, capR n b 1 = (modulus : ℂ) • (1 : box n b)
  capL_one : ∀ n b, capL n b 1 = (modulus : ℂ) • (1 : box n b)
  capR_mul_left : ∀ n b (a : box n b) (x : box (n + 1) b),
    capR n b (inclR n b a * x) = a * capR n b x
  capR_mul_right : ∀ n b (x : box (n + 1) b) (a : box n b),
    capR n b (x * inclR n b a) = capR n b x * a
  capL_mul_left : ∀ n b (a : box n b) (x : box (n + 1) (!b)),
    capL n b (inclL n b a * x) = a * capL n b x
  capL_mul_right : ∀ n b (x : box (n + 1) (!b)) (a : box n b),
    capL n b (x * inclL n b a) = capL n b x * a
  inclR_inclL : ∀ n b (x : box n b),
    inclR (n + 1) (!b) (inclL n b x) = inclL (n + 1) b (inclR n b x)
  capR_capL : ∀ n b (x : box (n + 2) (!b)),
    capR n b (capL (n + 1) b x) = capL n b (capR (n + 1) (!b) x)
  capR_inclL : ∀ n b (x : box (n + 1) b),
    capR (n + 1) (!b) (inclL (n + 1) b x) = inclL n b (capR n b x)
  capL_inclR : ∀ n b (x : box (n + 1) (!b)),
    capL (n + 1) b (inclR (n + 1) (!b) x) = inclR n b (capL n b x)
  jones_star : ∀ n b, star (jones n b) = jones n b
  jones_sq : ∀ n b, jones n b * jones n b = (modulus : ℂ) • jones n b
  inclL_jones : ∀ n b, inclL (n + 2) b (jones n b) = jones (n + 1) (!b)
  jones_comm : ∀ n b (x : box n b),
    jones n b * inclR (n + 1) b (inclR n b x) = inclR (n + 1) b (inclR n b x) * jones n b
  capR_jones : ∀ n b, capR (n + 1) b (jones n b) = 1
  capL_jones_zero : ∀ b, capL 1 b (jones 0 (!b)) = 1
  jones_braid_right : ∀ n b,
    jones (n + 1) b * inclR (n + 2) b (jones n b) * jones (n + 1) b = jones (n + 1) b
  jones_braid_left : ∀ n b,
    inclR (n + 2) b (jones n b) * jones (n + 1) b * inclR (n + 2) b (jones n b) =
      inclR (n + 2) b (jones n b)
  jones_contract_right : ∀ n b (x : box (n + 1) b),
    jones n b * inclR (n + 1) b x * jones n b =
      inclR (n + 1) b (inclR n b (capR n b x)) * jones n b
  jones_contract_left_true : ∀ x : box 1 false,
    let u : box 2 true := jones 0 true
    let l : box 2 true := inclL 1 false x
    let r : box 2 true := inclR 1 true (inclR 0 true (capL 0 true x))
    u * l * u = r * u
  jones_contract_left_false : ∀ x : box 1 true,
    let u : box 2 false := jones 0 false
    let l : box 2 false := inclL 1 true x
    let r : box 2 false := inclR 1 false (inclR 0 false (capL 0 false x))
    u * l * u = r * u

instance instBoxRing (P : ShadedPlanarStarAlgebra) (n : ℕ) (b : Bool) : Ring (P.box n b) :=
  P.ring n b

instance instBoxAlgebra (P : ShadedPlanarStarAlgebra) (n : ℕ) (b : Bool) : Algebra ℂ (P.box n b) :=
  P.algebra n b

instance instBoxFinDim (P : ShadedPlanarStarAlgebra) (n : ℕ) (b : Bool) :
    FiniteDimensional ℂ (P.box n b) :=
  P.finDim n b

instance instBoxStarRing (P : ShadedPlanarStarAlgebra) (n : ℕ) (b : Bool) :
    StarRing (P.box n b) :=
  P.starRing n b

instance instBoxStarModule (P : ShadedPlanarStarAlgebra) (n : ℕ) (b : Bool) :
    StarModule ℂ (P.box n b) :=
  P.starModule n b

/-- Iterated right cap `P_{n, b} → P_{0, b}` (unnormalized full right trace). -/
def fullCapR (P : ShadedPlanarStarAlgebra) (b : Bool) : (n : ℕ) → P.box n b →ₗ[ℂ] P.box 0 b
  | 0 => LinearMap.id
  | n + 1 => (fullCapR P b n).comp (P.capR n b)

/-- A planar `*-algebra` embedding `P ↪ Q`: injective unital `*-algebra` homomorphisms on all
shaded box spaces intertwining left/right strand inclusions, left/right caps, and Jones/TL
generators. -/
structure PlanarStarAlgebraEmbedding (P Q : ShadedPlanarStarAlgebra) : Type where
  hom : ∀ n b, StarAlgHom ℂ (P.box n b) (Q.box n b)
  injective : ∀ n b, Function.Injective (hom n b)
  map_inclR : ∀ n b (x : P.box n b), hom (n + 1) b (P.inclR n b x) = Q.inclR n b (hom n b x)
  map_inclL : ∀ n b (x : P.box n b), hom (n + 1) (!b) (P.inclL n b x) = Q.inclL n b (hom n b x)
  map_capR : ∀ n b (x : P.box (n + 1) b), hom n b (P.capR n b x) = Q.capR n b (hom (n + 1) b x)
  map_capL : ∀ n b (x : P.box (n + 1) (!b)),
    hom n b (P.capL n b x) = Q.capL n b (hom (n + 1) (!b) x)
  map_jones : ∀ n b, hom (n + 2) b (P.jones n b) = Q.jones n b

/-- Characterization (Szymanski; Kodiyalam-Landau-Sunder) of the irreducible depth-2 subfactor
planar `*-algebra` `P(R^A ⊂ R)` associated to a finite-dimensional Kac algebra `A` of dimension
`D = dim_ℂ A` and loop modulus `δ = √D`. -/
def IsKacSubfactorPlanarAlgebra (A : Type) [Ring A] [HopfAlgebra ℂ A] [FiniteDimensional ℂ A]
    [StarRing A] [StarModule ℂ A] (P : ShadedPlanarStarAlgebra) : Prop :=
  P.modulus = Real.sqrt (Module.finrank ℂ A : ℝ) ∧
  (∀ b : Bool, Module.finrank ℂ (P.box 0 b) = 1) ∧
  (∀ b : Bool, Module.finrank ℂ (P.box 1 b) = 1) ∧
  (∀ n b, Module.finrank ℂ (P.box (n + 1) b) = (Module.finrank ℂ A) ^ n) ∧
  (∀ (c : ℂ) (x : P.box 1 true),
    P.capR 0 true x = c • (1 : P.box 0 true) → P.capL 0 false x = c • (1 : P.box 0 false)) ∧
  (∀ (c : ℂ) (x : P.box 1 false),
    P.capR 0 false x = c • (1 : P.box 0 false) → P.capL 0 true x = c • (1 : P.box 0 true)) ∧
  (∀ n b (x y : P.box n b), fullCapR P b n (x * y) = fullCapR P b n (y * x)) ∧
  (∀ n b (x : P.box n b), x ≠ 0 →
    ∃ r : ℝ, 0 < r ∧ fullCapR P b n (star x * x) = (r : ℂ) • (1 : P.box 0 b)) ∧
  (∀ n b, Algebra.adjoin ℂ
    (Set.range (P.inclR (n + 2) b) ∪ {P.jones (n + 1) b}) = ⊤) ∧
  ∃ (h : A) (ψPos : StarAlgEquiv ℂ A (P.box 2 true))
      (ψNeg : (A →ₗ[ℂ] ℂ) ≃ₗ[ℂ] P.box 2 false),
    IsNormalizedHaarIntegral A h ∧
    (∀ φ ψ : A →ₗ[ℂ] ℂ, ψNeg (dualMul φ ψ) = ψNeg φ * ψNeg ψ) ∧
    ψNeg (Coalgebra.counit (R := ℂ)) = 1 ∧
    (∀ φ : A →ₗ[ℂ] ℂ, ψNeg (dualStar φ) = star (ψNeg φ)) ∧
    ψPos ((P.modulus : ℂ) • h) = P.jones 0 true ∧
    ψNeg ((P.modulus : ℂ) • haarTrace A) = P.jones 0 false ∧
    (∀ a : A, P.capR 1 true (ψPos a) = ((P.modulus : ℂ) * haarTrace A a) • 1) ∧
    (∀ a : A, P.capL 1 false (ψPos a) = ((P.modulus : ℂ) * haarTrace A a) • 1) ∧
    (∀ φ : A →ₗ[ℂ] ℂ, P.capR 1 false (ψNeg φ) = ((P.modulus : ℂ) * φ h) • 1) ∧
    (∀ φ : A →ₗ[ℂ] ℂ, P.capL 1 true (ψNeg φ) = ((P.modulus : ℂ) * φ h) • 1) ∧
    (∀ (a : A) (φ : A →ₗ[ℂ] ℂ),
      let rA : P.box 3 true := P.inclR 2 true (ψPos a)
      let lF : P.box 3 true := P.inclL 2 false (ψNeg φ)
      let mapL : A →ₗ[ℂ] P.box 3 true :=
        (P.inclL 2 false).toAlgHom.toLinearMap.comp (ψNeg.toLinearMap.comp (dualLeftAct φ))
      let mapR : A →ₗ[ℂ] P.box 3 true :=
        (P.inclR 2 true).toAlgHom.toLinearMap.comp ψPos.toAlgEquiv.toLinearMap
      rA * lF =
        TensorProduct.lift ((LinearMap.mul ℂ (P.box 3 true)).compl₁₂ mapL mapR)
          (Coalgebra.comul (R := ℂ) a))

/-- A finite bipartite multigraph with even vertex part `V true`, odd vertex part `V false`, and
undirected edge set `E` joining `src e : V true` and `dst e : V false`. -/
structure BipartiteMultigraph : Type 1 where
  V : Bool → Type
  finV : ∀ b, Fintype (V b)
  E : Type
  finE : Fintype E
  src : E → V true
  dst : E → V false

instance instGraphFinV (G : BipartiteMultigraph) (b : Bool) : Fintype (G.V b) := G.finV b

instance instGraphFinE (G : BipartiteMultigraph) : Fintype G.E := G.finE

/-- Endpoint of an undirected edge `e : G.E` in the part `G.V b`. -/
def BipartiteMultigraph.endpt (G : BipartiteMultigraph) : (b : Bool) → G.E → G.V b
  | true => G.src
  | false => G.dst

/-- A strictly positive Perron-Frobenius eigenvector `μ` of eigenvalue `δ > 0` on `G`. -/
def IsPerronFrobenius (G : BipartiteMultigraph) (δ : ℝ) (μ : ∀ b, G.V b → ℝ) : Prop :=
  0 < δ ∧
  (∀ b (v : G.V b), 0 < μ b v) ∧
  (∀ u : G.V true, (∑ᶠ e : G.E, ∑ᶠ _ : G.src e = u, μ false (G.dst e)) = δ * μ true u) ∧
  (∀ w : G.V false, (∑ᶠ e : G.E, ∑ᶠ _ : G.dst e = w, μ true (G.src e)) = δ * μ false w)

/-- Alternating vertex parity after `n` edges starting in `b`. -/
def parityShift : Bool → ℕ → Bool
  | b, 0 => b
  | true, n + 1 => parityShift false n
  | false, n + 1 => parityShift true n

/-- Paths of length `n` in `G` starting in `G.V b`. -/
structure GraphPath (G : BipartiteMultigraph) (b : Bool) (n : ℕ) : Type where
  vert : (k : Fin (n + 1)) → G.V (parityShift b k.1)
  edge : Fin n → G.E
  inc_left : ∀ i : Fin n, G.endpt (parityShift b i.1) (edge i) = vert i.castSucc
  inc_right : ∀ i : Fin n, G.endpt (parityShift b (i.1 + 1)) (edge i) = vert i.succ

/-- Initial vertex of a path of length `n`. -/
def GraphPath.start {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) : G.V b :=
  p.vert 0

/-- Terminal vertex of a path of length `n`. -/
def GraphPath.finish {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) : G.V (parityShift b n) :=
  p.vert (Fin.last n)

/-- Prefix path of length `n` obtained by dropping the last edge of a length-`(n + 1)` path. -/
def GraphPath.init {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b (n + 1)) : GraphPath G b n where
  vert k := p.vert k.castSucc
  edge i := p.edge i.castSucc
  inc_left i := p.inc_left i.castSucc
  inc_right i := p.inc_right i.castSucc

/-- Suffix path of length `n` obtained by dropping the first edge of a length-`(n + 1)` path
starting in `G.V (!b)`. -/
def GraphPath.tail {G : BipartiteMultigraph} :
    {b : Bool} → {n : ℕ} → GraphPath G (!b) (n + 1) → GraphPath G b n
  | true, _, p =>
    { vert := fun k => p.vert k.succ
      edge := fun i => p.edge i.succ
      inc_left := fun i => p.inc_left i.succ
      inc_right := fun i => p.inc_right i.succ }
  | false, _, p =>
    { vert := fun k => p.vert k.succ
      edge := fun i => p.edge i.succ
      inc_left := fun i => p.inc_left i.succ
      inc_right := fun i => p.inc_right i.succ }

/-- Closed loops of length `2n` in `G` presented as pairs of length-`n` paths sharing initial and
terminal vertices (the standard loop basis of Jones's graph planar algebra `P_{n, b}(G)`). -/
structure GraphLoop (G : BipartiteMultigraph) (b : Bool) (n : ℕ) : Type where
  top : GraphPath G b n
  bot : GraphPath G b n
  start_eq : top.start = bot.start
  finish_eq : top.finish = bot.finish

/-- The `(n, b)`-box space of the graph planar algebra `P(G)`. -/
abbrev GraphBox (G : BipartiteMultigraph) (n : ℕ) (b : Bool) : Type :=
  GraphLoop G b n → ℂ

/-- Vertical multiplication in `P_{n, b}(G)`. -/
noncomputable def gpaMul {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (f g : GraphBox G n b) : GraphBox G n b :=
  fun l =>
    ∑ᶠ m : GraphPath G b n,
      ∑ᶠ hs : l.top.start = m.start,
        ∑ᶠ hf : l.top.finish = m.finish,
          f ⟨l.top, m, hs, hf⟩ *
            g ⟨m, l.bot, hs.symm.trans l.start_eq, hf.symm.trans l.finish_eq⟩

/-- Multiplicative identity in `P_{n, b}(G)`. -/
noncomputable def gpaOne {G : BipartiteMultigraph} {n : ℕ} {b : Bool} : GraphBox G n b :=
  fun l => ∑ᶠ _ : l.top = l.bot, (1 : ℂ)

/-- Adjoint involution in `P_{n, b}(G)`. -/
def gpaStar {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (f : GraphBox G n b) : GraphBox G n b :=
  fun l => star (f ⟨l.bot, l.top, l.start_eq.symm, l.finish_eq.symm⟩)

/-- Right strand inclusion `P_{n, b}(G) → P_{n+1, b}(G)`. -/
noncomputable def gpaInclR {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (f : GraphBox G n b) : GraphBox G (n + 1) b :=
  fun l =>
    ∑ᶠ he : l.top.edge (Fin.last n) = l.bot.edge (Fin.last n),
      f ⟨l.top.init, l.bot.init, l.start_eq,
        (l.top.inc_left (Fin.last n)).symm.trans
          ((congrArg (G.endpt (parityShift b n)) he).trans (l.bot.inc_left (Fin.last n)))⟩

/-- Left strand inclusion `P_{n, b}(G) → P_{n+1, !b}(G)`. -/
noncomputable def gpaInclL {G : BipartiteMultigraph} {n : ℕ} :
    {b : Bool} → GraphBox G n b → GraphBox G (n + 1) (!b)
  | true, f, l =>
      ∑ᶠ he : l.top.edge 0 = l.bot.edge 0,
        f ⟨l.top.tail, l.bot.tail,
          (l.top.inc_right 0).symm.trans ((congrArg G.src he).trans (l.bot.inc_right 0)),
          l.finish_eq⟩
  | false, f, l =>
      ∑ᶠ he : l.top.edge 0 = l.bot.edge 0,
        f ⟨l.top.tail, l.bot.tail,
          (l.top.inc_right 0).symm.trans ((congrArg G.dst he).trans (l.bot.inc_right 0)),
          l.finish_eq⟩

/-- Right capping map `P_{n+1, b}(G) → P_{n, b}(G)` weighted by the Perron-Frobenius vector `μ`. -/
noncomputable def gpaCapR {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) {n : ℕ} {b : Bool}
    (f : GraphBox G (n + 1) b) : GraphBox G n b :=
  fun l =>
    ∑ᶠ l' : GraphLoop G b (n + 1),
      ∑ᶠ _ : l'.top.init = l.top ∧ l'.bot.init = l.bot ∧
          l'.top.edge (Fin.last n) = l'.bot.edge (Fin.last n),
        ((μ (parityShift b (n + 1)) l'.top.finish /
            μ (parityShift b n) l.top.finish : ℝ) : ℂ) * f l'

/-- Left capping map `P_{n+1, !b}(G) → P_{n, b}(G)` weighted by the Perron-Frobenius vector `μ`. -/
noncomputable def gpaCapL {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) {n : ℕ} {b : Bool}
    (f : GraphBox G (n + 1) (!b)) : GraphBox G n b :=
  fun l =>
    ∑ᶠ l' : GraphLoop G (!b) (n + 1),
      ∑ᶠ _ : l'.top.tail = l.top ∧ l'.bot.tail = l.bot ∧ l'.top.edge 0 = l'.bot.edge 0,
        ((μ (!b) l'.top.start / μ b l.top.start : ℝ) : ℂ) * f l'

/-- Unnormalized Temperley-Lieb generator `U_{n+1, b} ∈ P_{n+2, b}(G)` (Jones). -/
noncomputable def gpaJones {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) (n : ℕ) (b : Bool) :
    GraphBox G (n + 2) b :=
  fun l =>
    ∑ᶠ _ : l.top.init.init = l.bot.init.init ∧
        l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
        l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n),
      ((Real.sqrt (μ (parityShift b (n + 1)) l.top.init.finish *
          μ (parityShift b (n + 1)) l.bot.init.finish) /
          μ (parityShift b n) l.top.init.init.finish : ℝ) : ℂ)

/-- Predicate stating that `Q` is Jones's graph planar `*-algebra` `P(G)` attached to a finite
bipartite multigraph `G` and Perron-Frobenius data `(δ, μ)`. -/
def IsGraphPlanarAlgebra (G : BipartiteMultigraph) (δ : ℝ) (μ : ∀ b, G.V b → ℝ)
    (Q : ShadedPlanarStarAlgebra) : Prop :=
  Q.modulus = δ ∧
  ∃ e : ∀ n b, Q.box n b ≃ₗ[ℂ] GraphBox G n b,
    (∀ n b (x y : Q.box n b), e n b (x * y) = gpaMul (e n b x) (e n b y)) ∧
    (∀ n b, e n b 1 = gpaOne) ∧
    (∀ n b (x : Q.box n b), e n b (star x) = gpaStar (e n b x)) ∧
    (∀ n b (x : Q.box n b), e (n + 1) b (Q.inclR n b x) = gpaInclR (e n b x)) ∧
    (∀ n b (x : Q.box n b), e (n + 1) (!b) (Q.inclL n b x) = gpaInclL (e n b x)) ∧
    (∀ n b (x : Q.box (n + 1) b), e n b (Q.capR n b x) = gpaCapR μ (e (n + 1) b x)) ∧
    (∀ n b (x : Q.box (n + 1) (!b)), e n b (Q.capL n b x) = gpaCapL μ (e (n + 1) (!b) x)) ∧
    (∀ n b, e (n + 2) b (Q.jones n b) = gpaJones μ n b)

/-- The bipartite multigraph `G(Λ)` of the fusion inclusion matrix `Λ_{(i,j)}^k = n_{i,j}^k` of
`[Δ(A) ⊂ A ⊗ A]`, with `r^2` even vertices `(i, j) ∈ Fin r × Fin r`, `r` odd vertices
`k ∈ Fin r`, and `n_{i,j}^k` edges joining `(i, j)` and `k`. -/
noncomputable def fusionBipartiteGraph (A : Type) [Ring A] [HopfAlgebra ℂ A]
    (r : ℕ) (H : Fin r → Type)
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    [∀ i, Module A (H i)] [∀ i, IsScalarTower ℂ A (H i)] : BipartiteMultigraph where
  V b := Bool.rec (Fin r) (Fin r × Fin r) b
  finV b := Bool.rec inferInstance inferInstance b
  E := Sigma fun ij : Fin r × Fin r => Sigma fun k : Fin r => Fin (fusionMult A H ij.1 ij.2 k)
  finE := inferInstance
  src e := e.1
  dst e := e.2.1

/-- The fusion ring graph planar `*-algebra` `P(Λ)` of `G(Λ)`. -/
def IsFusionRingPlanarAlgebra (A : Type) [Ring A] [HopfAlgebra ℂ A]
    (r : ℕ) (H : Fin r → Type)
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    [∀ i, Module A (H i)] [∀ i, IsScalarTower ℂ A (H i)]
    (Q : ShadedPlanarStarAlgebra) : Prop :=
  ∃ (δ : ℝ) (μ : ∀ b, (fusionBipartiteGraph A r H).V b → ℝ),
    IsPerronFrobenius (fusionBipartiteGraph A r H) δ μ ∧
    IsGraphPlanarAlgebra (fusionBipartiteGraph A r H) δ μ Q

/-- Does the subfactor planar `*-algebra` `P(R^A ⊂ R)` of every finite-dimensional Kac algebra
`A` embed into the graph planar `*-algebra` `P(Λ)` of its fusion inclusion matrix
`Λ_{(i,j)}^k = n_{i,j}^k`? -/
theorem main :
    ∀ (A : Type) [Ring A] [HopfAlgebra ℂ A] [FiniteDimensional ℂ A]
      [StarRing A] [StarModule ℂ A],
      IsKacAlgebra A →
    ∀ (r : ℕ) (H : Fin r → Type)
      [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
      [∀ i, Module A (H i)] [∀ i, IsScalarTower ℂ A (H i)],
      IsCompleteOrderedIrrepFamily A r H →
    ∀ (P Q : ShadedPlanarStarAlgebra),
      IsKacSubfactorPlanarAlgebra A P →
      IsFusionRingPlanarAlgebra A r H Q →
      Nonempty (PlanarStarAlgebraEmbedding P Q) := by
  sorry

end OMA.S_mo_141955
