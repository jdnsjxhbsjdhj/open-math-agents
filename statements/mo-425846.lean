import Mathlib

/-!
# Compatibility of Thom classes (MathOverflow 425846)

Source: https://mathoverflow.net/questions/425846/compatibility-of-thom-classes

Given a multiplicative generalized (Eilenberg--Steenrod) cohomology theory $\mathcal{H}^\bullet$
and real vector bundles $p : E \to X$ over finite CW-complexes, an $\mathcal{H}^\bullet$-orientation
corresponds to a choice of Thom class $\lambda_E \in \tilde{\mathcal{H}}^{\mathrm{rk}(E)}(\mathrm{Th}(E))$.
The question asks whether Thom classes can be chosen compatibly with composition of Gysin maps,
external products
$$\lambda_{E \times F} = \mathrm{Th}(q)^* \lambda_E \cup \mathrm{Th}(p)^* \lambda_F,$$
and pullbacks
$$\lambda_{f^* E} = \mathrm{Th}(g)^* \lambda_E.$$

The answer is **no** for any multiplicative generalized cohomology theory whose coefficient ring
has $2 \neq 0$ (including ordinary singular cohomology $H^\bullet(-;\mathbb{Z})$, $K$-theory,
and $KO$-theory): even for the trivial rank-$1$ real vector bundle $E = (\mathbb{R} \to \mathrm{pt})$,
its Thom space is $\mathrm{OnePoint}\,\mathbb{R} \cong S^1$, and fiberwise negation $v \mapsto -v$
is a bundle automorphism covering $\mathrm{id}_{\mathrm{pt}}$. By the Mayer--Vietoris sequence on
$S^1$, the induced reflection acts as $-\mathrm{id}$ on $\tilde{\mathcal{H}}^1(S^1)$, so pullback
compatibility forces $\lambda_E = -\lambda_E$, i.e. $2 \lambda_E = 0$, contradicting that
$\lambda_E$ is a free generator over $\mathcal{H}^0(\mathrm{pt})$.

Formalization notes:
* `PointedSpace` bundles a topological space in `Type` with a distinguished basepoint.
* `OnePoint E` is the one-point compactification of a total space `E`, with basepoint `∞`.
* `ReducedCohomologyTheory` records a reduced generalized cohomology theory with coefficient
  ring `coeff`, contravariant functoriality (`map_id`, `map_comp`), pointed homotopy invariance
  (`map_homotopic`), and the Mayer--Vietoris connecting homomorphism (`mv_delta`) with exactness,
  naturality, and antisymmetry under swapping the two open sets.
* `ThomClassChoice H` assigns to each trivial finite-rank real vector bundle `X × (Fin r → ℝ)`
  over a compact space `X` a class in `H.H r (onePointPt (X × (Fin r → ℝ)))` such that:
  (1) on the trivial rank-$1$ bundle over `PUnit`, the class freely generates
      `H.H 1 (onePointPt (PUnit × (Fin 1 → ℝ)))` as an `H.coeff`-module;
  (2) pullback naturality holds for proper bundle maps `g(y, v) = (f y, A y v)` covering `f : Y → X`.
-/

namespace OMA.S_mo_425846

/-- A pointed topological space in `Type`. -/
structure PointedSpace where
  carrier : Type
  [top : TopologicalSpace carrier]
  pt : carrier

instance (X : PointedSpace) : TopologicalSpace X.carrier := X.top

/-- A basepoint-preserving continuous map between pointed spaces. -/
structure PointedMap (X Y : PointedSpace) where
  toFun : C(X.carrier, Y.carrier)
  map_pt : toFun X.pt = Y.pt

/-- The identity pointed map. -/
def PointedMap.id (X : PointedSpace) : PointedMap X X where
  toFun := ContinuousMap.id X.carrier
  map_pt := rfl

/-- Composition of pointed maps. -/
def PointedMap.comp {X Y Z : PointedSpace} (g : PointedMap Y Z) (f : PointedMap X Y) :
    PointedMap X Z where
  toFun := g.toFun.comp f.toFun
  map_pt := by simp [f.map_pt, g.map_pt]

/-- Pointed homotopy between two pointed maps. -/
def PointedHomotopic {X Y : PointedSpace} (f g : PointedMap X Y) : Prop :=
  ∃ h : C(unitInterval × X.carrier, Y.carrier),
    (∀ x, h (0, x) = f.toFun x) ∧
    (∀ x, h (1, x) = g.toFun x) ∧
    (∀ s, h (s, X.pt) = Y.pt)

/-- A subspace containing the basepoint, viewed as a pointed space. -/
def subPt (X : PointedSpace) (U : Set X.carrier) (hU : X.pt ∈ U) : PointedSpace where
  carrier := U
  pt := ⟨X.pt, hU⟩

/-- The inclusion of a pointed subspace. -/
def subInclPt (X : PointedSpace) (U : Set X.carrier) (hU : X.pt ∈ U) :
    PointedMap (subPt X U hU) X where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  map_pt := rfl

/-- The identity map from `U ∩ V` to `V ∩ U` as a pointed map. -/
def interSwapPt (X : PointedSpace) (U V : Set X.carrier) (hpt : X.pt ∈ U ∩ V) :
    PointedMap (subPt X (U ∩ V) hpt) (subPt X (V ∩ U) ⟨hpt.2, hpt.1⟩) where
  toFun := ⟨fun x => ⟨x.1, x.2.2, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  map_pt := rfl

/-- The one-point compactification of a space, pointed at infinity. -/
def onePointPt (E : Type) [TopologicalSpace E] : PointedSpace where
  carrier := OnePoint E
  pt := OnePoint.infty

/-- A reduced generalized cohomology theory with coefficient ring `coeff` and Mayer--Vietoris
boundary maps satisfying exactness, naturality, and swap-antisymmetry. -/
structure ReducedCohomologyTheory where
  /-- The coefficient ring $\mathcal{H}^0(\mathrm{pt})$. -/
  coeff : Type
  [ringCoeff : Ring coeff]
  /-- Reduced cohomology groups $\tilde{\mathcal{H}}^n(X)$. -/
  H : ℤ → PointedSpace → Type
  [addCommGroupH : ∀ n X, AddCommGroup (H n X)]
  [moduleH : ∀ n X, Module coeff (H n X)]
  /-- Induced pullback homomorphism $f^* : \tilde{\mathcal{H}}^n(Y) \to \tilde{\mathcal{H}}^n(X)$. -/
  map : ∀ {n : ℤ} {X Y : PointedSpace}, PointedMap X Y → (H n Y →ₗ[coeff] H n X)
  /-- Functoriality: $\mathrm{id}^* = \mathrm{id}$. -/
  map_id : ∀ {n : ℤ} {X : PointedSpace} (x : H n X), map (PointedMap.id X) x = x
  /-- Functoriality: $(g \circ f)^* = f^* \circ g^*$. -/
  map_comp : ∀ {n : ℤ} {X Y Z : PointedSpace} (g : PointedMap Y Z) (f : PointedMap X Y) (z : H n Z),
    map (g.comp f) z = map f (map g z)
  /-- Pointed homotopy invariance. -/
  map_homotopic : ∀ {n : ℤ} {X Y : PointedSpace} {f g : PointedMap X Y},
    PointedHomotopic f g → ∀ y : H n Y, map f y = map g y
  /-- Reduced cohomology of a pointed-contractible space vanishes. -/
  vanish_contractible : ∀ (n : ℤ) (X : PointedSpace),
    PointedHomotopic (PointedMap.id X) ⟨ContinuousMap.const _ X.pt, rfl⟩ →
    ∀ x : H n X, x = 0
  /-- Mayer--Vietoris connecting homomorphism for a pointed open cover. -/
  mv_delta : ∀ (n : ℤ) (X : PointedSpace) (U V : Set X.carrier),
    IsOpen U → IsOpen V → U ∪ V = Set.univ → ∀ (hpt : X.pt ∈ U ∩ V),
    H n (subPt X (U ∩ V) hpt) →ₗ[coeff] H (n + 1) X
  /-- Mayer--Vietoris exactness at $\tilde{\mathcal{H}}^{n+1}(X)$. -/
  mv_exact : ∀ (n : ℤ) (X : PointedSpace) (U V : Set X.carrier)
    (hUo : IsOpen U) (hVo : IsOpen V) (hUV : U ∪ V = Set.univ) (hpt : X.pt ∈ U ∩ V)
    (β : H (n + 1) X),
    map (subInclPt X U hpt.1) β = 0 →
    map (subInclPt X V hpt.2) β = 0 →
    ∃ α : H n (subPt X (U ∩ V) hpt), mv_delta n X U V hUo hVo hUV hpt α = β
  /-- Naturality of the Mayer--Vietoris connecting homomorphism. -/
  mv_natural : ∀ (n : ℤ) {X Y : PointedSpace} (f : PointedMap X Y)
    (U V : Set X.carrier) (U' V' : Set Y.carrier)
    (hUo : IsOpen U) (hVo : IsOpen V) (hUV : U ∪ V = Set.univ) (hpt : X.pt ∈ U ∩ V)
    (hUo' : IsOpen U') (hVo' : IsOpen V') (hUV' : U' ∪ V' = Set.univ) (hpt' : Y.pt ∈ U' ∩ V')
    (hfU : ∀ x ∈ U, f.toFun x ∈ U') (hfV : ∀ x ∈ V, f.toFun x ∈ V')
    (α : H n (subPt Y (U' ∩ V') hpt')),
    map f (mv_delta n Y U' V' hUo' hVo' hUV' hpt' α) =
      mv_delta n X U V hUo hVo hUV hpt
        (map ({ toFun := ⟨fun x => ⟨f.toFun x.1, hfU x.1 x.2.1, hfV x.1 x.2.2⟩,
                 (f.toFun.continuous.comp continuous_subtype_val).subtype_mk _⟩,
                map_pt := Subtype.ext f.map_pt } :
              PointedMap (subPt X (U ∩ V) hpt) (subPt Y (U' ∩ V') hpt')) α)
  /-- Antisymmetry of the Mayer--Vietoris connecting homomorphism under swapping $U$ and $V$. -/
  mv_swap : ∀ (n : ℤ) (X : PointedSpace) (U V : Set X.carrier)
    (hUo : IsOpen U) (hVo : IsOpen V) (hUV : U ∪ V = Set.univ) (hpt : X.pt ∈ U ∩ V)
    (α : H n (subPt X (V ∩ U) ⟨hpt.2, hpt.1⟩)),
    mv_delta n X V U hVo hUo (by rw [Set.union_comm]; exact hUV) ⟨hpt.2, hpt.1⟩ α =
      -mv_delta n X U V hUo hVo hUV hpt (map (interSwapPt X U V hpt) α)

instance (H : ReducedCohomologyTheory) : Ring H.coeff := H.ringCoeff
instance (H : ReducedCohomologyTheory) (n : ℤ) (X : PointedSpace) : AddCommGroup (H.H n X) :=
  H.addCommGroupH n X
instance (H : ReducedCohomologyTheory) (n : ℤ) (X : PointedSpace) : Module H.coeff (H.H n X) :=
  H.moduleH n X

/-- A choice of Thom classes for trivial finite-rank real vector bundles over compact spaces,
compatible with pullbacks along proper bundle automorphisms and normalized on the trivial rank-$1$
bundle over a point. -/
structure ThomClassChoice (H : ReducedCohomologyTheory) where
  /-- Chosen Thom class $\lambda_{X \times \mathbb{R}^r} \in \tilde{\mathcal{H}}^r(\mathrm{Th}(X \times \mathbb{R}^r))$. -/
  thom : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (r : ℕ),
    H.H (r : ℤ) (onePointPt (X × (Fin r → ℝ)))
  /-- Normalization: on the trivial rank-$1$ bundle over a point, the Thom class freely generates
  $\tilde{\mathcal{H}}^1(\mathrm{OnePoint}(\mathrm{pt} \times \mathbb{R}))$ over `H.coeff`. -/
  thom_fiber_basis :
    ∃ e : H.coeff ≃ₗ[H.coeff] H.H 1 (onePointPt (PUnit × (Fin 1 → ℝ))),
      e 1 = thom PUnit 1
  /-- Pullback compatibility for continuous linear bundle maps $g(x, v) = (f(x), A(x)(v))$ whose
  one-point compactification map is continuous. -/
  thom_pullback : ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (r : ℕ)
    (f : C(Y, X)) (A : Y → ((Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ)))
    (hc : Continuous (OnePoint.map (fun p : Y × (Fin r → ℝ) => (f p.1, A p.1 p.2)))),
    H.map ⟨⟨OnePoint.map (fun p : Y × (Fin r → ℝ) => (f p.1, A p.1 p.2)), hc⟩, rfl⟩
      (thom X r) = thom Y r

/-- For any reduced generalized cohomology theory with $2 \neq 0$ in its coefficient ring, there is
no choice of Thom classes compatible with pullback along bundle automorphisms. -/
theorem main :
    ∀ (H : ReducedCohomologyTheory),
      (2 : H.coeff) ≠ 0 →
      ¬ Nonempty (ThomClassChoice H) := by
  sorry

end OMA.S_mo_425846
