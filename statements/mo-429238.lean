import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.CompactOpen

/-!
# Two topologies on the space of maps from an algebraically closed field to a projective variety

Source: https://mathoverflow.net/questions/429238

For a complex quasi-projective variety `U` (with projective closure `Ū`) and a complex projective
variety `Y`, equip the set `Mor(U, Y)` of regular morphisms with the bounded-degree topology
(compact-open convergence on complex analytic points with bounded degree of the graph closure in
`Ū × Y`). For a finite group `G` acting algebraically on a complex projective variety `X` with
projective quotient `X/G`, let `Mor_liftable(U, X/G) ⊆ Mor(U, X/G)` be the subspace of morphisms
lifting to `Mor(U, X)`. Taking filtered colimit topologies over connected étale opens of `U` for an
algebraic closure `K(U)̄` of the function field of `U`, is the canonical bijection
`i : Mor_liftable(K(U)̄, X/G) → Mor(K(U)̄, X/G)` necessarily a homeomorphism?
-/

namespace OMA.S_mo_429238

/-- Projective proportionality equivalence relation on nonzero vectors in `Kⁿ⁺¹`. -/
def projSetoid (n : ℕ) (K : Type*) [Field K] : Setoid { v : Fin (n + 1) → K // v ≠ 0 } where
  r u w := ∃ c : Kˣ, (c : K) • u.1 = w.1
  iseqv :=
    ⟨fun u => ⟨1, one_smul K u.1⟩,
      fun ⟨c, hc⟩ =>
        ⟨c⁻¹, (congrArg (((c⁻¹ : Kˣ) : K) • ·) hc).symm.trans (inv_smul_smul c _)⟩,
      fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
        ⟨c₂ * c₁, (mul_smul (c₂ : K) (c₁ : K) _).trans ((congrArg ((c₂ : K) • ·) h₁).trans h₂)⟩⟩

/-- Projective `n`-space `ℙⁿ(K)` over a field `K`. -/
abbrev ProjPoint (n : ℕ) (K : Type*) [Field K] : Type _ := Quotient (projSetoid n K)

/-- Complex projective `n`-space `ℙⁿ(ℂ)` with its complex-analytic quotient topology. -/
abbrev ProjSpace (n : ℕ) : Type := ProjPoint n ℂ

/-- Evaluation of a complex polynomial on a `K`-vector for a `ℂ`-algebra `K`. -/
noncomputable def evalAlg {n : ℕ} {K : Type*} [CommRing K] [Algebra ℂ K]
    (v : Fin n → K) (P : MvPolynomial (Fin n) ℂ) : K :=
  MvPolynomial.eval₂ (algebraMap ℂ K) v P

/-- A polynomial `P ∈ ℂ[X₀, …, Xₙ]` vanishes at `x ∈ ℙⁿ(K)` if it vanishes on all lifts of `x`. -/
def projVanishes {n : ℕ} {K : Type*} [Field K] [Algebra ℂ K]
    (P : MvPolynomial (Fin (n + 1)) ℂ) (x : ProjPoint n K) : Prop :=
  ∀ v : { v : Fin (n + 1) → K // v ≠ 0 }, Quotient.mk'' v = x → evalAlg v.1 P = 0

/-- A subset of `ℙⁿ(ℂ)` is projective Zariski-closed if it is cut out by finitely many homogeneous
polynomials. -/
def IsProjClosed {n : ℕ} (S : Set (ProjSpace n)) : Prop :=
  ∃ F : Finset (MvPolynomial (Fin (n + 1)) ℂ),
    (∀ P ∈ F, ∃ d : ℕ, P.IsHomogeneous d) ∧
    S = { x : ProjSpace n | ∀ P ∈ F, projVanishes P x }

/-- A complex projective variety in `ℙⁿ(ℂ)`: a nonempty Zariski-irreducible projective closed
set. -/
def IsProjVariety {n : ℕ} (X : Set (ProjSpace n)) : Prop :=
  X.Nonempty ∧ IsProjClosed X ∧
    ∀ S₁ S₂ : Set (ProjSpace n), IsProjClosed S₁ → IsProjClosed S₂ →
      X ⊆ S₁ ∪ S₂ → X ⊆ S₁ ∨ X ⊆ S₂

/-- A connected (irreducible) complex quasi-projective variety `V = Z \ W ⊆ ℙʳ(ℂ)` with projective
closure `Z` and removed projective closed set `W`. -/
structure QuasiProjVar (r : ℕ) where
  closureSet : Set (ProjSpace r)
  removedSet : Set (ProjSpace r)
  isVariety : IsProjVariety closureSet
  isClosed_removed : IsProjClosed removedSet
  carrier_nonempty : (closureSet \ removedSet).Nonempty

/-- The underlying locally closed set `V = Z \ W ⊆ ℙʳ(ℂ)` of a quasi-projective variety. -/
def QuasiProjVar.carrier {r : ℕ} (V : QuasiProjVar r) : Set (ProjSpace r) :=
  V.closureSet \ V.removedSet

/-- A local homogeneous polynomial representation of degree `d` for `f : V → Y`, valid on the
principal Zariski-open locus where the degree-`e` homogeneous polynomial `Q` is nonzero. -/
def IsLocalHomogRep {r N : ℕ} {V : Set (ProjSpace r)} {Y : Set (ProjSpace N)}
    (f : V → Y) (d e : ℕ) (Q : MvPolynomial (Fin (r + 1)) ℂ)
    (P : Fin (N + 1) → MvPolynomial (Fin (r + 1)) ℂ) : Prop :=
  Q.IsHomogeneous e ∧
    (∀ j : Fin (N + 1), (P j).IsHomogeneous d) ∧
    ∀ (w : V) (u : { u : Fin (r + 1) → ℂ // u ≠ 0 }),
      Quotient.mk'' u = w.1 → MvPolynomial.eval u.1 Q ≠ 0 →
      ∃ hne : (fun j => MvPolynomial.eval u.1 (P j)) ≠ 0,
        (f w).1 = Quotient.mk'' ⟨fun j => MvPolynomial.eval u.1 (P j), hne⟩

/-- A regular morphism `f : V → Y` between complex quasi-projective varieties. -/
structure RegMor {r N : ℕ} (V : Set (ProjSpace r)) (Y : Set (ProjSpace N)) where
  toContinuousMap : C(V, Y)
  isRegular : ∀ v : V, ∃ (d e : ℕ) (Q : MvPolynomial (Fin (r + 1)) ℂ)
      (P : Fin (N + 1) → MvPolynomial (Fin (r + 1)) ℂ),
    ¬ projVanishes Q v.1 ∧ IsLocalHomogRep toContinuousMap d e Q P

/-- Composition of two continuous functions underlying regular morphisms (predicate form). -/
def RegMor.IsComp {r₁ r₂ r₃ : ℕ} {V₁ : Set (ProjSpace r₁)} {V₂ : Set (ProjSpace r₂)}
    {V₃ : Set (ProjSpace r₃)} (g : RegMor V₂ V₃) (f : RegMor V₁ V₂) (h : RegMor V₁ V₃) : Prop :=
  ∀ v : V₁, h.toContinuousMap v = g.toContinuousMap (f.toContinuousMap v)

/-- A subset of `ℙʳ(ℂ) × ℙᴺ(ℂ)` is bihomogeneously Zariski-closed if it is cut out by finitely
many bihomogeneous polynomials. -/
def IsBihomogClosed {r N : ℕ} (T : Set (ProjSpace r × ProjSpace N)) : Prop :=
  ∃ F : Finset (MvPolynomial (Fin (r + 1) ⊕ Fin (N + 1)) ℂ),
    (∀ H ∈ F, ∃ d₁ d₂ : ℕ,
      ∀ m ∈ H.support, (∑ i : Fin (r + 1), m (Sum.inl i)) = d₁ ∧
        (∑ j : Fin (N + 1), m (Sum.inr j)) = d₂) ∧
    T = { p : ProjSpace r × ProjSpace N |
      ∀ (u : { u : Fin (r + 1) → ℂ // u ≠ 0 }) (w : { w : Fin (N + 1) → ℂ // w ≠ 0 }),
        Quotient.mk'' u = p.1 → Quotient.mk'' w = p.2 →
        ∀ H ∈ F, MvPolynomial.eval (Sum.elim u.1 w.1) H = 0 }

/-- The Zariski closure of the graph of `f : V → Y` inside `ℙʳ(ℂ) × ℙᴺ(ℂ)` (hence in `V̄ × Y`). -/
def graphZariskiClosure {r N : ℕ} {V : Set (ProjSpace r)} {Y : Set (ProjSpace N)}
    (f : RegMor V Y) : Set (ProjSpace r × ProjSpace N) :=
  ⋂₀ { T : Set (ProjSpace r × ProjSpace N) |
    IsBihomogClosed T ∧ ∀ v : V, (v.1, (f.toContinuousMap v).1) ∈ T }

/-- The codimension-`k` Segre linear section of `ℙʳ(ℂ) × ℙᴺ(ℂ)` defined by `k` bilinear forms. -/
def segreLinearSlice {r N : ℕ} (k : ℕ) (L : Fin k → Fin (r + 1) → Fin (N + 1) → ℂ) :
    Set (ProjSpace r × ProjSpace N) :=
  { p : ProjSpace r × ProjSpace N |
    ∀ (u : { u : Fin (r + 1) → ℂ // u ≠ 0 }) (w : { w : Fin (N + 1) → ℂ // w ≠ 0 }),
      Quotient.mk'' u = p.1 → Quotient.mk'' w = p.2 →
      ∀ l : Fin k, (∑ i : Fin (r + 1), ∑ j : Fin (N + 1), L l i j * u.1 i * w.1 j) = 0 }

/-- The closure of the graph of `f : V → Y` (for `k`-dimensional `V`) has Segre degree `≤ D`. -/
def HasGraphDegreeLE {r N : ℕ} (k : ℕ) {V : Set (ProjSpace r)} {Y : Set (ProjSpace N)}
    (f : RegMor V Y) (D : ℕ) : Prop :=
  ∀ L : Fin k → Fin (r + 1) → Fin (N + 1) → ℂ,
    (graphZariskiClosure f ∩ segreLinearSlice k L).Finite →
    (graphZariskiClosure f ∩ segreLinearSlice k L).ncard ≤ D

/-- The bounded-degree topology on `Mor(V, Y)`: colimit over `D : ℕ` of `{ f | deg(Γ̄_f) ≤ D }`
with the compact-open topology on `C(V^an, Y^an)`. -/
noncomputable abbrev morBoundedDegTop {r N : ℕ} (k : ℕ) (V : Set (ProjSpace r))
    (Y : Set (ProjSpace N)) : TopologicalSpace (RegMor V Y) :=
  ⨆ D : ℕ, TopologicalSpace.coinduced
    (Subtype.val : { f : RegMor V Y // HasGraphDegreeLE k f D } → RegMor V Y)
    (TopologicalSpace.induced
      (fun g : { f : RegMor V Y // HasGraphDegreeLE k f D } => g.1.toContinuousMap)
      ContinuousMap.compactOpen)

/-- `q_G : X → Y` exhibits the complex projective variety `Y` as the quotient `X/G` of a complex
projective variety `X` by a finite group `G` acting via regular automorphisms. -/
def IsProjGroupQuotient (G : Type*) [Group G] [Finite G] {M N : ℕ}
    (X : Set (ProjSpace M)) (Y : Set (ProjSpace N)) [MulAction G X]
    (q_G : RegMor X Y) : Prop :=
  IsProjVariety X ∧ IsProjVariety Y ∧
    (∀ g : G, ∃ α : RegMor X X, ∀ x : X, α.toContinuousMap x = g • x) ∧
    Function.Surjective q_G.toContinuousMap ∧
    (∀ (g : G) (x : X), q_G.toContinuousMap (g • x) = q_G.toContinuousMap x) ∧
    (∀ x₁ x₂ : X, q_G.toContinuousMap x₁ = q_G.toContinuousMap x₂ → ∃ g : G, g • x₁ = x₂) ∧
    (∀ (r : ℕ) (Z : Set (ProjSpace r)) (f : RegMor X Z),
      (∀ (g : G) (x : X), f.toContinuousMap (g • x) = f.toContinuousMap x) →
      ∃ fBar : RegMor Y Z, RegMor.IsComp fBar q_G f ∧
        ∀ fBar' : RegMor Y Z, RegMor.IsComp fBar' q_G f →
          fBar'.toContinuousMap = fBar.toContinuousMap)

/-- The set `Mor_liftable(V, X/G)` of regular morphisms `V → X/G` lifting to `Mor(V, X)`. -/
def MorLiftable {r M N : ℕ} (V : Set (ProjSpace r)) (X : Set (ProjSpace M))
    (Y : Set (ProjSpace N)) (q_G : RegMor X Y) : Type :=
  { f : RegMor V Y //
    ∃ h : RegMor V X, ∀ v : V, q_G.toContinuousMap (h.toContinuousMap v) = f.toContinuousMap v }

/-- The subspace topology on `Mor_liftable(V, X/G)` inherited from `Mor(V, X/G)`. -/
noncomputable abbrev morLiftableTop {r M N : ℕ} (k : ℕ) (V : Set (ProjSpace r))
    (X : Set (ProjSpace M)) (Y : Set (ProjSpace N)) (q_G : RegMor X Y) :
    TopologicalSpace (MorLiftable V X Y q_G) :=
  TopologicalSpace.induced Subtype.val (morBoundedDegTop k V Y)

/-- A curve `γ : ℂ → ℙʳ(ℂ)` is holomorphic at `0` if it admits a complex-differentiable lift. -/
def IsHolomorphicCurveAt {r : ℕ} (γ : ℂ → ProjSpace r) : Prop :=
  ∃ c : ℂ → Fin (r + 1) → ℂ,
    c 0 ≠ 0 ∧
    (∀ j : Fin (r + 1), DifferentiableAt ℂ (fun z => c z j) 0) ∧
    ∀ᶠ z in nhds (0 : ℂ), ∃ hne : c z ≠ 0, γ z = Quotient.mk'' ⟨c z, hne⟩

/-- `U ⊆ ℙˢ(ℂ)` is a smooth `k`-dimensional complex analytic manifold (every point has an open
neighborhood homeomorphic to the open unit polydisk in `ℂᵏ` via a holomorphic chart). -/
def IsSmoothOfDim (k : ℕ) {s : ℕ} (U : Set (ProjSpace s)) : Prop :=
  ∀ u : U, ∃ (W : Set U) (φ : { z : Fin k → ℂ // ∀ i, ‖z i‖ < 1 } ≃ₜ W),
    IsOpen W ∧ u ∈ W ∧
    (∀ δ : ℂ → { z : Fin k → ℂ // ∀ i, ‖z i‖ < 1 },
      (∀ i : Fin k, DifferentiableAt ℂ (fun t => (δ t).1 i) 0) →
      IsHolomorphicCurveAt (fun t => (φ (δ t)).1.1)) ∧
    (∀ γ : ℂ → W, IsHolomorphicCurveAt (fun t => (γ t).1.1) →
      ∀ i : Fin k, DifferentiableAt ℂ (fun t => (φ.symm (γ t)).1 i) 0)

/-- A regular morphism `π : V → U` is étale if around every `v ∈ V` it restricts to a local
biholomorphism `O ≃ₜ W` between analytic open neighborhoods of `v` and `π v`. -/
def IsEtaleMor {r s : ℕ} {V : Set (ProjSpace r)} {U : Set (ProjSpace s)}
    (π : RegMor V U) : Prop :=
  ∀ v : V, ∃ (O : Set V) (W : Set U) (ψ : O ≃ₜ W),
    IsOpen O ∧ v ∈ O ∧ IsOpen W ∧ π.toContinuousMap v ∈ W ∧
    (∀ x : O, (ψ x).1 = π.toContinuousMap x.1) ∧
    (∀ γ : ℂ → W, IsHolomorphicCurveAt (fun t => (γ t).1.1) →
      IsHolomorphicCurveAt (fun t => (ψ.symm (γ t)).1.1))

/-- A point `η ∈ ℙʳ(K)` is a geometric generic point of the quasi-projective variety `V ⊆ ℙʳ(ℂ)` if
homogeneous complex polynomials vanish at `η` precisely when they vanish on `V`. -/
def IsGenericPoint (K : Type*) [Field K] [Algebra ℂ K] {r : ℕ}
    (V : QuasiProjVar r) (η : ProjPoint r K) : Prop :=
  ∀ (d : ℕ) (P : MvPolynomial (Fin (r + 1)) ℂ), P.IsHomogeneous d →
    (projVanishes P η ↔ ∀ v ∈ V.carrier, projVanishes P v)

/-- The function field `K(U) ⊆ K` generated over `ℂ` by homogeneous coordinate ratios of `η`. -/
def funcFieldSubfield (K : Type*) [Field K] [Algebra ℂ K] {s : ℕ}
    (η : ProjPoint s K) : Subfield K :=
  Subfield.closure
    (Set.range (algebraMap ℂ K) ∪
      { a : K | ∃ (v : { v : Fin (s + 1) → K // v ≠ 0 }) (i j : Fin (s + 1)),
          Quotient.mk'' v = η ∧ v.1 j ≠ 0 ∧ a = v.1 i / v.1 j })

/-- `K` is an algebraic closure of the function field `K(U)` embedded via the generic point `η`. -/
def IsAlgClosureOfFuncField (K : Type*) [Field K] [Algebra ℂ K] [IsAlgClosed K] {s : ℕ}
    (U : QuasiProjVar s) (η : ProjPoint s K) : Prop :=
  IsGenericPoint K U η ∧
    ∀ x : K, ∃ p : Polynomial (funcFieldSubfield K η), p ≠ 0 ∧
      Polynomial.eval₂ (funcFieldSubfield K η).subtype x p = 0

/-- A regular morphism `f : V → Y` maps a generic `K`-point `η_V` to `η_Y ∈ ℙᴺ(K)`. -/
def MapsGenPtTo (K : Type*) [Field K] [Algebra ℂ K] {r N : ℕ}
    {V : Set (ProjSpace r)} {Y : Set (ProjSpace N)}
    (f : RegMor V Y) (η_V : ProjPoint r K) (η_Y : ProjPoint N K) : Prop :=
  ∀ (d e : ℕ) (Q : MvPolynomial (Fin (r + 1)) ℂ)
    (P : Fin (N + 1) → MvPolynomial (Fin (r + 1)) ℂ),
    IsLocalHomogRep f.toContinuousMap d e Q P →
    ¬ projVanishes Q η_V →
    ∀ u : { u : Fin (r + 1) → K // u ≠ 0 }, Quotient.mk'' u = η_V →
      ∃ hne : (fun j => evalAlg u.1 (P j)) ≠ 0,
        η_Y = Quotient.mk'' ⟨fun j => evalAlg u.1 (P j), hne⟩

/-- A connected étale open neighborhood `(V, π, η_V)` of `(U, η)` with `V` a connected complex
quasi-projective variety and `π : V → U` an étale morphism sending `η_V` to `η`. -/
structure EtaleNbhd {s : ℕ} (U : QuasiProjVar s) (K : Type*) [Field K] [Algebra ℂ K]
    (η : ProjPoint s K) where
  amb : ℕ
  var : QuasiProjVar amb
  proj : RegMor var.carrier U.carrier
  isEtale : IsEtaleMor proj
  genPt : ProjPoint amb K
  isGen : IsGenericPoint K var genPt
  mapsGen : MapsGenPtTo K proj genPt η

/-- A morphism `E₂ → E₁` of pointed connected étale opens of `(U, η)`. -/
structure EtaleHom {s : ℕ} {U : QuasiProjVar s} {K : Type*} [Field K] [Algebra ℂ K]
    {η : ProjPoint s K} (E₂ E₁ : EtaleNbhd U K η) where
  hom : RegMor E₂.var.carrier E₁.var.carrier
  over : RegMor.IsComp E₁.proj hom E₂.proj
  mapsGen : MapsGenPtTo K hom E₂.genPt E₁.genPt

/-- Filtered-colimit identification on `Σ E, Mor(E, Y)` along restriction to common étale opens. -/
def colimMorRel {s N : ℕ} (U : QuasiProjVar s) (K : Type*) [Field K] [Algebra ℂ K]
    (η : ProjPoint s K) (Y : Set (ProjSpace N))
    (a b : Σ E : EtaleNbhd U K η, RegMor E.var.carrier Y) : Prop :=
  ∃ (E₃ : EtaleNbhd U K η) (ρ₁ : EtaleHom E₃ a.1) (ρ₂ : EtaleHom E₃ b.1),
    ∀ v : E₃.var.carrier,
      a.2.toContinuousMap (ρ₁.hom.toContinuousMap v) =
        b.2.toContinuousMap (ρ₂.hom.toContinuousMap v)

/-- The space `Mor(K(U)̄, Y) = colim_E Mor(E, Y)` of morphisms over connected étale opens of `U`. -/
def ColimMor {s N : ℕ} (U : QuasiProjVar s) (K : Type*) [Field K] [Algebra ℂ K]
    (η : ProjPoint s K) (Y : Set (ProjSpace N)) : Type _ :=
  Quot (colimMorRel U K η Y)

/-- The filtered colimit topology on `Mor(K(U)̄, Y)` induced by the spaces `Mor(E, Y)`. -/
noncomputable abbrev colimMorTop (k : ℕ) {s N : ℕ} (U : QuasiProjVar s) (K : Type*) [Field K]
    [Algebra ℂ K] (η : ProjPoint s K) (Y : Set (ProjSpace N)) :
    TopologicalSpace (ColimMor U K η Y) :=
  ⨆ E : EtaleNbhd U K η, TopologicalSpace.coinduced
    (fun f : RegMor E.var.carrier Y => Quot.mk (colimMorRel U K η Y) ⟨E, f⟩)
    (morBoundedDegTop k E.var.carrier Y)

/-- Filtered-colimit identification on `Σ E, Mor_liftable(E, X/G)` along common étale opens. -/
def colimLiftRel {s M N : ℕ} (U : QuasiProjVar s) (K : Type*) [Field K] [Algebra ℂ K]
    (η : ProjPoint s K) (X : Set (ProjSpace M)) (Y : Set (ProjSpace N)) (q_G : RegMor X Y)
    (a b : Σ E : EtaleNbhd U K η, MorLiftable E.var.carrier X Y q_G) : Prop :=
  ∃ (E₃ : EtaleNbhd U K η) (ρ₁ : EtaleHom E₃ a.1) (ρ₂ : EtaleHom E₃ b.1),
    ∀ v : E₃.var.carrier,
      a.2.1.toContinuousMap (ρ₁.hom.toContinuousMap v) =
        b.2.1.toContinuousMap (ρ₂.hom.toContinuousMap v)

/-- The space `Mor_liftable(K(U)̄, X/G) = colim_E Mor_liftable(E, X/G)`. -/
def ColimMorLiftable {s M N : ℕ} (U : QuasiProjVar s) (K : Type*) [Field K] [Algebra ℂ K]
    (η : ProjPoint s K) (X : Set (ProjSpace M)) (Y : Set (ProjSpace N)) (q_G : RegMor X Y) :
    Type _ :=
  Quot (colimLiftRel U K η X Y q_G)

/-- The filtered colimit topology on `Mor_liftable(K(U)̄, X/G)`. -/
noncomputable abbrev colimLiftTop (k : ℕ) {s M N : ℕ} (U : QuasiProjVar s) (K : Type*) [Field K]
    [Algebra ℂ K] (η : ProjPoint s K) (X : Set (ProjSpace M)) (Y : Set (ProjSpace N))
    (q_G : RegMor X Y) : TopologicalSpace (ColimMorLiftable U K η X Y q_G) :=
  ⨆ E : EtaleNbhd U K η, TopologicalSpace.coinduced
    (fun f : MorLiftable E.var.carrier X Y q_G =>
      Quot.mk (colimLiftRel U K η X Y q_G) ⟨E, f⟩)
    (morLiftableTop k E.var.carrier X Y q_G)

/-- The canonical map `i : Mor_liftable(K(U)̄, X/G) → Mor(K(U)̄, X/G)`. -/
def colimNaturalMap {s M N : ℕ} (U : QuasiProjVar s) (K : Type*) [Field K] [Algebra ℂ K]
    (η : ProjPoint s K) (X : Set (ProjSpace M)) (Y : Set (ProjSpace N)) (q_G : RegMor X Y) :
    ColimMorLiftable U K η X Y q_G → ColimMor U K η Y :=
  Quot.lift
    (fun a => Quot.mk (colimMorRel U K η Y) ⟨a.1, a.2.1⟩)
    (fun _ _ ⟨E₃, ρ₁, ρ₂, h⟩ => Quot.sound ⟨E₃, ρ₁, ρ₂, h⟩)

theorem main :
    ∀ (k s : ℕ) (U : QuasiProjVar s),
      0 < k →
      IsSmoothOfDim k U.carrier →
      ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K] (η : ProjPoint s K),
      IsAlgClosureOfFuncField K U η →
      ∀ (M N : ℕ) (X : Set (ProjSpace M)) (Y : Set (ProjSpace N))
        (G : Type) [Group G] [Finite G] [MulAction G X] (q_G : RegMor X Y),
      IsProjGroupQuotient G X Y q_G →
      @IsHomeomorph _ _
        (colimLiftTop k U K η X Y q_G)
        (colimMorTop k U K η Y)
        (colimNaturalMap U K η X Y q_G) := by
  sorry

end OMA.S_mo_429238
