import Mathlib

/-!
# Motivic sheaves in the smooth category are constant

Source: https://mathoverflow.net/questions/251719
Credit: @Kay0k1

The post asks whether there is an analogue of motives for other geometric categories, for instance smooth manifolds, or
whether the notion only makes sense for algebraic varieties.

One construction of motives starts from sheaves on the category of smooth varieties which are invariant under homotopies
parametrized by the affine line.  The same definition makes sense for smooth manifolds, with the real line
in place of the affine line and open covers as topology.  The theorem determines the result for sheaves of sets.

(1) If `F` is a homotopy invariant sheaf on smooth manifolds, then a section over `M` is the same as a locally constant
    function from `M` to the value `F(pt)` at the point.  So `F` is known from the set `F(pt)`.
(2) Every set is the value at the point of such a sheaf.
(3) A map between two such sheaves is bijective for all manifolds if it is bijective for the point.
(4) In algebraic geometry this fails.  The units of an integral domain do not change under passage to the polynomial ring,
    so the units are invariant for the affine line.  But the units of the Laurent polynomials, the coordinate ring of the
    punctured line, are not all constant.

Conventions: manifolds are finite dimensional, without boundary, Hausdorff, second countable and of class `C^∞`; the
empty manifold is allowed.  Part (4) is stated for rings.
-/

namespace OMA.S_mo_251719

open scoped Manifold ContDiff
open TopologicalSpace

/-- Smooth manifolds. -/
structure Mfd : Type 1 where
  dim : ℕ
  carrier : Type
  top : TopologicalSpace carrier
  charted : ChartedSpace (EuclideanSpace ℝ (Fin dim)) carrier
  smooth : IsManifold (𝓡 dim) ∞ carrier
  t2 : T2Space carrier
  sc : SecondCountableTopology carrier

instance (M : Mfd) : TopologicalSpace M.carrier := M.top
instance (M : Mfd) : ChartedSpace (EuclideanSpace ℝ (Fin M.dim)) M.carrier := M.charted
instance (M : Mfd) : IsManifold (𝓡 M.dim) ∞ M.carrier := M.smooth
instance (M : Mfd) : T2Space M.carrier := M.t2
instance (M : Mfd) : SecondCountableTopology M.carrier := M.sc

/-- Smooth maps. -/
def SMap (M N : Mfd) : Type := {f : M.carrier → N.carrier // ContMDiff (𝓡 M.dim) (𝓡 N.dim) ∞ f}

/-- The identity. -/
def SMap.id (M : Mfd) : SMap M M := ⟨fun x => x, contMDiff_id⟩

/-- Composition. -/
def SMap.comp {M N P : Mfd} (g : SMap N P) (f : SMap M N) : SMap M P := ⟨fun x => g.1 (f.1 x), g.2.comp f.2⟩

/-- An open subset as a manifold. -/
noncomputable def Mfd.sub (M : Mfd) (U : Opens M.carrier) : Mfd :=
  ⟨M.dim, U, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The inclusion of an open subset. -/
def incl (M : Mfd) (U : Opens M.carrier) : SMap (M.sub U) M := 
  ⟨Subtype.val, (contMDiff_subtype_val : ContMDiff (𝓡 M.dim) (𝓡 M.dim) ∞ (Subtype.val : U → M.carrier))⟩

/-- The inclusion of an open subset in a larger one. -/
def incl₂ (M : Mfd) {U W : Opens M.carrier} (h : U ≤ W) : SMap (M.sub U) (M.sub W) :=
  ⟨Opens.inclusion h, (contMDiff_inclusion h : ContMDiff (𝓡 M.dim) (𝓡 M.dim) ∞ (Opens.inclusion h : U → W))⟩

/-- The point. -/
noncomputable def pt : Mfd :=
  ⟨0, EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The point `x` of `M` as a map from `pt`. -/
def point (M : Mfd) (x : M.carrier) : SMap pt M := ⟨fun _ => x, contMDiff_const⟩

/-- A presheaf of sets on the category of smooth manifolds. -/
structure Presheaf : Type 1 where
  obj : Mfd → Type
  map : {M N : Mfd} → SMap M N → obj N → obj M
  map_id : ∀ (M : Mfd) (s : obj M), map (SMap.id M) s = s
  map_comp : ∀ {M N P : Mfd} (g : SMap N P) (f : SMap M N) (s : obj P), map (g.comp f) s = map f (map g s)

/-- The sheaf condition for open covers. -/
def IsSheaf (F : Presheaf) : Prop :=
  ∀ (M : Mfd) (ι : Type) (U : ι → Opens M.carrier), (⨆ i, U i) = ⊤ → ∀ s : ∀ i, F.obj (M.sub (U i)),
    (∀ i j, F.map (incl₂ M (inf_le_left : U i ⊓ U j ≤ U i)) (s i) =
      F.map (incl₂ M (inf_le_right : U i ⊓ U j ≤ U j)) (s j)) →
        ∃! x : F.obj M, ∀ i, F.map (incl M (U i)) x = s i

/-- Maps which are joined by a smooth homotopy, parametrized by the real line, induce the same map. -/
def HomotopyInvariant (F : Presheaf) : Prop :=
  ∀ (M N : Mfd) (f g : SMap M N) (H : M.carrier × ℝ → N.carrier),
    ContMDiff ((𝓡 M.dim).prod 𝓘(ℝ, ℝ)) (𝓡 N.dim) ∞ H → (∀ x, H (x, 0) = f.1 x) → (∀ x, H (x, 1) = g.1 x) →
      ∀ s, F.map f s = F.map g s

/-- The value of a section at a point. -/
noncomputable def value (F : Presheaf) {M : Mfd} (s : F.obj M) (x : M.carrier) : F.obj pt := F.map (point M x) s

theorem main :
    -- (1)
    (∀ F : Presheaf, IsSheaf F → HomotopyInvariant F → ∀ M : Mfd,
      (∀ s : F.obj M, IsLocallyConstant (value F s)) ∧
        ∀ c : M.carrier → F.obj pt, IsLocallyConstant c → ∃! s : F.obj M, value F s = c) ∧
    -- (2)
    (∀ A : Type, ∃ F : Presheaf, IsSheaf F ∧ HomotopyInvariant F ∧ Nonempty (F.obj pt ≃ A)) ∧
    -- (3)
    (∀ F G : Presheaf, IsSheaf F → HomotopyInvariant F → IsSheaf G → HomotopyInvariant G →
      ∀ η : ∀ M, F.obj M → G.obj M,
        (∀ (M N : Mfd) (f : SMap M N) (s : F.obj N), η M (F.map f s) = G.map f (η N s)) →
          Function.Bijective (η pt) → ∀ M, Function.Bijective (η M)) ∧
    -- (4)
    ((∀ (R : Type) [CommRing R] [IsDomain R],
        Function.Bijective (Units.map (Polynomial.C : R →+* Polynomial R).toMonoidHom)) ∧
      ∀ (k : Type) [Field k], ∃ u : (LaurentPolynomial k)ˣ, ∀ a : k, (u : LaurentPolynomial k) ≠ LaurentPolynomial.C a) := by
  sorry

end OMA.S_mo_251719
