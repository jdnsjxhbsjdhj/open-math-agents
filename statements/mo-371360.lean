import Mathlib

/-!
# The map from the structure set to normal invariants needs no bundle data

Source: https://mathoverflow.net/questions/371360

An element of the structure set of `M` is a homotopy equivalence `f : N → M`, up to h-cobordism over
`M × I`; no bundle data is involved. A normal invariant of `M` is a map `f : N → M` together with a
bundle `ξ` over `M` and an isomorphism `b : f^* ξ ≅ ν_N` with the normal bundle of `N`, up to
normal cobordism. The question is how the first can be mapped to the second.

`main` shows that the bundle data is determined by `f`. For a homotopy equivalence `f`:
* a pair `(ξ, b)` exists (pull `ν_N` back along a homotopy inverse);
* it is unique: for two pairs there is an isomorphism `φ : ξ ≅ ξ'` with `b' ∘ f^* φ` homotopic to `b`;
* any choice of `(ξ, b)` gives the same normal invariant, and h-cobordant homotopy equivalences give
  the same normal invariant, so there is a well defined map from the structure set.

Conventions. A real vector bundle over a compact Hausdorff space is given by a continuous family of
idempotent matrices, its fibers being the images (every bundle over such a space is of this form). The
argument only uses the homotopy theory of the manifolds and their normal bundles. So a manifold enters
as a compact Hausdorff space with a bundle `ν`, and the theorem is proved for every class `𝒞` of
cobordisms containing the cylinders, for example the compact smooth cobordisms with their normal
bundles.
-/

namespace OMA.S_mo_371360

open ContinuousMap unitInterval

/-- A real vector bundle over `X`, as the image of a continuous family of idempotent matrices. -/
structure Bdl (X : Type) [TopologicalSpace X] where
  n : ℕ
  e : X → Matrix (Fin n) (Fin n) ℝ
  cont : Continuous e
  idem : ∀ x, e x * e x = e x

section Bundles

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pullback of a bundle. -/
def Bdl.pull (ξ : Bdl Y) (f : C(X, Y)) : Bdl X :=
  ⟨ξ.n, fun x => ξ.e (f x), ξ.cont.comp f.continuous, fun x => ξ.idem (f x)⟩

/-- An isomorphism of bundles: `u` is the map and `v` its inverse, both extended by zero to the
complementary bundles. -/
structure BIso (ξ η : Bdl X) where
  u : X → Matrix (Fin η.n) (Fin ξ.n) ℝ
  v : X → Matrix (Fin ξ.n) (Fin η.n) ℝ
  cu : Continuous u
  cv : Continuous v
  vu : ∀ x, v x * u x = ξ.e x
  uv : ∀ x, u x * v x = η.e x
  ue : ∀ x, u x * ξ.e x = u x
  ve : ∀ x, v x * η.e x = v x

/-- The composition of `a : ξ ≅ η` and `b : η ≅ ζ`. -/
def BIso.trans {ξ η ζ : Bdl X} (a : BIso ξ η) (b : BIso η ζ) : BIso ξ ζ where
  u x := b.u x * a.u x
  v x := a.v x * b.v x
  cu := b.cu.matrix_mul a.cu
  cv := a.cv.matrix_mul b.cv
  vu x := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (b.v x), b.vu, ← a.uv, Matrix.mul_assoc, a.vu, a.ue, a.vu]
  uv x := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (a.u x), a.uv, ← b.vu, Matrix.mul_assoc, b.uv, b.ve, b.uv]
  ue x := by rw [Matrix.mul_assoc, a.ue]
  ve x := by rw [Matrix.mul_assoc, b.ve]

/-- Pullback of an isomorphism. -/
def BIso.pull {ξ η : Bdl Y} (a : BIso ξ η) (f : C(X, Y)) : BIso (ξ.pull f) (η.pull f) where
  u x := a.u (f x)
  v x := a.v (f x)
  cu := a.cu.comp f.continuous
  cv := a.cv.comp f.continuous
  vu x := a.vu (f x)
  uv x := a.uv (f x)
  ue x := a.ue (f x)
  ve x := a.ve (f x)

/-- Pullbacks of a bundle along equal maps are identified by the identity. -/
def BIso.ofEq (ξ : Bdl Y) (f g : C(X, Y)) (h : ∀ x, f x = g x) : BIso (ξ.pull f) (ξ.pull g) where
  u x := ξ.e (f x)
  v x := ξ.e (f x)
  cu := ξ.cont.comp f.continuous
  cv := ξ.cont.comp f.continuous
  vu x := ξ.idem (f x)
  uv x := (ξ.idem (f x)).trans (congrArg ξ.e (h x))
  ue x := ξ.idem (f x)
  ve x := (congrArg (fun y => ξ.e (f x) * ξ.e y) (h x).symm).trans (ξ.idem (f x))

/-- Two isomorphisms are homotopic through isomorphisms. -/
def BIso.Homotopic {ξ η : Bdl X} (a b : BIso ξ η) : Prop :=
  ∃ h : I → BIso ξ η, Continuous (fun q : I × X => (h q.1).u q.2) ∧
    Continuous (fun q : I × X => (h q.1).v q.2) ∧ h 0 = a ∧ h 1 = b

end Bundles

/-- A compact Hausdorff space with a bundle; for example a compact manifold with its normal bundle. -/
structure Mfd where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [t2 : T2Space X]
  ν : Bdl X

instance (N : Mfd) : TopologicalSpace N.X := N.top

instance (N : Mfd) : CompactSpace N.X := N.compact

instance (N : Mfd) : T2Space N.X := N.t2

/-- A cobordism `W` between `N` and `N'`, whose bundle restricts to those of the two ends. -/
structure Cob (N N' : Mfd) where
  W : Mfd
  i : C(N.X, W.X)
  i' : C(N'.X, W.X)
  res : BIso (W.ν.pull i) N.ν
  res' : BIso (W.ν.pull i') N'.ν

/-- The cylinder `N × I`. -/
def cylinder (N : Mfd) : Cob N N where
  W := { X := N.X × I, ν := N.ν.pull ContinuousMap.fst }
  i := (ContinuousMap.id N.X).prodMk (ContinuousMap.const N.X 0)
  i' := (ContinuousMap.id N.X).prodMk (ContinuousMap.const N.X 1)
  res := BIso.ofEq N.ν _ (ContinuousMap.id N.X) fun _ => rfl
  res' := BIso.ofEq N.ν _ (ContinuousMap.id N.X) fun _ => rfl

/-- `f` is a homotopy equivalence. -/
def IsHEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Prop :=
  ∃ e : X ≃ₕ Y, e.toFun = f

section Surgery

variable (𝒞 : ∀ N N' : Mfd, Cob N N' → Prop) (M : Type) [TopologicalSpace M]

/-- The inclusion of `M × {t}` in `M × I`. -/
def level (t : I) : C(M, M × I) := (ContinuousMap.id M).prodMk (ContinuousMap.const M t)

/-- A homotopy equivalence `f : N → M`, representing an element of the structure set. -/
structure Str where
  N : Mfd
  f : C(N.X, M)
  equiv : IsHEquiv f

/-- An h-cobordism in the class `𝒞`, with a map to `M × I` extending the two homotopy equivalences. -/
def HCob (s s' : Str M) : Prop :=
  ∃ c : Cob s.N s'.N, 𝒞 _ _ c ∧ IsHEquiv c.i ∧ IsHEquiv c.i' ∧
    ∃ F : C(c.W.X, M × I), (∀ x, F (c.i x) = level M 0 (s.f x)) ∧
      ∀ x, F (c.i' x) = level M 1 (s'.f x)

/-- A normal map: `f : N → M` with a bundle `ξ` over `M` and an isomorphism `b : f^* ξ ≅ ν_N`. -/
structure NMap where
  N : Mfd
  f : C(N.X, M)
  ξ : Bdl M
  b : BIso (ξ.pull f) N.ν

/-- A normal cobordism in the class `𝒞`: a cobordism `W` with a map `F` to `M × I`, a bundle `Ξ` over
`M × I` and an isomorphism `B : F^* Ξ ≅ ν_W`, restricting to the given normal maps on both ends. -/
def NCob (m m' : NMap M) : Prop :=
  ∃ c : Cob m.N m'.N, 𝒞 _ _ c ∧
    ∃ (F : C(c.W.X, M × I)) (hF : ∀ x, F (c.i x) = level M 0 (m.f x))
      (hF' : ∀ x, F (c.i' x) = level M 1 (m'.f x))
      (Ξ : Bdl (M × I)) (B : BIso (Ξ.pull F) c.W.ν)
      (φ : BIso (Ξ.pull (level M 0)) m.ξ) (φ' : BIso (Ξ.pull (level M 1)) m'.ξ),
      BIso.Homotopic ((B.pull c.i).trans c.res)
        (((BIso.ofEq Ξ (F.comp c.i) ((level M 0).comp m.f) hF).trans (φ.pull m.f)).trans m.b) ∧
      BIso.Homotopic ((B.pull c.i').trans c.res')
        (((BIso.ofEq Ξ (F.comp c.i') ((level M 1).comp m'.f) hF').trans (φ'.pull m'.f)).trans m'.b)

end Surgery

theorem main :
    (∀ (N M : Type) [TopologicalSpace N] [CompactSpace N] [T2Space N] [TopologicalSpace M]
      [CompactSpace M] [T2Space M] (f : C(N, M)) (ν : Bdl N), IsHEquiv f →
      (∃ ξ : Bdl M, Nonempty (BIso (ξ.pull f) ν)) ∧
      ∀ (ξ ξ' : Bdl M) (b : BIso (ξ.pull f) ν) (b' : BIso (ξ'.pull f) ν),
        ∃ φ : BIso ξ ξ', BIso.Homotopic ((φ.pull f).trans b') b) ∧
    (∀ (𝒞 : ∀ N N' : Mfd, Cob N N' → Prop), (∀ N, 𝒞 N N (cylinder N)) →
      ∀ (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M],
        ∃! T : Quot (HCob 𝒞 M) → Quot (NCob 𝒞 M),
          ∀ (s : Str M) (ξ : Bdl M) (b : BIso (ξ.pull s.f) s.N.ν),
            T (Quot.mk _ s) = Quot.mk _ ⟨s.N, s.f, ξ, b⟩) := by
  sorry

end OMA.S_mo_371360
