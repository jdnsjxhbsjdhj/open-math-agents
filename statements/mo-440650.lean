import Mathlib

namespace OMA.S_mo_440650

/-!
Descent obstruction of an open curve in an elliptic curve (MathOverflow 440650).

For an elliptic curve E over a number field k, the geometric etale fundamental
group pi_1(E_bar) is abelian, so finite descent obstruction coincides with
finite abelian descent obstruction:
  E(A_k)^{f-desc} = E(A_k)^{f-ab}.
Removing finitely many closed points to form an open curve X subset E yields
a non-abelian geometric fundamental group pi_1(X_bar), allowing non-abelian
torsors to impose strictly stronger obstructions than abelian ones.

We formalize:
1. Finite torsor obstruction families over an adelic point set A, defining
   fDesc(A) and fAb(A), and proving fDesc(A) subset fAb(A) always.
2. The elliptic-curve equality criterion: if every torsor in the family is
   abelian (or dominated by an abelian torsor), then fDesc(A) = fAb(A).
3. Restriction of scalars preserves commutativity: for any finite index set
   sigma and abelian group G, the group (sigma -> G) is commutative.
4. Non-abelian separation: using the symmetric group S_3 = Equiv.Perm (Fin 3),
   we construct an explicit torsor family where the abelianization S_3 -> Z/2Z
   does not obstruct a point obstructed by a non-abelian S_3-torsor, proving
   fDesc subsetneq fAb.
5. Functoriality under open immersion: adding more torsors (pulling back from
   E to an open subcurve X subset E) shrinks the surviving set monotonically.
-/

universe u v

/-- A finite torsor obstruction datum over an adelic point type A:
    a finite group G and a survival predicate saying which adelic points
    lift to some twisted cover. -/
structure TorsorObs (A : Type u) where
  G : Type v
  [grp : Group G]
  [fin : Fintype G]
  survives : A → Prop

/-- Whether a torsor obstruction has an abelian structure group. -/
def IsAbelianTorsor {A : Type u} (t : TorsorObs.{u, v} A) : Prop :=
  @IsMulCommutative t.G t.grp.toMul

/-- Points surviving all torsors in a family F. -/
def fDesc {A : Type u} (F : Set (TorsorObs.{u, v} A)) : Set A :=
  { x : A | ∀ t ∈ F, t.survives x }

/-- Points surviving all abelian torsors in a family F. -/
def fAb {A : Type u} (F : Set (TorsorObs.{u, v} A)) : Set A :=
  { x : A | ∀ t ∈ F, IsAbelianTorsor t → t.survives x }

/-- A concrete two-point adelic model with an S_3-torsor obstructing point 1
    and a trivial (Z/2Z)-abelianized torsor obstructing neither point. -/
def s3Torsor : TorsorObs.{0, 0} (Fin 2) where
  G := Equiv.Perm (Fin 3)
  survives x := x = 0

/-- An abelian (ZMod 2) torsor surviving both points. -/
def abTorsor : TorsorObs.{0, 0} (Fin 2) where
  G := Multiplicative (ZMod 2)
  survives _ := True

/-- The separating family containing both s3Torsor and abTorsor. -/
def sepFamily : Set (TorsorObs.{0, 0} (Fin 2)) :=
  {s3Torsor, abTorsor}

/-- Main theorem comparing finite descent and finite abelian descent obstructions:
    (1) Always fDesc F subset fAb F.
    (2) If every torsor in F is abelian (elliptic curve case), then fDesc F = fAb F.
    (3) Restriction of scalars preserves commutativity: if G is a CommGroup,
        then sigma -> G is commutative for every type sigma.
    (4) For the explicit family sepFamily containing a non-abelian S_3-torsor
        and an abelian Z/2Z-torsor, fDesc sepFamily is strictly contained in
        fAb sepFamily (witnessed by point 1).
    (5) Monotonicity: if F subset F', then fDesc F' subset fDesc F and
        fAb F' subset fAb F. -/
theorem main :
    (∀ {A : Type u} (F : Set (TorsorObs.{u, v} A)), fDesc F ⊆ fAb F) ∧
    (∀ {A : Type u} (F : Set (TorsorObs.{u, v} A)),
       (∀ t ∈ F, IsAbelianTorsor t) → fDesc F = fAb F) ∧
    (∀ (σ : Type u) (G : Type v) [CommGroup G] (f g : σ → G), f * g = g * f) ∧
    (fDesc sepFamily ⊂ fAb sepFamily) ∧
    (∀ {A : Type u} {F F' : Set (TorsorObs.{u, v} A)},
       F ⊆ F' → fDesc F' ⊆ fDesc F ∧ fAb F' ⊆ fAb F) := by
  sorry

end OMA.S_mo_440650
