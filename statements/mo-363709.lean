import Mathlib

/-!
# A structure sheaf of analytic functions on the real analytification

Source: https://mathoverflow.net/questions/363709

Let K be a real closed field with a compatible non-archimedean absolute value and A a K-algebra. The real analytification of
Jell, Scheiderer and Yu is the space of signed seminorms on A extending the signed absolute value of K, and the question asks
for a structure sheaf on it, or on the real analytification of a constructible set, combining Berkovich's analytic functions
with the order structure of the real spectrum.

Berkovich's definition is carried over: the value field H(x) at a point x is the completion of the residue field of A at x,
and an analytic function on W is a family of values in H(x), x in W, which locally on W is a uniform limit of fractions f/g
with f, g in A and g without zeros. Here W is any subset of the real analytification with the subspace topology.

`main` states: the value fields exist; for any choice of them the analytic functions on W form a ring containing the image of
A; they can be restricted, and glued in a unique way; a function which does not vanish at a point is invertible near this
point, so the stalks are local rings; each value field carries a field ordering, given by its positive elements `Pos`; and
the set where an analytic function is positive is open in W.
-/

namespace OMA.S_mo_363709

/-- A signed seminorm on the `K`-algebra `A` extending the signed absolute value `vK` of `K`: a multiplicative map `A → ℝ`,
whose absolute value is an ultrametric seminorm and whose sign is an ordering compatible with it. -/
structure RealAn (K A : Type) [Field K] [CommRing A] [Algebra K A] (vK : K → ℝ) where
  toFun : A → ℝ
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_mul : ∀ f g, toFun (f * g) = toFun f * toFun g
  min_le_add : ∀ f g, min (toFun f) (toFun g) ≤ toFun (f + g)
  add_le_max : ∀ f g, toFun (f + g) ≤ max (toFun f) (toFun g)
  extend : ∀ c : K, toFun (algebraMap K A c) = vK c

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {vK : K → ℝ}

/-- The coarsest topology for which all evaluations `x ↦ x(f)` are continuous. -/
instance : TopologicalSpace (RealAn K A vK) :=
  TopologicalSpace.induced (fun x => x.toFun) inferInstance

/-- The value fields `H(x)`: complete normed fields with a homomorphism from `A` which induces the seminorm `|x(f)|` and for
which the fractions `f/g` are dense, i.e. completions of the residue fields of `A` at the supports of the points `x`. -/
structure ValueFields (K A : Type) [Field K] [CommRing A] [Algebra K A] (vK : K → ℝ) where
  H : RealAn K A vK → Type
  [inst : ∀ x, NormedField (H x)]
  complete : ∀ x, CompleteSpace (H x)
  ι : ∀ x, A →+* H x
  norm_ι : ∀ x f, ‖ι x f‖ = |x.toFun f|
  dense : ∀ x, DenseRange fun p : A × A => ι x p.1 / ι x p.2

instance (D : ValueFields K A vK) (x : RealAn K A vK) : NormedField (D.H x) := D.inst x

/-- The family of values `s` on `W` is an analytic function: each point of `W` has an open neighbourhood `V` such that `s` is
on `W ∩ V` a uniform limit of fractions `f/g` with `g` nowhere zero on `W ∩ V`. -/
def IsAnalytic (D : ValueFields K A vK) (W : Set (RealAn K A vK)) (s : ∀ y : W, D.H y.1) : Prop :=
  ∀ x : W, ∃ V : Set (RealAn K A vK), IsOpen V ∧ x.1 ∈ V ∧ ∀ ε : ℝ, 0 < ε → ∃ f g : A, ∀ y : W, y.1 ∈ V →
    y.1.toFun g ≠ 0 ∧ ‖s y - D.ι y.1 f / D.ι y.1 g‖ < ε

/-- The positive elements of `H(x)`: those which are closer than their absolute value to a fraction `f/g` with `f` and `g`
positive at `x`. -/
def Pos (D : ValueFields K A vK) (x : RealAn K A vK) (h : D.H x) : Prop :=
  ∃ f g : A, 0 < x.toFun f ∧ 0 < x.toFun g ∧ ‖h - D.ι x f / D.ι x g‖ < ‖h‖

theorem main : ∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] (vK : K → ℝ),
    Nonempty (ValueFields K A vK) ∧ ∀ D : ValueFields K A vK,
    -- analytic functions form a ring containing the image of `A`
    (∀ W : Set (RealAn K A vK), (∃ O : Subring (∀ y : W, D.H y.1), ∀ s, s ∈ O ↔ IsAnalytic D W s) ∧
      ∀ f : A, IsAnalytic D W fun y => D.ι y.1 f) ∧
    -- restriction
    (∀ (W W' : Set (RealAn K A vK)) (hW : W' ⊆ W) (s : ∀ y : W, D.H y.1), IsAnalytic D W s →
      IsAnalytic D W' fun y => s ⟨y.1, hW y.2⟩) ∧
    -- unique gluing
    (∀ (W : Set (RealAn K A vK)) (J : Type) (V : J → Set (RealAn K A vK)), (∀ j, IsOpen (V j)) → W ⊆ ⋃ j, V j →
      ∀ s : ∀ j, ∀ y : (W ∩ V j : Set (RealAn K A vK)), D.H y.1, (∀ j, IsAnalytic D (W ∩ V j) (s j)) →
      (∀ j k y (hj : y ∈ W ∩ V j) (hk : y ∈ W ∩ V k), s j ⟨y, hj⟩ = s k ⟨y, hk⟩) →
      ∃! t : ∀ y : W, D.H y.1, IsAnalytic D W t ∧ ∀ j y (h : y ∈ W ∩ V j), t ⟨y, h.1⟩ = s j ⟨y, h⟩) ∧
    -- a function not vanishing at a point is invertible near this point
    (∀ (W : Set (RealAn K A vK)) (s : ∀ y : W, D.H y.1), IsAnalytic D W s → ∀ x : W, s x ≠ 0 →
      ∃ V : Set (RealAn K A vK), IsOpen V ∧ x.1 ∈ V ∧ ∃ t : ∀ y : (W ∩ V : Set (RealAn K A vK)), D.H y.1,
        IsAnalytic D (W ∩ V) t ∧ ∀ y (h : y ∈ W ∩ V), s ⟨y, h.1⟩ * t ⟨y, h⟩ = 1) ∧
    -- `Pos` is the positive cone of a field ordering, which induces the ordering of `x`
    (∀ x : RealAn K A vK, (∀ h : D.H x, h ≠ 0 → (Pos D x h ∨ Pos D x (-h))) ∧ (∀ h, ¬ (Pos D x h ∧ Pos D x (-h))) ∧
      (∀ a b, Pos D x a → Pos D x b → Pos D x (a + b) ∧ Pos D x (a * b)) ∧
      ∀ f : A, Pos D x (D.ι x f) ↔ 0 < x.toFun f) ∧
    -- the locus where an analytic function is positive is open
    (∀ (W : Set (RealAn K A vK)) (s : ∀ y : W, D.H y.1), IsAnalytic D W s →
      ∃ V : Set (RealAn K A vK), IsOpen V ∧ ∀ y : W, Pos D y.1 (s y) ↔ y.1 ∈ V) := by
  sorry

end OMA.S_mo_363709
