import Mathlib

/-!
# Is the moduli space of smooth plane quartics affine?

Source: https://mathoverflow.net/questions/117087

The post asks for an elementary proof that the moduli space of non-hyperelliptic curves of genus three is affine, without
a compactification. One such argument uses a level structure. In characteristic different from two, a smooth plane quartic
with a full level two structure is the same as seven ordered points of the projective plane in general position, up to
projective transformations: the quartic is the branch curve of the double cover of the plane by the blow-up of the seven
points. So the moduli space is the quotient of the space `Moduli k` of such points by a finite group, the symplectic group
of degree six over the field with two elements. This classical correspondence is not formalized here.

`main` contains the rest of the argument over an algebraically closed field `k` of any characteristic. The space `Moduli k`
is the set of points of an affine variety with the explicit coordinate ring `CoordRing k`, which is obtained from a
polynomial ring in six variables by inverting one polynomial `disc`. The quotient of `Moduli k` by any finite group which
acts by regular maps is again the set of points of an affine variety, given by the ring of invariants. As an example, the
action of the symmetric group on the seven points is regular.
-/

namespace OMA.S_mo_117087

open scoped LinearAlgebra.Projectivization

/-- The monomials of degree two in three variables. -/
def quad {B : Type} [CommRing B] (w : Fin 3 → B) : Fin 6 → B :=
  ![w 0 ^ 2, w 1 ^ 2, w 2 ^ 2, w 1 * w 2, w 0 * w 2, w 0 * w 1]

section

variable (k : Type) [Field k]

/-- Seven points of the projective plane are in general position if no three of them lie on a line and no six of them lie on
a conic. The coefficients of the line and of the conic are given by `c`. -/
structure IsGeneral (p : Fin 7 → ℙ k (Fin 3 → k)) : Prop where
  line : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ c : Fin 3 → k,
    c ⬝ᵥ (p i).rep = 0 → c ⬝ᵥ (p j).rep = 0 → c ⬝ᵥ (p l).rep = 0 → c = 0
  conic : ∀ i, ∀ c : Fin 6 → k, (∀ j, j ≠ i → c ⬝ᵥ quad (p j).rep = 0) → c = 0

/-- Seven ordered points in general position. -/
abbrev Config := {p : Fin 7 → ℙ k (Fin 3 → k) // IsGeneral k p}

/-- Equivalence under projective transformations. -/
instance projEquiv : Setoid (Config k) where
  r p q := ∃ g : GL (Fin 3) k, ∀ i, q.1 i = g • p.1 i
  iseqv :=
    { refl := fun p => ⟨1, fun i => (one_smul _ _).symm⟩
      symm := fun ⟨g, h⟩ => ⟨g⁻¹, fun i => by rw [h, inv_smul_smul]⟩
      trans := fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, fun i => by rw [h', h, mul_smul]⟩ }

/-- Seven ordered points in general position up to projective transformations. -/
abbrev Moduli := Quotient (projEquiv k)

/-- The symmetric group acts by permutation of the points. -/
instance permAction : MulAction (Equiv.Perm (Fin 7)) (Moduli k) where
  smul σ := Quotient.map
    (fun p => ⟨fun i => p.1 (σ⁻¹ i),
      ⟨fun i j l hij hil hjl => p.2.line _ _ _ (fun h => hij (σ⁻¹.injective h)) (fun h => hil (σ⁻¹.injective h))
        fun h => hjl (σ⁻¹.injective h),
      fun i c hc => p.2.conic (σ⁻¹ i) c fun j hj => by
        have e : σ⁻¹ (σ j) = j := σ.symm_apply_apply j
        have := hc (σ j) fun h => hj (by rw [← h, e])
        rwa [e] at this⟩⟩)
    (fun _ _ ⟨g, h⟩ => ⟨g, fun i => h _⟩)
  one_smul := by rintro ⟨p⟩; rfl
  mul_smul := by rintro σ τ ⟨p⟩; rfl

end

/-- The seven points in normal form: the standard frame and three points with affine coordinates `x (m, 0)`, `x (m, 1)`. -/
def frame {B : Type} [CommRing B] (x : Fin 3 × Fin 2 → B) : Fin 7 → Fin 3 → B :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1],
    ![x (0, 0), x (0, 1), 1], ![x (1, 0), x (1, 1), 1], ![x (2, 0), x (2, 1), 1]]

/-- The product of all determinants which express that three of the points in normal form lie on a line, or that the six
points different from the point `i` lie on a conic. -/
def disc {B : Type} [CommRing B] (x : Fin 3 × Fin 2 → B) : B :=
  (∏ t : Fin 7 × Fin 7 × Fin 7 with t.1 < t.2.1 ∧ t.2.1 < t.2.2,
    Matrix.det (Matrix.of ![frame x t.1, frame x t.2.1, frame x t.2.2])) *
  ∏ i : Fin 7, Matrix.det (Matrix.of fun r : Fin 6 => quad (frame x (i.succAbove r)))

variable (k : Type) [Field k]

/-- The coordinate ring: polynomials in the six coordinates, with `disc` inverted. -/
noncomputable abbrev CoordRing := Localization.Away (disc (MvPolynomial.X : Fin 3 × Fin 2 → MvPolynomial (Fin 3 × Fin 2) k))

variable {k}

/-- The six coordinates of a point of the affine variety with coordinate ring `CoordRing k`. -/
noncomputable def coord (φ : CoordRing k →ₐ[k] k) (a : Fin 3 × Fin 2) : k :=
  φ (algebraMap (MvPolynomial (Fin 3 × Fin 2) k) (CoordRing k) (MvPolynomial.X a))

/-- An action on `Moduli k` is regular if every group element acts by a morphism of the affine variety. -/
def IsRegularAction (pt : (CoordRing k →ₐ[k] k) ≃ Moduli k) (Γ : Type) [Group Γ] [MulAction Γ (Moduli k)] : Prop :=
  ∀ γ : Γ, ∃ T : CoordRing k →ₐ[k] CoordRing k, ∀ φ, pt (φ.comp T) = γ • pt φ

/-- The set of orbits is an affine variety: the ring `S` of invariant functions is finitely generated, each point of `S`
comes from a point of `Moduli k`, and two points of `Moduli k` give the same point of `S` if and only if they lie in the
same orbit. -/
def HasAffineQuotient (pt : (CoordRing k →ₐ[k] k) ≃ Moduli k) (Γ : Type) [Group Γ] [MulAction Γ (Moduli k)] : Prop :=
  ∃ S : Subalgebra k (CoordRing k),
    (∀ f, f ∈ S ↔ ∀ (γ : Γ) (φ ψ : CoordRing k →ₐ[k] k), pt ψ = γ • pt φ → ψ f = φ f) ∧
    S.FG ∧
    (∀ χ : S →ₐ[k] k, ∃ φ : CoordRing k →ₐ[k] k, φ.comp S.val = χ) ∧
    ∀ φ ψ : CoordRing k →ₐ[k] k, φ.comp S.val = ψ.comp S.val ↔ ∃ γ : Γ, γ • pt φ = pt ψ

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k],
    Nonempty (Moduli k) ∧ IsDomain (CoordRing k) ∧ Algebra.FiniteType k (CoordRing k) ∧
    ∃ pt : (CoordRing k →ₐ[k] k) ≃ Moduli k,
      -- `pt` maps a point to the class of the seven points in normal form with these coordinates
      (∀ φ, ∃ c : Config k, pt φ = Quotient.mk _ c ∧
        ∀ i, ∃ h, c.1 i = Projectivization.mk k (frame (coord φ) i) h) ∧
      -- quotients by finite groups
      (∀ (Γ : Type) [Group Γ] [Finite Γ] [MulAction Γ (Moduli k)], IsRegularAction pt Γ → HasAffineQuotient pt Γ) ∧
      -- unordered points
      IsRegularAction pt (Equiv.Perm (Fin 7)) ∧ HasAffineQuotient pt (Equiv.Perm (Fin 7)) := by
  sorry

end OMA.S_mo_117087
