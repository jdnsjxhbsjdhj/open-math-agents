import Mathlib

/- Geometric properties of cohomology stacks, for the ring stack G_a / W that computes the cohomology of the affine line. Functions on the quotient stack are the polynomials invariant under translation by W, and the homotopy invariance of a mixed Weil theory forces them to be constants. First clause: over a field this happens exactly when the subgroup W is schematically dense in G_a, that is, no nonzero polynomial vanishes on W. Second clause: the formal completion used by Simpson satisfies this over every field, and over a field of characteristic zero every 1-cocycle of W with values in functions is a coboundary, so H^1 vanishes as for the de Rham cohomology of the line. Third clause: in characteristic p the de Rham H^0 of the line is larger than the constants, so the quotient by the formal completion does not compute de Rham cohomology. Fourth clause: over every base ring the functions invariant under translation by elements with divided powers are exactly the kernel of d/dx, which is why the quotient by the divided power envelope is the right model. The general characterization of cohomology stacks asked for is not proved. -/
namespace OMA.S_mo_481291

open Polynomial

/-- Subgroup functors W of the additive group over k. -/
structure SubGa (k : Type) [CommRing k] where
  pts : ∀ (R : Type) [CommRing R] [Algebra k R], AddSubgroup R
  map : ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (e : R),
    e ∈ pts R → f e ∈ pts S

/-- Global functions on the quotient stack G_a / W: polynomials f with f(x + e) = f(x) for e in W. -/
def functions {k : Type} [CommRing k] (W : SubGa k) : Set k[X] :=
  {f | ∀ (R : Type) [CommRing R] [Algebra k R] (x e : R), e ∈ W.pts R → aeval (x + e) f = aeval x f}

/-- The formal completion of G_a at zero: W(R) is the group of nilpotent elements. -/
def formal (k : Type) [CommRing k] : SubGa k where
  pts R _ _ := (nilradical R).toAddSubgroup
  map R S _ _ _ _ f e he := by
    have h : IsNilpotent e := mem_nilradical.mp he
    exact mem_nilradical.mpr (h.map f)

/-- Value at (x, e) of the function on G_a times its formal completion given by the series
c_0(x) + c_1(x) e + c_2(x) e^2 + ... -/
noncomputable def value {k : Type} [CommRing k] (c : ℕ → k[X]) {R : Type} [CommRing R] [Algebra k R]
    (x e : R) : R :=
  ∑ i ∈ Finset.range (nilpotencyClass e), aeval x (c i) * e ^ i

/-- The 1-cocycle condition for the translation groupoid of the formal completion on G_a. -/
def IsCocycle {k : Type} [CommRing k] (c : ℕ → k[X]) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (x e d : R), IsNilpotent e → IsNilpotent d →
    value c x (e + d) = value c x e + value c (x + e) d

theorem main :
    (∀ (k : Type) [Field k] (W : SubGa k),
      (∀ f ∈ functions W, ∃ a : k, f = C a) ↔
        ∀ g : k[X], g ≠ 0 → ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (e : R),
          e ∈ W.pts R ∧ aeval e g ≠ 0) ∧
    (∀ (k : Type) [Field k], (∀ f ∈ functions (formal k), ∃ a : k, f = C a) ∧
      (CharZero k → ∀ c : ℕ → k[X], IsCocycle c → ∃ f : k[X],
        ∀ (R : Type) [CommRing R] [Algebra k R] (x e : R), IsNilpotent e →
          value c x e = aeval (x + e) f - aeval x f)) ∧
    (∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      ∃ f : k[X], derivative f = 0 ∧ f ∉ functions (formal k)) ∧
    (∀ (k : Type) [CommRing k] (f : k[X]), derivative f = 0 ↔
      ∀ (R : Type) [CommRing R] [Algebra k R] (I : Ideal R), Nonempty (DividedPowers I) →
        ∀ x e : R, e ∈ I → aeval (x + e) f = aeval x f) := by
  sorry

end OMA.S_mo_481291
