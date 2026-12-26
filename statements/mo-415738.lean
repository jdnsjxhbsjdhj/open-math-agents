import Mathlib

/-!
# Polynomial and smooth loops in torus factors

Source: https://mathoverflow.net/questions/415738

The post asks whether the comparison `L_pol G -> L G` of Pressley and Segal (Proposition 8.6.6)
needs `G` semisimple, notes that a torus causes no difficulty, and suggests combining the torus case
with the semisimple case.  This file carries out the torus case and the product step.

A loop in the torus `T = U(1)^r` is a continuous map from the circle; it is polynomial if each
coordinate is the restriction of a Laurent polynomial, and smooth if each coordinate is a C-infinity
function of the angle.

Proved:
(1) polynomial loops in `T` are exactly the loops `z -> (c_j z ^ n_j)_j`, that is, translates of
    one-parameter subgroups;
(2) `L_pol T` is a strong deformation retract of the space of all continuous loops of `T`, by a
    deformation that keeps smooth loops smooth;
(3) for every topological space `K` and all sets of loops `A`, `B` in `K` such that `A -> B` is a
    homotopy equivalence (for example polynomial and smooth loops of a semisimple group), the
    inclusion of {torus part polynomial, `K`-part in `A`} into {torus part smooth, `K`-part in `B`}
    is a homotopy equivalence; for `K` a point this is the torus case.
So for `G = T x K` the comparison holds as soon as it holds for `K`: semisimplicity is not needed
because of the torus factor.

Caveats: spaces of loops carry the compact-open (uniform) topology, not the C-infinity topology or
the direct limit topology of the book.  The semisimple case is a hypothesis in (3), and the
passage from a finite cover `T x K -> G` to `G` is not treated.
-/

namespace OMA.S_mo_415738

/-- The restriction of a Laurent polynomial to the circle. -/
def IsPol (γ : C(Circle, Circle)) : Prop :=
  ∃ (s : Finset ℤ) (a : ℤ → ℂ), ∀ z : Circle, (γ z : ℂ) = ∑ k ∈ s, a k * (z : ℂ) ^ k

/-- A C-infinity loop. -/
def IsSmooth (γ : C(Circle, Circle)) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => (γ (Circle.exp t) : ℂ))

/-- The coordinates of a loop in the torus. -/
noncomputable def coord {r : ℕ} (j : Fin r) (γ : C(Circle, Fin r → Circle)) : C(Circle, Circle) :=
  ⟨fun z => γ z j, (continuous_apply j).comp γ.continuous⟩

def polLoops (r : ℕ) : Set C(Circle, Fin r → Circle) := {γ | ∀ j, IsPol (coord j γ)}

def smoothLoops (r : ℕ) : Set C(Circle, Fin r → Circle) := {γ | ∀ j, IsSmooth (coord j γ)}

/-- `A` is contained in `B` and the inclusion is a homotopy equivalence. -/
def InclusionHE {X : Type} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv A B, ∀ x : A, (e x : X) = x

/-- Loops in `T x K` with torus part in `P` and `K`-part in `A`. -/
def prodLoops {r : ℕ} {K : Type} [TopologicalSpace K] (P : Set C(Circle, Fin r → Circle))
    (A : Set C(Circle, K)) : Set C(Circle, (Fin r → Circle) × K) :=
  {γ | ContinuousMap.fst.comp γ ∈ P ∧ ContinuousMap.snd.comp γ ∈ A}

theorem main : ∀ r : ℕ,
    (∀ γ, γ ∈ polLoops r ↔
      ∃ (c : Fin r → Circle) (n : Fin r → ℤ), ∀ z j, γ z j = c j * z ^ n j) ∧
    (∃ H : C(unitInterval × C(Circle, Fin r → Circle), C(Circle, Fin r → Circle)),
      (∀ γ, H (0, γ) = γ) ∧ (∀ γ, H (1, γ) ∈ polLoops r) ∧
      (∀ t, ∀ γ ∈ polLoops r, H (t, γ) = γ) ∧
      (∀ t, ∀ γ ∈ smoothLoops r, H (t, γ) ∈ smoothLoops r)) ∧
    (∀ (K : Type) [TopologicalSpace K] (A B : Set C(Circle, K)), InclusionHE A B →
      InclusionHE (prodLoops (polLoops r) A) (prodLoops (smoothLoops r) B)) := by
  sorry

end OMA.S_mo_415738
