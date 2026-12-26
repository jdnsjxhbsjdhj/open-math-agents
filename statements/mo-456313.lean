import Mathlib

/-!
# Branching from SO(3) to SO(2) through the orbit method: projections of coadjoint orbits

Source: https://mathoverflow.net/questions/456313
Credit: @Kay0k1

The post asks whether branching rules of compact Lie groups can be read off from coadjoint
orbits, and works out the example G = SO(3), H = SO(2), with H embedded by h ↦ diag(h, 1):
the representation sigma_b of SO(2) occurs in the restriction of pi_a (a a natural number,
b an integer) iff |b| ≤ a, and the post guesses that these b are the integer points of the
projection of the sphere of radius a.

We formalize the geometric side of this example exactly. The Lie algebra so(3) is identified
with its dual by the invariant form pairing X Y = -(1/2) tr(X Y); J3 is the generator of the
embedded so(2); coadjOrbit a is the orbit of a • J3 under conjugation by SO(3) (the orbit
through the highest weight a); resSO2 is the restriction of a functional on so(3) to so(2),
read as a real number. main states:
1. coadjOrbit a is the sphere of radius a among skew-symmetric matrices;
2. the image of coadjOrbit a under resSO2 is the interval [-a, a];
3. for a natural a and an integer b, b lies in that image iff |b| ≤ a, which is the
   branching condition quoted in the post;
4. any two points of an orbit with the same restriction are conjugate under the embedded SO(2),
   so every fibre of the projection is a single SO(2)-orbit (the orbit-method counterpart of
   multiplicity one).

Scope: only the orbit-geometric side for SO(3) ⊇ SO(2) is formalized. The representations pi_a
and sigma_b and the branching rule itself are quoted from the post, not constructed, and the
higher rank cases SO(2n+1) ⊇ SO(2n) are not treated.
-/

namespace OMA.S_mo_456313

open scoped Matrix

/-- The generator of so(2) inside so(3) for the embedding h ↦ diag(h, 1) of SO(2) in SO(3). -/
def J3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- The conjugation-invariant form identifying so(3) with its dual, normalized so that
`pairing J3 J3 = 1`. -/
noncomputable def pairing (X Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := -(1 / 2) * Matrix.trace (X * Y)

/-- The coadjoint orbit of SO(3) through `a • J3`. -/
def coadjOrbit (a : ℝ) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {X | ∃ g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, X = g * (a • J3) * gᵀ}

/-- Restriction of the functional `pairing X` to so(2) = ℝ J3, read off as its value on `J3`. -/
noncomputable def resSO2 (X : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := pairing X J3

/-- The embedding h ↦ diag(h, 1) of 2 by 2 matrices into 3 by 3 matrices. -/
def embSO2 (h : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

theorem main :
    -- (1) the orbit through a • J3 is the sphere of radius a in so(3)
    (∀ a : ℝ, 0 ≤ a → coadjOrbit a = {X | Xᵀ = -X ∧ pairing X X = a ^ 2}) ∧
    -- (2) its projection to so(2) is the interval [-a, a]
    (∀ a : ℝ, 0 ≤ a → resSO2 '' coadjOrbit a = Set.Icc (-a) a) ∧
    -- (3) integer points of the projection: exactly the b with |b| ≤ a
    (∀ (a : ℕ) (b : ℤ), (b : ℝ) ∈ resSO2 '' coadjOrbit (a : ℝ) ↔ |b| ≤ (a : ℤ)) ∧
    -- (4) every fibre of the projection is a single orbit of the embedded SO(2)
    (∀ a : ℝ, ∀ X ∈ coadjOrbit a, ∀ Y ∈ coadjOrbit a, resSO2 X = resSO2 Y →
      ∃ h ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, Y = embSO2 h * X * (embSO2 h)ᵀ) := by
  sorry

end OMA.S_mo_456313
