import Mathlib

/-!
# The two-chart derived intersection has the virtual dimension of stable maps

Source: https://mathoverflow.net/questions/341361

The question proposes to build the derived space of maps C → X near f as the derived intersection of
Map(U1, X) and Map(U2, X) inside Map(U12, X), for an affine cover C = U1 ∪ U2. Its tangent complex at f
is the two-term complex Γ(U1, f*T) ⊕ Γ(U2, f*T) → Γ(U12, f*T) of infinite dimensional spaces.

Here C is an arbitrary irreducible rational curve with g nodes (arithmetic genus g): the projective line
with p i glued to q i. The cover is C minus infinity and C minus zero. A rank r bundle on C is a bundle on
the line, a sum of O(d j) by Grothendieck, with gluing matrices Λ i identifying the fibres at p i and q i.
The theorem: for every such bundle and any g the kernel and the cokernel are finite dimensional and the
index is deg + r (1 - g), the expected dimension of the space of maps from the fixed curve C.
-/

namespace OMA.S_mo_341361

variable {k : Type} [Field k] {g r : ℕ}

/-- r-tuples of Laurent polynomials: the coefficient at (j, n) is that of z ^ n in the j-th entry. -/
abbrev Laurent (k : Type) [Field k] (r : ℕ) := (Fin r × ℤ) →₀ k

/-- The value at the point a of a tuple of Laurent polynomials. -/
noncomputable def evalAt (a : k) : Laurent k r →ₗ[k] (Fin r → k) :=
  Finsupp.linearCombination k fun x : Fin r × ℤ => Pi.single x.1 (a ^ x.2)

/-- The defect of the gluing conditions v (q i) = Λ i (v (p i)) at the nodes. -/
noncomputable def defect (p q : Fin g → k) (Λ : Fin g → Matrix (Fin r) (Fin r) k) :
    Laurent k r →ₗ[k] (Fin g → Fin r → k) :=
  LinearMap.pi fun i => evalAt (q i) - (Λ i).mulVecLin ∘ₗ evalAt (p i)

/-- Sections over U12: Laurent tuples satisfying the gluing conditions. -/
noncomputable def sec12 (p q : Fin g → k) (Λ : Fin g → Matrix (Fin r) (Fin r) k) :
    Submodule k (Laurent k r) := LinearMap.ker (defect p q Λ)

/-- Sections over U1 (complement of infinity): polynomial tuples satisfying the conditions. -/
noncomputable def sec1 (p q : Fin g → k) (Λ : Fin g → Matrix (Fin r) (Fin r) k) :
    Submodule k (Laurent k r) := sec12 p q Λ ⊓ Finsupp.supported k k {x | 0 ≤ x.2}

/-- Sections over U2 (complement of zero): the j-th entry is z ^ (d j) times a polynomial in 1/z. -/
noncomputable def sec2 (p q : Fin g → k) (Λ : Fin g → Matrix (Fin r) (Fin r) k) (d : Fin r → ℤ) :
    Submodule k (Laurent k r) := sec12 p q Λ ⊓ Finsupp.supported k k {x | x.2 ≤ d x.1}

/-- The tangent complex of the derived intersection: (a, b) maps to a - b. -/
noncomputable def cech (p q : Fin g → k) (Λ : Fin g → Matrix (Fin r) (Fin r) k) (d : Fin r → ℤ) :
    (sec1 p q Λ × sec2 p q Λ d) →ₗ[k] Laurent k r :=
  (sec1 p q Λ).subtype.coprod (-(sec2 p q Λ d).subtype)

/-- The quotient of a subspace K by a subspace R of the same space (used when R is inside K). -/
abbrev Quo {k V : Type} [Field k] [AddCommGroup V] [Module k V] (K R : Submodule k V) :=
  K ⧸ R.submoduleOf K

/-- The tangent space of the derived intersection. -/
noncomputable abbrev H0 (p q : Fin g → k) (Λ : Fin g → Matrix (Fin r) (Fin r) k) (d : Fin r → ℤ) :=
  LinearMap.ker (cech p q Λ d)

/-- The obstruction space of the derived intersection: sections over U12 modulo differences. -/
abbrev H1 (p q : Fin g → k) (Λ : Fin g → Matrix (Fin r) (Fin r) k) (d : Fin r → ℤ) :=
  Quo (sec12 p q Λ) (LinearMap.range (cech p q Λ d))

theorem main :
    ∀ (k : Type) [Field k] (g r : ℕ) (p q : Fin g → k) (Λ : Fin g → Matrix (Fin r) (Fin r) k)
      (d : Fin r → ℤ),
      Function.Injective (Sum.elim p q) → (∀ i, p i ≠ 0) → (∀ i, q i ≠ 0) →
      -- the pieces are infinite dimensional
      (0 < r → ¬ Module.Finite k (sec1 p q Λ)) ∧
      -- the difference of two chart sections is a section on the overlap
      LinearMap.range (cech p q Λ d) ≤ sec12 p q Λ ∧
      -- the intersection is Fredholm, with the virtual dimension as index
      Module.Finite k (H0 p q Λ d) ∧ Module.Finite k (H1 p q Λ d) ∧
      (Module.finrank k (H0 p q Λ d) : ℤ) - Module.finrank k (H1 p q Λ d)
        = ∑ j, d j + r * (1 - g) := by
  sorry

end OMA.S_mo_341361
