/-
Discriminant locus and fiber classification of conic bundles via symmetric 3x3 matrices

Source: https://mathoverflow.net/questions/405081
The question considers conic bundles pi : X -> P^n with discriminant
hypersurface D_X ⊂ P^n parametrizing singular fibers, and asks about the
existence and irreducibility of a coarse moduli space of minimal conic bundles
with discriminant of fixed degree.

We formalize the foundational algebraic-geometric theory of the discriminant
hypersurface of a conic bundle (modeled by a family of symmetric 3x3 matrices
Q defining plane conics v^T Q v = 0 in P^2 over any field k with char(k) ≠ 2):
1. Smoothness-vs-determinant criterion (Jacobian criterion for plane conics):
   For any symmetric 3x3 matrix Q over k (char(k) ≠ 2), the gradient of
   q(v) = v^T Q v is 2 Q v; therefore the conic {v^T Q v = 0} ⊂ P^2 is
   singular (admits a nonzero v with Q v = 0, which automatically satisfies
   v^T Q v = 0) if and only if det Q = 0!
2. Congruence / coordinate-change invariance and discriminant degree:
   Under any invertible linear change of fiber coordinates A ∈ GL_3(k),
   Q ↦ A^T Q A preserves symmetry, yields det(A^T Q A) = (det A)^2 det Q,
   and therefore leaves the discriminant locus {det Q = 0} strictly invariant!
   Furthermore, scaling Q ↦ lam Q multiplies det Q by lam^3 (so for a conic
   bundle in P(E) of symmetric degree e, the discriminant has degree 3e = c_1(det Q)).
3. Classification of the three fiber types over a field (char ≠ 2) by rank:
   - smooth conic: diag(1, 1, -1) has det = -1 ≠ 0, no nonzero singular point;
   - nodal conic (union of two distinct lines meeting at a point, rank 2):
     diag(1, -1, 0) has det = 0, 1-dimensional singular locus {span (0, 0, 1)},
     and vanishes on the two distinct lines {v_0 = v_1} and {v_0 = -v_1};
   - double line (non-reduced fiber, rank 1):
     diag(1, 0, 0) has det = 0, 2-dimensional singular locus {v_0 = 0},
     and its quadratic form is a pure square v_0^2.
4. Standard conic bundle discriminant degree on a family Q(t) of degree d:
   Explicit pencil Q(t) = diag(1, -1, t) over k[t] has smooth fibers for t ≠ 0,
   a nodal fiber at t = 0, and discriminant det Q(t) = -t (simple node of the
   discriminant). Also, the parameter space of nonzero symmetric 3x3 matrices
   modulo scaling is P^5 (dimension 3*(3+1)/2 - 1 = 5), and the determinant
   cubic hypersurface is invariant under GL_3 congruence.

Not formalized: constructing a coarse moduli space for birational equivalence
classes of minimal conic bundles over P^n or testing irreducibility.

Conventions: Explicit universe u; symmetric 3x3 matrices via Matrix (Fin 3)
(Fin 3) k; quadratic form via dotProduct v (Q.mulVec v).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_405081

universe u

/-- Quadratic form q_Q(v) = v^T Q v associated to a 3x3 matrix Q. -/
def quadForm {k : Type u} [CommRing k] (Q : Matrix (Fin 3) (Fin 3) k) (v : Fin 3 → k) : k :=
  dotProduct v (Q.mulVec v)

/-- Singular point of the plane conic {v^T Q v = 0}: nonzero v with Q v = 0 (over char ≠ 2). -/
def IsSingPt {k : Type u} [CommRing k] (Q : Matrix (Fin 3) (Fin 3) k) (v : Fin 3 → k) : Prop :=
  v ≠ 0 ∧ Q.mulVec v = 0

/-- Diagonal 3x3 matrix diag(a, b, c). -/
def diag3 {k : Type u} [Ring k] (a b c : k) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.diagonal ![a, b, c]

/-- Submodule of symmetric 3x3 matrices over k. -/
def symmMatSub (k : Type u) [CommRing k] : Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {Q | Q.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.smul c

theorem main : (∀ (k : Type u) [Field k] (Q : Matrix (Fin 3) (Fin 3) k), Q.IsSymm → ((∃ v : Fin 3 → k, IsSingPt Q v) ↔ Q.det = 0) ∧ (∀ v : Fin 3 → k, IsSingPt Q v → quadForm Q v = 0) ∧ (∀ (A : Matrix (Fin 3) (Fin 3) k), (A.transpose * Q * A).IsSymm ∧ (A.transpose * Q * A).det = A.det ^ 2 * Q.det ∧ (IsUnit A → ((A.transpose * Q * A).det = 0 ↔ Q.det = 0))) ∧ (∀ lam : k, (lam • Q).det = lam ^ 3 * Q.det) ∧ (∀ v w : Fin 3 → k, quadForm Q (v + w) - quadForm Q v - quadForm Q w = 2 * dotProduct v (Q.mulVec w))) ∧ (∀ (k : Type u) [Field k], (2 : k) ≠ 0 → ((diag3 (1 : k) 1 (-1)).det = -1 ∧ ¬ ∃ v : Fin 3 → k, IsSingPt (diag3 1 1 (-1)) v) ∧ ((diag3 (1 : k) (-1) 0).det = 0 ∧ (∀ v : Fin 3 → k, IsSingPt (diag3 1 (-1) 0) v ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 ≠ 0) ∧ (∀ v : Fin 3 → k, quadForm (diag3 1 (-1) 0) v = 0 ↔ v 0 = v 1 ∨ v 0 = -v 1)) ∧ ((diag3 (1 : k) 0 0).det = 0 ∧ (∀ v : Fin 3 → k, IsSingPt (diag3 1 0 0) v ↔ v 0 = 0 ∧ (v 1 ≠ 0 ∨ v 2 ≠ 0)) ∧ (∀ v : Fin 3 → k, quadForm (diag3 1 0 0) v = v 0 ^ 2)) ∧ (∀ t : k, (diag3 (1 : k) (-1) t).det = -t ∧ ((∃ v : Fin 3 → k, IsSingPt (diag3 1 (-1) t) v) ↔ t = 0)) ∧ Module.finrank k (symmMatSub k) = 6) := by sorry

end OMA.S_mo_405081
