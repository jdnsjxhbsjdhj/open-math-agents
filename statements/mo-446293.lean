import Mathlib

/-!
# The spectral Yang-Baxter equation gives invariants of loops on a torus with a parameter on each loop

Source: https://mathoverflow.net/questions/446293
Credit: @Kay0k1

The post asks what replaces knot invariants if the R-matrix of U_q(g) is replaced by the R-matrix R(z) of the affine quantum
group, which satisfies the Yang-Baxter equation with a spectral parameter.

In four-dimensional Chern-Simons theory on S x C a line operator is a loop in the topological surface S placed at a point z of
the holomorphic curve C.  This file treats S = the torus: M horizontal loops with the parameters z_i and N vertical loops
with the parameters w_j.  Each crossing has the weight R(z_i / w_j), and torus R z w is the state sum over all labels of the
edges.  It is the partition function of an integrable lattice model.

main says:
1. for each solution R of the spectral Yang-Baxter equation of the post, the state sum does not change if the horizontal
   loops, and the vertical loops, are moved through each other in any way, provided that R is invertible at the ratios of
   the parameters of the loops which are moved;
2. the six-vertex matrix, the R-matrix of the two-dimensional representation of U_q of affine sl_2, is a solution; it is
   invertible at z exactly if z is not q^2 or q^(-2).  So, unlike for knots, there are values of the parameters where
   the loops cannot be moved through each other by this argument;
3. the state sum is not topological in the direction of C: for one horizontal and one vertical loop it is
   2 (1 + q) (1 - q z / w).
-/

namespace OMA.S_mo_446293

open Matrix

variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]

/-- A matrix on V x V acting on the factors 1 and 2 of V x V x V. -/
def r12 (A : Matrix (V × V) (V × V) K) : Matrix (V × V × V) (V × V × V) K :=
  fun s t => if s.2.2 = t.2.2 then A (s.1, s.2.1) (t.1, t.2.1) else 0

/-- A matrix on V x V acting on the factors 1 and 3 of V x V x V. -/
def r13 (A : Matrix (V × V) (V × V) K) : Matrix (V × V × V) (V × V × V) K :=
  fun s t => if s.2.1 = t.2.1 then A (s.1, s.2.2) (t.1, t.2.2) else 0

/-- A matrix on V x V acting on the factors 2 and 3 of V x V x V. -/
def r23 (A : Matrix (V × V) (V × V) K) : Matrix (V × V × V) (V × V × V) K :=
  fun s t => if s.1 = t.1 then A (s.2.1, s.2.2) (t.2.1, t.2.2) else 0

/-- The Yang-Baxter equation with a spectral parameter. -/
def YangBaxter (R : K → Matrix (V × V) (V × V) K) : Prop :=
  ∀ z w : K, z ≠ 0 → w ≠ 0 →
    r12 (R z) * r13 (R (z * w)) * r23 (R w) = r23 (R w) * r13 (R (z * w)) * r12 (R z)

/-- The state sum on the torus for m + 1 horizontal loops with parameters z and n + 1 vertical loops with parameters w.
The horizontal edge that enters the crossing (i, j) has the label h i j, the vertical edge that enters it has the label
v i j.  The indices are cyclic (addition in Fin). -/
def torus (R : K → Matrix (V × V) (V × V) K) {m n : ℕ} (z : Fin (m + 1) → K) (w : Fin (n + 1) → K) : K :=
  ∑ h : Fin (m + 1) → Fin (n + 1) → V, ∑ v : Fin (m + 1) → Fin (n + 1) → V,
    ∏ i, ∏ j, R (z i / w j) (h i (j + 1), v (i + 1) j) (h i j, v i j)

/-- The six-vertex R-matrix. -/
def six (q z : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K := fun s t =>
  if s = t then (if s.1 = s.2 then 1 - q ^ 2 * z else q * (1 - z))
  else if s = (t.2, t.1) then (if s.1 = 0 then 1 - q ^ 2 else z * (1 - q ^ 2))
  else 0

theorem main :
    (∀ (K V : Type) [Field K] [Fintype V] [DecidableEq V] (R : K → Matrix (V × V) (V × V) K), YangBaxter R →
      ∀ (m n : ℕ) (z : Fin (m + 1) → K) (w : Fin (n + 1) → K), (∀ i, z i ≠ 0) → (∀ j, w j ≠ 0) →
        (∀ i i', i ≠ i' → IsUnit (R (z i / z i'))) → (∀ j j', j ≠ j' → IsUnit (R (w j / w j'))) →
        ∀ (π : Equiv.Perm (Fin (m + 1))) (ρ : Equiv.Perm (Fin (n + 1))),
          torus R (z ∘ π) (w ∘ ρ) = torus R z w) ∧
    (∀ (K : Type) [Field K] (q : K), YangBaxter (six q) ∧
      ∀ z : K, IsUnit (six q z) ↔ z ≠ q ^ 2 ∧ q ^ 2 * z ≠ 1) ∧
    (∀ (K : Type) [Field K] (q z w : K),
      torus (six q) (fun _ : Fin (0 + 1) => z) (fun _ : Fin (0 + 1) => w) = 2 * (1 + q) * (1 - q * (z / w))) := by
  sorry

end OMA.S_mo_446293
