import Mathlib

/-!
# Double twist knots: the cyclotomic form of the HOMFLY-PT polynomial

Source: https://arxiv.org/abs/1902.02275
Credit: @Kay0k1

The article conjectures a closed formula for the HOMFLY-PT invariants of double twist knots colored by rectangular Young diagrams,
and cyclotomic expansions of these invariants for all knots.

main proves the formula for the smallest rectangle, one box, for all double twist knots and all ranks N. The invariant is
defined by the state sum of the R-matrix of the vector representation V of quantum sl_N. The result depends on N only through A = q^N,
so it is one Laurent polynomial in A and q, and it has the form 1 + (twist factor)(twist factor)(A q - 1/(A q))(A/q - q/A).
-/

namespace OMA.S_arxiv_1902_02275

open Finset

section
variable {K : Type} [Field K] (N : ℕ) (q : K)

/-- The weights of the pivotal structure: q^(1-N), q^(3-N), ..., q^(N-1). -/
def w (i : Fin N) : K := q ^ (2 * (i : ℤ) - N + 1)

/-- The entry of the R-matrix of V ⊗ V (positive crossing) for the outputs o₁, o₂ and the inputs i₁, i₂. -/
def R (o₁ o₂ i₁ i₂ : Fin N) : K :=
  if i₁ = i₂ then (if o₁ = i₁ ∧ o₂ = i₂ then q else 0)
  else (if o₁ = i₂ ∧ o₂ = i₁ then 1 else 0) + (if i₁ < i₂ ∧ o₁ = i₁ ∧ o₂ = i₂ then q - q⁻¹ else 0)

/-- The entry of the inverse of the R-matrix (negative crossing). -/
def Rinv (o₁ o₂ i₁ i₂ : Fin N) : K :=
  if i₁ = i₂ then (if o₁ = i₁ ∧ o₂ = i₂ then q⁻¹ else 0)
  else (if o₁ = i₂ ∧ o₂ = i₁ then 1 else 0) - (if i₂ < i₁ ∧ o₁ = i₁ ∧ o₂ = i₂ then q - q⁻¹ else 0)

/-- A crossing with entries S, rotated to a map from V ⊗ V* to V* ⊗ V by a cup and a cap with weights. -/
def cross₁ (S : Fin N → Fin N → Fin N → Fin N → K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun o i => (w N q o.1)⁻¹ * w N q i.2 * S o.2 i.2 o.1 i.1

/-- A crossing with entries S, rotated to a map from V* ⊗ V to V ⊗ V*. -/
def cross₂ (S : Fin N → Fin N → Fin N → Fin N → K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun o i => S i.1 o.1 i.2 o.2

/-- m full twists (2|m| crossings, with the sign of m) of two antiparallel strands, as a map of V ⊗ V*. -/
def twist (m : ℤ) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  if 0 ≤ m then (cross₂ N (R N q) * cross₁ N q (R N q)) ^ m.toNat
  else (cross₂ N (Rinv N q) * cross₁ N q (Rinv N q)) ^ (-m).toNat

/-- m full twists of two antiparallel strands, as a map of V* ⊗ V. -/
def twist' (m : ℤ) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  if 0 ≤ m then (cross₁ N q (R N q) * cross₂ N (R N q)) ^ m.toNat
  else (cross₁ N q (Rinv N q) * cross₂ N (Rinv N q)) ^ (-m).toNat

/-- A map Y of V* ⊗ V, rotated by a quarter turn to a map of V ⊗ V*. -/
def rot (Y : Matrix (Fin N × Fin N) (Fin N × Fin N) K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun o i => w N q i.1 * Y (i.1, o.1) (i.2, o.2)

/-- The state sum of the double twist knot K(m, n): a vertical region with m full twists on top of a horizontal region with n full
twists, closed by the quantum trace. -/
def stateSum (m n : ℤ) : K := ∑ i, ∑ j, w N q i * (w N q j)⁻¹ * (twist N q m * rot N q (twist' N q n)) (i, j) (i, j)

/-- The invariant of K(m, n): corrected by the writhe 2m + 2n, and divided by the value of the unknot. -/
def homfly (m n : ℤ) : K := (q ^ (N : ℤ)) ^ (-2 * (m + n)) * stateSum N q m n / ∑ i, w N q i

end

/-- The factor of m full twists: for m > 0 it is the sum of A^(-2s) for 0 ≤ s < m. -/
def twistFactor {K : Type} [Field K] (A : K) (m : ℤ) : K := (1 - A ^ (-2 * m)) / (1 - A ^ (-2 : ℤ))

theorem main :
    ∀ (K : Type) [Field K] (N : ℕ) (q : K), q ≠ 0 → q ^ 2 ≠ 1 → (q ^ N) ^ 2 ≠ 1 →
      -- the closed formula, with A = q^N
      (∀ m n : ℤ, homfly N q m n =
        1 - (q ^ N) ^ (-2 : ℤ) * twistFactor (q ^ N) m * twistFactor (q ^ N) n *
          ((q ^ N * q - (q ^ N * q)⁻¹) * (q ^ N * q⁻¹ - (q ^ N * q⁻¹)⁻¹))) ∧
      -- examples: the unknot, the figure eight knot and the trefoil
      (∀ m : ℤ, homfly N q m 0 = 1 ∧ homfly N q 0 m = 1) ∧
      homfly N q 1 (-1) = 1 + (q ^ N * q - (q ^ N * q)⁻¹) * (q ^ N * q⁻¹ - (q ^ N * q⁻¹)⁻¹) ∧
      homfly N q 1 1 = 2 * (q ^ N) ^ (-2 : ℤ) - (q ^ N) ^ (-4 : ℤ) + (q ^ N) ^ (-2 : ℤ) * (q - q⁻¹) ^ 2 := by
  sorry

end OMA.S_arxiv_1902_02275
