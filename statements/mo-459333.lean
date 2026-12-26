import Mathlib

/-!
# A link formula from half-monodromies of SU(2) level k conformal blocks

Source: https://mathoverflow.net/questions/459333
Credit: @Kay0k1

The post asks for a formula for link invariants on the CFT side of the Chern-Simons / WZW correspondence,
and how the boundary theory remembers the crossings of a knot.

The data below are those of the SU(2) WZW model at level k: the conformal weights h_j = j(j+1)/(k+2), the
quantum dimensions S_0j / S_00, and the fusing matrix of four fields of spin 1/2 (in the gauge without
square roots).  Two adjacent fields of spin 1/2 with intermediate spin j have a conformal block
proportional to z^a with a = h_j - 2 h_(1/2).  Moving z along a half circle exchanges the two fields; the
direction of the half circle is the sign of the crossing.

A crossing is a pair (i, b): i is the exchanged pair of neighbours, b = true is the counterclockwise half
circle.  The value of a closed braid is the sum over the total spin of the quantum dimension times the
trace of the half-monodromies, times the framing phase exp(2 pi i h_(1/2)) to the power minus the writhe.

1. The braiding phases are the half-monodromies of the solutions of z f' = a f on the unit circle.
2. The fusing matrix is an involution, the half-monodromies satisfy the braid relation, opposite
   directions are inverse to each other, and the skein relation holds.
3. The value of a closed 3-braid is unchanged by conjugation, cancellation, the braid relation and
   stabilization, and satisfies the skein relation of the Jones polynomial.  Unlinks have value [2]^n.
4. The two trefoils, which differ only in the direction of the half circles, have the same value exactly
   for k = 1, 2.  So for every k > 2 the directions carry information that the shadow of the knot does not.
-/

namespace OMA.S_mo_459333

open Complex Matrix

/-- The conformal weight of the primary field of spin j. -/
noncomputable def h (k : ℕ) (j : ℝ) : ℝ := j * (j + 1) / (k + 2)

/-- The exponent of the block of two spin 1/2 fields fusing to spin 0 or 1. -/
noncomputable def expo (k : ℕ) (j : Fin 2) : ℝ := h k (j : ℕ) - 2 * h k (1 / 2)

/-- The exchange sign: spin 0 is antisymmetric, spin 1 is symmetric. -/
def sgn : Fin 2 → ℂ := ![-1, 1]

/-- The braiding phase of a counterclockwise half circle. -/
noncomputable def lam (k : ℕ) (j : Fin 2) : ℂ := sgn j * exp (I * Real.pi * expo k j)

/-- The quantum dimension of the representation of dimension n, a ratio of entries of the S-matrix. -/
noncomputable def qd (k n : ℕ) : ℂ :=
  (Real.sin (n * Real.pi / (k + 2)) / Real.sin (Real.pi / (k + 2)) : ℝ)

/-- The fusing matrix. -/
noncomputable def fus (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / qd k 2, (qd k 2 ^ 2 - 1) / qd k 2; 1 / qd k 2, -1 / qd k 2]

/-- Half-monodromy of the first pair, in the basis where its intermediate spin is diagonal. -/
noncomputable def halfMon (k : ℕ) (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j => if b then lam k j else (lam k j)⁻¹

/-- Half-monodromy of the pair i of three fields, on blocks of total spin 1/2. -/
noncomputable def B (k : ℕ) (c : Fin 2 × Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if c.1 = 0 then halfMon k c.2 else fus k * halfMon k c.2 * fus k

/-- The monodromy of a braid word. -/
noncomputable def mon (k : ℕ) (w : List (Fin 2 × Bool)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (w.map (B k)).prod

/-- The number of counterclockwise minus the number of clockwise exchanges. -/
def writhe (w : List Bool) : ℤ := (w.map fun b => if b then (1 : ℤ) else -1).sum

/-- The framing phase. -/
noncomputable def theta (k : ℕ) : ℂ := exp (2 * Real.pi * I * h k (1 / 2))

/-- The value of the closure of a 2-braid: total spins 1 and 0. -/
noncomputable def link2 (k : ℕ) (w : List Bool) : ℂ :=
  theta k ^ (-writhe w) * (qd k 3 * lam k 1 ^ writhe w + qd k 1 * lam k 0 ^ writhe w)

/-- The value of the closure of a 3-braid: total spins 3/2 and 1/2. -/
noncomputable def link3 (k : ℕ) (w : List (Fin 2 × Bool)) : ℂ :=
  theta k ^ (-writhe (w.map Prod.snd)) *
    (qd k 4 * lam k 1 ^ writhe (w.map Prod.snd) + qd k 2 * (mon k w).trace)

theorem main : ∀ k : ℕ, 1 ≤ k →
    -- (1) half-monodromy along the unit circle, z = exp (i φ)
    (∀ (j : Fin 2) (f : ℝ → ℂ), (∀ φ, HasDerivAt f (I * expo k j * f φ) φ) →
      sgn j * f Real.pi = lam k j * f 0 ∧ sgn j * f (-Real.pi) = (lam k j)⁻¹ * f 0) ∧
    -- (2) local relations
    (fus k * fus k = 1 ∧
      B k (0, true) * B k (1, true) * B k (0, true) = B k (1, true) * B k (0, true) * B k (1, true) ∧
      (∀ i b, B k (i, b) * B k (i, !b) = 1) ∧
      ∀ i, lam k 1 • B k (i, true) - (lam k 1)⁻¹ • B k (i, false) =
        (lam k 1 ^ 2 - (lam k 1)⁻¹ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    -- (3) invariance and skein relation of the closed braid formula
    ((∀ u v, link3 k (u ++ v) = link3 k (v ++ u)) ∧
      (∀ u v i b, link3 k (u ++ [(i, b), (i, !b)] ++ v) = link3 k (u ++ v)) ∧
      (∀ u v, link3 k (u ++ [(0, true), (1, true), (0, true)] ++ v) =
        link3 k (u ++ [(1, true), (0, true), (1, true)] ++ v)) ∧
      (∀ w b, link3 k (w.map (fun c => (0, c)) ++ [(1, b)]) = link2 k w) ∧
      (∀ u v i, lam k 1 ^ 4 * link3 k (u ++ [(i, true)] ++ v) -
        (lam k 1)⁻¹ ^ 4 * link3 k (u ++ [(i, false)] ++ v) =
          (lam k 1 ^ 2 - (lam k 1)⁻¹ ^ 2) * link3 k (u ++ v)) ∧
      (∀ b, link2 k [b] = qd k 2) ∧ link2 k [] = qd k 2 ^ 2 ∧ link3 k [] = qd k 2 ^ 3) ∧
    -- (4) the two trefoils
    (link2 k [true, true, true] = link2 k [false, false, false] ↔ k ≤ 2) := by
  sorry

end OMA.S_mo_459333
