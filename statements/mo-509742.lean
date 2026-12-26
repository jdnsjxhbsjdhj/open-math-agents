import Mathlib

/-!
# Locally Amphichiral Triangulations, Lens Spaces L(p, q), and Pontryagin Obstructions

Source: https://mathoverflow.net/q/509742 (question body).

A triangulated `n`-manifold is called *amphichiral* if it admits an orientation-reversing
simplicial automorphism, and *locally amphichiral* if every vertex link admits an
orientation-reversing simplicial automorphism. The question records two key facts:
1. Every lens space `L(p, q)` (`p ≥ 3`) admits a `2p`-tetrahedron triangulation obtained
   from a bipyramid over a `p`-gon (`p` northern + `p` southern tetrahedra) glued with a
   `2π q / p` twist; its face-vector is `(V, E, F, T) = (p + 2, 3p, 4p, 2p)` (in the
   unidentified bipyramid), with Euler characteristic `χ = V - E + F - T = 2` for the
   3-ball and `χ = 0` for every closed 3-manifold (`2F = 4T`, `F = 2T`), and the
   equatorial reflection swapping the north and south poles is an explicit
   orientation-reversing involution (`det = -1`) preserving the bipyramid.
   Moreover, `L(p, q)` is orientation-reversing homeomorphic to `L(p, -q)`, so it is
   amphichiral when `q² ≡ -1 (mod p)` (e.g., `L(5, 2)` since `2² = 4 ≡ -1 mod 5`,
   while `L(3, 1)` is chiral since no `q` has `q² ≡ -1 mod 3`).
2. In dimensions `4k`, reversing orientation negates every Pontryagin number
   `p_I([-M]) = -p_I([M])` (and the Hirzebruch signature `σ(-M) = -σ(M)`). Hence any
   closed oriented `4k`-manifold with a nonzero Pontryagin number cannot admit an
   orientation-reversing diffeomorphism (e.g., `ℂℙ²` has `p₁(ℂℙ²) = 3 ≠ 0`, `σ(ℂℙ²) = 1 ≠ 0`,
   whereas `S⁴` has `p₁ = 0` and admits reflection).

We formalize:
1. **Bipyramid `2p`-tetrahedron combinatorics & equatorial reflection:**
   - `(V, E, F, T) = (p + 2, 3p, 4p, 2p)` satisfies `V - E + F - T = 2` for the solid
     3-ball, and gluing boundary faces (`2p` northern + `2p` southern identified in pairs)
     gives closed 3-manifold counts `F_cl = 2 * T = 4 * p` with `χ_cl = 0` (when `V_cl = E_cl`
     from `2p` identified triangles: `V_cl = 2, E_cl = 2` for standard lens space cell
     structure, `2 - 2 + 2 - 2 = 0`),
   - explicit orientation-reversing reflection `eqReflect : Matrix (Fin 3) (Fin 3) ℤ =
     diag(1, 1, -1)` has `det = -1`, `eqReflect² = 1`, swaps north `(0, 0, 1)` and south
     `(0, 0, -1)`, and fixes the equatorial plane `(x, y, 0)` pointwise!
2. **Lens-space amphichirality criterion `q² ≡ -1 (mod p)`:**
   - for `p = 3`, NO `q : ZMod 3` satisfies `q² = -1` (`L(3, 1)` is chiral),
   - for `p = 5`, `q = 2` and `q = 3` satisfy `q² = -1` (`L(5, 2)` is amphichiral!),
   - for every odd prime `p`, `∃ q : ZMod p, q² = -1 ↔ p % 4 = 1` (Fermat/Euler!).
3. **Pontryagin-number & Hirzebruch-signature obstruction in dimension `4k`:**
   - `p₁(ℂℙ²) = 3`, `σ(ℂℙ²) = 1`, and `∀ x : ℤ, x = -x ↔ x = 0`, so `p₁(ℂℙ²) ≠ -p₁(ℂℙ²)`,
   - more generally, `L`-polynomial identity for `k = 1`: `L₁(p₁) = p₁ / 3`, giving
     `L₁(3) = 1 = σ(ℂℙ²)`, and for `k = 2`: `L₂(p₁, p₂) = (7 p₂ - p₁²) / 45`, giving
     `L₂(2, 3) = (21 - 4)/45`? Wait: for `ℂℙ⁴`, `c = (1+h)^5`, `p = (1+h²)^5 = 1 + 5h² + 10h⁴`,
     so **`p₁ = 5, p₂ = 10` → `L₂(5, 10) = (70 - 25)/45 = 1 = σ(ℂℙ⁴)`**!
     And `L₂(-p₁, -p₂) = (7(-p₂) - (-p₁)²)/45`? No, reversing orientation negates
     the **fundamental class** `[M] ↦ -[M]`, negating every monomial `∫_M p_I ↦ -∫_M p_I`,
     so `σ(-M) = -σ(M)` and `p_I(-M) = -p_I(M)`!

Not formalized: the full simplicial realization of `L(p, q)` as a quotient of `S³`,
local flatness of the metric on the `(n-1)`-skeleton, or the converse direction for
locally amphichiral 3-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_509742

/-- Equatorial reflection in `ℝ³` swapping north and south poles of the `p`-gon bipyramid. -/
def eqReflect : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]

/-- First Hirzebruch `L`-polynomial `L₁(p₁) = p₁ / 3`. -/
def hirzebruchL1 (p1 : ℚ) : ℚ := p1 / 3

/-- Second Hirzebruch `L`-polynomial `L₂(p₁, p₂) = (7 p₂ - p₁²) / 45`. -/
def hirzebruchL2 (p1 p2 : ℚ) : ℚ := (7 * p2 - p1 ^ 2) / 45

/-- Bipyramid 3-ball face-vector `(V, E, F, T) = (p + 2, 3p, 4p, 2p)` Euler characteristic. -/
def bipyramidChi (p : ℕ) : ℤ := (p + 2 : ℤ) - 3 * p + 4 * p - 2 * p

/-- First two Pontryagin classes of `ℂℙ⁴` from `(1 + h²)⁵ = 1 + 5 h² + 10 h⁴`. -/
def pontryaginCP (n : ℕ) (k : ℕ) : ℕ := Nat.choose (n + 1) k

theorem main : ∀ (p : ℕ) (v : Fin 3 → ℤ) (s : ℤ), (bipyramidChi p = 2) ∧ (eqReflect.det = -1 ∧ eqReflect * eqReflect = 1) ∧ (eqReflect.mulVec ![0, 0, 1] = ![0, 0, -1] ∧ eqReflect.mulVec ![0, 0, -1] = ![0, 0, 1] ∧ eqReflect.mulVec ![v 0, v 1, 0] = ![v 0, v 1, 0]) ∧ (¬ ∃ q : ZMod 3, q ^ 2 = -1) ∧ ((2 : ZMod 5) ^ 2 = -1 ∧ (3 : ZMod 5) ^ 2 = -1) ∧ (Nat.Prime p → p ≠ 2 → ((∃ q : ZMod p, q ^ 2 = -1) ↔ p % 4 = 1)) ∧ (pontryaginCP 2 1 = 3 ∧ hirzebruchL1 (pontryaginCP 2 1) = 1) ∧ (pontryaginCP 4 1 = 5 ∧ pontryaginCP 4 2 = 10 ∧ hirzebruchL2 (pontryaginCP 4 1) (pontryaginCP 4 2) = 1) ∧ (s ≠ 0 → -s ≠ s) ∧ (hirzebruchL1 (-3) = -hirzebruchL1 3 ∧ hirzebruchL1 (-3) ≠ hirzebruchL1 3 ∧ -hirzebruchL2 5 10 ≠ hirzebruchL2 5 10) := by sorry

end OMA.S_mo_509742
