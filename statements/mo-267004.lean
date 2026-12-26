import Mathlib

/-!
# Second Voronoi Cone for A₂, Unimodularity, and Boundary Divisor Self-Intersections

Source: https://mathoverflow.net/q/267004 (question body).

The question asks whether the second Voronoi toroidal compactifications `A_g^{Vor}` of
moduli spaces of principally polarized abelian varieties (Alexeev) are without
self-intersections (i.e., whether irreducible components of the boundary divisor are normal).

We formalize the exact classical cone geometry for `g = 2` (the unique maximal
`GL₂(ℤ)`-orbit of cones in the second Voronoi decomposition of `Sym²(ℝ²) ≅ ℝ³`):
1. **The second Voronoi cone `σ₂`:** spanned by the 3 rank-1 quadratic forms
   `Q₁(x, y) = x²`, `Q₂(x, y) = y²`, `Q₃(x, y) = (x - y)²` with coordinate vectors
   `r₁ = (1, 0, 0)`, `r₂ = (0, 0, 1)`, `r₃ = (1, -1, 1)` in the basis `(x², 2xy, y²)`.
2. **Smoothness (unimodularity) of the cone `σ₂`:** the ray matrix `vorRayMat` has
   **`det = 1`**, so `(r₁, r₂, r₃)` is a `ℤ`-basis of `Sym²(ℤ²) ≅ ℤ³`! Thus the
   unquotiented affine toric variety `U_{σ₂} = Spec ℂ[σ₂∨ ∩ M]` is **smooth (`≅ 𝔸³`)**
   with 3 smooth coordinate boundary divisors `{a = 0}, {b = 0}, {c = 0}`!
3. **Exact positive-semidefiniteness & boundary stratum rank:** for `a, b, c ≥ 0`,
   `Q(x, y) = a x² + b y² + c (x - y)²` satisfies:
   - `Q(x, y) ≥ 0` everywhere on `ℝ²` (positive semidefinite!),
   - discriminant `Δ = 4 (a b + a c + b c) ≥ 0`,
   - `Q` is **strictly positive definite** (`∀ (x, y) ≠ (0, 0), Q(x, y) > 0`) **if and only if**
     `a b + a c + b c > 0` (i.e., at least two of `a, b, c` are strictly positive — the
     3 codimension-2 strata `{a = b = 0}`, `{b = c = 0}`, `{a = c = 0}` are the rank-1
     degenerations, and `{a = b = c = 0}` is rank 0!).
4. **`S₃` symmetry in `GL₂(ℤ)` (source of boundary self-intersection!):** the two
   unimodular matrices `S = [[0, 1], [1, 0]]` (`det = -1`) and `T = [[1, -1], [0, -1]]`
   (`det = -1`) satisfy `S² = T² = I`, `(S T)³ = I`, and **permute the 3 rays
   `{Q₁, Q₂, Q₃}` transitively**! Thus in the `GL₂(ℤ)`-quotient `A₂^{Vor}`, all 3 smooth
   coordinate boundary hyperplanes of `U_{σ₂} ≅ 𝔸³` map to the **same** irreducible
   boundary divisor `D`, giving **3 distinct local branches** meeting at the codimension-3
   origin (`D` has self-intersection, NOT smooth/normal!).

Not formalized: higher genus `g ≥ 4` Voronoi decompositions, Alexeev's moduli functor of
stable semi-abelic varieties, or normalization of the boundary divisor for general `g`.

Credit: @yhay81
-/

namespace OMA.S_mo_267004

/-- Quadratic form `Q_{a,b,c}(x, y) = a x² + b y² + c (x - y)²` in the second Voronoi cone `σ₂`. -/
def vorQ (a b c x y : ℝ) : ℝ :=
  a * x ^ 2 + b * y ^ 2 + c * (x - y) ^ 2

/-- Ray generator matrix of `σ₂` in the basis `(x², 2xy, y²)`: `(1,0,0), (0,0,1), (1,-1,1)`. -/
def vorRayMat : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 1; 0, 0, -1; 0, 1, 1]

/-- Unimodular swap `S = [[0, 1], [1, 0]] ∈ GL₂(ℤ)`. -/
def glS : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- Unimodular shear `T = [[1, -1], [0, -1]] ∈ GL₂(ℤ)`. -/
def glT : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, -1]

/-- The 3 primitive ray quadratic forms of `σ₂`: `x²`, `y²`, `(x - y)²`. -/
def vorRay (i : Fin 3) (x y : ℝ) : ℝ :=
  match i with
  | 0 => x ^ 2
  | 1 => y ^ 2
  | 2 => (x - y) ^ 2

theorem main : ∀ (a b c x y : ℝ), (vorRayMat.det = 1 ∧ IsUnit vorRayMat.det) ∧ (0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ vorQ a b c x y) ∧ (0 ≤ a → 0 ≤ b → 0 ≤ c → ((∀ u v : ℝ, u ≠ 0 ∨ v ≠ 0 → 0 < vorQ a b c u v) ↔ 0 < a * b + a * c + b * c)) ∧ (glS.det = -1 ∧ glT.det = -1 ∧ glS * glS = 1 ∧ glT * glT = 1 ∧ (glS * glT) ^ 3 = 1) ∧ (vorQ 1 0 0 y x = vorQ 0 1 0 x y ∧ vorQ 0 1 0 y x = vorQ 1 0 0 x y ∧ vorQ 0 0 1 y x = vorQ 0 0 1 x y) ∧ (vorQ 1 0 0 (x - y) (-y) = vorQ 0 0 1 x y ∧ vorQ 0 1 0 (x - y) (-y) = vorQ 0 1 0 x y ∧ vorQ 0 0 1 (x - y) (-y) = vorQ 1 0 0 x y) ∧ (vorQ a b c (x - y) (-y) = vorQ c b a x y ∧ vorQ a b c y x = vorQ b a c x y) ∧ (∀ i j : Fin 3, ∃ M : Matrix (Fin 2) (Fin 2) ℤ, IsUnit M.det ∧ ∀ u v : ℝ, vorRay i ((M 0 0 : ℝ) * u + (M 0 1 : ℝ) * v) ((M 1 0 : ℝ) * u + (M 1 1 : ℝ) * v) = vorRay j u v) ∧ ((vorQ 1 0 0 0 1 = 0 ∧ vorQ 0 1 0 1 0 = 0 ∧ vorQ 0 0 1 1 1 = 0) ∧ (vorQ a b c 1 0 = a + c ∧ vorQ a b c 0 1 = b + c ∧ vorQ a b c 1 1 = a + b)) := by sorry

end OMA.S_mo_267004
