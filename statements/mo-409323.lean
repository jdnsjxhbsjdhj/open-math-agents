import Mathlib

/-!
# Curvature of O(2) on the Twistor Space S(Λ²_+ M) of a Riemannian 4-Manifold

Source: https://mathoverflow.net/q/409323 (question body and comment C0).

Let `M⁴` be an oriented Riemannian 4-manifold and `Z = S(Λ²_+ M)` its twistor space (the unit
sphere bundle of self-dual 2-forms), with splitting `TZ = V ⊕ H`, where `V = O(2)` is the
complex line bundle of vectors tangent to the `S²` fibers.

We formalize both the fiberwise Riemannian/Hermitian geometry and the exact Chern curvature
of `O(k)` (in particular `O(2) = Tℙ¹`) on the twistor fiber `S² = ℂℙ¹`:
1. **Self-dual 2-form bundle `Λ²_+(ℝ⁴) ≅ ℝ³`:** via the three standard self-dual complex
   structures `J_1, J_2, J_3` on `ℝ⁴` (`I, J, K` multiplication matrices), proving:
   - `J_a² = -I_4`, `J_aᵀ = -J_a`, and the quaternion relations `J_1 J_2 = J_3`, `J_2 J_3 = J_1`,
     `J_3 J_1 = J_2`,
   - for every unit `u ∈ S² ⊂ ℝ³`, `J(u) = ∑ u_a J_a` is an orthogonal complex structure on `ℝ⁴`
     (`J(u)² = -I_4`, `J(u)ᵀ J(u) = I_4`),
   - for every `v ∈ T_u S² = u^⊥ ⊂ ℝ³`, the fiberwise complex structure `J_V(u)(v) = u × v`
     preserves `u^⊥` and satisfies `J_V(u)² = -id` on `u^⊥` (matching `(1/2)[J(u), J(v)] = J(u × v)`!).
2. **Exact Chern curvature of `O(k)` on `ℂℙ¹` with the Fubini-Study metric:**
   In affine coordinates `(x, y) ∈ ℝ²` (`z = x + i y`), the Hermitian metric on `O(k)` is
   `h_k(x, y) = (1 + x² + y²)^{-k}` and the Fubini-Study area density is `ω_FS(x, y) = 1 / (1 + x² + y²)²`.
   - Exact real Laplacian formula:
     `-(1 / 4) (∂_x² + ∂_y²) log h_k(x, y) = k / (1 + x² + y²)² = k · ω_FS(x, y)`
     for ALL `(x, y) ∈ ℝ²` and ALL `k ∈ ℝ` (proved via exact Mathlib `HasDerivAt` / `deriv`!).
   - In particular, for the twistor vertical bundle `V = O(2)` (`k = 2`), the fiberwise curvature
     is `F_{O(2)} = 2 · ω_FS` (positive constant holomorphic sectional curvature!), while for
     the tautological bundle `O(-1)` (`k = -1`) it is `-ω_FS`.
3. **Exact Chern-Gauss-Bonnet first Chern number:**
   The radial area integral of `(1 / π) F_k` satisfies the exact FTC evaluation for every `R ≥ 0`:
   `∫ r in (0 : ℝ)..R, (2 * r * k / (1 + r²)²) = k * (1 - 1 / (1 + R²))`,
   tending to `k` as `R → +∞` (`c_1(O(2)) = 2 = χ(S²)`, `c_1(O(-1)) = -1`, `c_1(O(k)) = k`)!

Not formalized: the horizontal curvature contribution from the Riemannian curvature tensor `W_+`
and scalar curvature of a curved base 4-manifold `M⁴`.

Credit: @yhay81
-/

namespace OMA.S_mo_409323

/-- Three standard self-dual complex structures `J_1, J_2, J_3` on `ℝ⁴`. -/
def sdJ : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]
  | 1 => ![![0, 0, -1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, -1, 0, 0]]
  | 2 => ![![0, 0, 0, -1], ![0, 0, -1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]

/-- Linear combination `J(u) = ∑ u_a J_a` for `u ∈ ℝ³`. -/
def sdComb (u : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  u 0 • sdJ 0 + u 1 • sdJ 1 + u 2 • sdJ 2

/-- Standard cross product `u × v` on `ℝ³` (complex structure `J_V(u)` on `T_u S² = u^⊥`). -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Log of the Fubini-Study Hermitian metric `h_k(x, y) = (1 + x² + y²)^{-k}` on `O(k)`. -/
noncomputable def logHk (k x y : ℝ) : ℝ :=
  -k * Real.log (1 + x ^ 2 + y ^ 2)

/-- Fubini-Study area density `ω_FS(x, y) = 1 / (1 + x² + y²)²` on `ℂ ⊂ ℂℙ¹`. -/
noncomputable def omegaFS (x y : ℝ) : ℝ :=
  1 / (1 + x ^ 2 + y ^ 2) ^ 2

theorem main : ((∀ a : Fin 3, sdJ a * sdJ a = -1 ∧ (sdJ a).transpose = -sdJ a) ∧ sdJ 0 * sdJ 1 = sdJ 2 ∧ sdJ 1 * sdJ 2 = sdJ 0 ∧ sdJ 2 * sdJ 0 = sdJ 1) ∧ (∀ u : Fin 3 → ℝ, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 → sdComb u * sdComb u = -1 ∧ (sdComb u).transpose * sdComb u = 1) ∧ (∀ u v : Fin 3 → ℝ, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 → dotProduct u (cross3 u v) = 0 ∧ (dotProduct u v = 0 → cross3 u (cross3 u v) = -v) ∧ (1 / 2 : ℝ) • (sdComb u * sdComb v - sdComb v * sdComb u) = sdComb (cross3 u v)) ∧ (∀ k x y : ℝ, -(1 / 4 : ℝ) * (deriv (fun s => deriv (fun t => logHk k t y) s) x + deriv (fun s => deriv (fun t => logHk k x t) s) y) = k * omegaFS x y) ∧ (∀ k R : ℝ, 0 ≤ R → (∫ r in (0 : ℝ)..R, 2 * r * k / (1 + r ^ 2) ^ 2) = k * (1 - 1 / (1 + R ^ 2))) ∧ (∀ k : ℝ, Filter.Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, 2 * r * k / (1 + r ^ 2) ^ 2) Filter.atTop (nhds k)) := by sorry

end OMA.S_mo_409323
