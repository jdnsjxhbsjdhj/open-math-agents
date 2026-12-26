import Mathlib

/-!
# Fusion rules from depth-2 convolution and the `A_n` Jones-Wenzl / Chebyshev fusion ring

Source: https://mathoverflow.net/q/191589
- Question body: for an irreducible finite-index depth-`n` subfactor with planar algebra `P`
  and principal-graph bimodules `(B_i)` with minimal central projections `p_i ∈ P_{2m,+}`,
  asks for a planar tangle `T : P_{2m,+} ⊗ P_{2m,+} → P_{2m,+}` satisfying
  `T(p_i ⊗ p_j) = ∑_k n_{ij}^k p_k`, noting that for depth `n = 2` such a `T` exists as the
  coproduct. Comment 0 notes the `A_n` example with Jones-Wenzl projections on `0, ..., n - 1`
  strings.

Conventions:
- Part 1 (Depth-2 finite-group convolution): for any finite group `G` and commutative ring `k`,
  on `G → k` with minimal central idempotents `p_g = Pi.single g 1` (pairwise orthogonal and
  summing to `1`), we define the convolution bilinear map `conv : (G → k) ⊗[k] (G → k) →ₗ[k] (G → k)`
  by `(conv (f ⊗ g))(x) = ∑_{a : G} f a * g (a⁻¹ * x)`, and state `conv (p_g ⊗ₜ p_h) = p_{g * h}`,
  unit `p_1`, associativity, and Frobenius reciprocity for the fusion coefficients
  `n_{g,h}^x = if g * h = x then 1 else 0`.
- Part 2 (`A_n` Jones-Wenzl / Chebyshev fusion ring): we define the Chebyshev polynomials of
  the second kind `chebU : ℕ → Polynomial ℤ` by `U_0 = 1`, `U_1 = X`, `U_{k+2} = X * U_{k+1} - U_k`.
  We prove:
  1. Each `chebU k` is monic of degree `k`, and the `A_∞` Clebsch-Gordan / Jones-Wenzl fusion
     rule `U_i * U_j = ∑_{r=0}^{min i j} U_{i + j - 2r}` holds for all `i, j : ℕ`.
  2. For every `n ≥ 1`, the quotient `AnFusion n := Polynomial ℤ ⧸ Ideal.span {chebU n}` has
     `ℤ`-basis given by the classes `[U_0], ..., [U_{n-1}]` (i.e. `AnFusion n ≃ₗ[ℤ] (Fin n → ℤ)`),
     and satisfies the exact truncated `A_n` (`SU(2)_{n-1}`) fusion rule: for all `i, j < n`,
     `[U_i] * [U_j] = ∑_{k : Fin n} (if |i - j| ≤ k ∧ k ≤ min (i + j) (2n - 2 - i - j) ∧ (i + j + k) % 2 = 0 then 1 else 0) • [U_k]`.
  3. Explicit Frobenius reciprocity `N(n, i, j, k) = N(n, i, k, j) = N(n, j, k, i)` and
     nonnegativity `N(n, i, j, k) ∈ {0, 1}`, plus the explicit `A_4` Fibonacci subring relation
     `[U_2] * [U_2] = [U_2] + [U_0]`.
- Not stated: existence or non-existence of a single planar tangle `T : P_{2m,+} ⊗ P_{2m,+} → P_{2m,+}`
  encoding fusion rules for an arbitrary finite-depth subfactor.

Credit: @yhay81
-/

namespace OMA.S_mo_191589

open scoped TensorProduct

/-- Minimal central projection `δ_g` in `G → k`. -/
def deltaProj {G k : Type} [DecidableEq G] [CommRing k] (g : G) : G → k :=
  Pi.single g 1

/-- Convolution product on `G → k` encoding depth-2 group fusion rules. -/
def groupConv {G k : Type} [Fintype G] [Group G] [CommRing k] :
    (G → k) →ₗ[k] (G → k) →ₗ[k] (G → k) :=
  { toFun := fun f =>
      { toFun := fun g x => ∑ a : G, f a * g (a⁻¹ * x)
        map_add' := fun g1 g2 => funext fun x => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c g => funext fun x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring }
    map_add' := fun f1 f2 => LinearMap.ext fun g => funext fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
        add_mul, Finset.sum_add_distrib]
    map_smul' := fun c f => LinearMap.ext fun g => funext fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring }

/-- Chebyshev polynomials of the second kind (rescaled): `U_0 = 1, U_1 = X, U_{k+2} = X U_{k+1} - U_k`. -/
noncomputable def chebU : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 => Polynomial.X * chebU (k + 1) - chebU k

/-- The `A_n` fusion ring `ℤ[X] / (U_n(X))` (with `n` simple objects `0, ..., n - 1`). -/
abbrev AnFusion (n : ℕ) := Polynomial ℤ ⧸ Ideal.span ({chebU n} : Set (Polynomial ℤ))

/-- Truncated `A_n` (`SU(2)_{n-1}`) fusion coefficient `N_{i,j}^k ∈ {0, 1}`. -/
def anFusionCoeff (n i j k : ℕ) : ℕ :=
  if i ≤ j + k ∧ j ≤ i + k ∧ k ≤ i + j ∧ i + j + k < 2 * n - 1 ∧ (i + j + k) % 2 = 0
  then 1 else 0

/-- Depth-2 finite-group convolution fusion rule, `A_∞` Jones-Wenzl/Chebyshev Clebsch-Gordan
rule, exact `ℤ`-basis and truncated `A_n` fusion rule on `ℤ[X]/(U_n)`, Frobenius reciprocity,
and the `A_4` Fibonacci relation `[U_2]^2 = [U_2] + [U_0]`. -/
theorem main : (∀ (G k : Type) [Fintype G] [Group G] [DecidableEq G] [CommRing k], (∀ g h : G, deltaProj (k := k) g * deltaProj h = if g = h then deltaProj g else 0) ∧ (∑ g : G, deltaProj (k := k) g = 1) ∧ (∀ g h : G, groupConv (deltaProj (k := k) g) (deltaProj h) = deltaProj (g * h)) ∧ (∀ f g h : G → k, groupConv (groupConv f g) h = groupConv f (groupConv g h)) ∧ (∀ f : G → k, groupConv (deltaProj 1) f = f ∧ groupConv f (deltaProj 1) = f) ∧ (∀ g h x : G, ((if g * h = x then (1 : ℕ) else 0) = if g⁻¹ * x = h then 1 else 0) ∧ ((if g * h = x then (1 : ℕ) else 0) = if x * h⁻¹ = g then 1 else 0))) ∧ ((∀ k : ℕ, (chebU k).Monic ∧ (chebU k).natDegree = k) ∧ (∀ i j : ℕ, chebU i * chebU j = ∑ r ∈ Finset.range (min i j + 1), chebU (i + j - 2 * r)) ∧ (∀ n : ℕ, 1 ≤ n → let q := Ideal.Quotient.mk (Ideal.span ({chebU n} : Set (Polynomial ℤ))); (∃ e : AnFusion n ≃ₗ[ℤ] (Fin n → ℤ), ∀ i : Fin n, e.symm (Pi.single i 1) = q (chebU i.val)) ∧ (∀ i j : Fin n, q (chebU i.val) * q (chebU j.val) = ∑ k : Fin n, (anFusionCoeff n i.val j.val k.val : ℤ) • q (chebU k.val)) ∧ (∀ i j k : ℕ, anFusionCoeff n i j k = anFusionCoeff n i k j ∧ anFusionCoeff n i j k = anFusionCoeff n j k i)) ∧ (let q := Ideal.Quotient.mk (Ideal.span ({chebU 4} : Set (Polynomial ℤ))); q (chebU 2) * q (chebU 2) = q (chebU 2) + q (chebU 0))) := by sorry

end OMA.S_mo_191589
