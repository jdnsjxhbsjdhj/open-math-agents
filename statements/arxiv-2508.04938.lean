import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cusp-location uniqueness for perfect t-embeddings of doubly periodic Aztec diamonds

In *Perfect t-embeddings of doubly periodic Aztec diamonds* (arXiv:2508.04938, Section 5.5,
Remark 5.23, together with Corollary 5.21 and Equations (5.25) and (5.29)), Tomas Berggren,
Matthew Nicoletti, and Marianna Russkikh express the scaling-limit maximal t-surface of the
Aztec diamond with maximal-genus `(2 x ell)`-periodic edge weights (Definition 2.6, genus
`g = ell - 1`) in terms of the Riemann surface `R` with marked angles `p_0, p_infty, q_0, q_infty`,
a positive boundary parameter `a > 0`, and the torus shift parameter `t` in `R^g / Z^g` (which
encodes the shift in the discrete Gaussian fluctuation component). Noting that `a` is determined
by the four boundary vertices `P_{0,j}`, they conjecture that the `g` light-like cusp locations
`P_1, ..., P_g` in `C x C` uniquely determine the parameter `t` modulo `Z^g`.
-/

namespace OMA.S_arxiv_2508_04938

/-- Positive `(2 x ell)`-periodic Aztec diamond edge weights as in Definition 2.6 of
arXiv:2508.04938: `ell >= 2`, `alpha_i > 0`, `beta_i > 0`, and equal products across a period. -/
def IsTwoByEllWeights (ell : ℕ) (alpha beta : Fin ell → ℝ) : Prop :=
  2 ≤ ell ∧ (∀ i : Fin ell, 0 < alpha i) ∧ (∀ i : Fin ell, 0 < beta i) ∧
    (∏ i : Fin ell, alpha i) = ∏ i : Fin ell, beta i

/-- Odd-column `2 x 2` Kasteleyn transfer factor `phi_{2i-1}(z)` of Remark 3.2. -/
noncomputable def phiOdd (c : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p q : Fin 2 =>
    if p.1 = 0 then (if q.1 = 0 then 1 else (c : ℂ)⁻¹ * z⁻¹)
    else (if q.1 = 0 then (c : ℂ) else 1)

/-- Even-column `2 x 2` Kasteleyn transfer factor `phi_{2i}(z)` of Remark 3.2. -/
noncomputable def phiEven (c : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 - z⁻¹)⁻¹ • phiOdd c z

/-- Full-period `2 x 2` transfer matrix `Phi(z) = prod_{m=1}^{2*ell} phi_m(z)`. -/
noncomputable def transferMatrix (ell : ℕ) (alpha beta : Fin ell → ℝ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.finRange ell).map fun i : Fin ell => phiOdd (alpha i) z * phiEven (beta i) z).prod

/-- Maximal-genus (`g = ell - 1`) spectral branch configuration `x_0 < ... < x_{2g-1} < 0` for
`(2 x ell)`-periodic weights: the discriminant of `det(Phi(z) - w I) = 0` factors with `2g`
simple negative real roots defining the compact ovals `A_m` over `[x_{2m}, x_{2m+1}]` and `A_0`
over `[0, infty]`. -/
def IsMaximalGenusBranchConfig (ell : ℕ) (alpha beta : Fin ell → ℝ)
    (x : Fin (2 * (ell - 1)) → ℝ) : Prop :=
  IsTwoByEllWeights ell alpha beta ∧ StrictMono x ∧ (∀ k : Fin (2 * (ell - 1)), x k < 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      ((z - 1) ^ ell * (transferMatrix ell alpha beta z).trace) ^ 2 - 4 * (z - 1) ^ (2 * ell) =
        (c : ℂ) * z * ∏ k : Fin (2 * (ell - 1)), (z - (x k : ℂ))

/-- Trigonometric parametrization of the `m`-th compact real oval `[x_{2m}, x_{2m+1}]`. -/
noncomputable def ovalPoint {g : ℕ} (x : Fin (2 * g) → ℝ) (m : Fin g) (φ : ℝ) : ℝ :=
  let a := x ⟨2 * m.1, Nat.mul_lt_mul_of_pos_left m.2 Nat.two_pos⟩
  let b := x ⟨2 * m.1 + 1,
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * m.1 + 1))
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt m.2))⟩
  (a + b) / 2 + (b - a) / 2 * Real.cos φ

/-- Desingularized positive radical factor on the `m`-th compact real oval `[x_{2m}, x_{2m+1}]`. -/
noncomputable def ovalWeight {g : ℕ} (x : Fin (2 * g) → ℝ) (m : Fin g) (φ : ℝ) : ℝ :=
  let z := ovalPoint x m φ
  Real.sqrt (|z| * ∏ k : Fin (2 * g),
    if k.1 = 2 * m.1 ∨ k.1 = 2 * m.1 + 1 then 1 else |z - x k|)

/-- Unnormalized `A`-period matrix `A_{j,k} = int_{A_j} z^k dz / Y` of the basis differentials. -/
noncomputable def rawAPeriodMatrix {g : ℕ} (x : Fin (2 * g) → ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun j k : Fin g =>
    (-1 : ℝ) ^ (g - j.1 + 1) * 2 *
      ∫ φ in (0 : ℝ)..Real.pi, (ovalPoint x j φ) ^ k.1 / ovalWeight x j φ

/-- Numerator polynomial `Q_i(z)` of the `i`-th canonical holomorphic differential `omega_i`
normalized by `int_{A_j} omega_i = delta_{i,j}`. -/
noncomputable def normPoly {g : ℕ} (x : Fin (2 * g) → ℝ) (i : Fin g) (z : ℝ) : ℝ :=
  ∑ k : Fin g, (rawAPeriodMatrix x)⁻¹ k i * z ^ k.1

/-- Trigonometric parametrization of the `r`-th finite branch cut (`[x_{2r+1}, x_{2r+2}]` for
`r + 1 < g`, and `[x_{2g-1}, 0]` for `r = g - 1`). -/
noncomputable def gapPoint {g : ℕ} (x : Fin (2 * g) → ℝ) (r : Fin g) (φ : ℝ) : ℝ :=
  let a := x ⟨2 * r.1 + 1,
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * r.1 + 1))
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt r.2))⟩
  let b : ℝ :=
    if h : r.1 + 1 < g then x ⟨2 * (r.1 + 1), Nat.mul_lt_mul_of_pos_left h Nat.two_pos⟩ else 0
  (a + b) / 2 + (b - a) / 2 * Real.cos φ

/-- Desingularized positive radical factor on the `r`-th finite branch cut. -/
noncomputable def gapWeight {g : ℕ} (x : Fin (2 * g) → ℝ) (r : Fin g) (φ : ℝ) : ℝ :=
  let z := gapPoint x r φ
  let zFac : ℝ := if r.1 + 1 < g then |z| else 1
  Real.sqrt (zFac * ∏ k : Fin (2 * g),
    if k.1 = 2 * r.1 + 1 ∨ (r.1 + 1 < g ∧ k.1 = 2 * (r.1 + 1)) then 1 else |z - x k|)

/-- Imaginary part `Sigma = -i B` of the canonical period matrix `B_{m,i} = int_{B_m} omega_i`. -/
noncomputable def imagPeriodMatrix {g : ℕ} (x : Fin (2 * g) → ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun m i : Fin g =>
    ∑ r : Fin g,
      if m.1 ≤ r.1 then
        (-1 : ℝ) ^ (g - 1 - r.1) * 2 *
          ∫ φ in (0 : ℝ)..Real.pi, normPoly x i (gapPoint x r φ) / gapWeight x r φ
      else 0

/-- Canonical purely imaginary Riemann period matrix `B = i Sigma` on the M-curve `R`. -/
noncomputable def periodMatrix {g : ℕ} (x : Fin (2 * g) → ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun m i : Fin g => Complex.I * (imagPeriodMatrix x m i : ℂ)

/-- Half-period Abel integral `int_{p_0}^{p_infty} omega_i` along the positive real oval `A_0`
oriented from `q_infty` through `p_0` and `q_0` to `p_infty` (via `z = tan(u)^2`). -/
noncomputable def abelHalfPeriod {g : ℕ} (x : Fin (2 * g) → ℝ) (i : Fin g) : ℝ :=
  ∫ u in (0 : ℝ)..(Real.pi / 2),
    normPoly x i (Real.tan u ^ 2) * (2 * (1 + Real.tan u ^ 2)) /
      Real.sqrt (∏ k : Fin (2 * g), (Real.tan u ^ 2 - x k))

/-- Positive-axis Abel displacement `u_i(q_0) - u_i(p_0) = -(u_i(q_infty) - u_i(p_0))` from `p_0`
over `z = 0` to `q_0` over `z = 1` along `A_{0,3}` (via `z = tan(u)^2`, `u in [0, pi / 4]`). -/
noncomputable def abelAngleShift {g : ℕ} (x : Fin (2 * g) → ℝ) (i : Fin g) : ℝ :=
  ∫ u in (0 : ℝ)..(Real.pi / 4),
    normPoly x i (Real.tan u ^ 2) * (2 * (1 + Real.tan u ^ 2)) /
      Real.sqrt (∏ k : Fin (2 * g), (Real.tan u ^ 2 - x k))

/-- Multidimensional Riemann theta function
`theta(z; B) = sum_{n in Z^g} exp(i * pi * (n^T B n + 2 n . z))`. -/
noncomputable def riemannTheta {g : ℕ} (B : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ,
    Complex.exp (Complex.I * (Real.pi : ℂ) *
      ((∑ j : Fin g, ∑ k : Fin g, (n j : ℂ) * B j k * (n k : ℂ)) +
        2 * ∑ j : Fin g, (n j : ℂ) * z j))

/-- Logarithmic partial derivative `(d / dz_k) log theta(z; B)` of the Riemann theta function. -/
noncomputable def thetaLogGrad {g : ℕ} (B : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (k : Fin g) : ℂ :=
  deriv (fun w : ℂ => riemannTheta B (Function.update z k w)) (z k) / riemannTheta B z

/-- Real torus point `v : Fin g -> R` embedded into `C^g`. -/
def realVec {g : ℕ} (v : Fin g → ℝ) : Fin g → ℂ :=
  fun k : Fin g => (v k : ℂ)

/-- Holomorphic `omega_k`-coefficient of the t-embedding differential `omega^Z` in Corollary 5.21,
with `u(p_0) - u(q_0) = -r`, `u(p_infty) - u(q_infty) = h + r`, `u(p_0) - u(q_infty) = r`, and
`u(p_infty) - u(q_0) = h - r`. -/
noncomputable def omegaZHolCoeff {g : ℕ} (x : Fin (2 * g) → ℝ) (a : ℝ) (t : Fin g → ℝ)
    (k : Fin g) : ℂ :=
  let B := periodMatrix x
  let h := abelHalfPeriod x
  let r := abelAngleShift x
  (Real.sqrt (a ^ 2 + 1) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) *
    ((a : ℂ) * thetaLogGrad B (realVec (fun j => t j + h j + r j)) k -
      (a : ℂ) * thetaLogGrad B (realVec (fun j => t j - r j)) k +
      Complex.I * thetaLogGrad B (realVec (fun j => t j + r j)) k -
      Complex.I * thetaLogGrad B (realVec (fun j => t j + h j - r j)) k)

/-- Holomorphic `omega_k`-coefficient of the origami differential `omega^vartheta` in
Corollary 5.21. -/
noncomputable def omegaThetaHolCoeff {g : ℕ} (x : Fin (2 * g) → ℝ) (a : ℝ) (t : Fin g → ℝ)
    (k : Fin g) : ℂ :=
  let B := periodMatrix x
  let h := abelHalfPeriod x
  let r := abelAngleShift x
  ((a : ℂ) + Complex.I) / (2 * (Real.pi : ℂ) * Complex.I) *
    ((a : ℂ) * thetaLogGrad B (realVec (fun j => t j - r j)) k +
      (a : ℂ) * thetaLogGrad B (realVec (fun j => t j + h j + r j)) k -
      2 * (a : ℂ) * thetaLogGrad B (realVec t) k -
      Complex.I * thetaLogGrad B (realVec (fun j => t j + r j)) k -
      Complex.I * thetaLogGrad B (realVec (fun j => t j + h j - r j)) k +
      2 * Complex.I * thetaLogGrad B (realVec t) k)

/-- The four boundary vertices `P_{0,1}, P_{0,2}, P_{0,3}, P_{0,4}` in `C x C` of the limiting
maximal t-surface (Equation (5.25) and Section 5.6 of arXiv:2508.04938). -/
noncomputable def boundaryPoint (a : ℝ) (j : Fin 4) : ℂ × ℂ :=
  if j.1 = 0 then (2 * (a : ℂ) * (Real.sqrt (a ^ 2 + 1) : ℂ), 0)
  else if j.1 = 1 then (((a : ℂ) - Complex.I) * (Real.sqrt (a ^ 2 + 1) : ℂ), -((a : ℂ) ^ 2 + 1))
  else if j.1 = 2 then (0, 0)
  else (((a : ℂ) + Complex.I) * (Real.sqrt (a ^ 2 + 1) : ℂ), -((a : ℂ) ^ 2 + 1))

/-- The `m`-th light-like cusp apex `P_m = (Z_m, vartheta_m)` in `C x C` corresponding to the gas
oval `A_m` (Equations (5.25) and (5.29), Corollary 5.21, and Riemann bilinear reciprocity along
`gamma_{q'} = -B_m`). -/
noncomputable def cuspLocation {g : ℕ} (x : Fin (2 * g) → ℝ) (a : ℝ) (t : Fin g → ℝ)
    (m : Fin g) : ℂ × ℂ :=
  let s : ℂ := (Real.sqrt (a ^ 2 + 1) : ℂ)
  let dq : ℂ := (-2 * abelAngleShift x m : ℝ)
  let dp : ℂ := (abelHalfPeriod x m : ℝ)
  let dTot : ℂ := (-abelHalfPeriod x m : ℝ)
  (2 * (a : ℂ) * s + s * ((a : ℂ) + Complex.I) * dq - s * ((a : ℂ) - Complex.I) * dp -
      ∑ k : Fin g, periodMatrix x m k * omegaZHolCoeff x a t k,
    ((a : ℂ) ^ 2 + 1) * dTot -
      ∑ k : Fin g, periodMatrix x m k * omegaThetaHolCoeff x a t k)

/-- Conjecture of Berggren, Nicoletti, and Russkikh (arXiv:2508.04938, Remark 5.23): for every
maximal-genus `(2 x ell)`-periodic Aztec diamond limiting maximal t-surface with parameter
`a > 0` and torus shift `t` in `R^{ell - 1} / Z^{ell - 1}`, the boundary vertices `P_{0,j}` and
cusp locations `P_m` uniquely determine `a` and `t` modulo `Z^{ell - 1}` (and, for fixed `a > 0`,
the cusp locations `P_m` alone uniquely determine `t` modulo `Z^{ell - 1}`). -/
theorem main :
    ∀ (ell : ℕ) (alpha beta : Fin ell → ℝ) (x : Fin (2 * (ell - 1)) → ℝ),
      IsMaximalGenusBranchConfig ell alpha beta x →
      ∀ (a₁ a₂ : ℝ), 0 < a₁ → 0 < a₂ →
      ∀ (t₁ t₂ : Fin (ell - 1) → ℝ),
        (∀ j : Fin 4, boundaryPoint a₁ j = boundaryPoint a₂ j) →
        (∀ m : Fin (ell - 1), cuspLocation x a₁ t₁ m = cuspLocation x a₂ t₂ m) →
        a₁ = a₂ ∧ ∀ k : Fin (ell - 1), ∃ n : ℤ, t₁ k - t₂ k = (n : ℝ) := by
  sorry

end OMA.S_arxiv_2508_04938
