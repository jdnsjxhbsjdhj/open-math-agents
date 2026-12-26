import Mathlib

/-!
# Independence of the critical relative-arbitrage horizon from the upper eigenvalue bound

Source: https://arxiv.org/abs/2512.17702
(Yumeng Lai, Mykhaylo Shkolnikov, and H. Mete Soner, Relative arbitrage with bounded volatility,
December 2025, Theorem 1.1, Remark 1.1(d), and Definition 3.1)
Credit: @TurtlesMaster1

For integers `n ≥ 4`, `2 ≤ k ≤ n - 2`, `L ≥ 1`, and a compact convex set `K ⊂ ℝ^n` with nonempty
interior, the critical relative-arbitrage horizon `v_L(x) = sup_{P ∈ 𝒫^L_x} ess inf_P τ_K` is
characterized unconditionally by Theorem 1.1 of Lai, Shkolnikov, and Soner (arXiv:2512.17702) as
the unique bounded upper semicontinuous viscosity solution of the fully nonlinear elliptic PDE
`F_L(∇v, ∇²v) = 1` on `K` with zero boundary condition (Definition 3.1), where for `p ∈ ℝ^n` and
symmetric `M ∈ 𝕊^n`,
`F_L(p, M) = inf { -(1/2) tr(M a) : a ⪰ 0, a p = 0, λ_{(n-k)}(a) ≥ 1, λ_{(1)}(a) ≤ L }`.
(Every compact convex `K` with nonempty interior `x₀ ∈ interior K` satisfies the uniqueness
dilation hypothesis `K ⊂ interior (x₀ + ι(K - x₀))` of Theorem 1.1.)

Using Courant-Fischer, for a symmetric positive semidefinite `n × n` matrix `a`, `λ_{(1)}(a) ≤ L`
is equivalent to `⟨v, a v⟩ ≤ L ⟨v, v⟩` for all `v ∈ ℝ^n`, and `λ_{(n-k)}(a) ≥ 1` (at least `n - k`
eigenvalues `≥ 1`) is equivalent to the existence of an `(n - k)`-dimensional subspace `W ≤ ℝ^n`
on which `⟨v, v⟩ ≤ ⟨v, a v⟩`.

The problem asks whether `v_L(x) = v_1(x)` for all `n ≥ 4`, `2 ≤ k ≤ n - 2`, `L ≥ 1`, every
compact convex `K ⊂ ℝ^n` with nonempty interior, and every `x ∈ K`. (Although Theorem 1.1 and
Remark 1.1(d) of arXiv:2512.17702 apply to `n ≥ 2` and `1 ≤ k ≤ n - 1`, the Left to Solve problem
restricts to the middle range `n ≥ 4`, `2 ≤ k ≤ n - 2`, since the endpoint cases `k = 1` and
`k = n - 1` reduce to quasi-concavity / mean curvature flow convexity preservation and identical
PDEs respectively.) By Theorem 1.1 (existence and uniqueness), this is equivalent to equality on
`K` of the bounded upper semicontinuous viscosity solutions `vL` of `F_L(∇v, ∇²v) = 1` and `v1`
of `F_1(∇v, ∇²v) = 1` with zero boundary condition.
-/

namespace OMA.S_finance_relative_arbitrage_eigenvalue_bound

/-- The PDE nonlinearity `F_L(p, M)` of Equation (1.9) / (3.1) in arXiv:2512.17702. -/
noncomputable def pdeF (n k : ℕ) (L : ℝ) (p : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ a : Matrix (Fin n) (Fin n) ℝ,
    a.transpose = a ∧
    (∀ v : Fin n → ℝ, 0 ≤ dotProduct v (a.mulVec v)) ∧
    a.mulVec p = 0 ∧
    (∃ W : Submodule ℝ (Fin n → ℝ),
      Module.finrank ℝ W = n - k ∧
      ∀ v ∈ W, dotProduct v v ≤ dotProduct v (a.mulVec v)) ∧
    (∀ v : Fin n → ℝ, dotProduct v (a.mulVec v) ≤ L * dotProduct v v) ∧
    r = -(1 / 2 : ℝ) * (M * a).trace}

/-- Lower semicontinuous envelope `F_{L,*}(p, M)` on `ℝ^n × 𝕊^n`. -/
noncomputable def pdeFLower (n k : ℕ) (L : ℝ) (p : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {m : ℝ | ∃ ε : ℝ, 0 < ε ∧
    m = sInf {r : ℝ | ∃ (p' : Fin n → ℝ) (M' : Matrix (Fin n) (Fin n) ℝ),
      M'.transpose = M' ∧
      (∀ i : Fin n, |p' i - p i| < ε) ∧
      (∀ i j : Fin n, |M' i j - M i j| < ε) ∧
      r = pdeF n k L p' M'}}

/-- Upper semicontinuous envelope `F_L^*(p, M)` on `ℝ^n × 𝕊^n`. -/
noncomputable def pdeFUpper (n k : ℕ) (L : ℝ) (p : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {m : ℝ | ∃ ε : ℝ, 0 < ε ∧
    m = sSup {r : ℝ | ∃ (p' : Fin n → ℝ) (M' : Matrix (Fin n) (Fin n) ℝ),
      M'.transpose = M' ∧
      (∀ i : Fin n, |p' i - p i| < ε) ∧
      (∀ i j : Fin n, |M' i j - M i j| < ε) ∧
      r = pdeF n k L p' M'}}

/-- Upper semicontinuous envelope `u^*(x)` of `u` on `K`. -/
noncomputable def uUpper {n : ℕ} (K : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  sInf {m : ℝ | ∃ ε : ℝ, 0 < ε ∧
    m = sSup {r : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ r = u y}}

/-- Lower semicontinuous envelope `u_*(x)` of `u` on `K`. -/
noncomputable def uLower {n : ℕ} (K : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  sSup {m : ℝ | ∃ ε : ℝ, 0 < ε ∧
    m = sInf {r : ℝ | ∃ y ∈ K, (∀ i : Fin n, |y i - x i| < ε) ∧ r = u y}}

/-- Gradient `∇φ(x)` of a `C²` test function `φ : ℝ^n → ℝ`. -/
noncomputable def grad {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => fderiv ℝ φ x (Pi.single i (1 : ℝ))

/-- Hessian matrix `∇²φ(x)` of a `C²` test function `φ : ℝ^n → ℝ`. -/
noncomputable def hess {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ (fun y => grad φ y j) x (Pi.single i (1 : ℝ))

/-- `u` is a bounded upper semicontinuous viscosity solution of `F_L(∇u, ∇²u) = 1` on `K` with
zero boundary condition (Definition 3.1 of arXiv:2512.17702). -/
def IsViscSol (n k : ℕ) (L : ℝ) (K : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) : Prop :=
  (∃ B : ℝ, ∀ x ∈ K, |u x| ≤ B) ∧
  (∀ x ∈ K, uUpper K u x = u x) ∧
  (∀ x ∈ K, (x ∈ interior K ∨ (x ∈ frontier K ∧ 0 < uUpper K u x)) →
    ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 φ →
      (∀ y ∈ K, uUpper K u y - φ y ≤ uUpper K u x - φ x) →
      pdeFLower n k L (grad φ x) (hess φ x) ≤ 1) ∧
  (∀ x ∈ K, (x ∈ interior K ∨ (x ∈ frontier K ∧ uLower K u x < 0)) →
    ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 φ →
      (∀ y ∈ K, uLower K u x - φ x ≤ uLower K u y - φ y) →
      1 ≤ pdeFUpper n k L (grad φ x) (hess φ x))

/-- Conjecture (Remark 1.1(d) of Lai, Shkolnikov, and Soner, arXiv:2512.17702): for all
`n ≥ 4`, `2 ≤ k ≤ n - 2`, `L ≥ 1`, and every compact convex `K ⊂ ℝ^n` with nonempty interior,
the critical horizon `v_L` equals `v_1` on `K`. -/
theorem main :
    ∀ (n k : ℕ), 4 ≤ n → 2 ≤ k → k ≤ n - 2 →
      ∀ (L : ℝ), 1 ≤ L →
        ∀ (K : Set (Fin n → ℝ)),
          IsCompact K → Convex ℝ K → (interior K).Nonempty →
          ∀ (vL v1 : (Fin n → ℝ) → ℝ),
            IsViscSol n k L K vL →
            IsViscSol n k 1 K v1 →
            ∀ x ∈ K, vL x = v1 x := by
  sorry

end OMA.S_finance_relative_arbitrage_eigenvalue_bound
