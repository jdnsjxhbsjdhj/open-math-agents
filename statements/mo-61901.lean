import Mathlib

/-!
# Geometric Bounds on the First Eigenvalue of the Hodge–Laplace Operator on Forms

Source: https://mathoverflow.net/questions/61901

We formalize four fundamental results governing the spectrum of the Hodge Laplacian
$\Delta = d d^* + d^* d$ on differential forms:
1. **Pointwise Gallot–Meyer Tensor Inequality**: for every $n \ge 1$ and $A \in M_n(\mathbb{R})$
   (representing $\nabla\omega$ in an orthonormal frame),
   $\sum_{i,j} A_{ij}^2 \ge \frac{1}{n}(\sum_i A_{ii})^2 + \frac{1}{4}\sum_{i,j}(A_{ij} - A_{ji})^2$,
   with equality iff the symmetric part of $A$ is a scalar multiple of the identity.
2. **Bochner–Weitzenböck–Gallot–Meyer Lower Bounds on 1-Forms**: for $n \ge 2$ and Ricci lower
   bound $(n-1)\kappa$, every eigenvalue $\lambda$ of $\Delta_1$ satisfies $\lambda \ge n\kappa$
   (sharp Lichnerowicz–Gallot–Meyer bound), and every co-closed eigen-1-form satisfies
   $\lambda \ge 2(n-1)\kappa$ (sharp Gallot–Meyer bound).
3. **Exact Hodge–Laplace Spectrum and Sharp Two-Sided Diameter Estimate on Flat Tori**:
   on any $n$-dimensional rectangular flat torus $T^n_L$ ($L_j > 0$), the first nonzero
   eigenvalue on $p$-forms is $\lambda_1 = 4\pi^2 / (\max_j L_j)^2$, satisfying the sharp
   Yau-type estimate $\pi^2 / D^2 \le \lambda_1 \le n\pi^2 / D^2$ in terms of the diameter
   $D = \frac{1}{2}\sqrt{\sum_j L_j^2}$, with equality on square tori and uniform lower
   bound $\lambda_1 = 4\pi^2$ under volume-collapsing degenerations with bounded diameter.
4. **Hodge Theorem and Exact Spectral Inheritance on Cochain Complexes**:
   for any finite-dimensional real inner product cochain complex $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$
   with $d_1 \circ d_0 = 0$, the Hodge Laplacian $\Delta_1 = d_0 d_0^* + d_1^* d_1$ is
   positive semidefinite with $\ker \Delta_1 = \ker d_0^* \cap \ker d_1$, $\operatorname{im} d_0 \perp \operatorname{im} d_1^*$,
   and every nonzero eigenvalue $\lambda > 0$ of $\Delta_0 = d_0^* d_0$ on $0$-forms is also
   an eigenvalue of $\Delta_1$ on closed $1$-forms.
-/

open scoped RealInnerProductSpace

namespace OMA.S_mo_61901

/-- Fourier mode eigenvalue of the Hodge Laplacian on a flat rectangular torus $T^n_L$. -/
noncomputable def torusEig {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) : ℝ :=
  4 * Real.pi ^ 2 * ∑ j : Fin n, ((k j : ℝ) ^ 2 / (L j) ^ 2)

/-- Diameter of the flat rectangular torus $T^n_L = \prod_{j=1}^n (\mathbb{R}/L_j\mathbb{Z})$. -/
noncomputable def torusDiam {n : ℕ} (L : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (∑ j : Fin n, (L j) ^ 2)

/-- Maximum side length of $T^n_L$ for $n > 0$. -/
noncomputable def torusMaxSide {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) : ℝ := by
  classical
  exact (Finset.univ.image L).max' (Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩)

/-- First nonzero Hodge–Laplace eigenvalue on $p$-forms on $T^n_L$. -/
noncomputable def torusFirstEig {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) : ℝ :=
  4 * Real.pi ^ 2 / (torusMaxSide hn L) ^ 2

theorem main :
    -- Part 1: Pointwise Gallot-Meyer tensor inequality with equality characterization
    (∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) ≥
        (1 / (n : ℝ)) * (∑ i : Fin n, A i i) ^ 2 +
        (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (A i j - A j i) ^ 2) ∧
      ((∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) =
        (1 / (n : ℝ)) * (∑ i : Fin n, A i i) ^ 2 +
        (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (A i j - A j i) ^ 2) ↔
        ∀ i j : Fin n, A i j + A j i =
          if i = j then (2 / (n : ℝ)) * (∑ m : Fin n, A m m) else 0)) ∧
    -- Part 2: Bochner-Weitzenböck-Gallot-Meyer lower bounds on 1-forms
    (∀ (n : ℕ), 2 ≤ n → ∀ (κ lam N E_d E_dstar E_nabla E_ric : ℝ),
      0 < N → 0 ≤ E_d → 0 ≤ E_dstar →
      lam * N = E_d + E_dstar →
      E_d + E_dstar = E_nabla + E_ric →
      E_nabla ≥ (1 / (n : ℝ)) * E_dstar + (1 / 2 : ℝ) * E_d →
      E_ric ≥ ((n : ℝ) - 1) * κ * N →
      lam ≥ (n : ℝ) * κ ∧ (E_dstar = 0 → lam ≥ 2 * ((n : ℝ) - 1) * κ)) ∧
    -- Part 3: Exact flat torus spectrum, sharp two-sided Yau-type diameter bound, and volume-collapse stability
    (∀ (n : ℕ) (hn : 0 < n) (L : Fin n → ℝ), (∀ j, 0 < L j) →
      (∀ k : Fin n → ℤ, k ≠ 0 → torusFirstEig hn L ≤ torusEig L k) ∧
      (∃ k : Fin n → ℤ, k ≠ 0 ∧ torusEig L k = torusFirstEig hn L) ∧
      Real.pi ^ 2 / (torusDiam L) ^ 2 ≤ torusFirstEig hn L ∧
      torusFirstEig hn L ≤ (n : ℝ) * Real.pi ^ 2 / (torusDiam L) ^ 2) ∧
    (∀ (n : ℕ) (hn : 0 < n) (c : ℝ), 0 < c →
      torusFirstEig hn (fun _ : Fin n => c) =
        (n : ℝ) * Real.pi ^ 2 / (torusDiam (fun _ : Fin n => c)) ^ 2) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let L : Fin n → ℝ := fun j => if j.val = 0 then 1 else ε
      torusFirstEig (by omega : 0 < n) L = 4 * Real.pi ^ 2 ∧
      (∏ j : Fin n, L j) = ε ^ (n - 1)) ∧
    -- Part 4: Finite-dimensional Hodge theorem and exact spectral inheritance (λ_{1,1} ≤ λ_{1,0})
    (∀ (C₀ C₁ C₂ : Type)
      [NormedAddCommGroup C₀] [InnerProductSpace ℝ C₀] [FiniteDimensional ℝ C₀]
      [NormedAddCommGroup C₁] [InnerProductSpace ℝ C₁] [FiniteDimensional ℝ C₁]
      [NormedAddCommGroup C₂] [InnerProductSpace ℝ C₂] [FiniteDimensional ℝ C₂]
      (d₀ : C₀ →ₗ[ℝ] C₁) (d₁ : C₁ →ₗ[ℝ] C₂),
      d₁.comp d₀ = 0 →
      let Δ₀ : C₀ →ₗ[ℝ] C₀ := (LinearMap.adjoint d₀).comp d₀
      let Δ₁ : C₁ →ₗ[ℝ] C₁ := d₀.comp (LinearMap.adjoint d₀) + (LinearMap.adjoint d₁).comp d₁
      (∀ ω : C₁, ⟪Δ₁ ω, ω⟫ = ‖LinearMap.adjoint d₀ ω‖ ^ 2 + ‖d₁ ω‖ ^ 2) ∧
      (∀ ω : C₁, Δ₁ ω = 0 ↔ LinearMap.adjoint d₀ ω = 0 ∧ d₁ ω = 0) ∧
      (∀ (f : C₀) (g : C₂), ⟪d₀ f, LinearMap.adjoint d₁ g⟫ = 0) ∧
      (∀ (lam : ℝ), 0 < lam → (∃ f : C₀, f ≠ 0 ∧ Δ₀ f = lam • f) →
        ∃ ω : C₁, ω ≠ 0 ∧ Δ₁ ω = lam • ω ∧ d₁ ω = 0)) := by
  sorry

end OMA.S_mo_61901
