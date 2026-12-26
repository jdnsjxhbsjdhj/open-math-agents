import OMAStatements.S_mo_477879

/-!
Source: https://mathoverflow.net/questions/477879
Credit: @Kay0k1

Bridge between divergence-form elliptic operators with Dahlberg-Kenig-Pipher
(DKP) coefficients and non-divergence SDE/diffusion generators on domains.

For a uniformly elliptic matrix field A with ellipticity constants 0 < lam <= Lam
and partial derivatives dA(i, j) representing d_i A_{ij}:
1. The divergence-form operator -div(A grad u) equals the non-divergence
   diffusion generator -(sum_{i,j} A_{ij} d^2_{ij} u + sum_j b_j d_j u)
   with drift b_j = sum_i d_i A_{ij}.
2. Under the DKP pointwise gradient bound |d_i A_{ij}(x)| <= C / dist(x),
   the drift satisfies |b_j(x)| <= n * C / dist(x), blowing up at most like
   1/dist(x, boundary) while remaining uniformly bounded by n * C / eps on
   every interior region dist(x) >= eps > 0.
3. The associated symmetric Dirichlet form (1/2)*(A + A^T) preserves the exact
   quadratic form and uniform ellipticity bounds lam*||xi||^2 <= <A xi, xi> <= Lam*||xi||^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_477879.main := by
  intro n lam Lam C A dA du d2u _ _ hC hell
  dsimp only
  have hsym : ∀ ξ : Fin n → ℝ,
      ∑ i, ∑ j, (A i j + A j i) / 2 * ξ i * ξ j = ∑ i, ∑ j, A i j * ξ i * ξ j := by
    intro ξ
    have hsplit : ∀ i j, (A i j + A j i) / 2 * ξ i * ξ j =
        (A i j * ξ i * ξ j) / 2 + (A j i * ξ j * ξ i) / 2 := by
      intro i j; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ i, ∑ j, A j i * ξ j * ξ i / 2) = ∑ i, ∑ j, A i j * ξ i * ξ j / 2 :=
      Finset.sum_comm
    rw [hswap]
    simp_rw [← Finset.sum_div]
    ring
  have hdrift : ∀ δ : ℝ, 0 < δ → (∀ i j, |dA i j| ≤ C / δ) →
      ∀ j, |∑ i, dA i j| ≤ (n : ℝ) * C / δ := by
    intro δ _ hbd j
    calc |∑ i : Fin n, dA i j|
        ≤ ∑ i : Fin n, |dA i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, C / δ := Finset.sum_le_sum (fun i _ => hbd i j)
      _ = (n : ℝ) * (C / δ) := by simp
      _ = (n : ℝ) * C / δ := by ring
  refine ⟨?_, hsym, ?_, hdrift, ?_⟩
  · congr 1
    simp_rw [Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  · intro ξ
    rw [hsym ξ]
    exact hell ξ
  · intro δ ε hε hεd hbd j
    have hδ : 0 < δ := lt_of_lt_of_le hε hεd
    calc |∑ i : Fin n, dA i j|
        ≤ (n : ℝ) * C / δ := hdrift δ hδ hbd j
      _ ≤ (n : ℝ) * C / ε := by
          gcongr
