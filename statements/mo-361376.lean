import Mathlib

/-!
# Airy kernel, Fredholm determinant convergence rates, and LIS bounds for Tracy–Widom

Source: https://mathoverflow.net/questions/361376

Formalizes the core analytic and combinatorial structures governing convergence rates to the
Tracy–Widom distribution `F_2(t) = det(I - A)`:
1. For any `C²` solution `u : ℝ → ℝ` of the Airy differential equation `u''(x) = x * u(x)`,
   the Airy kernel `A_u(x, y)` is symmetric, continuous on the diagonal (`lim_{y → x} A_u(x, y)
   = u'(x)² - x u(x)²`), satisfies the reproducing integral identity
   `A_u(x, y) - A_u(x + R, y + R) = ∫_0^R u(x + s) u(y + s) ds`, has monotonically decreasing
   diagonal, and is positive semidefinite whenever `A_u(x + R, y + R) → 0` as `R → ∞`.
2. Quantitative Fredholm determinant stability: for `m × m` real matrices `A, B`, the Leibniz
   row-sum bound `|det M| ≤ ∏ i, ∑ j, |M i j|` yields the Lipschitz perturbation bound
   `|det(I - K_n) - det(I - A)| ≤ m * M^(m - 1) * C * n^(-2/3)` whenever the finite-`n`
   discretized kernel `K_n` converges to `A` at rate `C * n^(-2/3)`.
3. Finite-`n` Longest Increasing Subsequence (LIS) bounds for permutations `σ ∈ S_n`
   (Baik–Deift–Johansson setting): the Erdős–Szekeres bound `lis σ * lds σ ≥ n` and the
   exact upper-tail counting bound `k! * |{σ ∈ S_n : lis σ ≥ k}| ≤ (n.choose k) * n!`.
-/

namespace OMA.S_mo_361376

/-- The Airy kernel associated to a function `u : ℝ → ℝ` and its derivative `u' : ℝ → ℝ`. -/
noncomputable def airyKernel (u u' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = y then u' x ^ 2 - x * u x ^ 2 else (u x * u' y - u' x * u y) / (x - y)

/-- The `ℓ¹` row-sum norm `max_i ∑_j |M i j|` bound predicate for an `m × m` real matrix. -/
def RowSumBounded {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (B : ℝ) : Prop :=
  ∀ i : Fin m, ∑ j : Fin m, |M i j| ≤ B

/-- Length of the longest increasing subsequence of a permutation `σ ∈ S_n`. -/
noncomputable def lis {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun (s : Finset (Fin n)) => StrictMonoOn σ (s : Set (Fin n)))).sup Finset.card

/-- Length of the longest decreasing subsequence of a permutation `σ ∈ S_n`. -/
noncomputable def lds {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun (s : Finset (Fin n)) => StrictAntiOn σ (s : Set (Fin n)))).sup Finset.card

theorem main :
    (∀ (u u' : ℝ → ℝ),
      (∀ x, HasDerivAt u (u' x) x) →
      (∀ x, HasDerivAt u' (x * u x) x) →
      (∀ x y, airyKernel u u' x y = airyKernel u u' y x) ∧
      (∀ x, Filter.Tendsto (fun y => airyKernel u u' x y) (nhds x)
        (nhds (airyKernel u u' x x))) ∧
      (∀ x y R : ℝ,
        airyKernel u u' x y - airyKernel u u' (x + R) (y + R) =
          ∫ s in (0 : ℝ)..R, u (x + s) * u (y + s)) ∧
      (∀ x R : ℝ, 0 ≤ R → airyKernel u u' (x + R) (x + R) ≤ airyKernel u u' x x) ∧
      ((∀ x y, Filter.Tendsto (fun R => airyKernel u u' (x + R) (y + R))
          Filter.atTop (nhds 0)) →
        ∀ (m : ℕ) (xs c : Fin m → ℝ),
          0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * airyKernel u u' (xs i) (xs j))) ∧
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (K : ℕ → Matrix (Fin m) (Fin m) ℝ)
      (M C : ℝ), 0 ≤ M → 0 ≤ C →
      RowSumBounded (1 - A) M →
      (∀ n : ℕ, RowSumBounded (1 - K n) M) →
      (∀ n : ℕ, 1 ≤ n → RowSumBounded (K n - A) (C * (n : ℝ) ^ (-(2 : ℝ) / 3))) →
      ∀ n : ℕ, 1 ≤ n →
        |(1 - K n).det - (1 - A).det| ≤
          (m : ℝ) * M ^ (m - 1) * C * (n : ℝ) ^ (-(2 : ℝ) / 3)) ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), n ≤ lis σ * lds σ) ∧
    (∀ (n k : ℕ),
      Nat.factorial k *
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => k ≤ lis σ)).card ≤
        Nat.choose n k * Nat.factorial n) := by
  sorry

end OMA.S_mo_361376
