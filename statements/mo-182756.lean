import Mathlib

/-!
# Morse Inequalities, Fold Birth–Death Bifurcation, and n-Fold Framed Functions

Source: https://mathoverflow.net/q/182756 (question body).

The question considers Eliashberg–Mishachev / Igusa spaces of generalized (framed) Morse
functions `M → ℝ` and their higher-dimensional `n`-fold generalizations `f : M → ℝ × ℝ^{n-1}`
whose composition with `p₁ : ℝⁿ → ℝ` is a generalized Morse function (having only Morse and
embryonic fold/birth–death singularities) and whose restriction to regular fibers `M_x`
is an `(n-1)`-fold framed function.

We formalize the core analytic and algebraic invariants of Morse and birth–death
(generalized Morse) functions:
1. **Exact Morse index & diagonal Hessian model:** for `q_λ(x) = ∑_{i} λ_i x_i²` with
   `λ_i ≠ 0`, `q_λ` has a unique critical point at `x = 0`, its Hessian is `diag(2 λ_i)`,
   and its Morse index `morseIdx λ = #{i | λ_i < 0}` lies in `[0, n]`, reverses to
   `n - morseIdx λ` under negation `f ↦ -f` (Poincaré duality!), and is additive on
   products `f(x) + g(y)` (matching the inductive fiber-plus-base index structure of
   `n`-fold functions!).
2. **Exact birth–death (fold) normal form `f_t(x) = x³ + t x`:**
   - for `t > 0`: `f_t'(x) = 3 x² + t > 0` everywhere (`0` critical points, strictly increasing!),
   - for `t = 0`: unique critical point `x = 0`, which is degenerate (`f_0''(0) = 0`),
   - for `t < 0`: **exactly two** critical points `x = ±√(-t / 3)`, both nondegenerate with
     opposite Hessian signs `f_t''(√(-t/3)) > 0` (index `0`) and `f_t''(-√(-t/3)) < 0`
     (index `1`), preserving the Euler characteristic `(-1)^0 + (-1)^1 = 0`!
3. **Strong and weak Morse inequalities (algebraic deduction):** if `c, b : Fin (n + 1) → ℤ`
   satisfy the Morse polynomial relation `∑ c_i t^i - ∑ b_i t^i = (1 + t) Q(t)` with
   `Q_i ≥ 0` (for `Q : Fin n → ℤ`), then:
   - weak inequalities `c_i ≥ b_i` for every `i`,
   - strong alternating partial-sum inequalities `∑_{j=0}^k (-1)^{k-j} c_j ≥ ∑_{j=0}^k (-1)^{k-j} b_j`
     for every `k ≤ n`,
   - exact Euler-characteristic equality `∑ (-1)^i c_i = ∑ (-1)^i b_i` (evaluating at `t = -1`!),
   - Reeb sphere model (`c_0 = c_n = 1`, others `0`): `χ(Sⁿ) = 1 + (-1)^n` (`2` for even `n`,
     `0` for odd `n`).

Not formalized: Eliashberg–Mishachev's h-principle / contractibility of the simplicial set
of framed functions, or the full Thom–Boardman stratification of maps `M → ℝⁿ`.

Credit: @yhay81
-/

namespace OMA.S_mo_182756

/-- Morse index of a diagonal nondegenerate quadratic form with eigenvalues `λ : Fin n → ℝ`. -/
noncomputable def morseIdx {n : ℕ} (lam : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => lam i < 0).card

/-- Fold / birth–death 1-parameter family `f_t(x) = x³ + t x`. -/
def foldF (t x : ℝ) : ℝ := x ^ 3 + t * x

/-- Betti-like sequence recovered from `c = b + (1 + t) q` (polynomial coefficientwise). -/
def morseExcess {n : ℕ} (q : Fin n → ℤ) (i : Fin (n + 1)) : ℤ :=
  (if h : i.val < n then q ⟨i.val, h⟩ else 0) +
  (if h : 0 < i.val then q ⟨i.val - 1, by omega⟩ else 0)

theorem main : ∀ (n m : ℕ) (lam : Fin n → ℝ) (mu : Fin m → ℝ) (t x : ℝ) (c b : Fin (n + 1) → ℤ) (q : Fin n → ℤ), ((∀ i, lam i ≠ 0) → morseIdx (fun i => -lam i) + morseIdx lam = n) ∧ (morseIdx (Fin.append lam mu) = morseIdx lam + morseIdx mu) ∧ (∀ (lam' : Fin n → ℝ), (∀ i, lam' i ≠ 0) → ∀ y : Fin n → ℝ, (∀ i, 2 * lam' i * y i = 0) ↔ y = 0) ∧ (0 < t → 0 < deriv (foldF t) x ∧ deriv (foldF t) x ≠ 0) ∧ (deriv (foldF 0) x = 0 ↔ x = 0) ∧ (deriv (deriv (foldF 0)) 0 = 0) ∧ (t < 0 → (deriv (foldF t) x = 0 ↔ x = Real.sqrt (-t / 3) ∨ x = -Real.sqrt (-t / 3)) ∧ 0 < deriv (deriv (foldF t)) (Real.sqrt (-t / 3)) ∧ deriv (deriv (foldF t)) (-Real.sqrt (-t / 3)) < 0) ∧ ((∀ i, c i = b i + morseExcess q i) → (∀ i, 0 ≤ q i) → (∀ i, b i ≤ c i) ∧ (∀ k : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k.val), (-1 : ℤ) ^ (k.val - i.val) * b i ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k.val), (-1 : ℤ) ^ (k.val - i.val) * c i) ∧ (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * c i = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * b i)) ∧ ((1 : ℤ) + (-1 : ℤ) ^ n = if Even n then 2 else 0) := by sorry

end OMA.S_mo_182756
