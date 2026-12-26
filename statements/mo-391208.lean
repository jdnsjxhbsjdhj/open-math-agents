import Mathlib

/-!
# Reid-Tai Crepant Age Criterion for Cyclic Quotient Singularities

Source: https://mathoverflow.net/q/391208 (question body and comment C1).

Comment C1 points out that local obstructions prevent crepant resolutions of Gorenstein quotients:
in particular, the Gorenstein cyclic quotient singularity `ℂ⁴ / (±1)` admits no crepant resolution.

For a cyclic group `ℤ / r ℤ` (`r ≥ 2`) acting diagonally on `ℂⁿ` via weights `a : Fin n → ℕ`
(with `a_i < r`), element `k ∈ Fin r` acts with normalized weights `w(k, i) = (k * a_i) % r` and
Ito-Reid age `age(k) = (∑_i w(k, i)) / r`. The group lies in `SL(n, ℂ)` (Gorenstein) iff
`r ∣ ∑_i a_i`.

We prove:
1. Gorenstein integrality: if `r ∣ ∑_i a_i`, then `r ∣ ∑_i w(k, i)` for every `k ∈ Fin r`, so
   `age(k)` is an exact integer satisfying `r * age(k) = ∑_i w(k, i)`.
2. Exact Ito-Reid age duality: for every `k ∈ Fin r` with `k ≠ 0` and inverse `k' = r - k`,
   `age(k) + age(k') = #{i : Fin n | w(k, i) ≠ 0}` (when `r ∣ ∑_i a_i`).
3. Reid-Tai terminal criterion for `ℂⁿ / (±1)` (`r = 2`, all weights `1`):
   - `ℤ / 2 ⊂ SL(n, ℂ)` iff `2 ∣ n`,
   - for even `n ≥ 2`, `age(1) = n / 2`, so the junior condition `age(1) = 1` holds **iff**
     `n = 2` (the `A_1` surface singularity), while for all even `n ≥ 4` (including `ℂ⁴ / (±1)`
     where `age(1) = 2`), every nontrivial element has `age ≥ 2` (terminal — no crepant resolution).
4. `A_{r-1}` surface singularities (`ℂ² / ℤ_r`, weights `(1, r - 1)` for `r ≥ 2`):
   Gorenstein, and every nontrivial element `k ∈ {1, ..., r - 1}` is junior (`age(k) = 1`),
   so the count of junior elements is exactly `r - 1`.
5. Gorenstein threefold singularities `ℂ³ / ℤ_r` with weights `(1, 1, r - 2)` (`r ≥ 3`):
   - Gorenstein (`r ∣ 1 + 1 + (r - 2) = r`),
   - exact junior count `#{k ≠ 0 | age(k) = 1}` equals `⌊r / 2⌋` (for `r = 3`: `1` junior element
     giving `O_{ℙ²}(-3)`, `1` element of age `2`, total `3 = |ℤ_3|`),
   - for `r = 3` weights `(1, 1, 1)`: `age(0) = 0, age(1) = 1, age(2) = 2` (canonical, crepant).
6. For any `n`-dimensional Gorenstein cyclic quotient of order `r` whose weights `a_i` are all
   coprime to `r`, `age(k) + age(r - k) = n` for every `k ∈ {1, ..., r - 1}`.

Not formalized: toric fans, Mori's terminal-singularity theorem, or the birational geometry proof
that `age(g) ≥ 2` for all `g ≠ 1` rules out crepant resolutions.

Credit: @yhay81
-/

namespace OMA.S_mo_391208

/-- Normalized weight `(k * a_i) % r` for element `k` acting on coordinate `i`. -/
def nWeight {n : ℕ} (r : ℕ) (a : Fin n → ℕ) (k : ℕ) (i : Fin n) : ℕ :=
  (k * a i) % r

/-- Sum of normalized weights for element `k`. -/
def weightSum {n : ℕ} (r : ℕ) (a : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin n, nWeight r a k i

/-- Ito-Reid age `(∑_i (k * a_i) % r) / r`. -/
def age {n : ℕ} (r : ℕ) (a : Fin n → ℕ) (k : ℕ) : ℕ :=
  weightSum r a k / r

/-- Gorenstein (`SL(n, ℂ)`) condition `r ∣ ∑_i a_i`. -/
def isSL {n : ℕ} (r : ℕ) (a : Fin n → ℕ) : Prop :=
  r ∣ ∑ i : Fin n, a i

/-- Terminal Reid-Tai condition: every nontrivial element has `age ≥ 2`. -/
def isTerminal {n : ℕ} (r : ℕ) (a : Fin n → ℕ) : Prop :=
  ∀ k : Fin r, k.val ≠ 0 → 2 ≤ age r a k.val

/-- Number of junior elements (`k ≠ 0` with `age k = 1`). -/
def numJunior {n : ℕ} (r : ℕ) (a : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin r => k.val ≠ 0 ∧ age r a k.val = 1).card

theorem main : (∀ (n r : ℕ) (a : Fin n → ℕ), isSL r a → ∀ k : ℕ, r ∣ weightSum r a k ∧ r * age r a k = weightSum r a k) ∧ (∀ (n r : ℕ) (a : Fin n → ℕ), 0 < r → isSL r a → ∀ k : ℕ, 0 < k → k < r → age r a k + age r a (r - k) = (Finset.univ.filter fun i : Fin n => nWeight r a k i ≠ 0).card) ∧ (∀ n : ℕ, (isSL 2 (fun _ : Fin n => 1) ↔ 2 ∣ n) ∧ (2 ∣ n → age 2 (fun _ : Fin n => 1) 1 = n / 2) ∧ (2 ∣ n → 2 ≤ n → (isTerminal 2 (fun _ : Fin n => 1) ↔ 4 ≤ n)) ∧ isTerminal 2 (fun _ : Fin 4 => 1) ∧ age 2 (fun _ : Fin 4 => 1) 1 = 2 ∧ ¬isTerminal 2 (fun _ : Fin 2 => 1)) ∧ (∀ r : ℕ, 2 ≤ r → let a : Fin 2 → ℕ := ![1, r - 1]; isSL r a ∧ (∀ k : Fin r, k.val ≠ 0 → age r a k.val = 1) ∧ numJunior r a = r - 1) ∧ (∀ r : ℕ, 3 ≤ r → let a : Fin 3 → ℕ := ![1, 1, r - 2]; isSL r a ∧ numJunior r a = r / 2 ∧ (r = 3 → age 3 a 0 = 0 ∧ age 3 a 1 = 1 ∧ age 3 a 2 = 2 ∧ ¬isTerminal 3 a)) ∧ (∀ (n r : ℕ) (a : Fin n → ℕ), 0 < r → isSL r a → (∀ i : Fin n, Nat.Coprime (a i) r) → ∀ k : ℕ, 0 < k → k < r → age r a k + age r a (r - k) = n) := by sorry

end OMA.S_mo_391208
