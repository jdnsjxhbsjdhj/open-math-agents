import Mathlib

/-!
# Which forms on the branches of a singular curve define a delta distribution

Source: https://mathoverflow.net/questions/402176

Forms `ω_i = F_i(x) dx` with poles of finite order at `0` are given on the branches of a plane curve
`X`, stratified by the singular point and its complement. Following the post, they define a
distribution on `X` when for every test function `φ` the integral of `φ` against the forms over the
complement of the `ε`-tube around the singular point converges as `ε → 0`. The question is to
characterize such collections algebraically. The motivating example is the osculating cross
`(y + x ^ n) (y - x ^ n) = 0`.

The theorem has four parts.

* A finite algebraic criterion for any finite number `m` of smooth branches `y = h_i(x)` through the
  origin (tube `|x| ≤ ε`): the forms are valid if and only if each of the `m` sums
  `∑ i, h_i ^ j F_i`, `j < m`, has a pole of order at most one.
* The osculating cross with the tubes of the euclidean metric: `F, G` are valid if and only if each
  has a pole of order at most `n + 1` and `F + G` has a pole of order at most one.
* The bound `n` stated in the post for the single poles is too small: `x ^ (-(n+1))` and its negative
  are valid.
* For the restrictive variant (the same limit along every decreasing sequence of bounded open sets
  with intersection the singular point) the forms are valid if and only if `F` and `G` have no poles.
-/

namespace OMA.S_mo_402176

open Filter Topology MeasureTheory
open scoped ContDiff

/-- `F`, a function on the punctured line, has a pole of order at most `k` at `0`
(and is smooth elsewhere). -/
def PoleLE (k : ℕ) (F : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, x ≠ 0 → F x = g x / x ^ k

/-- Convergence for the branches `y = h i x` with forms `F i dx` and the tubes `|x| ≤ ε`. -/
def BranchValid {m : ℕ} (h F : Fin m → ℝ → ℝ) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∃ L : ℝ,
    Tendsto (fun ε : ℝ => ∑ i, ∫ x in {x : ℝ | ε < |x|}, φ (x, h i x) * F i x) (𝓝[>] 0) (𝓝 L)

/-- Convergence for the osculating cross `y = x ^ n`, `y = - x ^ n` with the forms `F dx`, `G dx`
and the euclidean tubes `x ^ 2 + y ^ 2 ≤ ε ^ 2`. -/
def CrossValid (n : ℕ) (F G : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∃ L : ℝ,
    Tendsto (fun ε : ℝ =>
      (∫ x in {x : ℝ | ε ^ 2 < x ^ 2 + (x ^ n) ^ 2}, φ (x, x ^ n) * F x) +
      ∫ x in {x : ℝ | ε ^ 2 < x ^ 2 + (-x ^ n) ^ 2}, φ (x, -x ^ n) * G x) (𝓝[>] 0) (𝓝 L)

/-- The restrictive variant for the osculating cross: the same limit along all decreasing sequences
of bounded open sets with intersection the singular point. -/
def CrossStronglyValid (n : ℕ) (F G : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∃ L : ℝ,
    ∀ U : ℕ → Set (ℝ × ℝ), (∀ k, IsOpen (U k)) → (∀ k, Bornology.IsBounded (U k)) → Antitone U →
      ⋂ k, U k = {0} →
      Tendsto (fun k : ℕ =>
        (∫ x in {x : ℝ | (x, x ^ n) ∉ U k}, φ (x, x ^ n) * F x) +
        ∫ x in {x : ℝ | (x, -x ^ n) ∉ U k}, φ (x, -x ^ n) * G x) atTop (𝓝 L)

/-- See the header of the file. -/
theorem main :
    (∀ (m : ℕ) (h F : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (h i)) → (∀ i, h i 0 = 0) →
      (∀ i, ∃ a, PoleLE a (F i)) →
      (BranchValid h F ↔ ∀ j : Fin m, PoleLE 1 (fun x => ∑ i, h i x ^ (j : ℕ) * F i x))) ∧
    (∀ (n : ℕ) (F G : ℝ → ℝ), 1 ≤ n → (∃ a, PoleLE a F) → (∃ b, PoleLE b G) →
      (CrossValid n F G ↔ PoleLE (n + 1) F ∧ PoleLE (n + 1) G ∧ PoleLE 1 (fun x => F x + G x))) ∧
    (∀ n : ℕ, 1 ≤ n →
      CrossValid n (fun x => 1 / x ^ (n + 1)) (fun x => -(1 / x ^ (n + 1))) ∧
      ¬ PoleLE n (fun x => 1 / x ^ (n + 1))) ∧
    (∀ (n : ℕ) (F G : ℝ → ℝ), 1 ≤ n → (∃ a, PoleLE a F) → (∃ b, PoleLE b G) →
      (CrossStronglyValid n F G ↔ PoleLE 0 F ∧ PoleLE 0 G)) := by
  sorry

end OMA.S_mo_402176
