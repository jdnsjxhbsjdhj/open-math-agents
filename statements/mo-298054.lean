import Mathlib

/-!
# Principal Unit Filtration `U^n = 1 + 𝔭^n` and Antitone Containment

Source: https://mathoverflow.net/questions/298054 (question body pointing out
a reversed containment direction for unit subgroups in Bushnell's notes on
fundamental non-split strata and simple strata in `GL_N(F)`).

For any (possibly noncommutative) ring `A` (modeling `M_N(F)`) and two-sided
ideal `𝔭 : TwoSidedIdeal A` (modeling the Jacobson radical of a hereditary
order `𝔞`):
1. For each `n ≥ 1`, `U_n := {u : Aˣ | u - 1 ∈ 𝔭^n ∧ u⁻¹ - 1 ∈ 𝔭^n}` (here
   stated via membership in the `n`-th ideal power `P n` defined recursively by
   `P 0 = ⊤`, `P (n+1) = P n * P 1` via closure of finite sums of products) is a
   subgroup of `Aˣ` — we state directly with a decreasing sequence of two-sided
   additive subgroups `I : ℕ → AddSubgroup A` satisfying `I 0 = ⊤`,
   `∀ m n, m ≤ n → I n ≤ I m`, `∀ m n x y, x ∈ I m → y ∈ I n → x * y ∈ I (m + n)`.
2. For all `1 ≤ m ≤ n`, we have the antitone containment `U n ≤ U m` (not
   `U m ≤ U n`).
3. Every `g : Aˣ` normalizing `I n` (i.e., `∀ x ∈ I n, g.1 * x * g⁻¹.1 ∈ I n`)
   normalizes `U n`, and for `u, v ∈ U n`, the commutator `u * v - v * u` lies
   in `I (2 * n)` (so `u * v ≡ v * u` modulo `I (n + 1)`).
4. Strictness counterexample in `ZMod 9` with `I n = (3^n)`: `4 ∈ U 1` (since
   `4 - 1 = 3` and `4⁻¹ = 7`, `7 - 1 = 6`) yet `4 ∉ U 2`, proving `¬ (U 1 ≤ U 2)`.

What is not formalized: Bushnell's full theorem upgrading a non-split
fundamental stratum to a simple stratum in `GL_N(F)`.

Credit: @yhay81
-/

namespace OMA.S_mo_298054

theorem main : (∀ (A : Type) [Ring A] (I : ℕ → AddSubgroup A), (∀ m n : ℕ, m ≤ n → I n ≤ I m) → (∀ m n : ℕ, ∀ x ∈ I m, ∀ y ∈ I n, x * y ∈ I (m + n)) → ∃ (U : ∀ n : ℕ, Subgroup Aˣ), (∀ (n : ℕ) (u : Aˣ), u ∈ U n ↔ (u : A) - 1 ∈ I n ∧ ((u⁻¹ : Aˣ) : A) - 1 ∈ I n) ∧ (∀ m n : ℕ, m ≤ n → U n ≤ U m) ∧ (∀ (n : ℕ) (g : Aˣ), (∀ x ∈ I n, (g : A) * x * ((g⁻¹ : Aˣ) : A) ∈ I n) → (∀ x ∈ I n, ((g⁻¹ : Aˣ) : A) * x * (g : A) ∈ I n) → ∀ u ∈ U n, g * u * g⁻¹ ∈ U n) ∧ (∀ (n : ℕ) (u v : Aˣ), u ∈ U n → v ∈ U n → (u : A) * (v : A) - (v : A) * (u : A) ∈ I (n + n))) ∧ (∃ u : (ZMod 9)ˣ, (3 : ZMod 9) ∣ ((u : ZMod 9) - 1) ∧ (3 : ZMod 9) ∣ (((u⁻¹ : (ZMod 9)ˣ) : ZMod 9) - 1) ∧ ¬ ((0 : ZMod 9) = (u : ZMod 9) - 1)) := by sorry

end OMA.S_mo_298054
