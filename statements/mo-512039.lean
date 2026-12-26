import Mathlib

/-!
# General Complex Tori: Hodge-Betti Symmetry, Intermediate Degrees, and Quotients

Source: https://mathoverflow.net/q/512039 (question body).

The question cites a theorem stated in a talk by A. Bondal: for a general
complex torus `X = C^n / Z^{2n}` (`n >= 3`) satisfying
`H^{p,p}(X) ∩ H^{2p}(X, Z) = 0` for all `0 < p < dim X`, the inclusion
`D^b(Coh(X)) -> D^b_coh(X)` is not an equivalence.

We formalize the foundational Hodge-Betti combinatorics and lattice-quotient
algebra of `X = C^n / Λ`:
1. Hodge-Betti decomposition (Vandermonde's identity): for every `n, k : ℕ`,
   `∑_{p ∈ range (k+1)} C(n, p) * C(n, k - p) = C(2n, k)`, Poincaré symmetry
   `C(2n, 2n - k) = C(2n, k)`, total cohomology dimension `∑_{k=0}^{2n} C(2n, k) = 4^n`,
   and vanishing Euler characteristic `∑_{k=0}^{2n} (-1)^k C(2n, k) = 0` for `n ≥ 1`.
2. Strict intermediate Hodge-Betti gap for `0 < p < n`:
   `C(n, p)^2 < C(2n, 2p)` (so `h^{p,p} < b_{2p}` strictly in every nontrivial
   intermediate degree, while `h^{0,0} = b_0 = 1` and `h^{n,n} = b_{2n} = 1`),
   and for `n ≥ 3` there are at least `2` intermediate degrees (`1` and `n - 1`).
3. Lattice quotient descent: for any additive subgroup `Λ ≤ (Fin n → ℂ)` and
   any `ℂ`-linear endomorphism `f` preserving `Λ`, `f` descends to an
   `AddMonoidHom` on the torus quotient `(Fin n → ℂ) ⧸ Λ`.
4. Torsion-free lattice exclusion: if `W` is a real subspace of a real vector
   space `V`, `Λ : AddSubgroup V`, and `∀ v ∈ Λ, v ∈ W → v = 0`, then no nonzero
   integer multiple `m • v` (`m : ℤ`, `m ≠ 0`, `v ∈ Λ`, `v ≠ 0`) lies in `W`.

Not stated: coherent sheaf derived categories `D^b(Coh(X))` vs `D^b_coh(X)`
and Bondal's non-equivalence theorem, which are not currently in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_512039

universe u

theorem main : (∀ (n k : ℕ), (∑ p ∈ Finset.range (k + 1), Nat.choose n p * Nat.choose n (k - p)) = Nat.choose (2 * n) k ∧ (k ≤ 2 * n → Nat.choose (2 * n) (2 * n - k) = Nat.choose (2 * n) k)) ∧ (∀ n : ℕ, (∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k) = 4 ^ n ∧ (1 ≤ n → (∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * (Nat.choose (2 * n) k : ℤ)) = 0)) ∧ (∀ n p : ℕ, 0 < p → p < n → Nat.choose n p ^ 2 < Nat.choose (2 * n) (2 * p)) ∧ (∀ n : ℕ, 3 ≤ n → 2 ≤ (Finset.Ioo 0 n).card ∧ Nat.choose n 0 ^ 2 = Nat.choose (2 * n) 0 ∧ Nat.choose n n ^ 2 = Nat.choose (2 * n) (2 * n)) ∧ (∀ (n : ℕ) (Λ : AddSubgroup (Fin n → ℂ)) (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)), (∀ v ∈ Λ, f v ∈ Λ) → ∃ g : ((Fin n → ℂ) ⧸ Λ) →+ ((Fin n → ℂ) ⧸ Λ), ∀ v : Fin n → ℂ, g (QuotientAddGroup.mk v) = QuotientAddGroup.mk (f v)) ∧ (∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) (Λ : AddSubgroup V), (∀ v ∈ Λ, v ∈ W → v = 0) → ∀ (m : ℤ) (v : V), m ≠ 0 → v ∈ Λ → v ≠ 0 → (m : ℝ) • v ∉ W) := by sorry

end OMA.S_mo_512039
