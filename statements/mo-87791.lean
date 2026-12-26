import Mathlib

/-!
# Generators of the cobordism algebra of involutions

Source: https://mathoverflow.net/questions/87791
Credit: @Kay0k1

The unoriented cobordism ring `MO_*` is the polynomial ring over `𝔽₂` with one generator in each
degree `k ≠ 2^s - 1`, and `MO_*(BO) = MO_*[x₁, x₂, …]` with one generator `x_k` in each degree `k ≥ 1`.
Boardman constructs elements of `MO_*(BO)` from involutions `(t, M^n)` only for `n ≠ 2^s - 1`, while
another source states a generator for every degree.  The post asks why the first family suffices.

The explanation given here: the degree of such an element in `MO_*(BO)` is the dimension of the fixed
set and not `n`.  If the element with the number `n` has degree `⌊n/2⌋`, then the numbers `n = 2k` give
one element in every degree `k ≥ 1`, as many as the `x_k`, and the numbers `n = 2k+1`, allowed exactly if
`k ≠ 2^s - 1`, give as many as the generators of `MO_*`.  So one generator for each `n ≠ 2^s - 1` is the
right number of generators over `𝔽₂`, and one for each degree is the right number over `MO_*`.

* `I` is the set of all `n` that are not of the form `2^s - 1`, and `P` the set of all `k ≥ 1`.
* `B` is the polynomial ring over `𝔽₂` on `P ⊕ I`, graded by `wt`; it is `MO_*[x₁, x₂, …]`.

(1) `n ↦ k` for `n = 2k` in the first copy and `n = 2k+1` in the second copy is a bijection from `I` to
    the set `P ⊕ I` of the generators of `B`, and it maps `n` to a generator of degree `⌊n/2⌋`.
(2) Let `y_n`, `n ∈ I`, be any homogeneous elements of `B` of degrees `⌊n/2⌋`.  Then `B` is the
    polynomial ring over `𝔽₂` on the `y_n` iff in each degree `k` the linear parts of the `y_n` with
    `⌊n/2⌋ = k` are linearly independent, that is the `y_n` are independent modulo decomposables.
(3) No smaller family is enough: each family of homogeneous generators of the algebra `B` contains
    different members `y_(g n)`, `n ∈ I`, of degree `⌊n/2⌋`.

(4) `n ≤ (5/2) ⌊n/2⌋` for all `n ∈ I`, with equality only for `n = 5`.  This is the bound of the
    five-halves theorem on the generators; it fails for the omitted numbers `n = 1` and `n = 3`.

Caveats: the structure of `MO_*` and of `MO_*(BO)` (Thom) is the definition of `B` and is not derived
from manifolds.  That the involutions of Boardman have the degrees `⌊n/2⌋` is an assumption suggested by
(3) and (4).  It was not compared with his paper, and that they satisfy the criterion in (2) is not
proved.
-/

namespace OMA.S_mo_87791

open MvPolynomial

/-- The numbers which are not of the form `2^s - 1`. -/
abbrev I : Type := {n : ℕ // ∀ s : ℕ, n ≠ 2 ^ s - 1}

/-- The positive integers. -/
abbrev P : Type := {k : ℕ // 1 ≤ k}

/-- The degrees of the generators of `MO_*(BO)` over `𝔽₂`. -/
def wt : P ⊕ I → ℕ
  | .inl k => k.1
  | .inr k => k.1

/-- `MO_*(BO) = MO_*[x₁, x₂, …]` as an algebra over `𝔽₂`. -/
abbrev B : Type := MvPolynomial (P ⊕ I) (ZMod 2)

theorem main :
    (∃ e : I ≃ P ⊕ I, (∀ n, wt (e n) = n.1 / 2) ∧
      (∀ (n : I) (k : P), e n = .inl k ↔ n.1 = 2 * k.1) ∧
      (∀ (n : I) (k : I), e n = .inr k ↔ n.1 = 2 * k.1 + 1)) ∧
    (∀ y : I → B, (∀ n, IsWeightedHomogeneous wt (y n) (n.1 / 2)) →
      (Function.Bijective (aeval y : MvPolynomial I (ZMod 2) →ₐ[ZMod 2] B) ↔
        ∀ k : ℕ, LinearIndependent (ZMod 2)
          (fun (n : {n : I // n.1 / 2 = k}) (v : {v : P ⊕ I // wt v = k}) =>
            coeff (Finsupp.single v.1 1) (y n.1)))) ∧
    (∀ (J : Type) (d : J → ℕ) (y : J → B), (∀ j, IsWeightedHomogeneous wt (y j) (d j)) →
      Algebra.adjoin (ZMod 2) (Set.range y) = ⊤ →
      ∃ g : I → J, Function.Injective g ∧ ∀ n, d (g n) = n.1 / 2) ∧
    (∀ n : I, 2 * n.1 ≤ 5 * (n.1 / 2) ∧ (2 * n.1 = 5 * (n.1 / 2) ↔ n.1 = 5)) := by
  sorry

end OMA.S_mo_87791
