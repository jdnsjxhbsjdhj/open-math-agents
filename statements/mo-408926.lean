import Mathlib

/-!
# Transition coefficients `p_{c'}^c`, Kazhdan-Lusztig uniqueness, and type `A` examples

Source: https://mathoverflow.net/q/408926
- Question body: cites Lusztig's paper "Canonical bases arising from quantized enveloping
  algebras" (Section 9.4), formula `γ̃'_c = ∑_{c' ≤ c} p_{c'}^c γ'_{c'}`, notes that
  `p_{c'}^c` is related to Kazhdan-Lusztig polynomials in type `A` (linear and cyclic
  quivers), and asks whether results in types `D, E` relate `p_{c'}^c` to Kazhdan-Lusztig
  polynomials.

Conventions:
- On a finite partially ordered set `(P, ≤)` with an integer dimension/length function
  `ℓ : P → ℤ` and an `R`-polynomial matrix `R : P → P → LaurentPolynomial ℤ`,
  `IsKLFamily P ℓ R KL` states the Kazhdan-Lusztig defining conditions:
  `KL x x = 1`, `KL x y = 0` unless `x ≤ y`, `KL x y` is a genuine polynomial
  `Polynomial ℤ` with `2 * natDegree (KL x y) < (ℓ y - ℓ x)` for `x < y`, and
  `q^{ℓ y - ℓ x} * KL x y (q⁻¹) = ∑_{x ≤ z ≤ y} R x z * KL z y`.
- We state uniqueness of `KL` polynomials for any finite poset `(P, ≤)` with `R x x = 1`
  and `R x y = 0` unless `x ≤ y`, and show that Lusztig's normalized transition matrix
  `lusztigP ℓ KL c' c := v^{ℓ c - ℓ c'} * (KL c' c)(v⁻²)` is unitriangular with strictly
  positive `v`-degrees for `c' < c`.
- We verify the concrete type `A` Kazhdan-Lusztig family on `S_4` (using the exact
  `R`-polynomial recursion for `R_{u, v}(q) ∈ Polynomial ℤ`), including the minimal
  singular permutation `w = 3412 = s₂ s₁ s₃ s₂` where
  `P_{e, 3412}(q) = P_{s₂, 3412}(q) = 1 + q` and `P_{z, 3412}(q) = 1` for all other
  `z ≤ 3412` in Bruhat order, and give the corresponding `A_3` linear quiver orbit
  poset for `d = (1, 2, 1)` (5 orbits of dimensions `0, 2, 2, 3, 4` with rank closure
  order, where the conifold orbit `O_3` has `codim(O_0, O_3) = 3` and `IH` stalk
  Poincaré polynomial `1 + q`).
- Not stated: a classification of `p_{c'}^c` in types `D, E` (the open literature question
  asked by the OP), nor the geometric perverse-sheaf definition of Frobenius eigenvalues on
  `IC` stalks over `𝔽_q`.

Credit: @yhay81
-/

namespace OMA.S_mo_408926

/-- Evaluating a `Polynomial ℤ` at `q⁻¹` inside `LaurentPolynomial ℤ`. -/
noncomputable def evalInv (p : Polynomial ℤ) : LaurentPolynomial ℤ :=
  p.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T (-1))

/-- Casting a `Polynomial ℤ` into `LaurentPolynomial ℤ`. -/
noncomputable def toLaurent (p : Polynomial ℤ) : LaurentPolynomial ℤ :=
  Polynomial.toLaurent p

/-- Kazhdan-Lusztig defining conditions for a polynomial family `P : α → α → Polynomial ℤ`
with respect to a partial order `≤`, integer length `ℓ`, and `R`-polynomials `R`. -/
def IsKLFamily {α : Type} [Fintype α] [PartialOrder α] [DecidableRel (· ≤ · : α → α → Prop)]
    (ℓ : α → ℤ) (R : α → α → Polynomial ℤ) (P : α → α → Polynomial ℤ) : Prop :=
  (∀ x, P x x = 1) ∧
  (∀ x y, ¬x ≤ y → P x y = 0) ∧
  (∀ x y, x < y → 2 * ((P x y).natDegree : ℤ) < ℓ y - ℓ x) ∧
  (∀ x y, x ≤ y →
    LaurentPolynomial.T (ℓ y - ℓ x) * evalInv (P x y) =
      ∑ z ∈ Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y),
        toLaurent (R x z) * toLaurent (P z y))

/-- Lusztig's normalized transition polynomial `p_{c'}^c(v) = v^{ℓ c - ℓ c'} P_{c', c}(v⁻²)`. -/
noncomputable def lusztigP {α : Type} (ℓ : α → ℤ) (P : α → α → Polynomial ℤ) (c' c : α) :
    LaurentPolynomial ℤ :=
  LaurentPolynomial.T (ℓ c - ℓ c') *
    (P c' c).eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T (-2))

/-- Bruhat-order rank matrix for `S_4` permutations: `rkMat w i j = #{a ≤ i | w a ≤ j}`. -/
def rkMat (w : Equiv.Perm (Fin 4)) (i j : Fin 4) : ℕ :=
  (Finset.univ.filter (fun a : Fin 4 => a ≤ i ∧ w a ≤ j)).card

/-- Strong Bruhat order on `S_4` via the rank criterion `u ≤ w ↔ ∀ i j, rkMat w i j ≤ rkMat u i j`. -/
def bruhatLE (u w : Equiv.Perm (Fin 4)) : Prop :=
  ∀ i j : Fin 4, rkMat w i j ≤ rkMat u i j

instance instDecidableBruhatLE (u w : Equiv.Perm (Fin 4)) : Decidable (bruhatLE u w) := by
  unfold bruhatLE; infer_instance

/-- Inversion length of a permutation in `S_4`. -/
def permLen (w : Equiv.Perm (Fin 4)) : ℕ :=
  (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ w p.2 < w p.1)).card

/-- Simple reflections `s₀ = (0 1)`, `s₁ = (1 2)`, `s₂ = (2 3)` in `S_4`. -/
def simpRefl : Fin 3 → Equiv.Perm (Fin 4)
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 2 3

/-- The minimal singular permutation `w = 3412 = s₁ s₀ s₂ s₁` in `S_4` (0-indexed: `![2, 3, 0, 1]`). -/
def w3412 : Equiv.Perm (Fin 4) :=
  simpRefl 1 * simpRefl 0 * simpRefl 2 * simpRefl 1

/-- Fuel-bounded explicit `R`-polynomial `R_{u, w}(q) ∈ Polynomial ℤ` on `S_4`
(structural recursion on `fuel` for fast kernel reduction). -/
noncomputable def rPolyS4Fuel : ℕ → Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Polynomial ℤ
  | 0, u, w => if u = w then 1 else 0
  | n + 1, u, w =>
    if permLen w = 0 then
      if u = w then 1 else 0
    else
      let s : Equiv.Perm (Fin 4) :=
        if permLen (w * simpRefl 0) < permLen w then simpRefl 0
        else if permLen (w * simpRefl 1) < permLen w then simpRefl 1
        else simpRefl 2
      let v := w * s
      if permLen v < permLen w then
        if permLen (u * s) < permLen u then
          rPolyS4Fuel n (u * s) v
        else
          (Polynomial.X - 1) * rPolyS4Fuel n u v + Polynomial.X * rPolyS4Fuel n (u * s) v
      else 0

/-- Explicit `R`-polynomial `R_{u, w}(q) ∈ Polynomial ℤ` on `S_4`. -/
noncomputable def rPolyS4 (u w : Equiv.Perm (Fin 4)) : Polynomial ℤ :=
  rPolyS4Fuel (permLen w) u w

/-- Kazhdan-Lusztig polynomial `P_{u, 3412}(q)` on `S_4`: `1 + q` for `u ∈ {1, s₁}`,
`1` for all other `u ≤ 3412`, and `0` otherwise. -/
noncomputable def kl3412 (u : Equiv.Perm (Fin 4)) : Polynomial ℤ :=
  if u = 1 ∨ u = simpRefl 1 then 1 + Polynomial.X
  else if bruhatLE u w3412 then 1
  else 0

/-- The `5` isomorphism classes of `A_3`-quiver representations of dimension vector `(1, 2, 1)`. -/
def a3Dim : Fin 5 → ℕ := ![0, 2, 2, 3, 4]

/-- Rank-tuple orbit closure order on `A_3` representations of dimension vector `(1, 2, 1)`:
`0`: `(0, 0, 0)`, `1`: `(1, 0, 0)`, `2`: `(0, 1, 0)`, `3`: `(1, 1, 0)`, `4`: `(1, 1, 1)`. -/
def a3Rank : Fin 5 → Fin 3 → ℕ
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![1, 1, 0]
  | 4 => ![1, 1, 1]

/-- Uniqueness of Kazhdan-Lusztig polynomials on any finite poset with unitriangular `R`,
unitriangularity and positivity of Lusztig's `p_{c'}^c`, exact `S_4` Kazhdan-Lusztig
verification for `w = 3412` (`P_{e, 3412} = P_{s₁, 3412} = 1 + q`, `P_{z, 3412} = 1`
otherwise on the `14`-element Bruhat interval), and the `A_3` `d = (1, 2, 1)` quiver orbit
closure poset with conifold degree bound `2 * deg(1 + q) < 3 - 0`. -/
theorem main : (∀ (α : Type) [Fintype α] [PartialOrder α] [DecidableRel (· ≤ · : α → α → Prop)] (ℓ : α → ℤ) (R P₁ P₂ : α → α → Polynomial ℤ), (∀ x, R x x = 1) → IsKLFamily ℓ R P₁ → IsKLFamily ℓ R P₂ → P₁ = P₂) ∧ (∀ (α : Type) [Fintype α] [PartialOrder α] [DecidableRel (· ≤ · : α → α → Prop)] (ℓ : α → ℤ) (R P : α → α → Polynomial ℤ), IsKLFamily ℓ R P → (∀ c, lusztigP ℓ P c c = 1) ∧ (∀ c' c, ¬c' ≤ c → lusztigP ℓ P c' c = 0) ∧ (∀ c' c, c' < c → ∀ k : ℤ, (lusztigP ℓ P c' c).coeff k ≠ 0 → 0 < k)) ∧ (permLen w3412 = 4 ∧ (Finset.univ.filter (fun u : Equiv.Perm (Fin 4) => bruhatLE u w3412)).card = 14 ∧ kl3412 1 = 1 + Polynomial.X ∧ kl3412 (simpRefl 1) = 1 + Polynomial.X ∧ (∀ u : Equiv.Perm (Fin 4), bruhatLE u w3412 → u ≠ 1 → u ≠ simpRefl 1 → kl3412 u = 1) ∧ (∀ u : Equiv.Perm (Fin 4), bruhatLE u w3412 → LaurentPolynomial.T ((permLen w3412 : ℤ) - (permLen u : ℤ)) * evalInv (kl3412 u) = ∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin 4) => bruhatLE u z ∧ bruhatLE z w3412), toLaurent (rPolyS4 u z) * toLaurent (kl3412 z))) ∧ ((∀ c' c : Fin 5, (∀ k : Fin 3, a3Rank c' k ≤ a3Rank c k) → a3Dim c' ≤ a3Dim c) ∧ (∀ c' c : Fin 5, (∀ k : Fin 3, a3Rank c' k ≤ a3Rank c k) → c' ≠ c → a3Dim c' < a3Dim c) ∧ 2 * ((1 + Polynomial.X : Polynomial ℤ).natDegree : ℤ) < (a3Dim 3 : ℤ) - (a3Dim 0 : ℤ)) := by sorry

end OMA.S_mo_408926
