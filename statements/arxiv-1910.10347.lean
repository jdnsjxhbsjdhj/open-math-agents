import Mathlib

/-!
# Uniform denominator formulas for Kirillov–Reshetikhin modules (arXiv:1910.10347)

Source: https://arxiv.org/abs/1910.10347 (Se-jin Oh and Travis Scrimshaw,
"Simplicity of tensor products of Kirillov--Reshetikhin modules: nonexceptional affine and G types")

In arXiv:1910.10347, Oh and Scrimshaw prove and conjecture the uniform denominator formula
for normalized R-matrices between Kirillov–Reshetikhin modules `W^{(k)}_{m,a}` and `W^{(l)}_{p,b}`
in simply-laced affine types:
  `d_{k^m, l^p}(z) = ∏_{t=0}^{min(m,p)-1} d_{k,l}((-q)^{-|p-m|-2t} z)`
and use it to determine exact pole orders and simplicity criteria for tensor products of KR modules.

We formalize the uniform monic denominator polynomial `uniformDenom u R m p` over any field `K`
with spectral parameter `u = -q ∈ Kˣ` of infinite multiplicative order and any base root multiset
`R : Multiset ℤ` (covering all simply-laced base denominators `d_{k,l}` uniformly), together with
the explicit affine type `A_{n-1}^{(1)}` denominator `typeADenom u n k l m p`, and prove:
1. Symmetry, monicity, and exact degree `deg(uniformDenom u R m p) = min(m, p) * |R|`.
2. Equivalence between root-exponent shifting and polynomial spectral scaling
   `z ↦ u^{-c} z` (up to the monic normalizing factor `u^{c * deg}`).
3. The uniform Dorey shift-factorization identities relating `uniformDenom u R m p` to
   `uniformDenom u R (m - 1) p` and `uniformDenom u R 1 p` for all `m, p ≥ 1`.
4. The exact closed-form root-multiplicity / pole-order formula for `typeADenom u n k l m p`
   at every `u^e` (`e : ℤ`).
5. Diagram-automorphism symmetry, level symmetry, and the real-simplicity nonvanishing criterion
   `(typeADenom u n k k m m).eval 1 ≠ 0` for all `1 ≤ k ≤ n - 1` and `m ≥ 1`.
-/

namespace OMA.S_arxiv_1910_10347

open Polynomial

/-- Monic splitting polynomial with roots `u ^ r` for `r ∈ R`. -/
noncomputable def baseDenom {K : Type*} [Field K] (u : K) (R : Multiset ℤ) : K[X] :=
  (R.map (fun r => X - C (u ^ r))).prod

/-- The Oh–Scrimshaw uniform monic denominator polynomial built from a base root multiset `R`:
`∏_{t=0}^{min(m,p)-1} ∏_{r ∈ R} (X - u^{r + |m - p| + 2t})`. -/
noncomputable def uniformDenom {K : Type*} [Field K] (u : K) (R : Multiset ℤ)
    (m p : ℕ) : K[X] :=
  ∏ t ∈ Finset.range (min m p),
    baseDenom u (R.map (fun r => r + (Int.natAbs ((m : ℤ) - p) : ℤ) + 2 * (t : ℤ)))

/-- The fundamental type `A_{n-1}^{(1)}` base parameter `μ₁ = min(k, l, n - k, n - l)`. -/
def typeAMu1 (n k l : ℕ) : ℕ :=
  min (min k l) (min (n - k) (n - l))

/-- The root-exponent multiset `{2s + |k - l| | 1 ≤ s ≤ μ₁}` of `d_{k,l}(z)` in type `A_{n-1}^{(1)}`. -/
def typeABaseRoots (n k l : ℕ) : Multiset ℤ :=
  (Finset.Icc 1 (typeAMu1 n k l)).val.map
    (fun s => 2 * (s : ℤ) + (Int.natAbs ((k : ℤ) - l) : ℤ))

/-- The type `A_{n-1}^{(1)}` KR denominator polynomial `d_{k^m, l^p}(z)`. -/
noncomputable def typeADenom {K : Type*} [Field K] (u : K) (n k l m p : ℕ) : K[X] :=
  uniformDenom u (typeABaseRoots n k l) m p

/-- Exact pole-order / root-multiplicity formula for `d_{k^m, l^p}(z)` in type `A_{n-1}^{(1)}`
at `z = u ^ e`. -/
def typeAPoleOrder (n k l m p : ℕ) (e : ℤ) : ℕ :=
  let μ₁ := typeAMu1 n k l
  let μ₂ := min m p
  let base : ℤ := (Int.natAbs ((k : ℤ) - l) : ℤ) + (Int.natAbs ((m : ℤ) - p) : ℤ)
  if h : base + 2 ≤ e ∧ (e - base) % 2 = 0 then
    let j := Int.toNat ((e - base) / 2)
    if j ≤ μ₁ + μ₂ - 1 then
      min j (min μ₁ (min μ₂ (μ₁ + μ₂ - j)))
    else 0
  else 0

theorem main :
    ∀ {K : Type*} [Field K] (u : K), u ≠ 0 → Function.Injective (fun e : ℤ => u ^ e) →
      -- (1) Symmetry, monicity, and exact degree of the uniform denominator
      (∀ (R : Multiset ℤ) (m p : ℕ),
        uniformDenom u R m p = uniformDenom u R p m ∧
        (uniformDenom u R m p).Monic ∧
        (uniformDenom u R m p).natDegree = min m p * R.card) ∧
      -- (2) Equivalence of root-exponent shifting and spectral rescaling `z ↦ u^{-c} z`
      (∀ (R : Multiset ℤ) (c : ℤ),
        C (u ^ (c * (R.card : ℤ))) * (baseDenom u R).comp (C (u ^ (-c)) * X) =
          baseDenom u (R.map (· + c))) ∧
      -- (3) Uniform Dorey shift-factorization identities (for all simply-laced base `R`)
      (∀ (R : Multiset ℤ) (m p : ℕ), 1 ≤ m → m ≤ p →
        uniformDenom u R m p =
          uniformDenom u (R.map (· + 1)) (m - 1) p *
            uniformDenom u (R.map (· + (1 - (m : ℤ)))) 1 p ∧
        uniformDenom u R m p =
          uniformDenom u (R.map (· + (-1))) (m - 1) p *
            uniformDenom u (R.map (· + ((m : ℤ) - 1))) 1 p) ∧
      (∀ (R : Multiset ℤ) (m p : ℕ), p < m →
        uniformDenom u R m p = uniformDenom u (R.map (· + 1)) (m - 1) p) ∧
      -- (4) Exact closed-form pole order / root multiplicity in type A_{n-1}^{(1)}
      (∀ (n k l m p : ℕ) (e : ℤ),
        2 ≤ n → 1 ≤ k → k ≤ n - 1 → 1 ≤ l → l ≤ n - 1 → 1 ≤ m → 1 ≤ p →
        (typeADenom u n k l m p).rootMultiplicity (u ^ e) = typeAPoleOrder n k l m p e) ∧
      -- (5) Diagram-automorphism symmetry, transposition symmetry, and real-simplicity criterion
      (∀ (n k l m p : ℕ),
        2 ≤ n → 1 ≤ k → k ≤ n - 1 → 1 ≤ l → l ≤ n - 1 →
        typeADenom u n (n - k) (n - l) m p = typeADenom u n k l m p ∧
        typeADenom u n l k p m = typeADenom u n k l m p) ∧
      (∀ (n k m : ℕ), 2 ≤ n → 1 ≤ k → k ≤ n - 1 → 1 ≤ m →
        (typeADenom u n k k m m).eval 1 ≠ 0) := by
  sorry

end OMA.S_arxiv_1910_10347
