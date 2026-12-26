import Mathlib

/-!
# Can an `n`-crossing link invariant be expressed through Casimirs of order at most `2n`?

Source: https://mathoverflow.net/questions/240231

Hauke Reddmann asked whether the Reshetikhin–Turaev invariant of a knot or link with `n` crossings
colored by an irreducible representation `V_λ` of a quantum group `U_q(𝔤)` can be expressed using
Casimir invariants of order at most `2n` (starting with the quantum dimension as the 0th Casimir).
In particular, for the 2-crossing Hopf link with both components colored by the same irreducible
representation `V_λ`, the question asks whether the Hopf link invariant is determined by the
quantum dimension and the Casimirs of order at most `4`.

This file formalizes two natural readings of the 2-crossing (Hopf link) hypothesis:
* `OrdinaryCasimirHopf`: for every `N ≥ 2` (type `A_{N-1}`), the unnormalized Hopf link determinant
  `det (q ^ (a_i * a_j))` of a shifted dominant integral weight `a = λ + ρ` (with strictly
  decreasing nonnegative integer coordinates) is determined by its power sums of degree at most `4`
  (which determine all ordinary Casimir eigenvalues of order at most `4`, both in `𝔤𝔩_N` and,
  after centering by the common mean, in `𝔰𝔩_N`) and its multiset of positive gaps `a_i - a_j`
  for `i < j` (which determines the quantum dimension identically in `q`).
* `QuantumCasimirHopfSL2`: in rank one (`U_v(𝔰𝔩_2)`), for every real parameter `v > 1`, there is
  a fixed bivariate polynomial expressing the colored Hopf link invariant `[m²]_v` in terms of the
  quantum dimension `[m]_v` and the quantum quadratic Casimir eigenvalue `v^m + v^{-m}` for all
  `m ≥ 1`. (Allowing arbitrary set-theoretic functions of `v^m + v^{-m}` would change the rank-one
  answer because `m ↦ v^m + v^{-m}` is strictly increasing for `m ≥ 1` and `v > 1`.)

The theorem `main` asserts their disjunction, so disproving `main` refutes both readings.
-/

namespace OMA.S_mo_240231

/-- The `r`-th power sum of a weight tuple `a`. -/
def powerSum {N : ℕ} (a : Fin N → ℕ) (r : ℕ) : ℕ :=
  ∑ i : Fin N, a i ^ r

/-- The multiset of positive pairwise gaps `a_i - a_j` (`i < j`). For strictly decreasing `a`,
this determines the quantum dimension `∏_{i < j} (q^{a_i - a_j} - q^{a_j - a_i}) /
(q^{j - i} - q^{i - j})` identically in `q`. -/
def gapMultiset {N : ℕ} (a : Fin N → ℕ) : Multiset ℕ :=
  ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)).val.map
    (fun p => a p.1 - a p.2)

/-- Numerator determinant `det (q ^ (a_i * a_j))` of the colored Hopf link invariant in type
`A_{N-1}` (since `∑ a_i` is fixed by `powerSum a 1`, the `𝔰𝔩_N` centering factor is shared). -/
def hopfDet {N : ℕ} (a : Fin N → ℕ) (q : ℤ) : ℤ :=
  (Matrix.of fun i j => q ^ (a i * a j)).det

/-- Ordinary Casimirs reading of the Hopf link hypothesis in type `A_{N-1}`. -/
def OrdinaryCasimirHopf : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    ∀ a b : Fin N → ℕ,
      StrictAnti a → StrictAnti b →
      (∀ r ≤ 4, powerSum a r = powerSum b r) →
      gapMultiset a = gapMultiset b →
      ∀ q : ℤ, hopfDet a q = hopfDet b q

/-- Quantum dimension `[m]_v = (v^m - v^{-m}) / (v - v^{-1})` for the `m`-dimensional irreducible
representation of `U_v(𝔰𝔩_2)`. -/
noncomputable def qdimSL2 (v : ℝ) (m : ℕ) : ℝ :=
  (v ^ (m : ℤ) - v ^ (-(m : ℤ))) / (v - v ^ (-1 : ℤ))

/-- Quantum quadratic Casimir eigenvalue `v^m + v^{-m}` for the `m`-dimensional irreducible
representation of `U_v(𝔰𝔩_2)`. -/
noncomputable def qcasSL2 (v : ℝ) (m : ℕ) : ℝ :=
  v ^ (m : ℤ) + v ^ (-(m : ℤ))

/-- Unnormalized Hopf link invariant `[m²]_v` colored by the `m`-dimensional irreducible
representation of `U_v(𝔰𝔩_2)`. -/
noncomputable def hopfSL2 (v : ℝ) (m : ℕ) : ℝ :=
  (v ^ ((m ^ 2 : ℕ) : ℤ) - v ^ (-((m ^ 2 : ℕ) : ℤ))) / (v - v ^ (-1 : ℤ))

/-- Polynomial quantum Casimirs reading of the Hopf link hypothesis in rank one (`U_v(𝔰𝔩_2)`). -/
def QuantumCasimirHopfSL2 : Prop :=
  ∀ v : ℝ, 1 < v →
    ∃ P : MvPolynomial (Fin 2) ℝ,
      ∀ m : ℕ, 1 ≤ m →
        P.eval ![qdimSL2 v m, qcasSL2 v m] = hopfSL2 v m

/-- Either the ordinary Casimir reading (type `A_{N-1}`) or the polynomial quantum Casimir reading
(rank one `U_v(𝔰𝔩_2)`) of the 2-crossing Hopf link hypothesis holds. -/
theorem main : OrdinaryCasimirHopf ∨ QuantumCasimirHopfSL2 := by
  sorry

end OMA.S_mo_240231
