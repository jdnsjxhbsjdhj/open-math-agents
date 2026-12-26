import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Polynomiality of rank-one nested instanton virtual Euler characteristics

Bonelli, Fasola, and Tanzini (*Flags of sheaves, quivers and symmetric polynomials*,
arXiv:1911.12787, Section 3.1, Conjecture 1) evaluate by torus localization the
equivariant virtual holomorphic Euler characteristic of the rank-one nested instanton
moduli space for a nesting profile `n₀ ≥ n₁ ≥ ⋯ ≥ n_N ≥ 0`. Writing `q = q₁⁻¹` and
`t = q₂⁻¹`, the contribution of a fixed outer partition `μ₀` of `n₀` is
`P_{μ₀}(q, t) / N_{μ₀}(q, t)`, where `P_{μ₀}(q, t)` sums the localization weights
`T_{μ₀, μ₁}(q₁, q₂) · W_{μ₀, …, μ_N}(q₁, q₂)` (with the initial `k = 1` factor paired
with the empty partition and divided by `(1 - q t)^N` from the `N · T₁ T₂` virtual
tangent term) over all nested partitions `μ₁ ⊆ ⋯ ⊆ μ_N ⊆ μ₀` with `|μ₀ \ μ_k| = n_k`.

They conjecture that `P_{μ₀}(q, t) = Q_{μ₀}(q, t) / (1 - q t)^N` for some polynomial
`Q_{μ₀}(q, t) ∈ ℤ[q, t]`.
-/

namespace OMA.S_arxiv_1911_12787

/-- An integer partition represented as a nonincreasing list of positive parts. -/
def IsPartition (μ : List ℕ) : Prop :=
  μ.Pairwise (· ≥ ·) ∧ ∀ x ∈ μ, 0 < x

/-- The 1-indexed `j`-th part `μ_j` of a partition `μ` (zero beyond its length). -/
def part (μ : List ℕ) (j : ℕ) : ℕ :=
  μ.getD (j - 1) 0

/-- The 1-indexed `i`-th part `μ'_i` of the conjugate partition `μ'`. -/
def conjPart (μ : List ℕ) (i : ℕ) : ℕ :=
  ((Finset.Icc 1 μ.length).filter fun j => i ≤ part μ j).card

/-- Inclusion `μ ⊆ ν` of Young diagrams. -/
abbrev SubPartition (μ ν : List ℕ) : Prop :=
  μ.length ≤ ν.length ∧ ∀ j ∈ Finset.Icc 1 μ.length, part μ j ≤ part ν j

/-- All partitions `μ` whose Young diagram is contained in that of `ν`. -/
def subPartitions : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | r :: rs =>
    {[]} ∪ (Finset.Icc 1 r).biUnion fun a =>
      ((subPartitions rs).filter fun tail => tail.headD 0 ≤ a).image fun tail => a :: tail

/-- All `N`-tuples of nested partitions `μ₁ ⊆ ⋯ ⊆ μ_N ⊆ μ₀` with `|μ₀ \ μ_k| = n_k`. -/
def nestedFlags (N : ℕ) (n : Fin N → ℕ) (μ₀ : List ℕ) : Finset (Fin N → List ℕ) :=
  (Fintype.piFinset fun _ : Fin N => subPartitions μ₀).filter fun μ =>
    (∀ k : Fin N, (μ k).sum + n k = μ₀.sum) ∧
      ∀ j k : Fin N, j ≤ k → SubPartition (μ j) (μ k)

/-- The field of rational functions `ℚ(q, t)` realized as `Frac(ℤ[q, t])`. -/
abbrev RatFuncQT : Type :=
  FractionRing (MvPolynomial (Fin 2) ℤ)

/-- The equivariant parameter `q = q₁⁻¹` in `Frac(ℤ[q, t])`. -/
noncomputable def varQ : RatFuncQT :=
  algebraMap (MvPolynomial (Fin 2) ℤ) RatFuncQT (MvPolynomial.X 0)

/-- The equivariant parameter `t = q₂⁻¹` in `Frac(ℤ[q, t])`. -/
noncomputable def varT : RatFuncQT :=
  algebraMap (MvPolynomial (Fin 2) ℤ) RatFuncQT (MvPolynomial.X 1)

/-- The Laurent monomial `q^a t^b` in `Frac(ℤ[q, t])`. -/
noncomputable def laurentMonom (a b : ℤ) : RatFuncQT :=
  varQ ^ a * varT ^ b

/-- The preceding partition in a nested tuple (`∅` for `k = 1`, `μ_{k-1}` for `k ≥ 2`). -/
def prevPartition {N : ℕ} (μ : Fin N → List ℕ) (k : Fin N) : List ℕ :=
  ([] :: (List.finRange N).map μ).getD k.1 []

/-- The localization factor `T_{μ₀, μ₁}(q⁻¹, t⁻¹)`. -/
noncomputable def factorT (μ₀ μ₁ : List ℕ) : RatFuncQT :=
  ∏ i ∈ Finset.Icc 1 (part μ₀ 1),
    ∏ j ∈ Finset.Icc 1 (conjPart μ₀ i - conjPart μ₁ i),
      (1 - varQ ^ i * varT ^ (j + conjPart μ₁ i))

/-- The localization factor `W_{μ₀, …, μ_N}(q⁻¹, t⁻¹)`. -/
noncomputable def factorW (N : ℕ) (μ₀ : List ℕ) (μ : Fin N → List ℕ) : RatFuncQT :=
  ∏ k : Fin N,
    ∏ i ∈ Finset.Icc 1 (part μ₀ 1),
      ∏ j ∈ Finset.Icc 1 μ₀.length,
        ((1 - laurentMonom ((i : ℤ) - (part (μ k) j : ℤ))
            ((conjPart μ₀ i : ℤ) + 1 - (j : ℤ))) *
         (1 - laurentMonom ((i : ℤ) - (part (prevPartition μ k) j : ℤ))
            ((conjPart (μ k) i : ℤ) + 1 - (j : ℤ)))) /
        ((1 - laurentMonom ((i : ℤ) - (part (μ k) j : ℤ))
            ((conjPart (μ k) i : ℤ) + 1 - (j : ℤ))) *
         (1 - laurentMonom ((i : ℤ) - (part (prevPartition μ k) j : ℤ))
            ((conjPart μ₀ i : ℤ) + 1 - (j : ℤ))))

/-- The fixed-`μ₀` numerator `P_{μ₀}(q, t)` of the rank-one virtual Euler characteristic. -/
noncomputable def nestedEulerNumerator (N : ℕ) (n : Fin N → ℕ) (μ₀ : List ℕ) : RatFuncQT :=
  (∑ μ ∈ nestedFlags N n μ₀,
    factorT μ₀ (((List.finRange N).map μ).headD []) * factorW N μ₀ μ) /
    (1 - varQ * varT) ^ N

/-- Bonelli–Fasola–Tanzini polynomiality conjecture (Conjecture 1 of arXiv:1911.12787):
for every nesting length `N ≥ 1`, every profile `n₀ ≥ n₁ ≥ ⋯ ≥ n_N ≥ 0`, and every
partition `μ₀` of `n₀`, there exists `Q ∈ ℤ[q, t]` with
`P_{μ₀}(q, t) = Q(q, t) / (1 - q t)^N`. -/
theorem main :
    ∀ (N : ℕ), 1 ≤ N → ∀ (n₀ : ℕ) (n : Fin N → ℕ),
      (∀ k : Fin N, n k ≤ n₀) → Antitone n →
      ∀ (μ₀ : List ℕ), IsPartition μ₀ → μ₀.sum = n₀ →
      ∃ Q : MvPolynomial (Fin 2) ℤ,
        nestedEulerNumerator N n μ₀ =
          algebraMap (MvPolynomial (Fin 2) ℤ) RatFuncQT Q / (1 - varQ * varT) ^ N := by
  sorry

end OMA.S_arxiv_1911_12787
