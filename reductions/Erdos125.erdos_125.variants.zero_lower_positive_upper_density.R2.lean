import FormalConjectures.ErdosProblems.«125»

/-!
# Erdős Problem 125 (zero lower, positive upper density): an integer core

The target is a pair of real `liminf`/`limsup` statements about partial densities of `A + B`
(`A`: base-3 digits in `{0,1}`, `B`: base-4 digits in `{0,1}`). `H2` is the integer core on the
counting function `c(N) = |(A + B) ∩ [0, N)|`: for every `m`, arbitrarily large `N ≥ 1` have
`(m + 1) c(N) ≤ N`; and some `m ≥ 1` has `N ≤ m c(N)` for arbitrarily large `N ≥ 1`. `H1` is the
bridge: partial densities lie in `[0, 1]`, are frequently `≤ 1/(m+1)` for every `m` (so the
`liminf` is `0`) and frequently `≥ 1/m` (so the `limsup` is positive).
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2

open Filter Nat Pointwise

/-- Bridge: integer counting bounds give `lowerDensity = 0` and `upperDensity > 0`. -/
def H1 : Prop :=
  ((∀ m N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
      (m + 1) * (({ x : ℕ | (digits 3 x).toFinset ⊆ {0, 1} } +
        { x : ℕ | (digits 4 x).toFinset ⊆ {0, 1} }) ∩ Set.Iio N).ncard ≤ N) ∧
    (∃ m : ℕ, 1 ≤ m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
      N ≤ m * (({ x : ℕ | (digits 3 x).toFinset ⊆ {0, 1} } +
        { x : ℕ | (digits 4 x).toFinset ⊆ {0, 1} }) ∩ Set.Iio N).ncard)) →
    ({ x : ℕ | (digits 3 x).toFinset ⊆ {0, 1} } +
        { x : ℕ | (digits 4 x).toFinset ⊆ {0, 1} }).lowerDensity = 0 ∧
      0 < ({ x : ℕ | (digits 3 x).toFinset ⊆ {0, 1} } +
        { x : ℕ | (digits 4 x).toFinset ⊆ {0, 1} }).upperDensity

/-- Integer core: `c(N) ≤ N/(m+1)` infinitely often for every `m`, and `c(N) ≥ N/m` infinitely
often for some `m`. -/
def H2 : Prop :=
  (∀ m N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
      (m + 1) * (({ x : ℕ | (digits 3 x).toFinset ⊆ {0, 1} } +
        { x : ℕ | (digits 4 x).toFinset ⊆ {0, 1} }) ∩ Set.Iio N).ncard ≤ N) ∧
    (∃ m : ℕ, 1 ≤ m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
      N ≤ m * (({ x : ℕ | (digits 3 x).toFinset ⊆ {0, 1} } +
        { x : ℕ | (digits 4 x).toFinset ⊆ {0, 1} }) ∩ Set.Iio N).ncard)

theorem main : H1 → H2 →
    type_of% @Erdos125.erdos_125.variants.zero_lower_positive_upper_density :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2
