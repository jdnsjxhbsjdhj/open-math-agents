import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R4
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
Reduction `Erdos1160.erdos_1160.variants.sum.R4.H1.R1` of the large-odd-part step
`Erdos1160.erdos_1160.variants.sum.R4.H1`.

Peels off two unconditionally provable regimes from `R4.H1`:
* `H1`: Cubic small-order regime `14 * n * (Nat.log 2 n + 1) ^ 2 ≤ m ^ 3` (expanding
  `R4.H3`'s `n * n ≤ m` to `n ≲ m ^ 3 / (14 * (log₂ m) ^ 2)` via the `log₂ n`-generator
  Cayley embedding `g n ≤ (n!) ^ (Nat.log 2 n)` against Higman's lower bound).
* `H2`: All prime, prime-square, and semiprime orders `n = p, p ^ 2, p * q`
  (`g n ≤ 2` against Higman's `2 * 2 ^ m ≤ g (2 ^ m)`).
* `H3`: Remaining orders with `m ^ 3 < 14 * n * (Nat.log 2 n + 1) ^ 2` and `Ω(n) ≥ 3`.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R4_H1_R1

/-- Cubic small-order bound: every `n ≥ 1` with `14 * n * (Nat.log 2 n + 1) ^ 2 ≤ m ^ 3`
eventually satisfies `2 ^ m * g n ≤ g (2 ^ m)`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 1 ≤ n →
    14 * n * (Nat.log 2 n + 1) ^ 2 ≤ m ^ 3 → 2 ^ m * g n ≤ g (2 ^ m)

/-- All prime, prime-square, and semiprime orders eventually save the factor `2 ^ m`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
    (n.Prime ∨ (∃ p : ℕ, p.Prime ∧ n = p ^ 2) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q)) →
    2 ^ m * g n ≤ g (2 ^ m)

/-- Remaining bulk of `R4.H1`: orders exceeding the cubic small-order threshold and having
at least three prime factors counted with multiplicity. -/
def H3 : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ico 1 (2 ^ (k + r)),
    ¬ 2 ^ k ∣ n →
    (k + r) ^ 3 < 14 * n * (Nat.log 2 n + 1) ^ 2 →
    ¬ n.Prime →
    (∀ p : ℕ, p.Prime → n ≠ p ^ 2) →
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → n ≠ p * q) →
    2 ^ (k + r) * g n ≤ g (2 ^ (k + r))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_variants_sum_R4.H1 := by
  intro h1 h2 h3
  obtain ⟨r, hr, hbulk⟩ := h3
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp h1
  obtain ⟨M2, hM2⟩ := eventually_atTop.mp h2
  obtain ⟨K3, hK3⟩ := eventually_atTop.mp hbulk
  refine ⟨r, hr, eventually_atTop.mpr ⟨M1 + M2 + K3, fun k hk n hn hndvd _ => ?_⟩⟩
  have hnpos : 1 ≤ n := (Finset.mem_Ico.mp hn).1
  by_cases hsmall : 14 * n * (Nat.log 2 n + 1) ^ 2 ≤ (k + r) ^ 3
  · exact hM1 (k + r) (by omega) n hnpos hsmall
  by_cases hpr : n.Prime
  · exact hM2 (k + r) (by omega) n (.inl hpr)
  by_cases hsq : ∃ p : ℕ, p.Prime ∧ n = p ^ 2
  · exact hM2 (k + r) (by omega) n (.inr (.inl hsq))
  by_cases hsemi : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q
  · exact hM2 (k + r) (by omega) n (.inr (.inr hsemi))
  exact hK3 k (by omega) n hn hndvd (by omega) hpr
    (fun p hp hp2 => hsq ⟨p, hp, hp2⟩)
    (fun p q hp hq hpq hpq_eq => hsemi ⟨p, q, hp, hq, hpq, hpq_eq⟩)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R4_H1_R1
