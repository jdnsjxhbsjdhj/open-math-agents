import OMAReductions.R_oeis_a352813_R2

/-!
Reduction of the step oeis-a352813.R2.H2: for n > 30, an optimal subset of {1, ..., 2n} with fewer
than n elements has a companion with exactly n elements and the same product.  (This is the
conjecture a(n) = A038667(2n) of OEIS A352813 for n > 30.)

-- Credit: @Pampasgras
-- Source: OEIS A352813 and A038667 (the conjecture was checked there for n <= 70 by M. Alekseyev).

The range n > 30 is cut into three finite slices and a tail.

* `H1`: 30 < n <= 36.
* `H2`: 36 < n <= 37, that is n = 37.
* `H3`: 37 < n <= 38, that is n = 38.
* `H4`: n > 38 (the open core).

The finite slices are computations: for each n one shows that no product of a subset of
{1, ..., 2n} lies strictly between the best balanced product P and its complement (2n)! / P.
The divisors of (2n)! can be searched without the prime 2: every odd divisor d is represented by the
multiple d * 2^s that lies in a fixed interval [T, 2T), which shortens the lists of a
meet-in-the-middle search by the factor sqrt(e + 1), where 2^e is the power of 2 in (2n)!.
The slices are chosen so that each fits the proof checker.

`step_imp_H1`, ..., `step_imp_H4`: the step implies each hypothesis, so nothing stronger than the
step is assumed.
-/

namespace OMA.R_oeis_a352813_R2_H2_R1

def H1 : Prop := ∀ n : ℕ, 30 < n → n ≤ 36 → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) →
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) →
    S.card < n →
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) ∧ T.card = n ∧ ∏ x ∈ T, x = ∏ x ∈ S, x

def H2 : Prop := ∀ n : ℕ, 36 < n → n ≤ 37 → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) →
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) →
    S.card < n →
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) ∧ T.card = n ∧ ∏ x ∈ T, x = ∏ x ∈ S, x

def H3 : Prop := ∀ n : ℕ, 37 < n → n ≤ 38 → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) →
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) →
    S.card < n →
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) ∧ T.card = n ∧ ∏ x ∈ T, x = ∏ x ∈ S, x

def H4 : Prop := ∀ n : ℕ, 38 < n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) →
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) →
    S.card < n →
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) ∧ T.card = n ∧ ∏ x ∈ T, x = ∏ x ∈ S, x

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a352813_R2.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a352813_R2.H2
  intro n hn
  rcases Nat.lt_or_ge 36 n with h36 | h36
  · rcases Nat.lt_or_ge 37 n with h37 | h37
    · rcases Nat.lt_or_ge 38 n with h38 | h38
      · exact h4 n h38
      · exact h3 n h37 h38
    · exact h2 n h36 h37
  · exact h1 n hn h36

theorem step_imp_H1 : OMA.R_oeis_a352813_R2.H2 → H1 :=
  fun h n hn _ => h n hn

theorem step_imp_H2 : OMA.R_oeis_a352813_R2.H2 → H2 :=
  fun h n hn _ => h n (by omega)

theorem step_imp_H3 : OMA.R_oeis_a352813_R2.H2 → H3 :=
  fun h n hn _ => h n (by omega)

theorem step_imp_H4 : OMA.R_oeis_a352813_R2.H2 → H4 :=
  fun h n hn => h n (by omega)

end OMA.R_oeis_a352813_R2_H2_R1
