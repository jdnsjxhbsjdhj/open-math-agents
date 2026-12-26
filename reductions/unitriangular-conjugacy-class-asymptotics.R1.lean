import OMAStatements.S_unitriangular_conjugacy_class_asymptotics

-- Reduction unitriangular-conjugacy-class-asymptotics.R1 of "Asymptotics of the number of
-- conjugacy classes of the unitriangular group".
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_unitriangular_conjugacy_class_asymptotics_R1

open OMA.S_unitriangular_conjugacy_class_asymptotics

/-- **Upper bound.** For each `n ≥ 1` and `ε > 0`, large enough fields give at most
`(1 + ε) K_n q^(ν n)` conjugacy classes in `UT n F`.

The two one-sided bounds need different machinery, which is why they are separated. The upper
bound is the side where counting arguments bite: the conjugacy classes of `UT n F` are the
orbits of the adjoint action on the nilpotent algebra of strictly upper triangular matrices,
and bounding orbit numbers from above means bounding the number of possible "canonical forms",
which the Vera-López-Arregi method does by a combinatorial analysis of pivot patterns. That
method is also what verified Higman's conjecture - that `k(UT_n(q))` is a polynomial in `q` -
for all small `n`, so the techniques for the upper bound exist and are explicit; what is hard
is making them uniform in `n` so that the leading constant comes out as exactly `K_n`, with
`K_n = n / gcd(n, 6)` away from the exceptional `K_7 = 8`, and the exponent as
`ν_n = n(n + 6)/12`. Note the shape of the claim: it is an asymptotic in `q` at FIXED `n`, so a
proof may use any amount of `n`-dependent bookkeeping, which is exactly what the pivot analysis
provides. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
    ∀ (F : Type) [Field F] [Fintype F], Q ≤ Fintype.card F →
      (Nat.card (ConjClasses (UT n F)) : ℝ) ≤
        (1 + ε) * ((K n : ℝ) * (Fintype.card F : ℝ) ^ nu n)

/-- **Lower bound.** For each `n ≥ 1` and `ε > 0`, large enough fields give at least
`(1 - ε) K_n q^(ν n)` conjugacy classes in `UT n F`.

This is the constructive side: one must exhibit enough classes, i.e. produce a family of
matrices in the nilpotent algebra that are pairwise non-conjugate and number
`K_n q^(ν n)(1 - o(1))`. The count `ν_n = n(n + 6)/12` is not a round number, and the exception
at `n = 7` shows the family is delicate - the pattern `n / gcd(n, 6)` fails there and the
constant jumps to `8` - so a uniform construction has to be assembled from residue classes of
`n` modulo `6` with `n = 7` handled by hand. The natural approach is to produce classes with a
prescribed pattern of pivots and count the free parameters, each contributing a factor `q`;
getting the leading constant right then means counting the pivot patterns that achieve the
maximal number of free parameters, which is where `K_n` comes from. Separating this from the
upper bound matters because a proof of one gives no information about the other: the upper
bound is exhausted by canonical forms, the lower bound by explicit families. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
    ∀ (F : Type) [Field F] [Fintype F], Q ≤ Fintype.card F →
      (1 - ε) * ((K n : ℝ) * (Fintype.card F : ℝ) ^ nu n) ≤
        (Nat.card (ConjClasses (UT n F)) : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_unitriangular_conjugacy_class_asymptotics.main := by
  intro h1 h2 n hn ε hε
  obtain ⟨Q₁, hQ₁⟩ := h1 n hn (ε / 2) (by linarith)
  obtain ⟨Q₂, hQ₂⟩ := h2 n hn (ε / 2) (by linarith)
  refine ⟨max Q₁ Q₂, fun F _ _ hF => ?_⟩
  have hKpos : 0 < K n := by
    unfold K
    split
    · norm_num
    · exact Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 6))
        (Nat.gcd_pos_of_pos_right n (by norm_num))
  have hK : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hKpos
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (0 : ℝ) < (K n : ℝ) * (Fintype.card F : ℝ) ^ nu n := by positivity
  have hup := hQ₁ F (le_trans (le_max_left Q₁ Q₂) hF)
  have hlo := hQ₂ F (le_trans (le_max_right Q₁ Q₂) hF)
  rw [abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hc]
    nlinarith [hc, hε]
  · rw [sub_lt_comm, lt_div_iff₀ hc]
    nlinarith [hc, hε]

end OMA.R_unitriangular_conjugacy_class_asymptotics_R1
