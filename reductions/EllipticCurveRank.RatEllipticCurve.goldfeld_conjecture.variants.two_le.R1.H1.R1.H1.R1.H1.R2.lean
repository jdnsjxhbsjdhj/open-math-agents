import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Analytic preprocessing reduction for positive squarefree twists `a ≡ 1 (mod 4)` of rank `≥ 2`.
We reduce the full interval `[1, H]` to dyadic intervals `(H / 2, H]` (`H3`), condition on the
local congruence class modulo `8 * |4 A^3 + 27 B^2|^2` (fixing the local twist at `2`, `∞`, and
every prime of bad reduction of `E`), restrict to the Hardy–Ramanujan typical prime-factor window
around `∑_{p ≤ H} 1/p` (`H2`), and prune `(Nat.log 2 H / 4)`-smooth numbers (`H4`). -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2

open EllipticCurveRank Finset Filter
open scoped Topology Classical

/-- Analytic core: for every elliptic curve `E` over `ℚ` and every local congruence class `c`
modulo `8 * |4 A^3 + 27 B^2|^2` with `c ≡ 1 (mod 4)`, the density of positive squarefree
non-smooth twists in `(H / 2, H]` in class `c` with typical number of prime factors and
Mordell–Weil rank at least `2` tends to `0`. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (c : ℕ),
    c < 8 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs ^ 2 →
    c % 4 = 1 →
    Tendsto (fun H : ℕ ↦
      (((Ioc (H / 2) H).filter (fun a : ℕ ↦
        Squarefree a ∧
        a % (8 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs ^ 2) = c ∧
        |(ArithmeticFunction.cardDistinctFactors a : ℝ) -
            ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p| ≤
          (1 / 2 : ℝ) * ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p ∧
        a ∉ Nat.smoothNumbers (Nat.log 2 H / 4) ∧
        2 ≤ E.twistRank (a : ℤ))).card : ℝ) / H) atTop (𝓝 0)

/-- Hardy–Ramanujan–Turán theorem: the number of distinct prime factors `ω(a)` has normal
order `∑_{p ≤ H} 1 / p`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun H : ℕ ↦
      (((Icc 1 H).filter (fun a : ℕ ↦
        ε * ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p <
          |(ArithmeticFunction.cardDistinctFactors a : ℝ) -
            ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p|)).card : ℝ) / H) atTop (𝓝 0)

/-- Dyadic-interval reduction: if a predicate on `ℕ` has density zero on dyadic intervals
`(H / 2, H]`, then it has density zero on `[1, H]`. -/
def H3 : Prop :=
  ∀ (P : ℕ → Prop) [DecidablePred P],
    Tendsto (fun H : ℕ ↦ (((Ioc (H / 2) H).filter P).card : ℝ) / H) atTop (𝓝 0) →
    Tendsto (fun H : ℕ ↦ (((Icc 1 H).filter P).card : ℝ) / H) atTop (𝓝 0)

/-- Smooth-number pruning: integers up to `H` whose prime factors are all `< Nat.log 2 H / 4`
have density zero. -/
def H4 : Prop :=
  Tendsto (fun H : ℕ ↦
    ((Nat.smoothNumbersUpTo H (Nat.log 2 H / 4)).card : ℝ) / H) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1.H1 := by
  intro hcore hturan hdyad hsmooth E
  apply hdyad (fun a : ℕ ↦ Squarefree a ∧ a % 4 = 1 ∧ 2 ≤ E.twistRank (a : ℤ))
  let M : ℕ := 8 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs ^ 2
  have hMpos : 0 < M := by
    have hΔ : 0 < (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs := Int.natAbs_pos.mpr E.Δ_ne_zero
    dsimp [M]
    positivity
  let C : Finset ℕ := (range M).filter (fun c : ℕ ↦ c % 4 = 1)
  let S (H : ℕ) : ℝ := ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p
  let good (c H : ℕ) : Finset ℕ :=
    (Ioc (H / 2) H).filter (fun a : ℕ ↦
      Squarefree a ∧ a % M = c ∧
      |(ArithmeticFunction.cardDistinctFactors a : ℝ) - S H| ≤ (1 / 2 : ℝ) * S H ∧
      a ∉ Nat.smoothNumbers (Nat.log 2 H / 4) ∧
      2 ≤ E.twistRank (a : ℤ))
  let badOmega (H : ℕ) : Finset ℕ :=
    (Icc 1 H).filter (fun a : ℕ ↦
      (1 / 2 : ℝ) * S H < |(ArithmeticFunction.cardDistinctFactors a : ℝ) - S H|)
  let badSmooth (H : ℕ) : Finset ℕ := Nat.smoothNumbersUpTo H (Nat.log 2 H / 4)
  have hsum_good : Tendsto (fun H : ℕ ↦ ∑ c ∈ C, ((good c H).card : ℝ) / H) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _c ∈ C, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum C fun c hc ↦ ?_
    obtain ⟨hcM, hc4⟩ := mem_filter.mp hc
    exact hcore E c (mem_range.mp hcM) hc4
  have hbadO : Tendsto (fun H : ℕ ↦ ((badOmega H).card : ℝ) / H) atTop (𝓝 0) :=
    hturan (1 / 2) (by norm_num)
  have hupper : Tendsto
      (fun H : ℕ ↦
        (∑ c ∈ C, ((good c H).card : ℝ) / H) +
          ((badOmega H).card : ℝ) / H +
          ((badSmooth H).card : ℝ) / H)
      atTop (𝓝 0) := by
    simpa using (hsum_good.add hbadO).add hsmooth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun H ↦ by positivity
  · refine Eventually.of_forall fun H ↦ ?_
    let T : Finset ℕ :=
      (Ioc (H / 2) H).filter (fun a : ℕ ↦ Squarefree a ∧ a % 4 = 1 ∧ 2 ≤ E.twistRank (a : ℤ))
    have hsub : T ⊆ (C.biUnion (fun c ↦ good c H)) ∪ badOmega H ∪ badSmooth H := by
      intro a ha
      obtain ⟨haIoc, hsq, ha4, hrk⟩ := mem_filter.mp ha
      obtain ⟨haLo, haHi⟩ := mem_Ioc.mp haIoc
      by_cases hsm : a ∈ Nat.smoothNumbers (Nat.log 2 H / 4)
      · exact mem_union_right _ (Nat.mem_smoothNumbersUpTo.mpr ⟨haHi, hsm⟩)
      · apply mem_union_left
        by_cases hom : (1 / 2 : ℝ) * S H <
            |(ArithmeticFunction.cardDistinctFactors a : ℝ) - S H|
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, haHi⟩, hom⟩)
        · apply mem_union_left
          refine mem_biUnion.mpr ⟨a % M, ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hMpos), ?_⟩
            have h4M : 4 ∣ M := ⟨2 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs ^ 2, by dsimp [M]; ring⟩
            rw [Nat.mod_mod_of_dvd a h4M]
            exact ha4
          · exact mem_filter.mpr ⟨haIoc, hsq, rfl, not_lt.mp hom, hsm, hrk⟩
    have hcardNat : T.card ≤
        (∑ c ∈ C, (good c H).card) + (badOmega H).card + (badSmooth H).card := by
      calc
        T.card ≤ ((C.biUnion (fun c ↦ good c H)) ∪ badOmega H ∪ badSmooth H).card :=
          card_le_card hsub
        _ ≤ ((C.biUnion (fun c ↦ good c H)) ∪ badOmega H).card + (badSmooth H).card :=
          card_union_le _ _
        _ ≤ (C.biUnion (fun c ↦ good c H)).card + (badOmega H).card + (badSmooth H).card :=
          Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ (∑ c ∈ C, (good c H).card) + (badOmega H).card + (badSmooth H).card :=
          Nat.add_le_add_right (Nat.add_le_add_right card_biUnion_le _) _
    have hcardReal : (T.card : ℝ) ≤
        (∑ c ∈ C, ((good c H).card : ℝ)) + ((badOmega H).card : ℝ) + ((badSmooth H).card : ℝ) := by
      exact_mod_cast hcardNat
    calc
      (T.card : ℝ) / H
          ≤ ((∑ c ∈ C, ((good c H).card : ℝ)) + ((badOmega H).card : ℝ) +
              ((badSmooth H).card : ℝ)) / H :=
            div_le_div_of_nonneg_right hcardReal (Nat.cast_nonneg H)
      _ = (∑ c ∈ C, ((good c H).card : ℝ) / H) +
            ((badOmega H).card : ℝ) / H +
            ((badSmooth H).card : ℝ) / H := by
          rw [add_div, add_div, sum_div]

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2
