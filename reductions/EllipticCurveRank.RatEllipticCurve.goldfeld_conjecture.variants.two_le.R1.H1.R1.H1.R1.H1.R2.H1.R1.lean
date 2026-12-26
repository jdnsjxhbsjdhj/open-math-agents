import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-! Smith (2025, Section 1.1) 2-torsion and 2-isogeny classification reduction for the dyadic
congruence-class analytic core `R2.H1`, together with squarefree-gcd congruence pruning.
Every rational elliptic curve `E` falls into one of three regimes:
  1. Cases I and II (no balanced 2-isogeny and not Case III), handled by `H1`;
  2. Cases IV and V (admits a balanced 2-isogeny), handled by `H2`;
  3. Case III (unique rational 2-torsion point whose Velu 2-isogenous reduced model `E0` has
     full rational 2-torsion and therefore lies in Case I, IV, or V), transferred to `E0`
     using Velu 2-isogeny invariance of `twistRank` (`H3`) and finite union over the admissible
     residue classes modulo `8 * |4 * E0.A^3 + 27 * E0.B^2|^2`.
Residue classes `c` whose gcd with `8 * |4 * E.A^3 + 27 * E.B^2|^2` is not squarefree contain
no squarefree twists and are eliminated directly in `main`. -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H1_R1

open EllipticCurveRank Finset Filter
open scoped Topology Classical

private lemma exists_reduced_model (A₀ B₀ : ℤ) (hΔ : 4 * A₀ ^ 3 + 27 * B₀ ^ 2 ≠ 0) :
    ∃ (E₀ : RatEllipticCurve) (g : ℕ), 0 < g ∧
      (g : ℤ) ^ 4 * E₀.A = A₀ ∧ (g : ℤ) ^ 6 * E₀.B = B₀ := by
  have haux : ∀ n : ℕ, ∀ A B : ℤ, (4 * A ^ 3 + 27 * B ^ 2).natAbs ≤ n →
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      ∃ (E₀ : RatEllipticCurve) (g : ℕ), 0 < g ∧
        (g : ℤ) ^ 4 * E₀.A = A ∧ (g : ℤ) ^ 6 * E₀.B = B := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro A B hle hne
      by_cases hred : ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ A ∧ (p ^ 6 : ℤ) ∣ B)
      · exact ⟨⟨A, B, hred, hne⟩, 1, Nat.one_pos, by simp, by simp⟩
      · push Not at hred
        obtain ⟨p, hp, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hred
        have hp_pos : 0 < p := hp.pos
        have hΔeq : 4 * A ^ 3 + 27 * B ^ 2 = (p : ℤ) ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by
          rw [ha, hb]; ring
        have hne' : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hΔeq; exact hne hΔeq
        have habs : (4 * A ^ 3 + 27 * B ^ 2).natAbs =
            p ^ 12 * (4 * a ^ 3 + 27 * b ^ 2).natAbs := by
          rw [hΔeq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hpos' : 0 < (4 * a ^ 3 + 27 * b ^ 2).natAbs := Int.natAbs_pos.mpr hne'
        have hp12 : 1 < p ^ 12 := one_lt_pow₀ hp.one_lt (by decide)
        have hlt : (4 * a ^ 3 + 27 * b ^ 2).natAbs < n := by
          have h1 : (4 * a ^ 3 + 27 * b ^ 2).natAbs <
              p ^ 12 * (4 * a ^ 3 + 27 * b ^ 2).natAbs :=
            lt_mul_of_one_lt_left hpos' hp12
          omega
        obtain ⟨E₀, g, hg, hA, hB⟩ := ih _ hlt a b (le_refl _) hne'
        refine ⟨E₀, p * g, Nat.mul_pos hp_pos hg, ?_, ?_⟩
        · rw [ha, ← hA]; push_cast; ring
        · rw [hb, ← hB]; push_cast; ring
  exact haux _ A₀ B₀ (le_refl _) hΔ

private lemma sq_of_mul_sq {g : ℕ} (hg : 0 < g) {k s : ℤ}
    (h : ((g : ℤ) ^ 2) ^ 2 * k = s ^ 2) : ∃ t : ℤ, t ^ 2 = k := by
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hg.ne')
  have hdvd : (g : ℤ) ^ 2 ∣ s := by
    have hnat : (g ^ 2) ^ 2 ∣ s.natAbs ^ 2 := by
      refine ⟨k.natAbs, ?_⟩
      have habs := congrArg Int.natAbs h
      simpa [Int.natAbs_mul, Int.natAbs_pow] using habs.symm
    simpa using Int.natCast_dvd.mpr ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hnat)
  obtain ⟨t, rfl⟩ := hdvd
  refine ⟨t, ?_⟩
  have hmul : ((g : ℤ) ^ 2) ^ 2 * t ^ 2 = ((g : ℤ) ^ 2) ^ 2 * k := by
    calc ((g : ℤ) ^ 2) ^ 2 * t ^ 2 = ((g : ℤ) ^ 2 * t) ^ 2 := by ring
      _ = ((g : ℤ) ^ 2) ^ 2 * k := h.symm
  exact mul_left_cancel₀ (pow_ne_zero 2 hg2) hmul

private lemma velu_not_caseIII {E E₀ : RatEllipticCurve} {e u : ℤ} {g : ℕ} (hg : 0 < g)
    (hu : u ^ 2 = 3 * e ^ 2 + E.A)
    (hA₀ : (g : ℤ) ^ 4 * E₀.A = -15 * e ^ 2 - 4 * E.A)
    (hB₀ : (g : ℤ) ^ 6 * E₀.B = -22 * e ^ 3 - 8 * E.A * e) :
    ¬ (∃ r : ℤ, r ^ 3 + E₀.A * r + E₀.B = 0 ∧
      (¬ ∃ t : ℤ, t ^ 2 = -(3 * r ^ 2 + 4 * E₀.A)) ∧
      (∃ u' : ℤ, u' ^ 2 = 3 * r ^ 2 + E₀.A)) := by
  rintro ⟨r, hr, hnot, _⟩
  apply hnot
  set X : ℤ := (g : ℤ) ^ 2 * r
  have hpoly : (X - (-2 * e)) * (X - (e + 2 * u)) * (X - (e - 2 * u)) = 0 := by
    have hfac : (X - (-2 * e)) * (X - (e + 2 * u)) * (X - (e - 2 * u)) =
        X ^ 3 + (-15 * e ^ 2 - 4 * E.A) * X + (-22 * e ^ 3 - 8 * E.A * e) := by
      linear_combination (-4 * X - 8 * e) * hu
    rw [hfac, ← hA₀, ← hB₀]
    dsimp only [X]
    linear_combination (g : ℤ) ^ 6 * hr
  have hquad : ((g : ℤ) ^ 2) ^ 2 * (-(3 * r ^ 2 + 4 * E₀.A)) =
      -(3 * X ^ 2 + 4 * (-15 * e ^ 2 - 4 * E.A)) := by
    rw [← hA₀]; dsimp only [X]; ring
  rcases mul_eq_zero.mp hpoly with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have hX : X = -2 * e := sub_eq_zero.mp h1
      refine sq_of_mul_sq hg (s := 4 * u) ?_
      rw [hquad, hX]; linear_combination -16 * hu
    · have hX : X = e + 2 * u := sub_eq_zero.mp h2
      refine sq_of_mul_sq hg (s := 3 * e - 2 * u) ?_
      rw [hquad, hX]; linear_combination -16 * hu
  · have hX : X = e - 2 * u := sub_eq_zero.mp h3
    refine sq_of_mul_sq hg (s := 3 * e + 2 * u) ?_
    rw [hquad, hX]; linear_combination -16 * hu

private lemma squarefree_gcd_of_mod {a M c : ℕ} (hsq : Squarefree a) (hmod : a % M = c) :
    Squarefree (Nat.gcd c M) := by
  have hgcd : Nat.gcd c M = Nat.gcd a M := by
    rw [← hmod, ← Nat.gcd_rec, Nat.gcd_comm]
  rw [hgcd]
  exact hsq.squarefree_of_dvd (Nat.gcd_dvd_left a M)

/-- Smith (2022, Theorem 1.2) analytic core: curves without a balanced 2-isogeny and outside
Case III, on admissible local congruence classes modulo `8 * |4 * A^3 + 27 * B^2|^2`. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    (¬ ∃ e : ℤ, e ^ 3 + E.A * e + E.B = 0 ∧
      ∃ v : ℤ, v ^ 2 = -(3 * e ^ 2 + 4 * E.A) * (3 * e ^ 2 + E.A)) →
    (¬ ∃ e : ℤ, e ^ 3 + E.A * e + E.B = 0 ∧
      (¬ ∃ t : ℤ, t ^ 2 = -(3 * e ^ 2 + 4 * E.A)) ∧
      (∃ u : ℤ, u ^ 2 = 3 * e ^ 2 + E.A)) →
    ∀ c : ℕ,
      c < 8 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs ^ 2 →
      c % 4 = 1 →
      Squarefree (Nat.gcd c (8 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs ^ 2)) →
      Tendsto (fun H : ℕ ↦
        (((Ioc (H / 2) H).filter (fun a : ℕ ↦
          Squarefree a ∧
          a % (8 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs ^ 2) = c ∧
          |(ArithmeticFunction.cardDistinctFactors a : ℝ) -
              ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p| ≤
            (1 / 2 : ℝ) * ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p ∧
          a ∉ Nat.smoothNumbers (Nat.log 2 H / 4) ∧
          2 ≤ E.twistRank (a : ℤ))).card : ℝ) / H) atTop (𝓝 0)

/-- Smith (2025, Theorem 1.7) analytic core: curves admitting a balanced 2-isogeny, on
admissible local congruence classes modulo `8 * |4 * A^3 + 27 * B^2|^2`. -/
def H2 : Prop :=
  ∀ E : RatEllipticCurve,
    (∃ e : ℤ, e ^ 3 + E.A * e + E.B = 0 ∧
      ∃ v : ℤ, v ^ 2 = -(3 * e ^ 2 + 4 * E.A) * (3 * e ^ 2 + E.A)) →
    ∀ c : ℕ,
      c < 8 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs ^ 2 →
      c % 4 = 1 →
      Squarefree (Nat.gcd c (8 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs ^ 2)) →
      Tendsto (fun H : ℕ ↦
        (((Ioc (H / 2) H).filter (fun a : ℕ ↦
          Squarefree a ∧
          a % (8 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs ^ 2) = c ∧
          |(ArithmeticFunction.cardDistinctFactors a : ℝ) -
              ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p| ≤
            (1 / 2 : ℝ) * ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p ∧
          a ∉ Nat.smoothNumbers (Nat.log 2 H / 4) ∧
          2 ≤ E.twistRank (a : ℤ))).card : ℝ) / H) atTop (𝓝 0)

/-- Velu 2-isogeny invariance of Mordell-Weil rank across all nonzero quadratic twists. -/
def H3 : Prop :=
  ∀ (E E₀ : RatEllipticCurve) (e : ℤ) (g : ℕ), 0 < g →
    e ^ 3 + E.A * e + E.B = 0 →
    (g : ℤ) ^ 4 * E₀.A = -15 * e ^ 2 - 4 * E.A →
    (g : ℤ) ^ 6 * E₀.B = -22 * e ^ 3 - 8 * E.A * e →
    ∀ d : ℤ, d ≠ 0 → E.twistRank d = E₀.twistRank d

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 h3 E c hcM hc4
  let M (F : RatEllipticCurve) : ℕ := 8 * (4 * F.A ^ 3 + 27 * F.B ^ 2).natAbs ^ 2
  let good (F : RatEllipticCurve) (r H : ℕ) : Finset ℕ :=
    (Ioc (H / 2) H).filter (fun a : ℕ ↦
      Squarefree a ∧
      a % M F = r ∧
      |(ArithmeticFunction.cardDistinctFactors a : ℝ) -
          ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p| ≤
        (1 / 2 : ℝ) * ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p ∧
      a ∉ Nat.smoothNumbers (Nat.log 2 H / 4) ∧
      2 ≤ F.twistRank (a : ℤ))
  by_cases hgcd : Squarefree (Nat.gcd c (M E))
  · by_cases hbal : ∃ e : ℤ, e ^ 3 + E.A * e + E.B = 0 ∧
        ∃ v : ℤ, v ^ 2 = -(3 * e ^ 2 + 4 * E.A) * (3 * e ^ 2 + E.A)
    · exact h2 E hbal c hcM hc4 hgcd
    · by_cases hc3 : ∃ e : ℤ, e ^ 3 + E.A * e + E.B = 0 ∧
          (¬ ∃ t : ℤ, t ^ 2 = -(3 * e ^ 2 + 4 * E.A)) ∧
          (∃ u : ℤ, u ^ 2 = 3 * e ^ 2 + E.A)
      · obtain ⟨e, he, _, u, hu⟩ := hc3
        have hB : E.B = -e ^ 3 - E.A * e := by linarith
        have hΔE : 4 * E.A ^ 3 + 27 * E.B ^ 2 = (3 * e ^ 2 + E.A) ^ 2 * (3 * e ^ 2 + 4 * E.A) := by
          rw [hB]; ring
        have hΔ_ne := E.Δ_ne_zero
        rw [hΔE] at hΔ_ne
        have h1_ne : 3 * e ^ 2 + E.A ≠ 0 := by
          intro h0; apply hΔ_ne; rw [h0]; ring
        have h2_ne : 3 * e ^ 2 + 4 * E.A ≠ 0 := by
          intro h0; apply hΔ_ne; rw [h0]; ring
        let A₀ : ℤ := -15 * e ^ 2 - 4 * E.A
        let B₀ : ℤ := -22 * e ^ 3 - 8 * E.A * e
        have hΔ₀ : 4 * A₀ ^ 3 + 27 * B₀ ^ 2 ≠ 0 := by
          have hfac : 4 * A₀ ^ 3 + 27 * B₀ ^ 2 =
              -16 * (3 * e ^ 2 + 4 * E.A) ^ 2 * (3 * e ^ 2 + E.A) := by
            dsimp only [A₀, B₀]; ring
          rw [hfac]
          exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 h2_ne)) h1_ne
        obtain ⟨E₀, g, hg, hA₀, hB₀⟩ := exists_reduced_model A₀ B₀ hΔ₀
        have hnot3 := velu_not_caseIII hg hu hA₀ hB₀
        have hM₀pos : 0 < M E₀ := by
          have hΔpos : 0 < (4 * E₀.A ^ 3 + 27 * E₀.B ^ 2).natAbs := Int.natAbs_pos.mpr E₀.Δ_ne_zero
          dsimp only [M]
          positivity
        let C₀ : Finset ℕ :=
          (range (M E₀)).filter (fun c₀ : ℕ ↦ c₀ % 4 = 1 ∧ Squarefree (Nat.gcd c₀ (M E₀)))
        have hE₀ : ∀ c₀ ∈ C₀,
            Tendsto (fun H : ℕ ↦ ((good E₀ c₀ H).card : ℝ) / H) atTop (𝓝 0) := by
          intro c₀ hc₀
          obtain ⟨hc₀M, hc₀4, hc₀gcd⟩ := mem_filter.mp hc₀
          by_cases hbal₀ : ∃ r : ℤ, r ^ 3 + E₀.A * r + E₀.B = 0 ∧
              ∃ v : ℤ, v ^ 2 = -(3 * r ^ 2 + 4 * E₀.A) * (3 * r ^ 2 + E₀.A)
          · exact h2 E₀ hbal₀ c₀ (mem_range.mp hc₀M) hc₀4 hc₀gcd
          · exact h1 E₀ hbal₀ hnot3 c₀ (mem_range.mp hc₀M) hc₀4 hc₀gcd
        have hsum : Tendsto (fun H : ℕ ↦ ∑ c₀ ∈ C₀, ((good E₀ c₀ H).card : ℝ) / H) atTop (𝓝 0) := by
          have h0 : (0 : ℝ) = ∑ _c₀ ∈ C₀, (0 : ℝ) := by simp
          rw [h0]
          exact tendsto_finsetSum C₀ hE₀
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
        · exact Eventually.of_forall fun H ↦ by positivity
        · refine Eventually.of_forall fun H ↦ ?_
          have hsub : good E c H ⊆ C₀.biUnion (fun c₀ ↦ good E₀ c₀ H) := by
            intro a ha
            obtain ⟨haIoc, hsq, hamod, hom, hnsm, hrk⟩ := mem_filter.mp ha
            obtain ⟨haLo, _⟩ := mem_Ioc.mp haIoc
            have hapos : 0 < a := by omega
            have ha4 : a % 4 = 1 := by
              have h4M : 4 ∣ M E := ⟨2 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs ^ 2, by dsimp only [M]; ring⟩
              rw [← Nat.mod_mod_of_dvd a h4M, hamod, hc4]
            have hc₀4 : (a % M E₀) % 4 = 1 := by
              have h4M₀ : 4 ∣ M E₀ := ⟨2 * (4 * E₀.A ^ 3 + 27 * E₀.B ^ 2).natAbs ^ 2, by dsimp only [M]; ring⟩
              rw [Nat.mod_mod_of_dvd a h4M₀, ha4]
            have hc₀gcd : Squarefree (Nat.gcd (a % M E₀) (M E₀)) :=
              squarefree_gcd_of_mod hsq rfl
            have hrk₀ : 2 ≤ E₀.twistRank (a : ℤ) := by
              have hne : (a : ℤ) ≠ 0 := by exact_mod_cast hapos.ne'
              rwa [← h3 E E₀ e g hg he hA₀ hB₀ (a : ℤ) hne]
            exact mem_biUnion.mpr ⟨a % M E₀,
              mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hM₀pos), hc₀4, hc₀gcd⟩,
              mem_filter.mpr ⟨haIoc, hsq, rfl, hom, hnsm, hrk₀⟩⟩
          have hcardNat : (good E c H).card ≤ ∑ c₀ ∈ C₀, (good E₀ c₀ H).card :=
            (card_le_card hsub).trans card_biUnion_le
          have hcardReal : ((good E c H).card : ℝ) ≤ ∑ c₀ ∈ C₀, ((good E₀ c₀ H).card : ℝ) := by
            exact_mod_cast hcardNat
          calc
            ((good E c H).card : ℝ) / H
                ≤ (∑ c₀ ∈ C₀, ((good E₀ c₀ H).card : ℝ)) / H :=
                  div_le_div_of_nonneg_right hcardReal (Nat.cast_nonneg H)
            _ = ∑ c₀ ∈ C₀, ((good E₀ c₀ H).card : ℝ) / H := by rw [sum_div]
      · exact h1 E hbal hc3 c hcM hc4 hgcd
  · have hzero : ∀ H : ℕ, (((good E c H).card : ℝ) / H) = 0 := by
      intro H
      have hempty : good E c H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        obtain ⟨_, hsq, hamod, _, _, _⟩ := mem_filter.mp ha
        exact hgcd (squarefree_gcd_of_mod hsq hamod)
      simp [hempty]
    exact tendsto_const_nhds.congr (fun H ↦ (hzero H).symm)

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H1_R1
