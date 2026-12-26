import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Smith (2025, Section 1.1) classification reduction of the squarefree corank-0
density theorem. Every rational elliptic curve `E` falls into one of three regimes:
- Balanced 2-isogeny (Cases IV and V, Smith 2025 Theorem 1.7),
- Neither balanced nor Case III (Cases I and II, Smith 2022 Theorem 1.2),
- Case III (unique rational 2-torsion point whose Velu 2-isogenous curve `E0` has
  full rational 2-torsion, hence lies in Case I, IV, or V).
-/

open EllipticCurveRank Filter WeierstrassCurve
open scoped Topology Classical

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R1_H1_R1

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
        have hp_pos : (0 : ℕ) < p := hp.pos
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

/-- Smith (2022, Theorem 1.2): Cases I and II (no balanced 2-isogeny and not Case III). -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    (¬ ∃ e : ℤ, e ^ 3 + E.A * e + E.B = 0 ∧
      ∃ v : ℤ, v ^ 2 = -(3 * e ^ 2 + 4 * E.A) * (3 * e ^ 2 + E.A)) →
    (¬ ∃ e : ℤ, e ^ 3 + E.A * e + E.B = 0 ∧
      (¬ ∃ t : ℤ, t ^ 2 = -(3 * e ^ 2 + 4 * E.A)) ∧
      (∃ u : ℤ, u ^ 2 = 3 * e ^ 2 + E.A)) →
    Tendsto (fun H : ℕ ↦
      ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ (let W := E.quadraticTwist d
          Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
            (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x})) = 0}.ncard : ℝ) /
      {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}.ncard) atTop (𝓝 (1 / 2))

/-- Smith (2025, Theorem 1.7): Cases IV and V (curves admitting a balanced 2-isogeny). -/
def H2 : Prop :=
  ∀ E : RatEllipticCurve,
    (∃ e : ℤ, e ^ 3 + E.A * e + E.B = 0 ∧
      ∃ v : ℤ, v ^ 2 = -(3 * e ^ 2 + 4 * E.A) * (3 * e ^ 2 + E.A)) →
    Tendsto (fun H : ℕ ↦
      ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ (let W := E.quadraticTwist d
          Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
            (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x})) = 0}.ncard : ℝ) /
      {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}.ncard) atTop (𝓝 (1 / 2))

/-- Weak Mordell-Weil finiteness of the 2-torsion of the Tate-Shafarevich group over `Q`. -/
def H3 : Prop :=
  ∀ (W : Affine ℚ) [W.IsElliptic], Finite {x : W.tateShafarevich // (2 : ℕ) • x = 0}

/-- Invariance of 2-infinity Selmer corank across an explicit Velu 2-isogeny (with reduced
model `E0`) for every nonzero quadratic twist, assuming finite 2-torsion of `Sha`. -/
def H4 : Prop :=
  ∀ (E E₀ : RatEllipticCurve) (e : ℤ) (g : ℕ), 0 < g →
    e ^ 3 + E.A * e + E.B = 0 →
    (g : ℤ) ^ 4 * E₀.A = -15 * e ^ 2 - 4 * E.A →
    (g : ℤ) ^ 6 * E₀.B = -22 * e ^ 3 - 8 * E.A * e →
    ∀ d : ℤ, d ≠ 0 →
      Finite {x : (E.quadraticTwist d).tateShafarevich // (2 : ℕ) • x = 0} →
      Finite {x : (E₀.quadraticTwist d).tateShafarevich // (2 : ℕ) • x = 0} →
      (let W := E.quadraticTwist d;
        Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
          (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x})) =
      (let W := E₀.quadraticTwist d;
        Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
          (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x}))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4 E
  by_cases hbal : ∃ e : ℤ, e ^ 3 + E.A * e + E.B = 0 ∧
      ∃ v : ℤ, v ^ 2 = -(3 * e ^ 2 + 4 * E.A) * (3 * e ^ 2 + E.A)
  · exact h2 E hbal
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
      have hE₀ : Tendsto (fun H : ℕ ↦
          ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ (let W := E₀.quadraticTwist d
              Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
                (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x})) = 0}.ncard : ℝ) /
          {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}.ncard) atTop (𝓝 (1 / 2)) := by
        by_cases hbal₀ : ∃ r : ℤ, r ^ 3 + E₀.A * r + E₀.B = 0 ∧
            ∃ v : ℤ, v ^ 2 = -(3 * r ^ 2 + 4 * E₀.A) * (3 * r ^ 2 + E₀.A)
        · exact h2 E₀ hbal₀
        · exact h1 E₀ hbal₀ hnot3
      refine hE₀.congr fun H ↦ ?_
      have hset :
          {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ (let W := E₀.quadraticTwist d
            Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
              (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x})) = 0} =
          {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ (let W := E.quadraticTwist d
            Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
              (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x})) = 0} := by
        ext d
        simp only [Set.mem_ofPred_eq]
        refine and_congr_right fun hd ↦ and_congr_right fun _ ↦ ?_
        have := E.isElliptic_quadraticTwist hd.1
        have := E₀.isElliptic_quadraticTwist hd.1
        have hcr := h4 E E₀ e g hg he hA₀ hB₀ d hd.1
          (h3 (E.quadraticTwist d)) (h3 (E₀.quadraticTwist d))
        rw [hcr]
      rw [hset]
    · exact h1 E hbal hc3

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R1_H1_R1
