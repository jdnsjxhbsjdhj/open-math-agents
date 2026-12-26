import OMAReductions.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1_H1_R1

/-!
# Elimination of the ellipse denominator, 2-adic/3-adic rigidity, and prime exclusions for `3 ∤ d`

This reduction eliminates the auxiliary ellipse denominator `e` and signed coordinates `(y₁, y₂)`
from `OMA.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1_H1_R1.H2` (`¬ 3 ∣ d` case of
positive-constant-term rationally derived quartics) and establishes unconditional arithmetic and
Archimedean obstructions:

1. Dividing `(e, y₁, y₂)` by its gcd yields a primitive odd triple `(e', y₁', y₂')` with
   `Nat.Coprime e' |y₁' * y₂' * (y₁' + y₂')|.natAbs`, forcing `e' ∣ d` and eliminating `e` into
   integer coordinates `u₁² + u₁ u₂ + u₂² = 3 d²`, `|u₁ u₂ (u₁ + u₂)| = 2 x₁ x₂ x₃`.
2. Parity and mod-8 analysis extracts the unique even root `±2 k` (`k` odd, `3 ∤ k`) and odd pair
   `k ± 12 n` (`0 < n`, `k ≠ 12 n`) satisfying `d² = k² + 48 n²` and
   `x₁ x₂ x₃ = k * |k² - 144 n²|`.
3. Reverse triangle inequality `x₁ + x₂ < x₃` gives `3 d² < 2 x₃²` and `2 (x₁ x₂ x₃)² < d⁶`.
4. Local obstructions unconditionally prove `3 ∤ x₁ x₂ x₃`, `7 ∤ d`, every prime `p ≡ 11 (mod 12)`
   satisfies `¬ p ∣ d`, and `243 ∣ (x₁ x₂ x₃ - d³) ∨ 243 ∣ (x₁ x₂ x₃ + d³)`.
5. Splitting on the sign of `k - 12 n` produces two clean, `e`-free hypotheses `H1` (`12 n < k`)
   and `H2` (`k < 12 n`).
-/

namespace OMA.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1_H1_R1_H2_R1

/-- Reduced `(k, n)` Diophantine constraints after eliminating the ellipse denominator `e` and
establishing local/Archimedean obstructions. -/
private def ReducedBase (d x₁ x₂ x₃ k n : ℕ) : Prop :=
  5 ≤ d ∧ Odd d ∧ ¬ 3 ∣ d ∧ ¬ 7 ∣ d ∧
  (∀ p : ℕ, p.Prime → p % 12 = 11 → ¬ p ∣ d) ∧
  0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₁ + x₂ < x₃ ∧
  Odd x₁ ∧ Odd x₂ ∧ Odd x₃ ∧
  ¬ 3 ∣ x₁ ∧ ¬ 3 ∣ x₂ ∧ ¬ 3 ∣ x₃ ∧
  x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * d ^ 2 ∧
  Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ d) = 1 ∧
  3 * d ^ 2 < 2 * x₃ ^ 2 ∧
  2 * (x₁ * x₂ * x₃) ^ 2 < d ^ 6 ∧
  0 < k ∧ Odd k ∧ ¬ 3 ∣ k ∧ 0 < n ∧
  d ^ 2 = k ^ 2 + 48 * n ^ 2 ∧
  ((243 : ℤ) ∣ ((x₁ : ℤ) * x₂ * x₃ - (d : ℤ) ^ 3) ∨
    (243 : ℤ) ∣ ((x₁ : ℤ) * x₂ * x₃ + (d : ℤ) ^ 3))

/-- From `x₁² + x₂² + x₃² = 3 d²` with `3 ∤ d`, none of `x₁, x₂, x₃` is divisible by 3. -/
private lemma three_not_dvd_coords {x₁ x₂ x₃ d : ℕ}
    (hsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * d ^ 2) (hd3 : ¬ 3 ∣ d) :
    ¬ 3 ∣ x₁ ∧ ¬ 3 ∣ x₂ ∧ ¬ 3 ∣ x₃ := by
  have hmod : ∀ a b c : ℕ, (a ^ 2 + b ^ 2 + c ^ 2) % 3 = 0 →
      (a % 3 = 0 ∧ b % 3 = 0 ∧ c % 3 = 0) ∨ (a % 3 ≠ 0 ∧ b % 3 ≠ 0 ∧ c % 3 ≠ 0) := by
    intro a b c h
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hc : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
    have hsq3 : ∀ m : ℕ, m ^ 2 % 3 = (m % 3) ^ 2 % 3 := fun m => by
      rw [Nat.pow_mod]
    have hsum : (a ^ 2 % 3 + b ^ 2 % 3 + c ^ 2 % 3) % 3 = 0 := by omega
    rw [hsq3 a, hsq3 b, hsq3 c] at hsum
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
      simp [ha, hb, hc] at hsum ⊢
  have h0 : (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) % 3 = 0 := by omega
  rcases hmod x₁ x₂ x₃ h0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exfalso
    obtain ⟨a, ha⟩ : 3 ∣ x₁ := Nat.dvd_of_mod_eq_zero h1
    obtain ⟨b, hb⟩ : 3 ∣ x₂ := Nat.dvd_of_mod_eq_zero h2
    obtain ⟨c, hc⟩ : 3 ∣ x₃ := Nat.dvd_of_mod_eq_zero h3
    rw [ha, hb, hc] at hsq
    have hd9 : 3 ∣ d ^ 2 := ⟨a ^ 2 + b ^ 2 + c ^ 2, by linarith⟩
    exact hd3 (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd9)
  · exact ⟨fun h => h1 (Nat.mod_eq_zero_of_dvd h),
      fun h => h2 (Nat.mod_eq_zero_of_dvd h),
      fun h => h3 (Nat.mod_eq_zero_of_dvd h)⟩

/-- Reverse triangle inequality `x₁ + x₂ < x₃` on `x₁² + x₂² + x₃² = 3 d²` forces
`3 d² < 2 x₃²` and `2 (x₁ x₂ x₃)² < d⁶`. -/
private lemma archimedean_bounds {x₁ x₂ x₃ d : ℕ}
    (hx1 : 0 < x₁) (hx12 : x₁ < x₂) (hrev : x₁ + x₂ < x₃)
    (hsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * d ^ 2) :
    3 * d ^ 2 < 2 * x₃ ^ 2 ∧ 2 * (x₁ * x₂ * x₃) ^ 2 < d ^ 6 := by
  have hrev_sq : (x₁ + x₂) ^ 2 < x₃ ^ 2 := Nat.pow_lt_pow_left hrev (by decide)
  have h1 : 3 * d ^ 2 + 2 * x₁ * x₂ < 2 * x₃ ^ 2 := by nlinarith
  have h3d : 3 * d ^ 2 < 2 * x₃ ^ 2 := by nlinarith
  refine ⟨h3d, ?_⟩
  have h2x1x2_lt : (2 * (x₁ : ℤ) * x₂) < 2 * (x₃ : ℤ) ^ 2 - 3 * (d : ℤ) ^ 2 := by
    zify at h1; linarith
  have h2x1x2_le : (2 * (x₁ : ℤ) * x₂) ≤ 3 * (d : ℤ) ^ 2 - (x₃ : ℤ) ^ 2 := by
    have hdiff : (0 : ℤ) ≤ ((x₂ : ℤ) - (x₁ : ℤ)) ^ 2 := sq_nonneg _
    zify at hsq; nlinarith
  have hx2_pos : 0 < x₂ := by omega
  have hx3_pos_nat : 0 < x₃ := by omega
  have hpos : (0 : ℤ) < 2 * (x₁ : ℤ) * x₂ := by positivity
  have hz : 2 * ((x₁ : ℤ) * x₂ * x₃) ^ 2 < (d : ℤ) ^ 6 := by
    by_cases hmid : (x₃ : ℤ) ^ 2 ≤ 2 * (d : ℤ) ^ 2
    · have hsq_lt : (2 * (x₁ : ℤ) * x₂) ^ 2 < (2 * (x₃ : ℤ) ^ 2 - 3 * (d : ℤ) ^ 2) ^ 2 := by
        nlinarith
      have hmul : (2 * (x₁ : ℤ) * x₂) ^ 2 * (x₃ : ℤ) ^ 2 <
          (2 * (x₃ : ℤ) ^ 2 - 3 * (d : ℤ) ^ 2) ^ 2 * (x₃ : ℤ) ^ 2 := by
        have hx3_pos : (0 : ℤ) < (x₃ : ℤ) ^ 2 := by positivity
        nlinarith
      have hid : 2 * (d : ℤ) ^ 6 - (2 * (x₃ : ℤ) ^ 2 - 3 * (d : ℤ) ^ 2) ^ 2 * (x₃ : ℤ) ^ 2 =
          (2 * (d : ℤ) ^ 2 - (x₃ : ℤ) ^ 2) * (2 * (x₃ : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2 := by ring
      have hnn : (0 : ℤ) ≤ (2 * (d : ℤ) ^ 2 - (x₃ : ℤ) ^ 2) *
          (2 * (x₃ : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2 := by
        have hsqn : (0 : ℤ) ≤ (2 * (x₃ : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2 := sq_nonneg _
        nlinarith
      nlinarith
    · push Not at hmid
      have hx3_lt : (x₃ : ℤ) ^ 2 < 3 * (d : ℤ) ^ 2 := by
        zify at hsq; nlinarith
      have hsq_le : (2 * (x₁ : ℤ) * x₂) ^ 2 ≤ (3 * (d : ℤ) ^ 2 - (x₃ : ℤ) ^ 2) ^ 2 := by
        nlinarith
      have hmul : (2 * (x₁ : ℤ) * x₂) ^ 2 * (x₃ : ℤ) ^ 2 ≤
          (3 * (d : ℤ) ^ 2 - (x₃ : ℤ) ^ 2) ^ 2 * (x₃ : ℤ) ^ 2 := by
        have hx3_pos : (0 : ℤ) < (x₃ : ℤ) ^ 2 := by positivity
        nlinarith
      have hid : 2 * (d : ℤ) ^ 6 - (3 * (d : ℤ) ^ 2 - (x₃ : ℤ) ^ 2) ^ 2 * (x₃ : ℤ) ^ 2 =
          ((x₃ : ℤ) ^ 2 - 2 * (d : ℤ) ^ 2) *
          (3 * (d : ℤ) ^ 4 - ((x₃ : ℤ) ^ 2 - 2 * (d : ℤ) ^ 2) ^ 2) := by ring
      have hfac2 : (0 : ℤ) < 3 * (d : ℤ) ^ 4 - ((x₃ : ℤ) ^ 2 - 2 * (d : ℤ) ^ 2) ^ 2 := by
        have hlt : (x₃ : ℤ) ^ 2 - 2 * (d : ℤ) ^ 2 < (d : ℤ) ^ 2 := by linarith
        have hgt : (0 : ℤ) < (x₃ : ℤ) ^ 2 - 2 * (d : ℤ) ^ 2 := by linarith
        nlinarith
      have hpos_diff : (0 : ℤ) < 2 * (d : ℤ) ^ 6 -
          (3 * (d : ℤ) ^ 2 - (x₃ : ℤ) ^ 2) ^ 2 * (x₃ : ℤ) ^ 2 := by
        rw [hid]; nlinarith
      nlinarith
  exact_mod_cast hz

/-- Eliminate the auxiliary ellipse denominator `e` by reducing `(y₁, y₂, e)` to a primitive
triple and showing `e' ∣ d`. -/
private lemma eliminate_ellipse_den {x₁ x₂ x₃ d e : ℕ} {y₁ y₂ : ℤ}
    (he_pos : 0 < e) (hell : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 = 3 * (e : ℤ) ^ 2)
    (hprod : 2 * (x₁ : ℤ) * x₂ * x₃ * (e : ℤ) ^ 3 = |y₁ * y₂ * (y₁ + y₂)| * (d : ℤ) ^ 3) :
    ∃ u₁ u₂ : ℤ,
      u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 = 3 * (d : ℤ) ^ 2 ∧
      |u₁ * u₂ * (u₁ + u₂)| = 2 * (x₁ : ℤ) * x₂ * x₃ := by
  let g : ℕ := Nat.gcd (Nat.gcd y₁.natAbs y₂.natAbs) e
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ he_pos
  have hg_y1 : (g : ℤ) ∣ y₁ :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hg_y2 : (g : ℤ) ∣ y₂ :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hg_e : g ∣ e := Nat.gcd_dvd_right _ _
  rcases hg_y1 with ⟨v₁, hv1⟩
  rcases hg_y2 with ⟨v₂, hv2⟩
  let e' : ℕ := e / g
  have he_eq : e = g * e' := (Nat.mul_div_cancel' hg_e).symm
  have he'_pos : 0 < e' := by nlinarith
  have hprim_v : Nat.gcd (Nat.gcd v₁.natAbs v₂.natAbs) e' = 1 := by
    have ha1 : y₁.natAbs = g * v₁.natAbs := by
      rw [hv1, Int.natAbs_mul, Int.natAbs_natCast]
    have ha2 : y₂.natAbs = g * v₂.natAbs := by
      rw [hv2, Int.natAbs_mul, Int.natAbs_natCast]
    have hmul : g * Nat.gcd (Nat.gcd v₁.natAbs v₂.natAbs) e' = g := by
      calc g * Nat.gcd (Nat.gcd v₁.natAbs v₂.natAbs) e'
          = Nat.gcd (g * Nat.gcd v₁.natAbs v₂.natAbs) (g * e') := (Nat.gcd_mul_left _ _ _).symm
        _ = Nat.gcd (Nat.gcd (g * v₁.natAbs) (g * v₂.natAbs)) (g * e') := by
            rw [← Nat.gcd_mul_left]
        _ = g := by rw [← ha1, ← ha2, ← he_eq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  have hv_ell : v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2 = 3 * (e' : ℤ) ^ 2 := by
    have hg2 : (0 : ℤ) < (g : ℤ) ^ 2 := by positivity
    rw [hv1, hv2, he_eq] at hell
    push_cast at hell
    have : (g : ℤ) ^ 2 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) = (g : ℤ) ^ 2 * (3 * (e' : ℤ) ^ 2) := by
      linarith
    exact mul_left_cancel₀ (ne_of_gt hg2) this
  have hv_prod : 2 * (x₁ : ℤ) * x₂ * x₃ * (e' : ℤ) ^ 3 =
      |v₁ * v₂ * (v₁ + v₂)| * (d : ℤ) ^ 3 := by
    have hg3 : (0 : ℤ) < (g : ℤ) ^ 3 := by positivity
    rw [hv1, hv2, he_eq] at hprod
    push_cast at hprod
    have hrew : |(g : ℤ) * v₁ * ((g : ℤ) * v₂) * ((g : ℤ) * v₁ + (g : ℤ) * v₂)| =
        (g : ℤ) ^ 3 * |v₁ * v₂ * (v₁ + v₂)| := by
      rw [show (g : ℤ) * v₁ * ((g : ℤ) * v₂) * ((g : ℤ) * v₁ + (g : ℤ) * v₂) =
        (g : ℤ) ^ 3 * (v₁ * v₂ * (v₁ + v₂)) by ring, abs_mul, abs_of_pos hg3]
    rw [hrew] at hprod
    have : (g : ℤ) ^ 3 * (2 * (x₁ : ℤ) * x₂ * x₃ * (e' : ℤ) ^ 3) =
        (g : ℤ) ^ 3 * (|v₁ * v₂ * (v₁ + v₂)| * (d : ℤ) ^ 3) := by linarith
    exact mul_left_cancel₀ (ne_of_gt hg3) this
  have hcop : Nat.Coprime e' (v₁ * v₂ * (v₁ + v₂)).natAbs := by
    refine Nat.coprime_of_dvd' fun p hp hpe hpp => ?_
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpe' : (p : ℤ) ∣ (e' : ℤ) := Int.ofNat_dvd.mpr hpe
    have hpp' : (p : ℤ) ∣ v₁ * v₂ * (v₁ + v₂) := Int.ofNat_dvd_left.mpr hpp
    have hp_ell : (p : ℤ) ∣ v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2 := by
      rw [hv_ell]
      exact dvd_mul_of_dvd_right (dvd_pow hpe' (by decide)) 3
    have hboth : (p : ℤ) ∣ v₁ ∧ (p : ℤ) ∣ v₂ := by
      rcases hpz.dvd_mul.mp hpp' with h12 | hsum
      · rcases hpz.dvd_mul.mp h12 with h1 | h2
        · refine ⟨h1, hpz.dvd_of_dvd_pow (n := 2) ?_⟩
          have hsub : v₂ ^ 2 = (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) - v₁ * (v₁ + v₂) := by ring
          rw [hsub]
          exact dvd_sub hp_ell (dvd_mul_of_dvd_left h1 _)
        · refine ⟨hpz.dvd_of_dvd_pow (n := 2) ?_, h2⟩
          have hsub : v₁ ^ 2 = (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) - v₂ * (v₁ + v₂) := by ring
          rw [hsub]
          exact dvd_sub hp_ell (dvd_mul_of_dvd_left h2 _)
      · have h12 : (p : ℤ) ∣ v₁ * v₂ := by
          have hsub : v₁ * v₂ = (v₁ + v₂) ^ 2 - (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) := by ring
          rw [hsub]
          exact dvd_sub (dvd_pow hsum (by decide)) hp_ell
        rcases hpz.dvd_mul.mp h12 with h1 | h2
        · exact ⟨h1, by simpa using dvd_sub hsum h1⟩
        · exact ⟨by simpa using dvd_sub hsum h2, h2⟩
    have hd1 : p ∣ v₁.natAbs := Int.ofNat_dvd_left.mp hboth.1
    have hd2 : p ∣ v₂.natAbs := Int.ofNat_dvd_left.mp hboth.2
    have hgd : p ∣ Nat.gcd (Nat.gcd v₁.natAbs v₂.natAbs) e' :=
      Nat.dvd_gcd (Nat.dvd_gcd hd1 hd2) hpe
    rw [hprim_v] at hgd
    exact absurd hgd (Nat.Prime.not_dvd_one hp)
  have he'_dvd_d3 : e' ^ 3 ∣ d ^ 3 := by
    have hnat : 2 * x₁ * x₂ * x₃ * e' ^ 3 = (v₁ * v₂ * (v₁ + v₂)).natAbs * d ^ 3 := by
      have hcast : ((2 * x₁ * x₂ * x₃ * e' ^ 3 : ℕ) : ℤ) =
          (((v₁ * v₂ * (v₁ + v₂)).natAbs * d ^ 3 : ℕ) : ℤ) := by
        push_cast
        exact hv_prod
      exact_mod_cast hcast
    have hdvd : e' ^ 3 ∣ (v₁ * v₂ * (v₁ + v₂)).natAbs * d ^ 3 := ⟨2 * x₁ * x₂ * x₃, by linarith⟩
    exact (hcop.pow_left 3).dvd_of_dvd_mul_left hdvd
  have he'_dvd_d : e' ∣ d := (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp he'_dvd_d3
  obtain ⟨q, hq⟩ := he'_dvd_d
  refine ⟨(q : ℤ) * v₁, (q : ℤ) * v₂, ?_, ?_⟩
  · have hq' : (d : ℤ) = (e' : ℤ) * (q : ℤ) := by exact_mod_cast hq
    rw [hq']
    have : ((q : ℤ) * v₁) ^ 2 + ((q : ℤ) * v₁) * ((q : ℤ) * v₂) + ((q : ℤ) * v₂) ^ 2 =
        (q : ℤ) ^ 2 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) := by ring
    rw [this, hv_ell]
    ring
  · have hq' : (d : ℤ) = (e' : ℤ) * (q : ℤ) := by exact_mod_cast hq
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) ^ 3 := by positivity
    have he3_pos : (0 : ℤ) < (e' : ℤ) ^ 3 := by positivity
    rw [hq'] at hv_prod
    have hrew : |(q : ℤ) * v₁ * ((q : ℤ) * v₂) * ((q : ℤ) * v₁ + (q : ℤ) * v₂)| =
        (q : ℤ) ^ 3 * |v₁ * v₂ * (v₁ + v₂)| := by
      rw [show (q : ℤ) * v₁ * ((q : ℤ) * v₂) * ((q : ℤ) * v₁ + (q : ℤ) * v₂) =
        (q : ℤ) ^ 3 * (v₁ * v₂ * (v₁ + v₂)) by ring, abs_mul, abs_of_nonneg hq_nn]
    rw [hrew]
    have : (e' : ℤ) ^ 3 * ((q : ℤ) ^ 3 * |v₁ * v₂ * (v₁ + v₂)|) =
        (e' : ℤ) ^ 3 * (2 * (x₁ : ℤ) * x₂ * x₃) := by linarith
    exact mul_left_cancel₀ (ne_of_gt he3_pos) this

/-- From an integer ellipse solution `(u₁, u₂)` with `u₁² + u₁ u₂ + u₂² = 3 d²` and
`|u₁ u₂ (u₁ + u₂)| = 2 x₁ x₂ x₃`, extract odd `k` and `n > 0` with `d² = k² + 48 n²` and
`x₁ x₂ x₃ = k * |k² - 144 n²|`. -/
private lemma extract_kn_params {x₁ x₂ x₃ d : ℕ} {u₁ u₂ : ℤ}
    (hd_odd : Odd d) (hd3 : ¬ 3 ∣ d) (hx1_pos : 0 < x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃)
    (hx1_odd : Odd x₁) (hx2_odd : Odd x₂) (hx3_odd : Odd x₃)
    (hbound : 2 * (x₁ * x₂ * x₃) ^ 2 < d ^ 6)
    (hell : u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 = 3 * (d : ℤ) ^ 2)
    (hprod : |u₁ * u₂ * (u₁ + u₂)| = 2 * (x₁ : ℤ) * x₂ * x₃) :
    ∃ k n : ℕ, 0 < k ∧ Odd k ∧ ¬ 3 ∣ k ∧ 0 < n ∧
      d ^ 2 = k ^ 2 + 48 * n ^ 2 ∧
      ((x₁ : ℤ) * x₂ * x₃ = (k : ℤ) * |(k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2|) := by
  have hx2_pos : 0 < x₂ := by omega
  have hx3_pos : 0 < x₃ := by omega
  have hxprod_odd : Odd (x₁ * x₂ * x₃) := (hx1_odd.mul hx2_odd).mul hx3_odd
  have hxprod_pos : 0 < x₁ * x₂ * x₃ := Nat.mul_pos (Nat.mul_pos hx1_pos hx2_pos) hx3_pos
  -- Pick the unique even element `w` among `u₁, u₂, -(u₁ + u₂)` and call the other two `a, b`.
  have hex_even : ∃ a b w : ℤ, a + b + w = 0 ∧ (2 : ℤ) ∣ w ∧
      a ^ 2 + a * b + b ^ 2 = 3 * (d : ℤ) ^ 2 ∧ |a * b * w| = 2 * (x₁ : ℤ) * x₂ * x₃ := by
    by_cases h1 : (2 : ℤ) ∣ u₁
    · exact ⟨u₂, -(u₁ + u₂), u₁, by ring, h1, by linarith [show u₂ ^ 2 + u₂ * (-(u₁ + u₂)) +
        (-(u₁ + u₂)) ^ 2 = u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 by ring], by
        rw [show u₂ * -(u₁ + u₂) * u₁ = -(u₁ * u₂ * (u₁ + u₂)) by ring, abs_neg]; exact hprod⟩
    · by_cases h2 : (2 : ℤ) ∣ u₂
      · exact ⟨u₁, -(u₁ + u₂), u₂, by ring, h2, by linarith [show u₁ ^ 2 + u₁ * (-(u₁ + u₂)) +
          (-(u₁ + u₂)) ^ 2 = u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 by ring], by
          rw [show u₁ * -(u₁ + u₂) * u₂ = -(u₁ * u₂ * (u₁ + u₂)) by ring, abs_neg]; exact hprod⟩
      · refine ⟨u₁, u₂, -(u₁ + u₂), by ring, ?_, hell, by
          rw [show u₁ * u₂ * -(u₁ + u₂) = -(u₁ * u₂ * (u₁ + u₂)) by ring, abs_neg]; exact hprod⟩
        omega
  obtain ⟨a, b, w, hsum, hw2, hab_ell, hab_prod⟩ := hex_even
  obtain ⟨s, rfl⟩ := hw2
  have hs_ne : s ≠ 0 := by
    intro h0; subst h0; simp at hab_prod; omega
  let k : ℕ := s.natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr hs_ne
  have hs_sq : s ^ 2 = (k : ℤ) ^ 2 := (Int.natAbs_sq s).symm
  -- Since `2 * (x₁ x₂ x₃)` is 2 mod 4, `s` (hence `k`) must be odd.
  have hk_odd : Odd k := by
    by_contra hnot
    have hk2 : 2 ∣ k := by
      rcases Nat.not_odd_iff_even.mp hnot with ⟨t, ht⟩; exact ⟨t, by omega⟩
    have hs2 : (2 : ℤ) ∣ s := Int.ofNat_dvd_left.mpr hk2
    rcases hs2 with ⟨t, rfl⟩
    have h4 : (4 : ℤ) ∣ |a * b * (2 * (2 * t))| := by
      rw [show a * b * (2 * (2 * t)) = 4 * (a * b * t) by ring, abs_mul,
        abs_of_pos (by decide : (0 : ℤ) < 4)]
      exact dvd_mul_right 4 _
    rw [hab_prod] at h4
    rcases hxprod_odd with ⟨m, hm⟩
    have hcast : 2 * (x₁ : ℤ) * x₂ * x₃ = 2 * (2 * (m : ℤ) + 1) := by
      have : ((x₁ * x₂ * x₃ : ℕ) : ℤ) = ((2 * m + 1 : ℕ) : ℤ) := by exact_mod_cast hm
      push_cast at this
      linarith
    rw [hcast] at h4
    omega
  -- Express `(a - b)² = 12 (d² - k²)` and extract `6 ∣ (a - b)`.
  have hab_diff_sq : (a - b) ^ 2 = 12 * ((d : ℤ) ^ 2 - (k : ℤ) ^ 2) := by
    have h1 : a + b = -(2 * s) := by linarith
    have h2 : (a - b) ^ 2 = 4 * (a ^ 2 + a * b + b ^ 2) - 3 * (a + b) ^ 2 := by ring
    rw [h2, hab_ell, h1]
    nlinarith [hs_sq]
  have h6_dvd : (6 : ℤ) ∣ (a - b) := by
    have h2d : (2 : ℤ) ∣ (a - b) := by
      have : (2 : ℤ) ∣ (a - b) ^ 2 := ⟨6 * ((d : ℤ) ^ 2 - (k : ℤ) ^ 2), by linarith⟩
      exact (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow this
    have h3d : (3 : ℤ) ∣ (a - b) := by
      have : (3 : ℤ) ∣ (a - b) ^ 2 := ⟨4 * ((d : ℤ) ^ 2 - (k : ℤ) ^ 2), by linarith⟩
      exact (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow this
    omega
  obtain ⟨r, hr⟩ := h6_dvd
  let m : ℕ := r.natAbs
  have hm_sq : r ^ 2 = (m : ℤ) ^ 2 := (Int.natAbs_sq r).symm
  have hdkm : d ^ 2 = k ^ 2 + 3 * m ^ 2 := by
    have hz : (d : ℤ) ^ 2 = (k : ℤ) ^ 2 + 3 * (m : ℤ) ^ 2 := by
      rw [hr] at hab_diff_sq; nlinarith [hm_sq]
    exact_mod_cast hz
  -- Mod 8 forces `4 ∣ m`.
  have h4_dvd_m : 4 ∣ m := by
    rcases hd_odd with ⟨a1, rfl⟩
    rcases hk_odd with ⟨a2, hk_eq⟩
    rw [hk_eq] at hdkm
    have h8 : 8 ∣ 3 * m ^ 2 := by
      refine ⟨(a1 * (a1 + 1) - a2 * (a2 + 1)) / 2, ?_⟩
      have heven1 : 2 ∣ a1 * (a1 + 1) := Nat.even_mul_succ_self a1 |>.two_dvd
      have heven2 : 2 ∣ a2 * (a2 + 1) := Nat.even_mul_succ_self a2 |>.two_dvd
      have hdiff : 4 * (a1 * (a1 + 1)) = 4 * (a2 * (a2 + 1)) + 3 * m ^ 2 := by linarith
      omega
    have hm_mod4 : m % 4 = 0 := by
      have h4cases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      have hmod8 : (3 * m ^ 2) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
      rcases h4cases with h | h | h | h
      · exact h
      · exfalso; obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
        rw [hq] at hmod8
        have : 3 * (4 * q + 1) ^ 2 = 8 * (6 * q ^ 2 + 3 * q) + 3 := by ring
        omega
      · exfalso; obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 2 := ⟨m / 4, by omega⟩
        rw [hq] at hmod8
        have : 3 * (4 * q + 2) ^ 2 = 8 * (6 * q ^ 2 + 6 * q + 1) + 4 := by ring
        omega
      · exfalso; obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
        rw [hq] at hmod8
        have : 3 * (4 * q + 3) ^ 2 = 8 * (6 * q ^ 2 + 9 * q + 3) + 3 := by ring
        omega
    exact Nat.dvd_of_mod_eq_zero hm_mod4
  obtain ⟨n, hm_eq_nat⟩ := h4_dvd_m
  have hdkn : d ^ 2 = k ^ 2 + 48 * n ^ 2 := by rw [hm_eq_nat] at hdkm; nlinarith
  have hk3 : ¬ 3 ∣ k := by
    intro h3k
    obtain ⟨t, ht⟩ := h3k
    have : 3 ∣ d ^ 2 := ⟨3 * t ^ 2 + 16 * n ^ 2, by rw [ht] at hdkn; linarith⟩
    exact hd3 (Nat.Prime.dvd_of_dvd_pow Nat.prime_three this)
  have hprod_kn : (x₁ : ℤ) * x₂ * x₃ = (k : ℤ) * |(k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2| := by
    have hab_eq : a * b = (k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2 := by
      have h1 : a + b = -(2 * s) := by linarith
      have h2 : 4 * (a * b) = (a + b) ^ 2 - (a - b) ^ 2 := by ring
      rw [h1, hr] at h2
      have hm_eq : (r : ℤ) ^ 2 = 16 * (n : ℤ) ^ 2 := by
        have hm_z : (m : ℤ) = 4 * (n : ℤ) := by exact_mod_cast hm_eq_nat
        rw [hm_z] at hm_sq
        linear_combination hm_sq
      have h4 : 4 * (a * b) = 4 * ((k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2) := by
        linear_combination h2 + 4 * hs_sq - 36 * hm_eq
      linarith
    have habs : |a * b * (2 * s)| = 2 * (k : ℤ) * |(k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2| := by
      rw [hab_eq, show ((k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2) * (2 * s) =
        2 * s * ((k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2) by ring, abs_mul, abs_mul,
        abs_of_pos (by decide : (0 : ℤ) < 2), ← Int.natCast_natAbs s]
    linarith [hab_prod, habs]
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hdk : d = k := by
      have hsq' : d ^ 2 = k ^ 2 := by simpa using hdkn
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq'
    have hprod_d : (x₁ : ℤ) * x₂ * x₃ = (d : ℤ) ^ 3 := by
      rw [← hdk] at hprod_kn
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, abs_of_nonneg (sq_nonneg (d : ℤ))] at hprod_kn
      linear_combination hprod_kn
    have hnat : x₁ * x₂ * x₃ = d ^ 3 := by
      have : ((x₁ * x₂ * x₃ : ℕ) : ℤ) = ((d ^ 3 : ℕ) : ℤ) := by
        push_cast; exact hprod_d
      exact_mod_cast this
    rw [hnat] at hbound
    have hpow6 : (d ^ 3) ^ 2 = d ^ 6 := by ring
    rw [hpow6] at hbound
    omega
  exact ⟨k, n, hk_pos, hk_odd, hk3, hn_pos, hdkn, hprod_kn⟩

/-- Exact 3-adic rigidity: `243 ∣ (x₁ x₂ x₃ - d³) ∨ 243 ∣ (x₁ x₂ x₃ + d³)`. -/
private lemma mod_243_rigidity {x₁ x₂ x₃ d k n : ℕ}
    (hd3 : ¬ 3 ∣ d) (hdkn : d ^ 2 = k ^ 2 + 48 * n ^ 2)
    (hprod : (x₁ : ℤ) * x₂ * x₃ = (k : ℤ) * |(k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2|) :
    (243 : ℤ) ∣ ((x₁ : ℤ) * x₂ * x₃ - (d : ℤ) ^ 3) ∨
      (243 : ℤ) ∣ ((x₁ : ℤ) * x₂ * x₃ + (d : ℤ) ^ 3) := by
  have hcore : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      (3 : ℤ) ∣ ((k : ℤ) - ε * (d : ℤ)) →
      (243 : ℤ) ∣ ((k : ℤ) * ((k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2) - ε * (d : ℤ) ^ 3) := by
    intro ε hε h3kd
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hdkn_z : (d : ℤ) ^ 2 = (k : ℤ) ^ 2 + 48 * (n : ℤ) ^ 2 := by exact_mod_cast hdkn
    have hfac : (k : ℤ) * ((k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2) - ε * (d : ℤ) ^ 3 =
        ((k : ℤ) - ε * (d : ℤ)) * (2 * (k : ℤ) + ε * (d : ℤ)) ^ 2 := by
      have h144 : 144 * (n : ℤ) ^ 2 = 3 * ((d : ℤ) ^ 2 - (k : ℤ) ^ 2) := by linarith
      rw [h144]
      rcases hε with rfl | rfl <;> ring
    rw [hfac]
    have hdiff : ((k : ℤ) - ε * (d : ℤ)) * ((k : ℤ) + ε * (d : ℤ)) = -48 * (n : ℤ) ^ 2 := by
      nlinarith [hε2, hdkn_z]
    have hnot3_sum : ¬ (3 : ℤ) ∣ ((k : ℤ) + ε * (d : ℤ)) := by
      intro hsum
      have h2ed : (3 : ℤ) ∣ 2 * ε * (d : ℤ) := by
        have : 2 * ε * (d : ℤ) = ((k : ℤ) + ε * (d : ℤ)) - ((k : ℤ) - ε * (d : ℤ)) := by ring
        rw [this]; exact dvd_sub hsum h3kd
      have hd_dvd : (3 : ℤ) ∣ (d : ℤ) := by
        rcases hε with rfl | rfl <;> omega
      exact hd3 (Int.ofNat_dvd.mp hd_dvd)
    by_cases h3n : 3 ∣ n
    · obtain ⟨m, rfl⟩ := h3n
      have h27 : (27 : ℤ) ∣ ((k : ℤ) - ε * (d : ℤ)) := by
        have h27prod : (27 : ℤ) ∣ ((k : ℤ) - ε * (d : ℤ)) * ((k : ℤ) + ε * (d : ℤ)) := by
          rw [hdiff]; push_cast; exact ⟨-16 * (m : ℤ) ^ 2, by ring⟩
        have hcop : IsCoprime (27 : ℤ) ((k : ℤ) + ε * (d : ℤ)) := by
          have h3cop : IsCoprime (3 : ℤ) ((k : ℤ) + ε * (d : ℤ)) :=
            (Nat.prime_iff_prime_int.mp Nat.prime_three).coprime_iff_not_dvd.mpr hnot3_sum
          simpa using h3cop.pow_left (m := 3)
        exact hcop.dvd_of_dvd_mul_right h27prod
      have h3_2k : (3 : ℤ) ∣ (2 * (k : ℤ) + ε * (d : ℤ)) := by
        have : 2 * (k : ℤ) + ε * (d : ℤ) = 2 * ((k : ℤ) - ε * (d : ℤ)) + 3 * (ε * (d : ℤ)) := by
          ring
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_right h3kd 2) (dvd_mul_right 3 _)
      rcases h27 with ⟨a, ha⟩
      rcases h3_2k with ⟨b, hb⟩
      rw [ha, hb]
      exact ⟨a * b ^ 2, by ring⟩
    · obtain ⟨t, ht⟩ := h3kd
      have hrel : t * (2 * ε * (d : ℤ) + 3 * t) = -16 * (n : ℤ) ^ 2 := by
        have : (3 * t) * (2 * ε * (d : ℤ) + 3 * t) = -48 * (n : ℤ) ^ 2 := by
          have : (k : ℤ) + ε * (d : ℤ) = 2 * ε * (d : ℤ) + 3 * t := by linarith
          rw [← this, ← ht]; exact hdiff
        linarith
      have h9_2k : (9 : ℤ) ∣ (2 * (k : ℤ) + ε * (d : ℤ)) := by
        have hrew : 2 * (k : ℤ) + ε * (d : ℤ) = 3 * (2 * t + ε * (d : ℤ)) := by linarith
        rw [hrew]
        suffices h3in : (3 : ℤ) ∣ (2 * t + ε * (d : ℤ)) by
          rcases h3in with ⟨q, hq⟩; rw [hq]; exact ⟨q, by ring⟩
        have hz3 : ∀ a b c e : ZMod 3, a ≠ 0 → b ≠ 0 → (e = 1 ∨ e = -1) →
            c * (2 * e * a + 3 * c) = -16 * b ^ 2 → 2 * c + e * a = 0 := by decide +kernel
        have hd3z : (d : ZMod 3) ≠ 0 := by
          intro h0; exact hd3 ((ZMod.natCast_eq_zero_iff d 3).mp h0)
        have hn3z : (n : ZMod 3) ≠ 0 := by
          intro h0; exact h3n ((ZMod.natCast_eq_zero_iff n 3).mp h0)
        have hez : (ε : ZMod 3) = 1 ∨ (ε : ZMod 3) = -1 := by
          rcases hε with rfl | rfl
          · left; norm_num
          · right; norm_num
        have hrelz : (t : ZMod 3) * (2 * (ε : ZMod 3) * (d : ZMod 3) + 3 * (t : ZMod 3)) =
            -16 * (n : ZMod 3) ^ 2 := by
          have := congrArg (fun x : ℤ => (x : ZMod 3)) hrel
          simpa using this
        have hsum0 : ((2 * t + ε * (d : ℤ) : ℤ) : ZMod 3) = 0 := by
          push_cast
          exact hz3 (d : ZMod 3) (n : ZMod 3) (t : ZMod 3) (ε : ZMod 3) hd3z hn3z hez hrelz
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * t + ε * (d : ℤ)) 3).mp hsum0
      rcases h9_2k with ⟨b, hb⟩
      rw [ht, hb]
      exact ⟨t * b ^ 2, by ring⟩
  have hkd_mod3 : (3 : ℤ) ∣ ((k : ℤ) - (d : ℤ)) ∨ (3 : ℤ) ∣ ((k : ℤ) + (d : ℤ)) := by
    have hdiff : (3 : ℤ) ∣ ((k : ℤ) - (d : ℤ)) * ((k : ℤ) + (d : ℤ)) := by
      refine ⟨-16 * (n : ℤ) ^ 2, ?_⟩
      have hdkn_z : (d : ℤ) ^ 2 = (k : ℤ) ^ 2 + 48 * (n : ℤ) ^ 2 := by exact_mod_cast hdkn
      linarith
    exact (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_mul.mp hdiff
  rcases le_or_gt (144 * (n : ℤ) ^ 2) ((k : ℤ) ^ 2) with hge | hlt
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hprod
    rw [hprod]
    rcases hkd_mod3 with hsub | hadd
    · left; simpa using hcore 1 (Or.inl rfl) (by simpa using hsub)
    · right
      have := hcore (-1) (Or.inr rfl) (by simpa using hadd)
      simpa [sub_neg_eq_add] using this
  · rw [abs_of_neg (sub_neg.mpr hlt)] at hprod
    rw [hprod]
    rcases hkd_mod3 with hsub | hadd
    · right
      have := hcore 1 (Or.inl rfl) (by simpa using hsub)
      have hneg : (k : ℤ) * -((k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2) + (d : ℤ) ^ 3 =
          -((k : ℤ) * ((k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2) - 1 * (d : ℤ) ^ 3) := by ring
      rw [hneg]; exact dvd_neg.mpr this
    · left
      have := hcore (-1) (Or.inr rfl) (by simpa using hadd)
      have hneg : (k : ℤ) * -((k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2) - (d : ℤ) ^ 3 =
          -((k : ℤ) * ((k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2) - (-1) * (d : ℤ) ^ 3) := by ring
      rw [hneg]; exact dvd_neg.mpr this

/-- `7 ∤ d` unconditionally via `ZMod 7` arithmetic on the coupled sphere and `(k, n)` system. -/
private lemma seven_not_dvd {x₁ x₂ x₃ d k n : ℕ}
    (hsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * d ^ 2)
    (hprim : Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ d) = 1)
    (hdkn : d ^ 2 = k ^ 2 + 48 * n ^ 2)
    (hprod : (x₁ : ℤ) * x₂ * x₃ = (k : ℤ) * |(k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2|) :
    ¬ 7 ∣ d := by
  intro hd7
  have hd0 : (d : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff d 7).mpr hd7
  have hsq7 : (x₁ : ZMod 7) ^ 2 + (x₂ : ZMod 7) ^ 2 + (x₃ : ZMod 7) ^ 2 = 0 := by
    have := congrArg (fun m : ℕ => (m : ZMod 7)) hsq
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hd0] at this
    simpa using this
  have hkn7 : (k : ZMod 7) ^ 2 + 48 * (n : ZMod 7) ^ 2 = 0 := by
    have := congrArg (fun m : ℕ => (m : ZMod 7)) hdkn
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hd0] at this
    simpa using this.symm
  have hprod7 : (x₁ : ZMod 7) * (x₂ : ZMod 7) * (x₃ : ZMod 7) =
      (k : ZMod 7) * ((k : ZMod 7) ^ 2 - 144 * (n : ZMod 7) ^ 2) ∨
      (x₁ : ZMod 7) * (x₂ : ZMod 7) * (x₃ : ZMod 7) =
      -((k : ZMod 7) * ((k : ZMod 7) ^ 2 - 144 * (n : ZMod 7) ^ 2)) := by
    rcases le_or_gt (144 * (n : ℤ) ^ 2) ((k : ℤ) ^ 2) with hge | hlt
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hprod
      have := congrArg (fun z : ℤ => (z : ZMod 7)) hprod
      simpa using this
    · right
      rw [abs_of_neg (sub_neg.mpr hlt)] at hprod
      have := congrArg (fun z : ℤ => (z : ZMod 7)) hprod
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_sub, Int.cast_pow,
        Int.cast_ofNat] at this
      rw [this]; ring
  have hrule : ∀ a b c u v : ZMod 7,
      a ^ 2 + b ^ 2 + c ^ 2 = 0 →
      u ^ 2 + 48 * v ^ 2 = 0 →
      (a * b * c = u * (u ^ 2 - 144 * v ^ 2) ∨ a * b * c = -(u * (u ^ 2 - 144 * v ^ 2))) →
      a = 0 ∧ b = 0 ∧ c = 0 := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := hrule x₁ x₂ x₃ k n hsq7 hkn7 hprod7
  rw [ZMod.natCast_eq_zero_iff] at h1 h2 h3
  have hbad : 7 ∣ Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ d) :=
    Nat.dvd_gcd (Nat.dvd_gcd h1 h2) (Nat.dvd_gcd h3 hd7)
  rw [hprim] at hbad
  omega

/-- Every prime `p ≡ 11 (mod 12)` cannot divide `d`: `p ≡ 2 (mod 3)` forces `p ∣ k` from
`d² = k² + 48 n²`, hence `p ∣ x₁ x₂ x₃`, and `p ≡ 3 (mod 4)` forces `p ∣ x₁, x₂, x₃`. -/
private lemma prime_mod12_11_not_dvd {x₁ x₂ x₃ d k n p : ℕ}
    (hsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * d ^ 2)
    (hprim : Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ d) = 1)
    (hdkn : d ^ 2 = k ^ 2 + 48 * n ^ 2)
    (hprod : (x₁ : ℤ) * x₂ * x₃ = (k : ℤ) * |(k : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2|)
    (hp : p.Prime) (hp12 : p % 12 = 11) : ¬ p ∣ d := by
  intro hpd
  have : Fact p.Prime := ⟨hp⟩
  have hp4 : p % 4 = 3 := by omega
  have hp3 : p % 3 = 2 := by omega
  have hp_ne2 : p ≠ 2 := by omega
  have hp_ne3 : p ≠ 3 := by omega
  have hd0 : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
  have hpk : p ∣ k := by
    by_contra hnk
    have hk0 : (k : ZMod p) ≠ 0 := by
      intro h; exact hnk ((ZMod.natCast_eq_zero_iff k p).mp h)
    have h4n0 : ((4 * n : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have hkn0 : (k : ZMod p) ^ 2 + 3 * ((4 * n : ℕ) : ZMod p) ^ 2 = 0 := by
        have := congrArg (fun m : ℕ => (m : ZMod p)) hdkn
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hd0] at this
        push_cast; linear_combination -this
      rw [h] at hkn0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero] at hkn0
      exact hk0 (sq_eq_zero_iff.mp hkn0)
    have hkn0 : (k : ZMod p) ^ 2 = -3 * ((4 * n : ℕ) : ZMod p) ^ 2 := by
      have := congrArg (fun m : ℕ => (m : ZMod p)) hdkn
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hd0] at this
      push_cast; linear_combination -this
    have hsq_neg3 : IsSquare (-3 : ZMod p) := by
      refine ⟨(k : ZMod p) / ((4 * n : ℕ) : ZMod p), ?_⟩
      field_simp [h4n0]
      linear_combination -hkn0
    have hleg : legendreSym p (-3) = 1 := by
      rw [legendreSym.eq_one_iff]
      · simpa using hsq_neg3
      · intro h0
        have h3z : (3 : ZMod p) = 0 := by
          have h0' : (-3 : ZMod p) = 0 := by simpa using h0
          linear_combination -h0'
        have hd3p : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
        have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hd3p
        omega
    have hleg_calc : legendreSym p (-3) = -1 := by
      rw [show (-3 : ℤ) = (-1) * 3 by norm_num, legendreSym.mul,
        legendreSym.at_neg_one hp_ne2, ZMod.χ₄_nat_three_mod_four hp4]
      have h3 : legendreSym p 3 = 1 := by
        have hleg3 : legendreSym 3 (p : ℤ) = -1 := by
          have h1 : legendreSym 3 (p : ℤ) = legendreSym 3 2 := by
            rw [legendreSym.mod 3 (p : ℤ), legendreSym.mod 3 2]
            have hmod : (p : ℤ) % ((3 : ℕ) : ℤ) = (2 : ℤ) % ((3 : ℕ) : ℤ) := by omega
            rw [hmod]
          rw [h1]
          decide
        have hpow : (-1 : ℤ) ^ (p / 2) = -1 := by
          have hodd : Odd (p / 2) := ⟨p / 4, by omega⟩
          exact hodd.neg_one_pow
        have hrec := legendreSym.quadratic_reciprocity' hp_ne2 (by decide : (3 : ℕ) ≠ 2)
        have hrec' : legendreSym 3 (p : ℤ) = (-1 : ℤ) ^ (p / 2) * legendreSym p 3 := by
          simpa using hrec
        rw [hleg3, hpow] at hrec'
        omega
      rw [h3]; norm_num
    omega
  have hp_prod : p ∣ x₁ * x₂ * x₃ := by
    have hpz : (p : ℤ) ∣ (x₁ : ℤ) * x₂ * x₃ := by
      rw [hprod]
      exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hpk) _
    exact Int.ofNat_dvd.mp (by push_cast; exact hpz)
  have hsum_sq_zero : ∀ a b : ℕ, (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 → p ∣ a ∧ p ∣ b := by
    intro a b hab
    by_contra hnot
    have hnsq : ¬ IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    by_cases ha : (a : ZMod p) = 0
    · have hb : (b : ZMod p) = 0 := by
        rw [ha, zero_pow (by decide), zero_add] at hab
        exact sq_eq_zero_iff.mp hab
      exact hnot ⟨(ZMod.natCast_eq_zero_iff a p).mp ha, (ZMod.natCast_eq_zero_iff b p).mp hb⟩
    · apply hnsq
      refine ⟨(b : ZMod p) / (a : ZMod p), ?_⟩
      field_simp [ha]
      linear_combination -hab
  have hsqp : (x₁ : ZMod p) ^ 2 + (x₂ : ZMod p) ^ 2 + (x₃ : ZMod p) ^ 2 = 0 := by
    have := congrArg (fun m : ℕ => (m : ZMod p)) hsq
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hd0] at this
    simpa using this
  have hall : p ∣ x₁ ∧ p ∣ x₂ ∧ p ∣ x₃ := by
    rcases hp.dvd_mul.mp hp_prod with h12 | h3
    · rcases hp.dvd_mul.mp h12 with h1 | h2
      · have h1z : (x₁ : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x₁ p).mpr h1
        rw [h1z, zero_pow (by decide), zero_add] at hsqp
        obtain ⟨h2, h3⟩ := hsum_sq_zero x₂ x₃ hsqp
        exact ⟨h1, h2, h3⟩
      · have h2z : (x₂ : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x₂ p).mpr h2
        rw [h2z, zero_pow (by decide), add_zero] at hsqp
        obtain ⟨h1, h3⟩ := hsum_sq_zero x₁ x₃ hsqp
        exact ⟨h1, h2, h3⟩
    · have h3z : (x₃ : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x₃ p).mpr h3
      rw [h3z, zero_pow (by decide), add_zero] at hsqp
      obtain ⟨h1, h2⟩ := hsum_sq_zero x₁ x₂ hsqp
      exact ⟨h1, h2, h3⟩
  have hbad : p ∣ Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ d) :=
    Nat.dvd_gcd (Nat.dvd_gcd hall.1 hall.2.1) (Nat.dvd_gcd hall.2.2 hpd)
  rw [hprim] at hbad
  exact absurd hbad (Nat.Prime.not_dvd_one hp)

/-- Branch 1 (`12 n < k`): nonexistence of reduced primitive sphere-ellipse witnesses with
`x₁ x₂ x₃ = k (k² - 144 n²)`. -/
def H1 : Prop :=
  ¬ ∃ d x₁ x₂ x₃ k n : ℕ,
    ReducedBase d x₁ x₂ x₃ k n ∧
    12 * n < k ∧
    x₁ * x₂ * x₃ = k * (k ^ 2 - 144 * n ^ 2)

/-- Branch 2 (`k < 12 n`): nonexistence of reduced primitive sphere-ellipse witnesses with
`x₁ x₂ x₃ = k (144 n² - k²)`. -/
def H2 : Prop :=
  ¬ ∃ d x₁ x₂ x₃ k n : ℕ,
    ReducedBase d x₁ x₂ x₃ k n ∧
    k < 12 * n ∧
    x₁ * x₂ * x₃ = k * (144 * n ^ 2 - k ^ 2)

theorem main : H1 → H2 → OMA.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  rintro ⟨d, hd3, hd5, hd_odd, x₁, x₂, x₃, hx1_pos, hx12, hx23, hx_rev,
    hx1_odd, hx2_odd, hx3_odd, hsq, hprim, e, y₁, y₂, he_pos, _, hell, _, hprod⟩
  obtain ⟨hx1_3, hx2_3, hx3_3⟩ := three_not_dvd_coords hsq hd3
  obtain ⟨h3d, hbound⟩ := archimedean_bounds hx1_pos hx12 hx_rev hsq
  obtain ⟨u₁, u₂, hu_ell, hu_prod⟩ := eliminate_ellipse_den he_pos hell hprod
  obtain ⟨k, n, hk_pos, hk_odd, hk3, hn_pos, hdkn, hprod_kn⟩ :=
    extract_kn_params hd_odd hd3 hx1_pos hx12 hx23 hx1_odd hx2_odd hx3_odd hbound hu_ell hu_prod
  have h243 := mod_243_rigidity hd3 hdkn hprod_kn
  have h7 := seven_not_dvd hsq hprim hdkn hprod_kn
  have hp11 : ∀ p : ℕ, p.Prime → p % 12 = 11 → ¬ p ∣ d :=
    fun p hp hp12 => prime_mod12_11_not_dvd hsq hprim hdkn hprod_kn hp hp12
  have hbase : ReducedBase d x₁ x₂ x₃ k n :=
    ⟨hd5, hd_odd, hd3, h7, hp11, hx1_pos, hx12, hx23, hx_rev,
      hx1_odd, hx2_odd, hx3_odd, hx1_3, hx2_3, hx3_3, hsq, hprim,
      h3d, hbound, hk_pos, hk_odd, hk3, hn_pos, hdkn, h243⟩
  have hne : k ≠ 12 * n := by
    intro heq
    subst heq
    have : (12 * n : ℤ) ^ 2 - 144 * (n : ℤ) ^ 2 = 0 := by ring
    push_cast at hprod_kn
    rw [show (12 * (n : ℤ)) ^ 2 - 144 * (n : ℤ) ^ 2 = 0 by ring, abs_zero, mul_zero] at hprod_kn
    have hx2_pos : 0 < x₂ := by omega
    have hx3_pos : 0 < x₃ := by omega
    have hpos : (0 : ℤ) < (x₁ : ℤ) * x₂ * x₃ := by positivity
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply h2
    refine ⟨d, x₁, x₂, x₃, k, n, hbase, hlt, ?_⟩
    have hlt_sq : (k : ℤ) ^ 2 < 144 * (n : ℤ) ^ 2 := by nlinarith
    rw [abs_of_neg (sub_neg.mpr hlt_sq)] at hprod_kn
    have hnat_le : k ^ 2 ≤ 144 * n ^ 2 := by nlinarith
    zify [hnat_le]
    linarith
  · apply h1
    refine ⟨d, x₁, x₂, x₃, k, n, hbase, hgt, ?_⟩
    have hgt_sq : 144 * (n : ℤ) ^ 2 < (k : ℤ) ^ 2 := by nlinarith
    rw [abs_of_pos (sub_pos.mpr hgt_sq)] at hprod_kn
    have hnat_le : 144 * n ^ 2 ≤ k ^ 2 := by nlinarith
    zify [hnat_le]
    linarith

end OMA.R_opg_quartic_rationally_derived_polynomials_R1_H2_R1_H1_R1_H2_R1
