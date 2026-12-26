import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
Reduction of `EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R1.H2.R1.H3.R1.H1`.

Instantiates the existentially quantified global root-number parity `w` via the canonical analytic
root number of Mathlib's `WeierstrassCurve.LSeries` (whether the completed Hasse-Weil L-function
`Λ(s) = N^(s/2) (2π)^(-s) Γ(s) L(E, s)` extends to an entire function satisfying
`Λ(2 - s) = -Λ(s)`), separating:
1. `H1`: Bhargava-Shankar Theorem 1 combined with Dokchitser-Dokchitser 5-parity for the
   canonical analytic root number.
2. `H2`: Rohrlich-Halberstadt local-to-global root-number twist-sign formula at `p = 2, 3`
   factored against the explicit multiplicative `p >= 5` local root-number twist signs
   `w_p(E) * w_p(E')` (split vs nonsplit multiplicative reduction via `IsSquare (±2 A B : ZMod p)`).

Unconditionally proved inside this reduction:
- `not_dvd_B_of_dvd_D_not_dvd_A`: for a prime `p >= 5` with `p | 4 A^3 + 27 B^2` and `p ∤ A`,
  we have `p ∤ B`, so `-2 A B` is a unit modulo `p`.
- `isSquare_neg_iff_of_mod_four_eq_one` and `isSquare_neg_iff_of_mod_four_eq_three`:
  sign flip of quadratic residuosity under `u ↦ -u` in `(ZMod p)ˣ` depending on `p % 4`.
- `multGe5_twist`: proves that the product of multiplicative local root-number twist signs
  `(if IsSquare (-2 A B : ZMod p) then -1 else 1) * (if IsSquare (2 A B : ZMod p) then -1 else 1)`
  over primes `p >= 5` dividing `D` with `p ∤ A` equals
  `(-1)^|{p >= 5 : p % 4 = 3, p | D, p ∤ A}|`.
- `main`: combines `H1`, `H2`, and `multGe5_twist` to close the parent hypothesis.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Finset Filter
open scoped BigOperators Classical Real

private lemma not_dvd_B_of_dvd_D_not_dvd_A {a b : ℤ} {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2)
    (hA : ¬ ((p : ℤ) ∣ a)) : ¬ ((p : ℤ) ∣ b) := by
  intro hB
  have hB2 : (p : ℤ) ∣ 27 * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow hB (by decide)) 27
  have h4a3 : (p : ℤ) ∣ 4 * a ^ 3 := by
    have := dvd_sub hD hB2
    simpa using this
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd h4a3 with h4 | ha3
  · have h4n : p ∣ 4 := Int.natCast_dvd_natCast.mp h4
    have := Nat.le_of_dvd (by decide) h4n
    omega
  · exact hA (hp_int.dvd_of_dvd_pow ha3)

private lemma zmod_ne_zero_of_not_dvd {a b : ℤ} {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA : ¬ ((p : ℤ) ∣ a)) (hB : ¬ ((p : ℤ) ∣ b)) :
    ((-2 * a * b : ℤ) : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : (p : ℤ) ∣ -2 * a * b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd hdvd with h2a | hB'
  · rcases hp_int.dvd_or_dvd h2a with h2 | hA'
    · have h2' : (p : ℤ) ∣ (2 : ℕ) := by
        simpa using dvd_neg.mp h2
      have h2n : p ∣ 2 := Int.natCast_dvd_natCast.mp h2'
      have := Nat.le_of_dvd (by decide) h2n
      omega
    · exact hA hA'
  · exact hB hB'

private lemma isSquare_neg_iff_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hmod : p % 4 = 1) (u : ZMod p) : IsSquare (-u) ↔ IsSquare u := by
  have hneg1 : IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  constructor
  · intro h
    have : IsSquare ((-1 : ZMod p) * (-u)) := hneg1.mul h
    simpa using this
  · intro h
    have : IsSquare ((-1 : ZMod p) * u) := hneg1.mul h
    simpa using this

private lemma isSquare_neg_iff_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hmod : p % 4 = 3) {u : ZMod p} (hu : u ≠ 0) : IsSquare (-u) ↔ ¬ IsSquare u := by
  have hneg1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro h; subst h; simp at hy; exact hu hy
    refine hneg1 ⟨x * y⁻¹, ?_⟩
    have hmul : (x * y⁻¹) * (x * y⁻¹) = (x * x) * (y * y)⁻¹ := by ring
    rw [hmul, ← hx, ← hy]
    field_simp [hu]
  · intro hnu
    by_contra hnnegu
    have hp_ne2 : p ≠ 2 := by omega
    have hleg1 : legendreSym p (-1 : ℤ) = -1 := by
      rw [legendreSym.at_neg_one hp_ne2]
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      have : p % 2 = 1 := by omega
      simp [this, hmod]
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ZMod p) = u := ⟨(u.val : ℤ), by simp⟩
    have hlegu : legendreSym p n = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      exact hnu
    have hlegnu : legendreSym p (-n) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa [Int.cast_neg] using hnnegu
    have hmul : legendreSym p (-n) = legendreSym p (-1 : ℤ) * legendreSym p n := by
      rw [← legendreSym.mul]
      simp
    rw [hleg1, hlegu, hlegnu] at hmul
    norm_num at hmul

private lemma multGe5_factor_twist {a b : ℤ} {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2)
    (hA : ¬ ((p : ℤ) ∣ a)) :
    (if IsSquare ((-2 * a * b : ℤ) : ZMod p) then (-1 : ℤ) else 1) *
      (if IsSquare ((2 * a * b : ℤ) : ZMod p) then (-1 : ℤ) else 1) =
    if p % 4 = 3 then -1 else 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hB : ¬ ((p : ℤ) ∣ b) := not_dvd_B_of_dvd_D_not_dvd_A hp hp5 hD hA
  have hu_ne : ((-2 * a * b : ℤ) : ZMod p) ≠ 0 := zmod_ne_zero_of_not_dvd hp hp5 hA hB
  have hneg : ((2 * a * b : ℤ) : ZMod p) = -((-2 * a * b : ℤ) : ZMod p) := by
    push_cast
    ring
  rw [hneg]
  set u : ZMod p := ((-2 * a * b : ℤ) : ZMod p)
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · have hiff := isSquare_neg_iff_of_mod_four_eq_one h1 u
    have hne3 : ¬ (p % 4 = 3) := by omega
    simp only [hne3, ↓reduceIte]
    by_cases hsq : IsSquare u
    · simp only [hsq, hiff.mpr hsq, ↓reduceIte]; norm_num
    · simp only [hsq, mt hiff.mp hsq, ↓reduceIte]; norm_num
  · have hiff := isSquare_neg_iff_of_mod_four_eq_three h3 hu_ne
    simp only [h3, ↓reduceIte]
    by_cases hsq : IsSquare u
    · simp only [hsq, mt hiff.mp (not_not.mpr hsq), ↓reduceIte]; norm_num
    · simp only [hsq, hiff.mpr hsq, ↓reduceIte]; norm_num

private lemma multGe5_twist (a b : ℤ) :
    (∏ p ∈ (4 * a ^ 3 + 27 * b ^ 2).natAbs.primeFactors.filter (fun p : ℕ => 5 ≤ p ∧ ¬ ((p : ℤ) ∣ a)),
      (if IsSquare ((-2 * a * b : ℤ) : ZMod p) then (-1 : ℤ) else 1) *
        (if IsSquare ((2 * a * b : ℤ) : ZMod p) then (-1 : ℤ) else 1)) =
    (-1 : ℤ) ^ ((4 * a ^ 3 + 27 * b ^ 2).natAbs.primeFactors.filter fun p : ℕ =>
      5 ≤ p ∧ p % 4 = 3 ∧ ¬ ((p : ℤ) ∣ a)).card := by
  have hcongr :
      (∏ p ∈ (4 * a ^ 3 + 27 * b ^ 2).natAbs.primeFactors.filter (fun p : ℕ => 5 ≤ p ∧ ¬ ((p : ℤ) ∣ a)),
        (if IsSquare ((-2 * a * b : ℤ) : ZMod p) then (-1 : ℤ) else 1) *
          (if IsSquare ((2 * a * b : ℤ) : ZMod p) then (-1 : ℤ) else 1)) =
      ∏ p ∈ (4 * a ^ 3 + 27 * b ^ 2).natAbs.primeFactors.filter (fun p : ℕ => 5 ≤ p ∧ ¬ ((p : ℤ) ∣ a)),
        if p % 4 = 3 then (-1 : ℤ) else 1 := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp.1).1
    have hp_dvd_nat : p ∣ (4 * a ^ 3 + 27 * b ^ 2).natAbs := (Nat.mem_primeFactors.mp hp.1).2.1
    have hp_dvd_int : (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 := Int.natCast_dvd.mpr hp_dvd_nat
    exact multGe5_factor_twist hp_prime hp.2.1 hp_dvd_int hp.2.2
  rw [hcongr]
  have hsub :
      ((4 * a ^ 3 + 27 * b ^ 2).natAbs.primeFactors.filter fun p : ℕ =>
        5 ≤ p ∧ p % 4 = 3 ∧ ¬ ((p : ℤ) ∣ a)) =
      ((4 * a ^ 3 + 27 * b ^ 2).natAbs.primeFactors.filter fun p : ℕ =>
        5 ≤ p ∧ ¬ ((p : ℤ) ∣ a)).filter fun p : ℕ => p % 4 = 3 := by
    ext p; simp only [Finset.mem_filter]; tauto
  rw [hsub, ← Finset.prod_filter]
  simp

private lemma bool_eq_not_iff_sign_mul_eq_neg_one (b₁ b₂ : Bool) :
    b₂ = !b₁ ↔ (if b₁ then (-1 : ℤ) else 1) * (if b₂ then (-1 : ℤ) else 1) = -1 := by
  cases b₁ <;> cases b₂ <;> decide

/-- Bhargava-Shankar Theorem 1 combined with Dokchitser-Dokchitser 5-parity for the canonical
analytic root number of `E.toWeierstrass.LSeries`. -/
def H1 : Prop :=
  let w (E : RatEllipticCurve) : Bool :=
    if ∃ (N : ℕ) (Λ : ℂ → ℂ), 0 < N ∧ Differentiable ℂ Λ ∧
      (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
        Λ s = (N : ℂ) ^ (s / 2) * (2 * π : ℂ) ^ (-s) * Complex.Gamma s *
          E.toWeierstrass.LSeries s) ∧ (∀ s : ℂ, Λ (2 - s) = -Λ s)
    then true else false
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    ∀ T : Finset RatEllipticCurve, (T : Set RatEllipticCurve) = heightLE H →
      (∑ E ∈ T, (5 : ℝ) ^ (
        let P := E.toWeierstrass.Point
        let r := Nat.log 5 (Nat.card (P ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : P →ₗ[ℤ] P)))
        if (Odd r ↔ ((w E = true) ≠ (∃ Q : P, Q ≠ 0 ∧ (5 : ℕ) • Q = 0)))
        then r else r + 1)) ≤ (6 + ε) * (T.card : ℝ)

/-- Rohrlich-Halberstadt local-to-global root-number twist-sign formula at `p = 2` and `p = 3`
for the canonical analytic root number of `E.toWeierstrass.LSeries`, factored against the
multiplicative `p >= 5` local root-number twist signs. -/
def H2 : Prop :=
  let w (E : RatEllipticCurve) : Bool :=
    if ∃ (N : ℕ) (Λ : ℂ → ℂ), 0 < N ∧ Differentiable ℂ Λ ∧
      (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
        Λ s = (N : ℂ) ^ (s / 2) * (2 * π : ℂ) ^ (-s) * Complex.Gamma s *
          E.toWeierstrass.LSeries s) ∧ (∀ s : ℂ, Λ (2 - s) = -Λ s)
    then true else false
  ∀ E E' : RatEllipticCurve, E'.A = E.A → E'.B = -E.B →
  let a := E.A; let b := E.B; let d := 4 * a ^ 3 + 27 * b ^ 2
  let v3 := padicValNat 3 d.natAbs
  let s2 : ℤ :=
  if b % 2 ≠ 0 then if a % 2 ≠ 0 then if a % 4 = 1 ∧ (2 * a + b * b) % 16 = 3 then -1 else 1
  else if a % 4 = 2 ∧ b * b % 16 = 9 then -1 else 1
  else if b % 4 = 2 then if a % 2 = 0 then if a % 4 = 0 then -1 else 1
  else if d % 16 ≠ 0 then 1
  else if d % 32 ≠ 0 then if a % 8 = 1 ∧ (4 * a - b * b) % 128 = 64 then 1 else -1
  else if d % 64 ≠ 0 then 1
  else if d % 128 ≠ 0 then if (4 * a - b * b) % 128 = 112 then 1 else -1 else 0
  else if a % 2 ≠ 0 then if a % 4 = 3 ∧ b % 8 = 0 then 1 else -1
  else if a % 4 = 2 then if a % 8 = 6 then 1 else -1
  else if b % 8 = 4 then if a % 8 = 0 then 1 else if (16 * a + b * b) % 256 = 208 then 1 else -1
  else if b % 16 = 8 then -1
  else if a % 8 = 4 ∧ b % 32 = 0 then if a % 16 = 4 ∧ b % 64 = 0 then -1 else 1
  else if a % 16 = 0 ∧ (b % 32 = 16 ∨ b % 64 = 32) then -1 else 0
  let s3 : ℤ :=
  if a % 3 ≠ 0 then 1 else if b % 3 ≠ 0 then
  if a % 9 = 0 then if b * b % 9 = 1 then -1 else 1
  else if a % 9 = 3 then if b * b % 9 = 7 then -1 else 1
  else if v3 ≤ 5 then 1 else if Even v3 then 1 else -1
  else if b % 9 ≠ 0 then 1 else if a % 9 ≠ 0 then -1
  else if b % 27 ≠ 0 ∨ a % 27 ≠ 0 then 1 else 0
  s2 ≠ 0 → s3 ≠ 0 →
  (if w E then (-1 : ℤ) else 1) * (if w E' then (-1 : ℤ) else 1) =
  s2 * s3 * ZMod.χ₄ ((-d / (2 : ℤ) ^ padicValNat 2 d.natAbs : ℤ) : ZMod 4) * (-1 : ℤ) ^ v3 *
  ∏ p ∈ d.natAbs.primeFactors.filter (fun p : ℕ => 5 ≤ p ∧ ¬ ((p : ℤ) ∣ a)),
    (let u : ZMod p := (2 * a * b : ℤ)
    (if IsSquare (-u) then (-1 : ℤ) else 1) * (if IsSquare u then (-1 : ℤ) else 1))

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2
  let w (E : RatEllipticCurve) : Bool :=
    if ∃ (N : ℕ) (Λ : ℂ → ℂ), 0 < N ∧ Differentiable ℂ Λ ∧
      (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
        Λ s = (N : ℂ) ^ (s / 2) * (2 * π : ℂ) ^ (-s) * Complex.Gamma s *
          E.toWeierstrass.LSeries s) ∧ (∀ s : ℂ, Λ (2 - s) = -Λ s)
    then true else false
  refine ⟨w, h1, ?_⟩
  intro E E' hA hB
  dsimp only
  intro hs2 hs3
  rw [bool_eq_not_iff_sign_mul_eq_neg_one]
  have hprod := h2 E E' hA hB hs2 hs3
  dsimp only at hprod
  have hmult :
      (∏ p ∈ (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs.primeFactors.filter
        (fun p : ℕ => 5 ≤ p ∧ ¬ ((p : ℤ) ∣ E.A)),
        (if IsSquare (-((2 * E.A * E.B : ℤ) : ZMod p)) then (-1 : ℤ) else 1) *
          (if IsSquare ((2 * E.A * E.B : ℤ) : ZMod p) then (-1 : ℤ) else 1)) =
      (-1 : ℤ) ^ ((4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs.primeFactors.filter fun p : ℕ =>
        5 ≤ p ∧ p % 4 = 3 ∧ ¬ ((p : ℤ) ∣ E.A)).card := by
    have hcongr :
        (∏ p ∈ (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs.primeFactors.filter
          (fun p : ℕ => 5 ≤ p ∧ ¬ ((p : ℤ) ∣ E.A)),
          (if IsSquare (-((2 * E.A * E.B : ℤ) : ZMod p)) then (-1 : ℤ) else 1) *
            (if IsSquare ((2 * E.A * E.B : ℤ) : ZMod p) then (-1 : ℤ) else 1)) =
        ∏ p ∈ (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs.primeFactors.filter
          (fun p : ℕ => 5 ≤ p ∧ ¬ ((p : ℤ) ∣ E.A)),
          (if IsSquare ((-2 * E.A * E.B : ℤ) : ZMod p) then (-1 : ℤ) else 1) *
            (if IsSquare ((2 * E.A * E.B : ℤ) : ZMod p) then (-1 : ℤ) else 1) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      have hneg : ((-2 * E.A * E.B : ℤ) : ZMod p) = -((2 * E.A * E.B : ℤ) : ZMod p) := by
        push_cast; ring
      rw [hneg]
    rw [hcongr, multGe5_twist E.A E.B]
  rw [hmult] at hprod
  rw [hprod]

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1
