import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
Reduction of `EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R1.H2.R1.H3`.

Separates:
1. `H1`: Existence of the global root-number parity `w` satisfying Bhargava-Shankar Theorem 1 +
   Dokchitser-Dokchitser 5-parity, together with the Rohrlich-Halberstadt local twist-sign
   product formula at `p = 2`, `p = 3`, and multiplicative primes `p >= 5, p % 4 = 3`.
2. `H2`: Purely elementary lattice-point and `p % 4 = 3` parity density bound (`>= 0.5501`) for
   the explicit `(2, 3)`-congruence family in `heightLE H`.

Unconditionally proved inside this reduction:
- `oddPart6_chi4_eq_prod`: expresses `ZMod.χ₄` of the prime-to-6 part of `|D|` as the product
  of `(-1)^(v_p |D|)` over primes `p >= 5` with `p % 4 = 3`.
- `mult34_parity_eq_chi4_mul_bad34`: Bhargava-Shankar Proposition 5.3 algebraic identity
  converting the multiplicative prime parity `(-1)^|{p >= 5 : p % 4 = 3, p | D, p ∤ A}|` into
  `ZMod.χ₄(oddPart6 |D|) * (-1)^|bad34 E|`.
- `sign_236_identity`: exact global sign reciprocity combining the 2-adic, 3-adic, and
  prime-to-6 `ZMod.χ₄` factors into `if 0 < D then -1 else 1`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Finset Filter
open scoped BigOperators Classical

private lemma oddPart6_coprime {n : ℕ} (hn : n ≠ 0) :
    ¬ (2 ∣ n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)) ∧
    ¬ (3 ∣ n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h6dvd : 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n ∣ n :=
    (Nat.Coprime.pow _ _ (by decide)).mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd pow_padicValNat_dvd
  have hmul : 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n *
      (n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)) = n := Nat.mul_div_cancel' h6dvd
  constructor
  · rintro ⟨k, hk⟩
    refine pow_succ_padicValNat_not_dvd (p := 2) hn ⟨3 ^ padicValNat 3 n * k, ?_⟩
    calc n = 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n *
              (n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)) := hmul.symm
      _ = 2 ^ (padicValNat 2 n + 1) * (3 ^ padicValNat 3 n * k) := by rw [hk]; ring
  · rintro ⟨k, hk⟩
    refine pow_succ_padicValNat_not_dvd (p := 3) hn ⟨2 ^ padicValNat 2 n * k, ?_⟩
    calc n = 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n *
              (n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)) := hmul.symm
      _ = 3 ^ (padicValNat 3 n + 1) * (2 ^ padicValNat 2 n * k) := by rw [hk]; ring

private lemma oddPart6_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)).primeFactors = n.primeFactors.filter (· ≥ 5) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h6dvd : 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n ∣ n :=
    (Nat.Coprime.pow _ _ (by decide)).mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd pow_padicValNat_dvd
  have hmul : 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n *
      (n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)) = n := Nat.mul_div_cancel' h6dvd
  have hne : n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact hn hmul.symm
  have ⟨hnd2, hnd3⟩ := oddPart6_coprime hn
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, ne_eq, hne, not_false_eq_true, and_true, hn]
  constructor
  · rintro ⟨hp, hdvd⟩
    refine ⟨⟨hp, hdvd.trans (Nat.div_dvd_of_dvd h6dvd)⟩, ?_⟩
    have hne2 : p ≠ 2 := by intro h; subst h; exact hnd2 hdvd
    have hne3 : p ≠ 3 := by intro h; subst h; exact hnd3 hdvd
    have hge2 : 2 ≤ p := hp.two_le
    have hne4 : p ≠ 4 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 4) hp
    omega
  · rintro ⟨⟨hp, hdvd⟩, hp5⟩
    refine ⟨hp, ?_⟩
    rw [← hmul] at hdvd
    have hcop2 : Nat.Coprime p (2 ^ padicValNat 2 n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hp (by decide)).mpr (by omega))
    have hcop3 : Nat.Coprime p (3 ^ padicValNat 3 n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hp (by decide)).mpr (by omega))
    exact (hcop2.mul_right hcop3).dvd_of_dvd_mul_left hdvd

private lemma padicValNat_oddPart6 {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp5 : 5 ≤ p) :
    padicValNat p (n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)) = padicValNat p n := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have h6dvd : 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n ∣ n :=
    (Nat.Coprime.pow _ _ (by decide)).mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd pow_padicValNat_dvd
  have hmul : 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n *
      (n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)) = n := Nat.mul_div_cancel' h6dvd
  have hne : n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact hn hmul.symm
  have h6ne : 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n ≠ 0 := by positivity
  have hval := congrArg (padicValNat p) hmul
  rw [padicValNat.mul h6ne hne, padicValNat.mul (by positivity) (by positivity),
    padicValNat.pow, padicValNat.pow] at hval
  have hv2 : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd (by
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega)
  have hv3 : padicValNat p 3 = 0 := padicValNat.eq_zero_of_not_dvd (by
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega)
  rw [hv2, hv3] at hval
  simpa using hval

private lemma oddPart6_chi4_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ZMod.χ₄ ((n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n) : ℕ) : ZMod 4) =
      ∏ p ∈ n.primeFactors.filter (· ≥ 5),
        if p % 4 = 3 then (-1 : ℤ) ^ padicValNat p n else 1 := by
  let m := n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)
  have ⟨hnd2, _⟩ := oddPart6_coprime hn
  have hm_odd : m % 2 = 1 := by
    have : ¬ (m % 2 = 0) := fun h => hnd2 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hm_ne : m ≠ 0 := by intro h; simp [h] at hm_odd
  have hfact : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hm_ne).symm
  have hchi_rhs : ZMod.χ₄ (m : ZMod 4) =
      ∏ p ∈ m.primeFactors, (ZMod.χ₄ (p : ZMod 4)) ^ (m.factorization p) := by
    conv_lhs => rw [hfact]
    push_cast
    rw [map_prod]
    exact Finset.prod_congr rfl fun p _ => map_pow _ _ _
  rw [hchi_rhs, oddPart6_primeFactors hn]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Finset.mem_filter] at hp
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp.1).1
  have hp5 : 5 ≤ p := hp.2
  have : Fact p.Prime := ⟨hp_prime⟩
  have hval_eq : m.factorization p = padicValNat p n := by
    rw [Nat.factorization_def _ hp_prime]
    exact padicValNat_oddPart6 hn hp_prime hp5
  rw [hval_eq]
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · simp [hp_odd, h1]
  · simp [hp_odd, h3]

private lemma mult34_parity_eq_chi4_mul_bad34 {a : ℤ} {n : ℕ} (hn : n ≠ 0) :
    (-1 : ℤ) ^ (n.primeFactors.filter fun p : ℕ => 5 ≤ p ∧ p % 4 = 3 ∧ ¬ ((p : ℤ) ∣ a)).card =
      ZMod.χ₄ ((n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n) : ℕ) : ZMod 4) *
        (-1 : ℤ) ^ (n.primeFactors.filter fun p : ℕ =>
          5 ≤ p ∧ p % 4 = 3 ∧
            ((¬ ((p : ℤ) ∣ a) ∧ Even (padicValNat p n)) ∨
              (((p : ℤ) ∣ a) ∧ Odd (padicValNat p n)))).card := by
  rw [oddPart6_chi4_eq_prod hn]
  have hL : (-1 : ℤ) ^ (n.primeFactors.filter fun p : ℕ => 5 ≤ p ∧ p % 4 = 3 ∧ ¬ ((p : ℤ) ∣ a)).card =
      ∏ p ∈ n.primeFactors.filter (· ≥ 5),
        if p % 4 = 3 ∧ ¬ ((p : ℤ) ∣ a) then (-1 : ℤ) else 1 := by
    have hsub :
        (n.primeFactors.filter fun p : ℕ => 5 ≤ p ∧ p % 4 = 3 ∧ ¬ ((p : ℤ) ∣ a)) =
        (n.primeFactors.filter (· ≥ 5)).filter fun p : ℕ => p % 4 = 3 ∧ ¬ ((p : ℤ) ∣ a) := by
      ext p; simp [and_assoc]
    rw [hsub, ← Finset.prod_filter]; simp
  have hR : (-1 : ℤ) ^ (n.primeFactors.filter fun p : ℕ =>
        5 ≤ p ∧ p % 4 = 3 ∧
          ((¬ ((p : ℤ) ∣ a) ∧ Even (padicValNat p n)) ∨
            (((p : ℤ) ∣ a) ∧ Odd (padicValNat p n)))).card =
      ∏ p ∈ n.primeFactors.filter (· ≥ 5),
        if p % 4 = 3 ∧ ((¬ ((p : ℤ) ∣ a) ∧ Even (padicValNat p n)) ∨
          (((p : ℤ) ∣ a) ∧ Odd (padicValNat p n))) then (-1 : ℤ) else 1 := by
    have hsub :
        (n.primeFactors.filter fun p : ℕ =>
          5 ≤ p ∧ p % 4 = 3 ∧
            ((¬ ((p : ℤ) ∣ a) ∧ Even (padicValNat p n)) ∨
              (((p : ℤ) ∣ a) ∧ Odd (padicValNat p n)))) =
        (n.primeFactors.filter (· ≥ 5)).filter fun p : ℕ =>
          p % 4 = 3 ∧ ((¬ ((p : ℤ) ∣ a) ∧ Even (padicValNat p n)) ∨
            (((p : ℤ) ∣ a) ∧ Odd (padicValNat p n))) := by
      ext p; simp [and_assoc]
    rw [hsub, ← Finset.prod_filter]; simp
  rw [hL, hR, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hmod : p % 4 = 3
  · by_cases hA : (p : ℤ) ∣ a
    · rcases Nat.even_or_odd (padicValNat p n) with hev | hodd
      · have hnot : ¬ Odd (padicValNat p n) := Nat.not_odd_iff_even.mpr hev
        simp [hmod, hA, hev, hnot]
      · have hnot : ¬ Even (padicValNat p n) := Nat.not_even_iff_odd.mpr hodd
        simp [hmod, hA, hodd, hnot, Odd.neg_one_pow]
    · rcases Nat.even_or_odd (padicValNat p n) with hev | hodd
      · have hnot : ¬ Odd (padicValNat p n) := Nat.not_odd_iff_even.mpr hev
        simp [hmod, hA, hev, hnot]
      · have hnot : ¬ Even (padicValNat p n) := Nat.not_even_iff_odd.mpr hodd
        simp [hmod, hA, hodd, hnot, Odd.neg_one_pow]
  · simp [hmod]

private lemma sign_236_identity {D : ℤ} (hD : D ≠ 0) :
    ZMod.χ₄ ((-D / (2 : ℤ) ^ padicValNat 2 D.natAbs : ℤ) : ZMod 4) *
      (-1 : ℤ) ^ padicValNat 3 D.natAbs *
      ZMod.χ₄ ((D.natAbs / (2 ^ padicValNat 2 D.natAbs * 3 ^ padicValNat 3 D.natAbs) : ℕ) : ZMod 4) =
      if 0 < D then -1 else 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hDne : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have h2dvd : 2 ^ padicValNat 2 D.natAbs ∣ D.natAbs := pow_padicValNat_dvd
  have h3dvd : 3 ^ padicValNat 3 D.natAbs ∣ D.natAbs := pow_padicValNat_dvd
  have h6dvd : 2 ^ padicValNat 2 D.natAbs * 3 ^ padicValNat 3 D.natAbs ∣ D.natAbs :=
    (Nat.Coprime.pow _ _ (by decide)).mul_dvd_of_dvd_of_dvd h2dvd h3dvd
  let q2 : ℕ := D.natAbs / 2 ^ padicValNat 2 D.natAbs
  let q6 : ℕ := D.natAbs / (2 ^ padicValNat 2 D.natAbs * 3 ^ padicValNat 3 D.natAbs)
  have hq2_mul : 2 ^ padicValNat 2 D.natAbs * q2 = D.natAbs := Nat.mul_div_cancel' h2dvd
  have hq6_mul : 2 ^ padicValNat 2 D.natAbs * 3 ^ padicValNat 3 D.natAbs * q6 = D.natAbs :=
    Nat.mul_div_cancel' h6dvd
  have hq2_eq : q2 = 3 ^ padicValNat 3 D.natAbs * q6 := by
    have hpos : 0 < 2 ^ padicValNat 2 D.natAbs := by positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    linarith [hq2_mul, hq6_mul]
  have hq2_odd : q2 % 2 = 1 := by
    have hnd : ¬ (2 ∣ q2) := by
      rintro ⟨k, hk⟩
      refine pow_succ_padicValNat_not_dvd (p := 2) hDne ⟨k, ?_⟩
      calc D.natAbs = 2 ^ padicValNat 2 D.natAbs * q2 := hq2_mul.symm
        _ = 2 ^ (padicValNat 2 D.natAbs + 1) * k := by rw [hk]; ring
    have : ¬ (q2 % 2 = 0) := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    omega
  have hchi_q2_sq : ZMod.χ₄ (q2 : ZMod 4) * ZMod.χ₄ (q2 : ZMod 4) = 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    have hmod : q2 % 4 = 1 ∨ q2 % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · simp [hq2_odd, h1]
    · simp [hq2_odd, h3]
  have hchi3 : ZMod.χ₄ ((3 : ZMod 4) ^ padicValNat 3 D.natAbs) =
      (-1 : ℤ) ^ padicValNat 3 D.natAbs := by
    rw [map_pow]
    have h3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    rw [h3]
  have hchi_q2 : ZMod.χ₄ (q2 : ZMod 4) =
      (-1 : ℤ) ^ padicValNat 3 D.natAbs * ZMod.χ₄ (q6 : ZMod 4) := by
    rw [hq2_eq]
    push_cast
    rw [map_mul, hchi3]
  have hdiv_eq : -D / (2 : ℤ) ^ padicValNat 2 D.natAbs =
      (if 0 < D then -1 else 1) * (q2 : ℤ) := by
    have h2z_pos : (0 : ℤ) < (2 : ℤ) ^ padicValNat 2 D.natAbs := by positivity
    have hq2_z : (2 : ℤ) ^ padicValNat 2 D.natAbs * (q2 : ℤ) = (D.natAbs : ℤ) := by
      exact_mod_cast hq2_mul
    by_cases hpos : 0 < D
    · simp only [hpos, ↓reduceIte, neg_one_mul]
      have hDabs : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg (le_of_lt hpos)
      have heq : -D = (2 : ℤ) ^ padicValNat 2 D.natAbs * (-(q2 : ℤ)) := by linarith
      rw [heq, Int.mul_ediv_cancel_left _ (ne_of_gt h2z_pos)]
    · simp only [hpos, ↓reduceIte, one_mul]
      have hDneg : D < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD
      have hDabs : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos (le_of_lt hDneg)
      have heq : -D = (2 : ℤ) ^ padicValNat 2 D.natAbs * (q2 : ℤ) := by linarith
      rw [heq, Int.mul_ediv_cancel_left _ (ne_of_gt h2z_pos)]
  rw [hdiv_eq]
  push_cast
  rw [map_mul, mul_assoc, ← hchi_q2, mul_assoc, hchi_q2_sq, mul_one]
  split_ifs <;> decide

/-- Bhargava-Shankar Theorem 1 + Dokchitser-Dokchitser 5-parity + Rohrlich-Halberstadt local
twist-sign product formula for the global root-number parity `w`. -/
def H1 : Prop :=
  ∃ w : RatEllipticCurve → Bool,
  (∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, ∀ T : Finset RatEllipticCurve, (T : Set RatEllipticCurve) = heightLE H →
  (∑ E ∈ T, (5 : ℝ) ^ (
  let P := E.toWeierstrass.Point
  let r := Nat.log 5 (Nat.card (P ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : P →ₗ[ℤ] P)))
  if (Odd r ↔ ((w E = true) ≠ (∃ Q : P, Q ≠ 0 ∧ (5 : ℕ) • Q = 0))) then r else r + 1)) ≤ (6 + ε) * (T.card : ℝ)) ∧
  (∀ E E' : RatEllipticCurve, E'.A = E.A → E'.B = -E.B →
  let a := E.A; let b := E.B; let d := 4 * a ^ 3 + 27 * b ^ 2
  let s2 : ℤ :=
  if b % 2 ≠ 0 then
  if a % 2 ≠ 0 then if a % 4 = 1 ∧ (2 * a + b * b) % 16 = 3 then -1 else 1
  else if a % 4 = 2 ∧ b * b % 16 = 9 then -1 else 1
  else if b % 4 = 2 then
  if a % 2 = 0 then if a % 4 = 0 then -1 else 1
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
  if a % 3 ≠ 0 then 1
  else if b % 3 ≠ 0 then
  if a % 9 = 0 then if b * b % 9 = 1 then -1 else 1
  else if a % 9 = 3 then if b * b % 9 = 7 then -1 else 1
  else if padicValNat 3 d.natAbs ≤ 5 then 1
  else if Even (padicValNat 3 d.natAbs) then 1 else -1
  else if b % 9 ≠ 0 then 1 else if a % 9 ≠ 0 then -1
  else if b % 27 ≠ 0 ∨ a % 27 ≠ 0 then 1 else 0
  s2 ≠ 0 → s3 ≠ 0 →
  (w E' = !w E ↔
  s2 * s3 * ZMod.χ₄ ((-d / (2 : ℤ) ^ padicValNat 2 d.natAbs : ℤ) : ZMod 4) *
  (-1 : ℤ) ^ padicValNat 3 d.natAbs *
  (-1 : ℤ) ^ (d.natAbs.primeFactors.filter fun p : ℕ => 5 ≤ p ∧ p % 4 = 3 ∧ ¬ ((p : ℤ) ∣ a)).card = -1))

/-- Bhargava-Shankar Theorem 6 reduced to pure elementary lattice-point and `p % 4 = 3` counting:
at least 55.01% of height-bounded reduced curves lie in the explicit `(2, 3)`-congruence and
`p % 4 = 3` parity family. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, ∀ T : Finset RatEllipticCurve, (T : Set RatEllipticCurve) = heightLE H →
  (0.5501 - ε) * (T.card : ℝ) ≤
  ((T.filter fun E =>
  let a := E.A; let b := E.B; let d := 4 * a ^ 3 + 27 * b ^ 2
  let s2 : ℤ :=
  if b % 2 ≠ 0 then
  if a % 2 ≠ 0 then if a % 4 = 1 ∧ (2 * a + b * b) % 16 = 3 then -1 else 1
  else if a % 4 = 2 ∧ b * b % 16 = 9 then -1 else 1
  else if b % 4 = 2 then
  if a % 2 = 0 then if a % 4 = 0 then -1 else 1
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
  if a % 3 ≠ 0 then 1
  else if b % 3 ≠ 0 then
  if a % 9 = 0 then if b * b % 9 = 1 then -1 else 1
  else if a % 9 = 3 then if b * b % 9 = 7 then -1 else 1
  else if padicValNat 3 d.natAbs ≤ 5 then 1
  else if Even (padicValNat 3 d.natAbs) then 1 else -1
  else if b % 9 ≠ 0 then 1 else if a % 9 ≠ 0 then -1
  else if b % 27 ≠ 0 ∨ a % 27 ≠ 0 then 1 else 0
  let bad := (d.natAbs.primeFactors.filter fun p : ℕ =>
  5 ≤ p ∧ p % 4 = 3 ∧
  ((¬ ((p : ℤ) ∣ a) ∧ Even (padicValNat p d.natAbs)) ∨
  (((p : ℤ) ∣ a) ∧ Odd (padicValNat p d.natAbs)))).card
  s2 ≠ 0 ∧ s3 ≠ 0 ∧ s2 * s3 * (-1 : ℤ) ^ bad = if 0 < d then 1 else -1).card : ℝ)

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2
  rcases h1 with ⟨w, hmean, hflip_loc⟩
  refine ⟨w, ?_⟩
  intro ε hε
  filter_upwards [hmean ε hε, h2 ε hε] with H hm hf T hT
  refine ⟨hm T hT, ?_⟩
  have hsub :
      (T.filter fun E =>
        let a := E.A; let b := E.B; let d := 4 * a ^ 3 + 27 * b ^ 2
        let s2 : ℤ :=
          if b % 2 ≠ 0 then
            if a % 2 ≠ 0 then if a % 4 = 1 ∧ (2 * a + b * b) % 16 = 3 then -1 else 1
            else if a % 4 = 2 ∧ b * b % 16 = 9 then -1 else 1
          else if b % 4 = 2 then
            if a % 2 = 0 then if a % 4 = 0 then -1 else 1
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
          if a % 3 ≠ 0 then 1
          else if b % 3 ≠ 0 then
            if a % 9 = 0 then if b * b % 9 = 1 then -1 else 1
            else if a % 9 = 3 then if b * b % 9 = 7 then -1 else 1
            else if padicValNat 3 d.natAbs ≤ 5 then 1
            else if Even (padicValNat 3 d.natAbs) then 1 else -1
          else if b % 9 ≠ 0 then 1 else if a % 9 ≠ 0 then -1
          else if b % 27 ≠ 0 ∨ a % 27 ≠ 0 then 1 else 0
        let bad := (d.natAbs.primeFactors.filter fun p : ℕ =>
          5 ≤ p ∧ p % 4 = 3 ∧
            ((¬ ((p : ℤ) ∣ a) ∧ Even (padicValNat p d.natAbs)) ∨
              (((p : ℤ) ∣ a) ∧ Odd (padicValNat p d.natAbs)))).card
        s2 ≠ 0 ∧ s3 ≠ 0 ∧ s2 * s3 * (-1 : ℤ) ^ bad = if 0 < d then 1 else -1) ⊆
      (T.filter fun E => ∀ E' : RatEllipticCurve, E'.A = E.A → E'.B = -E.B → w E' = !w E) := by
    intro E hE
    rw [Finset.mem_filter] at hE ⊢
    refine ⟨hE.1, fun E' hA hB => ?_⟩
    rcases hE.2 with ⟨hs2_ne, hs3_ne, hs_eq⟩
    rw [hflip_loc E E' hA hB hs2_ne hs3_ne]
    let D : ℤ := 4 * E.A ^ 3 + 27 * E.B ^ 2
    have hDne : D ≠ 0 := E.Δ_ne_zero
    have hDnat : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hDne
    rw [mult34_parity_eq_chi4_mul_bad34 (a := E.A) hDnat]
    have hsign := sign_236_identity hDne
    have hrearr :
        ∀ (x y z u v : ℤ),
          x * y * z * u * (v * (-1 : ℤ) ^ (D.natAbs.primeFactors.filter fun p : ℕ =>
            5 ≤ p ∧ p % 4 = 3 ∧
              ((¬ ((p : ℤ) ∣ E.A) ∧ Even (padicValNat p D.natAbs)) ∨
                (((p : ℤ) ∣ E.A) ∧ Odd (padicValNat p D.natAbs)))).card) =
          (x * y * (-1 : ℤ) ^ (D.natAbs.primeFactors.filter fun p : ℕ =>
            5 ≤ p ∧ p % 4 = 3 ∧
              ((¬ ((p : ℤ) ∣ E.A) ∧ Even (padicValNat p D.natAbs)) ∨
                (((p : ℤ) ∣ E.A) ∧ Odd (padicValNat p D.natAbs)))).card) * (z * u * v) := by
      intros; ring
    rw [hrearr, hsign, hs_eq]
    split_ifs <;> norm_num
  have hle := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
  exact (hf T hT).trans hle

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1
