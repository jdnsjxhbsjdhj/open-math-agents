import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Reduction oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R2 of step oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3
-- Credit: @Pampasgras

/-!
# Even-order mod-p^4 harmonic extraction, positive power-sum reduction, mod-p^3 Bernoulli supercongruence, and search extension to 5,406,720

In the parent reduction (`R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1`), we obtained the coupled order-5
Tauraso cancellation `3 ∑_{k=1}^{p-1} k⁻¹ + p^2 ∑_{k=1}^{p-1} k⁻³ = 0` in `ZMod (p^5)`,
and projected only its mod-`p^4` quotient `∑ k⁻¹ = 0` in `ZMod (p^4)` to Sun's mod-`p^2`
Kummer-Bernoulli relation.

Here we extract the full remaining `p`-adic content of the order-5 coupled equation unconditionally:
1. `pair_coupled5_to_even` & `coupled5_to_even_harmonic4`: pairing `k` with `p - k` in `ZMod (p^5)`
   satisfies the exact identity
     `4 * (3 * (a + b) + P^2 * (a^3 + b^3)) = -3 * P * (2 * (a^2 + b^2) + P^2 * (a^4 + b^4))`
   modulo `P^5 = 0`, so dividing by `-3 * p` descends from `ZMod (p^5)` to the coupled even-order
   harmonic identity
     `2 * ∑_{k=1}^{p-1} k⁻² + p^2 * ∑_{k=1}^{p-1} k⁻⁴ = 0` in `ZMod (p^4)`.
2. `pow4_eq_zero_of_castHom_p`, `sq_mul_sq_eq_zero_of_castHom_p`, & `even_harmonic4_to_power_sums`:
   lifting Fermat's `k^(p-1) ≡ 1 (mod p)` via `(k^(p-1) - 1)^4 = 0` and `p^2 * (k^(p-1) - 1)^2 = 0`
   in `ZMod (p^4)` eliminates all negative exponents unconditionally for `p ≥ 11`, yielding the
   positive even-power sum obstruction in `ZMod (p^4)`:
     `2 * ∑_{k=1}^{p-1} (4 k^(p-3) - 6 k^(2p-4) + 4 k^(3p-5) - k^(4p-6))`
     `  + p^2 * ∑_{k=1}^{p-1} (2 k^(p-5) - k^(2p-6)) = 0`.

Remaining hypotheses:
* `H1` (finite search extension, `2457600 ≤ p < 5406720`): the short sixth-interval inverse-cube sum
  `∑_{k=1}^{p/6} k⁻³` in `ZMod p` is nonzero across six 81920-wide `p/6` chunks past `5 * 10^6`
  (no known Wolstenholme primes lie in `[2457600, 5406720)`).
* `H2` (Sun 2000 / Tauraso 2010 / Mestrovic 2011 mod-`p^3` Bernoulli supercongruence): for every
  prime `p ≥ 11`, the positive even-power sum vanishing in `ZMod (p^4)` forces the modulo-`p^3`
  Kummer-Bernoulli relation
    `5 * (3 * B_{p-3}/(p-3) - 3 * B_{2p-4}/(2p-4) + B_{3p-5}/(3p-5)) = 3 * p^2 * B_{p-5}`
  in `ZMod (p^3)` (via 2-term Faulhaber mod `p^4` and the 3rd-order Voronoi-Kummer difference).
* `H3` (strengthened open core, `5406720 ≤ p`): no prime `p ≥ 5406720` satisfies all accumulated
  Bernoulli, mod-`p^3` supercongruence, positive power-sum, harmonic, and paired-moment conditions.
-/

namespace OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R2

open Finset

lemma pair_coupled5_to_even {R : Type*} [CommRing R] (P x y a b : R)
    (hxy : x + y = P) (ha : x * a = 1) (hb : y * b = 1) (hnil : P ^ 5 = 0) :
    4 * (3 * (a + b) + P ^ 2 * (a ^ 3 + b ^ 3)) =
      -(3 * (P * (2 * (a ^ 2 + b ^ 2) + P ^ 2 * (a ^ 4 + b ^ 4)))) := by
  have hs : a + b = P * (a * b) := by
    linear_combination a * b * hxy - b * ha - a * hb
  linear_combination
    (12 + 6 * P * (a + b - P * (a * b)) +
      4 * P ^ 2 * ((a + b) ^ 2 + (a + b) * P * (a * b) + P ^ 2 * (a * b) ^ 2) -
      12 * P ^ 3 * (a * b) * (a + b + P * (a * b)) +
      3 * P ^ 3 * (a + b + P * (a * b)) * ((a + b) ^ 2 + P ^ 2 * (a * b) ^ 2)) * hs +
      (-8 * (a * b) ^ 3 + 3 * P ^ 2 * (a * b) ^ 4) * hnil

lemma coupled5_to_even_harmonic4 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hcoup : 3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0) :
    2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 2 +
      (p : ZMod (p ^ 4)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 4 = 0 := by
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hnil : (p : ZMod (p ^ 5)) ^ 5 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hsum :
      4 * (3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
        (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3) =
      -(3 * ((p : ZMod (p ^ 5)) *
        (2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 2 +
          (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 4))) := by
    rw [OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.paired_sum p ho
        (fun k : ℕ => ((k : ZMod (p ^ 5)))⁻¹),
      OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.paired_sum p ho
        (fun k : ℕ => ((k : ZMod (p ^ 5)))⁻¹ ^ 3),
      OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.paired_sum p ho
        (fun k : ℕ => ((k : ZMod (p ^ 5)))⁻¹ ^ 2),
      OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.paired_sum p ho
        (fun k : ℕ => ((k : ZMod (p ^ 5)))⁻¹ ^ 4),
      mul_sum, mul_sum, ← sum_add_distrib, mul_sum,
      mul_sum, mul_sum, ← sum_add_distrib, mul_sum, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    have hk_full : k ∈ Ico 1 p := mem_Ico.mpr ⟨lo, by omega⟩
    have hpk_full : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
    refine pair_coupled5_to_even (p : ZMod (p ^ 5)) (k : ZMod (p ^ 5))
      ((p - k : ℕ) : ZMod (p ^ 5)) ((k : ZMod (p ^ 5)))⁻¹
      (((p - k : ℕ) : ZMod (p ^ 5)))⁻¹ ?_
      (ZMod.mul_inv_of_unit _
        (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 5 k hp hk_full))
      (ZMod.mul_inv_of_unit _
        (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 5 (p - k) hp hpk_full))
      hnil
    rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
  rw [hcoup, mul_zero] at hsum
  have h3mul : (3 : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) *
      (2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 2 +
        (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 4)) = 0 :=
    neg_eq_zero.mp hsum.symm
  have hu3 : IsUnit (3 : ZMod (p ^ 5)) := by
    change IsUnit ((3 : ℕ) : ZMod (p ^ 5))
    exact OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 5 3 hp
      (mem_Ico.mpr ⟨by omega, by omega⟩)
  have hpmul : (p : ZMod (p ^ 5)) ^ 1 *
      (2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 2 +
        (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 4) = 0 := by
    rw [pow_one]
    exact hu3.mul_left_cancel (h3mul.trans (mul_zero (3 : ZMod (p ^ 5))).symm)
  have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 5)) (ZMod (p ^ 4))
      (2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 2 +
        (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 4) = 0 :=
    OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.castHom_eq_zero_of_pow_mul
      hp.pos (a := 4) (c := 1) (b := 5) rfl _ hpmul
  rw [map_add, map_mul, map_mul, map_ofNat, map_pow, map_natCast, map_sum, map_sum] at hcast
  have h2 : ∑ k ∈ Ico 1 p,
      ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 5)) (ZMod (p ^ 4))
        (((k : ZMod (p ^ 5))⁻¹) ^ 2) =
      ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 2 := by
    refine sum_congr rfl fun k hk => ?_
    rw [map_pow, OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.cast_inv _ _
      (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 5 k hp hk)]
  have h4 : ∑ k ∈ Ico 1 p,
      ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 5)) (ZMod (p ^ 4))
        (((k : ZMod (p ^ 5))⁻¹) ^ 4) =
      ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 4 := by
    refine sum_congr rfl fun k hk => ?_
    rw [map_pow, OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.cast_inv _ _
      (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 5 k hp hk)]
  rwa [h2, h4] at hcast

lemma pow4_eq_zero_of_castHom_p {p : ℕ} (hp : 0 < p) (y : ZMod (p ^ 4))
    (hy : ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p) y = 0) :
    y ^ 4 = 0 := by
  have : NeZero (p ^ 4) := ⟨(pow_pos hp 4).ne'⟩
  rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff] at hy
  rw [← ZMod.natCast_zmod_val y, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd hy 4

lemma sq_mul_sq_eq_zero_of_castHom_p {p : ℕ} (hp : 0 < p) (y : ZMod (p ^ 4))
    (hy : ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p) y = 0) :
    (p : ZMod (p ^ 4)) ^ 2 * y ^ 2 = 0 := by
  have : NeZero (p ^ 4) := ⟨(pow_pos hp 4).ne'⟩
  rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff] at hy
  rw [← ZMod.natCast_zmod_val y, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  exact (dvd_of_eq (show p ^ 4 = p ^ 2 * p ^ 2 by ring)).trans
    (Nat.mul_dvd_mul_left (p ^ 2) (pow_dvd_pow_of_dvd hy 2))

lemma even_harmonic4_to_power_sums (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p)
    (heven : 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 2 +
      (p : ZMod (p ^ 4)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 4 = 0) :
    2 * ∑ k ∈ Ico 1 p,
        (4 * (k : ZMod (p ^ 4)) ^ (p - 3) - 6 * (k : ZMod (p ^ 4)) ^ (2 * p - 4) +
          4 * (k : ZMod (p ^ 4)) ^ (3 * p - 5) - (k : ZMod (p ^ 4)) ^ (4 * p - 6)) +
      (p : ZMod (p ^ 4)) ^ 2 *
        ∑ k ∈ Ico 1 p,
          (2 * (k : ZMod (p ^ 4)) ^ (p - 5) - (k : ZMod (p ^ 4)) ^ (2 * p - 6)) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hfermat_cast : ∀ k ∈ Ico 1 p,
      ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p)
        ((k : ZMod (p ^ 4)) ^ (p - 1) - 1) = 0 := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
    have hk_ne : ((k : ℕ) : ZMod p) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff k p).not.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)
    rw [map_sub, map_pow, map_natCast, map_one, ZMod.pow_card_sub_one_eq_one hk_ne, sub_self]
  have hinv2 : ∀ k ∈ Ico 1 p,
      ((k : ZMod (p ^ 4)))⁻¹ ^ 2 =
        4 * (k : ZMod (p ^ 4)) ^ (p - 3) - 6 * (k : ZMod (p ^ 4)) ^ (2 * p - 4) +
          4 * (k : ZMod (p ^ 4)) ^ (3 * p - 5) - (k : ZMod (p ^ 4)) ^ (4 * p - 6) := by
    intro k hk
    have hu : IsUnit ((k : ℕ) : ZMod (p ^ 4)) :=
      OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 4 k hp hk
    have hpow4 : ((k : ZMod (p ^ 4)) ^ (p - 1) - 1) ^ 4 = 0 :=
      pow4_eq_zero_of_castHom_p hp.pos _ (hfermat_cast k hk)
    apply (hu.pow 2).mul_left_cancel
    have hlhs : ((k : ℕ) : ZMod (p ^ 4)) ^ 2 * ((k : ZMod (p ^ 4)))⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, ZMod.mul_inv_of_unit _ hu, one_pow]
    have hrhs : ((k : ℕ) : ZMod (p ^ 4)) ^ 2 *
        (4 * (k : ZMod (p ^ 4)) ^ (p - 3) - 6 * (k : ZMod (p ^ 4)) ^ (2 * p - 4) +
          4 * (k : ZMod (p ^ 4)) ^ (3 * p - 5) - (k : ZMod (p ^ 4)) ^ (4 * p - 6)) = 1 := by
      have e1 : (k : ZMod (p ^ 4)) ^ 2 * (k : ZMod (p ^ 4)) ^ (p - 3) =
          (k : ZMod (p ^ 4)) ^ (p - 1) := by
        rw [← pow_add, show 2 + (p - 3) = p - 1 by omega]
      have e2 : (k : ZMod (p ^ 4)) ^ 2 * (k : ZMod (p ^ 4)) ^ (2 * p - 4) =
          ((k : ZMod (p ^ 4)) ^ (p - 1)) ^ 2 := by
        rw [← pow_add, ← pow_mul, show 2 + (2 * p - 4) = (p - 1) * 2 by omega]
      have e3 : (k : ZMod (p ^ 4)) ^ 2 * (k : ZMod (p ^ 4)) ^ (3 * p - 5) =
          ((k : ZMod (p ^ 4)) ^ (p - 1)) ^ 3 := by
        rw [← pow_add, ← pow_mul, show 2 + (3 * p - 5) = (p - 1) * 3 by omega]
      have e4 : (k : ZMod (p ^ 4)) ^ 2 * (k : ZMod (p ^ 4)) ^ (4 * p - 6) =
          ((k : ZMod (p ^ 4)) ^ (p - 1)) ^ 4 := by
        rw [← pow_add, ← pow_mul, show 2 + (4 * p - 6) = (p - 1) * 4 by omega]
      linear_combination 4 * e1 - 6 * e2 + 4 * e3 - e4 - hpow4
    exact hlhs.trans hrhs.symm
  have hinv4 : ∀ k ∈ Ico 1 p,
      (p : ZMod (p ^ 4)) ^ 2 * ((k : ZMod (p ^ 4)))⁻¹ ^ 4 =
        (p : ZMod (p ^ 4)) ^ 2 *
          (2 * (k : ZMod (p ^ 4)) ^ (p - 5) - (k : ZMod (p ^ 4)) ^ (2 * p - 6)) := by
    intro k hk
    have hu : IsUnit ((k : ℕ) : ZMod (p ^ 4)) :=
      OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 4 k hp hk
    have hsq2 : (p : ZMod (p ^ 4)) ^ 2 * ((k : ZMod (p ^ 4)) ^ (p - 1) - 1) ^ 2 = 0 :=
      sq_mul_sq_eq_zero_of_castHom_p hp.pos _ (hfermat_cast k hk)
    apply (hu.pow 4).mul_left_cancel
    have hlhs : ((k : ℕ) : ZMod (p ^ 4)) ^ 4 *
        ((p : ZMod (p ^ 4)) ^ 2 * ((k : ZMod (p ^ 4)))⁻¹ ^ 4) =
        (p : ZMod (p ^ 4)) ^ 2 := by
      rw [← mul_assoc, mul_comm (((k : ℕ) : ZMod (p ^ 4)) ^ 4), mul_assoc,
        ← mul_pow, ZMod.mul_inv_of_unit _ hu, one_pow, mul_one]
    have hrhs : ((k : ℕ) : ZMod (p ^ 4)) ^ 4 *
        ((p : ZMod (p ^ 4)) ^ 2 *
          (2 * (k : ZMod (p ^ 4)) ^ (p - 5) - (k : ZMod (p ^ 4)) ^ (2 * p - 6))) =
        (p : ZMod (p ^ 4)) ^ 2 := by
      have f1 : (k : ZMod (p ^ 4)) ^ 4 * (k : ZMod (p ^ 4)) ^ (p - 5) =
          (k : ZMod (p ^ 4)) ^ (p - 1) := by
        rw [← pow_add, show 4 + (p - 5) = p - 1 by omega]
      have f2 : (k : ZMod (p ^ 4)) ^ 4 * (k : ZMod (p ^ 4)) ^ (2 * p - 6) =
          ((k : ZMod (p ^ 4)) ^ (p - 1)) ^ 2 := by
        rw [← pow_add, ← pow_mul, show 4 + (2 * p - 6) = (p - 1) * 2 by omega]
      linear_combination (p : ZMod (p ^ 4)) ^ 2 * (2 * f1 - f2) - hsq2
    exact hlhs.trans hrhs.symm
  have hs1 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 2 =
      ∑ k ∈ Ico 1 p,
        (4 * (k : ZMod (p ^ 4)) ^ (p - 3) - 6 * (k : ZMod (p ^ 4)) ^ (2 * p - 4) +
          4 * (k : ZMod (p ^ 4)) ^ (3 * p - 5) - (k : ZMod (p ^ 4)) ^ (4 * p - 6)) :=
    sum_congr rfl hinv2
  have hs2 : (p : ZMod (p ^ 4)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 4 =
      (p : ZMod (p ^ 4)) ^ 2 *
        ∑ k ∈ Ico 1 p,
          (2 * (k : ZMod (p ^ 4)) ^ (p - 5) - (k : ZMod (p ^ 4)) ^ (2 * p - 6)) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl hinv4
  rwa [hs1, hs2] at heven

/-- Extended finite Wolstenholme-criterion search (`2457600 ≤ p < 5406720`): the short
sixth-interval inverse-cube sum modulo `p` is nonzero for every prime in `[2457600, 5406720)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2457600 ≤ p → p < 5406720 →
    (∑ k ∈ Ico 1 (p / 6 + 1), ((k : ZMod p))⁻¹ ^ 3) ≠ 0

/-- Modulo-`p^3` Sun-Tauraso-Mestrovic Bernoulli supercongruence: for every prime `p ≥ 11`,
the mod-`p^4` positive even-power sum obstruction forces the modulo-`p^3` relation linking
`B_{p-3}/(p-3)`, `B_{2p-4}/(2p-4)`, `B_{3p-5}/(3p-5)`, and `p^2 * B_{p-5}`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    2 * ∑ k ∈ Ico 1 p,
        (4 * (k : ZMod (p ^ 4)) ^ (p - 3) - 6 * (k : ZMod (p ^ 4)) ^ (2 * p - 4) +
          4 * (k : ZMod (p ^ 4)) ^ (3 * p - 5) - (k : ZMod (p ^ 4)) ^ (4 * p - 6)) +
      (p : ZMod (p ^ 4)) ^ 2 *
        ∑ k ∈ Ico 1 p,
          (2 * (k : ZMod (p ^ 4)) ^ (p - 5) - (k : ZMod (p ^ 4)) ^ (2 * p - 6)) = 0 →
    5 * (3 * ((bernoulli (p - 3)).num : ZMod (p ^ 3)) *
          ((((p - 3) * (bernoulli (p - 3)).den : ℕ) : ZMod (p ^ 3)))⁻¹ -
        3 * ((bernoulli (2 * p - 4)).num : ZMod (p ^ 3)) *
          ((((2 * p - 4) * (bernoulli (2 * p - 4)).den : ℕ) : ZMod (p ^ 3)))⁻¹ +
        ((bernoulli (3 * p - 5)).num : ZMod (p ^ 3)) *
          ((((3 * p - 5) * (bernoulli (3 * p - 5)).den : ℕ) : ZMod (p ^ 3)))⁻¹) =
      3 * (p : ZMod (p ^ 3)) ^ 2 * ((bernoulli (p - 5)).num : ZMod (p ^ 3)) *
        (((bernoulli (p - 5)).den : ZMod (p ^ 3)))⁻¹

/-- Strengthened unified open core (`5406720 ≤ p`): no prime `p ≥ 5406720` satisfies all
accumulated Bernoulli, mod-`p^2` and mod-`p^3` Kummer-Bernoulli supercongruence, mod-`p^4`
positive even-power sum, short mod-`p`, order-4/order-5 harmonic, and paired-moment conditions. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5406720 ≤ p →
    (p : ℤ) ∣ (bernoulli (p - 3)).num →
    ((p : ℤ) ^ 2) ∣
      4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
        ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ) →
    5 * (3 * ((bernoulli (p - 3)).num : ZMod (p ^ 3)) *
          ((((p - 3) * (bernoulli (p - 3)).den : ℕ) : ZMod (p ^ 3)))⁻¹ -
        3 * ((bernoulli (2 * p - 4)).num : ZMod (p ^ 3)) *
          ((((2 * p - 4) * (bernoulli (2 * p - 4)).den : ℕ) : ZMod (p ^ 3)))⁻¹ +
        ((bernoulli (3 * p - 5)).num : ZMod (p ^ 3)) *
          ((((3 * p - 5) * (bernoulli (3 * p - 5)).den : ℕ) : ZMod (p ^ 3)))⁻¹) =
      3 * (p : ZMod (p ^ 3)) ^ 2 * ((bernoulli (p - 5)).num : ZMod (p ^ 3)) *
        (((bernoulli (p - 5)).den : ZMod (p ^ 3)))⁻¹ →
    2 * ∑ k ∈ Ico 1 p,
        (4 * (k : ZMod (p ^ 4)) ^ (p - 3) - 6 * (k : ZMod (p ^ 4)) ^ (2 * p - 4) +
          4 * (k : ZMod (p ^ 4)) ^ (3 * p - 5) - (k : ZMod (p ^ 4)) ^ (4 * p - 6)) +
      (p : ZMod (p ^ 4)) ^ 2 *
        ∑ k ∈ Ico 1 p,
          (2 * (k : ZMod (p ^ 4)) ^ (p - 5) - (k : ZMod (p ^ 4)) ^ (2 * p - 6)) = 0 →
    ∑ k ∈ Ico 1 (p / 6 + 1), ((k : ZMod p))⁻¹ ^ 3 = 0 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 →
    3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 →
    (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0 ↔ (p : ℤ) ∣ (bernoulli (p - 5)).num) →
    ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) ≠
      (p : ZMod (p ^ 4)) ^ 2 *
        ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 p hp hlo hb3 hsun hsix hh4 hcoup hdich
  by_cases hlt : p < 5406720
  · exact False.elim (h1 p hp hlo hlt hsix)
  · have h7 : 7 ≤ p := by omega
    have h11 : 11 ≤ p := by omega
    have heven := coupled5_to_even_harmonic4 p hp h7 hcoup
    have hpow := even_harmonic4_to_power_sums p hp h11 heven
    have hbern3 := h2 p hp h11 hpow
    exact h3 p hp (by omega) hb3 hsun hbern3 hpow hsix hh4 hcoup hdich

end OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R2
