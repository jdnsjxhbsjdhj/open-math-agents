import OMAStatements.S_mo_456295
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.KrullDimension

open CategoryTheory AlgebraicGeometry Polynomial Opposite
open scoped BigOperators
open OMA.S_mo_456295

namespace Mathoverflow456295

open Polynomial

/-- In the UFD `ℂ[X]`, if `a * b = r ^ 2` with `IsCoprime a b`, then `a` and `b` are squares. -/
lemma isSquare_of_mul_eq_sq {a b r : Polynomial ℂ} (hcop : IsCoprime a b) (hab : a * b = r ^ 2) :
    ∃ u v : Polynomial ℂ, a = u ^ 2 ∧ b = v ^ 2 := by
  obtain ⟨y, ⟨u, hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hcop hab
  obtain ⟨z, ⟨v, hv⟩⟩ :=
    exists_associated_pow_of_mul_eq_pow' hcop.symm ((mul_comm b a).trans hab)
  obtain ⟨ca, -, hca⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨cb, -, hcb⟩ := Polynomial.isUnit_iff.mp v.isUnit
  obtain ⟨sa, hsa⟩ := IsAlgClosed.exists_pow_nat_eq (ca : ℂ) (show 0 < 2 by omega)
  obtain ⟨sb, hsb⟩ := IsAlgClosed.exists_pow_nat_eq (cb : ℂ) (show 0 < 2 by omega)
  refine ⟨C sa * y, C sb * z, ?_, ?_⟩
  · rw [mul_pow, ← map_pow, hsa, hca, ← hu]; ring
  · rw [mul_pow, ← map_pow, hsb, hcb, ← hv]; ring

/-- If `q ^ 3 = t ^ 2` in the UFD `ℂ[X]`, then `q = c ^ 2` for some `c : ℂ[X]`. -/
lemma eq_sq_of_cube_eq_sq {q t : Polynomial ℂ} (hq : q ≠ 0) (h : q ^ 3 = t ^ 2) :
    ∃ c : Polynomial ℂ, q = c ^ 2 := by
  have hqdvd : ∀ n : ℕ, ∀ a b : Polynomial ℂ,
      a.natDegree = n → a ≠ 0 → a ^ 3 = b ^ 2 → a ∣ b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hdeg ha hb
      by_cases hu : IsUnit a
      · exact hu.dvd
      · obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
        have hpp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
        obtain ⟨a1, rfl⟩ := hpa
        have ha1 : a1 ≠ 0 := right_ne_zero_of_mul ha
        obtain ⟨b1, rfl⟩ : p ∣ b := hpp.dvd_of_dvd_pow ⟨p ^ 2 * a1 ^ 3, by rw [← hb]; ring⟩
        have h1 : p * a1 ^ 3 = b1 ^ 2 :=
          mul_left_cancel₀ (pow_ne_zero 2 hpp.ne_zero) (by linear_combination hb)
        obtain ⟨b2, rfl⟩ : p ∣ b1 := hpp.dvd_of_dvd_pow ⟨a1 ^ 3, h1.symm⟩
        have h2 : a1 ^ 3 = p * b2 ^ 2 :=
          mul_left_cancel₀ hpp.ne_zero (by linear_combination h1)
        obtain ⟨a2, rfl⟩ : p ∣ a1 := hpp.dvd_of_dvd_pow ⟨b2 ^ 2, h2⟩
        have ha2 : a2 ≠ 0 := right_ne_zero_of_mul ha1
        have h3 : p ^ 2 * a2 ^ 3 = b2 ^ 2 :=
          mul_left_cancel₀ hpp.ne_zero (by linear_combination h2)
        obtain ⟨b3, rfl⟩ : p ∣ b2 := hpp.dvd_of_dvd_pow ⟨p * a2 ^ 3, by rw [← h3]; ring⟩
        have h4 : a2 ^ 3 = b3 ^ 2 :=
          mul_left_cancel₀ (pow_ne_zero 2 hpp.ne_zero) (by linear_combination h3)
        have hdp : 0 < p.natDegree := Nat.pos_of_ne_zero fun h0 =>
          hp.not_isUnit (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
            exact isUnit_C.mpr (Units.mk0 (p.coeff 0) (fun hc =>
              hpp.ne_zero ((Polynomial.eq_C_of_natDegree_eq_zero h0).trans
                (by rw [hc, map_zero])))).isUnit)
        have hlt : a2.natDegree < n := by
          rw [← hdeg, Polynomial.natDegree_mul hpp.ne_zero ha1,
            Polynomial.natDegree_mul hpp.ne_zero ha2]; omega
        obtain ⟨k, rfl⟩ := ih a2.natDegree hlt a2 b3 rfl ha2 h4
        exact ⟨p * k, by ring⟩
  obtain ⟨c, rfl⟩ := hqdvd q.natDegree q t rfl hq h
  exact ⟨c, mul_left_cancel₀ (pow_ne_zero 2 hq) (by linear_combination h)⟩

lemma isCoprime_sub_add_poly {u c : Polynomial ℂ} (hcop : IsCoprime u c) :
    IsCoprime (u - c) (u + c) := by
  rcases hcop with ⟨p, q, hpq⟩
  refine ⟨C (2⁻¹ : ℂ) * (p - q), C (2⁻¹ : ℂ) * (p + q), ?_⟩
  have h2 : C (2⁻¹ : ℂ) * (2 : Polynomial ℂ) = 1 := by
    change C (2⁻¹ : ℂ) * C (2 : ℂ) = 1
    rw [← map_mul, inv_mul_cancel₀ (two_ne_zero' ℂ), map_one]
  calc C (2⁻¹ : ℂ) * (p - q) * (u - c) + C (2⁻¹ : ℂ) * (p + q) * (u + c)
      = (C (2⁻¹ : ℂ) * 2) * (p * u + q * c) := by ring
    _ = 1 := by rw [h2, hpq, one_mul]

/-- Fermat's infinite descent over `ℂ[X]`: `u^4 - c^4 = r^2` has no nonconstant coprime solution. -/
lemma no_poly_quartic_diff_sq :
    ∀ n : ℕ, ∀ u c r : Polynomial ℂ,
      max u.natDegree c.natDegree = n → 0 < n → IsCoprime u c → u ^ 4 - c ^ 4 ≠ r ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u c r hdeg hn hcop heq
    have h2 : C (2⁻¹ : ℂ) * (2 : Polynomial ℂ) = 1 := by
      change C (2⁻¹ : ℂ) * C (2 : ℂ) = 1
      rw [← map_mul, inv_mul_cancel₀ (two_ne_zero' ℂ), map_one]
    obtain ⟨v, q, hv, hq⟩ := isSquare_of_mul_eq_sq
      (isCoprime_sub_add_poly (hcop.pow (m := 2) (n := 2)))
      (by rw [← heq]; ring : (u ^ 2 - c ^ 2) * (u ^ 2 + c ^ 2) = r ^ 2)
    obtain ⟨a, b, ha, hb⟩ := isSquare_of_mul_eq_sq (isCoprime_sub_add_poly hcop)
      (by rw [← hv]; ring : (u - c) * (u + c) = v ^ 2)
    have hu : u = C (2⁻¹ : ℂ) * (b ^ 2 + a ^ 2) := by
      calc u = (C (2⁻¹ : ℂ) * 2) * u := by rw [h2, one_mul]
        _ = C (2⁻¹ : ℂ) * ((u + c) + (u - c)) := by ring
        _ = C (2⁻¹ : ℂ) * (b ^ 2 + a ^ 2) := by rw [hb, ha]
    have hc : c = C (2⁻¹ : ℂ) * (b ^ 2 - a ^ 2) := by
      calc c = (C (2⁻¹ : ℂ) * 2) * c := by rw [h2, one_mul]
        _ = C (2⁻¹ : ℂ) * ((u + c) - (u - c)) := by ring
        _ = C (2⁻¹ : ℂ) * (b ^ 2 - a ^ 2) := by rw [hb, ha]
    have hda : 2 * a.natDegree ≤ n := by
      rw [← Polynomial.natDegree_pow a 2, ← ha, ← hdeg]
      exact Polynomial.natDegree_sub_le u c
    have hdb : 2 * b.natDegree ≤ n := by
      rw [← Polynomial.natDegree_pow b 2, ← hb, ← hdeg]
      exact Polynomial.natDegree_add_le u c
    set m := max a.natDegree b.natDegree
    have hmlt : m < n := by
      have hm1 : a.natDegree ≤ m := le_max_left _ _
      have hm2 : b.natDegree ≤ m := le_max_right _ _
      rcases max_choice a.natDegree b.natDegree with hm | hm <;> omega
    have hmpos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      have hma : a.natDegree = 0 := le_antisymm ((le_max_left _ _).trans hm_eq.le) (Nat.zero_le _)
      have hmb : b.natDegree = 0 :=
        le_antisymm ((le_max_right _ _).trans hm_eq.le) (Nat.zero_le _)
      have hdu : u.natDegree = 0 := by
        rw [hu]
        refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_add_le _ _).trans ?_))
        simp [Polynomial.natDegree_pow, hma, hmb]
      have hdc : c.natDegree = 0 := by
        rw [hc]
        refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_sub_le _ _).trans ?_))
        simp [Polynomial.natDegree_pow, hma, hmb]
      rw [hdu, hdc, max_self] at hdeg; omega
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (show 0 < 4 by omega)
    have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
    obtain ⟨s2, hs2⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (show 0 < 2 by omega)
    have hcop_ab : IsCoprime a (C ζ * b) := by
      have h1 : IsCoprime (a ^ 2) (b ^ 2) := by
        rw [← ha, ← hb]; exact isCoprime_sub_add_poly hcop
      have h2' : IsCoprime a b := (IsCoprime.pow_iff (by omega) (by omega)).mp h1
      have hζu : IsUnit (C ζ) := ⟨⟨C ζ, C ζ⁻¹,
        by rw [← C_mul, mul_inv_cancel₀ hζ0, C_1],
        by rw [← C_mul, inv_mul_cancel₀ hζ0, C_1]⟩, rfl⟩
      exact (isCoprime_mul_unit_left_right hζu a b).mpr h2'
    have hdeg_ab : max a.natDegree (C ζ * b).natDegree = m := by
      rw [Polynomial.natDegree_C_mul hζ0]
    have hnew : a ^ 4 - (C ζ * b) ^ 4 = (C s2 * q) ^ 2 := by
      have hsum : a ^ 4 + b ^ 4 = C (2 : ℂ) * q ^ 2 := by
        have hsum2 : (2 : Polynomial ℂ) * (u ^ 2 + c ^ 2) = a ^ 4 + b ^ 4 := by
          have h1 : (2 : Polynomial ℂ) * u = b ^ 2 + a ^ 2 := by rw [← ha, ← hb]; ring
          have h2c : (2 : Polynomial ℂ) * c = b ^ 2 - a ^ 2 := by rw [← ha, ← hb]; ring
          have h4 : (2 : Polynomial ℂ) * ((2 : Polynomial ℂ) * (u ^ 2 + c ^ 2)) =
              (2 : Polynomial ℂ) * (a ^ 4 + b ^ 4) := by
            calc (2 : Polynomial ℂ) * ((2 : Polynomial ℂ) * (u ^ 2 + c ^ 2))
                = ((2 : Polynomial ℂ) * u) ^ 2 + ((2 : Polynomial ℂ) * c) ^ 2 := by ring
              _ = (2 : Polynomial ℂ) * (a ^ 4 + b ^ 4) := by rw [h1, h2c]; ring
          exact mul_left_cancel₀
            (show (2 : Polynomial ℂ) ≠ 0 from C_ne_zero.mpr (two_ne_zero' ℂ)) h4
        rw [← hsum2, hq]; rfl
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, hζ, hs2, map_neg, map_one, neg_one_mul,
        sub_neg_eq_add, hsum]
    exact ih m hmlt a (C ζ * b) (C s2 * q) hdeg_ab hmpos hcop_ab hnew

/-- Reduce any fraction `a / b` in `FractionRing ℂ[X]` to coprime numerator and denominator. -/
lemma exists_coprime_div_poly (z : FractionRing (Polynomial ℂ)) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧ IsCoprime p q ∧
      z = algebraMap (Polynomial ℂ) _ p / algebraMap (Polynomial ℂ) _ q := by
  obtain ⟨p0, q0, hq0_mem, hz⟩ := IsFractionRing.div_surjective (A := Polynomial ℂ) z
  have hq0 : q0 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq0_mem
  let g := EuclideanDomain.gcd p0 q0
  obtain ⟨p, hp⟩ : g ∣ p0 := EuclideanDomain.gcd_dvd_left p0 q0
  obtain ⟨q, hq⟩ : g ∣ q0 := EuclideanDomain.gcd_dvd_right p0 q0
  have hg0 : g ≠ 0 := fun h => hq0 (by rw [hq, h, zero_mul])
  have hq_ne : q ≠ 0 := fun h => hq0 (by rw [hq, h, mul_zero])
  have hcop : IsCoprime p q := by
    refine EuclideanDomain.isCoprime_of_dvd (fun ⟨_, h2⟩ => hq_ne h2) ?_
    intro d hnu hd hdp hdq
    have hdg : g * d ∣ g * 1 := by
      rw [mul_one]
      exact EuclideanDomain.dvd_gcd
        (hp ▸ mul_dvd_mul_left g hdp) (hq ▸ mul_dvd_mul_left g hdq)
    exact hnu (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg0).mp hdg))
  have hgι : algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) g ≠ 0 :=
    fun h => hg0 (IsFractionRing.injective (Polynomial ℂ) _ (h.trans (map_zero _).symm))
  refine ⟨p, q, hq_ne, hcop, ?_⟩
  rw [← hz, hp, hq, map_mul, map_mul, mul_div_mul_left _ _ hgι]

/-- The elliptic curve `W^2 = Z^3 - Z` admits no nonconstant `ℂ(X)`-points. -/
lemma eq_const_of_elliptic_ratfunc (Z W : FractionRing (Polynomial ℂ))
    (hZW : W ^ 2 = Z ^ 3 - Z) :
    ∃ a : ℂ, Z = algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) (C a) := by
  let K := FractionRing (Polynomial ℂ)
  let ι := algebraMap (Polynomial ℂ) K
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) K
  obtain ⟨p, q, hq_ne, hcop_pq, hZ⟩ := exists_coprime_div_poly Z
  obtain ⟨w, s, hs_ne, hcop_ws, hW⟩ := exists_coprime_div_poly W
  have hιq : ι q ≠ 0 := fun h => hq_ne (hι_inj (h.trans (map_zero _).symm))
  have hιs : ι s ≠ 0 := fun h => hs_ne (hι_inj (h.trans (map_zero _).symm))
  have hpoly : w ^ 2 * q ^ 3 = s ^ 2 * (p * (p - q) * (p + q)) := by
    apply hι_inj
    have h1 : (ι w / ι s) ^ 2 = (ι p / ι q) ^ 3 - ι p / ι q := by rwa [← hZ, ← hW]
    have h2 := congr_arg (fun x => x * (ι s ^ 2 * ι q ^ 3)) h1
    have hL : (ι w / ι s) ^ 2 * (ι s ^ 2 * ι q ^ 3) = ι w ^ 2 * ι q ^ 3 := by
      rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hιs)]
    have hR : ((ι p / ι q) ^ 3 - ι p / ι q) * (ι s ^ 2 * ι q ^ 3) =
        ι s ^ 2 * (ι p * (ι p - ι q) * (ι p + ι q)) := by
      rw [sub_mul, div_pow, mul_comm (ι s ^ 2), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 3 hιq)]
      have hq1 : ι p / ι q * (ι q ^ 3 * ι s ^ 2) = ι p * ι q ^ 2 * ι s ^ 2 := by
        calc ι p / ι q * (ι q ^ 3 * ι s ^ 2)
            = (ι p / ι q * ι q) * (ι q ^ 2 * ι s ^ 2) := by ring
          _ = ι p * ι q ^ 2 * ι s ^ 2 := by rw [div_mul_cancel₀ _ hιq]; ring
      rw [hq1]; ring
    rw [hL, hR] at h2
    simpa only [map_mul, map_pow, map_sub, map_add] using h2
  have hcop_ppq : IsCoprime (p * (p - q) * (p + q)) q := by
    rcases hcop_pq with ⟨a, b, hab⟩
    exact IsCoprime.mul_left
      (IsCoprime.mul_left ⟨a, b, hab⟩ ⟨a, a + b, by rw [← hab]; ring⟩)
      ⟨a, b - a, by rw [← hab]; ring⟩
  have hq3_dvd : q ^ 3 ∣ s ^ 2 :=
    hcop_ppq.symm.pow_left.dvd_of_dvd_mul_right ⟨w ^ 2, by linear_combination -hpoly⟩
  have hs2_dvd : s ^ 2 ∣ q ^ 3 :=
    (hcop_ws.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left
      ⟨p * (p - q) * (p + q), by linear_combination hpoly⟩
  obtain ⟨uq, huq⟩ := associated_of_dvd_dvd hq3_dvd hs2_dvd
  obtain ⟨cq, hcq_u, hcq⟩ := Polynomial.isUnit_iff.mp uq.isUnit
  have hcq0 : cq ≠ 0 := hcq_u.ne_zero
  obtain ⟨sqc, hsqc⟩ := IsAlgClosed.exists_pow_nat_eq cq (show 0 < 2 by omega)
  have hsqc0 : sqc ≠ 0 := by rintro rfl; simp at hsqc; exact hcq0 hsqc.symm
  have hq3_eq : q ^ 3 = (C sqc⁻¹ * s) ^ 2 := by
    have h1 : q ^ 3 * C cq = s ^ 2 := by rw [hcq, huq]
    have h2 : C (cq : ℂ) * (C sqc⁻¹) ^ 2 = 1 := by
      rw [← map_pow, inv_pow, hsqc, ← map_mul, mul_inv_cancel₀ hcq0, map_one]
    rw [mul_pow, ← h1]
    calc q ^ 3 = q ^ 3 * (C (cq : ℂ) * C sqc⁻¹ ^ 2) := by rw [h2, mul_one]
      _ = C sqc⁻¹ ^ 2 * (q ^ 3 * C (cq : ℂ)) := by ring
  obtain ⟨c, hqc⟩ := eq_sq_of_cube_eq_sq hq_ne hq3_eq
  have hprod_sq : p * ((p - q) * (p + q)) = (C sqc⁻¹ * w) ^ 2 := by
    have h1 : s ^ 2 = q ^ 3 * C cq := by rw [hcq, huq]
    have h2 : q ^ 3 * (C (cq : ℂ) * (p * ((p - q) * (p + q)))) = q ^ 3 * w ^ 2 := by
      linear_combination -hpoly - (p * (p - q) * (p + q)) * h1
    have h3 : C cq * (p * ((p - q) * (p + q))) = w ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 3 hq_ne) h2
    rw [mul_pow, ← map_pow, inv_pow, hsqc, ← h3, ← mul_assoc (C cq⁻¹), ← C_mul,
      inv_mul_cancel₀ hcq0, C_1, one_mul]
  have hcop1 : IsCoprime p ((p - q) * (p + q)) := by
    rcases hcop_pq with ⟨a, b, hab⟩
    exact IsCoprime.mul_right ⟨a + b, -b, by rw [← hab]; ring⟩ ⟨a - b, b, by rw [← hab]; ring⟩
  obtain ⟨u, r0, hpu, hr0⟩ := isSquare_of_mul_eq_sq hcop1 hprod_sq
  have hcop_uc : IsCoprime u c :=
    (IsCoprime.pow_iff (m := 2) (n := 2) (by omega) (by omega)).mp (by rwa [← hpu, ← hqc])
  have hquart : u ^ 4 - c ^ 4 = r0 ^ 2 := by rw [← hr0, hpu, hqc]; ring
  have hdeg0 : max u.natDegree c.natDegree = 0 := by
    by_contra hne
    exact no_poly_quartic_diff_sq _ u c r0 rfl (Nat.pos_of_ne_zero hne) hcop_uc hquart
  have hdu : u.natDegree = 0 := le_antisymm ((le_max_left _ _).trans hdeg0.le) (Nat.zero_le _)
  have hdc : c.natDegree = 0 := le_antisymm ((le_max_right _ _).trans hdeg0.le) (Nat.zero_le _)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdu] at hpu
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdc] at hqc
  have hc0 : c.coeff 0 ≠ 0 := fun h => hq_ne (by rw [hqc, h, map_zero, zero_pow (by omega)])
  refine ⟨u.coeff 0 ^ 2 / c.coeff 0 ^ 2, ?_⟩
  change Z = ι (C (u.coeff 0 ^ 2 / c.coeff 0 ^ 2))
  rw [hZ, div_eq_iff hιq, ← map_mul, hpu, hqc, ← map_pow, ← map_pow, ← C_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 hc0)]

/-! ### Section 2A. Laurent-polynomial ring `ℂ[y][t_1^{±1}, ..., t_n^{±1}]` and `T^n`-invariants -/

/-- The Laurent-polynomial ring `B_n = ℂ[y][ℤ^n]`. -/
noncomputable abbrev LaurentY (n : ℕ) : Type :=
  AddMonoidAlgebra (Polynomial ℂ) (Fin n → ℤ)

noncomputable abbrev toFS {n : ℕ} (P : LaurentY n) : (Fin n → ℤ) →₀ Polynomial ℂ := P.1

lemma toFS_inj {n : ℕ} {P Q : LaurentY n} (h : toFS P = toFS Q) : P = Q := by
  cases P; cases Q; exact congr_arg _ h

/-- The character `χ_m(τ) = ∏_i τ_i^{m_i} ∈ ℂ` of `T^n = (ℂˣ)^n`. -/
def laurentChar {n : ℕ} (m : Fin n → ℤ) (τ : Fin n → ℂˣ) : ℂ :=
  ((∏ i : Fin n, (τ i) ^ (m i) : ℂˣ) : ℂ)

lemma laurentChar_zero {n : ℕ} (τ : Fin n → ℂˣ) : laurentChar (0 : Fin n → ℤ) τ = 1 := by
  simp [laurentChar]

lemma laurentChar_add {n : ℕ} (m₁ m₂ : Fin n → ℤ) (τ : Fin n → ℂˣ) :
    laurentChar (m₁ + m₂) τ = laurentChar m₁ τ * laurentChar m₂ τ := by
  simp [laurentChar, zpow_add, Finset.prod_mul_distrib]

/-- Diagonal `T^n`-action on `B_n = ℂ[y][ℤ^n]` scaling `e^m` by `χ_m(τ)`. -/
noncomputable def tauAct {n : ℕ} (τ : Fin n → ℂˣ) : LaurentY n →+* LaurentY n :=
  AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom)
    { toFun := fun m => AddMonoidAlgebra.single (Multiplicative.toAdd m)
        (C (laurentChar (Multiplicative.toAdd m) τ))
      map_one' := by
        change AddMonoidAlgebra.single 0 (C (laurentChar 0 τ)) = 1
        rw [laurentChar_zero, map_one]; rfl
      map_mul' := fun m₁ m₂ => by
        rw [AddMonoidAlgebra.single_mul_single, toAdd_mul, laurentChar_add, C_mul] }
    (fun _ _ => mul_comm _ _)

lemma tauAct_single {n : ℕ} (τ : Fin n → ℂˣ) (m : Fin n → ℤ) (p : Polynomial ℂ) :
    tauAct τ (AddMonoidAlgebra.single m p) =
      AddMonoidAlgebra.single m (C (laurentChar m τ) * p) := by
  refine (AddMonoidAlgebra.liftNCRingHom_single _ _ _ m p).trans ?_
  change AddMonoidAlgebra.single 0 p * AddMonoidAlgebra.single m (C (laurentChar m τ)) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_comm]

lemma tauAct_apply {n : ℕ} (τ : Fin n → ℂˣ) (P : LaurentY n) (m : Fin n → ℤ) :
    toFS (tauAct τ P) m = C (laurentChar m τ) * (toFS P) m := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; change (0 : Polynomial ℂ) = C _ * 0; rw [mul_zero]
  | add f g hf hg =>
    rw [map_add]
    change toFS (tauAct τ f) m + toFS (tauAct τ g) m = C (laurentChar m τ) * (toFS f m + toFS g m)
    rw [hf, hg, mul_add]
  | single k p =>
    rw [tauAct_single]
    change Finsupp.single k (C (laurentChar k τ) * p) m = C (laurentChar m τ) * Finsupp.single k p m
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm]

/-- Linear independence of distinct characters `χ_m` of `(ℂˣ)^n` over `ℂ[y]`: if
`∑_{m ∈ S} C (χ_m(τ)) * f m = 0` for all `τ : Fin n → ℂˣ`, then `f m = 0` for all `m ∈ S`. -/
lemma laurentChar_linIndep {n : ℕ} :
    ∀ (S : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Polynomial ℂ),
      (∀ τ : Fin n → ℂˣ, ∑ m ∈ S, C (laurentChar m τ) * f m = 0) →
      ∀ m ∈ S, f m = 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _ _ hm; exact (Finset.notMem_empty _ hm).elim
  | @insert m0 S hm0 ih =>
    intro f hsum
    have hrest : ∀ m ∈ S, f m = 0 := by
      intro m hm
      have hne' : m ≠ m0 := fun h => hm0 (h ▸ hm)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne'
      let u2 : ℂˣ := Units.mk0 2 (two_ne_zero' ℂ)
      let τm : Fin n → ℂˣ := Function.update 1 i u2
      have hτm : laurentChar m τm ≠ laurentChar m0 τm := by
        have hval : ∀ k : Fin n → ℤ,
            laurentChar k τm = ((u2 ^ (k i) : ℂˣ) : ℂ) := fun k => by
          unfold laurentChar; congr 1
          rw [Finset.prod_eq_single i
            (fun j _ hj => by simp [τm, Function.update_of_ne hj])
            (fun h => (h (Finset.mem_univ i)).elim)]; simp [τm]
        rw [hval, hval]; intro heq
        have hu_eq : u2 ^ (m i - m0 i) = 1 := by rw [zpow_sub, mul_inv_eq_one]; exact Units.ext heq
        have hnorm : ((2 : ℝ) ^ (m i - m0 i)) = 1 := by
          simpa [u2, norm_zpow] using congr_arg (fun u : ℂˣ => ‖(u : ℂ)‖) hu_eq
        exact hi (sub_eq_zero.mp ((zpow_eq_one_iff_right₀ (by positivity) (by norm_num)).mp hnorm))
      have hsub' : ∀ τ : Fin n → ℂˣ,
          ∑ k ∈ S, C (laurentChar k τ) *
            (C (laurentChar k τm - laurentChar m0 τm) * f k) = 0 := fun τ => by
        have h1 := hsum (τ * τm)
        have h2 := congr_arg (C (laurentChar m0 τm) * ·) (hsum τ)
        rw [mul_zero] at h2; rw [Finset.sum_insert hm0] at h1 h2
        have hchar : ∀ k, laurentChar k (τ * τm) = laurentChar k τ * laurentChar k τm :=
          fun k => by simp [laurentChar, mul_zpow, Finset.prod_mul_distrib]
        simp_rw [hchar, C_mul] at h1; rw [mul_add, Finset.mul_sum] at h2
        have hdiff := sub_eq_zero.mpr (h1.trans h2.symm)
        rw [add_sub_add_comm,
          show C (laurentChar m0 τ) * C (laurentChar m0 τm) * f m0 -
            C (laurentChar m0 τm) * (C (laurentChar m0 τ) * f m0) = 0 by ring,
          zero_add, ← Finset.sum_sub_distrib] at hdiff
        rw [← hdiff]; refine Finset.sum_congr rfl fun k _ => by rw [map_sub]; ring
      exact (mul_eq_zero.mp (ih _ hsub' m hm)).resolve_left (C_ne_zero.mpr (sub_ne_zero.mpr hτm))
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hmS
    · have h1 := hsum 1
      rw [Finset.sum_insert hm0, Finset.sum_eq_zero fun k hk => by rw [hrest k hk, mul_zero],
        add_zero, show laurentChar m 1 = 1 by simp [laurentChar], map_one, one_mul] at h1
      exact h1
    · exact hrest m hmS

/-- Any `T^n`-invariant fraction `P / Q` in `Frac(ℂ[y][ℤ^n])` lies in `ℂ(y)`. -/
lemma mem_ratfunc_of_tauAct_inv {n : ℕ} {P Q : LaurentY n} (hQ : Q ≠ 0)
    (hinv : ∀ τ : Fin n → ℂˣ, tauAct τ P * Q = P * tauAct τ Q) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      P * AddMonoidAlgebra.single 0 q = AddMonoidAlgebra.single 0 p * Q := by
  classical
  obtain ⟨w0, hw0⟩ : ∃ w0 : Fin n → ℤ, (toFS Q) w0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hQ (toFS_inj (Finsupp.ext hall))
  refine ⟨(toFS P) w0, (toFS Q) w0, hw0, ?_⟩
  refine toFS_inj (Finsupp.ext fun v => ?_)
  have hmul_s0 : ∀ (A : LaurentY n) (r : Polynomial ℂ),
      toFS (A * AddMonoidAlgebra.single 0 r) v = (toFS A) v * r := fun A r => by
    induction A using AddMonoidAlgebra.induction_linear with
    | zero => simp [toFS]
    | add a b ha hb =>
      rw [add_mul]; change (a * _).coeff v + (b * _).coeff v = (a.coeff v + b.coeff v) * r
      rw [ha, hb, add_mul]
    | single k p =>
      rw [AddMonoidAlgebra.single_mul_single, add_zero]
      change Finsupp.single k (p * r) v = Finsupp.single k p v * r
      simp [Finsupp.single_apply]
  have hs0_mul : ∀ (A : LaurentY n) (r : Polynomial ℂ),
      toFS (AddMonoidAlgebra.single 0 r * A) v = r * (toFS A) v := fun A r => by
    induction A using AddMonoidAlgebra.induction_linear with
    | zero => simp [toFS]
    | add a b ha hb =>
      rw [mul_add]; change (_ * a).coeff v + (_ * b).coeff v = r * (a.coeff v + b.coeff v)
      rw [ha, hb, mul_add]
    | single k p =>
      rw [AddMonoidAlgebra.single_mul_single, zero_add]
      change Finsupp.single k (r * p) v = r * Finsupp.single k p v
      simp [Finsupp.single_apply]
  rw [hmul_s0 P ((toFS Q) w0), hs0_mul Q ((toFS P) w0)]
  let u := v + w0
  let S : Finset (Fin n → ℤ) := (toFS P).support ∪ (toFS Q).support ∪ {v}
  have hprod : ∀ (A B : LaurentY n) (hA : (toFS A).support ⊆ S),
      toFS (A * B) u = ∑ k ∈ S, (toFS A) k * (toFS B) (u - k) := fun A B hA => by
    rw [AddMonoidAlgebra.coeff_mul,
      Finsupp.sum_of_support_subset A.coeff hA _ (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.sum_of_support_subset B.coeff Finset.Subset.rfl _ (fun _ _ => by simp)]
    by_cases hbk : u - k ∈ (toFS B).support
    · rw [Finset.sum_eq_single (u - k)
        (fun w _ hw => if_neg (fun h : k + w = u => hw (eq_sub_of_add_eq' h)))
        (fun h => (h hbk).elim), if_pos (add_sub_cancel k u)]
    · rw [Finset.sum_eq_zero fun w hw =>
        if_neg (fun h : k + w = u => hbk ((eq_sub_of_add_eq' h) ▸ hw)),
        Finsupp.notMem_support_iff.mp hbk, mul_zero]
  have hsum : ∀ τ : Fin n → ℂˣ,
      ∑ k ∈ S, C (laurentChar k τ) *
        ((toFS P) k * (toFS Q) (u - k) - (toFS P) (u - k) * (toFS Q) k) = 0 :=
    fun τ => by
      have hcoeff := congr_arg (fun R : LaurentY n => (toFS R) u) (hinv τ)
      have hL := hprod (tauAct τ P) Q fun k hk => by
        rw [Finsupp.mem_support_iff, tauAct_apply] at hk
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hk)))
      have hR : toFS (P * tauAct τ Q) u = ∑ k ∈ S, toFS (tauAct τ Q) k * (toFS P) (u - k) := by
        rw [mul_comm P (tauAct τ Q)]
        exact hprod (tauAct τ Q) P fun k hk => by
          rw [Finsupp.mem_support_iff, tauAct_apply] at hk
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hk)))
      rw [hL, hR] at hcoeff
      rw [← sub_eq_zero.mpr hcoeff, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by
        rw [tauAct_apply, tauAct_apply]; ring
  have hv := laurentChar_linIndep S _ hsum v (by simp [S])
  rw [show u - v = w0 from add_sub_cancel_left v w0] at hv
  exact sub_eq_zero.mp hv

/-! ### Section 2B. Generic torus parametrization of `𝔐_{α, λ}` for `d = 1` -/

section HypertoricObstruction

open AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_456295
open scoped DirectSum

/-- For `D : HypertoricData 1`, every weight `D.a i 0` is nonzero and `D.n ≥ 1`. -/
lemma hypertoric1_a_ne_zero (D : HypertoricData 1) (i : Fin D.n) : (D.a i 0 : ℂ) ≠ 0 := by
  have hne : D.a i 0 ≠ 0 := fun h0 =>
    D.a_ne_zero i (funext fun j => by rw [Subsingleton.elim j 0]; exact h0)
  exact Int.cast_ne_zero.mpr hne

lemma hypertoric1_nonempty (D : HypertoricData 1) : Nonempty (Fin D.n) := by
  obtain ⟨v, hv⟩ := D.weight_surj (fun _ => 1)
  have h1 := congr_fun hv 0
  change (∑ i : Fin D.n, v i * (D.a i 0 : ℂ)) = 1 at h1
  by_contra hne
  have : IsEmpty (Fin D.n) := not_nonempty_iff.mp hne
  simp at h1

/-- Extend `D.lam : ker(weightLinearMap D.a) →ₗ[ℂ] ℂ` to a vector `lam0 : Fin D.n → ℂ`. -/
lemma exists_lam_lift (D : HypertoricData 1) :
    ∃ lam0 : Fin D.n → ℂ, ∀ ξ : LinearMap.ker (weightLinearMap D.a),
      ∑ i : Fin D.n, ξ.1 i * lam0 i = D.lam ξ := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.ker (weightLinearMap D.a))
  let Lf : (Fin D.n → ℂ) →ₗ[ℂ] ℂ :=
    D.lam.comp (Submodule.projectionOnto (LinearMap.ker (weightLinearMap D.a)) Q hQ)
  refine ⟨fun i => Lf (Pi.single i 1), fun ξ => ?_⟩
  have hsum : ∑ i : Fin D.n, ξ.1 i • (Pi.single i (1 : ℂ) : Fin D.n → ℂ) = ξ.1 := by
    ext j; simp [Pi.single_apply]
  calc ∑ i : Fin D.n, ξ.1 i * Lf (Pi.single i 1)
      = Lf (∑ i : Fin D.n, ξ.1 i • Pi.single i 1) := by simp [map_sum, map_smul]
    _ = D.lam ξ := by
        rw [hsum]
        exact congr_arg D.lam (Submodule.projectionOnto_apply_left hQ ξ)

/-- The generic torus parametrization `Ψ : ℂ[z, w] →ₐ[ℂ] ℂ[y][ℤ^n]` sending `z_i ↦ e_i` and
`w_i ↦ e_i⁻¹ (lam0 i + a_i y)`. -/
noncomputable def psiPoly (D : HypertoricData 1) (lam0 : Fin D.n → ℂ) :
    MvPolynomial (Fin D.n ⊕ Fin D.n) ℂ →ₐ[ℂ] LaurentY D.n :=
  MvPolynomial.aeval (Sum.elim
    (fun i => AddMonoidAlgebra.single (Pi.single i 1) 1)
    (fun i => AddMonoidAlgebra.single (-Pi.single i 1)
      (C (lam0 i) + C (D.a i 0 : ℂ) * Polynomial.X)))

/-- Induced `ℂ`-algebra homomorphism `Ψ : Fun(μ⁻¹(λ)) →+* ℂ[y][ℤ^n]`. -/
noncomputable def psiHom (D : HypertoricData 1) (lam0 : Fin D.n → ℂ)
    (hlam : ∀ ξ : LinearMap.ker (weightLinearMap D.a), ∑ i, ξ.1 i * lam0 i = D.lam ξ) :
    MomentFiberRing D →+* LaurentY D.n :=
  Ideal.Quotient.lift (momentIdeal D) (psiPoly D lam0).toRingHom fun p hp => by
    have hle : momentIdeal D ≤ RingHom.ker (psiPoly D lam0).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨ξ, rfl⟩
      have hξ0 : ∑ i : Fin D.n, ξ.1 i * (D.a i 0 : ℂ) = 0 := congr_fun ξ.2 0
      change psiPoly D lam0 _ = 0
      rw [map_sub, map_sum]
      have hterm : ∀ i : Fin D.n,
          psiPoly D lam0
            (MvPolynomial.C (ξ.1 i) * MvPolynomial.X (Sum.inl i) *
              MvPolynomial.X (Sum.inr i)) =
          AddMonoidAlgebra.single 0
            (C (ξ.1 i * lam0 i) + C (ξ.1 i * (D.a i 0 : ℂ)) * Polynomial.X) := fun i => by
        rw [map_mul, map_mul]
        have h1 : psiPoly D lam0 (MvPolynomial.C (ξ.1 i)) =
            AddMonoidAlgebra.single (0 : Fin D.n → ℤ) (C (ξ.1 i)) := MvPolynomial.aeval_C _ _
        have h2 : psiPoly D lam0 (MvPolynomial.X (Sum.inl i)) =
            AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : Polynomial ℂ) :=
          MvPolynomial.aeval_X _ _
        have h3 : psiPoly D lam0 (MvPolynomial.X (Sum.inr i)) =
            AddMonoidAlgebra.single (-Pi.single i (1 : ℤ))
              (C (lam0 i) + C (D.a i 0 : ℂ) * Polynomial.X) := MvPolynomial.aeval_X _ _
        rw [h1, h2, h3]
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          zero_add, add_neg_cancel, mul_one, C_mul, C_mul]
        exact congr_arg (AddMonoidAlgebra.single 0) (by ring)
      simp_rw [hterm]
      have hC : psiPoly D lam0 (MvPolynomial.C (D.lam ξ)) =
          AddMonoidAlgebra.single 0 (C (D.lam ξ)) := MvPolynomial.aeval_C _ (D.lam ξ)
      rw [hC, show (∑ x : Fin D.n, AddMonoidAlgebra.single (0 : Fin D.n → ℤ)
    (C (ξ.1 x * lam0 x) + C (ξ.1 x * (D.a x 0 : ℂ)) * Polynomial.X)) =
    AddMonoidAlgebra.single 0 (∑ x : Fin D.n,
      (C (ξ.1 x * lam0 x) + C (ξ.1 x * (D.a x 0 : ℂ)) * Polynomial.X)) from
    (map_sum (AddMonoidAlgebra.singleAddHom 0) _ _).symm, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← map_sum, ← map_sum, hlam ξ, hξ0, map_zero, zero_mul, add_zero, sub_self]
    exact hle hp

/-- `Ψ` is `T^n`-equivariant: `Ψ (ν(τ)^* f) = tauAct τ (Ψ f)`. -/
lemma psiHom_nu (D : HypertoricData 1) (lam0 : Fin D.n → ℂ)
    (hlam : ∀ ξ : LinearMap.ker (weightLinearMap D.a), ∑ i, ξ.1 i * lam0 i = D.lam ξ)
    (τ : Fin D.n → ℂˣ) (f : MomentFiberRing D) :
    psiHom D lam0 hlam (nuFiberRingHom D τ f) = tauAct τ (psiHom D lam0 hlam f) := by
  refine Submodule.Quotient.induction_on _ f fun p => ?_
  have hhom : (psiPoly D lam0).toRingHom.comp (nuPolyAlgHom τ).toRingHom =
      (tauAct τ).comp (psiPoly D lam0).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun s => ?_)
    · change psiPoly D lam0 (nuPolyAlgHom τ (MvPolynomial.C c)) =
        tauAct τ (psiPoly D lam0 (MvPolynomial.C c))
      have hc : psiPoly D lam0 (MvPolynomial.C c) = AddMonoidAlgebra.single 0 (C c) :=
        MvPolynomial.aeval_C _ c
      rw [show nuPolyAlgHom τ (MvPolynomial.C c) = MvPolynomial.C c from
        MvPolynomial.aeval_C _ c, hc, tauAct_single, laurentChar_zero, map_one, one_mul]
    · cases s with
      | inl i =>
        change psiPoly D lam0 (nuPolyAlgHom τ (MvPolynomial.X (Sum.inl i))) =
          tauAct τ (psiPoly D lam0 (MvPolynomial.X (Sum.inl i)))
        have hch : laurentChar (Pi.single i (1 : ℤ)) τ = (τ i : ℂ) := by
          unfold laurentChar; congr 1
          rw [Finset.prod_eq_single i
            (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
            (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same, zpow_one]
        simp only [nuPolyAlgHom, psiPoly, MvPolynomial.aeval_X, Sum.elim_inl, map_mul,
          MvPolynomial.aeval_C, tauAct_single, hch]
        change AddMonoidAlgebra.single 0 (C (τ i : ℂ)) *
          AddMonoidAlgebra.single (Pi.single i 1) 1 = _
        rw [AddMonoidAlgebra.single_mul_single, zero_add]
      | inr i =>
        change psiPoly D lam0 (nuPolyAlgHom τ (MvPolynomial.X (Sum.inr i))) =
          tauAct τ (psiPoly D lam0 (MvPolynomial.X (Sum.inr i)))
        have hch : laurentChar (-Pi.single i (1 : ℤ)) τ = ((τ i)⁻¹ : ℂˣ) := by
          unfold laurentChar; congr 1
          rw [Finset.prod_eq_single i
            (fun j _ hj => by rw [Pi.neg_apply, Pi.single_eq_of_ne hj, neg_zero, zpow_zero])
            (fun h => (h (Finset.mem_univ i)).elim), Pi.neg_apply, Pi.single_eq_same, zpow_neg_one]
        simp only [nuPolyAlgHom, psiPoly, MvPolynomial.aeval_X, Sum.elim_inr, map_mul,
          MvPolynomial.aeval_C, tauAct_single, hch]
        change AddMonoidAlgebra.single 0 (C (((τ i)⁻¹ : ℂˣ) : ℂ)) *
          AddMonoidAlgebra.single (-Pi.single i 1) _ = _
        rw [AddMonoidAlgebra.single_mul_single, zero_add]
  exact RingHom.congr_fun hhom p

lemma psiHom_algebraMap (D : HypertoricData 1) (lam0 : Fin D.n → ℂ)
    (hlam : ∀ ξ : LinearMap.ker (weightLinearMap D.a), ∑ i, ξ.1 i * lam0 i = D.lam ξ) (c : ℂ) :
    psiHom D lam0 hlam (algebraMap ℂ (MomentFiberRing D) c) = AddMonoidAlgebra.single 0 (C c) :=
  MvPolynomial.aeval_C _ c

/-- Evaluation of `ℂ[y][ℤ^n]` at `(τ, y0) ∈ (ℂˣ)^n × ℂ`. -/
noncomputable def evalLaurentY {n : ℕ} (τ : Fin n → ℂˣ) (y0 : ℂ) : LaurentY n →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Polynomial.evalRingHom y0)
    { toFun := fun m => laurentChar (Multiplicative.toAdd m) τ
      map_one' := laurentChar_zero τ
      map_mul' := fun _ _ => laurentChar_add _ _ τ }
    (fun _ _ => Commute.all _ _)

/-- Kernel of `psiHom` is the nilradical of `Fun(μ⁻¹(λ))`: every point of `μ⁻¹(λ)` is the `η = 0`
limit of a polynomial curve `(z(η), w(η))` lying in the image of the torus parametrization for all
`η ≠ 0`, so Hilbert's Nullstellensatz forces `IsNilpotent f` whenever `Ψ(f) = 0`. -/
lemma isNilpotent_of_psiHom_eq_zero (D : HypertoricData 1) (lam0 : Fin D.n → ℂ)
    (hlam : ∀ ξ : LinearMap.ker (weightLinearMap D.a), ∑ i, ξ.1 i * lam0 i = D.lam ξ)
    {f : MomentFiberRing D} (hf : psiHom D lam0 hlam f = 0) : IsNilpotent f := by
  classical
  refine Submodule.Quotient.induction_on _ f (fun P hP => ?_) hf
  have hrad : P ∈ (momentIdeal D).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    change ∀ x ∈ MvPolynomial.zeroLocus ℂ (momentIdeal D), MvPolynomial.eval x P = 0
    intro x hx
    have ⟨i0⟩ := hypertoric1_nonempty D
    have ha : ∀ i : Fin D.n, (D.a i 0 : ℂ) ≠ 0 := hypertoric1_a_ne_zero D
    let z0 (i : Fin D.n) : ℂ := x (Sum.inl i)
    let w0 (i : Fin D.n) : ℂ := x (Sum.inr i)
    let y0 : ℂ := (z0 i0 * w0 i0 - lam0 i0) / (D.a i0 0 : ℂ)
    have hzw : ∀ i : Fin D.n, z0 i * w0 i = lam0 i + (D.a i 0 : ℂ) * y0 := fun i => by
      by_cases hi : i = i0
      · subst hi; rw [mul_div_cancel₀ _ (ha i)]; ring
      · let ξv : Fin D.n → ℂ :=
          (D.a i0 0 : ℂ) • Pi.single i 1 - (D.a i 0 : ℂ) • Pi.single i0 1
        have hξ : ξv ∈ LinearMap.ker (weightLinearMap D.a) := by
          ext j; rw [Subsingleton.elim j 0]
          change (∑ k : Fin D.n, ξv k * (D.a k 0 : ℂ)) = 0
          simp [ξv, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]; ring
        have hmem : (∑ k : Fin D.n,
            MvPolynomial.C (ξv k) * MvPolynomial.X (Sum.inl k) *
              MvPolynomial.X (Sum.inr k)) - MvPolynomial.C (D.lam ⟨ξv, hξ⟩) ∈ momentIdeal D :=
          Ideal.subset_span ⟨⟨ξv, hξ⟩, rfl⟩
        have hev : MvPolynomial.eval x _ = 0 := (MvPolynomial.mem_zeroLocus_iff.mp hx) _ hmem
        rw [map_sub, map_sum, MvPolynomial.eval_C, ← hlam ⟨ξv, hξ⟩] at hev
        have hdiff : ∑ k : Fin D.n, ξv k * (z0 k * w0 k - lam0 k) = 0 := by
          simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hev
          calc ∑ k : Fin D.n, ξv k * (z0 k * w0 k - lam0 k)
              = (∑ k, ξv k * z0 k * w0 k) - (∑ k, ξv k * lam0 k) := by
                  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := hev
        have hsimp : ∑ k : Fin D.n, ξv k * (z0 k * w0 k - lam0 k) =
            (D.a i0 0 : ℂ) * (z0 i * w0 i - lam0 i) -
              (D.a i 0 : ℂ) * (z0 i0 * w0 i0 - lam0 i0) := by
          simp [ξv, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
        rw [hsimp] at hdiff
        have h1 : z0 i * w0 i - lam0 i = (D.a i 0 : ℂ) * y0 :=
          mul_left_cancel₀ (ha i0) (by
            have h2 : (D.a i0 0 : ℂ) * ((D.a i 0 : ℂ) * y0) =
                (D.a i 0 : ℂ) * (z0 i0 * w0 i0 - lam0 i0) := by
              calc (D.a i0 0 : ℂ) * ((D.a i 0 : ℂ) * y0)
                  = (D.a i 0 : ℂ) * ((D.a i0 0 : ℂ) *
                      ((z0 i0 * w0 i0 - lam0 i0) / (D.a i0 0 : ℂ))) := by dsimp only [y0]; ring
                _ = (D.a i 0 : ℂ) * (z0 i0 * w0 i0 - lam0 i0) := by
                    rw [mul_div_cancel₀ _ (ha i0)]
            calc (D.a i0 0 : ℂ) * (z0 i * w0 i - lam0 i)
                = (D.a i 0 : ℂ) * (z0 i0 * w0 i0 - lam0 i0) := sub_eq_zero.mp hdiff
              _ = (D.a i0 0 : ℂ) * ((D.a i 0 : ℂ) * y0) := h2.symm)
        exact eq_add_of_sub_eq' h1
    -- Polynomial curve `(zPoly i, wPoly i)` in `ℂ[η]` converging to `(z0 i, w0 i)` at `η = 0`.
    let zPoly (i : Fin D.n) : Polynomial ℂ :=
      if z0 i ≠ 0 then C (z0 i)
      else if w0 i ≠ 0 then C ((w0 i)⁻¹ * (D.a i 0 : ℂ)) * Polynomial.X ^ 2
      else Polynomial.X
    let wPoly (i : Fin D.n) : Polynomial ℂ :=
      if z0 i ≠ 0 then C (w0 i) + C ((z0 i)⁻¹ * (D.a i 0 : ℂ)) * Polynomial.X ^ 2
      else if w0 i ≠ 0 then C (w0 i)
      else C (D.a i 0 : ℂ) * Polynomial.X
    let curve : Polynomial ℂ := MvPolynomial.aeval (Sum.elim zPoly wPoly) P
    have hcurve0 : curve.eval 0 = MvPolynomial.eval x P := by
      change (Polynomial.evalRingHom 0).comp
        (MvPolynomial.aeval (Sum.elim zPoly wPoly)).toRingHom P =
        MvPolynomial.eval x P
      refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun c => by simp) (fun s => ?_)) P
      cases s with
      | inl i =>
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          MvPolynomial.eval_X, Sum.elim_inl, coe_evalRingHom]
        change (zPoly i).eval 0 = z0 i
        by_cases hz : z0 i = 0
        · by_cases hw : w0 i = 0 <;> simp [zPoly, hz, hw]
        · simp [zPoly, hz]
      | inr i =>
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          MvPolynomial.eval_X, Sum.elim_inr, coe_evalRingHom]
        change (wPoly i).eval 0 = w0 i
        by_cases hz : z0 i = 0
        · by_cases hw : w0 i = 0 <;> simp [wPoly, hz, hw]
        · simp [wPoly, hz]
    have hcurve_nz : ∀ η : ℂ, η ≠ 0 → curve.eval η = 0 := fun η hη => by
      let τη (i : Fin D.n) : ℂˣ :=
        if hz : z0 i ≠ 0 then Units.mk0 (z0 i) hz
        else if hw : w0 i ≠ 0 then
          Units.mk0 ((w0 i)⁻¹ * (D.a i 0 : ℂ) * η ^ 2)
            (mul_ne_zero (mul_ne_zero (inv_ne_zero hw) (ha i)) (pow_ne_zero 2 hη))
        else Units.mk0 η hη
      have hcomp : (Polynomial.evalRingHom η).comp
          (MvPolynomial.aeval (Sum.elim zPoly wPoly)).toRingHom =
          (evalLaurentY τη (y0 + η ^ 2)).comp (psiPoly D lam0).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun c => ?_) (fun s => ?_)
        · rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_C, coe_evalRingHom,
            show psiPoly D lam0 (MvPolynomial.C c) = AddMonoidAlgebra.single 0 (C c) from
              MvPolynomial.aeval_C _ c]
          change (C c).eval η =
            AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single 0 (C c))
          rw [AddMonoidAlgebra.liftNCRingHom_single]; simp [laurentChar_zero]
        · cases s with
          | inl i =>
            rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Sum.elim_inl,
              coe_evalRingHom,
              show psiPoly D lam0 (MvPolynomial.X (Sum.inl i)) =
                AddMonoidAlgebra.single (Pi.single i 1) 1 from MvPolynomial.aeval_X _ _]
            have hch : laurentChar (Pi.single i (1 : ℤ)) τη = (τη i : ℂ) := by
              unfold laurentChar; congr 1
              rw [Finset.prod_eq_single i
                (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
                (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same, zpow_one]
            change (zPoly i).eval η =
              AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (Pi.single i 1) 1)
            rw [AddMonoidAlgebra.liftNCRingHom_single]
            change (zPoly i).eval η =
              (1 : Polynomial ℂ).eval (y0 + η ^ 2) * laurentChar (Pi.single i 1) τη
            rw [eval_one, one_mul, hch]
            by_cases hz : z0 i = 0
            · by_cases hw : w0 i = 0 <;> simp [zPoly, τη, hz, hw]
            · simp [zPoly, τη, hz]
          | inr i =>
            have hch : laurentChar (-Pi.single i (1 : ℤ)) τη = (((τη i)⁻¹ : ℂˣ) : ℂ) := by
              unfold laurentChar; congr 1
              rw [Finset.prod_eq_single i
                (fun j _ hj => by rw [Pi.neg_apply, Pi.single_eq_of_ne hj, neg_zero, zpow_zero])
                (fun h => (h (Finset.mem_univ i)).elim), Pi.neg_apply, Pi.single_eq_same,
                zpow_neg_one]
            rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Sum.elim_inr,
              coe_evalRingHom,
              show psiPoly D lam0 (MvPolynomial.X (Sum.inr i)) =
                AddMonoidAlgebra.single (-Pi.single i 1)
                  (C (lam0 i) + C (D.a i 0 : ℂ) * Polynomial.X) from MvPolynomial.aeval_X _ _]
            change (wPoly i).eval η = AddMonoidAlgebra.liftNCRingHom _ _ _
              (AddMonoidAlgebra.single (-Pi.single i 1)
                (C (lam0 i) + C (D.a i 0 : ℂ) * Polynomial.X))
            rw [AddMonoidAlgebra.liftNCRingHom_single]
            change (wPoly i).eval η =
              (C (lam0 i) + C (D.a i 0 : ℂ) * Polynomial.X).eval (y0 + η ^ 2) *
                laurentChar (-Pi.single i 1) τη
            rw [hch, eval_add, eval_mul, eval_C, eval_C, eval_X]
            by_cases hz : z0 i ≠ 0
            · simp only [wPoly, τη, dif_pos hz, if_pos hz, eval_add, eval_mul, eval_pow, eval_C,
                eval_X, Units.val_inv_eq_inv_val, Units.val_mk0]
              have h0 := hzw i
              calc w0 i + (z0 i)⁻¹ * (D.a i 0 : ℂ) * η ^ 2
                  = (w0 i * (z0 i * (z0 i)⁻¹)) + (D.a i 0 : ℂ) * η ^ 2 * (z0 i)⁻¹ := by
                      rw [mul_inv_cancel₀ hz, mul_one]; ring
                _ = (z0 i * w0 i + (D.a i 0 : ℂ) * η ^ 2) * (z0 i)⁻¹ := by ring
                _ = (lam0 i + (D.a i 0 : ℂ) * (y0 + η ^ 2)) * (z0 i)⁻¹ := by rw [h0]; ring
            · have hz0 : z0 i = 0 := not_not.mp hz
              have hly : lam0 i + (D.a i 0 : ℂ) * (y0 + η ^ 2) = (D.a i 0 : ℂ) * η ^ 2 := by
                have h0 := hzw i; rw [hz0, zero_mul] at h0; linear_combination -h0
              rw [hly]
              by_cases hw : w0 i ≠ 0
              · simp only [wPoly, τη, dif_neg hz, dif_pos hw, if_neg hz, if_pos hw, eval_C,
                  Units.val_inv_eq_inv_val, Units.val_mk0]
                have hnz : (D.a i 0 : ℂ) * η ^ 2 ≠ 0 := mul_ne_zero (ha i) (pow_ne_zero 2 hη)
                rw [show (w0 i)⁻¹ * (D.a i 0 : ℂ) * η ^ 2 = (w0 i)⁻¹ * ((D.a i 0 : ℂ) * η ^ 2)
                  by ring, mul_inv, inv_inv, mul_comm (w0 i), ← mul_assoc, mul_inv_cancel₀ hnz,
                  one_mul]
              · simp only [wPoly, τη, dif_neg hz, dif_neg hw, if_neg hz, if_neg hw, eval_mul,
                  eval_C, eval_X, Units.val_inv_eq_inv_val, Units.val_mk0]
                rw [sq, mul_assoc (D.a i 0 : ℂ), mul_assoc η η η⁻¹, mul_inv_cancel₀ hη, mul_one]
      exact (RingHom.congr_fun hcomp P).trans (by
        have hP' : psiHom D lam0 hlam (Ideal.Quotient.mk (momentIdeal D) P) = 0 := hP
        change evalLaurentY τη (y0 + η ^ 2) (psiHom D lam0 hlam (Ideal.Quotient.mk _ P)) = 0
        rw [hP', map_zero])
    have hcurve_eq : curve = 0 := by
      by_contra hne
      have hfin : ((Set.univ : Set ℂ) \ {0}).Finite :=
        (curve.roots.toFinset.finite_toSet).subset fun η hη =>
          Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hcurve_nz η hη.2))
      exact Set.infinite_univ (by
        have : (Set.univ : Set ℂ) = (Set.univ \ {0}) ∪ {0} := by ext z; simp
        rw [this]; exact hfin.union (Set.finite_singleton 0))
    rw [← hcurve0, hcurve_eq, eval_zero]
  obtain ⟨k, hk⟩ := hrad
  exact ⟨k, by
    change (Ideal.Quotient.mk (momentIdeal D) P) ^ k = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hk]⟩

/-- The `T^n`-fixed generic homogeneous prime ideal `ker(map (psiHom D lam0 hlam))` of
`hypertoricSubring D`. -/
noncomputable def pGenIdeal (D : HypertoricData 1) (lam0 : Fin D.n → ℂ)
    (hlam : ∀ ξ : LinearMap.ker (weightLinearMap D.a), ∑ i, ξ.1 i * lam0 i = D.lam ξ) :
    HomogeneousIdeal (hypertoricPiece D) :=
  let mapΨ : hypertoricSubring D →+* Polynomial (LaurentY D.n) :=
    (Polynomial.mapRingHom (psiHom D lam0 hlam)).comp (hypertoricSubring D).subtype
  { RingHom.ker mapΨ with
    is_homogeneous' := fun m P hP => by
      have hdec : (DirectSum.decompose (hypertoricPiece D) P m : hypertoricSubring D).1 =
          Polynomial.monomial m (P.1.coeff m) := by
        have happ : DirectSum.decompose (hypertoricPiece D) P m =
            ∑ k ∈ P.1.support,
              (DirectSum.of (fun j => hypertoricPiece D j) k (hypertoricTerm D P k)) m :=
          DFinsupp.finsetSum_apply P.1.support
            (fun k => DirectSum.of (fun j => hypertoricPiece D j) k (hypertoricTerm D P k)) m
        rw [happ]
        by_cases hm : m ∈ P.1.support
        · rw [Finset.sum_eq_single m
            (fun k _ hk =>
              DirectSum.of_eq_of_ne (β := fun j => hypertoricPiece D j) k m _ hk.symm)
            (fun h => (h hm).elim),
            DirectSum.of_eq_same (β := fun j => hypertoricPiece D j) m]
          rfl
        · rw [Finset.sum_eq_zero fun k hk =>
            DirectSum.of_eq_of_ne (β := fun j => hypertoricPiece D j) k m _
              (fun h => hm (h ▸ hk)),
            Polynomial.notMem_support_iff.mp hm, Polynomial.monomial_zero_right]; rfl
      change Polynomial.map (psiHom D lam0 hlam)
        (DirectSum.decompose (hypertoricPiece D) P m : hypertoricSubring D).1 = 0
      have hmc : psiHom D lam0 hlam (P.1.coeff m) = 0 := by
        simpa [mapΨ, Polynomial.coeff_map] using congr_arg (fun r => Polynomial.coeff r m) hP
      rw [hdec, Polynomial.map_monomial, hmc, Polynomial.monomial_zero_right] }

instance pGenIdeal_isPrime (D : HypertoricData 1) (lam0 : Fin D.n → ℂ)
    (hlam : ∀ ξ : LinearMap.ker (weightLinearMap D.a), ∑ i, ξ.1 i * lam0 i = D.lam ξ) :
    (pGenIdeal D lam0 hlam).toIdeal.IsPrime :=
  RingHom.ker_isPrime
    ((Polynomial.mapRingHom (psiHom D lam0 hlam)).comp (hypertoricSubring D).subtype)

/-- Evaluation of the homogeneous localization at `pGenIdeal D lam0 hlam` into
`FractionRing (LaurentY D.n)`. -/
noncomputable def hypertoricEvalDeg (D : HypertoricData 1) (lam0 : Fin D.n → ℂ)
    (hlam : ∀ ξ : LinearMap.ker (weightLinearMap D.a), ∑ i, ξ.1 i * lam0 i = D.lam ξ) :
    HomogeneousLocalization.AtPrime (hypertoricPiece D) (pGenIdeal D lam0 hlam).toIdeal →+*
      FractionRing (LaurentY D.n) :=
  let Ψ := psiHom D lam0 hlam
  let mapΨ : hypertoricSubring D →+* Polynomial (LaurentY D.n) :=
    (Polynomial.mapRingHom Ψ).comp (hypertoricSubring D).subtype
  let L := LaurentY D.n
  let F := FractionRing L
  have hden_ne : ∀ (nd : HomogeneousLocalization.NumDenSameDeg (hypertoricPiece D)
      (pGenIdeal D lam0 hlam).toIdeal.primeCompl),
      algebraMap L F (Ψ (nd.den.1.1.coeff nd.deg)) ≠ 0 := fun nd h =>
    nd.den_mem (by
      change Polynomial.map Ψ nd.den.1.1 = 0
      rw [nd.den.2, Polynomial.map_monomial,
        IsFractionRing.injective L F (h.trans (map_zero (algebraMap L F)).symm),
        Polynomial.monomial_zero_right])
  have hmul_c : ∀ (i j : ℕ) (u : hypertoricPiece D i) (v : hypertoricPiece D j),
      (u.1 * v.1).1.coeff (i + j) = u.1.1.coeff i * v.1.1.coeff j := fun i j u v => by
    change (u.1.1 * v.1.1).coeff (i + j) = _
    conv_lhs => rw [u.2, v.2]
    rw [Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial_same]
  { toFun := fun z => Quotient.liftOn' z
      (fun nd => algebraMap L F (Ψ (nd.num.1.1.coeff nd.deg)) /
        algebraMap L F (Ψ (nd.den.1.1.coeff nd.deg)))
      (fun a b hab => by
        have hval : (HomogeneousLocalization.mk a).val = (HomogeneousLocalization.mk b).val :=
          congr_arg HomogeneousLocalization.val
            (show HomogeneousLocalization.mk a = HomogeneousLocalization.mk b from
              Quotient.sound' hab)
        rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
        obtain ⟨⟨c, hc⟩, hceq⟩ := hval
        have hc_ne : mapΨ c ≠ 0 := hc
        have hceq' : c * (b.den.1 * a.num.1) = c * (a.den.1 * b.num.1) := hceq
        have hpoly := congr_arg mapΨ hceq'
        simp only [map_mul] at hpoly
        have hcancel : mapΨ a.num.1 * mapΨ b.den.1 = mapΨ b.num.1 * mapΨ a.den.1 :=
          mul_left_cancel₀ hc_ne (by
            rw [mul_comm (mapΨ a.num.1), hpoly, mul_comm (mapΨ a.den.1)])
        have hcoeff := congr_arg (fun r => Polynomial.coeff r (a.deg + b.deg)) hcancel
        have hmon : ∀ (i j : ℕ) (x : hypertoricPiece D i) (y : hypertoricPiece D j),
            (mapΨ x.1 * mapΨ y.1).coeff (i + j) = Ψ (x.1.1.coeff i) * Ψ (y.1.1.coeff j) :=
          fun i j x y => by
            change (Polynomial.map Ψ x.1.1 * Polynomial.map Ψ y.1.1).coeff (i + j) = _
            conv_lhs => rw [x.2, y.2]
            rw [Polynomial.map_monomial, Polynomial.map_monomial,
              Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial_same]
        rw [hmon a.deg b.deg a.num b.den, add_comm a.deg b.deg,
          hmon b.deg a.deg b.num a.den] at hcoeff
        rw [div_eq_div_iff (hden_ne a) (hden_ne b), ← (algebraMap L F).map_mul,
          ← (algebraMap L F).map_mul, hcoeff])
    map_zero' := by
      change algebraMap L F (Ψ ((0 : hypertoricSubring D).1.coeff 0)) /
        algebraMap L F (Ψ ((1 : hypertoricSubring D).1.coeff 0)) = 0
      have h0 : (0 : hypertoricSubring D).1.coeff 0 = 0 := Polynomial.coeff_zero 0
      rw [h0, map_zero, map_zero, zero_div]
    map_one' := by
      change algebraMap L F (Ψ ((1 : hypertoricSubring D).1.coeff 0)) /
        algebraMap L F (Ψ ((1 : hypertoricSubring D).1.coeff 0)) = 1
      have h1 : Ψ ((1 : hypertoricSubring D).1.coeff 0) = 1 := by
        change Ψ ((1 : Polynomial (MomentFiberRing D)).coeff 0) = 1; simp
      rw [h1, map_one, div_one]
    map_add' := fun x y => by
      refine Quotient.inductionOn₂' x y fun a b => ?_
      change algebraMap L F (Ψ ((a.den.1 * b.num.1 + b.den.1 * a.num.1).1.coeff (a.deg + b.deg))) /
          algebraMap L F (Ψ ((a.den.1 * b.den.1).1.coeff (a.deg + b.deg))) =
        algebraMap L F (Ψ (a.num.1.1.coeff a.deg)) / algebraMap L F (Ψ (a.den.1.1.coeff a.deg)) +
          algebraMap L F (Ψ (b.num.1.1.coeff b.deg)) / algebraMap L F (Ψ (b.den.1.1.coeff b.deg))
      have hadd_c : (a.den.1 * b.num.1 + b.den.1 * a.num.1).1.coeff (a.deg + b.deg) =
          a.den.1.1.coeff a.deg * b.num.1.1.coeff b.deg +
            b.den.1.1.coeff b.deg * a.num.1.1.coeff a.deg := by
        change (a.den.1 * b.num.1).1.coeff (a.deg + b.deg) +
          (b.den.1 * a.num.1).1.coeff (a.deg + b.deg) = _
        rw [hmul_c a.deg b.deg a.den b.num, add_comm a.deg b.deg,
          hmul_c b.deg a.deg b.den a.num]
      rw [hadd_c, hmul_c a.deg b.deg a.den b.den, div_add_div _ _ (hden_ne a) (hden_ne b)]
      simp only [map_add, map_mul]; ring
    map_mul' := fun x y => by
      refine Quotient.inductionOn₂' x y fun a b => ?_
      change algebraMap L F (Ψ ((a.num.1 * b.num.1).1.coeff (a.deg + b.deg))) /
          algebraMap L F (Ψ ((a.den.1 * b.den.1).1.coeff (a.deg + b.deg))) =
        (algebraMap L F (Ψ (a.num.1.1.coeff a.deg)) / algebraMap L F (Ψ (a.den.1.1.coeff a.deg))) *
          (algebraMap L F (Ψ (b.num.1.1.coeff b.deg)) / algebraMap L F (Ψ (b.den.1.1.coeff b.deg)))
      rw [hmul_c a.deg b.deg a.num b.num, hmul_c a.deg b.deg a.den b.den,
        map_mul, map_mul, map_mul, map_mul, div_mul_div_comm] }

lemma hypertoricEvalDeg_mk (D : HypertoricData 1) (lam0 : Fin D.n → ℂ)
    (hlam : ∀ ξ : LinearMap.ker (weightLinearMap D.a), ∑ i, ξ.1 i * lam0 i = D.lam ξ)
    (nd : HomogeneousLocalization.NumDenSameDeg (hypertoricPiece D)
      (pGenIdeal D lam0 hlam).toIdeal.primeCompl) :
    hypertoricEvalDeg D lam0 hlam (HomogeneousLocalization.mk nd) =
      algebraMap (LaurentY D.n) (FractionRing (LaurentY D.n))
        (psiHom D lam0 hlam (nd.num.1.1.coeff nd.deg)) /
      algebraMap (LaurentY D.n) (FractionRing (LaurentY D.n))
        (psiHom D lam0 hlam (nd.den.1.1.coeff nd.deg)) := rfl

lemma isNilpotent_of_evalDeg_zero (D : HypertoricData 1) (lam0 : Fin D.n → ℂ)
    (hlam : ∀ ξ : LinearMap.ker (weightLinearMap D.a), ∑ i, ξ.1 i * lam0 i = D.lam ξ)
    {d0 : HomogeneousLocalization.AtPrime (hypertoricPiece D) (pGenIdeal D lam0 hlam).toIdeal}
    (hev : hypertoricEvalDeg D lam0 hlam d0 = 0) : IsNilpotent d0 := by
  let Ψ := psiHom D lam0 hlam
  let L := LaurentY D.n
  let F := FractionRing L
  obtain ⟨nd, hnd0⟩ : ∃ nd, HomogeneousLocalization.mk nd = d0 :=
    Quotient.inductionOn' d0 fun a => ⟨a, rfl⟩
  rw [← hnd0] at hev ⊢
  have hQ : algebraMap L F (Ψ (nd.den.1.1.coeff nd.deg)) ≠ 0 := fun h =>
    nd.den_mem (by
      change Polynomial.map Ψ nd.den.1.1 = 0
      conv_lhs => rw [nd.den.2]
      rw [Polynomial.map_monomial,
        IsFractionRing.injective L F (h.trans (map_zero (algebraMap L F)).symm),
        Polynomial.monomial_zero_right])
  rw [hypertoricEvalDeg_mk] at hev
  have hnum0 : Ψ (nd.num.1.1.coeff nd.deg) = 0 :=
    IsFractionRing.injective L F
      (((div_eq_zero_iff.mp hev).resolve_right hQ).trans (map_zero (algebraMap L F)).symm)
  obtain ⟨k, hk⟩ := isNilpotent_of_psiHom_eq_zero D lam0 hlam hnum0
  refine ⟨k, ?_⟩
  have hpow_mk : (HomogeneousLocalization.mk nd) ^ k =
      HomogeneousLocalization.mk
        { deg := k * nd.deg
          num := ⟨nd.num.1 ^ k, SetLike.pow_mem_graded k nd.num.2⟩
          den := ⟨nd.den.1 ^ k, SetLike.pow_mem_graded k nd.den.2⟩
          den_mem := (pGenIdeal D lam0 hlam).toIdeal.primeCompl.pow_mem nd.den_mem k } :=
    HomogeneousLocalization.val_injective _ (by
      rw [HomogeneousLocalization.val_pow, HomogeneousLocalization.val_mk,
        HomogeneousLocalization.val_mk, Localization.mk_pow]; rfl)
  rw [hpow_mk]
  have hnum0 : (⟨nd.num.1 ^ k, SetLike.pow_mem_graded k nd.num.2⟩ :
      hypertoricPiece D (k * nd.deg)) = 0 := Subtype.ext (Subtype.ext (by
    change nd.num.1.1 ^ k = 0
    conv_lhs => rw [nd.num.2]
    rw [Polynomial.monomial_pow, hk, Polynomial.monomial_zero_right]))
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero]
  change Localization.mk (⟨nd.num.1 ^ k, SetLike.pow_mem_graded k nd.num.2⟩ :
    hypertoricPiece D (k * nd.deg)).1 ⟨nd.den.1 ^ k, _⟩ = 0
  rw [hnum0]
  exact Localization.mk_zero _

lemma proj_toSpecZero_val {σ A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (p : ProjectiveSpectrum 𝒜) (a0 : 𝒜 0) :
    letI : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
    (((Proj.toSpecZero 𝒜).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a0)).1 ⟨p, trivial⟩) =
    HomogeneousLocalization.mk
      { deg := 0
        num := a0
        den := ⟨1, SetLike.GradedOne.one_mem⟩
        den_mem := p.asHomogeneousIdeal.toIdeal.primeCompl.one_mem } := by
  let _ : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  let fz := HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (1 : A))
  let h1eq : Proj.basicOpen 𝒜 (1 : A) = (⊤ : (Proj 𝒜).Opens) :=
    ProjectiveSpectrum.basicOpen_one 𝒜
  let U1 : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (1 : A)
  let g0 : Proj 𝒜 ⟶ Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 1)) :=
    (Proj 𝒜).topIso.inv ≫ ((Proj 𝒜).isoOfEq h1eq).inv ≫ Proj.basicOpenToSpec 𝒜 1
  have hto : Proj.toSpecZero 𝒜 = g0 ≫ Spec.map (CommRingCat.ofHom fz) := by
    dsimp only [Proj.toSpecZero, g0, fz]; simp only [Category.assoc]
  have h1 : ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (.of (𝒜 0))).inv a0)) =
      g0.appTop ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 1))).inv (fz a0)) := by
    rw [hto, Scheme.Hom.comp_appTop]
    have hn := (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom fz)).symm
    exact congr_arg g0.appTop (ConcreteCategory.congr_hom hn a0)
  have h2 : (Proj.basicOpenToSpec 𝒜 1).appTop
      ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 1))).inv (fz a0)) =
      U1.topIso.inv (Proj.awayToSection 𝒜 1 (fz a0)) := by
    have hX : ∀ {Y : Scheme} {R : CommRingCat} (f : R ⟶ Γ(Y, ⊤)),
        (Scheme.ΓSpecIso R).inv ≫ (Y.toSpecΓ ≫ Spec.map f).appTop = f := fun {Y R} f => by
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality f,
        Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
    have hbo_def : Proj.basicOpenToSpec 𝒜 1 =
        U1.toScheme.toSpecΓ ≫ Spec.map (Proj.awayToSection 𝒜 1 ≫ U1.topIso.inv) := by
      dsimp only [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
      rw [Category.assoc, ← Spec.map_comp]
    rw [hbo_def]
    exact ConcreteCategory.congr_hom (hX (Proj.awayToSection 𝒜 1 ≫ U1.topIso.inv)) (fz a0)
  have hp1 : p ∈ U1 := p.asHomogeneousIdeal.toIdeal.primeCompl.one_mem
  have h3 : ∀ s : Γ(Proj 𝒜, U1),
      ((((Proj 𝒜).topIso.inv ≫ ((Proj 𝒜).isoOfEq h1eq).inv).appTop (U1.topIso.inv s)).1
        ⟨p, trivial⟩) = s.1 ⟨p, hp1⟩ := fun s => by
    have hinv_id : ∀ {Y : Scheme} (V : Y.Opens) (hV : V = ⊤),
        V.topIso.inv ≫ (Y.topIso.inv ≫ (Y.isoOfEq hV).inv).appTop =
          Y.presheaf.map (eqToHom hV.symm).op := by
      rintro Y _ rfl
      have h1i : (Y.isoOfEq (rfl : (⊤ : Y.Opens) = ⊤)).inv = 𝟙 _ := by
        rw [Scheme.isoOfEq_rfl]; rfl
      rw [h1i, Category.comp_id, eqToHom_refl, op_id, Y.presheaf.map_id]
      have h4i : Y.topIso.hom.appTop ≫ (⊤ : Y.Opens).topIso.hom = 𝟙 Γ(Y, ⊤) := by
        change (⊤ : Y.Opens).ι.appTop ≫ (⊤ : Y.Opens).topIso.hom = 𝟙 Γ(Y, ⊤)
        rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
        exact (Y.presheaf.map_comp _ _).symm.trans
          ((congr_arg Y.presheaf.map (congr_arg Quiver.Hom.op (Subsingleton.elim _ (𝟙 ⊤)))).trans
            (Y.presheaf.map_id (op ⊤)))
      have h6i : Y.topIso.inv.appTop ≫ Y.topIso.hom.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, Y.topIso.hom_inv_id, Scheme.Hom.id_appTop]
      have h7i := congr_arg ((⊤ : Y.Opens).topIso.inv ≫ · ≫ (⊤ : Y.Opens).topIso.hom) h6i
      rwa [Category.assoc, h4i, Category.comp_id, Category.id_comp, Iso.inv_hom_id] at h7i
    exact congr_arg (fun t : Γ(Proj 𝒜, ⊤) => t.1 ⟨p, trivial⟩)
      (ConcreteCategory.congr_hom (hinv_id U1 h1eq) s)
  rw [h1]
  have hg0 : g0.appTop ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 1))).inv (fz a0)) =
      ((Proj 𝒜).topIso.inv ≫ ((Proj 𝒜).isoOfEq h1eq).inv).appTop
        (U1.topIso.inv (Proj.awayToSection 𝒜 1 (fz a0))) := by
    dsimp only [g0]
    rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2]
  rw [hg0, h3]
  exact HomogeneousLocalization.val_injective _ rfl

lemma proj_base_const_at {σ A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (b : ℂ →+* 𝒜 0)
    (U : (Proj 𝒜).Opens) (p : Proj 𝒜) (hpU : p ∈ U) (c : ℂ) :
    letI : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
    (sectionRingHom (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom b)) U c).1 ⟨p, hpU⟩ =
      HomogeneousLocalization.mk
        { deg := 0
          num := b c
          den := ⟨1, SetLike.GradedOne.one_mem⟩
          den_mem := p.asHomogeneousIdeal.toIdeal.primeCompl.one_mem } := by
  let _ : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  let π0 : Proj 𝒜 ⟶ specC := Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom b)
  have hn := (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom b)).symm
  have h1 : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ π0.appTop) c =
      (Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv (b c)) := by
    have ha : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ π0.appTop) c =
        (Proj.toSpecZero 𝒜).appTop
          (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
            (Spec.map (CommRingCat.ofHom b)).appTop) c) := by
      dsimp only [π0]; rw [Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.comp_apply]
    exact ha.trans (congr_arg (Proj.toSpecZero 𝒜).appTop (ConcreteCategory.congr_hom hn c))
  have hsec : sectionRingHom π0 U c =
      (Proj 𝒜).presheaf.map (homOfLE le_top).op
        (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ π0.appTop) c) := by
    dsimp only [sectionRingHom]; rw [← Category.assoc, CommRingCat.comp_apply]
  have hval : ∀ s : Γ(Proj 𝒜, ⊤),
      ((Proj 𝒜).presheaf.map (homOfLE le_top).op s).1 ⟨p, hpU⟩ = s.1 ⟨p, trivial⟩ :=
    fun _ => rfl
  change (sectionRingHom π0 U c).1 ⟨p, hpU⟩ = _
  rw [hsec, hval, h1]
  exact proj_toSpecZero_val 𝒜 p (b c)

lemma hypertoricProj_const_at (D : HypertoricData 1) (U : (hypertoricScheme D).Opens)
    (p : hypertoricScheme D) (hpU : p ∈ U) (c : ℂ) :
    letI : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
    (sectionRingHom (hypertoricProj D) U c).1 ⟨p, hpU⟩ =
      HomogeneousLocalization.mk
        { deg := 0
          num := hypertoricBaseHom D c
          den := ⟨1, SetLike.GradedOne.one_mem⟩
          den_mem := p.asHomogeneousIdeal.toIdeal.primeCompl.one_mem } :=
  proj_base_const_at (hypertoricPiece D) (hypertoricBaseHom D) U p hpU c

lemma stalk_germ {X Y : Scheme} (f : X ⟶ Y) (V : Y.Opens) (x : X) (hx : f.base x ∈ V)
    (a : Γ(Y, V)) :
    f.stalkMap x (Y.presheaf.germ V (f.base x) hx a) =
      X.presheaf.germ (f ⁻¹ᵁ V) x hx (f.app V a) :=
  ConcreteCategory.congr_hom (f.germ_stalkMap V x hx) a

lemma open_pull_toU {X Y : Scheme} (U : Y.Opens) (e : X ≅ U.toScheme) (s : Γ(X, ⊤)) :
    (e.hom ≫ U.ι).app U ((e.inv.appTop ≫ U.topIso.hom) s) =
      X.presheaf.map (homOfLE le_top).op s := by
  have hc : (e.hom ≫ U.ι).app U ((e.inv.appTop ≫ U.topIso.hom) s) =
      e.hom.app (U.ι ⁻¹ᵁ U) (U.ι.app U (U.topIso.hom (e.inv.appTop s))) :=
    ConcreteCategory.congr_hom (Scheme.Hom.comp_app e.hom U.ι U)
      ((e.inv.appTop ≫ U.topIso.hom) s)
  have hu : U.ι.app U (U.topIso.hom (e.inv.appTop s)) =
      U.toScheme.presheaf.map (homOfLE le_top).op (e.inv.appTop s) := by
    rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_app]
    exact ConcreteCategory.congr_hom
      (((Y.presheaf.map_comp _ _).symm.trans
        (congr_arg Y.presheaf.map (congr_arg Quiver.Hom.op (Subsingleton.elim _ _)))))
      (e.inv.appTop s)
  have hnat := ConcreteCategory.congr_hom
    (e.hom.naturality (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)).op) (e.inv.appTop s)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
  have hid : e.hom.appTop (e.inv.appTop s) = s := by
    have h := ConcreteCategory.congr_hom (congr_arg Scheme.Hom.appTop e.hom_inv_id) s
    rwa [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.comp_apply,
      CommRingCat.id_apply] at h
  exact hc.trans ((congr_arg (e.hom.app (U.ι ⁻¹ᵁ U)) hu).trans
    (hnat.trans (congr_arg (X.presheaf.map (homOfLE le_top).op) hid)))

lemma hypertoric_stalk_inv_at_fixed
    {X : Scheme} {π : X ⟶ specC} (act : AlgTorusAction 1 X π)
    (D : HypertoricData 1) (U : (hypertoricScheme D).Opens) (e : X ≅ U.toScheme)
    (he_eq : ∀ τ : Fin D.n → ℂˣ,
      act.actBy (torusQuotHom D.a τ) ≫ e.hom ≫ U.ι = e.hom ≫ U.ι ≫ hypertoricNuAct D τ)
    (pGen : hypertoricScheme D) (hpU : pGen ∈ U)
    (hp_fix : ∀ τ : Fin D.n → ℂˣ, (hypertoricNuAct D τ).base pGen = pGen)
    (s : Γ(X, ⊤)) (hs : ∀ t : Fin 1 → ℂˣ, (act.actBy t).appTop s = s) (τ : Fin D.n → ℂˣ) :
    let toU : Γ(X, ⊤) →+* Γ(hypertoricScheme D, U) := (e.inv.appTop ≫ U.topIso.hom).hom
    have hpV : pGen ∈ U ⊓ (hypertoricNuAct D τ) ⁻¹ᵁ U :=
      ⟨hpU, by change (hypertoricNuAct D τ).base pGen ∈ U; rw [hp_fix]; exact hpU⟩
    (((hypertoricNuAct D τ).app U ≫
      (hypertoricScheme D).presheaf.map (homOfLE inf_le_right).op) (toU s)).1 ⟨pGen, hpV⟩ =
    ((hypertoricScheme D).presheaf.map (homOfLE inf_le_left).op (toU s)).1 ⟨pGen, hpV⟩ := by
  let toU : Γ(X, ⊤) →+* Γ(hypertoricScheme D, U) := (e.inv.appTop ≫ U.topIso.hom).hom
  let V : (hypertoricScheme D).Opens := U ⊓ (hypertoricNuAct D τ) ⁻¹ᵁ U
  have hpV : pGen ∈ V :=
    ⟨hpU, by change (hypertoricNuAct D τ).base pGen ∈ U; rw [hp_fix]; exact hpU⟩
  let f : X ⟶ hypertoricScheme D := e.hom ≫ U.ι
  let t : Fin 1 → ℂˣ := torusQuotHom D.a τ
  let xGen : X := e.inv.base ⟨pGen, hpU⟩
  have hfx : f.base xGen = pGen := by
    change U.ι.base (e.hom.base (e.inv.base ⟨pGen, hpU⟩)) = pGen
    have h1 : e.hom.base (e.inv.base ⟨pGen, hpU⟩) = ⟨pGen, hpU⟩ := by
      change (e.inv ≫ e.hom).base ⟨pGen, hpU⟩ = ⟨pGen, hpU⟩
      rw [e.inv_hom_id]; rfl
    rw [h1]; rfl
  have hstalk_eq :
      (hypertoricScheme D).presheaf.germ V pGen hpV
        (((hypertoricNuAct D τ).app U ≫
          (hypertoricScheme D).presheaf.map (homOfLE inf_le_right).op) (toU s)) =
      (hypertoricScheme D).presheaf.germ V pGen hpV
        ((hypertoricScheme D).presheaf.map (homOfLE inf_le_left).op (toU s)) := by
    have : IsOpenImmersion f := IsOpenImmersion.comp e.hom U.ι
    have hinj : Function.Injective (f.stalkMap xGen) :=
      (ConcreteCategory.bijective_of_isIso (f.stalkMap xGen)).1
    have hpull : f.app U (toU s) = X.presheaf.map (homOfLE le_top).op s :=
      open_pull_toU U e s
    have hfxV : f.base xGen ∈ V := hfx.symm ▸ hpV
    have hfxU : xGen ∈ f ⁻¹ᵁ U := by change f.base xGen ∈ U; rw [hfx]; exact hpU
    have hR : f.stalkMap xGen ((hypertoricScheme D).presheaf.germ V (f.base xGen) hfxV
        ((hypertoricScheme D).presheaf.map (homOfLE inf_le_left).op (toU s))) =
        X.presheaf.germ ⊤ xGen trivial s := by
      rw [TopCat.Presheaf.germ_res_apply, stalk_germ, hpull]
      exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤))
        xGen hfxU s
    have hL : f.stalkMap xGen ((hypertoricScheme D).presheaf.germ V (f.base xGen) hfxV
        (((hypertoricNuAct D τ).app U ≫
          (hypertoricScheme D).presheaf.map (homOfLE inf_le_right).op) (toU s))) =
        X.presheaf.germ ⊤ xGen trivial s := by
      rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
      have hfg : (f ≫ hypertoricNuAct D τ).base xGen = pGen := by
        change (hypertoricNuAct D τ).base (f.base xGen) = pGen; rw [hfx, hp_fix]
      have hfgU : (f ≫ hypertoricNuAct D τ).base xGen ∈ U := hfg.symm ▸ hpU
      have h1 : f.stalkMap xGen ((hypertoricScheme D).presheaf.germ ((hypertoricNuAct D τ) ⁻¹ᵁ U)
          (f.base xGen) hfxV.2 ((hypertoricNuAct D τ).app U (toU s))) =
          X.presheaf.germ ((f ≫ hypertoricNuAct D τ) ⁻¹ᵁ U) xGen hfgU
            ((f ≫ hypertoricNuAct D τ).app U (toU s)) :=
        (stalk_germ f ((hypertoricNuAct D τ) ⁻¹ᵁ U) xGen hfxV.2
          ((hypertoricNuAct D τ).app U (toU s))).trans
          (congr_arg (X.presheaf.germ ((f ≫ hypertoricNuAct D τ) ⁻¹ᵁ U) xGen hfgU)
            (ConcreteCategory.congr_hom
              (Scheme.Hom.comp_app f (hypertoricNuAct D τ) U) (toU s)).symm)
      rw [h1]
      have heq_hom : f ≫ hypertoricNuAct D τ = act.actBy t ≫ f := (he_eq τ).symm
      have hafU : xGen ∈ (act.actBy t ≫ f) ⁻¹ᵁ U := by
        change (act.actBy t ≫ f).base xGen ∈ U; rw [← heq_hom]; exact hfgU
      have h3 : ∀ (g₁ g₂ : X ⟶ hypertoricScheme D), g₁ = g₂ →
          ∀ (hx1 : xGen ∈ g₁ ⁻¹ᵁ U) (hx2 : xGen ∈ g₂ ⁻¹ᵁ U),
          X.presheaf.germ (g₁ ⁻¹ᵁ U) xGen hx1 (g₁.app U (toU s)) =
            X.presheaf.germ (g₂ ⁻¹ᵁ U) xGen hx2 (g₂.app U (toU s)) := by
        rintro g₁ _ rfl _ _; rfl
      refine (h3 _ _ heq_hom hfgU hafU).trans ?_
      have hca : (act.actBy t ≫ f).app U (toU s) =
          (act.actBy t).app (f ⁻¹ᵁ U) (X.presheaf.map (homOfLE le_top).op s) :=
        (ConcreteCategory.congr_hom (Scheme.Hom.comp_app (act.actBy t) f U) (toU s)).trans
          (congr_arg ((act.actBy t).app (f ⁻¹ᵁ U)) hpull)
      have hnat := ConcreteCategory.congr_hom
        ((act.actBy t).naturality (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op) s
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
      have hts : (act.actBy t).app ⊤ s = s := hs t
      rw [hca, hnat, hts]
      exact TopCat.Presheaf.germ_res_apply X.presheaf
        (homOfLE (le_top : (act.actBy t) ⁻¹ᵁ (f ⁻¹ᵁ U) ≤ ⊤)) xGen hafU s
    have hst : ∀ (y : X) (q0 : hypertoricScheme D) (hy : f.base y = q0) (hq0 : q0 ∈ V)
        (hq0' : f.base y ∈ V) (a b : Γ(hypertoricScheme D, V)),
        Function.Injective (f.stalkMap y) →
        f.stalkMap y ((hypertoricScheme D).presheaf.germ V (f.base y) hq0' a) =
          f.stalkMap y ((hypertoricScheme D).presheaf.germ V (f.base y) hq0' b) →
        (hypertoricScheme D).presheaf.germ V q0 hq0 a =
          (hypertoricScheme D).presheaf.germ V q0 hq0 b := by
      rintro y _ rfl hq0 _ a b hi heq; exact hi heq
    exact hst xGen pGen hfx hpV hfxV _ _ hinj (hL.trans hR.symm)
  intro _ _
  have heval := congr_arg (Proj.stalkIso' (hypertoricPiece D) pGen) hstalk_eq
  exact (Proj.stalkIso'_germ (hypertoricPiece D) V pGen hpV _).symm.trans
    (heval.trans (Proj.stalkIso'_germ (hypertoricPiece D) V pGen hpV _))

lemma exists_pGen_mem_open (D : HypertoricData 1) (lam0 : Fin D.n → ℂ)
    (hlam : ∀ ξ : (weightLinearMap D.a).ker, ∑ i : Fin D.n, (ξ.1 i : ℂ) * lam0 i = D.lam ξ)
    (U : (hypertoricScheme D).Opens) (qU : U) :
    ∃ hnot : ¬ HomogeneousIdeal.irrelevant (hypertoricPiece D) ≤ pGenIdeal D lam0 hlam,
      let pGen : hypertoricScheme D :=
        { asHomogeneousIdeal := pGenIdeal D lam0 hlam
          isPrime := pGenIdeal_isPrime D lam0 hlam
          not_irrelevant_le := hnot }
      pGen ∈ U ∧ ∀ τ : Fin D.n → ℂˣ, (hypertoricNuAct D τ).base pGen = pGen := by
  let Ψ := psiHom D lam0 hlam
  let q : hypertoricScheme D := qU.1
  let mapΨ : hypertoricSubring D →+* Polynomial (LaurentY D.n) :=
    (Polynomial.mapRingHom Ψ).comp (hypertoricSubring D).subtype
  have hPgen_le : RingHom.ker mapΨ ≤ q.asHomogeneousIdeal.toIdeal := by
    intro P hP
    have hcoeff : ∀ m : ℕ, Ψ (P.1.coeff m) = 0 := fun m => by
      have hm := congr_arg (fun r => Polynomial.coeff r m) hP
      simpa [mapΨ, Polynomial.coeff_map] using hm
    have hsum : P = ∑ m ∈ P.1.support, (hypertoricTerm D P m).1 :=
      Subtype.ext ((Polynomial.as_sum_support P.1).trans
        (AddSubmonoidClass.coe_finsetSum (fun m => (hypertoricTerm D P m).1) P.1.support).symm)
    rw [hsum]
    refine Ideal.sum_mem _ fun m _ => ?_
    obtain ⟨k, hk⟩ := isNilpotent_of_psiHom_eq_zero D lam0 hlam (hcoeff m)
    refine q.isPrime.mem_of_pow_mem k ?_
    have hpow : (hypertoricTerm D P m).1 ^ k = 0 := by
      apply Subtype.ext
      change (Polynomial.monomial m (P.1.coeff m)) ^ k = 0
      rw [Polynomial.monomial_pow, hk, Polynomial.monomial_zero_right]
    rw [hpow]; exact Ideal.zero_mem _
  have hnot : ¬ HomogeneousIdeal.irrelevant (hypertoricPiece D) ≤ pGenIdeal D lam0 hlam :=
    fun hle => q.not_irrelevant_le (hle.trans hPgen_le)
  refine ⟨hnot, ?_, ?_⟩
  · let pGen : hypertoricScheme D :=
      { asHomogeneousIdeal := pGenIdeal D lam0 hlam
        isPrime := pGenIdeal_isPrime D lam0 hlam
        not_irrelevant_le := hnot }
    have hclosed : @IsClosed (ProjectiveSpectrum (hypertoricPiece D)) _ U.1ᶜ :=
      U.isOpen.isClosed_compl
    rw [ProjectiveSpectrum.isClosed_iff_zeroLocus] at hclosed
    obtain ⟨S, hS⟩ := hclosed
    by_contra hpU
    have hpS : S ⊆ (pGenIdeal D lam0 hlam).toIdeal := (Set.ext_iff.mp hS pGen).mp hpU
    exact ((Set.ext_iff.mp hS q).mpr (hpS.trans hPgen_le)) qU.2
  · intro τ
    apply ProjectiveSpectrum.ext; ext P
    change mapΨ (nuGradedHom D τ P) = 0 ↔ mapΨ P = 0
    have htau_inv : ∀ z : LaurentY D.n, tauAct τ⁻¹ (tauAct τ z) = z := fun z => by
      induction z using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | single k r =>
        rw [tauAct_single, tauAct_single, ← mul_assoc, ← C_mul]
        have h1 : laurentChar k τ⁻¹ * laurentChar k τ = 1 := by
          unfold laurentChar
          rw [← Units.val_mul, ← Finset.prod_mul_distrib]
          have hp : (∏ i : Fin D.n, τ⁻¹ i ^ k i * τ i ^ k i) = 1 :=
            Finset.prod_eq_one fun i _ => by
              rw [Pi.inv_apply, ← mul_zpow, inv_mul_cancel, one_zpow]
          rw [hp, Units.val_one]
        rw [h1, C_1, one_mul]
    constructor <;> intro h <;> refine Polynomial.ext fun m => ?_ <;> rw [Polynomial.coeff_zero]
    · have h0 : Ψ (((nuGradedHom D τ P).1).coeff m) = 0 := by
        simpa [mapΨ, Polynomial.coeff_map] using congr_arg (fun r => Polynomial.coeff r m) h
      have h1 : ((nuGradedHom D τ P).1).coeff m = nuFiberRingHom D τ (P.1.coeff m) :=
        Polynomial.coeff_map (nuFiberRingHom D τ) m
      rw [h1, psiHom_nu] at h0
      have h1c : (mapΨ P).coeff m = Ψ (P.1.coeff m) := Polynomial.coeff_map Ψ m
      rw [h1c, ← htau_inv (Ψ (P.1.coeff m)), h0, map_zero]
    · have h1 : (mapΨ (nuGradedHom D τ P)).coeff m =
          Ψ ((Polynomial.map (nuFiberRingHom D τ) P.1).coeff m) :=
        Polynomial.coeff_map Ψ m
      have hm : Ψ (P.1.coeff m) = 0 := by
        simpa [mapΨ, Polynomial.coeff_map] using congr_arg (fun r => Polynomial.coeff r m) h
      rw [h1, Polynomial.coeff_map, psiHom_nu, hm, map_zero]

lemma hypertoricEvalDeg_inv_mem_ratfunc
    (D : HypertoricData 1) (lam0 : Fin D.n → ℂ)
    (hlam : ∀ ξ : (weightLinearMap D.a).ker, ∑ i : Fin D.n, (ξ.1 i : ℂ) * lam0 i = D.lam ξ)
    (hnot : ¬ HomogeneousIdeal.irrelevant (hypertoricPiece D) ≤ pGenIdeal D lam0 hlam)
    (U : (hypertoricScheme D).Opens)
    (hpU : ({ asHomogeneousIdeal := pGenIdeal D lam0 hlam
              isPrime := pGenIdeal_isPrime D lam0 hlam
              not_irrelevant_le := hnot } : hypertoricScheme D) ∈ U)
    (hp_fix : ∀ τ : Fin D.n → ℂˣ,
      (hypertoricNuAct D τ).base
        ({ asHomogeneousIdeal := pGenIdeal D lam0 hlam
           isPrime := pGenIdeal_isPrime D lam0 hlam
           not_irrelevant_le := hnot } : hypertoricScheme D) =
        { asHomogeneousIdeal := pGenIdeal D lam0 hlam
          isPrime := pGenIdeal_isPrime D lam0 hlam
          not_irrelevant_le := hnot })
    (ιK : FractionRing (Polynomial ℂ) →+* FractionRing (LaurentY D.n))
    (hlift : ∀ a : Polynomial ℂ,
      ιK (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) a) =
        algebraMap (LaurentY D.n) (FractionRing (LaurentY D.n)) (AddMonoidAlgebra.single 0 a))
    (sU : Γ(hypertoricScheme D, U))
    (hinv : ∀ τ : Fin D.n → ℂˣ,
      let pGen : hypertoricScheme D :=
        { asHomogeneousIdeal := pGenIdeal D lam0 hlam
          isPrime := pGenIdeal_isPrime D lam0 hlam
          not_irrelevant_le := hnot }
      have hpV : pGen ∈ U ⊓ (hypertoricNuAct D τ) ⁻¹ᵁ U :=
        ⟨hpU, by change (hypertoricNuAct D τ).base pGen ∈ U; rw [hp_fix]; exact hpU⟩
      (((hypertoricNuAct D τ).app U ≫
        (hypertoricScheme D).presheaf.map (homOfLE inf_le_right).op) sU).1 ⟨pGen, hpV⟩ =
      ((hypertoricScheme D).presheaf.map (homOfLE inf_le_left).op sU).1 ⟨pGen, hpV⟩) :
    ∃ r : FractionRing (Polynomial ℂ),
      ιK r = hypertoricEvalDeg D lam0 hlam
        (sU.1 ⟨{ asHomogeneousIdeal := pGenIdeal D lam0 hlam
                 isPrime := pGenIdeal_isPrime D lam0 hlam
                 not_irrelevant_le := hnot }, hpU⟩) := by
  let L := LaurentY D.n
  let F := FractionRing L
  let Ψ := psiHom D lam0 hlam
  let Pgen := pGenIdeal D lam0 hlam
  let evalDeg := hypertoricEvalDeg D lam0 hlam
  let pGen : hypertoricScheme D :=
    { asHomogeneousIdeal := Pgen
      isPrime := pGenIdeal_isPrime D lam0 hlam
      not_irrelevant_le := hnot }
  set zs : HomogeneousLocalization.AtPrime (hypertoricPiece D) Pgen.toIdeal := sU.1 ⟨pGen, hpU⟩
  obtain ⟨nd, hnd⟩ : ∃ nd, HomogeneousLocalization.mk nd = zs :=
    Quotient.inductionOn' zs fun a => ⟨a, rfl⟩
  let P : L := Ψ (nd.num.1.1.coeff nd.deg)
  let Q : L := Ψ (nd.den.1.1.coeff nd.deg)
  have hQ : Q ≠ 0 := fun h0 => nd.den_mem (by
    change Polynomial.map Ψ nd.den.1.1 = 0
    conv_lhs => rw [nd.den.2]
    rw [Polynomial.map_monomial, show Ψ (nd.den.1.1.coeff nd.deg) = 0 from h0,
      Polynomial.monomial_zero_right])
  have hPQ_inv : ∀ τ : Fin D.n → ℂˣ, tauAct τ P * Q = P * tauAct τ Q := fun τ => by
    have hpV : pGen ∈ U ⊓ (hypertoricNuAct D τ) ⁻¹ᵁ U :=
      ⟨hpU, by change (hypertoricNuAct D τ).base pGen ∈ U; rw [hp_fix]; exact hpU⟩
    have heq := hinv τ
    have hresR : (((hypertoricScheme D).presheaf.map (homOfLE inf_le_left).op sU).1
        ⟨pGen, hpV⟩) = zs := rfl
    have hmap_eval : evalDeg ((((hypertoricNuAct D τ).app U ≫
        (hypertoricScheme D).presheaf.map (homOfLE inf_le_right).op) sU).1 ⟨pGen, hpV⟩) =
        algebraMap L F (tauAct τ P) / algebraMap L F (tauAct τ Q) := by
      have hsub : Pgen.toIdeal.primeCompl ≤
          Submonoid.comap (nuGradedHom D τ).toRingHom Pgen.toIdeal.primeCompl := by
        intro x hx hmem
        have h1 : ((hypertoricNuAct D τ).base pGen).asHomogeneousIdeal =
            pGen.asHomogeneousIdeal :=
          congr_arg ProjectiveSpectrum.asHomogeneousIdeal (hp_fix τ)
        exact hx ((SetLike.ext_iff.mp (congr_arg HomogeneousIdeal.toIdeal h1) x).mp hmem)
      have hlhs : (((hypertoricNuAct D τ).app U ≫
          (hypertoricScheme D).presheaf.map (homOfLE inf_le_right).op) sU).1 ⟨pGen, hpV⟩ =
          HomogeneousLocalization.map (nuGradedHom D τ) hsub zs := by
        let p1 : hypertoricScheme D := (hypertoricNuAct D τ).base pGen
        let _ : p1.asHomogeneousIdeal.toIdeal.IsPrime := p1.isPrime
        have hsub0 : p1.asHomogeneousIdeal.toIdeal.primeCompl ≤
            Submonoid.comap (nuGradedHom D τ).toRingHom Pgen.toIdeal.primeCompl :=
          fun _ hx => hx
        have happ : ((hypertoricNuAct D τ).app U sU).1 ⟨pGen, hpV.2⟩ =
            HomogeneousLocalization.map (nuGradedHom D τ) hsub0 (sU.1 ⟨p1, hpV.2⟩) := rfl
        change ((hypertoricNuAct D τ).app U sU).1 ⟨pGen, hpV.2⟩ = _
        rw [happ]
        have hcast : ∀ (q1 : hypertoricScheme D), q1 = pGen →
            ∀ (hqU : q1 ∈ U) (_ : q1.asHomogeneousIdeal.toIdeal.IsPrime)
            (hs0 : q1.asHomogeneousIdeal.toIdeal.primeCompl ≤
              Submonoid.comap (nuGradedHom D τ).toRingHom Pgen.toIdeal.primeCompl),
            HomogeneousLocalization.map (nuGradedHom D τ) hs0 (sU.1 ⟨q1, hqU⟩) =
              HomogeneousLocalization.map (nuGradedHom D τ) hsub zs := by
          rintro _ rfl _ _ _; rfl
        exact hcast p1 (hp_fix τ) hpV.2 p1.isPrime hsub0
      rw [hlhs, ← hnd]
      change evalDeg (HomogeneousLocalization.mk _) = _
      rw [hypertoricEvalDeg_mk]
      change algebraMap L F (Ψ ((Polynomial.map (nuFiberRingHom D τ) nd.num.1.1).coeff nd.deg)) /
        algebraMap L F (Ψ ((Polynomial.map (nuFiberRingHom D τ) nd.den.1.1).coeff nd.deg)) = _
      rw [Polynomial.coeff_map, Polynomial.coeff_map, psiHom_nu, psiHom_nu]
    have hev := congr_arg evalDeg heq
    rw [hmap_eval, hresR, ← hnd, hypertoricEvalDeg_mk] at hev
    change algebraMap L F (tauAct τ P) / algebraMap L F (tauAct τ Q) =
      algebraMap L F P / algebraMap L F Q at hev
    have hQt : tauAct τ Q ≠ 0 := fun h0 => hQ (by
      have hinvQ : tauAct τ⁻¹ (tauAct τ Q) = Q := by
        induction Q using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | single k r =>
          have h1 : laurentChar k τ⁻¹ * laurentChar k τ = 1 := by
            unfold laurentChar
            rw [← Units.val_mul, ← Finset.prod_mul_distrib]
            have hp : (∏ i : Fin D.n, τ⁻¹ i ^ k i * τ i ^ k i) = 1 :=
              Finset.prod_eq_one fun i _ => by
                rw [Pi.inv_apply, ← mul_zpow, inv_mul_cancel, one_zpow]
            rw [hp, Units.val_one]
          rw [tauAct_single, tauAct_single, ← mul_assoc, ← C_mul, h1, C_1, one_mul]
      rw [← hinvQ, h0, map_zero])
    have hiQ : algebraMap L F Q ≠ 0 :=
      fun h => hQ (IsFractionRing.injective L F (h.trans (map_zero (algebraMap L F)).symm))
    have hiQt : algebraMap L F (tauAct τ Q) ≠ 0 :=
      fun h => hQt (IsFractionRing.injective L F (h.trans (map_zero (algebraMap L F)).symm))
    rw [div_eq_div_iff hiQt hiQ, ← (algebraMap L F).map_mul, ← (algebraMap L F).map_mul] at hev
    exact IsFractionRing.injective L F hev
  obtain ⟨p, q, hq, hpq⟩ := mem_ratfunc_of_tauAct_inv hQ hPQ_inv
  refine ⟨algebraMap (Polynomial ℂ) _ p / algebraMap (Polynomial ℂ) _ q, ?_⟩
  have hs0_inj : Function.Injective
      (fun a : Polynomial ℂ => (AddMonoidAlgebra.single 0 a : L)) := fun a b h => by
    have hc := congr_arg (fun R : L => R.coeff 0) h
    change Finsupp.single (0 : Fin D.n → ℤ) a 0 = Finsupp.single (0 : Fin D.n → ℤ) b 0 at hc
    simpa using hc
  have hiq : algebraMap L F (AddMonoidAlgebra.single 0 q) ≠ 0 := fun h =>
    hq (hs0_inj ((IsFractionRing.injective L F
      (h.trans (map_zero (algebraMap L F)).symm)).trans
      (AddMonoidAlgebra.single_zero (0 : Fin D.n → ℤ)).symm))
  have hiQ : algebraMap L F Q ≠ 0 :=
    fun h => hQ (IsFractionRing.injective L F (h.trans (map_zero (algebraMap L F)).symm))
  rw [map_div₀, hlift, hlift, ← hnd, hypertoricEvalDeg_mk]
  change algebraMap L F (AddMonoidAlgebra.single 0 p) /
    algebraMap L F (AddMonoidAlgebra.single 0 q) = algebraMap L F P / algebraMap L F Q
  rw [div_eq_div_iff hiq hiQ, ← (algebraMap L F).map_mul, ← (algebraMap L F).map_mul]
  exact congr_arg (algebraMap L F) hpq.symm

lemma no_hypertoric1_open_elliptic
    {X : Scheme} {π : X ⟶ specC} (act : AlgTorusAction 1 X π)
    (hX_ne : Nonempty X)
    (Z W : Γ(X, ⊤))
    (hZW : W ^ 2 = Z ^ 3 - Z)
    (hZ_inv : ∀ t : Fin 1 → ℂˣ, (act.actBy t).appTop Z = Z)
    (hW_inv : ∀ t : Fin 1 → ℂˣ, (act.actBy t).appTop W = W)
    (hZ_not_nil : ∀ (x : X) (c : ℂ),
      ¬ IsNilpotent (X.presheaf.germ ⊤ x trivial (Z - sectionRingHom π ⊤ c)))
    (D : HypertoricData 1) (U : (hypertoricScheme D).Opens) (e : X ≅ U.toScheme)
    (he_over : e.hom ≫ U.ι ≫ hypertoricProj D = π)
    (he_eq : ∀ τ : Fin D.n → ℂˣ,
      act.actBy (torusQuotHom D.a τ) ≫ e.hom ≫ U.ι = e.hom ≫ U.ι ≫ hypertoricNuAct D τ) :
    False := by
  obtain ⟨lam0, hlam⟩ := exists_lam_lift D
  obtain ⟨hnot, hpU, hp_fix⟩ :=
    exists_pGen_mem_open D lam0 hlam U (e.hom.base (Classical.arbitrary X))
  let Pgen := pGenIdeal D lam0 hlam
  let pGen : hypertoricScheme D :=
    { asHomogeneousIdeal := Pgen
      isPrime := pGenIdeal_isPrime D lam0 hlam
      not_irrelevant_le := hnot }
  let toU : Γ(X, ⊤) →+* Γ(hypertoricScheme D, U) := (e.inv.appTop ≫ U.topIso.hom).hom
  let zU : Γ(hypertoricScheme D, U) := toU Z
  let wU : Γ(hypertoricScheme D, U) := toU W
  have hzwU : wU ^ 2 = zU ^ 3 - zU := by
    simp only [zU, wU, ← map_pow, ← map_sub, hZW]
  have htoU_const : ∀ c : ℂ, toU (sectionRingHom π ⊤ c) =
      sectionRingHom (hypertoricProj D) U c := fun c => by
    have h1 : (hypertoricProj D).appTop ≫ (e.hom ≫ U.ι).appTop = π.appTop := by
      rw [← Scheme.Hom.comp_appTop, Category.assoc, he_over]
    have h2' : (e.hom ≫ U.ι).appTop ≫ e.inv.appTop ≫ U.topIso.hom =
        (hypertoricScheme D).presheaf.map (homOfLE le_top).op := by
      rw [Scheme.Hom.comp_appTop, Category.assoc, ← Category.assoc e.hom.appTop,
        ← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop, Category.id_comp,
        Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
      exact ((hypertoricScheme D).presheaf.map_comp _ _).symm.trans
        (congr_arg (hypertoricScheme D).presheaf.map
          (congr_arg Quiver.Hom.op (Subsingleton.elim _ _)))
    have h3 := congr_arg (· ≫ e.inv.appTop ≫ U.topIso.hom) h1
    rw [Category.assoc, h2'] at h3
    have h4 : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 Γ(X, ⊤) := by
      rw [Subsingleton.elim (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
        X.presheaf.map_id]
    have h5 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        (hypertoricProj D).appTop ≫ (hypertoricScheme D).presheaf.map (homOfLE le_top).op =
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ π.appTop ≫
          X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op) ≫
          e.inv.appTop ≫ U.topIso.hom := by
      rw [h4, Category.comp_id, h3, Category.assoc]
    exact (ConcreteCategory.congr_hom h5 c).symm
  let L := LaurentY D.n
  let F := FractionRing L
  let evalDeg := hypertoricEvalDeg D lam0 hlam
  let s0 : Polynomial ℂ →+* L := AddMonoidAlgebra.singleZeroRingHom
  have hs0_inj : Function.Injective s0 := fun p q h => by
    have hc := congr_arg (fun R : L => R.coeff 0) h
    change Finsupp.single (0 : Fin D.n → ℤ) p 0 = Finsupp.single (0 : Fin D.n → ℤ) q 0 at hc
    simpa using hc
  obtain ⟨ιK, hlift⟩ : ∃ ιK : FractionRing (Polynomial ℂ) →+* F,
      ∀ a : Polynomial ℂ,
        ιK (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) a) =
          algebraMap L F (AddMonoidAlgebra.single 0 a) :=
    ⟨IsFractionRing.lift (g := (algebraMap L F).comp s0)
        ((IsFractionRing.injective L F).comp hs0_inj),
     fun a => IsFractionRing.lift_algebraMap (g := (algebraMap L F).comp s0) _ a⟩
  obtain ⟨ZK, hZK⟩ := hypertoricEvalDeg_inv_mem_ratfunc D lam0 hlam hnot U hpU hp_fix ιK hlift zU
    (hypertoric_stalk_inv_at_fixed act D U e he_eq pGen hpU hp_fix Z hZ_inv)
  obtain ⟨WK, hWK⟩ := hypertoricEvalDeg_inv_mem_ratfunc D lam0 hlam hnot U hpU hp_fix ιK hlift wU
    (hypertoric_stalk_inv_at_fixed act D U e he_eq pGen hpU hp_fix W hW_inv)
  have hZW_K : WK ^ 2 = ZK ^ 3 - ZK := by
    let aW : HomogeneousLocalization.AtPrime (hypertoricPiece D) Pgen.toIdeal := wU.1 ⟨pGen, hpU⟩
    let aZ : HomogeneousLocalization.AtPrime (hypertoricPiece D) Pgen.toIdeal := zU.1 ⟨pGen, hpU⟩
    have hsec : aW ^ 2 = aZ ^ 3 - aZ :=
      congr_arg (fun r : Γ(hypertoricScheme D, U) => r.1 ⟨pGen, hpU⟩) hzwU
    have hev_sec : evalDeg aW ^ 2 = evalDeg aZ ^ 3 - evalDeg aZ := by
      rw [← map_pow, ← map_pow, ← map_sub, hsec]
    exact ιK.injective (by rw [map_pow, map_sub, map_pow, hWK, hZK, hev_sec])
  obtain ⟨c, hc⟩ := eq_const_of_elliptic_ratfunc ZK WK hZW_K
  let Ψ := psiHom D lam0 hlam
  have hev_const : evalDeg ((sectionRingHom (hypertoricProj D) U c).1 ⟨pGen, hpU⟩) =
      algebraMap L F (AddMonoidAlgebra.single 0 (C c)) := by
    rw [hypertoricProj_const_at D U pGen hpU c, hypertoricEvalDeg_mk]
    change algebraMap L F (Ψ ((hypertoricBaseHom D c).1.1.coeff 0)) /
      algebraMap L F (Ψ ((1 : Polynomial (MomentFiberRing D)).coeff 0)) = _
    have hbc : (hypertoricBaseHom D c).1.1 =
        Polynomial.C (algebraMap ℂ (MomentFiberRing D) c) := rfl
    rw [hbc, Polynomial.coeff_C_zero, Polynomial.coeff_one_zero, map_one, map_one, div_one,
      psiHom_algebraMap]
  have hsub_val : ∀ a b : Γ(hypertoricScheme D, U),
      (a - b).1 ⟨pGen, hpU⟩ = a.1 ⟨pGen, hpU⟩ - b.1 ⟨pGen, hpU⟩ := fun _ _ => rfl
  have hev_diff : evalDeg ((toU (Z - sectionRingHom π ⊤ c)).1 ⟨pGen, hpU⟩) = 0 := by
    have h1 : toU (Z - sectionRingHom π ⊤ c) = toU Z - sectionRingHom (hypertoricProj D) U c := by
      rw [map_sub, htoU_const]
    have hev_eq : evalDeg ((toU Z).1 ⟨pGen, hpU⟩) =
        evalDeg ((sectionRingHom (hypertoricProj D) U c).1 ⟨pGen, hpU⟩) :=
      hZK.symm.trans (((congr_arg ιK hc).trans (hlift (C c))).trans hev_const.symm)
    rw [h1, hsub_val, map_sub, sub_eq_zero]
    exact hev_eq
  obtain ⟨k, hk⟩ := isNilpotent_of_evalDeg_zero D lam0 hlam hev_diff
  let f : X ⟶ hypertoricScheme D := e.hom ≫ U.ι
  let xGen : X := e.inv.base ⟨pGen, hpU⟩
  have hfx : f.base xGen = pGen := by
    change U.ι.base (e.hom.base (e.inv.base ⟨pGen, hpU⟩)) = pGen
    have h1 : e.hom.base (e.inv.base ⟨pGen, hpU⟩) = ⟨pGen, hpU⟩ := by
      change (e.inv ≫ e.hom).base ⟨pGen, hpU⟩ = ⟨pGen, hpU⟩
      rw [e.inv_hom_id]; rfl
    rw [h1]; rfl
  let dZ : Γ(X, ⊤) := Z - sectionRingHom π ⊤ c
  have hgerm_nil : IsNilpotent ((hypertoricScheme D).presheaf.germ U pGen hpU (toU dZ)) := by
    let pGenP : ProjectiveSpectrum (hypertoricPiece D) := pGen
    let isoP := Proj.stalkIso' (hypertoricPiece D) pGenP
    refine ⟨k, isoP.injective ?_⟩
    exact (isoP.map_pow _ k).trans
      ((congr_arg (· ^ k) (Proj.stalkIso'_germ (hypertoricPiece D) U pGenP hpU (toU dZ))).trans
        (hk.trans isoP.map_zero.symm))
  refine hZ_not_nil xGen c ?_
  have hfxU : xGen ∈ f ⁻¹ᵁ U := by change f.base xGen ∈ U; rw [hfx]; exact hpU
  have hgerm_nil' :
      IsNilpotent ((hypertoricScheme D).presheaf.germ U (f.base xGen) hfxU (toU dZ)) := by
    have hcast : ∀ (q0 : hypertoricScheme D), q0 = pGen → ∀ hq0 : q0 ∈ U,
        IsNilpotent ((hypertoricScheme D).presheaf.germ U q0 hq0 (toU dZ)) := by
      rintro _ rfl _; exact hgerm_nil
    exact hcast (f.base xGen) hfx hfxU
  have hgerm_eq : f.stalkMap xGen
      ((hypertoricScheme D).presheaf.germ U (f.base xGen) hfxU (toU dZ)) =
      X.presheaf.germ ⊤ xGen trivial dZ :=
    (stalk_germ f U xGen hfxU (toU dZ)).trans
      ((congr_arg (X.presheaf.germ (f ⁻¹ᵁ U) xGen hfxU) (open_pull_toU U e dZ)).trans
        (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤))
          xGen hfxU dZ))
  rw [show Z - sectionRingHom π ⊤ c = dZ from rfl, ← hgerm_eq]
  exact hgerm_nil'.map (f.stalkMap xGen).hom

end HypertoricObstruction

/-! ### Section 3. The smooth affine symplectic counterexample `X` (`d = 1`, `dim X = 2`)

We take `P(x, y) = (x y + 2)^3 - (x y + 2) ∈ ℂ[x, y]`, the quadratic extension
`A = ℂ[x, y][W] / (W^2 - P(x, y))`, and the localization `R = A[w⁻¹]`, so
`X = Spec R = { (x, y, w) ∈ ℂ³ : w² = (x y + 2)³ - (x y + 2), w ≠ 0 }`.
Then `X` is a connected (integral), smooth, separated, finite-type affine `ℂ`-variety of Krull
dimension `2 = 2 · 1` (hence projective over its affinization `Spec R`), with globally exact
algebraic symplectic form `ω = dx ∧ dy` and effective Hamiltonian `T¹`-action
`t · (x, y, w) = (t x, t⁻¹ y, w)` (moment map `μ = x y`, even having fixed points `(0, 0, ±√6)`),
while `Z = x y + 2` and `W = w` are nonconstant `T¹`-invariant regular functions with
`W² = Z³ - Z`. -/

section Counterexample

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial OMA.S_mo_456295
open scoped DirectSum

noncomputable abbrev BaseP : Type := MvPolynomial (Fin 2) ℂ

/-- `P(x, y) = (x y + 2)^3 - (x y + 2) ∈ ℂ[x, y]`. -/
noncomputable def baseCubic : BaseP :=
  (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) ^ 3 -
    (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2)

/-- `P(x, y)` is not a square in `ℂ[x, y]` (specializing `y = 1` gives degree `3`). -/
lemma baseCubic_not_sq (h : BaseP) : h ^ 2 ≠ baseCubic := by
  intro heq
  let ev1 : BaseP →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ)]
  have h1 := congr_arg ev1 heq
  rw [map_pow] at h1
  have hrhs : ev1 baseCubic = (Polynomial.X + C 2) ^ 3 - (Polynomial.X + C 2) := by
    simp [ev1, baseCubic]
  rw [hrhs] at h1
  have hdeg3 : ((Polynomial.X + C (2 : ℂ)) ^ 3 - (Polynomial.X + C (2 : ℂ))).natDegree = 3 := by
    have hexp : (Polynomial.X + C (2 : ℂ)) ^ 3 - (Polynomial.X + C (2 : ℂ)) =
        Polynomial.X ^ 3 + C 6 * Polynomial.X ^ 2 + C 11 * Polynomial.X + C 6 := by
      ext n
      rcases n with _ | _ | _ | _ | n <;>
        simp [pow_three, sq, mul_add, add_mul, sub_eq_add_neg, Polynomial.coeff_X] <;> norm_num
    rw [hexp]
    compute_degree!
  have hdeg2 : ((ev1 h) ^ 2).natDegree = 2 * (ev1 h).natDegree :=
    Polynomial.natDegree_pow (ev1 h) 2
  rw [h1, hdeg3] at hdeg2
  omega

/-- The defining monic quadratic polynomial `W^2 - P(x, y) ∈ ℂ[x, y][W]`. -/
noncomputable def defQuad : Polynomial BaseP :=
  Polynomial.X ^ 2 - C baseCubic

lemma defQuad_monic : defQuad.Monic :=
  Polynomial.monic_X_pow_sub (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num))

/-- `ARing = ℂ[x, y][W] / (W^2 - P(x, y))`. -/
noncomputable abbrev ARing : Type := AdjoinRoot defQuad

noncomputable def ax : ARing := AdjoinRoot.of defQuad (MvPolynomial.X 0)
noncomputable def ay : ARing := AdjoinRoot.of defQuad (MvPolynomial.X 1)
noncomputable def aw : ARing := AdjoinRoot.root defQuad

lemma aw_sq : aw ^ 2 = AdjoinRoot.of defQuad baseCubic := by
  have h0 : AdjoinRoot.mk defQuad defQuad = 0 := AdjoinRoot.mk_self
  have h1 : AdjoinRoot.mk defQuad (Polynomial.X ^ 2 - C baseCubic) =
      aw ^ 2 - AdjoinRoot.of defQuad baseCubic := by
    simp [aw, AdjoinRoot.mk_C]
  exact sub_eq_zero.mp (h1.symm.trans h0)

/-- Unique decomposition `a = of p + of q * aw` for every `a ∈ ARing` (via `powerBasis'`). -/
lemma aring_decomp (a : ARing) :
    ∃! pq : BaseP × BaseP,
      a = AdjoinRoot.of defQuad pq.1 + AdjoinRoot.of defQuad pq.2 * aw := by
  let pb := AdjoinRoot.powerBasis' defQuad_monic
  have hdeg : defQuad.natDegree = 2 := by
    unfold defQuad
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  have hdim : pb.dim = 2 := (AdjoinRoot.powerBasis'_dim defQuad_monic).trans hdeg
  have h0lt : 0 < pb.dim := by omega
  have h1lt : 1 < pb.dim := by omega
  let b := pb.basis
  have hrepr : ∀ x : ARing,
      x = AdjoinRoot.of defQuad (b.repr x ⟨0, h0lt⟩) +
        AdjoinRoot.of defQuad (b.repr x ⟨1, h1lt⟩) * aw := fun x => by
    conv_lhs => rw [← b.sum_repr x]
    have hfin : (Finset.univ : Finset (Fin pb.dim)) = {⟨0, h0lt⟩, ⟨1, h1lt⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
      omega
    rw [hfin, Finset.sum_pair (by simp [Fin.ext_iff])]
    simp [b, pb, Algebra.smul_def, aw]
  refine ⟨(b.repr a ⟨0, h0lt⟩, b.repr a ⟨1, h1lt⟩), hrepr a, ?_⟩
  rintro ⟨p, q⟩ hpq
  have heq : p • b ⟨0, h0lt⟩ + q • b ⟨1, h1lt⟩ = a := by
    rw [hpq]; simp [b, pb, Algebra.smul_def, aw]
  have hr := congr_arg b.repr heq
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one] at hr
  have h0 := DFunLike.congr_fun hr ⟨0, h0lt⟩
  have h1 := DFunLike.congr_fun hr ⟨1, h1lt⟩
  simp [Fin.ext_iff] at h0 h1
  exact Prod.ext h0 h1

lemma aring_of_add_eq_zero {p q : BaseP}
    (h : AdjoinRoot.of defQuad p + AdjoinRoot.of defQuad q * aw = 0) : p = 0 ∧ q = 0 := by
  obtain ⟨_, -, hunique⟩ := aring_decomp 0
  have h1 := hunique (p, q) h.symm
  have h2 := hunique (0, 0) (by simp)
  have h3 := h1.trans h2.symm
  exact ⟨congr_arg Prod.fst h3, congr_arg Prod.snd h3⟩

lemma aring_of_injective : Function.Injective (AdjoinRoot.of defQuad) := fun p q h => by
  have h0 : AdjoinRoot.of defQuad (p - q) + AdjoinRoot.of defQuad 0 * aw = 0 := by
    simp [map_sub, h]
  exact sub_eq_zero.mp (aring_of_add_eq_zero h0).1

lemma no_baseCubic_rat_sq {p q : BaseP} (hq : q ≠ 0) : p ^ 2 ≠ q ^ 2 * baseCubic := by
  intro heq
  -- Specialize `(x, y) ↦ (X, C c)` for some `c ≠ 0` where `q(X, c) ≠ 0`: LHS has even degree,
  -- RHS has odd degree `2 * deg q(X, c) + 3`!
  let toPoly : BaseP →+* Polynomial (Polynomial ℂ) :=
    (MvPolynomial.aeval ![Polynomial.C (Polynomial.X : Polynomial ℂ),
      (Polynomial.X : Polynomial (Polynomial ℂ))]).toRingHom
  have htoPoly_ne : toPoly q ≠ 0 := fun h0 => hq (by
    let back : Polynomial (Polynomial ℂ) →+* BaseP :=
      Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)
    have hinv : back.comp toPoly = RingHom.id BaseP :=
      MvPolynomial.ringHom_ext (fun c => by simp [back, toPoly])
        (fun i => by fin_cases i <;> simp [back, toPoly])
    have := RingHom.congr_fun hinv q
    rw [RingHom.comp_apply, h0, map_zero] at this; exact this.symm)
  obtain ⟨m, hm⟩ : ∃ m, (toPoly q).coeff m ≠ 0 := by
    by_contra hall; push Not at hall; exact htoPoly_ne (Polynomial.ext fun m => hall m)
  obtain ⟨c, hc0, hqc⟩ : ∃ c : ℂ, c ≠ 0 ∧ Polynomial.eval (C c) (toPoly q) ≠ 0 := by
    by_contra hall; push Not at hall
    have hex_x : ∃ x0 : ℂ, ((toPoly q).coeff m).eval x0 ≠ 0 := by
      by_contra hx; push Not at hx
      exact hm (Polynomial.funext fun r => by rw [hx r, eval_zero])
    obtain ⟨x0, hx0⟩ := hex_x
    let gc : Polynomial ℂ := (toPoly q).map (Polynomial.evalRingHom x0)
    have hgc : gc ≠ 0 := fun h0 => hx0 (by
      have := congr_arg (fun r => Polynomial.coeff r m) h0
      simpa [gc, Polynomial.coeff_map] using this)
    have hgc_van : ∀ c : ℂ, c ≠ 0 → gc.eval c = 0 := fun c hc => by
      have h1 := congr_arg (Polynomial.eval x0) (hall c hc)
      rw [eval_zero] at h1; rw [← h1]
      dsimp only [gc]
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval_eq_sum_range (p := toPoly q), Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
    have hfin : ((Set.univ : Set ℂ) \ {0}).Finite :=
      gc.roots.toFinset.finite_toSet.subset fun c hc =>
        Multiset.mem_toFinset.mpr ((mem_roots hgc).mpr (hgc_van c hc.2))
    exact Set.infinite_univ (by
      have hu : (Set.univ : Set ℂ) = (Set.univ \ {0}) ∪ {0} := by ext z; simp
      rw [hu]; exact hfin.union (Set.finite_singleton 0))
  let evc : BaseP →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, C c]
  have hqc' : evc q ≠ 0 := by
    have hcomp : (Polynomial.evalRingHom (C c)).comp toPoly = evc.toRingHom :=
      MvPolynomial.ringHom_ext (fun a => by simp [toPoly, evc])
        (fun i => by fin_cases i <;> simp [toPoly, evc])
    have hev : (toPoly q).eval (C c) = evc q := RingHom.congr_fun hcomp q
    rwa [← hev]
  have hevc := congr_arg evc heq
  rw [map_pow, map_mul, map_pow] at hevc
  let cub : Polynomial ℂ := (C c * Polynomial.X + C 2) ^ 3 - (C c * Polynomial.X + C 2)
  have hcub_eq : evc baseCubic = cub := by
    simp only [evc, baseCubic, cub, map_sub, map_pow, map_add, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : algebraMap ℂ (Polynomial ℂ) 2 = C 2 := rfl
    rw [h2, mul_comm Polynomial.X (C c)]
  rw [hcub_eq] at hevc
  have hcub_deg : cub.natDegree = 3 := by
    have hexp : cub = C (c ^ 3) * Polynomial.X ^ 3 + C (6 * c ^ 2) * Polynomial.X ^ 2 +
        C (11 * c) * Polynomial.X + C 6 := by
      have h1 : cub = (C c) ^ 3 * Polynomial.X ^ 3 + C 6 * (C c) ^ 2 * Polynomial.X ^ 2 +
          (C 12 - 1) * C c * Polynomial.X + (C 2 ^ 3 - C 2) := by
        have h6 : C (6 : ℂ) = 3 * C 2 := by rw [← map_ofNat C 3, ← C_mul]; norm_num
        have h12 : C (12 : ℂ) = 3 * C 2 ^ 2 := by
          rw [← C_pow, ← map_ofNat C 3, ← C_mul]; norm_num
        dsimp only [cub]; rw [h6, h12]; ring
      rw [h1]
      simp only [← C_pow, ← C_mul, ← C_1, ← C_sub]
      norm_num
    rw [hexp]
    have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc0
    compute_degree!
  have hcub_ne : cub ≠ 0 := fun h0 => by simp [h0] at hcub_deg
  have hp_ne : evc p ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega)] at hevc
    exact mul_ne_zero (pow_ne_zero 2 hqc') hcub_ne hevc.symm
  have hd := congr_arg Polynomial.natDegree hevc
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero 2 hqc') hcub_ne,
    Polynomial.natDegree_pow, hcub_deg] at hd
  omega

instance instIsDomainARing : IsDomain ARing := by
  have : Nontrivial ARing := ⟨⟨0, 1, fun h =>
    one_ne_zero (aring_of_injective
      ((map_one (AdjoinRoot.of defQuad)).trans
        (h.symm.trans (map_zero (AdjoinRoot.of defQuad)).symm)))⟩⟩
  have : NoZeroDivisors ARing := ⟨fun {a b} hab => by
    obtain ⟨⟨p1, q1⟩, ha, -⟩ := aring_decomp a
    obtain ⟨⟨p2, q2⟩, hb, -⟩ := aring_decomp b
    have hexp : AdjoinRoot.of defQuad (p1 * p2 + q1 * q2 * baseCubic) +
        AdjoinRoot.of defQuad (p1 * q2 + q1 * p2) * aw = 0 := by
      have hmul : (AdjoinRoot.of defQuad p1 + AdjoinRoot.of defQuad q1 * aw) *
          (AdjoinRoot.of defQuad p2 + AdjoinRoot.of defQuad q2 * aw) =
          AdjoinRoot.of defQuad (p1 * p2 + q1 * q2 * baseCubic) +
            AdjoinRoot.of defQuad (p1 * q2 + q1 * p2) * aw := by
        simp only [map_add, map_mul, ← aw_sq]; ring
      rw [← hmul, ← ha, ← hb, hab]
    obtain ⟨h0, h1⟩ := aring_of_add_eq_zero hexp
    by_cases hq1 : q1 = 0
    · by_cases hp1 : p1 = 0
      · left; rw [ha, hp1, hq1]; simp
      · right
        have hp2 : p2 = 0 := (mul_eq_zero.mp (by simpa [hq1] using h0)).resolve_left hp1
        have hq2 : q2 = 0 := (mul_eq_zero.mp (by simpa [hq1] using h1)).resolve_left hp1
        rw [hb, hp2, hq2]; simp
    · have hp2_factor : p2 * (p1 ^ 2 - q1 ^ 2 * baseCubic) = 0 := by
        linear_combination p1 * h0 - q1 * baseCubic * h1
      have hp2 : p2 = 0 :=
        (mul_eq_zero.mp hp2_factor).resolve_right (sub_ne_zero.mpr (no_baseCubic_rat_sq hq1))
      have hc0 : baseCubic ≠ 0 := fun h => baseCubic_not_sq 0 (by simp [h])
      have hq2 : q2 = 0 := by
        simp [hp2] at h0
        exact (h0.resolve_right hc0).resolve_left hq1
      right; rw [hb, hp2, hq2]; simp⟩
  exact NoZeroDivisors.to_isDomain ARing

lemma aw_ne_zero : aw ≠ 0 := fun h =>
  one_ne_zero (aring_of_add_eq_zero (show AdjoinRoot.of defQuad 0 + AdjoinRoot.of defQuad 1 * aw = 0
    by simp [h])).2

/-- Coordinate ring `RRing = ARing[w⁻¹]` of the counterexample surface `X = Spec RRing`. -/
noncomputable abbrev RRing : Type := Localization.Away aw

instance instIsDomainRRing : IsDomain RRing :=
  IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero aw_ne_zero))

noncomputable def rx : RRing := algebraMap ARing RRing ax
noncomputable def ry : RRing := algebraMap ARing RRing ay
noncomputable def rw0 : RRing := algebraMap ARing RRing aw
noncomputable def rZ : RRing := rx * ry + algebraMap ℂ RRing 2

lemma rw0_isUnit : IsUnit rw0 := IsLocalization.Away.algebraMap_isUnit aw

lemma rw0_sq : rw0 ^ 2 = rZ ^ 3 - rZ := by
  dsimp only [rw0, rZ, rx, ry, ax, ay]
  have h2 : algebraMap ℂ RRing 2 =
      algebraMap ARing RRing (AdjoinRoot.of defQuad (MvPolynomial.C 2)) :=
    rfl
  rw [h2, ← map_pow, aw_sq]
  simp only [baseCubic, map_sub, map_pow, map_add, map_mul]

/-- Universal evaluation of `RRing` into any `ℂ`-algebra `B` given `(bx, by, bw)` with `bw` a unit
and `bw ^ 2 = (bx * by + 2) ^ 3 - (bx * by + 2)`. -/
noncomputable def rringLift {B : Type*} [CommRing B] [Algebra ℂ B]
    (bx by0 : B) (bw : Bˣ)
    (hrel : (bw : B) ^ 2 = (bx * by0 + algebraMap ℂ B 2) ^ 3 - (bx * by0 + algebraMap ℂ B 2)) :
    RRing →ₐ[ℂ] B :=
  let fBase : BaseP →ₐ[ℂ] B := MvPolynomial.aeval ![bx, by0]
  let fA : ARing →+* B := AdjoinRoot.lift fBase.toRingHom (bw : B) (by
    simp only [defQuad, eval₂_sub, eval₂_X_pow, eval₂_C]
    have hf : fBase baseCubic =
        (bx * by0 + algebraMap ℂ B 2) ^ 3 - (bx * by0 + algebraMap ℂ B 2) := by
      simp [fBase, baseCubic, Algebra.algebraMap_eq_smul_one]
    exact sub_eq_zero.mpr (hrel.trans hf.symm))
  let fR : RRing →+* B :=
    IsLocalization.lift (M := Submonoid.powers aw) (g := fA) (by
      rintro ⟨_, k, rfl⟩
      have hk : fA (aw ^ k) = (bw : B) ^ k := by rw [map_pow]; simp [fA, aw]
      rw [hk]; exact bw.isUnit.pow k)
  { toRingHom := fR
    commutes' := fun c => by
      change fR (algebraMap ARing RRing (AdjoinRoot.of defQuad (MvPolynomial.C c))) = _
      rw [IsLocalization.lift_eq (M := Submonoid.powers aw)]
      simp [fA, fBase] }

lemma rringLift_rx {B : Type*} [CommRing B] [Algebra ℂ B] (bx by0 : B) (bw : Bˣ) (hrel) :
    rringLift bx by0 bw hrel rx = bx := by
  dsimp only [rringLift, rx]
  change IsLocalization.lift (M := Submonoid.powers aw) _ (algebraMap ARing RRing ax) = bx
  rw [IsLocalization.lift_eq (M := Submonoid.powers aw)]; simp [ax]

lemma rringLift_ry {B : Type*} [CommRing B] [Algebra ℂ B] (bx by0 : B) (bw : Bˣ) (hrel) :
    rringLift bx by0 bw hrel ry = by0 := by
  dsimp only [rringLift, ry]
  change IsLocalization.lift (M := Submonoid.powers aw) _ (algebraMap ARing RRing ay) = by0
  rw [IsLocalization.lift_eq (M := Submonoid.powers aw)]; simp [ay]

lemma rringLift_rw0 {B : Type*} [CommRing B] [Algebra ℂ B] (bx by0 : B) (bw : Bˣ) (hrel) :
    rringLift bx by0 bw hrel rw0 = (bw : B) := by
  dsimp only [rringLift, rw0]
  change IsLocalization.lift (M := Submonoid.powers aw) _ (algebraMap ARing RRing aw) = (bw : B)
  rw [IsLocalization.lift_eq (M := Submonoid.powers aw)]; simp [aw]

lemma rring_algHom_ext {B : Type*} [CommRing B] [Algebra ℂ B] {f g : RRing →ₐ[ℂ] B}
    (hx : f rx = g rx) (hy : f ry = g ry) (hw : f rw0 = g rw0) : f = g := by
  apply AlgHom.coe_ringHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers aw) ?_
  have hbase : (f.toRingHom.comp (algebraMap ARing RRing)).comp (AdjoinRoot.of defQuad) =
      (g.toRingHom.comp (algebraMap ARing RRing)).comp (AdjoinRoot.of defQuad) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact (f.commutes c).trans (g.commutes c).symm
    · fin_cases i
      · exact hx
      · exact hy
  refine AdjoinRoot.ringHom_ext ?_ hw
  exact hbase

lemma rZ_ne_const (c : ℂ) : rZ ≠ algebraMap ℂ RRing c := by
  intro heq
  obtain ⟨s6, hs6⟩ := IsAlgClosed.exists_pow_nat_eq (6 : ℂ) (show 0 < 2 by omega)
  have hs6_ne : s6 ≠ 0 := by rintro rfl; norm_num at hs6
  let p0 : RRing →ₐ[ℂ] ℂ := rringLift 0 0 (Units.mk0 s6 hs6_ne) (by simp [hs6]; norm_num)
  obtain ⟨s24, hs24⟩ := IsAlgClosed.exists_pow_nat_eq (24 : ℂ) (show 0 < 2 by omega)
  have hs24_ne : s24 ≠ 0 := by rintro rfl; norm_num at hs24
  let p1 : RRing →ₐ[ℂ] ℂ := rringLift 1 1 (Units.mk0 s24 hs24_ne) (by simp [hs24]; norm_num)
  have hc0 : c = 2 := by
    have h := congr_arg p0 heq
    simp [rZ, p0, rringLift_rx, rringLift_ry] at h; exact h.symm
  have hc1 : c = 3 := by
    have h := congr_arg p1 heq
    simp [rZ, p1, rringLift_rx, rringLift_ry] at h
    linear_combination -h
  norm_num [hc0] at hc1

/-- `RRing` has Krull dimension `2`. -/
lemma ringKrullDim_RRing : ringKrullDim RRing = 2 := by
  have : Module.Finite BaseP ARing := (AdjoinRoot.powerBasis' defQuad_monic).finite
  have : Algebra.IsIntegral BaseP ARing := inferInstance
  have hdimA : ringKrullDim ARing ≤ 2 := by
    have hdimB : ringKrullDim BaseP = 2 := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        Nat.card_fin]; simp
    rw [← hdimB]
    exact Order.krullDim_le_of_strictMono
      (fun p : PrimeSpectrum ARing =>
        (⟨Ideal.comap (algebraMap BaseP ARing) p.asIdeal, p.isPrime.comap _⟩ :
          PrimeSpectrum BaseP))
      (fun p q hpq => lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun heq => hpq.ne
        (PrimeSpectrum.ext (le_antisymm hpq.le fun x hxq => by
          have hcomap : Ideal.comap (AdjoinRoot.of defQuad) p.asIdeal =
              Ideal.comap (AdjoinRoot.of defQuad) q.asIdeal :=
            congr_arg PrimeSpectrum.asIdeal heq
          obtain ⟨⟨a, b⟩, hx, -⟩ := aring_decomp x
          let y : ARing := AdjoinRoot.of defQuad a - AdjoinRoot.of defQuad b * aw
          have hxy : x * y = AdjoinRoot.of defQuad (a ^ 2 - b ^ 2 * baseCubic) := by
            rw [hx]; simp only [y, map_sub, map_pow, map_mul, ← aw_sq]; ring
          have hxyp : x * y ∈ p.asIdeal := by
            rw [hxy]
            change a ^ 2 - b ^ 2 * baseCubic ∈ Ideal.comap (AdjoinRoot.of defQuad) p.asIdeal
            rw [hcomap]
            change AdjoinRoot.of defQuad (a ^ 2 - b ^ 2 * baseCubic) ∈ q.asIdeal
            rw [← hxy]; exact q.asIdeal.mul_mem_right y hxq
          rcases p.isPrime.mem_or_mem hxyp with hxp | hyp
          · exact hxp
          · have hsum : x + y = AdjoinRoot.of defQuad (2 * a) := by
              rw [hx]; simp only [y, map_mul, map_ofNat]; ring
            have hsump : x + y ∈ p.asIdeal := by
              rw [hsum]; change 2 * a ∈ Ideal.comap (AdjoinRoot.of defQuad) p.asIdeal
              rw [hcomap]; change AdjoinRoot.of defQuad (2 * a) ∈ q.asIdeal
              rw [← hsum]; exact q.asIdeal.add_mem hxq (hpq.le hyp)
            have hsub := p.asIdeal.sub_mem hsump hyp
            rwa [add_sub_cancel_right] at hsub)))
  have hle : ringKrullDim RRing ≤ 2 := by
    refine le_trans ?_ hdimA
    exact Order.krullDim_le_of_strictMono
      (fun p : PrimeSpectrum RRing =>
        (⟨Ideal.comap (algebraMap ARing RRing) p.asIdeal, p.isPrime.comap _⟩ :
          PrimeSpectrum ARing))
      (fun p q hpq => lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun heq => hpq.ne
        (PrimeSpectrum.ext (by
          have h1 : Ideal.map (algebraMap ARing RRing)
              (Ideal.under ARing p.asIdeal) =
            Ideal.map (algebraMap ARing RRing)
              (Ideal.under ARing q.asIdeal) :=
            congr_arg (Ideal.map (algebraMap ARing RRing)) (congr_arg PrimeSpectrum.asIdeal heq)
          rwa [IsLocalization.map_under (Submonoid.powers aw) RRing,
            IsLocalization.map_under (Submonoid.powers aw) RRing] at h1)))
  have hge : (2 : WithBot ℕ∞) ≤ ringKrullDim RRing := by
    obtain ⟨s6, hs6⟩ := IsAlgClosed.exists_pow_nat_eq (6 : ℂ) (show 0 < 2 by omega)
    have hs6_ne : s6 ≠ 0 := by rintro rfl; norm_num at hs6
    let u6 : (Polynomial ℂ)ˣ :=
      { val := C s6
        inv := C s6⁻¹
        val_inv := by rw [← C_mul, mul_inv_cancel₀ hs6_ne, C_1]
        inv_val := by rw [← C_mul, inv_mul_cancel₀ hs6_ne, C_1] }
    let φ1 : RRing →ₐ[ℂ] Polynomial ℂ :=
      rringLift 0 Polynomial.X u6 (by
        change C s6 ^ 2 = _
        rw [← C_pow, hs6]
        simp only [zero_mul, zero_add]
        change C (6 : ℂ) = C (2 : ℂ) ^ 3 - C (2 : ℂ)
        rw [← C_pow, ← C_sub]; norm_num)
    let φ2 : RRing →ₐ[ℂ] ℂ :=
      rringLift 0 0 (Units.mk0 s6 hs6_ne) (by simp [hs6]; norm_num)
    let q0 : PrimeSpectrum RRing := ⟨⊥, Ideal.isPrime_bot⟩
    let q1 : PrimeSpectrum RRing := ⟨RingHom.ker φ1.toRingHom, RingHom.ker_isPrime _⟩
    let q2 : PrimeSpectrum RRing := ⟨RingHom.ker φ2.toRingHom, RingHom.ker_isPrime _⟩
    have h01 : q0 < q1 := lt_of_le_of_ne bot_le fun h => by
      have hx1 : rx ∈ q1.asIdeal := by change φ1 rx = 0; simp [φ1, rringLift_rx]
      rw [← h] at hx1
      have hrx0 : rx = 0 := hx1
      obtain ⟨s24, hs24⟩ := IsAlgClosed.exists_pow_nat_eq (24 : ℂ) (show 0 < 2 by omega)
      have hs24_ne : s24 ≠ 0 := by rintro rfl; norm_num at hs24
      let φx : RRing →ₐ[ℂ] ℂ := rringLift 1 1 (Units.mk0 s24 hs24_ne) (by simp [hs24]; norm_num)
      have := congr_arg φx hrx0
      simp [φx, rringLift_rx] at this
    have h12 : q1 < q2 := by
      have hsub : q1 ≤ q2 := by
        intro r hr
        let ev0A : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval 0
        have hcomp : ev0A.comp φ1 = φ2 :=
          rring_algHom_ext
            (by change (φ1 rx).eval 0 = φ2 rx; simp [φ1, φ2, rringLift_rx])
            (by change (φ1 ry).eval 0 = φ2 ry; simp [φ1, φ2, rringLift_ry])
            (by change (φ1 rw0).eval 0 = φ2 rw0; simp [u6, φ1, φ2, rringLift_rw0])
        change φ2 r = 0
        rw [← AlgHom.congr_fun hcomp r]
        change (φ1 r).eval 0 = 0
        have hr' : φ1 r = 0 := hr
        rw [hr', eval_zero]
      refine lt_of_le_of_ne hsub fun h => ?_
      have hy2 : ry ∈ q2.asIdeal := by change φ2 ry = 0; simp [φ2, rringLift_ry]
      rw [← h] at hy2
      have hy1 : φ1 ry = 0 := hy2
      simp [φ1, rringLift_ry] at hy1
    let ch : LTSeries (PrimeSpectrum RRing) :=
      { length := 2
        toFun := ![q0, q1, q2]
        step := fun i => by fin_cases i; exact h01; exact h12 }
    exact le_iSup (fun s : LTSeries (PrimeSpectrum RRing) => (s.length : WithBot ℕ∞)) ch
  exact le_antisymm hle hge

/-- `RRing` is a finite-type, smooth `ℂ`-algebra (standard smooth of relative dimension `2`). -/
instance instFiniteTypeRRing : Algebra.FiniteType ℂ RRing := by
  obtain ⟨uw, huw⟩ := rw0_isUnit
  refine Algebra.FiniteType.of_surjective
    (MvPolynomial.aeval ![rx, ry, rw0, ((uw⁻¹ : RRingˣ) : RRing)] :
      MvPolynomial (Fin 4) ℂ →ₐ[ℂ] RRing) fun r => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers aw) r
  obtain ⟨k, hsk⟩ := s.2
  obtain ⟨⟨p, q⟩, ha, -⟩ := aring_decomp a
  let liftB : BaseP →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
  refine ⟨(liftB p + liftB q * MvPolynomial.X 2) * MvPolynomial.X 3 ^ k, ?_⟩
  have hB_hom :
      (MvPolynomial.aeval ![rx, ry, rw0, ((uw⁻¹ : RRingˣ) : RRing)]).toRingHom.comp
        liftB.toRingHom = (algebraMap ARing RRing).comp (AdjoinRoot.of defQuad) :=
    MvPolynomial.ringHom_ext
      (fun c => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, liftB,
          MvPolynomial.aeval_C, AlgHom.commutes]
        rfl)
      (fun i => by
        fin_cases i <;>
          simp [liftB, rx, ry, ax, ay])
  have hB : ∀ g : BaseP, MvPolynomial.aeval ![rx, ry, rw0, ((uw⁻¹ : RRingˣ) : RRing)] (liftB g) =
      algebraMap ARing RRing (AdjoinRoot.of defQuad g) :=
    fun g => RingHom.congr_fun hB_hom g
  simp only [map_mul, map_add, map_pow, hB, MvPolynomial.aeval_X]
  change (algebraMap ARing RRing (AdjoinRoot.of defQuad p) +
      algebraMap ARing RRing (AdjoinRoot.of defQuad q) * rw0) *
      ((uw⁻¹ : RRingˣ) : RRing) ^ k = _
  apply (uw.isUnit.pow k).mul_right_cancel
  have hinv : ((uw⁻¹ : RRingˣ) : RRing) ^ k * (uw : RRing) ^ k = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  have hspec : IsLocalization.mk' RRing a s * (uw : RRing) ^ k = algebraMap ARing RRing a := by
    rw [huw]; dsimp only [rw0]; rw [← map_pow, show aw ^ k = (s : ARing) from hsk]
    exact IsLocalization.mk'_spec RRing a s
  rw [mul_assoc, hinv, mul_one, hspec, ha, map_add, map_mul]; rfl

lemma isStandardSmooth_baseP_RRing : Algebra.IsStandardSmoothOfRelativeDimension 0 BaseP RRing := by
  obtain ⟨uw, huw⟩ := rw0_isUnit
  have hsurj : ∀ r : RRing, ∃ P : MvPolynomial (Fin 2) BaseP,
      MvPolynomial.aeval ![rw0, ((uw⁻¹ : RRingˣ) : RRing)] P = r := fun r => by
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers aw) r
    obtain ⟨k, hsk⟩ := s.2
    obtain ⟨⟨p, q⟩, ha, -⟩ := aring_decomp a
    refine ⟨(MvPolynomial.C p + MvPolynomial.C q * MvPolynomial.X 0) *
        MvPolynomial.X 1 ^ k, ?_⟩
    simp only [map_mul, map_add, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hinv : ((uw⁻¹ : RRingˣ) : RRing) ^ k * rw0 ^ k = 1 := by
      rw [← mul_pow, ← huw, Units.inv_mul, one_pow]
    apply (uw.isUnit.pow k).mul_right_cancel
    have huwk : (uw : RRing) ^ k = rw0 ^ k := by rw [huw]
    have hspec : IsLocalization.mk' RRing a s * rw0 ^ k = algebraMap ARing RRing a := by
      dsimp only [rw0]; rw [← map_pow, show aw ^ k = (s : ARing) from hsk]
      exact IsLocalization.mk'_spec RRing a s
    rw [huwk, mul_assoc, hinv, mul_one, hspec, ha, map_add, map_mul]; rfl
  let r0 : MvPolynomial (Fin 2) BaseP := MvPolynomial.X 0 ^ 2 - MvPolynomial.C baseCubic
  let r1 : MvPolynomial (Fin 2) BaseP := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
  have hker : Ideal.span (Set.range ![r0, r1]) =
      RingHom.ker
        (MvPolynomial.aeval (R := BaseP) ![rw0, ((uw⁻¹ : RRingˣ) : RRing)]).toRingHom := by
    let I : Ideal (MvPolynomial (Fin 2) BaseP) := Ideal.span (Set.range ![r0, r1])
    have hr0 : r0 ∈ I := Ideal.subset_span ⟨0, rfl⟩
    have hr1 : r1 ∈ I := Ideal.subset_span ⟨1, rfl⟩
    ext P
    change P ∈ I ↔ MvPolynomial.aeval ![rw0, ((uw⁻¹ : RRingˣ) : RRing)] P = 0
    refine ⟨?_, fun hP => ?_⟩
    · intro hP
      exact Submodule.span_induction (p := fun Q _ =>
          MvPolynomial.aeval ![rw0, ((uw⁻¹ : RRingˣ) : RRing)] Q = 0)
        (by rintro _ ⟨i, rfl⟩
            fin_cases i
            · show MvPolynomial.aeval ![rw0, ((uw⁻¹ : RRingˣ) : RRing)] r0 = 0
              simp only [r0, map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
                Matrix.cons_val_zero]
              dsimp only [rw0]; rw [← map_pow, aw_sq]; exact sub_self _
            · show MvPolynomial.aeval ![rw0, ((uw⁻¹ : RRingˣ) : RRing)] r1 = 0
              simp only [r1, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              change rw0 * ((uw⁻¹ : RRingˣ) : RRing) - 1 = 0
              rw [← huw, Units.mul_inv, sub_self])
        (map_zero _)
        (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun r _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hP
    · let Q := MvPolynomial (Fin 2) BaseP ⧸ I
      let mkQ := Ideal.Quotient.mk I
      have h1Q : mkQ (MvPolynomial.X 0) * mkQ (MvPolynomial.X 1) = 1 := by
        rw [← map_mul, ← sub_eq_zero, ← map_one mkQ, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hr1
      have hq_unit : IsUnit (mkQ (MvPolynomial.X 0)) :=
        ⟨⟨mkQ (MvPolynomial.X 0), mkQ (MvPolynomial.X 1), h1Q,
          by rw [mul_comm (mkQ (MvPolynomial.X 1)), h1Q]⟩, rfl⟩
      let toQA : ARing →+* Q :=
        AdjoinRoot.lift (algebraMap BaseP Q) (mkQ (MvPolynomial.X 0)) (by
          simp only [defQuad, eval₂_sub, eval₂_X_pow, eval₂_C]
          change mkQ (MvPolynomial.X 0) ^ 2 - mkQ (MvPolynomial.C baseCubic) = 0
          rw [← map_pow, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hr0)
      let toQR : RRing →+* Q :=
        IsLocalization.lift (M := Submonoid.powers aw) (g := toQA) (by
          rintro ⟨_, k, rfl⟩
          change IsUnit (toQA (aw ^ k))
          rw [map_pow, show toQA aw = mkQ (MvPolynomial.X 0) by simp [toQA, aw]]
          exact hq_unit.pow k)
      have htoQR : ∀ a : ARing, toQR (algebraMap ARing RRing a) = toQA a :=
        fun a => IsLocalization.lift_eq (M := Submonoid.powers aw) _ a
      have hcomp :
          toQR.comp (MvPolynomial.aeval ![rw0, ((uw⁻¹ : RRingˣ) : RRing)]).toRingHom = mkQ := by
        refine MvPolynomial.ringHom_ext (fun p => ?_) (fun i => ?_)
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.aeval_C]
          change toQR (algebraMap ARing RRing (AdjoinRoot.of defQuad p)) = _
          rw [htoQR]; simp [toQA]; rfl
        · fin_cases i
          · simp only [Fin.zero_eta, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
              AlgHom.coe_toRingHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, rw0, htoQR]
            simp [toQA, aw]
          · simp only [Fin.mk_one, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
              AlgHom.coe_toRingHom, MvPolynomial.aeval_X, Matrix.cons_val_one]
            apply hq_unit.mul_left_cancel
            have hwQ : mkQ (MvPolynomial.X 0) = toQR rw0 := by
              dsimp only [rw0]; rw [htoQR]; simp [toQA, aw]
            have hmul1 : rw0 * ![((uw⁻¹ : RRingˣ) : RRing)] 0 = 1 := by
              change rw0 * ((uw⁻¹ : RRingˣ) : RRing) = 1
              rw [← huw, Units.mul_inv]
            rw [h1Q, hwQ, ← map_mul, hmul1, map_one]
      have h0 := RingHom.congr_fun hcomp P
      change toQR (MvPolynomial.aeval _ P) = mkQ P at h0
      rw [hP, map_zero] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0.symm
  let pres : Algebra.PreSubmersivePresentation BaseP RRing (Fin 2) (Fin 2) :=
    { val := ![rw0, ((uw⁻¹ : RRingˣ) : RRing)]
      σ' := fun r => (hsurj r).choose
      aeval_val_σ' := fun r => (hsurj r).choose_spec
      map := id
      map_inj := Function.injective_id
      relation := ![r0, r1]
      algebraMap_eq := rfl
      span_range_relation_eq_ker := by
        ext P; exact SetLike.ext_iff.mp hker P }
  have hjac : IsUnit pres.jacobian := by
    let evP : MvPolynomial (Fin 2) BaseP →ₐ[BaseP] RRing :=
      MvPolynomial.aeval ![rw0, ((uw⁻¹ : RRingˣ) : RRing)]
    have hjm : ∀ i j : Fin 2, pres.jacobiMatrix i j =
        MvPolynomial.pderiv i (![r0, r1] j) := fun i j => by
      simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, pres]
    have hd00 : evP (MvPolynomial.pderiv 0 r0) = (2 : RRing) * rw0 := by
      simp [r0, evP]
    have hd10 : evP (MvPolynomial.pderiv 1 r0) = 0 := by
      have hne : (0 : Fin 2) ≠ 1 := by omega
      simp [r0, MvPolynomial.pderiv_X, hne]
    have hd11 : evP (MvPolynomial.pderiv 1 r1) = rw0 := by
      have hne : (0 : Fin 2) ≠ 1 := by omega
      simp [r1, MvPolynomial.pderiv_X, hne, evP]
    have hdet : evP pres.jacobiMatrix.det = (2 : RRing) * rw0 ^ 2 := by
      rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, hjm 0 0, hjm 0 1, hjm 1 0, hjm 1 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd00, hd10, hd11]
      ring
    have hj : pres.jacobian = (2 : RRing) * rw0 ^ 2 := by
      rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
      exact hdet
    rw [hj]
    have h2u : IsUnit (2 : RRing) := by
      have h := (isUnit_iff_ne_zero.mpr (two_ne_zero' ℂ)).map (algebraMap ℂ RRing)
      rwa [map_ofNat] at h
    exact h2u.mul (rw0_isUnit.pow 2)
  exact ⟨Fin 2, Fin 2, inferInstance, inferInstance, { pres with jacobian_isUnit := hjac },
    by simp [Algebra.Presentation.dimension]⟩

lemma smooth_baseP : Algebra.Smooth ℂ BaseP := by
  let basePres : Algebra.SubmersivePresentation ℂ BaseP (Fin 2) Empty :=
    { val := MvPolynomial.X
      σ' := id
      aeval_val_σ' := fun P => MvPolynomial.aeval_X_left_apply P
      algebraMap_eq := by rfl
      relation := Empty.elim
      span_range_relation_eq_ker := by
        ext P
        simp only [Set.range_eq_empty, Ideal.span_empty, Submodule.mem_bot]
        exact ⟨fun h => by rw [h]; exact Ideal.zero_mem _, fun h => by
          have h1 : MvPolynomial.aeval (R := ℂ) (MvPolynomial.X : Fin 2 → BaseP) P = 0 := h
          rwa [MvPolynomial.aeval_X_left_apply] at h1⟩
      map := Empty.elim
      map_inj := fun x => x.elim
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
          Matrix.det_isEmpty, map_one]
        exact isUnit_one }
  have : Algebra.IsStandardSmooth ℂ BaseP :=
    ⟨Fin 2, Empty, inferInstance, inferInstance, ⟨basePres⟩⟩
  exact inferInstance

lemma smooth_RRing : Algebra.Smooth ℂ RRing := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 BaseP RRing :=
    isStandardSmooth_baseP_RRing
  have : Algebra.IsStandardSmooth BaseP RRing :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 0
  have : Algebra.Smooth BaseP RRing := inferInstance
  have : Algebra.Smooth ℂ BaseP := smooth_baseP
  exact Algebra.Smooth.comp ℂ BaseP RRing

/-- The counterexample scheme `X = Spec RRing` and projection `xProj : X ⟶ Spec ℂ`. -/
noncomputable abbrev xScheme : Scheme := Spec (CommRingCat.of RRing)

noncomputable abbrev xProj : xScheme ⟶ specC :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ RRing))

lemma isVariety_xScheme : IsVarietyOverC xScheme xProj := by
  refine ⟨?_, ?_, inferInstance, inferInstance⟩
  · have : IsDomain Γ(xScheme, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of RRing)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain RRing
    exact isIntegral_of_isAffine_of_isDomain xScheme
  · rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr instFiniteTypeRRing

lemma connected_xScheme : ConnectedSpace xScheme := by
  have : IsIntegral xScheme := isVariety_xScheme.1
  exact inferInstance

lemma smooth_xProj : Smooth xProj := by
  have hs : Algebra.Smooth ℂ RRing := smooth_RRing
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr hs

lemma dim_xScheme : topologicalKrullDim xScheme = ((2 * 1 : ℕ) : WithBot ℕ∞) := by
  change topologicalKrullDim (PrimeSpectrum RRing) = 2
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_RRing]

/-- Any affine scheme is projective over its affinization (via `N = 0`, `ℙ⁰_A ≅ Spec A`). -/
lemma isProjectiveOverAffinization_xScheme : IsProjectiveOverAffinization xScheme := by
  let A : CommRingCat := Γ(xScheme, ⊤)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) A
  let _ : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  let t0 : MvPolynomial (Fin 1) A := MvPolynomial.X 0
  have ht0_mem : t0 ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X A (0 : Fin 1)
  have htop : (ProjectiveSpectrum.basicOpen 𝒜 t0 : (projSpaceOver A 0).Opens) = ⊤ := by
    ext p; simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    change t0 ∉ p.asHomogeneousIdeal.toIdeal
    intro ht0
    refine p.not_irrelevant_le fun f hf => ?_
    have hf0 : MvPolynomial.coeff 0 f = 0 := by
      classical
      have h1 : (DirectSum.decompose 𝒜 f 0 : MvPolynomial (Fin 1) A) = 0 :=
        (HomogeneousIdeal.mem_irrelevant_iff 𝒜 f).mp hf
      have hsum : f = ∑ i ∈ (DirectSum.decompose 𝒜 f).support,
          (DirectSum.decompose 𝒜 f i : MvPolynomial (Fin 1) A) :=
        (DirectSum.sum_support_decompose 𝒜 f).symm
      conv_lhs => rw [hsum]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = 0
      · subst hi; rw [h1, MvPolynomial.coeff_zero]
      · by_contra hne
        have hdeg := (DirectSum.decompose 𝒜 f i).2 hne
        simp only [Finsupp.weight_apply, Finsupp.sum_zero_index] at hdeg
        exact hi hdeg.symm
    have hdvd : t0 ∣ f := by
      classical
      refine ⟨∑ d ∈ f.support, MvPolynomial.monomial (d - Finsupp.single 0 1) (f.coeff d), ?_⟩
      have hsum : f = ∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d) := f.as_sum
      refine (hsum.trans (Finset.sum_congr rfl fun d hd => ?_).symm).trans
        (Finset.mul_sum _ _ _).symm
      have hd0 : d 0 ≠ 0 := fun h0 => by
        have hdz : d = 0 := Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact h0
        exact (MvPolynomial.mem_support_iff.mp hd) (hdz ▸ hf0)
      have ht0m : t0 = MvPolynomial.monomial (Finsupp.single 0 1) (1 : A) := rfl
      rw [ht0m, MvPolynomial.monomial_mul, one_mul]
      refine congr_arg (fun e => MvPolynomial.monomial e (f.coeff d)) (Finsupp.ext fun i => ?_)
      rw [Subsingleton.elim i 0]; simp; omega
    rcases hdvd with ⟨g, rfl⟩
    exact p.asHomogeneousIdeal.toIdeal.mul_mem_right g ht0
  let U0 : (Proj 𝒜).Opens := ProjectiveSpectrum.basicOpen 𝒜 t0
  have htop' : U0 = (⊤ : (Proj 𝒜).Opens) := htop
  let away : Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 t0)) ⟶ Proj 𝒜 :=
    Proj.awayι 𝒜 t0 ht0_mem Nat.one_pos
  have : IsIso away := by
    let eSpec : U0.toScheme ≅ Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 t0)) :=
      Proj.basicOpenIsoSpec 𝒜 t0 ht0_mem Nat.one_pos
    have : IsIso U0.ι := by
      have hι' : U0.ι = ((Proj 𝒜).isoOfEq htop').hom ≫ (Proj 𝒜).topIso.hom :=
        (Scheme.isoOfEq_hom_ι (Proj 𝒜) htop').symm
      rw [hι']; infer_instance
    change IsIso (eSpec.inv ≫ U0.ι)
    infer_instance
  let a0Hom : CommRingCat.of A ⟶ CommRingCat.of (𝒜 0) :=
    CommRingCat.ofHom (algebraMap A (𝒜 0))
  let f : Proj 𝒜 ⟶ Spec A := Proj.toSpecZero 𝒜 ≫ Spec.map a0Hom
  let aToAway : A →+* HomogeneousLocalization.Away 𝒜 t0 :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers t0)).comp (algebraMap A (𝒜 0))
  have hgf : away ≫ f = Spec.map (CommRingCat.ofHom aToAway) := by
    dsimp only [f, a0Hom]
    rw [← Category.assoc, Proj.awayι_toSpecZero 𝒜 t0 ht0_mem Nat.one_pos, ← Spec.map_comp]
    rfl
  have : IsIso f := by
    have hbijA : Function.Bijective aToAway := by
      let ev1 : MvPolynomial (Fin 1) A →+* A := (MvPolynomial.eval (fun _ => (1 : A)))
      have hev_pow : ∀ x : MvPolynomial (Fin 1) A, x ∈ Submonoid.powers t0 → ev1 x = 1 := by
        rintro _ ⟨k, rfl⟩; simp [ev1, t0]
      let awayInv : HomogeneousLocalization.Away 𝒜 t0 → A := fun z =>
        Quotient.liftOn' z (fun nd => ev1 nd.num.1) fun u v huv => by
          have hval : (HomogeneousLocalization.mk u).val = (HomogeneousLocalization.mk v).val :=
            congr_arg HomogeneousLocalization.val
              (show HomogeneousLocalization.mk u = HomogeneousLocalization.mk v from
                Quotient.sound' huv)
          rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
            Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
          obtain ⟨⟨c, hc⟩, hceq⟩ := hval
          have he := congr_arg ev1 hceq
          simpa only [map_mul, hev_pow c hc, hev_pow u.den.1 u.den_mem,
            hev_pow v.den.1 v.den_mem, mul_one, one_mul] using he
      have hhom_eq : ∀ (m : ℕ) (g : MvPolynomial (Fin 1) A), g ∈ 𝒜 m →
          g = MvPolynomial.C (ev1 g) * t0 ^ m := fun m g hg => by
        classical
        have hsupp : ∀ d ∈ g.support, d = Finsupp.single 0 m := fun d hd => by
          have hsum := hg (MvPolynomial.mem_support_iff.mp hd)
          refine Finsupp.ext fun i => ?_
          rw [Subsingleton.elim i 0]
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hsum
        have hev : ev1 g = g.coeff (Finsupp.single 0 m) := by
          change MvPolynomial.eval (fun _ => (1 : A)) g = _
          rw [MvPolynomial.eval_eq']
          by_cases hm : Finsupp.single 0 m ∈ g.support
          · rw [Finset.sum_eq_single (Finsupp.single 0 m)
              (fun d hd hne => (hne (hsupp d hd)).elim) (fun h => (h hm).elim)]; simp
          · rw [Finset.sum_eq_zero fun d hd => (hm (hsupp d hd ▸ hd)).elim,
              MvPolynomial.notMem_support_iff.mp hm]
        rw [hev]; ext d
        have hrhs : MvPolynomial.C (g.coeff (Finsupp.single 0 m)) * t0 ^ m =
            MvPolynomial.monomial (Finsupp.single 0 m) (g.coeff (Finsupp.single 0 m)) :=
          MvPolynomial.C_mul_X_pow_eq_monomial
        rw [hrhs, MvPolynomial.coeff_monomial]
        by_cases hd : d = Finsupp.single 0 m
        · subst hd; rw [if_pos rfl]
        · rw [if_neg (Ne.symm hd)]
          exact MvPolynomial.notMem_support_iff.mp fun hmem => hd (hsupp d hmem)
      have haToAway : ∀ a : A, (aToAway a).val =
          Localization.mk (MvPolynomial.C a) 1 := fun _ => rfl
      refine Function.bijective_iff_has_inverse.mpr ⟨awayInv, fun a => ?_, fun z => ?_⟩
      · change ev1 (MvPolynomial.C a) = a; simp [ev1]
      · refine Quotient.inductionOn' z fun nd => ?_
        change aToAway (ev1 nd.num.1) = HomogeneousLocalization.mk nd
        apply HomogeneousLocalization.val_injective
        rw [haToAway (ev1 nd.num.1), HomogeneousLocalization.val_mk,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨⟨1, (Submonoid.powers t0).one_mem⟩, ?_⟩
        change (1 : MvPolynomial (Fin 1) A) * (nd.den.1 * MvPolynomial.C (ev1 nd.num.1)) =
          1 * (1 * nd.num.1)
        rw [one_mul, one_mul, one_mul]
        by_cases h10 : (1 : A) = 0
        · have : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
          exact Subsingleton.elim _ _
        · obtain ⟨k, hk⟩ := nd.den_mem
          have htk_ne : MvPolynomial.coeff (Finsupp.single 0 k) (t0 ^ k) ≠ 0 := by
            have htk : ∀ m : ℕ, t0 ^ m = MvPolynomial.monomial (Finsupp.single 0 m) (1 : A) := by
              intro m; induction m with
              | zero => simp [MvPolynomial.monomial_zero']
              | succ m ih =>
                rw [pow_succ, ih]
                have ht0m : t0 = MvPolynomial.monomial (Finsupp.single 0 1) (1 : A) := rfl
                rw [ht0m, MvPolynomial.monomial_mul, one_mul, Finsupp.single_add]
            rw [htk k, MvPolynomial.coeff_monomial, if_pos rfl]; exact h10
          have hk_eq : k = nd.deg := by
            have hden : nd.den.1 = t0 ^ k := hk.symm
            have hsum := nd.den.2 (by rw [hden]; exact htk_ne)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hsum
          have hden' : nd.den.1 = t0 ^ nd.deg := by rw [← hk, hk_eq]
          rw [hden', mul_comm, ← hhom_eq nd.deg nd.num.1 nd.num.2]
    have : IsIso (CommRingCat.ofHom aToAway) :=
      (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom aToAway)).mpr hbijA
    have : IsIso (away ≫ f) := by rw [hgf]; infer_instance
    have hf_eq : f = inv away ≫ (away ≫ f) := by
      rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    rw [hf_eq]; infer_instance
  have hfin : IsIso (projSpaceToSpec A 0) := this
  exact ⟨0, xScheme.toSpecΓ ≫ inv (projSpaceToSpec A 0), inferInstance, by simp⟩

/-! ### Free rank-2 Kähler differentials `Ω¹_{B/ℂ}` and symplectic `2`-form `ω = dx ∧ dy` -/

/-- Partial derivative polynomial `P'(z) = 3 z^2 - 1` evaluated at `rZ = rx * ry + 2`. -/
noncomputable def rCubicDeriv : RRing := 3 * rZ ^ 2 - 1

lemma section_scalarTower (A : Type*) [CommRing A] [Algebra ℂ A] : IsScalarTower ℂ A A :=
  IsScalarTower.of_algebraMap_smul fun c a => (Algebra.smul_def c a).symm

lemma dual_mk_eq {R : Type*} [CommRing R] {x y : DualNumber R}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := TrivSqZeroExt.ext h1 h2

lemma dual_alg_fst {R : Type*} [CommRing R] (r : R) :
    (algebraMap R (DualNumber R) r).fst = r := rfl

lemma dual_alg_snd {R : Type*} [CommRing R] (r : R) :
    (algebraMap R (DualNumber R) r).snd = 0 := rfl

lemma dual_lin_fst {R : Type*} [CommRing R] (a b : R) :
    (algebraMap R (DualNumber R) a + algebraMap R (DualNumber R) b * DualNumber.eps).fst = a := by
  simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, dual_alg_fst]

lemma dual_lin_snd {R : Type*} [CommRing R] (a b : R) :
    (algebraMap R (DualNumber R) a + algebraMap R (DualNumber R) b * DualNumber.eps).snd = b := by
  simp [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, dual_alg_fst, dual_alg_snd]

lemma dual_lin_mul {R : Type*} [CommRing R] (a1 b1 a2 b2 : R) :
    (algebraMap R (DualNumber R) a1 + algebraMap R (DualNumber R) b1 * DualNumber.eps) *
      (algebraMap R (DualNumber R) a2 + algebraMap R (DualNumber R) b2 * DualNumber.eps) =
    algebraMap R (DualNumber R) (a1 * a2) +
      algebraMap R (DualNumber R) (a1 * b2 + b1 * a2) * DualNumber.eps :=
  dual_mk_eq
    (by rw [TrivSqZeroExt.fst_mul, dual_lin_fst, dual_lin_fst, dual_lin_fst])
    (by rw [TrivSqZeroExt.snd_mul, dual_lin_fst, dual_lin_fst, dual_lin_snd, dual_lin_snd,
          dual_lin_snd, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op])

lemma exists_rring_deriv (vx vy : RRing) :
    ∃ D : Derivation ℂ RRing RRing, D rx = vx ∧ D ry = vy ∧
      ∃ c : RRing, (2 : RRing) * rw0 * c = rCubicDeriv * (vx * ry + rx * vy) ∧ D rw0 = c := by
  have h2u : IsUnit (2 : RRing) := by
    have h := (isUnit_iff_ne_zero.mpr (two_ne_zero' ℂ)).map (algebraMap ℂ RRing)
    rwa [map_ofNat] at h
  obtain ⟨u2w, hu2w⟩ : IsUnit ((2 : RRing) * rw0) := h2u.mul rw0_isUnit
  let wi : RRing := ((u2w⁻¹ : RRingˣ) : RRing) * 2
  have hwi : rw0 * wi = 1 := by
    calc rw0 * (((u2w⁻¹ : RRingˣ) : RRing) * 2)
        = ((2 : RRing) * rw0) * (u2w⁻¹ : RRingˣ) := by ring
      _ = 1 := by rw [← hu2w, Units.mul_inv]
  let vw : RRing := ((u2w⁻¹ : RRingˣ) : RRing) * (rCubicDeriv * (vx * ry + rx * vy))
  have h2w : (2 : RRing) * rw0 * vw = rCubicDeriv * (vx * ry + rx * vy) := by
    dsimp only [vw]; rw [← mul_assoc, ← hu2w, Units.mul_inv, one_mul]
  let eps := (DualNumber.eps : DualNumber RRing)
  let dHom : RRing →ₐ[ℂ] DualNumber RRing :=
    rringLift
      (algebraMap RRing _ rx + algebraMap RRing _ vx * eps)
      (algebraMap RRing _ ry + algebraMap RRing _ vy * eps)
      { val := algebraMap RRing _ rw0 + algebraMap RRing _ vw * eps
        inv := algebraMap RRing _ wi + algebraMap RRing _ (-(wi ^ 2 * vw)) * eps
        val_inv := by
          rw [dual_lin_mul, hwi, show rw0 * -(wi ^ 2 * vw) + vw * wi =
            vw * wi * (1 - rw0 * wi) by ring, hwi, sub_self, mul_zero, map_one, map_zero,
            zero_mul, add_zero]
        inv_val := by
          rw [dual_lin_mul, mul_comm wi rw0, hwi, show wi * vw + -(wi ^ 2 * vw) * rw0 =
            vw * wi * (1 - rw0 * wi) by ring, hwi, sub_self, mul_zero, map_one, map_zero,
            zero_mul, add_zero] }
      (by
        have h2d : algebraMap ℂ (DualNumber RRing) 2 =
            algebraMap RRing (DualNumber RRing) (algebraMap ℂ RRing 2) +
              algebraMap RRing (DualNumber RRing) 0 * eps := by
          rw [map_zero, zero_mul, add_zero]; rfl
        have hadd : ∀ a1 b1 a2 b2 : RRing,
            (algebraMap RRing _ a1 + algebraMap RRing _ b1 * eps) +
              (algebraMap RRing _ a2 + algebraMap RRing _ b2 * eps) =
            algebraMap RRing _ (a1 + a2) + algebraMap RRing _ (b1 + b2) * eps :=
          fun _ _ _ _ => by simp only [map_add, add_mul]; ring
        have hsub : ∀ a1 b1 a2 b2 : RRing,
            (algebraMap RRing _ a1 + algebraMap RRing _ b1 * eps) -
              (algebraMap RRing _ a2 + algebraMap RRing _ b2 * eps) =
            algebraMap RRing _ (a1 - a2) + algebraMap RRing _ (b1 - b2) * eps :=
          fun _ _ _ _ => by simp only [map_sub, sub_mul]; ring
        simp only [eps, sq, pow_three, h2d, dual_lin_mul, hadd, hsub]
        refine dual_mk_eq ?_ ?_
        · rw [dual_lin_fst, dual_lin_fst]
          simpa [rZ, sq, pow_three] using rw0_sq
        · rw [dual_lin_snd, dual_lin_snd]
          calc rw0 * vw + vw * rw0 = (2 : RRing) * rw0 * vw := by ring
            _ = rCubicDeriv * (vx * ry + rx * vy) := h2w
            _ = _ := by dsimp only [rCubicDeriv, rZ]; ring)
  have hfst : ∀ r : RRing, (dHom r).fst = r := by
    let fstA : DualNumber RRing →ₐ[ℂ] RRing :=
      { toRingHom :=
          { toFun := TrivSqZeroExt.fst
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        commutes' := fun c => by
          change (algebraMap RRing (DualNumber RRing) (algebraMap ℂ RRing c)).fst = _
          exact dual_alg_fst _ }
    have hcomp : fstA.comp dHom = AlgHom.id ℂ RRing :=
      rring_algHom_ext
        (by change (dHom rx).fst = rx; rw [rringLift_rx]; exact dual_lin_fst rx vx)
        (by change (dHom ry).fst = ry; rw [rringLift_ry]; exact dual_lin_fst ry vy)
        (by change (dHom rw0).fst = rw0; rw [rringLift_rw0]; exact dual_lin_fst rw0 vw)
    exact fun r => AlgHom.congr_fun hcomp r
  let D : Derivation ℂ RRing RRing :=
    { toFun := fun r => (dHom r).snd
      map_add' := fun a b => by change (dHom (a + b)).snd = _; rw [map_add]; rfl
      map_smul' := fun c a => by
        change (dHom (c • a)).snd = c • (dHom a).snd
        rw [Algebra.smul_def, map_mul, dHom.commutes]
        change (algebraMap RRing (DualNumber RRing) (algebraMap ℂ RRing c) * dHom a).snd = _
        rw [TrivSqZeroExt.snd_mul, dual_alg_fst, dual_alg_snd, smul_zero, add_zero,
          smul_eq_mul, Algebra.smul_def]
      map_one_eq_zero' := by change (dHom 1).snd = 0; rw [map_one]; exact TrivSqZeroExt.snd_one
      leibniz' := fun a b => by
        change (dHom (a * b)).snd = a • (dHom b).snd + b • (dHom a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hfst a, hfst b, smul_eq_mul, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring }
  refine ⟨D, ?_, ?_, vw, h2w, ?_⟩
  · change (dHom rx).snd = vx; rw [rringLift_rx]; exact dual_lin_snd rx vx
  · change (dHom ry).snd = vy; rw [rringLift_ry]; exact dual_lin_snd ry vy
  · change (dHom rw0).snd = vw; rw [rringLift_rw0]; exact dual_lin_snd rw0 vw

noncomputable def derivX : Derivation ℂ RRing RRing := (exists_rring_deriv 1 0).choose
noncomputable def derivY : Derivation ℂ RRing RRing := (exists_rring_deriv 0 1).choose

lemma derivX_rx : derivX rx = 1 := (exists_rring_deriv 1 0).choose_spec.1
lemma derivX_ry : derivX ry = 0 := (exists_rring_deriv 1 0).choose_spec.2.1
lemma derivY_rx : derivY rx = 0 := (exists_rring_deriv 0 1).choose_spec.1
lemma derivY_ry : derivY ry = 1 := (exists_rring_deriv 0 1).choose_spec.2.1

/-- Every Kähler differential in `Ω[RRing⁄ℂ]` equals `derivX(·) • d(rx) + derivY(·) • d(ry)`. -/
lemma kaehler_rring_eq (η : Ω[RRing⁄ℂ]) :
    η = derivX.liftKaehlerDifferential η • KaehlerDifferential.D ℂ RRing rx +
      derivY.liftKaehlerDifferential η • KaehlerDifferential.D ℂ RRing ry := by
  let _ : IsScalarTower ℂ RRing RRing := section_scalarTower RRing
  let φ : Ω[RRing⁄ℂ] →ₗ[RRing] Ω[RRing⁄ℂ] :=
    { toFun := fun ω =>
        derivX.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ RRing rx +
          derivY.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ RRing ry
      map_add' := fun a b => by simp only [map_add, add_smul]; abel
      map_smul' := fun r a => by simp [smul_add, mul_smul] }
  have hD : ∀ r : RRing, KaehlerDifferential.D ℂ RRing r = φ (KaehlerDifferential.D ℂ RRing r) := by
    have hD_eq : ∀ r : RRing,
        φ (KaehlerDifferential.D ℂ RRing r) =
          derivX r • KaehlerDifferential.D ℂ RRing rx +
            derivY r • KaehlerDifferential.D ℂ RRing ry := fun r => by
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
    have hsub : ∀ a b : RRing,
        KaehlerDifferential.D ℂ RRing a = φ (KaehlerDifferential.D ℂ RRing a) →
        KaehlerDifferential.D ℂ RRing b = φ (KaehlerDifferential.D ℂ RRing b) →
        KaehlerDifferential.D ℂ RRing (a + b) = φ (KaehlerDifferential.D ℂ RRing (a + b)) ∧
        KaehlerDifferential.D ℂ RRing (a * b) = φ (KaehlerDifferential.D ℂ RRing (a * b)) := by
      intro a b ha hb
      refine ⟨by rw [map_add, map_add, ← ha, ← hb], ?_⟩
      rw [Derivation.leibniz, map_add, map_smul, map_smul, ← ha, ← hb]
    have hrx : KaehlerDifferential.D ℂ RRing rx = φ (KaehlerDifferential.D ℂ RRing rx) := by
      rw [hD_eq, derivX_rx, derivY_rx, one_smul, zero_smul, add_zero]
    have hry : KaehlerDifferential.D ℂ RRing ry = φ (KaehlerDifferential.D ℂ RRing ry) := by
      rw [hD_eq, derivX_ry, derivY_ry, zero_smul, one_smul, zero_add]
    have hconst : ∀ c : ℂ, KaehlerDifferential.D ℂ RRing (algebraMap ℂ RRing c) =
        φ (KaehlerDifferential.D ℂ RRing (algebraMap ℂ RRing c)) := fun c => by
      rw [Derivation.map_algebraMap, map_zero]
    let ιB : BaseP →+* RRing := (algebraMap ARing RRing).comp (AdjoinRoot.of defQuad)
    have hbase : ∀ p : BaseP,
        KaehlerDifferential.D ℂ RRing (ιB p) = φ (KaehlerDifferential.D ℂ RRing (ιB p)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => exact hconst c
      | add a b ha hb => rw [map_add]; exact (hsub _ _ ha hb).1
      | mul_X a i ha =>
        rw [map_mul]; refine (hsub _ _ ha ?_).2
        fin_cases i; exact hrx; exact hry
    have hrw : KaehlerDifferential.D ℂ RRing rw0 = φ (KaehlerDifferential.D ℂ RRing rw0) := by
      have h2w_u : IsUnit ((2 : RRing) * rw0) := by
        have h2u : IsUnit (2 : RRing) := by
          have h := (isUnit_iff_ne_zero.mpr (two_ne_zero' ℂ)).map (algebraMap ℂ RRing)
          rwa [map_ofNat] at h
        exact h2u.mul rw0_isUnit
      obtain ⟨u, hu⟩ := h2w_u
      have hmul : ((2 : RRing) * rw0) • KaehlerDifferential.D ℂ RRing rw0 =
          ((2 : RRing) * rw0) • φ (KaehlerDifferential.D ℂ RRing rw0) := by
        have hL : ((2 : RRing) * rw0) • KaehlerDifferential.D ℂ RRing rw0 =
            KaehlerDifferential.D ℂ RRing (rw0 ^ 2) := by
          rw [sq, Derivation.leibniz, ← add_smul, two_mul]
        have hc_eq : rw0 ^ 2 = ιB baseCubic := by
          dsimp only [rw0, ιB, RingHom.comp_apply]; rw [← map_pow, aw_sq]
        rw [hL, hc_eq, hbase baseCubic, ← hc_eq, hD_eq, hD_eq]
        have hX : derivX (rw0 ^ 2) = (2 : RRing) * rw0 * derivX rw0 := by
          rw [sq, Derivation.leibniz]; simp [smul_eq_mul]; ring
        have hY : derivY (rw0 ^ 2) = (2 : RRing) * rw0 * derivY rw0 := by
          rw [sq, Derivation.leibniz]; simp [smul_eq_mul]; ring
        rw [hX, hY, smul_add, mul_smul (2 * rw0), mul_smul (2 * rw0)]
      have h0 := congr_arg ((u⁻¹ : RRingˣ).val • ·) hmul
      rwa [← hu, ← mul_smul, ← mul_smul, Units.inv_mul, one_smul, one_smul] at h0
    have hA : ∀ a : ARing, KaehlerDifferential.D ℂ RRing (algebraMap ARing RRing a) =
        φ (KaehlerDifferential.D ℂ RRing (algebraMap ARing RRing a)) := fun a => by
      obtain ⟨⟨p, q⟩, ha, -⟩ := aring_decomp a
      rw [ha, map_add, map_mul]
      exact (hsub _ _ (hbase p) (hsub _ _ (hbase q) hrw).2).1
    intro r
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers aw) r
    obtain ⟨k, hsk⟩ := s.2
    have hwk : IsUnit (rw0 ^ k) := rw0_isUnit.pow k
    obtain ⟨uk, huk⟩ := hwk
    have hspec : IsLocalization.mk' RRing a s * rw0 ^ k = algebraMap ARing RRing a := by
      dsimp only [rw0]; rw [← map_pow, show aw ^ k = (s : ARing) from hsk]
      exact IsLocalization.mk'_spec RRing a s
    have hpow : ∀ m : ℕ, KaehlerDifferential.D ℂ RRing (rw0 ^ m) =
        φ (KaehlerDifferential.D ℂ RRing (rw0 ^ m)) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ]; exact (hsub _ _ ih hrw).2
    have hprod := hA a
    rw [← hspec, Derivation.leibniz, map_add, map_smul, map_smul, ← hpow k] at hprod
    have hcancel : (rw0 ^ k) • KaehlerDifferential.D ℂ RRing (IsLocalization.mk' RRing a s) =
        (rw0 ^ k) • φ (KaehlerDifferential.D ℂ RRing (IsLocalization.mk' RRing a s)) :=
      add_left_cancel hprod
    have h0 := congr_arg ((uk⁻¹ : RRingˣ).val • ·) hcancel
    rwa [← huk, ← mul_smul, ← mul_smul, Units.inv_mul, one_smul, one_smul] at h0
  have hmem : η ∈ Submodule.span RRing (Set.range (KaehlerDifferential.D ℂ RRing)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  exact Submodule.span_induction (p := fun ω _ => ω = φ ω)
    (fun _ h => by obtain ⟨r, rfl⟩ := h; exact hD r)
    (map_zero φ).symm
    (fun a b _ _ ha hb => by rw [map_add, ← ha, ← hb])
    (fun r a _ ha => by rw [map_smul, ← ha]) hmem

/-! ### Section 4. Symplectic form, effective Hamiltonian `T¹`-action, and disproof -/

/-- Canonical ring homomorphism `RRing →+* Γ(xScheme, U)` (over `sectionRingHom xProj U`). -/
noncomputable def resR (U : xScheme.Opens) : RRing →+* Γ(xScheme, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of RRing)).inv ≫
    xScheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

lemma resR_algebraMap (U : xScheme.Opens) (c : ℂ) :
    resR U (algebraMap ℂ RRing c) = sectionRingHom xProj U c := by
  let fC : CommRingCat.of ℂ ⟶ CommRingCat.of RRing := CommRingCat.ofHom (algebraMap ℂ RRing)
  have hn : fC ≫ (Scheme.ΓSpecIso (.of RRing)).inv =
      (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Spec.map fC).appTop :=
    Scheme.ΓSpecIso_inv_naturality fC
  have h1 := ConcreteCategory.congr_hom hn c
  exact congr_arg (xScheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) h1

lemma resR_res {U V : xScheme.Opens} (h : V ≤ U) (r : RRing) :
    xScheme.presheaf.map (homOfLE h).op (resR U r) = resR V r := by
  have hcomp : xScheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫
      xScheme.presheaf.map (homOfLE h).op =
      xScheme.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
    rw [← xScheme.presheaf.map_comp]; rfl
  exact ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of RRing)).inv r)

/-- Unique extension of a `ℂ`-derivation `D` on `RRing` to a `ℂ`-derivation on any localization
`Localization M` (`M : Submonoid RRing`). -/
noncomputable def locDeriv (D : Derivation ℂ RRing RRing) (M : Submonoid RRing) :
    Derivation ℂ (Localization M) (Localization M) := by
  have hwd : ∀ (a₁ a₂ : RRing) (g₁ g₂ : M),
      Localization.mk a₁ g₁ = Localization.mk a₂ g₂ →
      Localization.mk ((g₁ : RRing) * D a₁ - a₁ * D (g₁ : RRing)) (g₁ * g₁) =
        Localization.mk ((g₂ : RRing) * D a₂ - a₂ * D (g₂ : RRing)) (g₂ * g₂) := by
    intro a₁ a₂ g₁ g₂ heq
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at heq ⊢
    obtain ⟨c, hc⟩ := heq
    have hc' : (c : RRing) * ((g₂ : RRing) * a₁) = (c : RRing) * ((g₁ : RRing) * a₂) := hc
    refine ⟨c * c, ?_⟩
    have hDc := congr_arg D hc'
    simp only [Derivation.leibniz, smul_eq_mul] at hDc
    change ((c : RRing) * (c : RRing)) *
        (((g₂ : RRing) * (g₂ : RRing)) * ((g₁ : RRing) * D a₁ - a₁ * D (g₁ : RRing))) =
      ((c : RRing) * (c : RRing)) *
        (((g₁ : RRing) * (g₁ : RRing)) * ((g₂ : RRing) * D a₂ - a₂ * D (g₂ : RRing)))
    linear_combination
      (c : RRing) * (g₁ : RRing) * (g₂ : RRing) * hDc -
        (c : RRing) * (g₁ : RRing) * D (g₂ : RRing) * hc' -
        (c : RRing) * (g₂ : RRing) * D (g₁ : RRing) * hc' -
        (g₁ : RRing) * (g₂ : RRing) * D (c : RRing) * hc'
  let fn : Localization M → Localization M := fun z =>
    Localization.liftOn z
      (fun a g => Localization.mk ((g : RRing) * D a - a * D (g : RRing)) (g * g))
      (fun {a₁ a₂ g₁ g₂} h => hwd a₁ a₂ g₁ g₂ (Localization.mk_eq_mk_iff.mpr h))
  refine
    { toFun := fn
      map_add' := fun x y => by
        refine Localization.induction_on x fun ⟨a, g⟩ =>
          Localization.induction_on y fun ⟨b, h⟩ => ?_
        simp only [fn, Localization.add_mk, Localization.liftOn_mk, Derivation.map_add,
          Derivation.leibniz, smul_eq_mul, Submonoid.coe_mul]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩
      map_smul' := fun c x => by
        refine Localization.induction_on x fun ⟨a, g⟩ => ?_
        have hsm : ∀ (r : RRing) (m : M),
            c • Localization.mk r m = Localization.mk (algebraMap ℂ RRing c * r) m :=
          fun r m => by
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ RRing (Localization M),
              ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
        rw [hsm a g]
        change Localization.mk ((g : RRing) * D (algebraMap ℂ RRing c * a) -
            (algebraMap ℂ RRing c * a) * D (g : RRing)) (g * g) =
          c • Localization.mk ((g : RRing) * D a - a * D (g : RRing)) (g * g)
        rw [hsm, ← Algebra.smul_def, D.map_smul]
        congr 1; simp only [Algebra.smul_def]; ring
      map_one_eq_zero' := by
        have h1 : (1 : Localization M) = Localization.mk 1 1 := Localization.mk_one.symm
        change fn 1 = 0
        rw [h1]
        simp only [fn, Localization.liftOn_mk, Submonoid.coe_one, Derivation.map_one_eq_zero,
          mul_zero, sub_self, Localization.mk_zero]
      leibniz' := fun x y => by
        refine Localization.induction_on x fun ⟨a, g⟩ =>
          Localization.induction_on y fun ⟨b, h⟩ => ?_
        change fn (Localization.mk a g * Localization.mk b h) =
          Localization.mk a g * fn (Localization.mk b h) +
            Localization.mk b h * fn (Localization.mk a g)
        simp only [fn, Localization.mk_mul, Localization.liftOn_mk,
          Localization.add_mk, Derivation.leibniz, smul_eq_mul, Submonoid.coe_mul]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩ }

/-- Extension of any `D : Derivation ℂ RRing RRing` to `Γ(xScheme, U)` via stalk derivations. -/
noncomputable def openDeriv (D : Derivation ℂ RRing RRing) (U : xScheme.Opens) :
    letI : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
    Derivation ℂ Γ(xScheme, U) Γ(xScheme, U) :=
  letI : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
  let stalkM (q : PrimeSpectrum RRing) : Submonoid RRing :=
    @Ideal.primeCompl RRing _ q.asIdeal q.isPrime
  let fn (s : Γ(xScheme, U)) : Γ(xScheme, U) :=
    ⟨fun p => locDeriv D (stalkM p.1) (s.1 p), fun p => by
      obtain ⟨V, hpV, hVU, a, g, hfg⟩ := s.2 p
      refine ⟨V, hpV, hVU, g * D a - a * D g, g * g, fun q => ?_⟩
      obtain ⟨hgq, hsq⟩ := hfg q
      refine ⟨(stalkM q.1).mul_mem hgq hgq, ?_⟩
      have hmk : s.1 ⟨q.1, hVU.le q.2⟩ =
          (Localization.mk a ⟨g, hgq⟩ : Localization (stalkM q.1)) := hsq
      change locDeriv D (stalkM q.1) (s.1 ⟨q.1, hVU.le q.2⟩) = _
      rw [hmk]; rfl⟩
  { toFun := fn
    map_add' := fun s₁ s₂ => Subtype.ext (funext fun p =>
      (locDeriv D (stalkM p.1)).map_add (s₁.1 p) (s₂.1 p))
    map_smul' := fun c s => Subtype.ext (funext fun p => by
      have hsc : ∀ t : Γ(xScheme, U), (c • t).1 p = c • t.1 p := fun t => by
        change (sectionRingHom xProj U c * t).1 p = _
        rw [← resR_algebraMap]
        change algebraMap RRing (Localization (stalkM p.1)) (algebraMap ℂ RRing c) * t.1 p = _
        rw [← IsScalarTower.algebraMap_apply ℂ RRing (Localization (stalkM p.1)), Algebra.smul_def]
      change locDeriv D (stalkM p.1) ((c • s).1 p) = (c • fn s).1 p
      rw [hsc s, hsc (fn s), (locDeriv D (stalkM p.1)).map_smul])
    map_one_eq_zero' := Subtype.ext (funext fun p =>
      (locDeriv D (stalkM p.1)).map_one_eq_zero)
    leibniz' := fun s₁ s₂ => Subtype.ext (funext fun p =>
      (locDeriv D (stalkM p.1)).leibniz (s₁.1 p) (s₂.1 p)) }

lemma openDeriv_resR (D : Derivation ℂ RRing RRing) (U : xScheme.Opens) (r : RRing) :
    letI : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
    openDeriv D U (resR U r) = resR U (D r) :=
  Subtype.ext (funext fun p => by
    let M : Submonoid RRing := @Ideal.primeCompl RRing _ p.1.asIdeal p.1.isPrime
    have hr : (resR U r).1 p = (Localization.mk r 1 : Localization M) :=
      (Localization.mk_one_eq_algebraMap r).symm
    have hdr : (resR U (D r)).1 p = (Localization.mk (D r) 1 : Localization M) :=
      (Localization.mk_one_eq_algebraMap (D r)).symm
    change locDeriv D M ((resR U r).1 p) = (resR U (D r)).1 p
    rw [hr, hdr]
    have hloc : locDeriv D M (Localization.mk r 1) =
        (Localization.mk ((1 : RRing) * D r - r * D 1) (1 * 1) : Localization M) := rfl
    rw [hloc]; simp)

/-- Local denominator clearing with quadratic partition of unity on any affine open `U` of
`xScheme = Spec RRing`. -/
lemma affineOpen_local_clear {U : xScheme.Opens} (hU : IsAffineOpen U) (b : Γ(xScheme, U)) :
    ∃ (n : ℕ) (c : Fin n → Γ(xScheme, U)) (g a : Fin n → RRing),
      (∀ i, resR U (g i) * b = resR U (a i)) ∧
        ∑ i : Fin n, c i * (resR U (g i)) ^ 2 = 1 := by
  classical
  let B := Γ(xScheme, U)
  let S : Set B := { y | ∃ (g a : RRing), resR U g * b = resR U a ∧ y = (resR U g) ^ 2 }
  have hbo_eq : ∀ r : RRing, xScheme.basicOpen (resR U r) =
      U ⊓ (PrimeSpectrum.basicOpen r : xScheme.Opens) := fun r => by
    have h1 := xScheme.basicOpen_res ((Scheme.ΓSpecIso (.of RRing)).inv r)
      (homOfLE (le_top : U ≤ ⊤)).op
    have h2 : xScheme.basicOpen ((Scheme.ΓSpecIso (.of RRing)).inv r) =
        (PrimeSpectrum.basicOpen r : xScheme.Opens) := by
      ext x
      let _ : x.asIdeal.IsPrime := x.isPrime
      let sTop : Γ(xScheme, ⊤) := (Scheme.ΓSpecIso (.of RRing)).inv r
      change x ∈ xScheme.basicOpen sTop ↔ r ∉ x.asIdeal
      rw [xScheme.mem_basicOpen (U := ⊤) sTop (x := x) (hx := trivial)]
      refine ⟨fun hu hmem => ?_, fun hmem => ?_⟩
      · obtain ⟨u, hu_eq⟩ := hu
        obtain ⟨V1, hx1, t1, ht1⟩ := xScheme.presheaf.exists_germ_eq (x := x)
          (((u⁻¹ : (xScheme.presheaf.stalk x)ˣ) : xScheme.presheaf.stalk x))
        have hprod : xScheme.presheaf.germ V1 x hx1
            (xScheme.presheaf.map (homOfLE (le_top : V1 ≤ ⊤)).op sTop * t1) =
            xScheme.presheaf.germ V1 x hx1 1 := by
          rw [map_mul, map_one, TopCat.Presheaf.germ_res_apply, ← hu_eq, ht1, Units.mul_inv]
        obtain ⟨W, hxW, j1, _, heqW⟩ :=
          xScheme.presheaf.germ_eq (U := V1) (V := V1) x hx1 hx1 _ _ hprod
        have hev := congr_arg (fun s : Γ(xScheme, W) => s.1 ⟨x, hxW⟩) heqW
        have hmul : algebraMap RRing (Localization.AtPrime x.asIdeal) r *
            (xScheme.presheaf.map j1.op t1).1 ⟨x, hxW⟩ = 1 := hev
        have hur : IsUnit (algebraMap RRing (Localization.AtPrime x.asIdeal) r) :=
          .of_mul_eq_one _ hmul
        exact (IsLocalization.AtPrime.isUnit_to_map_iff
          (Localization.AtPrime x.asIdeal) x.asIdeal r).mp hur hmem
      · let W : xScheme.Opens := PrimeSpectrum.basicOpen r
        have hxW : x ∈ W := hmem
        let sInv : Γ(xScheme, W) :=
          ⟨fun q => Localization.mk 1 ⟨r, q.2⟩, fun q =>
            ⟨W, q.2, 𝟙 W, 1, r, fun q' => ⟨q'.2, rfl⟩⟩⟩
        have hmulW : xScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op sTop * sInv = 1 :=
          Subtype.ext (funext fun q => by
            let M : Submonoid RRing := @Ideal.primeCompl RRing _ q.1.asIdeal q.1.isPrime
            change algebraMap RRing (Localization M) r * Localization.mk 1 ⟨r, q.2⟩ = 1
            rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
            exact Localization.mk_self (⟨r, q.2⟩ : M))
        refine .of_mul_eq_one (xScheme.presheaf.germ W x hxW sInv) ?_
        have hres := (TopCat.Presheaf.germ_res_apply xScheme.presheaf
          (homOfLE (le_top : W ≤ ⊤)) x hxW sTop).symm
        rw [hres, ← map_mul, hmulW, map_one]
    exact h1.trans (congr_arg (U ⊓ ·) h2)
  have htop : Ideal.span S = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span S) hne
    let q : PrimeSpectrum B := ⟨m, hm.isPrime⟩
    let p : xScheme := hU.fromSpec.base q
    have hpU : p ∈ U := by
      change p ∈ (U : Set xScheme)
      rw [← hU.range_fromSpec]; exact ⟨q, rfl⟩
    have hcomap : ∀ r : RRing, resR U r ∈ m ↔ r ∈ p.asIdeal := fun r => by
      have h1 : q ∈ hU.fromSpec ⁻¹ᵁ xScheme.basicOpen (resR U r) ↔ resR U r ∉ m := by
        rw [hU.fromSpec_preimage_basicOpen]; rfl
      have h2 : q ∈ hU.fromSpec ⁻¹ᵁ xScheme.basicOpen (resR U r) ↔ r ∉ p.asIdeal := by
        change p ∈ xScheme.basicOpen (resR U r) ↔ r ∉ p.asIdeal
        rw [hbo_eq r]; exact ⟨fun h => h.2, fun h => ⟨hpU, h⟩⟩
      exact not_iff_not.mp (h1.symm.trans h2)
    obtain ⟨V, hpV, hVU, a₀, g₀, hfg⟩ := b.2 ⟨p, hpU⟩
    obtain ⟨hg₀p, -⟩ := hfg ⟨p, hpV⟩
    obtain ⟨W, ⟨f₀, rfl⟩, hpW, hWV⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpV V.isOpen
    have hWU : (PrimeSpectrum.basicOpen f₀ : xScheme.Opens) ≤ U :=
      fun x hx => hVU.le (hWV hx)
    have hbo : xScheme.basicOpen (resR U f₀) = (PrimeSpectrum.basicOpen f₀ : xScheme.Opens) :=
      (hbo_eq f₀).trans (inf_eq_right.mpr hWU)
    have hzero : xScheme.presheaf.map (homOfLE (xScheme.basicOpen_le (resR U f₀))).op
        (resR U g₀ * b - resR U a₀) = 0 :=
      Subtype.ext (funext fun ⟨r, hr⟩ => by
        have hrW : r ∈ (PrimeSpectrum.basicOpen f₀ : xScheme.Opens) := by
          rw [← hbo]; exact hr
        have hrV : r ∈ V := hWV hrW
        let M : Submonoid RRing := @Ideal.primeCompl RRing _ r.asIdeal r.isPrime
        obtain ⟨hgr, hbr⟩ := hfg ⟨r, hrV⟩
        have hmk : b.1 ⟨r, hVU.le hrV⟩ = (Localization.mk a₀ ⟨g₀, hgr⟩ : Localization M) := hbr
        change algebraMap RRing (Localization M) g₀ * b.1 ⟨r, hVU.le hrV⟩ -
          algebraMap RRing (Localization M) a₀ = 0
        rw [hmk, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, sub_eq_zero, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩)
    have : IsLocalization.Away (resR U f₀) Γ(xScheme, xScheme.basicOpen (resR U f₀)) :=
      hU.isLocalization_basicOpen (resR U f₀)
    obtain ⟨⟨_, k, rfl⟩, hk0⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (resR U f₀))
        Γ(xScheme, xScheme.basicOpen (resR U f₀)) (resR U g₀ * b - resR U a₀)).mp hzero
    have hclear : resR U (f₀ ^ k * g₀) * b = resR U (f₀ ^ k * a₀) := by
      simp only [map_mul, map_pow]
      have hk1 : (resR U f₀) ^ k * (resR U g₀ * b - resR U a₀) = 0 := hk0
      linear_combination hk1
    have hmemS : (resR U (f₀ ^ k * g₀)) ^ 2 ∈ S := ⟨f₀ ^ k * g₀, f₀ ^ k * a₀, hclear, rfl⟩
    have hmemP : f₀ ^ k * g₀ ∈ p.asIdeal :=
      (hcomap _).mp (hm.isPrime.mem_of_pow_mem 2 (hle (Ideal.subset_span hmemS)))
    rcases p.isPrime.mem_or_mem hmemP with hfk | hg0
    · exact hpW (p.isPrime.mem_of_pow_mem k hfk)
    · exact hg₀p hg0
  have h1 : (1 : B) ∈ Ideal.span S := by rw [htop]; exact Submodule.mem_top
  rw [Finsupp.mem_span_iff_linearCombination] at h1
  obtain ⟨l, hl⟩ := h1
  let e := l.support.equivFin
  refine ⟨l.support.card, fun i => l (e.symm i).1,
    fun i => (e.symm i).1.2.choose, fun i => (e.symm i).1.2.choose_spec.choose,
    fun i => (e.symm i).1.2.choose_spec.choose_spec.1, ?_⟩
  rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
  symm
  refine Finset.sum_bij (fun x hx => e ⟨x, hx⟩) (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ heq => congr_arg Subtype.val (e.injective heq))
    (fun i _ => ⟨(e.symm i).1, (e.symm i).2, by simp⟩)
    (fun x hx => ?_)
  simp only [Equiv.symm_apply_apply, smul_eq_mul]
  exact congr_arg (l x * ·) x.2.choose_spec.choose_spec.2

/-- On every affine open `U` of `xScheme`, `Ω¹_{Γ(xScheme, U)/ℂ}` is freely spanned by
`d(resR U rx)`, `d(resR U ry)` with dual derivations `openDeriv derivX U`, `openDeriv derivY U`. -/
lemma kaehler_affineOpen_eq {U : xScheme.Opens} (hU : IsAffineOpen U) :
    letI : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
    letI : IsScalarTower ℂ Γ(xScheme, U) Γ(xScheme, U) := section_scalarTower Γ(xScheme, U)
    ∀ η : Ω[Γ(xScheme, U)⁄ℂ],
      η = (openDeriv derivX U).liftKaehlerDifferential η •
            KaehlerDifferential.D ℂ Γ(xScheme, U) (resR U rx) +
          (openDeriv derivY U).liftKaehlerDifferential η •
            KaehlerDifferential.D ℂ Γ(xScheme, U) (resR U ry) := by
  let B : Type _ := Γ(xScheme, U)
  let _ : Algebra ℂ B := (sectionRingHom xProj U).toAlgebra
  let _ : IsScalarTower ℂ B B := section_scalarTower B
  let _ : IsScalarTower ℂ RRing RRing := section_scalarTower RRing
  let DX : Derivation ℂ B B := openDeriv derivX U
  let DY : Derivation ℂ B B := openDeriv derivY U
  let dxU : Ω[B⁄ℂ] := KaehlerDifferential.D ℂ B (resR U rx)
  let dyU : Ω[B⁄ℂ] := KaehlerDifferential.D ℂ B (resR U ry)
  let φ : Ω[B⁄ℂ] →ₗ[B] Ω[B⁄ℂ] :=
    { toFun := fun ω => DX.liftKaehlerDifferential ω • dxU + DY.liftKaehlerDifferential ω • dyU
      map_add' := fun u v => by simp only [map_add, add_smul]; abel
      map_smul' := fun r u => by simp [smul_add, mul_smul] }
  have hresD : ∀ r : RRing, KaehlerDifferential.D ℂ B (resR U r) =
      resR U (derivX r) • dxU + resR U (derivY r) • dyU := fun r => by
    let _ : Algebra RRing B := (resR U).toAlgebra
    have : IsScalarTower ℂ RRing B :=
      IsScalarTower.of_algebraMap_eq fun c => (resR_algebraMap U c).symm
    let mK := KaehlerDifferential.map ℂ ℂ RRing B
    have hm : ∀ s : RRing, mK (KaehlerDifferential.D ℂ RRing s) =
        KaehlerDifferential.D ℂ B (resR U s) := fun s => KaehlerDifferential.map_D ℂ ℂ RRing B s
    have h0 := congr_arg mK (kaehler_rring_eq (KaehlerDifferential.D ℂ RRing r))
    have hsm : ∀ (s : RRing) (ω : Ω[RRing⁄ℂ]), mK (s • ω) = resR U s • mK ω :=
      fun s ω => mK.map_smulₛₗ s ω
    simpa only [map_add, hsm, hm, Derivation.liftKaehlerDifferential_comp_D, dxU, dyU] using h0
  have hDb : ∀ b : B, KaehlerDifferential.D ℂ B b = φ (KaehlerDifferential.D ℂ B b) := fun b => by
    obtain ⟨n, c, g, a, hga, hsum⟩ := affineOpen_local_clear hU b
    have hloc : ∀ i : Fin n,
        ((resR U (g i)) ^ 2) • KaehlerDifferential.D ℂ B b =
          ((resR U (g i)) ^ 2) • φ (KaehlerDifferential.D ℂ B b) := fun i => by
      set gi : B := resR U (g i)
      set ai : B := resR U (a i)
      have hd := congr_arg (KaehlerDifferential.D ℂ B) (hga i)
      rw [Derivation.leibniz] at hd
      have h1 : (gi ^ 2) • KaehlerDifferential.D ℂ B b =
          gi • KaehlerDifferential.D ℂ B ai - ai • KaehlerDifferential.D ℂ B gi := by
        calc (gi ^ 2) • KaehlerDifferential.D ℂ B b
            = gi • (gi • KaehlerDifferential.D ℂ B b + b • KaehlerDifferential.D ℂ B gi) -
                (gi * b) • KaehlerDifferential.D ℂ B gi := by rw [sq]; module
          _ = _ := by rw [hd, hga i]
      have hder : ∀ (D0 : Derivation ℂ RRing RRing),
          gi ^ 2 * openDeriv D0 U b =
            gi * resR U (D0 (a i)) - ai * resR U (D0 (g i)) := fun D0 => by
        have h2 := congr_arg (openDeriv D0 U) (hga i)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          openDeriv_resR D0 U (a i), openDeriv_resR D0 U (g i)] at h2
        calc gi ^ 2 * openDeriv D0 U b
            = gi * (gi * openDeriv D0 U b + b * resR U (D0 (g i))) -
                (gi * b) * resR U (D0 (g i)) := by ring
          _ = _ := by rw [h2, hga i]
      have hφb : φ (KaehlerDifferential.D ℂ B b) = DX b • dxU + DY b • dyU := by
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
      have hderX : gi ^ 2 * DX b = gi * resR U (derivX (a i)) - ai * resR U (derivX (g i)) :=
        hder derivX
      have hderY : gi ^ 2 * DY b = gi * resR U (derivY (a i)) - ai * resR U (derivY (g i)) :=
        hder derivY
      have hR : (gi ^ 2) • φ (KaehlerDifferential.D ℂ B b) =
          (gi * resR U (derivX (a i)) - ai * resR U (derivX (g i))) • dxU +
            (gi * resR U (derivY (a i)) - ai * resR U (derivY (g i))) • dyU := by
        rw [hφb, smul_add, ← mul_smul, ← mul_smul, hderX, hderY]
      rw [hR, h1, hresD (a i), hresD (g i)]
      module
    calc KaehlerDifferential.D ℂ B b
        = (1 : B) • KaehlerDifferential.D ℂ B b := (one_smul _ _).symm
      _ = ∑ i : Fin n, c i • (((resR U (g i)) ^ 2) • KaehlerDifferential.D ℂ B b) := by
          rw [← hsum, Finset.sum_smul]; exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
      _ = ∑ i : Fin n, c i • (((resR U (g i)) ^ 2) • φ (KaehlerDifferential.D ℂ B b)) :=
          Finset.sum_congr rfl fun i _ => by rw [hloc i]
      _ = (1 : B) • φ (KaehlerDifferential.D ℂ B b) := by
          rw [← hsum, Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
      _ = φ (KaehlerDifferential.D ℂ B b) := one_smul _ _
  intro η
  have hmem : η ∈ Submodule.span B (Set.range (KaehlerDifferential.D ℂ B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  exact Submodule.span_induction (p := fun ω _ => ω = φ ω)
    (fun _ h => by obtain ⟨b, rfl⟩ := h; exact hDb b)
    (map_zero φ).symm
    (fun u v _ _ hu hv => by rw [map_add, ← hu, ← hv])
    (fun r u _ hu => by rw [map_smul, ← hu]) hmem

lemma evalTwoForm_ιMulti (A : Type*) [CommRing A] [Algebra ℂ A] [IsScalarTower ℂ A A]
    (a b : A) (D₁ D₂ : Derivation ℂ A A) :
    evalTwoForm A
      (exteriorPower.ιMulti A 2 ![KaehlerDifferential.D ℂ A a, KaehlerDifferential.D ℂ A b])
      D₁ D₂ = D₁ a * D₂ b - D₂ a * D₁ b := by
  unfold evalTwoForm
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.compLinearMap_apply]
  change (Matrix.of fun i : Fin 2 =>
    (LinearMap.pi ![D₁.liftKaehlerDifferential, D₂.liftKaehlerDifferential])
      (![KaehlerDifferential.D ℂ A a, KaehlerDifferential.D ℂ A b] i)).det = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Derivation.liftKaehlerDifferential_comp_D]

lemma mapTwoForm_ιMulti {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (a b : A) :
    mapTwoForm φ
      (exteriorPower.ιMulti A 2 ![KaehlerDifferential.D ℂ A a, KaehlerDifferential.D ℂ A b]) =
    exteriorPower.ιMulti B 2
      ![KaehlerDifferential.D ℂ B (φ a), KaehlerDifferential.D ℂ B (φ b)] := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  let W2 : Type _ := ⋀[B]^2 Ω[B⁄ℂ]
  let _ : Module A W2 := Module.compHom W2 φ.toRingHom
  let MB : Type _ := RestrictScalars A B Ω[B⁄ℂ]
  let m1 : Ω[A⁄ℂ] →ₗ[A] MB :=
    { toFun := fun ω => (RestrictScalars.addEquiv A B Ω[B⁄ℂ]).symm
        (KaehlerDifferential.map ℂ ℂ A B ω)
      map_add' := fun x y => by
        change (RestrictScalars.addEquiv A B Ω[B⁄ℂ]).symm
          (KaehlerDifferential.map ℂ ℂ A B (x + y)) = _
        rw [map_add, map_add]
      map_smul' := fun r x =>
        (RestrictScalars.addEquiv A B Ω[B⁄ℂ]).injective
          ((KaehlerDifferential.map ℂ ℂ A B).map_smulₛₗ r x) }
  let ι0 : AlternatingMap B Ω[B⁄ℂ] (⋀[B]^2 Ω[B⁄ℂ]) (Fin 2) := exteriorPower.ιMulti B 2
  let ae := RestrictScalars.addEquiv A B Ω[B⁄ℂ]
  let ιB : AlternatingMap A MB W2 (Fin 2) :=
    { toFun := fun v => ι0 fun k => ae (v k)
      map_update_add' := fun v i x y => by
        have h := ι0.map_update_add (fun k => ae (v k)) i (ae x) (ae y)
        have hupd : ∀ z : MB, (fun k => ae (Function.update v i z k)) =
            Function.update (fun k => ae (v k)) i (ae z) :=
          fun z => funext fun k => by by_cases hk : k = i <;> simp [hk]
        rw [hupd (x + y), hupd x, hupd y, map_add ae]; exact h
      map_update_smul' := fun v i r x => by
        have h := ι0.map_update_smul (fun k => ae (v k)) i (φ r) (ae x)
        have hupd : ∀ z : MB, (fun k => ae (Function.update v i z k)) =
            Function.update (fun k => ae (v k)) i (ae z) :=
          fun z => funext fun k => by by_cases hk : k = i <;> simp [hk]
        have hr : ae (r • x) = φ r • ae x := rfl
        rw [hupd (r • x), hupd x, hr]; exact h
      map_eq_zero_of_eq' := fun v i j h hij =>
        ι0.map_eq_zero_of_eq (fun k => ae (v k)) (congr_arg ae h) hij }
  have hdef : mapTwoForm φ
      (exteriorPower.ιMulti A 2 ![KaehlerDifferential.D ℂ A a, KaehlerDifferential.D ℂ A b]) =
      (exteriorPower.alternatingMapLinearEquiv (ιB.compLinearMap m1))
        (exteriorPower.ιMulti A 2 ![KaehlerDifferential.D ℂ A a, KaehlerDifferential.D ℂ A b]) :=
    rfl
  rw [hdef, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  refine congr_arg ι0 (funext fun i => ?_)
  fin_cases i <;> exact KaehlerDifferential.map_D ℂ ℂ A B _

/-- The algebraic symplectic form `ω = dx ∧ dy` on `xScheme`. -/
noncomputable def xSymp : AlgebraicSymplecticForm xScheme xProj where
  smooth := smooth_xProj
  form U _ :=
    letI : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
    exteriorPower.ιMulti Γ(xScheme, U) 2
      ![KaehlerDifferential.D ℂ Γ(xScheme, U) (resR U rx),
        KaehlerDifferential.D ℂ Γ(xScheme, U) (resR U ry)]
  map_res {U V} _ _ h := by
    let _ : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
    let _ : Algebra ℂ Γ(xScheme, V) := (sectionRingHom xProj V).toAlgebra
    unfold pullbackTwoForm
    dsimp only
    rw [mapTwoForm_ιMulti]
    refine congr_arg (exteriorPower.ιMulti Γ(xScheme, V) 2) (funext fun i => ?_)
    have happ : ∀ r : RRing,
        ((Scheme.Hom.app (𝟙 xScheme) U ≫ xScheme.presheaf.map (homOfLE h).op) (resR U r)) =
          resR V r := fun r => by
      have hid : Scheme.Hom.app (𝟙 xScheme) U (resR U r) = resR U r := by
        rw [Scheme.Hom.id_app]; rfl
      change xScheme.presheaf.map (homOfLE h).op (Scheme.Hom.app (𝟙 xScheme) U (resR U r)) = _
      rw [hid, resR_res]
    fin_cases i <;> exact congr_arg (KaehlerDifferential.D ℂ Γ(xScheme, V)) (happ _)
  closed U _ := by
    let _ : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
    let _ : IsScalarTower ℂ Γ(xScheme, U) Γ(xScheme, U) := section_scalarTower Γ(xScheme, U)
    intro D₁ D₂ D₃
    simp only [evalTwoForm_ιMulti, map_sub, Derivation.leibniz, smul_eq_mul,
      Derivation.commutator_apply]
    ring
  nondegenerate U hU := by
    let B : Type _ := Γ(xScheme, U)
    let _ : Algebra ℂ B := (sectionRingHom xProj U).toAlgebra
    let _ : IsScalarTower ℂ B B := section_scalarTower B
    let DX : Derivation ℂ B B := openDeriv derivX U
    let DY : Derivation ℂ B B := openDeriv derivY U
    have hDXx : DX (resR U rx) = 1 := by
      rw [show DX (resR U rx) = resR U (derivX rx) from openDeriv_resR derivX U rx,
        derivX_rx, map_one]
    have hDXy : DX (resR U ry) = 0 := by
      rw [show DX (resR U ry) = resR U (derivX ry) from openDeriv_resR derivX U ry,
        derivX_ry, map_zero]
    have hDYx : DY (resR U rx) = 0 := by
      rw [show DY (resR U rx) = resR U (derivY rx) from openDeriv_resR derivY U rx,
        derivY_rx, map_zero]
    have hDYy : DY (resR U ry) = 1 := by
      rw [show DY (resR U ry) = resR U (derivY ry) from openDeriv_resR derivY U ry,
        derivY_ry, map_one]
    intro α
    let a : B := DX.liftKaehlerDifferential α
    let b : B := DY.liftKaehlerDifferential α
    have hα : α = a • KaehlerDifferential.D ℂ B (resR U rx) +
        b • KaehlerDifferential.D ℂ B (resR U ry) := kaehler_affineOpen_eq hU α
    refine ⟨b • DX - a • DY, fun E => ?_, fun D' hD' => ?_⟩
    · rw [evalTwoForm_ιMulti, hα, map_add, map_smul, map_smul,
        Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
      simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hDXx, hDXy, hDYx, hDYy]
      ring
    · have hx : D' (resR U rx) = b := by
        have h := hD' DY
        rw [evalTwoForm_ιMulti, hDYx, hDYy] at h
        have h' : DY.liftKaehlerDifferential α = b := rfl
        linear_combination h + h'
      have hy : D' (resR U ry) = -a := by
        have h := hD' DX
        rw [evalTwoForm_ιMulti, hDXx, hDXy] at h
        have h' : DX.liftKaehlerDifferential α = a := rfl
        linear_combination -h - h'
      ext s
      have hs : KaehlerDifferential.D ℂ B s =
          DX s • KaehlerDifferential.D ℂ B (resR U rx) +
            DY s • KaehlerDifferential.D ℂ B (resR U ry) := by
        have h0 := kaehler_affineOpen_eq hU (KaehlerDifferential.D ℂ B s)
        rwa [Derivation.liftKaehlerDifferential_comp_D,
          Derivation.liftKaehlerDifferential_comp_D] at h0
      have h1 := congr_arg D'.liftKaehlerDifferential hs
      rw [map_add, map_smul, map_smul, Derivation.liftKaehlerDifferential_comp_D,
        Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D,
        smul_eq_mul, smul_eq_mul, hx, hy] at h1
      rw [h1]; simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring

/-- Helper constructing a morphism `S ⟶ xScheme = Spec RRing` from a `ℂ`-algebra homomorphism
`RRing →ₐ[ℂ] Γ(S, ⊤)`. -/
noncomputable def toXScheme {S : Scheme} (πS : S ⟶ specC)
    (φ : letI := (sectionRingHom πS ⊤).toAlgebra; RRing →ₐ[ℂ] Γ(S, ⊤)) : S ⟶ xScheme :=
  letI := (sectionRingHom πS ⊤).toAlgebra
  S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)

lemma toXScheme_over {S : Scheme} (πS : S ⟶ specC)
    (φ : letI := (sectionRingHom πS ⊤).toAlgebra; RRing →ₐ[ℂ] Γ(S, ⊤)) :
    toXScheme πS φ ≫ xProj = πS := by
  let _ := (sectionRingHom πS ⊤).toAlgebra
  have hring : CommRingCat.ofHom (algebraMap ℂ RRing) ≫ CommRingCat.ofHom φ.toRingHom =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ πS.appTop := by
    ext c
    have hc : φ (algebraMap ℂ RRing c) = sectionRingHom πS ⊤ c := φ.commutes c
    change φ (algebraMap ℂ RRing c) = _
    rw [hc]
    change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ πS.appTop ≫
      S.presheaf.map (homOfLE (le_top : (⊤ : S.Opens) ≤ ⊤)).op) c = _
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : S.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
      S.presheaf.map_id, Category.comp_id]
  dsimp only [toXScheme, xProj]
  rw [Category.assoc, ← Spec.map_comp, hring, Spec.map_comp, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality, Category.assoc]
  have htri : specC.toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv = 𝟙 specC :=
    ΓSpec.adjunction.right_triangle_components (Opposite.op (CommRingCat.of ℂ))
  rw [htri, Category.comp_id]

lemma toXScheme_resR {S : Scheme} (πS : S ⟶ specC)
    (φ : letI := (sectionRingHom πS ⊤).toAlgebra; RRing →ₐ[ℂ] Γ(S, ⊤)) (r : RRing) :
    (toXScheme πS φ).appTop (resR ⊤ r) = φ r := by
  let _ := (sectionRingHom πS ⊤).toAlgebra
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of RRing)).inv ≫ (toXScheme πS φ).appTop =
      CommRingCat.ofHom φ.toRingHom := by
    dsimp only [toXScheme]
    rw [Scheme.Hom.comp_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom),
      Category.assoc, Scheme.toSpecΓ_appTop]
    ext a
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(S, ⊤)).inv_hom_id (φ a)
  have h0 : resR ⊤ r = (Scheme.ΓSpecIso (.of RRing)).inv r := by
    change xScheme.presheaf.map (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)).op _ = _
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
      xScheme.presheaf.map_id]; rfl
  rw [h0]; exact ConcreteCategory.congr_hom h1 r

lemma hom_xScheme_ext {S : Scheme} {f g : S ⟶ xScheme}
    (h : ∀ r : RRing, f.appTop (resR ⊤ r) = g.appTop (resR ⊤ r)) : f = g := by
  have h0 : ∀ r : RRing, resR ⊤ r = (Scheme.ΓSpecIso (.of RRing)).inv r := fun r => by
    change xScheme.presheaf.map (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)).op _ = _
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
      xScheme.presheaf.map_id]; rfl
  have happ : (Scheme.ΓSpecIso (.of RRing)).inv ≫ f.appTop =
      (Scheme.ΓSpecIso (.of RRing)).inv ≫ g.appTop := by
    ext r; simpa [h0 r] using h r
  have hf_eq : f = S.toSpecΓ ≫
      Spec.map ((Scheme.ΓSpecIso (.of RRing)).inv ≫ f.appTop) := by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      show xScheme.toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of RRing)).inv = 𝟙 xScheme from
        ΓSpec.adjunction.right_triangle_components (op (.of RRing)), Category.comp_id]
  have hg_eq : g = S.toSpecΓ ≫
      Spec.map ((Scheme.ΓSpecIso (.of RRing)).inv ≫ g.appTop) := by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      show xScheme.toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of RRing)).inv = 𝟙 xScheme from
        ΓSpec.adjunction.right_triangle_components (op (.of RRing)), Category.comp_id]
  rw [hf_eq, hg_eq, happ]

/-- Canonical invertible coordinate `u ∈ Γ(S, ⊤)ˣ` pulled back from `g : S ⟶ algTorus 1`. -/
noncomputable def torusCoord {S : Scheme} (g : S ⟶ algTorus 1) : Γ(S, ⊤)ˣ :=
  Units.map
    ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ (Fin 1 → ℤ)))).inv ≫ g.appTop).hom
    { val := AddMonoidAlgebra.single (fun _ : Fin 1 => (1 : ℤ)) (1 : ℂ)
      inv := AddMonoidAlgebra.single (fun _ : Fin 1 => (-1 : ℤ)) (1 : ℂ)
      val_inv := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        exact congr_arg (fun k : Fin 1 → ℤ => AddMonoidAlgebra.single k (1 : ℂ))
          (funext fun _ => add_neg_cancel (1 : ℤ))
      inv_val := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        exact congr_arg (fun k : Fin 1 → ℤ => AddMonoidAlgebra.single k (1 : ℂ))
          (funext fun _ => neg_add_cancel (1 : ℤ)) }

lemma torusCoord_tupleHom {S : Scheme} (πS : S ⟶ specC) (u : Fin 1 → Γ(S, ⊤)ˣ) :
    torusCoord (torusTupleHom πS u) = u 0 := by
  ext
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ (Fin 1 → ℤ)))).inv ≫
      (torusTupleHom πS u).appTop =
      CommRingCat.ofHom (torusEvalHom (sectionRingHom πS ⊤) u) := by
    dsimp only [torusTupleHom, algTorus]
    rw [Scheme.Hom.comp_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (torusEvalHom (sectionRingHom πS ⊤) u)),
      Category.assoc, Scheme.toSpecΓ_appTop]
    refine CommRingCat.hom_ext (RingHom.ext fun z =>
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(S, ⊤)).inv_hom_id
        (torusEvalHom (sectionRingHom πS ⊤) u z))
  change (((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℂ (Fin 1 → ℤ)))).inv ≫
    (torusTupleHom πS u).appTop) (AddMonoidAlgebra.single (fun _ : Fin 1 => (1 : ℤ)) (1 : ℂ))) =
    (u 0 : Γ(S, ⊤))
  rw [ConcreteCategory.congr_hom h1]
  unfold torusEvalHom
  simp

/-- Scaled morphism `S ⟶ xScheme` from a unit `u : Γ(S, ⊤)ˣ` and `h : S ⟶ xScheme` over `specC`. -/
noncomputable def scaleXHom {S : Scheme} (πS : S ⟶ specC) (u : Γ(S, ⊤)ˣ)
    (h : S ⟶ xScheme) (hh : h ≫ xProj = πS) : S ⟶ xScheme := by
  letI : Algebra ℂ Γ(S, ⊤) := (sectionRingHom πS ⊤).toAlgebra
  let hR : RRing →+* Γ(S, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of RRing)).inv ≫ h.appTop).hom
  have hhR_alg : ∀ c : ℂ, hR (algebraMap ℂ RRing c) = algebraMap ℂ Γ(S, ⊤) c := fun c => by
    have h1 := congr_arg Scheme.Hom.appTop hh
    rw [Scheme.Hom.comp_appTop] at h1
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ xProj.appTop ≫ h.appTop =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ πS.appTop := by
      rw [h1]
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ xProj.appTop =
        CommRingCat.ofHom (algebraMap ℂ RRing) ≫
          (Scheme.ΓSpecIso (CommRingCat.of RRing)).inv :=
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ RRing))).symm
    rw [← Category.assoc, h3, Category.assoc] at h2
    have h4 := ConcreteCategory.congr_hom h2 c
    refine h4.trans ?_
    change πS.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) =
      S.presheaf.map (homOfLE (le_top : (⊤ : S.Opens) ≤ ⊤)).op
        (πS.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c))
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : S.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
      S.presheaf.map_id]; rfl
  let uw : RRingˣ := rw0_isUnit.unit
  have hxy : ((u : Γ(S, ⊤)) * hR rx) * (((u⁻¹ : Γ(S, ⊤)ˣ) : Γ(S, ⊤)) * hR ry) =
      hR rx * hR ry := by
    calc ((u : Γ(S, ⊤)) * hR rx) * (((u⁻¹ : Γ(S, ⊤)ˣ) : Γ(S, ⊤)) * hR ry)
        = ((u : Γ(S, ⊤)) * ((u⁻¹ : Γ(S, ⊤)ˣ) : Γ(S, ⊤))) * (hR rx * hR ry) := by ring
      _ = hR rx * hR ry := by rw [Units.mul_inv, one_mul]
  refine toXScheme πS
    (rringLift ((u : Γ(S, ⊤)) * hR rx) (((u⁻¹ : Γ(S, ⊤)ˣ) : Γ(S, ⊤)) * hR ry)
      (Units.map hR uw) ?_)
  rw [hxy, ← hhR_alg 2]
  change (hR rw0) ^ 2 = (hR rx * hR ry + hR (algebraMap ℂ RRing 2)) ^ 3 -
    (hR rx * hR ry + hR (algebraMap ℂ RRing 2))
  simp only [← map_mul, ← map_add, ← map_pow, ← map_sub]
  exact congr_arg hR rw0_sq

lemma scaleXHom_rx {S : Scheme} (πS : S ⟶ specC) (u : Γ(S, ⊤)ˣ)
    (h : S ⟶ xScheme) (hh : h ≫ xProj = πS) :
    (scaleXHom πS u h hh).appTop (resR ⊤ rx) = (u : Γ(S, ⊤)) * h.appTop (resR ⊤ rx) := by
  let _ : Algebra ℂ Γ(S, ⊤) := (sectionRingHom πS ⊤).toAlgebra
  have h0 : resR ⊤ rx = (Scheme.ΓSpecIso (.of RRing)).inv rx := by
    change xScheme.presheaf.map (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)).op _ = _
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
      xScheme.presheaf.map_id]; rfl
  unfold scaleXHom; rw [toXScheme_resR, rringLift_rx, h0]; rfl

lemma scaleXHom_ry {S : Scheme} (πS : S ⟶ specC) (u : Γ(S, ⊤)ˣ)
    (h : S ⟶ xScheme) (hh : h ≫ xProj = πS) :
    (scaleXHom πS u h hh).appTop (resR ⊤ ry) =
      ((u⁻¹ : Γ(S, ⊤)ˣ) : Γ(S, ⊤)) * h.appTop (resR ⊤ ry) := by
  let _ : Algebra ℂ Γ(S, ⊤) := (sectionRingHom πS ⊤).toAlgebra
  have h0 : resR ⊤ ry = (Scheme.ΓSpecIso (.of RRing)).inv ry := by
    change xScheme.presheaf.map (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)).op _ = _
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
      xScheme.presheaf.map_id]; rfl
  unfold scaleXHom; rw [toXScheme_resR, rringLift_ry, h0]; rfl

lemma scaleXHom_rw0 {S : Scheme} (πS : S ⟶ specC) (u : Γ(S, ⊤)ˣ)
    (h : S ⟶ xScheme) (hh : h ≫ xProj = πS) :
    (scaleXHom πS u h hh).appTop (resR ⊤ rw0) = h.appTop (resR ⊤ rw0) := by
  let _ : Algebra ℂ Γ(S, ⊤) := (sectionRingHom πS ⊤).toAlgebra
  have h0 : resR ⊤ rw0 = (Scheme.ΓSpecIso (.of RRing)).inv rw0 := by
    change xScheme.presheaf.map (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)).op _ = _
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
      xScheme.presheaf.map_id]; rfl
  unfold scaleXHom; rw [toXScheme_resR, rringLift_rw0, h0]
  change h.appTop ((Scheme.ΓSpecIso (.of RRing)).inv (rw0_isUnit.unit : RRing)) = _
  rw [IsUnit.unit_spec]

lemma hom_xScheme_ext_gen {S : Scheme} (πS : S ⟶ specC) {f g : S ⟶ xScheme}
    (hf : f ≫ xProj = πS) (hg : g ≫ xProj = πS)
    (hx : f.appTop (resR ⊤ rx) = g.appTop (resR ⊤ rx))
    (hy : f.appTop (resR ⊤ ry) = g.appTop (resR ⊤ ry))
    (hw : f.appTop (resR ⊤ rw0) = g.appTop (resR ⊤ rw0)) : f = g := by
  have hres0 : ∀ r : RRing, resR ⊤ r = (Scheme.ΓSpecIso (.of RRing)).inv r := fun r => by
    change xScheme.presheaf.map (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)).op _ = _
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
      xScheme.presheaf.map_id]; rfl
  let _ : Algebra ℂ Γ(S, ⊤) := (sectionRingHom πS ⊤).toAlgebra
  have hcomm : ∀ (k : S ⟶ xScheme), k ≫ xProj = πS →
      ∀ c : ℂ, k.appTop ((Scheme.ΓSpecIso (.of RRing)).inv (algebraMap ℂ RRing c)) =
        algebraMap ℂ Γ(S, ⊤) c :=
    fun k hk c => by
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (k ≫ xProj).appTop =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ πS.appTop := by rw [hk]
      rw [Scheme.Hom.comp_appTop, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ RRing)),
        Category.assoc] at h1
      refine (ConcreteCategory.congr_hom h1 c).trans ?_
      change πS.appTop _ = S.presheaf.map (homOfLE (le_top : (⊤ : S.Opens) ≤ ⊤)).op (πS.appTop _)
      rw [Subsingleton.elim (homOfLE (le_top : (⊤ : S.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
        S.presheaf.map_id]; rfl
  let fA : RRing →ₐ[ℂ] Γ(S, ⊤) :=
    { toRingHom := ((Scheme.ΓSpecIso (CommRingCat.of RRing)).inv ≫ f.appTop).hom
      commutes' := hcomm f hf }
  let gA : RRing →ₐ[ℂ] Γ(S, ⊤) :=
    { toRingHom := ((Scheme.ΓSpecIso (CommRingCat.of RRing)).inv ≫ g.appTop).hom
      commutes' := hcomm g hg }
  have heq : fA = gA := rring_algHom_ext
    (by simpa [fA, gA, hres0] using hx)
    (by simpa [fA, gA, hres0] using hy)
    (by simpa [fA, gA, hres0] using hw)
  exact hom_xScheme_ext fun r => by simpa [fA, gA, hres0 r] using AlgHom.congr_fun heq r

/-- Evaluation of `applyTorusAct` for the diagonal `T¹`-action on `xScheme`. -/
noncomputable def xActHom : pullback (algTorusProj 1) xProj ⟶ xScheme :=
  scaleXHom (pullback.snd (algTorusProj 1) xProj ≫ xProj)
    (torusCoord (pullback.fst (algTorusProj 1) xProj))
    (pullback.snd (algTorusProj 1) xProj) rfl

lemma applyTorusAct_xActHom {S : Scheme} (πS : S ⟶ specC) (u : Fin 1 → Γ(S, ⊤)ˣ)
    (h : S ⟶ xScheme) (hh : h ≫ xProj = πS) :
    applyTorusAct xActHom πS u h hh = scaleXHom πS (u 0) h hh := by
  let P := pullback (algTorusProj 1) xProj
  let pr1 : P ⟶ algTorus 1 := pullback.fst (algTorusProj 1) xProj
  let pr2 : P ⟶ xScheme := pullback.snd (algTorusProj 1) xProj
  let l : S ⟶ P := torusTupleLift πS u h hh
  have hl1 : l ≫ pr1 = torusTupleHom πS u := pullback.lift_fst _ _ _
  have hl2 : l ≫ pr2 = h := pullback.lift_snd _ _ _
  have hlu : l.appTop (torusCoord pr1 : Γ(P, ⊤)) = (u 0 : Γ(S, ⊤)) := by
    have hc : Units.map l.appTop.hom.toMonoidHom (torusCoord pr1) = torusCoord (l ≫ pr1) := by
      ext; rfl
    rw [hl1, torusCoord_tupleHom] at hc
    exact congr_arg Units.val hc
  have hlui : l.appTop (((torusCoord pr1)⁻¹ : Γ(P, ⊤)ˣ) : Γ(P, ⊤)) =
      (((u 0)⁻¹ : Γ(S, ⊤)ˣ) : Γ(S, ⊤)) := by
    have hc : Units.map l.appTop.hom.toMonoidHom (torusCoord pr1)⁻¹ = (u 0)⁻¹ := by
      rw [map_inv]; congr 1; ext; exact hlu
    exact congr_arg Units.val hc
  have hpr2 : ∀ r : RRing, l.appTop (pr2.appTop (resR ⊤ r)) = h.appTop (resR ⊤ r) := fun r => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hl2]
  have hover : (l ≫ xActHom) ≫ xProj = πS := by
    rw [Category.assoc, show xActHom ≫ xProj = pr2 ≫ xProj from toXScheme_over _ _,
      ← Category.assoc, hl2, hh]
  refine hom_xScheme_ext_gen πS hover (toXScheme_over _ _) ?_ ?_ ?_
  · change l.appTop (xActHom.appTop (resR ⊤ rx)) = _
    rw [xActHom, scaleXHom_rx, map_mul, hlu, hpr2, scaleXHom_rx]
  · change l.appTop (xActHom.appTop (resR ⊤ ry)) = _
    rw [xActHom, scaleXHom_ry, map_mul, hlui, hpr2, scaleXHom_ry]
  · change l.appTop (xActHom.appTop (resR ⊤ rw0)) = _
    rw [xActHom, scaleXHom_rw0, hpr2, scaleXHom_rw0]

/-- The algebraic `T¹`-action `t · (x, y, w) = (t x, t⁻¹ y, w)` on `xScheme`. -/
noncomputable def xAct : AlgTorusAction 1 xScheme xProj where
  act := xActHom
  over := toXScheme_over _ _
  one_act {S} πS h hh := by
    rw [applyTorusAct_xActHom]
    refine hom_xScheme_ext_gen πS (toXScheme_over _ _) hh ?_ ?_ ?_
    · rw [scaleXHom_rx]; simp
    · rw [scaleXHom_ry]; simp
    · rw [scaleXHom_rw0]
  mul_act {S} πS u₁ u₂ h hh := by
    let g1 := applyTorusActOver xActHom (toXScheme_over _ _) πS u₂ h hh
    change applyTorusAct xActHom πS u₁ g1.1 g1.2 = applyTorusAct xActHom πS (u₁ * u₂) h hh
    rw [applyTorusAct_xActHom, applyTorusAct_xActHom]
    have hstep1 : g1.1 = scaleXHom πS (u₂ 0) h hh := applyTorusAct_xActHom πS u₂ h hh
    refine hom_xScheme_ext_gen πS (toXScheme_over _ _) (toXScheme_over _ _) ?_ ?_ ?_
    · rw [scaleXHom_rx, scaleXHom_rx, hstep1, scaleXHom_rx, Pi.mul_apply, Units.val_mul, mul_assoc]
    · rw [scaleXHom_ry, scaleXHom_ry, hstep1, scaleXHom_ry, Pi.mul_apply, mul_inv_rev,
        Units.val_mul]
      ring
    · rw [scaleXHom_rw0, scaleXHom_rw0, hstep1, scaleXHom_rw0]

lemma xAct_actBy_resR (t : Fin 1 → ℂˣ) :
    (xAct.actBy t).appTop (resR ⊤ rx) = resR ⊤ (algebraMap ℂ RRing (t 0 : ℂ) * rx) ∧
    (xAct.actBy t).appTop (resR ⊤ ry) = resR ⊤ (algebraMap ℂ RRing (((t 0)⁻¹ : ℂˣ) : ℂ) * ry) ∧
    (xAct.actBy t).appTop (resR ⊤ rw0) = resR ⊤ rw0 := by
  have heq : xAct.actBy t = scaleXHom xProj
      (Units.map (sectionRingHom xProj ⊤).toMonoidHom (t 0)) (𝟙 xScheme)
      (Category.id_comp xProj) :=
    applyTorusAct_xActHom xProj _ (𝟙 xScheme) (Category.id_comp xProj)
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · rw [scaleXHom_rx, map_mul, resR_algebraMap]; rfl
  · rw [scaleXHom_ry, map_mul, resR_algebraMap, ← map_inv]; rfl
  · rw [scaleXHom_rw0]; rfl

lemma xAct_actBy_app_resR (t : Fin 1 → ℂˣ) (U : xScheme.Opens) :
    (xAct.actBy t).app U (resR U rx) =
      resR ((xAct.actBy t) ⁻¹ᵁ U) (algebraMap ℂ RRing (t 0 : ℂ) * rx) ∧
    (xAct.actBy t).app U (resR U ry) =
      resR ((xAct.actBy t) ⁻¹ᵁ U) (algebraMap ℂ RRing (((t 0)⁻¹ : ℂˣ) : ℂ) * ry) := by
  have hnat : ∀ r : RRing, (xAct.actBy t).app U (resR U r) =
      xScheme.presheaf.map (homOfLE le_top).op ((xAct.actBy t).appTop (resR ⊤ r)) := fun r => by
    rw [← resR_res (le_top : U ≤ ⊤) r]
    have hn := ConcreteCategory.congr_hom
      ((xAct.actBy t).naturality (homOfLE (le_top : U ≤ ⊤)).op) (resR ⊤ r)
    exact hn
  obtain ⟨hx, hy, -⟩ := xAct_actBy_resR t
  exact ⟨by rw [hnat, hx, resR_res], by rw [hnat, hy, resR_res]⟩

lemma isEffective_xAct : xAct.IsEffective := by
  intro t ht
  ext i; rw [Subsingleton.elim i 0]
  have hx := (xAct_actBy_resR t).1
  rw [ht, Scheme.Hom.id_appTop, CommRingCat.id_apply] at hx
  have hrx : rx = algebraMap ℂ RRing (t 0 : ℂ) * rx :=
    (Scheme.ΓSpecIso (CommRingCat.of RRing)).commRingCatIsoToRingEquiv.symm.injective hx
  obtain ⟨s24, hs24⟩ := IsAlgClosed.exists_pow_nat_eq (24 : ℂ) (show 0 < 2 by omega)
  have hs24_ne : s24 ≠ 0 := by rintro rfl; norm_num at hs24
  let φ : RRing →ₐ[ℂ] ℂ := rringLift 1 1 (Units.mk0 s24 hs24_ne) (by simp [hs24]; norm_num)
  have h1 := congr_arg φ hrx
  rw [map_mul, φ.commutes, show φ rx = 1 from rringLift_rx _ _ _ _] at h1
  simpa using h1.symm

lemma isFundamentalDeriv_xAct (U : xScheme.Opens) (hU : IsAffineOpen U) :
    letI : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
    IsFundamentalDeriv xAct 0 U hU
      (resR U rx • openDeriv derivX U - resR U ry • openDeriv derivY U) := by
  let B : Type _ := Γ(xScheme, U)
  let _ : Algebra ℂ B := (sectionRingHom xProj U).toAlgebra
  let _ : IsScalarTower ℂ B B := section_scalarTower B
  let DX : Derivation ℂ B B := openDeriv derivX U
  let DY : Derivation ℂ B B := openDeriv derivY U
  let DU : Derivation ℂ B B := resR U rx • DX - resR U ry • DY
  have hDUx : DU (resR U rx) = resR U rx := by
    simp only [DU, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul,
      show DX (resR U rx) = resR U (derivX rx) from openDeriv_resR derivX U rx,
      show DY (resR U rx) = resR U (derivY rx) from openDeriv_resR derivY U rx,
      derivX_rx, derivY_rx, map_one, map_zero, mul_one, mul_zero, sub_zero]
  have hDUy : DU (resR U ry) = -resR U ry := by
    simp only [DU, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul,
      show DX (resR U ry) = resR U (derivX ry) from openDeriv_resR derivX U ry,
      show DY (resR U ry) = resR U (derivY ry) from openDeriv_resR derivY U ry,
      derivX_ry, derivY_ry, map_one, map_zero, mul_one, mul_zero, zero_sub]
  have hDUw : DU (resR U rw0) = 0 := by
    obtain ⟨cx, hcx, hdxw⟩ := (exists_rring_deriv 1 0).choose_spec.2.2
    obtain ⟨cy, hcy, hdyw⟩ := (exists_rring_deriv 0 1).choose_spec.2.2
    have h1 : DU (resR U rw0) = resR U (rx * derivX rw0 - ry * derivY rw0) := by
      simp only [DU, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul,
        show DX (resR U rw0) = resR U (derivX rw0) from openDeriv_resR derivX U rw0,
        show DY (resR U rw0) = resR U (derivY rw0) from openDeriv_resR derivY U rw0,
        map_sub, map_mul]
    have h2 : rx * derivX rw0 - ry * derivY rw0 = 0 := by
      have h2u : IsUnit ((2 : RRing) * rw0) := by
        have h2c : IsUnit (2 : RRing) := by
          have h := (isUnit_iff_ne_zero.mpr (two_ne_zero' ℂ)).map (algebraMap ℂ RRing)
          rwa [map_ofNat] at h
        exact h2c.mul rw0_isUnit
      apply h2u.mul_left_cancel
      rw [mul_zero]
      calc (2 : RRing) * rw0 * (rx * derivX rw0 - ry * derivY rw0)
          = rx * ((2 : RRing) * rw0 * cx) - ry * ((2 : RRing) * rw0 * cy) := by
              rw [show derivX rw0 = cx from hdxw, show derivY rw0 = cy from hdyw]; ring
        _ = 0 := by rw [hcx, hcy]; ring
    rw [h1, h2, map_zero]
  let DB := DualNumber B
  let p0 : Spec (CommRingCat.of DB) ⟶ xScheme :=
    Spec.map (CommRingCat.ofHom (algebraMap B DB)) ≫ hU.fromSpec
  let πD : Spec (CommRingCat.of DB) ⟶ specC := p0 ≫ xProj
  let eTop : DBˣ →* Γ(Spec (CommRingCat.of DB), ⊤)ˣ :=
    Units.map (Scheme.ΓSpecIso (CommRingCat.of DB)).inv.hom.toMonoidHom
  let uInf : Fin 1 → Γ(Spec (CommRingCat.of DB), ⊤)ˣ :=
    fun j => eTop (dualBasisUnits B 0 j)
  let actInf : Spec (CommRingCat.of DB) ⟶ xScheme :=
    applyTorusAct xAct.act πD uInf p0 rfl
  have hactInf_eq : actInf = scaleXHom πD (uInf 0) p0 rfl :=
    applyTorusAct_xActHom πD uInf p0 rfl
  let dualDer : B →+* DB :=
    { toFun := fun b => algebraMap B DB b + algebraMap B DB (DU b) * DualNumber.eps
      map_one' := by simp [Derivation.map_one_eq_zero]
      map_zero' := by simp
      map_add' := fun a b => by simp only [map_add, add_mul]; ring
      map_mul' := fun a b => by
        rw [dual_lin_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact congr_arg (fun t => algebraMap B DB (a * b) + algebraMap B DB t * DualNumber.eps)
          (by ring) }
  have hr0 : ∀ s : RRing, resR ⊤ s = (Scheme.ΓSpecIso (.of RRing)).inv s := fun s => by
    change xScheme.presheaf.map (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)).op _ = _
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
      xScheme.presheaf.map_id]; rfl
  let pullTop : RRing →+* DB :=
    (actInf.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of DB)).hom).hom.comp (resR ⊤)
  have hp0_resR : ∀ r : RRing,
      (Scheme.ΓSpecIso (CommRingCat.of DB)).hom (p0.appTop (resR ⊤ r)) =
        algebraMap B DB (resR U r) := fun r => by
    dsimp only [p0]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hr0 r]
    have hf : hU.fromSpec.appTop ((Scheme.ΓSpecIso (.of RRing)).inv r) =
        (Scheme.ΓSpecIso Γ(xScheme, U)).inv (resR U r) := by
      have hfs := ConcreteCategory.congr_hom (hU.fromSpec_app_of_le ⊤ (le_top : U ≤ ⊤))
        ((Scheme.ΓSpecIso (.of RRing)).inv r)
      exact hfs
    rw [hf]
    have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap B DB))
    have hn2 := congr_arg (· ≫ (Scheme.ΓSpecIso (CommRingCat.of DB)).hom) hn
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hn2
    exact ConcreteCategory.congr_hom hn2.symm (resR U r)
  have hpull_eq : pullTop = dualDer.comp (resR U) := by
    let _ : Algebra ℂ DB := ((algebraMap B DB).comp (algebraMap ℂ B)).toAlgebra
    have hnatC := (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap ℂ RRing))).symm
    have hcomm1 : ∀ c : ℂ, pullTop (algebraMap ℂ RRing c) = algebraMap ℂ DB c := fun c => by
      have hact_ov : actInf ≫ xProj = πD := by rw [hactInf_eq]; exact toXScheme_over _ _
      have h1 := ConcreteCategory.congr_hom (congr_arg Scheme.Hom.appTop hact_ov)
        ((Scheme.ΓSpecIso (.of ℂ)).inv c)
      have hL0 : (actInf ≫ xProj).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c) =
          actInf.appTop (resR ⊤ (algebraMap ℂ RRing c)) := by
        rw [hr0]
        exact congr_arg actInf.appTop (ConcreteCategory.congr_hom hnatC c)
      have hR0 : πD.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c) =
          p0.appTop (resR ⊤ (algebraMap ℂ RRing c)) := by
        rw [hr0]
        exact congr_arg p0.appTop (ConcreteCategory.congr_hom hnatC c)
      rw [hL0, hR0] at h1
      exact (congr_arg (Scheme.ΓSpecIso (.of DB)).hom h1).trans
        (by rw [hp0_resR, resR_algebraMap]; rfl)
    have hcomm2 : ∀ c : ℂ, dualDer (resR U (algebraMap ℂ RRing c)) = algebraMap ℂ DB c :=
      fun c => by
        rw [resR_algebraMap]
        change algebraMap B DB (algebraMap ℂ B c) +
          algebraMap B DB (DU (algebraMap ℂ B c)) * DualNumber.eps = _
        rw [Derivation.map_algebraMap, map_zero, zero_mul, add_zero]; rfl
    let a1 : RRing →ₐ[ℂ] DB := ⟨pullTop, hcomm1⟩
    let a2 : RRing →ₐ[ℂ] DB := ⟨dualDer.comp (resR U), hcomm2⟩
    have hu0 : (Scheme.ΓSpecIso (.of DB)).hom (uInf 0 : Γ(Spec (.of DB), ⊤)) =
        1 + DualNumber.eps := by
      change ((Scheme.ΓSpecIso (.of DB)).inv ≫ (Scheme.ΓSpecIso (.of DB)).hom)
        (dualBasisUnits B 0 0 : DB) = _
      rw [Iso.inv_hom_id]; simp [dualBasisUnits]
    have hu0i : (Scheme.ΓSpecIso (.of DB)).hom
        (((uInf 0)⁻¹ : Γ(Spec (.of DB), ⊤)ˣ) : Γ(Spec (.of DB), ⊤)) =
        1 - DualNumber.eps := by
      have h1 : (uInf 0)⁻¹ = eTop (dualBasisUnits B 0 0)⁻¹ := (map_inv eTop _).symm
      rw [h1]
      change ((Scheme.ΓSpecIso (.of DB)).inv ≫ (Scheme.ΓSpecIso (.of DB)).hom)
        (((dualBasisUnits B 0 0)⁻¹ : DBˣ) : DB) = _
      rw [Iso.inv_hom_id]; simp [dualBasisUnits]
    have ha : a1 = a2 := rring_algHom_ext
      (by change (Scheme.ΓSpecIso (.of DB)).hom (actInf.appTop (resR ⊤ rx)) = dualDer (resR U rx)
          rw [hactInf_eq, scaleXHom_rx, map_mul, hu0, hp0_resR]
          change (1 + DualNumber.eps) * algebraMap B DB (resR U rx) =
            algebraMap B DB (resR U rx) + algebraMap B DB (DU (resR U rx)) * DualNumber.eps
          rw [hDUx]; ring)
      (by change (Scheme.ΓSpecIso (.of DB)).hom (actInf.appTop (resR ⊤ ry)) = dualDer (resR U ry)
          rw [hactInf_eq, scaleXHom_ry, map_mul, hu0i, hp0_resR]
          change (1 - DualNumber.eps) * algebraMap B DB (resR U ry) =
            algebraMap B DB (resR U ry) + algebraMap B DB (DU (resR U ry)) * DualNumber.eps
          rw [hDUy, map_neg]; ring)
      (by change (Scheme.ΓSpecIso (.of DB)).hom (actInf.appTop (resR ⊤ rw0)) = dualDer (resR U rw0)
          rw [hactInf_eq, scaleXHom_rw0, hp0_resR]
          change _ = algebraMap B DB (resR U rw0) +
            algebraMap B DB (DU (resR U rw0)) * DualNumber.eps
          rw [hDUw, map_zero, zero_mul, add_zero])
    exact congr_arg AlgHom.toRingHom ha
  have hspec_hom : ∀ φ : RRing →+* DB,
      (∀ s : RRing, (Scheme.ΓSpecIso (.of DB)).hom
        ((Spec.map (CommRingCat.ofHom φ)).appTop (resR ⊤ s)) = φ s) := fun φ s => by
    have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
    have h1 := congr_arg (Scheme.ΓSpecIso (.of DB)).hom (ConcreteCategory.congr_hom hn s)
    have h2 : (Scheme.ΓSpecIso (.of DB)).hom ((Scheme.ΓSpecIso (.of DB)).inv (φ s)) = φ s :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of DB)).inv_hom_id (φ s)
    rw [hr0 s]; exact h1.symm.trans h2
  have hlands : (⊤ : (Spec (CommRingCat.of DB)).Opens) ≤ actInf ⁻¹ᵁ U := by
    have hact_spec : actInf = Spec.map (CommRingCat.ofHom pullTop) :=
      hom_xScheme_ext fun s =>
        (Scheme.ΓSpecIso (.of DB)).commRingCatIsoToRingEquiv.injective (hspec_hom pullTop s).symm
    have hp0_spec : p0 = Spec.map (CommRingCat.ofHom ((algebraMap B DB).comp (resR U))) :=
      hom_xScheme_ext fun s =>
        (Scheme.ΓSpecIso (.of DB)).commRingCatIsoToRingEquiv.injective
          ((hp0_resR s).trans (hspec_hom ((algebraMap B DB).comp (resR U)) s).symm)
    intro q _
    have hqp : actInf.base q = p0.base q := by
      apply PrimeSpectrum.ext; ext r
      have h1 : r ∈ (actInf.base q).asIdeal ↔ pullTop r ∈ q.asIdeal := by rw [hact_spec]; rfl
      have h2 : r ∈ (p0.base q).asIdeal ↔ algebraMap B DB (resR U r) ∈ q.asIdeal := by
        rw [hp0_spec]; rfl
      rw [h1, h2, hpull_eq]
      change algebraMap B DB (resR U r) +
        algebraMap B DB (DU (resR U r)) * DualNumber.eps ∈ q.asIdeal ↔
        algebraMap B DB (resR U r) ∈ q.asIdeal
      have heps : algebraMap B DB (DU (resR U r)) * DualNumber.eps ∈ q.asIdeal :=
        q.isPrime.mem_of_pow_mem 2 (by
          rw [mul_pow, sq DualNumber.eps, DualNumber.eps_mul_eps, mul_zero]
          exact q.asIdeal.zero_mem)
      exact ⟨fun h => by simpa using q.asIdeal.sub_mem h heps, fun h => q.asIdeal.add_mem h heps⟩
    change actInf.base q ∈ (U : Set xScheme)
    rw [hqp, ← hU.range_fromSpec]; exact ⟨_, rfl⟩
  refine ⟨hlands, fun f => ?_⟩
  let pullU : B →+* DB :=
    (actInf.app U ≫ (Spec (CommRingCat.of DB)).presheaf.map (homOfLE hlands).op ≫
      (Scheme.ΓSpecIso (CommRingCat.of DB)).hom).hom
  change pullU f = dualDer f
  have hpullU_resR : ∀ r : RRing, pullU (resR U r) = dualDer (resR U r) := fun r => by
    have h1 : pullU (resR U r) = pullTop r := by
      have hnat := ConcreteCategory.congr_hom
        (actInf.naturality (homOfLE (le_top : U ≤ ⊤)).op) (resR ⊤ r)
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply, resR_res] at hnat
      change (Scheme.ΓSpecIso (.of DB)).hom
        ((Spec (.of DB)).presheaf.map (homOfLE hlands).op (actInf.app U (resR U r))) =
        (Scheme.ΓSpecIso (.of DB)).hom (actInf.appTop (resR ⊤ r))
      congr 1
      rw [show actInf.app U (resR U r) =
        (Spec (.of DB)).presheaf.map (homOfLE (le_top : actInf ⁻¹ᵁ U ≤ ⊤)).op
          (actInf.appTop (resR ⊤ r)) from hnat]
      have hcomp : (Spec (.of DB)).presheaf.map (homOfLE (le_top : actInf ⁻¹ᵁ U ≤ ⊤)).op ≫
          (Spec (.of DB)).presheaf.map (homOfLE hlands).op = 𝟙 _ := by
        rw [← (Spec (.of DB)).presheaf.map_comp, ← op_comp,
          Subsingleton.elim (homOfLE hlands ≫ homOfLE (le_top : actInf ⁻¹ᵁ U ≤ ⊤)) (𝟙 ⊤),
          op_id, (Spec (.of DB)).presheaf.map_id]
      exact ConcreteCategory.congr_hom hcomp (actInf.appTop (resR ⊤ r))
    rw [h1, hpull_eq]; rfl
  obtain ⟨n, c, g, a, hga, hsum⟩ := affineOpen_local_clear hU f
  have hloc : ∀ i : Fin n,
      algebraMap B DB ((resR U (g i)) ^ 2) * (pullU f - dualDer f) = 0 := fun i => by
    have h1 : dualDer (resR U (g i)) * pullU f = dualDer (resR U (a i)) := by
      rw [← hpullU_resR (g i), ← hpullU_resR (a i), ← map_mul, hga i]
    have h2 : dualDer (resR U (g i)) * dualDer f = dualDer (resR U (a i)) := by
      rw [← map_mul, hga i]
    have hdiff : dualDer (resR U (g i)) * (pullU f - dualDer f) = 0 := by
      rw [mul_sub, h1, h2, sub_self]
    let conj : DB := algebraMap B DB (resR U (g i)) +
      algebraMap B DB (-DU (resR U (g i))) * DualNumber.eps
    have hconj : conj * dualDer (resR U (g i)) = algebraMap B DB ((resR U (g i)) ^ 2) := by
      change _ * (algebraMap B DB (resR U (g i)) +
        algebraMap B DB (DU (resR U (g i))) * DualNumber.eps) = _
      rw [dual_lin_mul, ← sq, show resR U (g i) * DU (resR U (g i)) +
        -DU (resR U (g i)) * resR U (g i) = 0 by ring, map_zero, zero_mul, add_zero]
    rw [← hconj, mul_assoc, hdiff, mul_zero]
  have hone : (1 : DB) = ∑ i : Fin n,
      algebraMap B DB (c i) * algebraMap B DB ((resR U (g i)) ^ 2) := by
    simp_rw [← map_mul, ← map_sum, hsum, map_one]
  refine sub_eq_zero.mp ?_
  calc pullU f - dualDer f
      = 1 * (pullU f - dualDer f) := (one_mul _).symm
    _ = ∑ i : Fin n, algebraMap B DB (c i) *
          (algebraMap B DB ((resR U (g i)) ^ 2) * (pullU f - dualDer f)) := by
        rw [hone, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hloc i, mul_zero]

lemma evalTwoForm_xSymp (U : xScheme.Opens) (hU : IsAffineOpen U) :
    letI : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
    letI : IsScalarTower ℂ Γ(xScheme, U) Γ(xScheme, U) := section_scalarTower Γ(xScheme, U)
    ∀ D₁ D₂ : Derivation ℂ Γ(xScheme, U) Γ(xScheme, U),
      evalTwoForm Γ(xScheme, U) (xSymp.form U hU) D₁ D₂ =
        D₁ (resR U rx) * D₂ (resR U ry) - D₂ (resR U rx) * D₁ (resR U ry) := by
  let _ : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
  let _ : IsScalarTower ℂ Γ(xScheme, U) Γ(xScheme, U) := section_scalarTower Γ(xScheme, U)
  intro D₁ D₂
  exact evalTwoForm_ιMulti Γ(xScheme, U) (resR U rx) (resR U ry) D₁ D₂

lemma evalTwoForm_xSymp_moment (U : xScheme.Opens) (hU : IsAffineOpen U) :
    letI : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
    letI : IsScalarTower ℂ Γ(xScheme, U) Γ(xScheme, U) := section_scalarTower Γ(xScheme, U)
    let DU : Derivation ℂ Γ(xScheme, U) Γ(xScheme, U) :=
      resR U rx • openDeriv derivX U - resR U ry • openDeriv derivY U
    ∀ E : Derivation ℂ Γ(xScheme, U) Γ(xScheme, U),
      evalTwoForm Γ(xScheme, U) (xSymp.form U hU) DU E =
        E (xScheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (resR ⊤ (rx * ry))) := by
  let B : Type _ := Γ(xScheme, U)
  let _ : Algebra ℂ B := (sectionRingHom xProj U).toAlgebra
  let _ : IsScalarTower ℂ B B := section_scalarTower B
  let DX : Derivation ℂ B B := openDeriv derivX U
  let DY : Derivation ℂ B B := openDeriv derivY U
  let DU : Derivation ℂ B B := resR U rx • DX - resR U ry • DY
  have hDUx : DU (resR U rx) = resR U rx := by
    change resR U rx * DX (resR U rx) - resR U ry * DY (resR U rx) = resR U rx
    rw [show DX (resR U rx) = resR U (derivX rx) from openDeriv_resR derivX U rx,
      show DY (resR U rx) = resR U (derivY rx) from openDeriv_resR derivY U rx,
      derivX_rx, derivY_rx, map_one, map_zero, mul_one, mul_zero, sub_zero]
  have hDUy : DU (resR U ry) = -resR U ry := by
    change resR U rx * DX (resR U ry) - resR U ry * DY (resR U ry) = -resR U ry
    rw [show DX (resR U ry) = resR U (derivX ry) from openDeriv_resR derivX U ry,
      show DY (resR U ry) = resR U (derivY ry) from openDeriv_resR derivY U ry,
      derivX_ry, derivY_ry, map_one, map_zero, mul_one, mul_zero, zero_sub]
  intro _ E
  have hL : evalTwoForm B (xSymp.form U hU) DU E =
      resR U rx * E (resR U ry) - E (resR U rx) * (-resR U ry) := by
    rw [evalTwoForm_xSymp U hU DU E, hDUx, hDUy]
  rw [hL, resR_res (le_top : U ≤ ⊤) (rx * ry), (resR U).map_mul rx ry,
    E.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma isHamiltonian_xAct : IsHamiltonianAction xSymp xAct := by
  refine ⟨?_, ?_⟩
  · -- `T¹`-invariance of `ω = dx ∧ dy`.
    intro t U V hU hV hVU
    let _ : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
    let _ : Algebra ℂ Γ(xScheme, V) := (sectionRingHom xProj V).toAlgebra
    let _ : IsScalarTower ℂ Γ(xScheme, V) Γ(xScheme, V) := section_scalarTower Γ(xScheme, V)
    obtain ⟨hx, hy⟩ := xAct_actBy_app_resR t U
    unfold pullbackTwoForm; dsimp only
    have hform : xSymp.form U hU =
        (letI : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
         exteriorPower.ιMulti Γ(xScheme, U) 2
           ![KaehlerDifferential.D ℂ Γ(xScheme, U) (resR U rx),
             KaehlerDifferential.D ℂ Γ(xScheme, U) (resR U ry)]) := rfl
    rw [hform, mapTwoForm_ιMulti]
    have hdx : KaehlerDifferential.D ℂ Γ(xScheme, V)
        (((xAct.actBy t).app U ≫ xScheme.presheaf.map (homOfLE hVU).op) (resR U rx)) =
        sectionRingHom xProj V (t 0 : ℂ) • KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx) := by
      rw [CommRingCat.comp_apply, hx, resR_res, map_mul, resR_algebraMap]
      change KaehlerDifferential.D ℂ Γ(xScheme, V) ((t 0 : ℂ) • resR V rx) = _
      rw [Derivation.map_smul, ← IsScalarTower.algebraMap_smul Γ(xScheme, V) (t 0 : ℂ)]; rfl
    have hdy : KaehlerDifferential.D ℂ Γ(xScheme, V)
        (((xAct.actBy t).app U ≫ xScheme.presheaf.map (homOfLE hVU).op) (resR U ry)) =
        sectionRingHom xProj V (((t 0)⁻¹ : ℂˣ) : ℂ) •
          KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry) := by
      rw [CommRingCat.comp_apply, hy, resR_res, map_mul, resR_algebraMap]
      change KaehlerDifferential.D ℂ Γ(xScheme, V) ((((t 0)⁻¹ : ℂˣ) : ℂ) • resR V ry) = _
      rw [Derivation.map_smul,
        ← IsScalarTower.algebraMap_smul Γ(xScheme, V) (((t 0)⁻¹ : ℂˣ) : ℂ)]; rfl
    let ι := exteriorPower.ιMulti Γ(xScheme, V) 2 (M := Ω[Γ(xScheme, V)⁄ℂ])
    have hlhs : ι ![KaehlerDifferential.D ℂ Γ(xScheme, V)
          (((xAct.actBy t).app U ≫ xScheme.presheaf.map (homOfLE hVU).op) (resR U rx)),
        KaehlerDifferential.D ℂ Γ(xScheme, V)
          (((xAct.actBy t).app U ≫ xScheme.presheaf.map (homOfLE hVU).op) (resR U ry))] =
        ι ![sectionRingHom xProj V (t 0 : ℂ) • KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx),
          sectionRingHom xProj V (((t 0)⁻¹ : ℂˣ) : ℂ) •
            KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)] :=
      congr_arg ι (funext fun i => by fin_cases i; exact hdx; exact hdy)
    refine hlhs.trans ?_
    change _ = ι _
    have h0 := ι.map_update_smul
      ![KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx),
        sectionRingHom xProj V (((t 0)⁻¹ : ℂˣ) : ℂ) •
          KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)]
      0 (sectionRingHom xProj V (t 0 : ℂ))
      (KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx))
    have h1 := ι.map_update_smul
      ![KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx),
        KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)]
      1 (sectionRingHom xProj V (((t 0)⁻¹ : ℂˣ) : ℂ))
      (KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry))
    have hupd0 : Function.update
        ![KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx),
          sectionRingHom xProj V (((t 0)⁻¹ : ℂˣ) : ℂ) •
            KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)] 0
        (sectionRingHom xProj V (t 0 : ℂ) • KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx)) =
        ![sectionRingHom xProj V (t 0 : ℂ) • KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx),
          sectionRingHom xProj V (((t 0)⁻¹ : ℂˣ) : ℂ) •
            KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)] := by
      ext i; fin_cases i <;> rfl
    have hupd0' : Function.update
        ![KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx),
          sectionRingHom xProj V (((t 0)⁻¹ : ℂˣ) : ℂ) •
            KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)] 0
        (KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx)) =
        ![KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx),
          sectionRingHom xProj V (((t 0)⁻¹ : ℂˣ) : ℂ) •
            KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)] := by
      ext i; fin_cases i <;> rfl
    have hupd1 : Function.update
        ![KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx),
          KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)] 1
        (sectionRingHom xProj V (((t 0)⁻¹ : ℂˣ) : ℂ) •
          KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)) =
        ![KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx),
          sectionRingHom xProj V (((t 0)⁻¹ : ℂˣ) : ℂ) •
            KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)] := by
      ext i; fin_cases i <;> rfl
    have hupd1' : Function.update
        ![KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx),
          KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)] 1
        (KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)) =
        ![KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V rx),
          KaehlerDifferential.D ℂ Γ(xScheme, V) (resR V ry)] := by
      ext i; fin_cases i <;> rfl
    rw [hupd0, hupd0'] at h0; rw [hupd1, hupd1'] at h1
    rw [h0, h1, smul_smul, ← map_mul, Units.mul_inv, map_one, one_smul]
  · -- Moment map `μ = x y` with fundamental vector field `x ∂_x - y ∂_y`.
    refine ⟨fun _ => resR ⊤ (rx * ry), fun t i => ?_, fun i U hU => ?_⟩
    · dsimp only
      obtain ⟨hx, hy, -⟩ := xAct_actBy_resR t
      rw [map_mul (resR ⊤), map_mul (xAct.actBy t).appTop.hom, hx, hy, ← map_mul (resR ⊤),
        ← map_mul (resR ⊤)]
      refine congr_arg (resR ⊤) ?_
      calc (algebraMap ℂ RRing (t 0 : ℂ) * rx) *
              (algebraMap ℂ RRing (((t 0)⁻¹ : ℂˣ) : ℂ) * ry)
          = algebraMap ℂ RRing ((t 0 : ℂ) * (((t 0)⁻¹ : ℂˣ) : ℂ)) * (rx * ry) := by
              rw [map_mul]; ring
        _ = rx * ry := by rw [Units.mul_inv, map_one, one_mul]
    · have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      let _ : Algebra ℂ Γ(xScheme, U) := (sectionRingHom xProj U).toAlgebra
      exact ⟨resR U rx • openDeriv derivX U - resR U ry • openDeriv derivY U,
        isFundamentalDeriv_xAct U hU, evalTwoForm_xSymp_moment U hU⟩

lemma not_nil_rZ_germ (x : xScheme) (c : ℂ) :
    ¬ IsNilpotent
      (xScheme.presheaf.germ ⊤ x trivial (resR ⊤ rZ - sectionRingHom xProj ⊤ c)) := by
  rintro ⟨k, hk⟩
  let d : RRing := rZ - algebraMap ℂ RRing c
  have heq : (resR ⊤ rZ - sectionRingHom xProj ⊤ c) ^ k = resR ⊤ (d ^ k) := by
    rw [map_pow, map_sub, resR_algebraMap]
  rw [← map_pow, heq] at hk
  have hzero : xScheme.presheaf.germ ⊤ x trivial (resR ⊤ (d ^ k)) =
      xScheme.presheaf.germ ⊤ x trivial 0 := by rwa [map_zero]
  obtain ⟨W, hxW, j1, _, heqW⟩ :=
    xScheme.presheaf.germ_eq (U := ⊤) (V := ⊤) x trivial trivial _ _ hzero
  have hev := congr_arg (fun s : Γ(xScheme, W) => s.1 ⟨x, hxW⟩) heqW
  let _ : x.asIdeal.IsPrime := x.isPrime
  have h0 : algebraMap RRing (Localization.AtPrime x.asIdeal) (d ^ k) = 0 := hev
  have hle : x.asIdeal.primeCompl ≤ nonZeroDivisors RRing :=
    fun y hy => mem_nonZeroDivisors_of_ne_zero fun h => hy (h ▸ x.asIdeal.zero_mem)
  have hinj : Function.Injective (algebraMap RRing (Localization.AtPrime x.asIdeal)) :=
    IsLocalization.injective (Localization.AtPrime x.asIdeal) hle
  have hpow0 : d ^ k = 0 := hinj (h0.trans (map_zero _).symm)
  exact rZ_ne_const c (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0))

lemma rZ_inv (t : Fin 1 → ℂˣ) : (xAct.actBy t).appTop (resR ⊤ rZ) = resR ⊤ rZ := by
  obtain ⟨hx, hy, -⟩ := xAct_actBy_resR t
  have hc : (xAct.actBy t).appTop (resR ⊤ (algebraMap ℂ RRing 2)) =
      resR ⊤ (algebraMap ℂ RRing 2) := by
    rw [resR_algebraMap]
    have hov : xAct.actBy t ≫ xProj = xProj :=
      (applyTorusActOver xAct.act xAct.over xProj
        (fun i => Units.map (sectionRingHom xProj ⊤).toMonoidHom (t i))
        (𝟙 xScheme) (Category.id_comp xProj)).2
    have h1 := ConcreteCategory.congr_hom (congr_arg Scheme.Hom.appTop hov)
      ((Scheme.ΓSpecIso (.of ℂ)).inv 2)
    have hs2 : sectionRingHom xProj ⊤ 2 = xProj.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv 2) := by
      change xScheme.presheaf.map (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)).op _ = _
      rw [Subsingleton.elim (homOfLE (le_top : (⊤ : xScheme.Opens) ≤ ⊤)) (𝟙 ⊤), op_id,
        xScheme.presheaf.map_id]; rfl
    rw [hs2]; exact h1
  dsimp only [rZ]
  rw [map_add (resR ⊤), map_mul (resR ⊤), map_add (xAct.actBy t).appTop.hom,
    map_mul (xAct.actBy t).appTop.hom, hx, hy, hc, ← map_mul (resR ⊤), ← map_mul (resR ⊤)]
  congr 2
  calc (algebraMap ℂ RRing (t 0 : ℂ) * rx) *
          (algebraMap ℂ RRing (((t 0)⁻¹ : ℂˣ) : ℂ) * ry)
      = algebraMap ℂ RRing ((t 0 : ℂ) * (((t 0)⁻¹ : ℂˣ) : ℂ)) * (rx * ry) := by
          rw [map_mul]; ring
    _ = rx * ry := by rw [Units.mul_inv, map_one, one_mul]

lemma rw0_inv (t : Fin 1 → ℂˣ) : (xAct.actBy t).appTop (resR ⊤ rw0) = resR ⊤ rw0 :=
  (xAct_actBy_resR t).2.2

end Counterexample

end Mathoverflow456295

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456295.main) := by
  intro hmain
  obtain ⟨D, U, e, he_over, he_eq⟩ :=
    hmain 1 Mathoverflow456295.xScheme Mathoverflow456295.xProj Nat.one_pos
      Mathoverflow456295.isVariety_xScheme Mathoverflow456295.connected_xScheme
      Mathoverflow456295.dim_xScheme Mathoverflow456295.isProjectiveOverAffinization_xScheme
      Mathoverflow456295.xSymp Mathoverflow456295.xAct Mathoverflow456295.isEffective_xAct
      Mathoverflow456295.isHamiltonian_xAct
  have hne : Nonempty Mathoverflow456295.xScheme :=
    Mathoverflow456295.connected_xScheme.toNonempty
  have hZW : Mathoverflow456295.resR ⊤ Mathoverflow456295.rw0 ^ 2 =
      Mathoverflow456295.resR ⊤ Mathoverflow456295.rZ ^ 3 -
        Mathoverflow456295.resR ⊤ Mathoverflow456295.rZ := by
    simp only [← map_pow, ← map_sub, Mathoverflow456295.rw0_sq]
  exact Mathoverflow456295.no_hypertoric1_open_elliptic Mathoverflow456295.xAct hne
    (Mathoverflow456295.resR ⊤ Mathoverflow456295.rZ)
    (Mathoverflow456295.resR ⊤ Mathoverflow456295.rw0)
    hZW Mathoverflow456295.rZ_inv Mathoverflow456295.rw0_inv
    Mathoverflow456295.not_nil_rZ_germ D U e he_over he_eq
