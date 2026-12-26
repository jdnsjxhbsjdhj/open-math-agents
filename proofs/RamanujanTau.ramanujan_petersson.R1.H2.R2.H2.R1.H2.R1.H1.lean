import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree

-- Credit: @bigdegenenergy

/-!
Elementary proof of Hasse bound `OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1.H1`
for smooth short Weierstrass cubics `y^2 = x^3 + A*x + B` over finite fields of cardinality
`q = p^(m+1)` (`p >= 5`).

We work on the twisted Weierstrass curve `Wtw` over `RatFunc K`, define the degree height `ptDeg`,
prove exact duplication `ptDeg (P + P) = 4 * ptDeg P` via explicit homogeneous Bezout identities,
deduce the exact parallelogram law and quadratic form on `m • P0 + n • Q0`, compute
`ptDeg (Q0 - P0) = N_aff + 1` by factoring `(X^q - X)^2` against the numerator polynomial, and
evaluate at `(-a, 2)` to obtain `a^2 <= 4 * q`.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H1

open Polynomial Classical

section Hasse

variable {K : Type} [Field K]

private lemma charP_of_card [Fintype K] {p m : ℕ} (hp : Nat.Prime p)
    (hcard : Fintype.card K = p ^ (m + 1)) : CharP K p := by
  obtain ⟨n, _, hn⟩ := FiniteField.card K (ringChar K)
  have hprime : Nat.Prime (ringChar K) := CharP.char_is_prime K (ringChar K)
  have hdvd : ringChar K ∣ p ^ (m + 1) := by
    rw [← hcard, hn]
    exact dvd_pow_self _ n.pos.ne'
  have hrc : ringChar K = p := (Nat.prime_dvd_prime_iff_eq hprime hp).mp (hprime.dvd_of_dvd_pow hdvd)
  rw [← hrc]
  exact ringChar.charP K

private lemma two_ne_zero_of_charP {p : ℕ} [CharP K p] (hp5 : 5 ≤ p) : (2 : K) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h2)
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma three_ne_zero_of_charP {p : ℕ} [CharP K p] (hp5 : 5 ≤ p) : (3 : K) ≠ 0 := by
  intro h3
  have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp (by simpa using h3)
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private noncomputable def rfDeg (u : RatFunc K) : ℕ :=
  max u.num.natDegree u.denom.natDegree

private lemma rfDeg_algebraMap (p : K[X]) :
    rfDeg (algebraMap K[X] (RatFunc K) p) = p.natDegree := by
  simp [rfDeg, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

private lemma rfDeg_algebraMap_div_of_isCoprime {a b : K[X]} (hb : b ≠ 0) (hcop : IsCoprime a b) :
    rfDeg (algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b) =
      max a.natDegree b.natDegree := by
  set u : RatFunc K := algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b
  have hu : u.num * b = a * u.denom := by
    have h1 := RatFunc.num_div_denom u
    have hbu : algebraMap K[X] (RatFunc K) u.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr u.denom_ne_zero
    have hbb : algebraMap K[X] (RatFunc K) b ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb
    have heq : algebraMap K[X] (RatFunc K) (u.num * b) = algebraMap K[X] (RatFunc K) (a * u.denom) := by
      simp only [map_mul]
      have hdiv : algebraMap K[X] (RatFunc K) u.num / algebraMap K[X] (RatFunc K) u.denom =
          algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b := h1
      rw [div_eq_div_iff hbu hbb] at hdiv
      exact hdiv
    exact RatFunc.algebraMap_injective K heq
  have hdvd_num : a ∣ u.num := hcop.dvd_of_dvd_mul_right ⟨u.denom, by rw [mul_comm, ← hu, mul_comm]⟩
  have hdvd_num' : u.num ∣ a := (RatFunc.isCoprime_num_denom u).dvd_of_dvd_mul_right ⟨b, by rw [← hu]⟩
  have hdvd_den : b ∣ u.denom := hcop.symm.dvd_of_dvd_mul_left ⟨u.num, by rw [← hu, mul_comm]⟩
  have hdvd_den' : u.denom ∣ b := (RatFunc.isCoprime_num_denom u).symm.dvd_of_dvd_mul_left ⟨a, by rw [hu, mul_comm]⟩
  have hdeg_den : u.denom.natDegree = b.natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd hdvd_den' hb)
      (Polynomial.natDegree_le_of_dvd hdvd_den u.denom_ne_zero)
  have hdeg_num : u.num.natDegree = a.natDegree := by
    by_cases ha : a = 0
    · have hun : u.num = 0 := by
        rcases hdvd_num with ⟨k, hk⟩
        rw [ha, zero_mul] at hk
        exact hk
      rw [ha, hun]
    · have hun : u.num ≠ 0 := by
        intro h0
        rcases hdvd_num' with ⟨k, hk⟩
        rw [h0, zero_mul] at hk
        exact ha hk
      exact le_antisymm (Polynomial.natDegree_le_of_dvd hdvd_num' ha)
        (Polynomial.natDegree_le_of_dvd hdvd_num hun)
  simp only [rfDeg, hdeg_num, hdeg_den]

private lemma natDegree_add_le_of_le {p q : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p + q).natDegree ≤ n :=
  (natDegree_add_le p q).trans (max_le hp hq)

private lemma natDegree_sub_le_of_le' {p q : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p - q).natDegree ≤ n :=
  (natDegree_sub_le p q).trans (max_le hp hq)

private lemma natDegree_C_mul_monomial_le (c : K) {a b : K[X]} {i j M : ℕ}
    (ha : a.natDegree ≤ M) (hb : b.natDegree ≤ M) :
    (C c * a ^ i * b ^ j).natDegree ≤ (i + j) * M := by
  calc (C c * a ^ i * b ^ j).natDegree
      ≤ (C c * a ^ i).natDegree + (b ^ j).natDegree := natDegree_mul_le
    _ ≤ (a ^ i).natDegree + (b ^ j).natDegree := Nat.add_le_add_right (natDegree_C_mul_le c (a ^ i)) _
    _ ≤ i * a.natDegree + j * b.natDegree := add_le_add natDegree_pow_le natDegree_pow_le
    _ ≤ i * M + j * M := add_le_add (Nat.mul_le_mul_left i ha) (Nat.mul_le_mul_left j hb)
    _ = (i + j) * M := by ring

private lemma dup_bezout_a (A B : K) (a b : K[X]) :
    ((C (4 * A ^ 3 + 27 * B ^ 2) * a ^ 3 - C (A ^ 2 * B) * a ^ 2 * b +
        C (3 * A ^ 4 + 22 * A * B ^ 2) * a * b ^ 2 +
        C (3 * A ^ 3 * B + 24 * B ^ 3) * b ^ 3) *
      ((a ^ 2 - C A * b ^ 2) ^ 2 - C (8 * B) * a * b ^ 3) +
      (C (A ^ 2 * B) * a ^ 3 + C (5 * A ^ 4 + 32 * A * B ^ 2) * a ^ 2 * b +
        C (26 * A ^ 3 * B + 192 * B ^ 3) * a * b ^ 2 +
        C (-3 * A ^ 5 - 24 * A ^ 2 * B ^ 2) * b ^ 3) *
      (b * (a ^ 3 + C A * a * b ^ 2 + C B * b ^ 3))) =
    C (4 * A ^ 3 + 27 * B ^ 2) * a ^ 7 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  ring

private lemma dup_bezout_b (A B : K) (a b : K[X]) :
    ((C (3 : K) * a ^ 2 * b + C (4 * A) * b ^ 3) *
      ((a ^ 2 - C A * b ^ 2) ^ 2 - C (8 * B) * a * b ^ 3) +
      (-C (3 : K) * a ^ 3 + C (5 * A) * a * b ^ 2 + C (27 * B) * b ^ 3) *
      (b * (a ^ 3 + C A * a * b ^ 2 + C B * b ^ 3))) =
    C (4 * A ^ 3 + 27 * B ^ 2) * b ^ 7 := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma dup_isCoprime_and_deg {A B : K} (h2 : (2 : K) ≠ 0)
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {a b : K[X]} (_hb : b ≠ 0) (hcop : IsCoprime a b) :
    let N2 : K[X] := (a ^ 2 - C A * b ^ 2) ^ 2 - C (8 * B) * a * b ^ 3
    let D2 : K[X] := C (4 : K) * b * (a ^ 3 + C A * a * b ^ 2 + C B * b ^ 3)
    IsCoprime N2 D2 ∧ max N2.natDegree D2.natDegree = 4 * max a.natDegree b.natDegree := by
  intro N2 D2
  set disc : K := 4 * A ^ 3 + 27 * B ^ 2
  set D0 : K[X] := b * (a ^ 3 + C A * a * b ^ 2 + C B * b ^ 3)
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hD2 : D2 = C (4 : K) * D0 := by dsimp [D2, D0]; ring
  set P1 : K[X] := C disc * a ^ 3 - C (A ^ 2 * B) * a ^ 2 * b +
    C (3 * A ^ 4 + 22 * A * B ^ 2) * a * b ^ 2 + C (3 * A ^ 3 * B + 24 * B ^ 3) * b ^ 3
  set Q1 : K[X] := C (A ^ 2 * B) * a ^ 3 + C (5 * A ^ 4 + 32 * A * B ^ 2) * a ^ 2 * b +
    C (26 * A ^ 3 * B + 192 * B ^ 3) * a * b ^ 2 + C (-3 * A ^ 5 - 24 * A ^ 2 * B ^ 2) * b ^ 3
  set P2 : K[X] := C (3 : K) * a ^ 2 * b + C (4 * A) * b ^ 3
  set Q2 : K[X] := -C (3 : K) * a ^ 3 + C (5 * A) * a * b ^ 2 + C (27 * B) * b ^ 3
  have hbezA : P1 * N2 + Q1 * D0 = C disc * a ^ 7 := dup_bezout_a A B a b
  have hbezB : P2 * N2 + Q2 * D0 = C disc * b ^ 7 := dup_bezout_b A B a b
  constructor
  · obtain ⟨r, s, hrs⟩ := (hcop.pow (m := 7) (n := 7))
    refine ⟨C disc⁻¹ * (r * P1 + s * P2), C (disc⁻¹ * 4⁻¹) * (r * Q1 + s * Q2), ?_⟩
    have hinv : C disc⁻¹ * C disc = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hdisc, map_one]
    have h4inv : C (4⁻¹ : K) * C (4 : K) = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ h4, map_one]
    calc C disc⁻¹ * (r * P1 + s * P2) * N2 + C (disc⁻¹ * 4⁻¹) * (r * Q1 + s * Q2) * D2
        = C disc⁻¹ * (r * (P1 * N2 + Q1 * D0) + s * (P2 * N2 + Q2 * D0)) := by
            rw [hD2, map_mul]
            linear_combination (C disc⁻¹ * (r * Q1 + s * Q2) * D0) * h4inv
      _ = C disc⁻¹ * (r * (C disc * a ^ 7) + s * (C disc * b ^ 7)) := by rw [hbezA, hbezB]
      _ = (C disc⁻¹ * C disc) * (r * a ^ 7 + s * b ^ 7) := by ring
      _ = 1 := by rw [hinv, hrs, mul_one]
  · set M : ℕ := max a.natDegree b.natDegree
    have haM : a.natDegree ≤ M := le_max_left _ _
    have hbM : b.natDegree ≤ M := le_max_right _ _
    have hdeg_le : ∀ (c : K) (i j : ℕ), (C c * a ^ i * b ^ j).natDegree ≤ (i + j) * M :=
      fun c _ _ => natDegree_C_mul_monomial_le c haM hbM
    have hdeg_a : ∀ (c : K) (i : ℕ), (C c * a ^ i).natDegree ≤ i * M := fun c i => by
      simpa using hdeg_le c i 0
    have hdeg_b : ∀ (c : K) (j : ℕ), (C c * b ^ j).natDegree ≤ j * M := fun c j => by
      simpa using hdeg_le c 0 j
    have hdeg_21 : ∀ (c : K), (C c * a ^ 2 * b).natDegree ≤ 3 * M := fun c => by
      simpa [pow_one] using hdeg_le c 2 1
    have hdeg_12 : ∀ (c : K), (C c * a * b ^ 2).natDegree ≤ 3 * M := fun c => by
      simpa [pow_one] using hdeg_le c 1 2
    have hN2_le : N2.natDegree ≤ 4 * M := by
      have h1 : (a ^ 2 - C A * b ^ 2).natDegree ≤ 2 * M :=
        natDegree_sub_le_of_le' (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 haM)) (hdeg_b A 2)
      have h2' : ((a ^ 2 - C A * b ^ 2) ^ 2).natDegree ≤ 4 * M :=
        natDegree_pow_le.trans ((Nat.mul_le_mul_left 2 h1).trans (by omega))
      have h3 : (C (8 * B) * a * b ^ 3).natDegree ≤ 4 * M := by
        simpa [pow_one] using hdeg_le (8 * B) 1 3
      exact natDegree_sub_le_of_le' h2' h3
    have hD0_le : D0.natDegree ≤ 4 * M := by
      have h1 : (a ^ 3 + C A * a * b ^ 2 + C B * b ^ 3).natDegree ≤ 3 * M :=
        natDegree_add_le_of_le
          (natDegree_add_le_of_le (natDegree_pow_le.trans (Nat.mul_le_mul_left 3 haM)) (hdeg_12 A))
          (hdeg_b B 3)
      calc D0.natDegree ≤ b.natDegree + (a ^ 3 + C A * a * b ^ 2 + C B * b ^ 3).natDegree := natDegree_mul_le
        _ ≤ M + 3 * M := add_le_add hbM h1
        _ = 4 * M := by ring
    have hD2_le : D2.natDegree ≤ 4 * M := by
      rw [hD2]; exact (natDegree_C_mul_le (4 : K) D0).trans hD0_le
    have hD0_eq : D0.natDegree = D2.natDegree := by rw [hD2, natDegree_C_mul h4]
    have hP1_le : P1.natDegree ≤ 3 * M :=
      natDegree_add_le_of_le
        (natDegree_add_le_of_le
          (natDegree_sub_le_of_le' (hdeg_a disc 3) (hdeg_21 (A ^ 2 * B)))
          (hdeg_12 (3 * A ^ 4 + 22 * A * B ^ 2)))
        (hdeg_b (3 * A ^ 3 * B + 24 * B ^ 3) 3)
    have hQ1_le : Q1.natDegree ≤ 3 * M :=
      natDegree_add_le_of_le
        (natDegree_add_le_of_le
          (natDegree_add_le_of_le (hdeg_a (A ^ 2 * B) 3) (hdeg_21 (5 * A ^ 4 + 32 * A * B ^ 2)))
          (hdeg_12 (26 * A ^ 3 * B + 192 * B ^ 3)))
        (hdeg_b (-3 * A ^ 5 - 24 * A ^ 2 * B ^ 2) 3)
    have hP2_le : P2.natDegree ≤ 3 * M :=
      natDegree_add_le_of_le (hdeg_21 (3 : K)) (hdeg_b (4 * A) 3)
    have hQ2_le : Q2.natDegree ≤ 3 * M := by
      refine natDegree_add_le_of_le (natDegree_add_le_of_le ?_ (hdeg_12 (5 * A))) (hdeg_b (27 * B) 3)
      have hneg : (-C (3 : K) * a ^ 3) = C (-3 : K) * a ^ 3 := by simp
      rw [hneg]; exact hdeg_a (-3 : K) 3
    set Kmax : ℕ := max N2.natDegree D2.natDegree
    have h7a : 7 * a.natDegree ≤ 3 * M + Kmax := by
      by_cases ha : a = 0
      · simp [ha]
      · have hdeg7 : (C disc * a ^ 7).natDegree = 7 * a.natDegree := by
          rw [natDegree_C_mul hdisc, natDegree_pow]
        rw [← hdeg7, ← hbezA]
        exact natDegree_add_le_of_le
          (natDegree_mul_le.trans (add_le_add hP1_le (le_max_left _ _)))
          (natDegree_mul_le.trans (by rw [hD0_eq]; exact add_le_add hQ1_le (le_max_right _ _)))
    have h7b : 7 * b.natDegree ≤ 3 * M + Kmax := by
      have hdeg7 : (C disc * b ^ 7).natDegree = 7 * b.natDegree := by
        rw [natDegree_C_mul hdisc, natDegree_pow]
      rw [← hdeg7, ← hbezB]
      exact natDegree_add_le_of_le
        (natDegree_mul_le.trans (add_le_add hP2_le (le_max_left _ _)))
        (natDegree_mul_le.trans (by rw [hD0_eq]; exact add_le_add hQ2_le (le_max_right _ _)))
    have h7M : 7 * M ≤ 3 * M + Kmax := by
      rcases le_total a.natDegree b.natDegree with h | h
      · have hM : M = b.natDegree := max_eq_right h
        calc 7 * M = 7 * b.natDegree := by rw [hM]
          _ ≤ 3 * M + Kmax := h7b
      · have hM : M = a.natDegree := max_eq_left h
        calc 7 * M = 7 * a.natDegree := by rw [hM]
          _ ≤ 3 * M + Kmax := h7a
    have hKmax_le : Kmax ≤ 4 * M := max_le hN2_le hD2_le
    omega

private lemma sum_prod_div_lemma {a3 b3 a4 b4 S T D : K[X]}
    (hb3 : b3 ≠ 0) (hb4 : b4 ≠ 0)
    (hcop3 : IsCoprime a3 b3) (hcop4 : IsCoprime a4 b4)
    (hS : (a3 * b4 + a4 * b3) * D = S * (b3 * b4))
    (hT : (a3 * a4) * D = T * (b3 * b4)) :
    b3 * b4 ∣ D := by
  set g : K[X] := EuclideanDomain.gcd (b3 * b4) D
  have hg1 : g ∣ b3 * b4 := EuclideanDomain.gcd_dvd_left _ _
  have hg2 : g ∣ D := EuclideanDomain.gcd_dvd_right _ _
  have hb34 : b3 * b4 ≠ 0 := mul_ne_zero hb3 hb4
  have hg0 : g ≠ 0 := by
    intro hg0
    rcases hg1 with ⟨k, hk⟩
    rw [hg0, zero_mul] at hk
    exact hb34 hk
  obtain ⟨r, hr⟩ := hg1
  obtain ⟨s, hs⟩ := hg2
  have hr0 : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hr
    exact hb34 hr
  have hcop_rs : IsCoprime r s := by
    have hbez : g = (b3 * b4) * EuclideanDomain.gcdA (b3 * b4) D + D * EuclideanDomain.gcdB (b3 * b4) D :=
      EuclideanDomain.gcd_eq_gcd_ab (b3 * b4) D
    refine ⟨EuclideanDomain.gcdA (b3 * b4) D, EuclideanDomain.gcdB (b3 * b4) D, ?_⟩
    apply mul_left_cancel₀ hg0
    calc g * (EuclideanDomain.gcdA (b3 * b4) D * r + EuclideanDomain.gcdB (b3 * b4) D * s)
        = (g * r) * EuclideanDomain.gcdA (b3 * b4) D + (g * s) * EuclideanDomain.gcdB (b3 * b4) D := by ring
      _ = (b3 * b4) * EuclideanDomain.gcdA (b3 * b4) D + D * EuclideanDomain.gcdB (b3 * b4) D := by rw [← hr, ← hs]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have hr_unit : IsUnit r := by
    by_contra hnu
    obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr0
    have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
    have hπ_ndvd_s : ¬ π ∣ s := fun hπs =>
      hπ_irr.not_isUnit (hcop_rs.isUnit_of_dvd' hπ_dvd hπs)
    have hS' : (a3 * b4 + a4 * b3) * s = S * r := by
      apply mul_left_cancel₀ hg0
      calc g * ((a3 * b4 + a4 * b3) * s) = (a3 * b4 + a4 * b3) * (g * s) := by ring
        _ = (a3 * b4 + a4 * b3) * D := by rw [← hs]
        _ = S * (b3 * b4) := hS
        _ = S * (g * r) := by rw [hr]
        _ = g * (S * r) := by ring
    have hT' : (a3 * a4) * s = T * r := by
      apply mul_left_cancel₀ hg0
      calc g * ((a3 * a4) * s) = (a3 * a4) * (g * s) := by ring
        _ = (a3 * a4) * D := by rw [← hs]
        _ = T * (b3 * b4) := hT
        _ = T * (g * r) := by rw [hr]
        _ = g * (T * r) := by ring
    have hπ_dvd_b3b4 : π ∣ b3 * b4 := dvd_trans hπ_dvd ⟨g, by rw [hr, mul_comm]⟩
    have hπ_dvd_a3a4 : π ∣ a3 * a4 := by
      have : π ∣ (a3 * a4) * s := by rw [hT']; exact dvd_mul_of_dvd_right hπ_dvd T
      exact (hπ_prime.dvd_or_dvd this).resolve_right hπ_ndvd_s
    have hπ_dvd_S : π ∣ a3 * b4 + a4 * b3 := by
      have : π ∣ (a3 * b4 + a4 * b3) * s := by rw [hS']; exact dvd_mul_of_dvd_right hπ_dvd S
      exact (hπ_prime.dvd_or_dvd this).resolve_right hπ_ndvd_s
    rcases hπ_prime.dvd_or_dvd hπ_dvd_b3b4 with hπb3 | hπb4
    · have hπ_ndvd_a3 : ¬ π ∣ a3 := fun h => hπ_irr.not_isUnit (hcop3.isUnit_of_dvd' h hπb3)
      have hπa4 : π ∣ a4 := (hπ_prime.dvd_or_dvd hπ_dvd_a3a4).resolve_left hπ_ndvd_a3
      have hπ_ndvd_b4 : ¬ π ∣ b4 := fun h => hπ_irr.not_isUnit (hcop4.isUnit_of_dvd' hπa4 h)
      have hπ_a3b4 : π ∣ a3 * b4 := by
        have h1 : π ∣ a4 * b3 := dvd_mul_of_dvd_right hπb3 a4
        simpa using dvd_sub hπ_dvd_S h1
      rcases hπ_prime.dvd_or_dvd hπ_a3b4 with h | h
      · exact hπ_ndvd_a3 h
      · exact hπ_ndvd_b4 h
    · have hπ_ndvd_a4 : ¬ π ∣ a4 := fun h => hπ_irr.not_isUnit (hcop4.isUnit_of_dvd' h hπb4)
      have hπa3 : π ∣ a3 := (hπ_prime.dvd_or_dvd hπ_dvd_a3a4).resolve_right hπ_ndvd_a4
      have hπ_ndvd_b3 : ¬ π ∣ b3 := fun h => hπ_irr.not_isUnit (hcop3.isUnit_of_dvd' hπa3 h)
      have hπ_a4b3 : π ∣ a4 * b3 := by
        have h1 : π ∣ a3 * b4 := dvd_mul_of_dvd_right hπb4 a3
        simpa using dvd_sub hπ_dvd_S h1
      rcases hπ_prime.dvd_or_dvd hπ_a4b3 with h | h
      · exact hπ_ndvd_a4 h
      · exact hπ_ndvd_b3 h
  obtain ⟨u, hu⟩ := hr_unit
  refine ⟨↑u⁻¹ * s, ?_⟩
  calc D = g * s := hs
    _ = g * (r * (↑u⁻¹ * s)) := by rw [← hu]; simp
    _ = (g * r) * (↑u⁻¹ * s) := by ring
    _ = (b3 * b4) * (↑u⁻¹ * s) := by rw [← hr]

private noncomputable def fPoly (A B : K) : K[X] := X ^ 3 + C A * X + C B

private lemma fPoly_natDegree (A B : K) : (fPoly A B).natDegree = 3 := by
  dsimp [fPoly]
  compute_degree!

private lemma fPoly_monic (A B : K) : (fPoly A B).Monic := by
  rw [Monic, leadingCoeff, fPoly_natDegree]
  dsimp [fPoly]
  compute_degree!

private lemma fPoly_ne_zero (A B : K) : fPoly A B ≠ 0 := (fPoly_monic A B).ne_zero

private noncomputable def fF (A B : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (fPoly A B)

private lemma fF_ne_zero (A B : K) : fF A B ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (fPoly_ne_zero A B)

private noncomputable def Wtw (A B : K) : WeierstrassCurve.Affine (RatFunc K) :=
  { a₁ := 0
    a₂ := 0
    a₃ := 0
    a₄ := RatFunc.C A * (fF A B) ^ 2
    a₆ := RatFunc.C B * (fF A B) ^ 3 }

private lemma Wtw_Δ_ne_zero {A B : K} (h2 : (2 : K) ≠ 0) (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (Wtw A B).Δ ≠ 0 := by
  have hΔ : (Wtw A B).Δ = -(RatFunc.C (16 * (4 * A ^ 3 + 27 * B ^ 2)) * (fF A B) ^ 6) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, Wtw, map_mul, map_add, map_pow, map_ofNat]
    ring
  rw [hΔ, neg_ne_zero]
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have hC : RatFunc.C (16 * (4 * A ^ 3 + 27 * B ^ 2)) ≠ 0 :=
    (map_ne_zero_iff _ RatFunc.C_injective).mpr (mul_ne_zero h16 hdisc)
  exact mul_ne_zero hC (pow_ne_zero 6 (fF_ne_zero A B))

private lemma Wtw_equation_iff (A B : K) (x y : RatFunc K) :
    (Wtw A B).Equation x y ↔
      y ^ 2 = x ^ 3 + RatFunc.C A * (fF A B) ^ 2 * x + RatFunc.C B * (fF A B) ^ 3 := by
  simp [WeierstrassCurve.Affine.equation_iff, Wtw]

private lemma dup_alg {F : Type*} [Field F] {A B f x y a b : F}
    (hf : f ≠ 0) (hy : y ≠ 0) (h2 : (2 : F) ≠ 0) (hb : b ≠ 0)
    (heq : y ^ 2 = x ^ 3 + A * f ^ 2 * x + B * f ^ 3)
    (hxb : x * b = f * a)
    (hD2 : 4 * b * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) ≠ 0) :
    (((3 * x ^ 2 + A * f ^ 2) / (2 * y)) ^ 2 - x - x) / f =
      ((a ^ 2 - A * b ^ 2) ^ 2 - 8 * B * a * b ^ 3) /
        (4 * b * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3)) := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h1 : (((3 * x ^ 2 + A * f ^ 2) / (2 * y)) ^ 2 - x - x) / f =
      ((3 * x ^ 2 + A * f ^ 2) ^ 2 - 8 * x * y ^ 2) / (4 * y ^ 2 * f) := by
    have h4y : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
    rw [div_pow, h4y]
    have h4y2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy)
    field_simp [hf, h4y2]
    ring
  rw [h1, div_eq_div_iff (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hy)) hf) hD2]
  have hx : x = f * a / b := eq_div_of_mul_eq hb hxb
  have hy2 : y ^ 2 = f ^ 3 * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) / b ^ 3 := by
    rw [heq, hx]; field_simp [hb]
  rw [hx, hy2]
  field_simp [hb]
  ring

private lemma sum_alg {F : Type*} [Field F] {A B f x1 y1 x2 y2 a1 b1 a2 b2 : F}
    (hf : f ≠ 0) (hx : x1 ≠ x2) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (heq1 : y1 ^ 2 = x1 ^ 3 + A * f ^ 2 * x1 + B * f ^ 3)
    (heq2 : y2 ^ 2 = x2 ^ 3 + A * f ^ 2 * x2 + B * f ^ 3)
    (hx1b : x1 * b1 = f * a1) (hx2b : x2 * b2 = f * a2)
    (hD : (a1 * b2 - a2 * b1) ^ 2 ≠ 0) :
    (((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2) / f +
      (((y1 + y2) / (x1 - x2)) ^ 2 - x1 - x2) / f =
      (2 * (a1 * a2 + A * b1 * b2) * (a1 * b2 + a2 * b1) + 4 * B * b1 ^ 2 * b2 ^ 2) /
        (a1 * b2 - a2 * b1) ^ 2 := by
  have hd : a1 * b2 - a2 * b1 ≠ 0 := fun h0 => hD (by rw [h0]; simp)
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hstep : (((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2) / f +
      (((y1 + y2) / (x1 - x2)) ^ 2 - x1 - x2) / f =
      (2 * (y1 ^ 2 + y2 ^ 2) - 2 * (x1 + x2) * (x1 - x2) ^ 2) / ((x1 - x2) ^ 2 * f) := by
    field_simp [hf, h12]; ring
  rw [hstep, heq1, heq2, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h12) hf) hD]
  have hx1 : x1 = f * a1 / b1 := eq_div_of_mul_eq hb1 hx1b
  have hx2 : x2 = f * a2 / b2 := eq_div_of_mul_eq hb2 hx2b
  rw [hx1, hx2]
  field_simp [hb1, hb2]
  ring

private lemma prod_alg {F : Type*} [Field F] {A B f x1 y1 x2 y2 a1 b1 a2 b2 : F}
    (hf : f ≠ 0) (hx : x1 ≠ x2) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (heq1 : y1 ^ 2 = x1 ^ 3 + A * f ^ 2 * x1 + B * f ^ 3)
    (heq2 : y2 ^ 2 = x2 ^ 3 + A * f ^ 2 * x2 + B * f ^ 3)
    (hx1b : x1 * b1 = f * a1) (hx2b : x2 * b2 = f * a2)
    (hD : (a1 * b2 - a2 * b1) ^ 2 ≠ 0) :
    ((((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2) / f) *
      ((((y1 + y2) / (x1 - x2)) ^ 2 - x1 - x2) / f) =
      ((a1 * a2 - A * b1 * b2) ^ 2 - 4 * B * b1 * b2 * (a1 * b2 + a2 * b1)) /
        (a1 * b2 - a2 * b1) ^ 2 := by
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hstep : ((((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2) / f) *
      ((((y1 + y2) / (x1 - x2)) ^ 2 - x1 - x2) / f) =
      ((y1 ^ 2 - y2 ^ 2) ^ 2 - 2 * (x1 + x2) * (x1 - x2) ^ 2 * (y1 ^ 2 + y2 ^ 2) +
        (x1 + x2) ^ 2 * (x1 - x2) ^ 4) / ((x1 - x2) ^ 4 * f ^ 2) := by
    field_simp [hf, h12]; ring
  rw [hstep, heq1, heq2, div_eq_div_iff (mul_ne_zero (pow_ne_zero 4 h12) (pow_ne_zero 2 hf)) hD]
  have hx1 : x1 = f * a1 / b1 := eq_div_of_mul_eq hb1 hx1b
  have hx2 : x2 = f * a2 / b2 := eq_div_of_mul_eq hb2 hx2b
  rw [hx1, hx2]
  field_simp [hb1, hb2]
  ring

private lemma Wtw_nonsingular_neg {A B : K} {x y : RatFunc K} (h : (Wtw A B).Nonsingular x y) :
    (Wtw A B).Nonsingular x (-y) := by
  have h1 := (WeierstrassCurve.Affine.nonsingular_neg (W' := Wtw A B) x y).mpr h
  simpa [Wtw] using h1

private noncomputable def ptDeg {A B : K} : (Wtw A B).Point → ℕ
  | 0 => 0
  | .some x _ _ => rfDeg (x / fF A B)

private lemma ptDeg_zero (A B : K) : ptDeg (0 : (Wtw A B).Point) = 0 := rfl

private lemma ptDeg_neg {A B : K} (P : (Wtw A B).Point) : ptDeg (-P) = ptDeg P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

private lemma ptDeg_add_self {A B : K} (h2 : (2 : K) ≠ 0) (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (P : (Wtw A B).Point) :
    ptDeg (P + P) = 4 * ptDeg P := by
  cases P with
  | zero =>
    change ptDeg ((0 : (Wtw A B).Point) + 0) = 4 * ptDeg (0 : (Wtw A B).Point)
    rw [add_zero, ptDeg_zero]
  | some x y h =>
    set u : RatFunc K := x / fF A B
    have hf : fF A B ≠ 0 := fF_ne_zero A B
    have heq : y ^ 2 = x ^ 3 + RatFunc.C A * (fF A B) ^ 2 * x + RatFunc.C B * (fF A B) ^ 3 :=
      (Wtw_equation_iff A B x y).mp h.1
    have hu_eq : (y / (fF A B) ^ 2) ^ 2 * fF A B = u ^ 3 + RatFunc.C A * u + RatFunc.C B := by
      dsimp only [u]; field_simp [hf]; linear_combination heq
    have hnegY : (Wtw A B).negY x y = -y := by simp [WeierstrassCurve.Affine.negY, Wtw]
    by_cases hy : y = 0
    · have hadd0 : (WeierstrassCurve.Affine.Point.some x y h) +
          (WeierstrassCurve.Affine.Point.some x y h) = 0 :=
        WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [hnegY, hy, neg_zero])
      rw [hadd0, ptDeg_zero]
      have hu3 : u ^ 3 + RatFunc.C A * u + RatFunc.C B = 0 := by rw [← hu_eq, hy]; simp
      set a : K[X] := u.num
      set b : K[X] := u.denom
      have hb : b ≠ 0 := u.denom_ne_zero
      have hcop : IsCoprime a b := RatFunc.isCoprime_num_denom u
      have hab : a ^ 3 + C A * a * b ^ 2 + C B * b ^ 3 = 0 := by
        apply RatFunc.algebraMap_injective K
        have hbu : algebraMap K[X] (RatFunc K) b ≠ 0 :=
          (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb
        have hu_div : u = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b :=
          (RatFunc.num_div_denom u).symm
        simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_C, map_zero]
        rw [hu_div] at hu3
        field_simp [hbu] at hu3
        linear_combination hu3
      have hb_dvd : b ∣ a ^ 3 := ⟨-(C A * a * b + C B * b ^ 2), by linear_combination hab⟩
      have hb_unit : IsUnit b := (hcop.symm.pow_right (n := 3)).isUnit_of_dvd' dvd_rfl hb_dvd
      have hb_deg : b.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hb_unit
      have ha_deg : a.natDegree = 0 := by
        by_contra ha0
        have h3a : (a ^ 3).natDegree = 3 * a.natDegree := natDegree_pow a 3
        have hrhs : (-(C A * a * b ^ 2 + C B * b ^ 3)).natDegree ≤ a.natDegree := by
          rw [natDegree_neg]
          refine natDegree_add_le_of_le ?_ ?_
          · calc (C A * a * b ^ 2).natDegree ≤ (C A * a).natDegree + (b ^ 2).natDegree := natDegree_mul_le
              _ ≤ a.natDegree + 2 * b.natDegree := add_le_add (natDegree_C_mul_le A a) natDegree_pow_le
              _ = a.natDegree := by rw [hb_deg]; omega
          · calc (C B * b ^ 3).natDegree ≤ (b ^ 3).natDegree := natDegree_C_mul_le B (b ^ 3)
              _ ≤ 3 * b.natDegree := natDegree_pow_le
              _ ≤ a.natDegree := by rw [hb_deg]; omega
        have heq3 : a ^ 3 = -(C A * a * b ^ 2 + C B * b ^ 3) := by linear_combination hab
        rw [heq3] at h3a
        omega
      change 0 = 4 * rfDeg u
      simp [rfDeg, a, b, ha_deg, hb_deg]
    · have h2F : (2 : RatFunc K) ≠ 0 := by
        have h2C : (2 : RatFunc K) = RatFunc.C (2 : K) := by rw [map_ofNat]
        rw [h2C]; exact (map_ne_zero_iff _ RatFunc.C_injective).mpr h2
      have hyne : y ≠ (Wtw A B).negY x y := by
        rw [hnegY]
        intro hyeq
        have : (2 : RatFunc K) * y = 0 := by linear_combination hyeq
        exact hy ((mul_eq_zero.mp this).resolve_left h2F)
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne]
      change rfDeg ((Wtw A B).addX x x ((Wtw A B).slope x x y y) / fF A B) = 4 * rfDeg u
      have hslope : (Wtw A B).slope x x y y = (3 * x ^ 2 + RatFunc.C A * (fF A B) ^ 2) / (2 * y) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne, hnegY]
        simp only [Wtw]
        ring
      set a : K[X] := u.num
      set b : K[X] := u.denom
      have hb : b ≠ 0 := u.denom_ne_zero
      have hcop : IsCoprime a b := RatFunc.isCoprime_num_denom u
      set N2 : K[X] := (a ^ 2 - C A * b ^ 2) ^ 2 - C (8 * B) * a * b ^ 3
      set D2 : K[X] := C (4 : K) * b * (a ^ 3 + C A * a * b ^ 2 + C B * b ^ 3)
      have h4K : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      have hD2_ne : D2 ≠ 0 := by
        intro h0
        have hval := congrArg (algebraMap K[X] (RatFunc K)) h0
        simp only [D2, map_mul, map_add, map_pow, RatFunc.algebraMap_C, map_zero, map_ofNat] at hval
        have hbu : algebraMap K[X] (RatFunc K) b ≠ 0 :=
          (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb
        have hu_div : u = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b :=
          (RatFunc.num_div_denom u).symm
        have h4F : (4 : RatFunc K) ≠ 0 := by
          have : (4 : RatFunc K) = RatFunc.C (4 : K) := by rw [map_ofNat]
          rw [this]; exact (map_ne_zero_iff _ RatFunc.C_injective).mpr h4K
        have hcub0 : u ^ 3 + RatFunc.C A * u + RatFunc.C B = 0 := by
          rw [hu_div]
          field_simp [hbu]
          rcases mul_eq_zero.mp hval with h1 | h2''
          · exfalso
            rcases mul_eq_zero.mp h1 with h4z | hbz
            · exact h4F h4z
            · exact hbu hbz
          · linear_combination h2''
        rw [← hu_eq] at hcub0
        have hy0 : y / (fF A B) ^ 2 = 0 := by
          rcases mul_eq_zero.mp hcub0 with hsq | hf0
          · exact sq_eq_zero_iff.mp hsq
          · exact absurd hf0 hf
        exact hy (by
          have := mul_eq_zero_of_left hy0 ((fF A B) ^ 2)
          rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hf)] at this)
      have haddX_eq : (Wtw A B).addX x x ((Wtw A B).slope x x y y) / fF A B =
          algebraMap K[X] (RatFunc K) N2 / algebraMap K[X] (RatFunc K) D2 := by
        rw [hslope]
        simp only [WeierstrassCurve.Affine.addX, Wtw, N2, D2, zero_mul, add_zero, sub_zero,
          map_sub, map_add, map_mul, map_pow, RatFunc.algebraMap_C, map_ofNat]
        set aF : RatFunc K := algebraMap K[X] (RatFunc K) a
        set bF : RatFunc K := algebraMap K[X] (RatFunc K) b
        have hbF : bF ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb
        have hD2F : 4 * bF * (aF ^ 3 + RatFunc.C A * aF * bF ^ 2 + RatFunc.C B * bF ^ 3) ≠ 0 := by
          have := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hD2_ne
          simpa only [D2, aF, bF, map_mul, map_add, map_pow, RatFunc.algebraMap_C, map_ofNat] using this
        have hxb : x * bF = fF A B * aF := by
          have h1 : x = u * fF A B := (div_mul_cancel₀ x hf).symm
          have h2u : u * bF = aF := ((div_eq_iff hbF).mp (RatFunc.num_div_denom u)).symm
          rw [h1]; linear_combination fF A B * h2u
        exact dup_alg hf hy h2F hbF heq hxb hD2F
      rw [haddX_eq]
      obtain ⟨hcop2, hdeg2⟩ := dup_isCoprime_and_deg h2 hdisc hb hcop
      rw [rfDeg_algebraMap_div_of_isCoprime hD2_ne hcop2, hdeg2]
      rfl

private lemma ptDeg_parallelogram_le {A B : K} (h2 : (2 : K) ≠ 0)
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (P R : (Wtw A B).Point) :
    ptDeg (P + R) + ptDeg (P - R) ≤ 2 * ptDeg P + 2 * ptDeg R := by
  cases P with
  | zero =>
    change ptDeg ((0 : (Wtw A B).Point) + R) + ptDeg ((0 : (Wtw A B).Point) - R) ≤
      2 * ptDeg (0 : (Wtw A B).Point) + 2 * ptDeg R
    rw [zero_add, zero_sub, ptDeg_zero, ptDeg_neg]
    omega
  | some x1 y1 h1 =>
    cases R with
    | zero =>
      change ptDeg (WeierstrassCurve.Affine.Point.some x1 y1 h1 + 0) +
        ptDeg (WeierstrassCurve.Affine.Point.some x1 y1 h1 - 0) ≤
        2 * ptDeg (WeierstrassCurve.Affine.Point.some x1 y1 h1) + 2 * ptDeg (0 : (Wtw A B).Point)
      rw [add_zero, sub_zero, ptDeg_zero]
      omega
    | some x2 y2 h2p =>
      have hf : fF A B ≠ 0 := fF_ne_zero A B
      have hnegY : ∀ x y : RatFunc K, (Wtw A B).negY x y = -y := fun x y => by
        simp [WeierstrassCurve.Affine.negY, Wtw]
      by_cases hx : x1 = x2
      · have heq1 := (Wtw_equation_iff A B x1 y1).mp h1.1
        have heq2 := (Wtw_equation_iff A B x2 y2).mp h2p.1
        have hy2 : y1 ^ 2 = y2 ^ 2 := by rw [heq1, heq2, hx]
        have hy_cases : y1 = y2 ∨ y1 = -y2 := sq_eq_sq_iff_eq_or_eq_neg.mp hy2
        rcases hy_cases with rfl | rfl
        · have hPR : (WeierstrassCurve.Affine.Point.some x1 y1 h1) =
              (WeierstrassCurve.Affine.Point.some x2 y1 h2p) := by subst hx; rfl
          rw [← hPR, sub_self, ptDeg_zero, ptDeg_add_self h2 hdisc]
          omega
        · have hPR : (WeierstrassCurve.Affine.Point.some x1 (-y2) h1) =
              -(WeierstrassCurve.Affine.Point.some x2 y2 h2p) := by
            subst hx
            change WeierstrassCurve.Affine.Point.some x1 (-y2) h1 =
              WeierstrassCurve.Affine.Point.some x1 ((Wtw A B).negY x1 y2) _
            simp [WeierstrassCurve.Affine.negY, Wtw]
          rw [hPR, neg_add_cancel, ptDeg_zero, sub_eq_add_neg, ← neg_add, ptDeg_neg,
            ptDeg_neg, ptDeg_add_self h2 hdisc]
          omega
      · set P' : (Wtw A B).Point := WeierstrassCurve.Affine.Point.some x1 y1 h1
        set R' : (Wtw A B).Point := WeierstrassCurve.Affine.Point.some x2 y2 h2p
        have hadd : P' + R' = WeierstrassCurve.Affine.Point.some _ _
            (WeierstrassCurve.Affine.nonsingular_add h1 h2p fun hxy => hx hxy.1) :=
          WeierstrassCurve.Affine.Point.add_of_X_ne hx
        have hnegR : -R' = WeierstrassCurve.Affine.Point.some x2 (-y2) (Wtw_nonsingular_neg h2p) := by
          change WeierstrassCurve.Affine.Point.some x2 ((Wtw A B).negY x2 y2) _ = _
          simp [WeierstrassCurve.Affine.negY, Wtw]
        have hsub : P' - R' = WeierstrassCurve.Affine.Point.some _ _
            (WeierstrassCurve.Affine.nonsingular_add h1 (Wtw_nonsingular_neg h2p)
              fun hxy => hx hxy.1) := by
          rw [sub_eq_add_neg, hnegR]
          exact WeierstrassCurve.Affine.Point.add_of_X_ne hx
        set u1 : RatFunc K := x1 / fF A B
        set u2 : RatFunc K := x2 / fF A B
        set u3 : RatFunc K := (Wtw A B).addX x1 x2 ((Wtw A B).slope x1 x2 y1 y2) / fF A B
        set u4 : RatFunc K := (Wtw A B).addX x1 x2 ((Wtw A B).slope x1 x2 y1 (-y2)) / fF A B
        change ptDeg (P' + R') + ptDeg (P' - R') ≤ 2 * ptDeg P' + 2 * ptDeg R'
        rw [hadd, hsub]
        change rfDeg u3 + rfDeg u4 ≤ 2 * rfDeg u1 + 2 * rfDeg u2
        set a1 := u1.num; set b1 := u1.denom
        set a2 := u2.num; set b2 := u2.denom
        set a3 := u3.num; set b3 := u3.denom
        set a4 := u4.num; set b4 := u4.denom
        have hb1 : b1 ≠ 0 := u1.denom_ne_zero
        have hb2 : b2 ≠ 0 := u2.denom_ne_zero
        have hb3 : b3 ≠ 0 := u3.denom_ne_zero
        have hb4 : b4 ≠ 0 := u4.denom_ne_zero
        set D : K[X] := (a1 * b2 - a2 * b1) ^ 2
        set S : K[X] := C (2 : K) * (a1 * a2 + C A * b1 * b2) * (a1 * b2 + a2 * b1) +
          C (4 * B) * b1 ^ 2 * b2 ^ 2
        set T : K[X] := (a1 * a2 - C A * b1 * b2) ^ 2 -
          C (4 * B) * b1 * b2 * (a1 * b2 + a2 * b1)
        have hu12 : u1 ≠ u2 := fun heq => hx (by
          have := congrArg (· * fF A B) heq
          simpa [u1, u2, div_mul_cancel₀ _ hf] using this)
        have hD_ne : D ≠ 0 := by
          intro hD0
          have h0 : a1 * b2 - a2 * b1 = 0 := sq_eq_zero_iff.mp hD0
          apply hu12
          rw [← RatFunc.num_div_denom u1, ← RatFunc.num_div_denom u2]
          have hb1F : algebraMap K[X] (RatFunc K) b1 ≠ 0 :=
            (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb1
          have hb2F : algebraMap K[X] (RatFunc K) b2 ≠ 0 :=
            (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb2
          rw [div_eq_div_iff hb1F hb2F]
          have := congrArg (algebraMap K[X] (RatFunc K)) h0
          simp only [map_sub, map_mul, map_zero] at this
          linear_combination this
        have hsum_F : u3 + u4 = algebraMap K[X] (RatFunc K) S / algebraMap K[X] (RatFunc K) D := by
          have hs1 : (Wtw A B).slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := by
            simp [WeierstrassCurve.Affine.slope, hx]
          have hs2 : (Wtw A B).slope x1 x2 y1 (-y2) = (y1 + y2) / (x1 - x2) := by
            simp [WeierstrassCurve.Affine.slope, hx, sub_neg_eq_add]
          have heq1 := (Wtw_equation_iff A B x1 y1).mp h1.1
          have heq2 := (Wtw_equation_iff A B x2 y2).mp h2p.1
          set a1F := algebraMap K[X] (RatFunc K) a1
          set b1F := algebraMap K[X] (RatFunc K) b1
          set a2F := algebraMap K[X] (RatFunc K) a2
          set b2F := algebraMap K[X] (RatFunc K) b2
          have hb1F : b1F ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb1
          have hb2F : b2F ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb2
          have hDF : (a1F * b2F - a2F * b1F) ^ 2 ≠ 0 := by
            have := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hD_ne
            simpa only [D, a1F, b1F, a2F, b2F, map_pow, map_sub, map_mul] using this
          have hx1b : x1 * b1F = fF A B * a1F := by
            have h1' : x1 = u1 * fF A B := (div_mul_cancel₀ x1 hf).symm
            have h2' : u1 * b1F = a1F := ((div_eq_iff hb1F).mp (RatFunc.num_div_denom u1)).symm
            rw [h1']; linear_combination fF A B * h2'
          have hx2b : x2 * b2F = fF A B * a2F := by
            have h1' : x2 = u2 * fF A B := (div_mul_cancel₀ x2 hf).symm
            have h2' : u2 * b2F = a2F := ((div_eq_iff hb2F).mp (RatFunc.num_div_denom u2)).symm
            rw [h1']; linear_combination fF A B * h2'
          dsimp only [u3, u4]
          rw [hs1, hs2]
          simp only [WeierstrassCurve.Affine.addX, Wtw, S, D, zero_mul, add_zero, sub_zero,
            map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_C, map_ofNat]
          exact sum_alg hf hx hb1F hb2F heq1 heq2 hx1b hx2b hDF
        have hprod_F : u3 * u4 = algebraMap K[X] (RatFunc K) T / algebraMap K[X] (RatFunc K) D := by
          have hs1 : (Wtw A B).slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := by
            simp [WeierstrassCurve.Affine.slope, hx]
          have hs2 : (Wtw A B).slope x1 x2 y1 (-y2) = (y1 + y2) / (x1 - x2) := by
            simp [WeierstrassCurve.Affine.slope, hx, sub_neg_eq_add]
          have heq1 := (Wtw_equation_iff A B x1 y1).mp h1.1
          have heq2 := (Wtw_equation_iff A B x2 y2).mp h2p.1
          set a1F := algebraMap K[X] (RatFunc K) a1
          set b1F := algebraMap K[X] (RatFunc K) b1
          set a2F := algebraMap K[X] (RatFunc K) a2
          set b2F := algebraMap K[X] (RatFunc K) b2
          have hb1F : b1F ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb1
          have hb2F : b2F ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb2
          have hDF : (a1F * b2F - a2F * b1F) ^ 2 ≠ 0 := by
            have := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hD_ne
            simpa only [D, a1F, b1F, a2F, b2F, map_pow, map_sub, map_mul] using this
          have hx1b : x1 * b1F = fF A B * a1F := by
            have h1' : x1 = u1 * fF A B := (div_mul_cancel₀ x1 hf).symm
            have h2' : u1 * b1F = a1F := ((div_eq_iff hb1F).mp (RatFunc.num_div_denom u1)).symm
            rw [h1']; linear_combination fF A B * h2'
          have hx2b : x2 * b2F = fF A B * a2F := by
            have h1' : x2 = u2 * fF A B := (div_mul_cancel₀ x2 hf).symm
            have h2' : u2 * b2F = a2F := ((div_eq_iff hb2F).mp (RatFunc.num_div_denom u2)).symm
            rw [h1']; linear_combination fF A B * h2'
          dsimp only [u3, u4]
          rw [hs1, hs2]
          simp only [WeierstrassCurve.Affine.addX, Wtw, T, D, zero_mul, add_zero, sub_zero,
            map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_C, map_ofNat]
          exact prod_alg hf hx hb1F hb2F heq1 heq2 hx1b hx2b hDF
        have hS_poly : (a3 * b4 + a4 * b3) * D = S * (b3 * b4) := by
          apply RatFunc.algebraMap_injective K
          have hDF : algebraMap K[X] (RatFunc K) D ≠ 0 :=
            (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hD_ne
          have hb3F : algebraMap K[X] (RatFunc K) b3 ≠ 0 :=
            (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb3
          have hb4F : algebraMap K[X] (RatFunc K) b4 ≠ 0 :=
            (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb4
          have h34 : algebraMap K[X] (RatFunc K) a3 / algebraMap K[X] (RatFunc K) b3 +
              algebraMap K[X] (RatFunc K) a4 / algebraMap K[X] (RatFunc K) b4 =
              algebraMap K[X] (RatFunc K) S / algebraMap K[X] (RatFunc K) D := by
            simpa only [a3, b3, a4, b4, RatFunc.num_div_denom] using hsum_F
          simp only [map_add, map_mul]
          rw [div_add_div _ _ hb3F hb4F, div_eq_div_iff (mul_ne_zero hb3F hb4F) hDF] at h34
          linear_combination h34
        have hT_poly : (a3 * a4) * D = T * (b3 * b4) := by
          apply RatFunc.algebraMap_injective K
          have hDF : algebraMap K[X] (RatFunc K) D ≠ 0 :=
            (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hD_ne
          have hb3F : algebraMap K[X] (RatFunc K) b3 ≠ 0 :=
            (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb3
          have hb4F : algebraMap K[X] (RatFunc K) b4 ≠ 0 :=
            (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb4
          have h34 : algebraMap K[X] (RatFunc K) a3 / algebraMap K[X] (RatFunc K) b3 *
              (algebraMap K[X] (RatFunc K) a4 / algebraMap K[X] (RatFunc K) b4) =
              algebraMap K[X] (RatFunc K) T / algebraMap K[X] (RatFunc K) D := by
            simpa only [a3, b3, a4, b4, RatFunc.num_div_denom] using hprod_F
          simp only [map_mul]
          rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hb3F hb4F) hDF] at h34
          linear_combination h34
        obtain ⟨c, hc⟩ := sum_prod_div_lemma hb3 hb4 (RatFunc.isCoprime_num_denom u3)
          (RatFunc.isCoprime_num_denom u4) hS_poly hT_poly
        have hc_ne : c ≠ 0 := fun hc0 => hD_ne (by rw [hc, hc0, mul_zero])
        have hb34_ne : b3 * b4 ≠ 0 := mul_ne_zero hb3 hb4
        have hS_eq : S = (a3 * b4 + a4 * b3) * c := by
          apply mul_right_cancel₀ hb34_ne
          calc S * (b3 * b4) = (a3 * b4 + a4 * b3) * D := hS_poly.symm
            _ = (a3 * b4 + a4 * b3) * ((b3 * b4) * c) := by rw [hc]
            _ = (a3 * b4 + a4 * b3) * c * (b3 * b4) := by ring
        have hT_eq : T = (a3 * a4) * c := by
          apply mul_right_cancel₀ hb34_ne
          calc T * (b3 * b4) = (a3 * a4) * D := hT_poly.symm
            _ = (a3 * a4) * ((b3 * b4) * c) := by rw [hc]
            _ = (a3 * a4) * c * (b3 * b4) := by ring
        set M1 : ℕ := rfDeg u1
        set M2 : ℕ := rfDeg u2
        have ha1M : a1.natDegree ≤ M1 := le_max_left _ _
        have hb1M : b1.natDegree ≤ M1 := le_max_right _ _
        have ha2M : a2.natDegree ≤ M2 := le_max_left _ _
        have hb2M : b2.natDegree ≤ M2 := le_max_right _ _
        have hD_deg : D.natDegree ≤ 2 * M1 + 2 * M2 := by
          have h1 : (a1 * b2 - a2 * b1).natDegree ≤ M1 + M2 :=
            natDegree_sub_le_of_le'
              (natDegree_mul_le.trans (add_le_add ha1M hb2M))
              (natDegree_mul_le.trans ((add_le_add ha2M hb1M).trans (by omega)))
          exact natDegree_pow_le.trans ((Nat.mul_le_mul_left 2 h1).trans (by omega))
        have hS_deg : S.natDegree ≤ 2 * M1 + 2 * M2 := by
          have h1 : (a1 * a2 + C A * b1 * b2).natDegree ≤ M1 + M2 :=
            natDegree_add_le_of_le
              (natDegree_mul_le.trans (add_le_add ha1M ha2M))
              (natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le A b1).trans hb1M) hb2M))
          have h2' : (a1 * b2 + a2 * b1).natDegree ≤ M1 + M2 :=
            natDegree_add_le_of_le
              (natDegree_mul_le.trans (add_le_add ha1M hb2M))
              (natDegree_mul_le.trans ((add_le_add ha2M hb1M).trans (by omega)))
          have h3 : (C (2 : K) * (a1 * a2 + C A * b1 * b2) * (a1 * b2 + a2 * b1)).natDegree ≤ 2 * M1 + 2 * M2 := by
            calc (C (2 : K) * (a1 * a2 + C A * b1 * b2) * (a1 * b2 + a2 * b1)).natDegree
                ≤ (C (2 : K) * (a1 * a2 + C A * b1 * b2)).natDegree + (a1 * b2 + a2 * b1).natDegree := natDegree_mul_le
              _ ≤ (a1 * a2 + C A * b1 * b2).natDegree + (a1 * b2 + a2 * b1).natDegree :=
                  Nat.add_le_add_right (natDegree_C_mul_le (2 : K) _) _
              _ ≤ (M1 + M2) + (M1 + M2) := add_le_add h1 h2'
              _ = 2 * M1 + 2 * M2 := by ring
          have h4 : (C (4 * B) * b1 ^ 2 * b2 ^ 2).natDegree ≤ 2 * M1 + 2 * M2 := by
            calc (C (4 * B) * b1 ^ 2 * b2 ^ 2).natDegree
                ≤ (C (4 * B) * b1 ^ 2).natDegree + (b2 ^ 2).natDegree := natDegree_mul_le
              _ ≤ (b1 ^ 2).natDegree + (b2 ^ 2).natDegree := Nat.add_le_add_right (natDegree_C_mul_le (4 * B) _) _
              _ ≤ 2 * b1.natDegree + 2 * b2.natDegree := add_le_add natDegree_pow_le natDegree_pow_le
              _ ≤ 2 * M1 + 2 * M2 := add_le_add (Nat.mul_le_mul_left 2 hb1M) (Nat.mul_le_mul_left 2 hb2M)
          exact natDegree_add_le_of_le h3 h4
        have hT_deg : T.natDegree ≤ 2 * M1 + 2 * M2 := by
          have h1 : (a1 * a2 - C A * b1 * b2).natDegree ≤ M1 + M2 :=
            natDegree_sub_le_of_le'
              (natDegree_mul_le.trans (add_le_add ha1M ha2M))
              (natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le A b1).trans hb1M) hb2M))
          have h2' : ((a1 * a2 - C A * b1 * b2) ^ 2).natDegree ≤ 2 * M1 + 2 * M2 :=
            natDegree_pow_le.trans ((Nat.mul_le_mul_left 2 h1).trans (by omega))
          have h3 : (a1 * b2 + a2 * b1).natDegree ≤ M1 + M2 :=
            natDegree_add_le_of_le
              (natDegree_mul_le.trans (add_le_add ha1M hb2M))
              (natDegree_mul_le.trans ((add_le_add ha2M hb1M).trans (by omega)))
          have h4 : (C (4 * B) * b1 * b2 * (a1 * b2 + a2 * b1)).natDegree ≤ 2 * M1 + 2 * M2 := by
            calc (C (4 * B) * b1 * b2 * (a1 * b2 + a2 * b1)).natDegree
                ≤ (C (4 * B) * b1 * b2).natDegree + (a1 * b2 + a2 * b1).natDegree := natDegree_mul_le
              _ ≤ ((C (4 * B) * b1).natDegree + b2.natDegree) + (M1 + M2) := add_le_add natDegree_mul_le h3
              _ ≤ (b1.natDegree + b2.natDegree) + (M1 + M2) :=
                  add_le_add (Nat.add_le_add_right (natDegree_C_mul_le (4 * B) _) _) le_rfl
              _ ≤ (M1 + M2) + (M1 + M2) := add_le_add (add_le_add hb1M hb2M) le_rfl
              _ = 2 * M1 + 2 * M2 := by ring
          exact natDegree_sub_le_of_le' h2' h4
        have hbb : b3.natDegree + b4.natDegree ≤ 2 * M1 + 2 * M2 := by
          have : b3.natDegree + b4.natDegree ≤ D.natDegree := by
            rw [hc, natDegree_mul hb34_ne hc_ne, natDegree_mul hb3 hb4]; omega
          omega
        have haa : a3.natDegree + a4.natDegree ≤ 2 * M1 + 2 * M2 := by
          by_cases ha3 : a3 = 0
          · by_cases ha4 : a4 = 0
            · simp [ha3, ha4]
            · have hS4 : S = (a4 * b3) * c := by simpa [ha3] using hS_eq
              have hne : a4 * b3 ≠ 0 := mul_ne_zero ha4 hb3
              have : a4.natDegree + b3.natDegree ≤ S.natDegree := by
                rw [hS4, natDegree_mul hne hc_ne, natDegree_mul ha4 hb3]; omega
              simp only [ha3, natDegree_zero, zero_add]; omega
          · by_cases ha4 : a4 = 0
            · have hS3 : S = (a3 * b4) * c := by simpa [ha4] using hS_eq
              have hne : a3 * b4 ≠ 0 := mul_ne_zero ha3 hb4
              have : a3.natDegree + b4.natDegree ≤ S.natDegree := by
                rw [hS3, natDegree_mul hne hc_ne, natDegree_mul ha3 hb4]; omega
              simp only [ha4, natDegree_zero, add_zero]; omega
            · have hne : a3 * a4 ≠ 0 := mul_ne_zero ha3 ha4
              have : a3.natDegree + a4.natDegree ≤ T.natDegree := by
                rw [hT_eq, natDegree_mul hne hc_ne, natDegree_mul ha3 ha4]; omega
              omega
        have hab : a3.natDegree + b4.natDegree ≤ 2 * M1 + 2 * M2 := by
          by_cases hlt : (a4 * b3).natDegree < (a3 * b4).natDegree
          · have hne : a3 * b4 + a4 * b3 ≠ 0 := by
              intro h0
              have : a3 * b4 = -(a4 * b3) := by linear_combination h0
              rw [this, natDegree_neg] at hlt
              exact lt_irrefl _ hlt
            have hdeg : (a3 * b4 + a4 * b3).natDegree = (a3 * b4).natDegree :=
              natDegree_add_eq_left_of_natDegree_lt hlt
            have ha3 : a3 ≠ 0 := by intro h0; simp [h0] at hlt
            have : a3.natDegree + b4.natDegree ≤ S.natDegree := by
              rw [hS_eq, natDegree_mul hne hc_ne, hdeg, natDegree_mul ha3 hb4]; omega
            omega
          · push Not at hlt
            have h1 : (a3 * b4).natDegree ≤ a4.natDegree + b3.natDegree := hlt.trans natDegree_mul_le
            by_cases ha3 : a3 = 0
            · simp only [ha3, natDegree_zero, zero_add]; omega
            · rw [natDegree_mul ha3 hb4] at h1; omega
        have hba : b3.natDegree + a4.natDegree ≤ 2 * M1 + 2 * M2 := by
          by_cases hlt : (a3 * b4).natDegree < (a4 * b3).natDegree
          · have hne : a3 * b4 + a4 * b3 ≠ 0 := by
              intro h0
              have : a4 * b3 = -(a3 * b4) := by linear_combination h0
              rw [this, natDegree_neg] at hlt
              exact lt_irrefl _ hlt
            have hdeg : (a3 * b4 + a4 * b3).natDegree = (a4 * b3).natDegree :=
              natDegree_add_eq_right_of_natDegree_lt hlt
            have ha4 : a4 ≠ 0 := by intro h0; simp [h0] at hlt
            have : a4.natDegree + b3.natDegree ≤ S.natDegree := by
              rw [hS_eq, natDegree_mul hne hc_ne, hdeg, natDegree_mul ha4 hb3]; omega
            omega
          · push Not at hlt
            have h1 : (a4 * b3).natDegree ≤ a3.natDegree + b4.natDegree := hlt.trans natDegree_mul_le
            by_cases ha4 : a4 = 0
            · simp only [ha4, natDegree_zero, add_zero]; omega
            · rw [natDegree_mul ha4 hb3] at h1; omega
        change max a3.natDegree b3.natDegree + max a4.natDegree b4.natDegree ≤ 2 * M1 + 2 * M2
        omega

private lemma ptDeg_parallelogram {A B : K} (h2 : (2 : K) ≠ 0)
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (P R : (Wtw A B).Point) :
    ptDeg (P + R) + ptDeg (P - R) = 2 * ptDeg P + 2 * ptDeg R := by
  have h1 := ptDeg_parallelogram_le h2 hdisc P R
  have h2' := ptDeg_parallelogram_le h2 hdisc (P + R) (P - R)
  have hPR1 : (P + R) + (P - R) = P + P := by abel
  have hPR2 : (P + R) - (P - R) = R + R := by abel
  rw [hPR1, hPR2, ptDeg_add_self h2 hdisc P, ptDeg_add_self h2 hdisc R] at h2'
  omega

private lemma ptDeg_quadratic {A B : K} (h2 : (2 : K) ≠ 0)
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (P Q : (Wtw A B).Point) :
    ∀ m n : ℤ,
      (ptDeg (m • P + n • Q) : ℤ) =
        m ^ 2 * (ptDeg P : ℤ) +
        m * n * ((ptDeg P : ℤ) + (ptDeg Q : ℤ) - (ptDeg (Q - P) : ℤ)) +
        n ^ 2 * (ptDeg Q : ℤ) := by
  have hpar : ∀ X Y : (Wtw A B).Point,
      (ptDeg (X + Y) : ℤ) + (ptDeg (X - Y) : ℤ) = 2 * (ptDeg X : ℤ) + 2 * (ptDeg Y : ℤ) :=
    fun X Y => by exact_mod_cast ptDeg_parallelogram h2 hdisc X Y
  have hline : ∀ (X Y : (Wtw A B).Point) (k : ℤ),
      (ptDeg (X + k • Y) : ℤ) =
        (ptDeg X : ℤ) + k * ((ptDeg (X + Y) : ℤ) - (ptDeg X : ℤ) - (ptDeg Y : ℤ)) +
        k ^ 2 * (ptDeg Y : ℤ) := by
    intro X Y k
    have hstep : ∀ t : ℤ,
        (ptDeg (X + (t + 1) • Y) : ℤ) + (ptDeg (X + (t - 1) • Y) : ℤ) =
          2 * (ptDeg (X + t • Y) : ℤ) + 2 * (ptDeg Y : ℤ) := by
      intro t
      have h := hpar (X + t • Y) Y
      have h1 : X + t • Y + Y = X + (t + 1) • Y := by rw [add_zsmul, one_zsmul]; abel
      have h2'' : X + t • Y - Y = X + (t - 1) • Y := by rw [sub_zsmul, one_zsmul]; abel
      rw [h1, h2''] at h; exact h
    have hneg1 : (ptDeg (X + (-1 : ℤ) • Y) : ℤ) =
        2 * (ptDeg X : ℤ) + 2 * (ptDeg Y : ℤ) - (ptDeg (X + Y) : ℤ) := by
      have h := hstep 0
      simp only [zero_add, one_zsmul, zero_sub, zero_zsmul, add_zero] at h; linarith
    have hnat : ∀ n : ℕ,
        (ptDeg (X + (n : ℤ) • Y) : ℤ) =
          (ptDeg X : ℤ) + (n : ℤ) * ((ptDeg (X + Y) : ℤ) - (ptDeg X : ℤ) - (ptDeg Y : ℤ)) +
          (n : ℤ) ^ 2 * (ptDeg Y : ℤ) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        match n with
        | 0 => simp
        | 1 => simp; ring
        | j + 2 =>
          have ih1 := ih (j + 1) (by omega)
          have ih0 := ih j (by omega)
          have hs := hstep ((j : ℤ) + 1)
          have h1 : ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 1 + 1 := by push_cast; ring
          have h2'' : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
          have h3 : (j : ℤ) + 1 - 1 = (j : ℤ) := by ring
          rw [h3] at hs; rw [h1]; rw [h2''] at ih1; linarith
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hnat n
    · have hnat_neg : ∀ n : ℕ,
          (ptDeg (X + (-(n : ℤ)) • Y) : ℤ) =
            (ptDeg X : ℤ) + (-(n : ℤ)) * ((ptDeg (X + Y) : ℤ) - (ptDeg X : ℤ) - (ptDeg Y : ℤ)) +
            (-(n : ℤ)) ^ 2 * (ptDeg Y : ℤ) := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          match n with
          | 0 => simp
          | 1 => simp only [Nat.cast_one]; rw [hneg1]; ring
          | j + 2 =>
            have ih1 := ih (j + 1) (by omega)
            have ih0 := ih j (by omega)
            have hs := hstep (-((j : ℤ) + 1))
            have h1 : -((j : ℤ) + 1) - 1 = -((j + 2 : ℕ) : ℤ) := by push_cast; ring
            have h2'' : -((j : ℤ) + 1) + 1 = -(j : ℤ) := by ring
            have h3 : -((j + 1 : ℕ) : ℤ) = -((j : ℤ) + 1) := by push_cast; ring
            rw [h1, h2''] at hs; rw [h3] at ih1
            have hcast : ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 2 := by push_cast; ring
            rw [hcast] at hs ⊢
            linear_combination hs + 2 * ih1 - ih0
      exact hnat_neg n
  intro m n
  have h1 := hline (m • P) Q n
  have h0P : (ptDeg (m • P) : ℤ) = m ^ 2 * (ptDeg P : ℤ) := by
    have h := hline 0 P m
    simp only [zero_add, ptDeg_zero, Nat.cast_zero, sub_zero, sub_self, mul_zero] at h; exact h
  have h1P : (ptDeg (m • P + Q) : ℤ) =
      (ptDeg Q : ℤ) + m * ((ptDeg (Q + P) : ℤ) - (ptDeg Q : ℤ) - (ptDeg P : ℤ)) +
      m ^ 2 * (ptDeg P : ℤ) := by
    rw [add_comm]; exact hline Q P m
  have hPQ : (ptDeg (Q + P) : ℤ) + (ptDeg (Q - P) : ℤ) = 2 * (ptDeg Q : ℤ) + 2 * (ptDeg P : ℤ) :=
    hpar Q P
  rw [h1, h1P, h0P]
  linear_combination m * n * hPQ

private lemma X_pow_card_sub_X_eq_prod [Fintype K] :
    (X ^ Fintype.card K - X : K[X]) = ∏ c : K, (X - C c) := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hmon : (X ^ Fintype.card K - X : K[X]).Monic := by
    rw [Monic, leadingCoeff, FiniteField.X_pow_card_sub_X_natDegree_eq K h1]
    simp only [coeff_sub, coeff_X_pow_self, coeff_X]
    rw [if_neg h1.ne, sub_zero]
  have hroots : (X ^ Fintype.card K - X : K[X]).roots = Finset.univ.val :=
    FiniteField.roots_X_pow_card_sub_X K
  have hcard : (X ^ Fintype.card K - X : K[X]).roots.card =
      (X ^ Fintype.card K - X : K[X]).natDegree := by
    rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq K h1]
    rfl
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [hroots] at hprod
  exact hprod.symm

private lemma sq_X_sub_C_dvd_iff {P : K[X]} {c : K} :
    (X - C c) ^ 2 ∣ P ↔ P.eval c = 0 ∧ (derivative P).eval c = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    constructor
    · simp
    · simp [derivative_mul, derivative_pow]
  · rintro ⟨h0, h1⟩
    obtain ⟨M, rfl⟩ := dvd_iff_isRoot.mpr h0
    have hd : (derivative ((X - C c) * M)).eval c = M.eval c := by
      simp [derivative_mul]
    rw [hd] at h1
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr h1
    exact ⟨Q, by ring⟩

lemma hasse_bound_main (p : ℕ) (hp : Prime p) (hp5 : 5 ≤ p) (m : ℕ)
    [Fintype K] (hcard : Fintype.card K = p ^ (m + 1))
    (A B : K) (hdisc : (4 : K) * A ^ 3 + (27 : K) * B ^ 2 ≠ 0) :
    ((p ^ (m + 1) : ℤ) -
      (((Finset.univ : Finset (K × K)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B)).card : ℤ)) ^ 2 ≤
      4 * (p ^ (m + 1) : ℤ) := by
  have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
  have : CharP K p := charP_of_card hp_nat hcard
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP hp5
  have h3 : (3 : K) ≠ 0 := three_ne_zero_of_charP hp5
  have hΔ : (Wtw A B).Δ ≠ 0 := Wtw_Δ_ne_zero h2 hdisc
  set q : ℕ := p ^ (m + 1)
  have hq_card : Fintype.card K = q := hcard
  have hq_ge5 : 5 ≤ q := by
    calc 5 ≤ p := hp5
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp_nat.pos (Nat.succ_le_succ (Nat.zero_le m))
  have hp_odd : p % 2 = 1 := by
    have := hp_nat.eq_two_or_odd
    omega
  have hq_odd : q % 2 = 1 := by
    dsimp [q]
    induction (m + 1) with
    | zero => rfl
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
  set k : ℕ := (q - 1) / 2
  have hk_eq : 2 * k + 1 = q := by omega
  have hq_div2 : Fintype.card K / 2 = k := by rw [hq_card]; omega
  have hf_pow_q : (fPoly A B) ^ q = X ^ (3 * q) + C A * X ^ q + C B := by
    have : CharP K[X] p := Polynomial.charP
    have : Fact (Nat.Prime p) := ⟨hp_nat⟩
    have hq_eq : q = p ^ (m + 1) := rfl
    rw [fPoly, hq_eq, add_pow_char_pow, add_pow_char_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul]
    rw [← hq_eq, ← hq_card, FiniteField.pow_card A, FiniteField.pow_card B]
  have hf_pow_q_F : (fF A B) ^ q =
      (RatFunc.X ^ q) ^ 3 + RatFunc.C A * RatFunc.X ^ q + RatFunc.C B := by
    dsimp [fF]
    rw [← map_pow, hf_pow_q]
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [← pow_mul, mul_comm 3 q]
  have hP0_eq : (Wtw A B).Equation (fF A B * RatFunc.X) ((fF A B) ^ 2) := by
    rw [Wtw_equation_iff]
    have hfF_def : fF A B = RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B := by
      simp [fF, fPoly]
    calc ((fF A B) ^ 2) ^ 2 = (fF A B) ^ 3 * fF A B := by ring
      _ = (fF A B) ^ 3 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) := by rw [hfF_def]
      _ = (fF A B * RatFunc.X) ^ 3 + RatFunc.C A * (fF A B) ^ 2 * (fF A B * RatFunc.X) +
            RatFunc.C B * (fF A B) ^ 3 := by ring
  have hQ0_eq : (Wtw A B).Equation (fF A B * RatFunc.X ^ q) ((fF A B) ^ (k + 2)) := by
    rw [Wtw_equation_iff]
    calc ((fF A B) ^ (k + 2)) ^ 2 = (fF A B) ^ (2 * k + 1 + 3) := by rw [← pow_mul]; congr 1; omega
      _ = (fF A B) ^ 3 * (fF A B) ^ q := by rw [hk_eq, pow_add, mul_comm]
      _ = (fF A B) ^ 3 * ((RatFunc.X ^ q) ^ 3 + RatFunc.C A * RatFunc.X ^ q + RatFunc.C B) := by
            rw [hf_pow_q_F]
      _ = (fF A B * RatFunc.X ^ q) ^ 3 + RatFunc.C A * (fF A B) ^ 2 * (fF A B * RatFunc.X ^ q) +
            RatFunc.C B * (fF A B) ^ 3 := by ring
  set P0 : (Wtw A B).Point := WeierstrassCurve.Affine.Point.some (fF A B * RatFunc.X) ((fF A B) ^ 2)
    ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hP0_eq)
  set Q0 : (Wtw A B).Point := WeierstrassCurve.Affine.Point.some (fF A B * RatFunc.X ^ q) ((fF A B) ^ (k + 2))
    ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hQ0_eq)
  have hf_ne : fF A B ≠ 0 := fF_ne_zero A B
  have hdeg_P0 : ptDeg P0 = 1 := by
    change rfDeg (fF A B * RatFunc.X / fF A B) = 1
    rw [mul_div_cancel_left₀ _ hf_ne]
    simpa [RatFunc.algebraMap_X] using rfDeg_algebraMap (X : K[X])
  have hdeg_Q0 : ptDeg Q0 = q := by
    change rfDeg (fF A B * RatFunc.X ^ q / fF A B) = q
    rw [mul_div_cancel_left₀ _ hf_ne]
    have hXq : (RatFunc.X : RatFunc K) ^ q = algebraMap K[X] (RatFunc K) (X ^ q) := by
      simp [RatFunc.algebraMap_X]
    rw [hXq, rfDeg_algebraMap, natDegree_X_pow]
  -- Compute Q0 - P0
  have hXq_ne_X : (RatFunc.X : RatFunc K) ^ q ≠ RatFunc.X := by
    intro heq
    have hpoly : (X ^ q : K[X]) = X := by
      apply RatFunc.algebraMap_injective K
      simpa [RatFunc.algebraMap_X] using heq
    have hdeg := congrArg Polynomial.natDegree hpoly
    simp only [natDegree_X_pow, natDegree_X] at hdeg
    omega
  have hxQ_ne_xP : fF A B * RatFunc.X ^ q ≠ fF A B * RatFunc.X :=
    fun heq => hXq_ne_X (mul_left_cancel₀ hf_ne heq)
  set N : K[X] := fPoly A B * ((fPoly A B) ^ k + 1) ^ 2 - (X ^ q + X) * (X ^ q - X) ^ 2
  set Den : K[X] := (X ^ q - X) ^ 2
  have hDen_ne : Den ≠ 0 := pow_ne_zero 2 (by
    rw [← hq_card]; exact FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card)
  have hQP_x : ptDeg (Q0 - P0) =
      rfDeg (algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) Den) := by
    have hnegP0 : -P0 = WeierstrassCurve.Affine.Point.some (fF A B * RatFunc.X) (-((fF A B) ^ 2))
        (Wtw_nonsingular_neg ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hP0_eq)) := by
      change WeierstrassCurve.Affine.Point.some (fF A B * RatFunc.X)
        ((Wtw A B).negY (fF A B * RatFunc.X) ((fF A B) ^ 2)) _ = _
      simp [WeierstrassCurve.Affine.negY, Wtw]
    rw [sub_eq_add_neg, hnegP0, WeierstrassCurve.Affine.Point.add_of_X_ne hxQ_ne_xP]
    change rfDeg ((Wtw A B).addX (fF A B * RatFunc.X ^ q) (fF A B * RatFunc.X)
      ((Wtw A B).slope (fF A B * RatFunc.X ^ q) (fF A B * RatFunc.X)
        ((fF A B) ^ (k + 2)) (-((fF A B) ^ 2))) / fF A B) = _
    congr 1
    have hslope : (Wtw A B).slope (fF A B * RatFunc.X ^ q) (fF A B * RatFunc.X)
        ((fF A B) ^ (k + 2)) (-((fF A B) ^ 2)) =
        fF A B * ((fF A B) ^ k + 1) / (RatFunc.X ^ q - RatFunc.X) := by
      rw [WeierstrassCurve.Affine.slope, if_neg hxQ_ne_xP]
      have hne : RatFunc.X ^ q - RatFunc.X ≠ 0 := sub_ne_zero.mpr hXq_ne_X
      have hne2 : fF A B * RatFunc.X ^ q - fF A B * RatFunc.X ≠ 0 := sub_ne_zero.mpr hxQ_ne_xP
      field_simp [hne, hne2]
      rw [pow_add]
      ring
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, Wtw, N, Den, map_sub, map_add, map_mul, map_pow,
      map_one, RatFunc.algebraMap_X]
    have hne : RatFunc.X ^ q - RatFunc.X ≠ 0 := sub_ne_zero.mpr hXq_ne_X
    change ((fF A B * ((fF A B) ^ k + 1) / (RatFunc.X ^ q - RatFunc.X)) ^ 2 +
        0 * (fF A B * ((fF A B) ^ k + 1) / (RatFunc.X ^ q - RatFunc.X)) - 0 -
        fF A B * RatFunc.X ^ q - fF A B * RatFunc.X) / fF A B =
      (fF A B * ((fF A B) ^ k + 1) ^ 2 - (RatFunc.X ^ q + RatFunc.X) * (RatFunc.X ^ q - RatFunc.X) ^ 2) /
        (RatFunc.X ^ q - RatFunc.X) ^ 2
    field_simp [hf_ne, hne]
    ring
  -- Degree of N is 2 * q + 1
  have hN_deg : N.natDegree = 2 * q + 1 := by
    have hN_exp : N = X ^ (2 * q + 1) +
        (X ^ (q + 2) + C A * X ^ q - X ^ 3 + C B + C (2 : K) * (fPoly A B) ^ (k + 1) + fPoly A B) := by
      dsimp only [N]
      have hfq : fPoly A B * ((fPoly A B) ^ k + 1) ^ 2 =
          (fPoly A B) ^ q + C (2 : K) * (fPoly A B) ^ (k + 1) + fPoly A B := by
        have h1 : (fPoly A B) ^ q = fPoly A B * ((fPoly A B) ^ k) ^ 2 := by
          rw [← pow_mul, ← pow_succ', mul_comm, hk_eq]
        have h2' : (fPoly A B) ^ (k + 1) = fPoly A B * (fPoly A B) ^ k := by rw [pow_succ']
        rw [h1, h2']
        simp only [map_ofNat]
        ring
      rw [hfq, hf_pow_q]
      have h3q : (X ^ (3 * q) : K[X]) = (X ^ q) ^ 3 := by rw [← pow_mul, mul_comm]
      have h2q1 : (X ^ (2 * q + 1) : K[X]) = (X ^ q) ^ 2 * X := by
        rw [pow_add, pow_one, mul_comm 2 q, pow_mul]
      have hq2 : (X ^ (q + 2) : K[X]) = X ^ q * X ^ 2 := by rw [pow_add]
      rw [h3q, h2q1, hq2]
      ring
    rw [hN_exp]
    have htail : (X ^ (q + 2) + C A * X ^ q - X ^ 3 + C B + C (2 : K) * (fPoly A B) ^ (k + 1) + fPoly A B).natDegree <
        (X ^ (2 * q + 1) : K[X]).natDegree := by
      rw [natDegree_X_pow]
      have hlt : ∀ P : K[X], P.natDegree ≤ 2 * q → P.natDegree < 2 * q + 1 := fun _ h => by omega
      apply hlt
      refine natDegree_add_le_of_le (natDegree_add_le_of_le (natDegree_add_le_of_le
        (natDegree_sub_le_of_le' (natDegree_add_le_of_le ?_ ?_) ?_) ?_) ?_) ?_
      · rw [natDegree_X_pow]; omega
      · exact (natDegree_C_mul_le A (X ^ q)).trans (by rw [natDegree_X_pow]; omega)
      · rw [natDegree_X_pow]; omega
      · rw [natDegree_C]; omega
      · exact (natDegree_C_mul_le (2 : K) _).trans
          (natDegree_pow_le.trans (by rw [fPoly_natDegree]; omega))
      · rw [fPoly_natDegree]; omega
    rw [natDegree_add_eq_left_of_natDegree_lt htail, natDegree_X_pow]
  -- Derivative of N evaluated at c : K
  have hN_eval : ∀ c : K, N.eval c = (fPoly A B).eval c * (((fPoly A B).eval c) ^ k + 1) ^ 2 := by
    intro c
    have hcq : c ^ q = c := by rw [← hq_card]; exact FiniteField.pow_card c
    simp [N, hcq]
  have hN_deriv_eval : ∀ c : K,
      (derivative N).eval c = (derivative (fPoly A B)).eval c * (((fPoly A B).eval c) ^ k + 1) := by
    intro c
    have hcq : c ^ q = c := by rw [← hq_card]; exact FiniteField.pow_card c
    have hq0 : (q : K) = 0 := by
      rw [show (q : K) = ((p ^ (m + 1) : ℕ) : K) from rfl, Nat.cast_pow, CharP.cast_eq_zero K p,
        zero_pow (Nat.succ_ne_zero m)]
    have h2k : ((2 * k + 1 : ℕ) : K) = 0 := by rw [hk_eq, hq0]
    have h2k2 : (2 : K) * ((k + 1 : ℕ) : K) = 1 := by
      have : (2 : K) * ((k + 1 : ℕ) : K) = ((2 * k + 1 : ℕ) : K) + 1 := by push_cast; ring
      rw [this, h2k, zero_add]
    have hderiv1 : derivative (fPoly A B * ((fPoly A B) ^ k + 1) ^ 2) =
        derivative (fPoly A B) * ((fPoly A B) ^ k + 1) := by
      have hfq : fPoly A B * ((fPoly A B) ^ k + 1) ^ 2 =
          (fPoly A B) ^ q + C (2 : K) * (fPoly A B) ^ (k + 1) + fPoly A B := by
        have h1 : (fPoly A B) ^ q = fPoly A B * ((fPoly A B) ^ k) ^ 2 := by
          rw [← pow_mul, ← pow_succ', mul_comm, hk_eq]
        have h2' : (fPoly A B) ^ (k + 1) = fPoly A B * (fPoly A B) ^ k := by rw [pow_succ']
        rw [h1, h2']; simp only [map_ofNat]; ring
      rw [hfq, derivative_add, derivative_add, derivative_pow, derivative_C_mul, derivative_pow]
      have hqC : C (q : K) = (0 : K[X]) := by rw [hq0, map_zero]
      have h2k2C : C (2 : K) * C ((k + 1 : ℕ) : K) = (1 : K[X]) := by
        rw [← map_mul, h2k2, map_one]
      rw [hqC, zero_mul, zero_mul, zero_add, Nat.add_sub_cancel]
      calc C (2 : K) * (C ((k + 1 : ℕ) : K) * fPoly A B ^ k * derivative (fPoly A B)) +
            derivative (fPoly A B)
          = (C (2 : K) * C ((k + 1 : ℕ) : K)) * (fPoly A B ^ k * derivative (fPoly A B)) +
            derivative (fPoly A B) := by ring
        _ = derivative (fPoly A B) * ((fPoly A B) ^ k + 1) := by rw [h2k2C]; ring
    have hderiv2 : (derivative ((X ^ q + X) * (X ^ q - X) ^ 2)).eval c = 0 := by
      simp [derivative_mul, derivative_pow, hcq]
    dsimp only [N]
    rw [derivative_sub, hderiv1, eval_sub, hderiv2, sub_zero, eval_mul, eval_add, eval_pow, eval_one]
  -- Multiplicity e(c) = card {y in K : y^2 = f(c)}
  let e : K → ℕ := fun c => ((Finset.univ : Finset K).filter (fun y => y ^ 2 = (fPoly A B).eval c)).card
  have he_le2 : ∀ c : K, e c ≤ 2 := by
    intro c
    have hsub : (Finset.univ : Finset K).filter (fun y => y ^ 2 = (fPoly A B).eval c) ⊆
        (X ^ 2 - C ((fPoly A B).eval c) : K[X]).roots.toFinset := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Multiset.mem_toFinset, mem_roots (by
        intro h0
        have := congrArg (fun P : K[X] => P.coeff 2) h0
        simp [coeff_X_pow] at this)]
      simp [IsRoot, hy.2]
    have hcard_le := Finset.card_le_card hsub
    have hroots_le : (X ^ 2 - C ((fPoly A B).eval c) : K[X]).roots.toFinset.card ≤ 2 := by
      calc (X ^ 2 - C ((fPoly A B).eval c) : K[X]).roots.toFinset.card
          ≤ (X ^ 2 - C ((fPoly A B).eval c) : K[X]).roots.card := Multiset.toFinset_card_le _
        _ ≤ (X ^ 2 - C ((fPoly A B).eval c) : K[X]).natDegree := card_roots' _
        _ ≤ 2 := natDegree_sub_le_of_le' (by rw [natDegree_X_pow]) (by rw [natDegree_C]; omega)
    exact hcard_le.trans hroots_le
  have he_dvd : ∀ c : K, (X - C c) ^ (2 - e c) ∣ N ∧ (0 < e c → ¬ (X - C c) ^ (3 - e c) ∣ N) := by
    intro c
    by_cases hf0 : (fPoly A B).eval c = 0
    · have he1 : e c = 1 := by
        have hfilt : (Finset.univ : Finset K).filter (fun y => y ^ 2 = (fPoly A B).eval c) = {0} := by
          ext y; simp [hf0]
        simp [e, hfilt]
      rw [he1]
      constructor
      · simp only [Nat.reduceSub, pow_one]
        exact dvd_iff_isRoot.mpr (by rw [IsRoot, hN_eval, hf0, zero_mul])
      · intro _
        simp only [Nat.reduceSub]
        rw [sq_X_sub_C_dvd_iff]
        rintro ⟨_, hd0⟩
        rw [hN_deriv_eval, hf0, zero_pow (by omega : k ≠ 0), zero_add, mul_one] at hd0
        have hfc : c ^ 3 + A * c + B = 0 := by simpa [fPoly] using hf0
        have hfdc : 3 * c ^ 2 + A = 0 := by
          have : (derivative (fPoly A B)).eval c = 3 * c ^ 2 + A := by
            simp [fPoly, derivative_add, derivative_pow]
          rw [← this]; exact hd0
        have hdisc0 : 4 * A ^ 3 + 27 * B ^ 2 = 0 := by
          linear_combination 4 * A ^ 2 * hfdc - 3 * (2 * A * c - 3 * B) * (3 * hfc - c * hfdc)
        exact hdisc hdisc0
    · by_cases hsq : IsSquare ((fPoly A B).eval c)
      · obtain ⟨y, hy⟩ := hsq
        have hy_sq : y ^ 2 = (fPoly A B).eval c := by rw [sq, hy]
        have hy_ne : y ≠ 0 := fun hy0 => hf0 (by rw [← hy_sq, hy0]; simp)
        have hy_neg_ne : y ≠ -y := fun heq => hy_ne ((mul_eq_zero.mp (by linear_combination heq : (2 : K) * y = 0)).resolve_left h2)
        have he2 : e c = 2 := by
          have hfilt : (Finset.univ : Finset K).filter (fun z => z ^ 2 = (fPoly A B).eval c) = {y, -y} := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, ← hy_sq, sq_eq_sq_iff_eq_or_eq_neg]
          simp [e, hfilt, Finset.card_pair hy_neg_ne]
        rw [he2]
        constructor
        · simp
        · intro _
          simp only [Nat.reduceSub, pow_one]
          rw [dvd_iff_isRoot, IsRoot, hN_eval]
          have hfk : ((fPoly A B).eval c) ^ k = 1 := by
            rw [← hq_div2]
            exact (FiniteField.isSquare_iff (by
              rw [ringChar.eq K p]; omega) hf0).mp ⟨y, hy⟩
          rw [hfk]
          have h4K : (4 : K) ≠ 0 := by
            have : (4 : K) = 2 * 2 := by norm_num
            rw [this]; exact mul_ne_zero h2 h2
          have : (fPoly A B).eval c * (1 + 1) ^ 2 = 4 * (fPoly A B).eval c := by ring
          rw [this]
          exact mul_ne_zero h4K hf0
      · have he0 : e c = 0 := by
          have hfilt : (Finset.univ : Finset K).filter (fun z => z ^ 2 = (fPoly A B).eval c) = ∅ := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hz; exact hsq ⟨z, by rw [← sq, hz]⟩
          simp [e, hfilt]
        rw [he0]
        constructor
        · simp only [Nat.sub_zero]
          rw [sq_X_sub_C_dvd_iff]
          have hfk_ne1 : ((fPoly A B).eval c) ^ k ≠ 1 := by
            rw [← hq_div2]
            exact mt (FiniteField.isSquare_iff (by rw [ringChar.eq K p]; omega) hf0).mpr hsq
          have hfk_sq : (((fPoly A B).eval c) ^ k) ^ 2 = 1 := by
            rw [← pow_mul, show k * 2 = Fintype.card K - 1 by rw [hq_card]; omega]
            exact FiniteField.pow_card_sub_one_eq_one _ hf0
          have hfk_neg1 : ((fPoly A B).eval c) ^ k = -1 :=
            (sq_eq_one_iff.mp hfk_sq).resolve_left hfk_ne1
          rw [hN_eval, hN_deriv_eval, hfk_neg1]
          simp
        · intro h0; omega
  -- Factor Den = g * h with g | N and IsCoprime (N / g) h
  set g : K[X] := ∏ c : K, (X - C c) ^ (2 - e c)
  set h : K[X] := ∏ c : K, (X - C c) ^ (e c)
  have hgh : g * h = Den := by
    dsimp only [g, h, Den]
    rw [← Finset.prod_mul_distrib, ← hq_card, X_pow_card_sub_X_eq_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← pow_add, Nat.sub_add_cancel (he_le2 c)]
  have hg_dvd_N : g ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ (fun c _ => (he_dvd c).1)
    intro c1 _ c2 _ hne
    have hcop_lin : IsCoprime (X - C c1) (X - C c2) := by
      refine ⟨C (c2 - c1)⁻¹, -C (c2 - c1)⁻¹, ?_⟩
      have hsub : c2 - c1 ≠ 0 := sub_ne_zero.mpr hne.symm
      have hinv : C (c2 - c1)⁻¹ * C (c2 - c1) = (1 : K[X]) := by
        rw [← map_mul, inv_mul_cancel₀ hsub, map_one]
      calc C (c2 - c1)⁻¹ * (X - C c1) + -C (c2 - c1)⁻¹ * (X - C c2)
          = C (c2 - c1)⁻¹ * C (c2 - c1) := by simp only [map_sub]; ring
        _ = 1 := hinv
    exact hcop_lin.pow
  obtain ⟨N1, hN1⟩ := hg_dvd_N
  have hg_ne : g ≠ 0 := fun hg0 => hDen_ne (by rw [← hgh, hg0, zero_mul])
  have hh_ne : h ≠ 0 := fun hh0 => hDen_ne (by rw [← hgh, hh0, mul_zero])
  have hN1_cop_h : IsCoprime N1 h := by
    refine IsCoprime.prod_right fun c _ => ?_
    by_cases he0 : e c = 0
    · rw [he0, pow_zero]; exact isCoprime_one_right
    · refine IsCoprime.pow_right ?_
      have hirr : Irreducible (X - C c) := Polynomial.irreducible_X_sub_C c
      refine (hirr.coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      have hdvd_N : (X - C c) ^ (3 - e c) ∣ N := by
        have h1 : (X - C c) ^ (2 - e c) ∣ g :=
          Finset.dvd_prod_of_mem (fun x : K => (X - C x) ^ (2 - e x)) (Finset.mem_univ c)
        have h2' : (X - C c) ^ (2 - e c) * (X - C c) ∣ g * N1 := mul_dvd_mul h1 hdvd
        rw [← pow_succ, show 2 - e c + 1 = 3 - e c by have := he_le2 c; omega, ← hN1] at h2'
        exact h2'
      exact (he_dvd c).2 (Nat.pos_of_ne_zero he0) hdvd_N
  have hQP_deg : ptDeg (Q0 - P0) = max N1.natDegree h.natDegree := by
    rw [hQP_x, hN1, ← hgh]
    have hgF : algebraMap K[X] (RatFunc K) g ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hg_ne
    simp only [map_mul, mul_div_mul_left _ _ hgF]
    exact rfDeg_algebraMap_div_of_isCoprime hh_ne hN1_cop_h
  -- Degrees of h, g, N1
  have hmon_lin : ∀ (c : K) (r : ℕ), ((X - C c) ^ r).Monic :=
    fun c r => (Polynomial.monic_X_sub_C c).pow r
  have hh_deg : h.natDegree = ∑ c : K, e c := by
    dsimp only [h]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => hmon_lin c (e c))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hg_deg : g.natDegree = ∑ c : K, (2 - e c) := by
    dsimp only [g]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => hmon_lin c (2 - e c))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hNaff : (∑ c : K, e c) =
      ((Finset.univ : Finset (K × K)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B)).card := by
    have hcard_eq : ((Finset.univ : Finset (K × K)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B)).card =
        ∑ c : K, ((Finset.univ : Finset K).filter (fun y => y ^ 2 = c ^ 3 + A * c + B)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_nbij' (fun xy => ⟨xy.1, xy.2⟩) (fun p => (p.1, p.2)) ?_ ?_ ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact hxy
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp
      · intro xy _; rfl
      · intro p _; rfl
    rw [hcard_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [e, fPoly]
  have hsum_gh : g.natDegree + h.natDegree = 2 * q := by
    rw [hg_deg, hh_deg, ← Finset.sum_add_distrib]
    have h2s : (∑ c : K, (2 - e c + e c)) = ∑ _c : K, 2 :=
      Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (he_le2 c)
    rw [h2s, Finset.sum_const, Finset.card_univ, smul_eq_mul, hq_card, mul_comm]
  have hN1_ne : N1 ≠ 0 := by
    intro h0
    have hN0 : N = 0 := by rw [hN1, h0, mul_zero]
    rw [hN0, natDegree_zero] at hN_deg
    omega
  have hN1_deg : N1.natDegree = h.natDegree + 1 := by
    have hmul : g.natDegree + N1.natDegree = 2 * q + 1 := by
      rw [← natDegree_mul hg_ne hN1_ne, ← hN1, hN_deg]
    omega
  have hQP_val : ptDeg (Q0 - P0) =
      ((Finset.univ : Finset (K × K)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B)).card + 1 := by
    rw [hQP_deg, hN1_deg, max_eq_left (Nat.le_succ _), hh_deg, hNaff]
  -- Plug into quadratic form at m = -a, n = 2!
  set a : ℤ := (q : ℤ) -
    (((Finset.univ : Finset (K × K)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B)).card : ℤ)
  have hquad := ptDeg_quadratic h2 hdisc P0 Q0 (-a) 2
  have hnonneg : (0 : ℤ) ≤ (ptDeg ((-a) • P0 + (2 : ℤ) • Q0) : ℤ) := Nat.cast_nonneg _
  rw [hquad, hdeg_P0, hdeg_Q0, hQP_val] at hnonneg
  have ha_eq : (1 : ℤ) + (q : ℤ) -
      ((((Finset.univ : Finset (K × K)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B)).card + 1 : ℕ) : ℤ) =
      a := by
    push_cast
    dsimp only [a]
    ring
  rw [Nat.cast_one, ha_eq] at hnonneg
  change a ^ 2 ≤ 4 * (p ^ (m + 1) : ℤ)
  have hq_cast : (q : ℤ) = (p ^ (m + 1) : ℤ) := by dsimp [q]
  rw [← hq_cast]
  nlinarith

end Hasse

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro p hp hp5 m K _ _ hcard A B hdisc
  convert OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H1.hasse_bound_main p hp hp5 m hcard A B hdisc
