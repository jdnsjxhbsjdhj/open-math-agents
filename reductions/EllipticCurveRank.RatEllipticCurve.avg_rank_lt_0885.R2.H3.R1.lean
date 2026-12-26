import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3

Decomposes the Bhargava-Shankar Theorem 1 global 5-quotient sum bound on the volume scale
into four independent pillars:
1. H1: PPVW 5.1.1 height-counting asymptotic for RatEllipticCurve (controls the trivial coset
   0 in E(Q)/5E(Q) on every curve).
2. H2: Negligibility of the special locus with extra automorphisms (A = 0 or B = 0, i.e.,
   j in {0, 1728}) at the volume scale H^(5/6).
3. H3: Positive-discriminant generic locus (A != 0, B != 0, 4*A^3 + 27*B^2 < 0, real volume
   fraction 1/5) nontrivial 5-quotient upper bound for every fixed finite prime cutoff Y.
4. H4: Negative-discriminant generic locus (A != 0, B != 0, 0 < 4*A^3 + 27*B^2, real volume
   fraction 4/5) nontrivial 5-quotient upper bound for every fixed finite prime cutoff Y.

Unconditionally proved inside this file:
- riemannZeta_ten_re_pos and vol_const_pos: positivity of Re(zeta(10)) and the real volume
  constant 2^(4/3) * 3^(-3/2).
- euler_prod_tendsto_inv_zeta_ten: convergence of the finite Euler product over primes below Y
  of (1 - p^(-10)) to (Re(zeta(10)))^(-1), eliminating any infinite-sieve tail estimate from
  the upper-bound direction.
- heightLE_finite and finsum_partition_strata: exact 3-way partition of heightLE H into
  the special locus, the positive-discriminant generic locus, and the negative-discriminant
  generic locus.
- main: combines H1..H4 with the trivial-vs-nontrivial split n <= 1 + (n - 1) and finite
  Euler-product truncation to deduce the global (6 + eps) * c0 * H^(5/6) upper bound.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter Finset
open scoped BigOperators Topology

private lemma riemannZeta_ten_re_pos : 0 < (riemannZeta 10).re := by
  let s : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (10 : ℕ)
  have h10 : riemannZeta (10 : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    simpa using zeta_nat_eq_tsum_of_gt_one (k := 10) (by decide)
  have hcast : (s : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    rw [show (s : ℂ) = ∑' n : ℕ, ((1 / (n : ℝ) ^ (10 : ℕ) : ℝ) : ℂ) from
      Complex.ofReal_tsum (fun n : ℕ => 1 / (n : ℝ) ^ (10 : ℕ))]
    congr 1
    ext n
    push_cast
    rfl
  have hre : (riemannZeta 10).re = s := by
    rw [h10, ← hcast, Complex.ofReal_re]
  rw [hre]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (10 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h1 : (1 : ℝ) / (1 : ℕ) ^ (10 : ℕ) ≤ s :=
    hsum.le_tsum 1 (fun n _ => by positivity)
  linarith [show (0 : ℝ) < (1 : ℝ) / (1 : ℕ) ^ (10 : ℕ) by norm_num]

private lemma vol_const_pos :
    0 < (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) := by
  positivity

private lemma height_const_pos :
    0 < (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re :=
  div_pos vol_const_pos riemannZeta_ten_re_pos

private lemma euler_prod_tendsto_inv_zeta_ten :
    Tendsto (fun Y : ℕ => ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 10).re)⁻¹) := by
  have hz : Tendsto (fun Y : ℕ => ∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹)
      atTop (𝓝 (riemannZeta (10 : ℂ))) :=
    riemannZeta_eulerProduct (by norm_num)
  have hre : Tendsto (fun Y : ℕ =>
      (∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹).re)
      atTop (𝓝 (riemannZeta (10 : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp hz
  have hcast : ∀ Y : ℕ,
      (∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹).re =
        (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))⁻¹ := by
    intro Y
    have hprod : (∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹) =
        (((∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      congr 1
      rw [Complex.cpow_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_natCast,
        show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rw [hprod, Complex.ofReal_re]
  have hinv := hre.inv₀ riemannZeta_ten_re_pos.ne'
  refine hinv.congr fun Y => ?_
  rw [hcast Y, inv_inv]

private lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁
    cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H
  have hS : S.Finite := (Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)
  have himg : (f '' heightLE H) ⊆ S := by
    rintro _ ⟨E, hE, rfl⟩
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE
    have hA : E.A.natAbs ≤ H := by
      have ha1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := by
        rcases Nat.eq_zero_or_pos E.A.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 3 ≠ 0) _
      omega
    have hB : E.B.natAbs ≤ H := by
      have hb1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := by
        rcases Nat.eq_zero_or_pos E.B.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      omega
    dsimp [f]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (hS.subset himg).of_finite_image hinj.injOn

private lemma finsum_partition_strata (H : ℕ) (f : RatEllipticCurve → ℝ) :
    (∑ᶠ E : heightLE H, f E.1) =
      (∑ᶠ E : {E ∈ heightLE H | E.A = 0 ∨ E.B = 0}, f E.1) +
      (∑ᶠ E : {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, f E.1) +
      (∑ᶠ E : {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, f E.1) := by
  classical
  have hfin : (heightLE H).Finite := heightLE_finite H
  have hspec : ({E ∈ heightLE H | E.A = 0 ∨ E.B = 0}).Finite :=
    hfin.subset (fun _ h => h.1)
  have hpos : ({E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}).Finite :=
    hfin.subset (fun _ h => h.1)
  have hneg : ({E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}).Finite :=
    hfin.subset (fun _ h => h.1)
  rw [finsum_set_coe_eq_finsum_mem (f := f),
    finsum_set_coe_eq_finsum_mem (f := f),
    finsum_set_coe_eq_finsum_mem (f := f),
    finsum_set_coe_eq_finsum_mem (f := f),
    finsum_mem_eq_finite_toFinset_sum f hfin,
    finsum_mem_eq_finite_toFinset_sum f hspec,
    finsum_mem_eq_finite_toFinset_sum f hpos,
    finsum_mem_eq_finite_toFinset_sum f hneg]
  let U := hfin.toFinset
  let U_spec := U.filter (fun E => E.A = 0 ∨ E.B = 0)
  let U_gen := U.filter (fun E => ¬ (E.A = 0 ∨ E.B = 0))
  let U_pos := U_gen.filter (fun E => 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0)
  let U_neg := U_gen.filter (fun E => ¬ (4 * E.A ^ 3 + 27 * E.B ^ 2 < 0))
  have hspec_eq : hspec.toFinset = U_spec := by
    ext E
    simp only [U_spec, U, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter]
  have hpos_eq : hpos.toFinset = U_pos := by
    ext E
    simp only [U_pos, U_gen, U, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter,
      not_or, and_assoc]
  have hneg_eq : hneg.toFinset = U_neg := by
    ext E
    simp only [U_neg, U_gen, U, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter,
      not_or, and_assoc]
    constructor
    · rintro ⟨hH, hA, hB, hgt⟩
      exact ⟨hH, hA, hB, by omega⟩
    · rintro ⟨hH, hA, hB, hnotlt⟩
      have hne := E.Δ_ne_zero
      exact ⟨hH, hA, hB, by omega⟩
  rw [hspec_eq, hpos_eq, hneg_eq]
  have h1 : (∑ E ∈ U_spec, f E) + (∑ E ∈ U_gen, f E) = ∑ E ∈ U, f E :=
    Finset.sum_filter_add_sum_filter_not U (fun E => E.A = 0 ∨ E.B = 0) f
  have h2 : (∑ E ∈ U_pos, f E) + (∑ E ∈ U_neg, f E) = ∑ E ∈ U_gen, f E :=
    Finset.sum_filter_add_sum_filter_not U_gen (fun E => 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) f
  linarith

/-- Formula 5.1.1 of PPVW2016: asymptotic count of rational elliptic curves by naive height. -/
def H1 : Prop :=
  Tendsto (fun H : ℕ => ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ))
    atTop (𝓝 (2 ^ (4 / 3 : ℝ) * 3 ^ (-3 / 2 : ℝ) / (riemannZeta 10).re))

/-- Negligibility of special curves with extra automorphisms (A = 0 or B = 0, i.e., j in {0, 1728}):
their total nontrivial 5-quotient contribution is o(H^(5/6)). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : {E ∈ heightLE H | E.A = 0 ∨ E.B = 0},
      ((Nat.card (E.1.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) - 1 : ℕ) : ℝ)) ≤
      ε * (H : ℝ) ^ (5 / 6 : ℝ)

/-- Positive-discriminant generic locus (4*A^3 + 27*B^2 < 0, real volume fraction 1/5):
for every fixed finite prime cutoff Y, the total nontrivial 5-quotient sum is at most
(1 + eps) * V_inf * prod_{p < Y} (1 - p^(-10)) * H^(5/6). -/
def H3 : Prop :=
  ∀ Y : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0},
      ((Nat.card (E.1.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) - 1 : ℕ) : ℝ)) ≤
      (1 + ε) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) *
        ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) *
        (H : ℝ) ^ (5 / 6 : ℝ)

/-- Negative-discriminant generic locus (0 < 4*A^3 + 27*B^2, real volume fraction 4/5):
for every fixed finite prime cutoff Y, the total nontrivial 5-quotient sum is at most
(4 + eps) * V_inf * prod_{p < Y} (1 - p^(-10)) * H^(5/6). -/
def H4 : Prop :=
  ∀ Y : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2},
      ((Nat.card (E.1.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) - 1 : ℕ) : ℝ)) ≤
      (4 + ε) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) *
        ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) *
        (H : ℝ) ^ (5 / 6 : ℝ)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2.H3 := by
  classical
  intro hcount hspec hpos hneg ε hε
  set V : ℝ := (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)
  set z : ℝ := (riemannZeta 10).re
  set c₀ : ℝ := V / z
  have hV : 0 < V := vol_const_pos
  have hz : 0 < z := riemannZeta_ten_re_pos
  have hc₀ : 0 < c₀ := height_const_pos
  have hcount_ub : ∀ᶠ H : ℕ in atTop,
      ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) < (1 + ε / 4) * c₀ := by
    have hlt : c₀ < (1 + ε / 4) * c₀ := by nlinarith
    exact hcount.eventually (Iio_mem_nhds hlt)
  let δY : ℝ := (ε / 4) * z⁻¹ / (5 + ε / 4)
  have hδY : 0 < δY := by
    have hzinv : 0 < z⁻¹ := inv_pos.mpr hz
    have hden : 0 < 5 + ε / 4 := by linarith
    exact div_pos (mul_pos (by linarith) hzinv) hden
  have heuler_ev : ∀ᶠ Y : ℕ in atTop,
      (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) < z⁻¹ + δY :=
    euler_prod_tendsto_inv_zeta_ten.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨Y, hY⟩ := heuler_ev.exists
  set P : ℝ := ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)
  have hVP : (5 + ε / 4) * (V * P) ≤ (5 + ε / 2) * c₀ := by
    have hmul : (5 + ε / 4) * P ≤ (5 + ε / 2) * z⁻¹ := by
      have h1 : (5 + ε / 4) * (z⁻¹ + δY) = (5 + ε / 2) * z⁻¹ := by
        dsimp only [δY]
        have hden : (5 + ε / 4 : ℝ) ≠ 0 := by linarith
        field_simp [hden]
        ring
      have h2 : (5 + ε / 4) * P ≤ (5 + ε / 4) * (z⁻¹ + δY) :=
        mul_le_mul_of_nonneg_left hY.le (by linarith)
      linarith
    have h3 : (5 + ε / 4) * (V * P) = V * ((5 + ε / 4) * P) := by ring
    have h4 : (5 + ε / 2) * c₀ = V * ((5 + ε / 2) * z⁻¹) := by
      dsimp only [c₀]
      rw [div_eq_mul_inv]
      ring
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_left hmul hV.le
  filter_upwards [hcount_ub, hspec ((ε / 4) * c₀) (mul_pos (by linarith) hc₀),
    hpos Y (ε / 8) (by linarith), hneg Y (ε / 8) (by linarith),
    eventually_ge_atTop 1] with H hHcnt hHspec hHpos hHneg hH1
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < (H : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hH_pos _
  have hfin : (heightLE H).Finite := heightLE_finite H
  let qFull : RatEllipticCurve → ℝ := fun E =>
    (Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) : ℝ)
  let qNontriv : RatEllipticCurve → ℝ := fun E =>
    ((Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) - 1 : ℕ) : ℝ)
  have hsplit_triv :
      (∑ᶠ E : heightLE H, qFull E.1) ≤
        ((heightLE H).ncard : ℝ) + ∑ᶠ E : heightLE H, qNontriv E.1 := by
    rw [finsum_set_coe_eq_finsum_mem (f := qFull),
      finsum_set_coe_eq_finsum_mem (f := qNontriv),
      finsum_mem_eq_finite_toFinset_sum qFull hfin,
      finsum_mem_eq_finite_toFinset_sum qNontriv hfin,
      Set.ncard_eq_toFinset_card (heightLE H) hfin]
    have hpt : ∀ E : RatEllipticCurve, qFull E ≤ 1 + qNontriv E := by
      intro E
      dsimp only [qFull, qNontriv]
      have hnat : ∀ n : ℕ, n ≤ 1 + (n - 1) := fun n => by omega
      exact_mod_cast hnat _
    have hsum := Finset.sum_le_sum (s := hfin.toFinset) fun E _ => hpt E
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  have hpart := finsum_partition_strata H qNontriv
  have hcnt_mul : ((heightLE H).ncard : ℝ) ≤ (1 + ε / 4) * c₀ * (H : ℝ) ^ (5 / 6 : ℝ) :=
    le_of_lt ((div_lt_iff₀ hR_pos).mp hHcnt)
  have hHspec' :
      (∑ᶠ E : {E ∈ heightLE H | E.A = 0 ∨ E.B = 0}, qNontriv E.1) ≤
        (ε / 4) * c₀ * (H : ℝ) ^ (5 / 6 : ℝ) := hHspec
  have hHpos' :
      (∑ᶠ E : {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, qNontriv E.1) ≤
        (1 + ε / 8) * (V * P) * (H : ℝ) ^ (5 / 6 : ℝ) := hHpos
  have hHneg' :
      (∑ᶠ E : {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, qNontriv E.1) ≤
        (4 + ε / 8) * (V * P) * (H : ℝ) ^ (5 / 6 : ℝ) := hHneg
  have hgen_sum :
      (∑ᶠ E : {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, qNontriv E.1) +
      (∑ᶠ E : {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, qNontriv E.1) ≤
        (5 + ε / 2) * c₀ * (H : ℝ) ^ (5 / 6 : ℝ) := by
    have hadd :
        (∑ᶠ E : {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, qNontriv E.1) +
        (∑ᶠ E : {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, qNontriv E.1) ≤
          (5 + ε / 4) * (V * P) * (H : ℝ) ^ (5 / 6 : ℝ) := by
      linarith [hHpos', hHneg']
    have hscale : (5 + ε / 4) * (V * P) * (H : ℝ) ^ (5 / 6 : ℝ) ≤
        (5 + ε / 2) * c₀ * (H : ℝ) ^ (5 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_right hVP hR_pos.le
    exact hadd.trans hscale
  change (∑ᶠ E : heightLE H, qFull E.1) ≤ (6 + ε) * c₀ * (H : ℝ) ^ (5 / 6 : ℝ)
  linarith [hsplit_triv, hpart, hcnt_mul, hHspec', hgen_sum]

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1
