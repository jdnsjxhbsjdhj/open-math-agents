import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H2.R1.H4

Decomposes the Ellenberg-Venkatesh pointwise bound |Cl(Q(sqrt(d)))[3]| <= C * |d|^(67/200)
into four independent pillars:
1. H1: Chebyshev lower bound on primes p > 3 with p == 2 (mod 3): pi(X; 3, 2) >= c * X / log X.
2. H2: Imaginary quadratic Ellenberg-Venkatesh coset + class number bound (d < 0):
   |Cl(Q(sqrt(d)))[3]| * max(1, |S(d, floor((|d|/4)^(1/6)))|) <= C * |d|^(1/2) * (log |d| + 1).
3. H3: Real quadratic Ellenberg-Venkatesh coset + regulator-class-number bound (1 < d):
   |Cl(Q(sqrt(d)))[3]| * max(1, |S(d, floor((|d|/8)^(1/6)))|) <= C * |d|^(1/2) * (log |d| + 1)^2.
4. H4: Scholz reflection theorem (1932):
   |Cl(Q(sqrt(d)))[3]| <= 3 * |Cl(Q(sqrt(reflect d)))[3]|.

Unconditionally proved inside this file:
- Involution, squarefreeness, and magnitude bounds for reflect(d).
- Non-squareness of -3 in ZMod p for primes p > 3 with p == 2 (mod 3), via order-3 units.
- Split-prime dichotomy: every prime p > 3 with p == 2 (mod 3) and p not dividing d splits
  in either Q(sqrt(d)) or Q(sqrt(reflect d)).
- Prime-divisor bound |{p | d}| <= log |d| / log 2.
- Full asymptotic combination giving |Cl(Q(sqrt(d)))[3]| <= C * |d|^(67/200) for all squarefree d.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1

open Finset
open scoped Classical

private noncomputable def quadCl3 (d : ℤ) : ℕ :=
  if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
    letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
    Nat.card {x : ClassGroup (NumberField.RingOfIntegers
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1}
  else 1

private def reflect (d : ℤ) : ℤ :=
  if (3 : ℤ) ∣ d then -(d / 3) else -3 * d

private noncomputable def splitPrimes (d : ℤ) (Z : ℕ) : Finset ℕ :=
  (Nat.primesBelow Z).filter (fun p : ℕ => 3 < p ∧ ¬ ((p : ℤ) ∣ d) ∧ ∃ a : ZMod p, a ^ 2 = (d : ZMod p))

private lemma squarefree_int_iff_natAbs {d : ℤ} : Squarefree d ↔ Squarefree d.natAbs := by
  constructor
  · intro hd n hn
    have hZ : ((n : ℤ) * (n : ℤ)) ∣ d := by
      have h1 : ((n * n : ℕ) : ℤ) ∣ (d.natAbs : ℤ) := Int.ofNat_dvd.mpr hn
      have h2 : (d.natAbs : ℤ) ∣ d := Int.natAbs_dvd_self
      rw [Nat.cast_mul] at h1
      exact h1.trans h2
    have hu : IsUnit (n : ℤ) := hd (n : ℤ) hZ
    have hna : (n : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
    exact Nat.isUnit_iff.mpr (by simpa using hna)
  · intro hd x hx
    have hnat : x.natAbs * x.natAbs ∣ d.natAbs := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hx
      simpa [Int.natAbs_mul] using h1
    have hu : IsUnit x.natAbs := hd x.natAbs hnat
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.isUnit_iff.mp hu)

private lemma reflect_squarefree {d : ℤ} (hd : Squarefree d) : Squarefree (reflect d) := by
  unfold reflect
  split_ifs with h3
  · rcases h3 with ⟨k, rfl⟩
    have hdiv : (3 * k) / 3 = k := by omega
    rw [hdiv]
    rw [squarefree_int_iff_natAbs] at hd ⊢
    rw [Int.natAbs_neg]
    have hkd : k.natAbs ∣ (3 * k).natAbs := by
      rw [Int.natAbs_mul]
      exact dvd_mul_left k.natAbs _
    exact hd.squarefree_of_dvd hkd
  · rw [squarefree_int_iff_natAbs] at hd ⊢
    have habs : (-3 * d).natAbs = 3 * d.natAbs := by
      rw [Int.natAbs_mul]
      rfl
    rw [habs]
    have h3p : Nat.Prime 3 := by decide
    have hndvd : ¬ (3 ∣ d.natAbs) := by
      intro h
      apply h3
      have h1 : ((3 : ℕ) : ℤ) ∣ (d.natAbs : ℤ) := Int.ofNat_dvd.mpr h
      exact h1.trans Int.natAbs_dvd_self
    have hcop : Nat.Coprime 3 d.natAbs := h3p.coprime_iff_not_dvd.mpr hndvd
    exact (Nat.squarefree_mul hcop).mpr ⟨h3p.squarefree, hd⟩

private lemma reflect_natAbs_bounds (d : ℤ) :
    d.natAbs ≤ 3 * (reflect d).natAbs ∧ (reflect d).natAbs ≤ 3 * d.natAbs := by
  unfold reflect
  split_ifs with h3
  · rcases h3 with ⟨k, rfl⟩
    have hdiv : (3 * k) / 3 = k := by omega
    rw [hdiv, Int.natAbs_neg, Int.natAbs_mul]
    change 3 * k.natAbs ≤ 3 * k.natAbs ∧ k.natAbs ≤ 3 * (3 * k.natAbs)
    omega
  · rw [Int.natAbs_mul]
    change d.natAbs ≤ 3 * (3 * d.natAbs) ∧ 3 * d.natAbs ≤ 3 * d.natAbs
    omega

private lemma reflect_sign {d : ℤ} (hd : d ≠ 0) :
    (d < 0 → 0 < reflect d) ∧ (0 < d → reflect d < 0) := by
  unfold reflect
  split_ifs with h3
  · rcases h3 with ⟨k, rfl⟩
    have hdiv : (3 * k) / 3 = k := by omega
    rw [hdiv]
    constructor <;> omega
  · constructor <;> omega

private lemma neg_three_not_isSquare_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hmod : p % 3 = 2) :
    ¬ IsSquare (-3 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨a, ha⟩
  have ha2 : a ^ 2 = (-3 : ZMod p) := by rw [sq, ← ha]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  set ω : ZMod p := (-1 + a) * (2 : ZMod p)⁻¹
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    have hnum : (-1 + a) ^ 3 = (2 : ZMod p) ^ 3 := by
      have hcalc : (-1 + a) ^ 3 = -1 + 3 * a - 3 * a ^ 2 + a * a ^ 2 := by ring
      rw [hcalc, ha2]
      ring
    rw [mul_pow, hnum, ← mul_pow, mul_inv_cancel₀ h2ne, one_pow]
  have hωne1 : ω ≠ 1 := by
    intro h1
    have h2eq : -1 + a = (2 : ZMod p) := by
      have hmul := congrArg (fun x : ZMod p => x * 2) h1
      dsimp only [ω] at hmul
      rw [mul_assoc, inv_mul_cancel₀ h2ne, mul_one, one_mul] at hmul
      exact hmul
    have ha3 : a = 3 := by
      have := congrArg (fun x : ZMod p => x + 1) h2eq
      ring_nf at this
      simpa using this
    have h12 : (12 : ZMod p) = 0 := by
      have h9 : (3 : ZMod p) ^ 2 = -3 := calc
        (3 : ZMod p) ^ 2 = a ^ 2 := by rw [ha3]
        _ = -3 := ha2
      have : (3 : ZMod p) ^ 2 + 3 = 0 := by rw [h9]; ring
      norm_num at this
      exact this
    have hd : p ∣ 12 := (ZMod.natCast_eq_zero_iff 12 p).mp (by simpa using h12)
    have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hd
    interval_cases p <;> simp_all
  have hωne0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hω3
    exact zero_ne_one hω3
  let u : (ZMod p)ˣ := Units.mk0 ω hωne0
  have hu3 : u ^ 3 = 1 := by
    ext
    simpa [u] using hω3
  have hune1 : u ≠ 1 := by
    intro h1
    apply hωne1
    simpa [u] using congrArg Units.val h1
  have hord_dvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h1
    exact hune1 (orderOf_eq_one_iff.mp h1)
  have h3p : Nat.Prime 3 := by decide
  have hord3 : orderOf u = 3 := by
    rcases h3p.eq_one_or_self_of_dvd _ hord_dvd with h1 | h3
    · exact absurd h1 hord_ne1
    · exact h3
  have hdvd_card : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [← hord3]
    exact orderOf_dvd_card
  rw [ZMod.card_units] at hdvd_card
  omega

private lemma dichotomy_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hmod : p % 3 = 2)
    {d : ℤ} (hd : ¬ ((p : ℤ) ∣ d)) :
    (∃ a : ZMod p, a ^ 2 = (d : ZMod p)) ∨ (∃ a : ZMod p, a ^ 2 = (reflect d : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro h0
    exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h0)
  by_cases hsq : IsSquare (d : ZMod p)
  · left
    rcases hsq with ⟨a, ha⟩
    exact ⟨a, by rw [sq, ← ha]⟩
  · right
    have hleg_d : legendreSym p d = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
    have hleg_m3 : legendreSym p (-3 : ℤ) = -1 := by
      refine (legendreSym.eq_neg_one_iff p).mpr ?_
      simpa using neg_three_not_isSquare_zmod hp hp3 hmod
    have hleg_prod : legendreSym p (-3 * d) = 1 := by
      rw [legendreSym.mul, hleg_m3, hleg_d]
      norm_num
    have hm3ne : (-3 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ (-3 : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (-3) p).mp (by simpa using h0)
      have hnat : p ∣ 3 := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd
        simpa using this
      have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hnat
      omega
    have hprod0 : ((-3 * d : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      exact mul_ne_zero hm3ne hd0
    have hsq_prod : IsSquare ((-3 * d : ℤ) : ZMod p) :=
      (legendreSym.eq_one_iff p hprod0).mp hleg_prod
    rcases hsq_prod with ⟨a, ha⟩
    have ha2 : a ^ 2 = ((-3 * d : ℤ) : ZMod p) := by rw [sq, ← ha]
    unfold reflect
    split_ifs with h3
    · have h3ne : (3 : ZMod p) ≠ 0 := by
        intro h0
        have hnat : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
        have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hnat
        omega
      refine ⟨a * (3 : ZMod p)⁻¹, ?_⟩
      rcases h3 with ⟨k, rfl⟩
      have hdiv : (3 * k) / 3 = k := by omega
      rw [hdiv]
      rw [mul_pow, ha2]
      push_cast
      have hcancel : (3 : ZMod p) * (3 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h3ne
      calc -(3 : ZMod p) * ((3 : ZMod p) * (k : ZMod p)) * ((3 : ZMod p)⁻¹) ^ 2
          = -(k : ZMod p) * ((3 : ZMod p) * (3 : ZMod p)⁻¹) * ((3 : ZMod p) * (3 : ZMod p)⁻¹) := by ring
        _ = -(k : ZMod p) := by rw [hcancel]; ring
    · exact ⟨a, ha2⟩

private lemma split_union_card_ge (d : ℤ) (Z : ℕ) :
    (((Nat.primesBelow Z).filter (fun p : ℕ => 3 < p ∧ p % 3 = 2 ∧ ¬ ((p : ℤ) ∣ d))).card) ≤
      (splitPrimes d Z).card + (splitPrimes (reflect d) Z).card := by
  have hsub :
      (Nat.primesBelow Z).filter (fun p : ℕ => 3 < p ∧ p % 3 = 2 ∧ ¬ ((p : ℤ) ∣ d)) ⊆
        splitPrimes d Z ∪ splitPrimes (reflect d) Z := by
    intro p hp
    obtain ⟨hp_below, hp3, hmod, hndvd⟩ := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp_below).2
    have hndvd_ref : ¬ ((p : ℤ) ∣ reflect d) := by
      unfold reflect
      split_ifs with h3
      · rcases h3 with ⟨k, hk⟩
        intro hdiv
        apply hndvd
        have hdivk : (p : ℤ) ∣ k := by
          have : (3 * k) / 3 = k := by omega
          rw [hk, this, dvd_neg] at hdiv
          exact hdiv
        rw [hk]
        exact dvd_mul_of_dvd_right hdivk 3
      · intro hdiv
        have hnat : p ∣ (-3 * d).natAbs := by
          have := Int.natAbs_dvd_natAbs.mpr hdiv
          simpa using this
        have habs : (-3 * d).natAbs = 3 * d.natAbs := by
          rw [Int.natAbs_mul]; rfl
        rw [habs] at hnat
        rcases hp_prime.dvd_mul.mp hnat with h3d | hdd
        · have hle : p ≤ 3 := Nat.le_of_dvd (by decide) h3d
          omega
        · apply hndvd
          exact (Int.ofNat_dvd.mpr hdd).trans Int.natAbs_dvd_self
    rcases dichotomy_zmod hp_prime hp3 hmod hndvd with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_below, hp3, hndvd, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_below, hp3, hndvd_ref, h2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma card_primes_dvd_le (d : ℤ) (hd : d ≠ 0) (Z : ℕ) :
    ((((Nat.primesBelow Z).filter (fun p : ℕ => (p : ℤ) ∣ d)).card : ℝ)) ≤
      Real.log (d.natAbs : ℝ) / Real.log 2 := by
  set T : Finset ℕ := (Nat.primesBelow Z).filter (fun p : ℕ => (p : ℤ) ∣ d)
  have hsub : T ⊆ d.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hp_below, hdvd⟩ := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp_below).2
    have hnat : p ∣ d.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hnat, Int.natAbs_ne_zero.mpr hd⟩
  have hpow : 2 ^ T.card ≤ d.natAbs := by
    have h2le : 2 ^ T.card ≤ ∏ p ∈ T, p := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod' fun p hp => ?_
      exact (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2.two_le
    have hdvd_prod : (∏ p ∈ T, p) ∣ d.natAbs :=
      (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd d.natAbs)
    exact h2le.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdvd_prod)
  have hpowR : (2 : ℝ) ^ T.card ≤ (d.natAbs : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (le_div_iff₀ hlog2).mpr hlog

private lemma splitPrimes_mono (d : ℤ) {Z₁ Z₂ : ℕ} (hZ : Z₁ ≤ Z₂) :
    (splitPrimes d Z₁).card ≤ (splitPrimes d Z₂).card := by
  refine Finset.card_le_card ?_
  intro p hp
  obtain ⟨hp_below, hrest⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlt, hpr⟩ := Nat.mem_primesBelow.mp hp_below
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le hlt hZ, hpr⟩, hrest⟩

private lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma log_3d_pow_le {x : ℝ} (hx : 1 ≤ x) :
    (Real.log (3 * x) + 1) ^ 2 * Real.log x ≤
      (2000 * (3 : ℝ) ^ (1 / 1800 : ℝ)) ^ 3 * x ^ (1 / 600 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h3x_pos : 0 < 3 * x := by positivity
  have h3x_ge1 : 1 ≤ 3 * x := by linarith
  have h1 : Real.log (3 * x) ≤ 1800 * (3 * x) ^ (1 / 1800 : ℝ) := by
    have := log_le_rpow_div h3x_pos (by norm_num : (0 : ℝ) < 1 / 1800)
    linarith [show (3 * x) ^ (1 / 1800 : ℝ) / (1 / 1800 : ℝ) =
      1800 * (3 * x) ^ (1 / 1800 : ℝ) by ring]
  have h1_le : (1 : ℝ) ≤ (3 * x) ^ (1 / 1800 : ℝ) := Real.one_le_rpow h3x_ge1 (by norm_num)
  have h2 : Real.log (3 * x) + 1 ≤ 2000 * (3 : ℝ) ^ (1 / 1800 : ℝ) * x ^ (1 / 1800 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1 h1_le
    linarith
  have h3 : Real.log x ≤ 2000 * (3 : ℝ) ^ (1 / 1800 : ℝ) * x ^ (1 / 1800 : ℝ) := by
    have hle : Real.log x ≤ Real.log (3 * x) := Real.log_le_log hx_pos (by linarith)
    linarith
  have hlog3_nn : 0 ≤ Real.log (3 * x) + 1 := by
    have := Real.log_nonneg h3x_ge1; linarith
  have hsq : (Real.log (3 * x) + 1) ^ 2 ≤
      (2000 * (3 : ℝ) ^ (1 / 1800 : ℝ) * x ^ (1 / 1800 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog3_nn h2 2
  have hmul := mul_le_mul hsq h3 hlogx_nn (by positivity)
  have hexp : (x ^ (1 / 1800 : ℝ)) ^ (2 : ℕ) * x ^ (1 / 1800 : ℝ) = x ^ (1 / 600 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
    norm_num
  calc (Real.log (3 * x) + 1) ^ 2 * Real.log x
      ≤ (2000 * (3 : ℝ) ^ (1 / 1800 : ℝ) * x ^ (1 / 1800 : ℝ)) ^ 2 *
          (2000 * (3 : ℝ) ^ (1 / 1800 : ℝ) * x ^ (1 / 1800 : ℝ)) := hmul
    _ = (2000 * (3 : ℝ) ^ (1 / 1800 : ℝ)) ^ 3 *
          ((x ^ (1 / 1800 : ℝ)) ^ (2 : ℕ) * x ^ (1 / 1800 : ℝ)) := by ring
    _ = (2000 * (3 : ℝ) ^ (1 / 1800 : ℝ)) ^ 3 * x ^ (1 / 600 : ℝ) := by rw [hexp]

private lemma exists_small_d_bound (D₀ : ℕ) :
    ∃ C_small : ℝ, ∀ d : ℤ, d.natAbs ≤ D₀ → (quadCl3 d : ℝ) ≤ C_small := by
  refine ⟨(((Finset.Icc (-(D₀ : ℤ)) (D₀ : ℤ)).sup quadCl3 : ℕ) : ℝ), fun d hd => ?_⟩
  have hmem : d ∈ Finset.Icc (-(D₀ : ℤ)) (D₀ : ℤ) := by
    rw [Finset.mem_Icc]
    omega
  exact_mod_cast Finset.le_sup (f := quadCl3) hmem

/-- H1: Chebyshev lower bound for primes p > 3 with p == 2 (mod 3). -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * (X : ℝ) / Real.log (X : ℝ) ≤
      (((Nat.primesBelow X).filter (fun p => 3 < p ∧ p % 3 = 2)).card : ℝ)

/-- H2: Ellenberg-Venkatesh coset + Minkowski class-number bound for imaginary quadratic fields. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ d : ℤ, Squarefree d → d < 0 →
    ((if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
        letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
        Nat.card {x : ClassGroup (NumberField.RingOfIntegers
          (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1}
      else 1 : ℕ) : ℝ) *
    ((max 1 (((Nat.primesBelow (Nat.floor (((d.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ)))).filter
      (fun p : ℕ => 3 < p ∧ ¬ ((p : ℤ) ∣ d) ∧ ∃ a : ZMod p, a ^ 2 = (d : ZMod p))).card) : ℕ) : ℝ) ≤
    C * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d.natAbs : ℝ) + 1)

/-- H3: Ellenberg-Venkatesh coset + regulator-class-number bound for real quadratic fields. -/
def H3 : Prop :=
  ∃ C : ℝ, ∀ d : ℤ, Squarefree d → 1 < d →
    ((if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
        letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
        Nat.card {x : ClassGroup (NumberField.RingOfIntegers
          (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1}
      else 1 : ℕ) : ℝ) *
    ((max 1 (((Nat.primesBelow (Nat.floor (((d.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)))).filter
      (fun p : ℕ => 3 < p ∧ ¬ ((p : ℤ) ∣ d) ∧ ∃ a : ZMod p, a ^ 2 = (d : ZMod p))).card) : ℕ) : ℝ) ≤
    C * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d.natAbs : ℝ) + 1) ^ 2

/-- H4: Scholz reflection theorem (1932) for 3-torsion of quadratic class groups. -/
def H4 : Prop :=
  let q : ℤ → ℕ := fun m =>
    if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) then
      letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := ⟨h⟩
      Nat.card {x : ClassGroup (NumberField.RingOfIntegers
        (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) // x ^ 3 = 1}
    else 1
  ∀ d : ℤ, Squarefree d → q d ≤ 3 * q (if (3 : ℤ) ∣ d then -(d / 3) else -3 * d)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1.H4 := by
  rintro ⟨c, hc, X₀, hX₀⟩ ⟨C₂, hC₂⟩ ⟨C₃, hC₃⟩ hScholz
  obtain ⟨C₀, hC₀_pos, hC₂_le, hC₃_le⟩ :
      ∃ C₀ : ℝ, 0 < C₀ ∧ C₂ ≤ C₀ ∧ C₃ ≤ C₀ :=
    ⟨max (max C₂ C₃) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  -- Unified bound for any squarefree m with m != 1:
  have hEV_any : ∀ m : ℤ, Squarefree m → m ≠ 1 →
      (quadCl3 m : ℝ) * ((max 1 (splitPrimes m (Nat.floor (((m.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)))).card : ℕ) : ℝ) ≤
        C₀ * (m.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m.natAbs : ℝ) + 1) ^ 2 := by
    intro m hm hm1
    have hm_ne : m ≠ 0 := hm.ne_zero
    have hm_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm_ne
    have hm_ge1 : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm_ne
    have hlog_nn : 0 ≤ Real.log (m.natAbs : ℝ) := Real.log_nonneg hm_ge1
    rcases lt_or_gt_of_ne hm_ne with hneg | hpos
    · have h8le4 : Nat.floor (((m.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)) ≤
          Nat.floor (((m.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ)) := by
        refine Nat.floor_mono ?_
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hmono := splitPrimes_mono m h8le4
      have hmax_le :
          ((max 1 (splitPrimes m (Nat.floor (((m.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)))).card : ℕ) : ℝ) ≤
          ((max 1 (splitPrimes m (Nat.floor (((m.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ)))).card : ℕ) : ℝ) := by
        exact_mod_cast max_le_max_left 1 hmono
      have h2 := hC₂ m hm hneg
      have h2' : (quadCl3 m : ℝ) *
          ((max 1 (splitPrimes m (Nat.floor (((m.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ)))).card : ℕ) : ℝ) ≤
          C₂ * (m.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m.natAbs : ℝ) + 1) := h2
      have h1_le_sq : Real.log (m.natAbs : ℝ) + 1 ≤ (Real.log (m.natAbs : ℝ) + 1) ^ 2 := by
        nlinarith
      calc (quadCl3 m : ℝ) *
            ((max 1 (splitPrimes m (Nat.floor (((m.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)))).card : ℕ) : ℝ)
          ≤ (quadCl3 m : ℝ) *
            ((max 1 (splitPrimes m (Nat.floor (((m.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ)))).card : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg _)
        _ ≤ C₂ * (m.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m.natAbs : ℝ) + 1) := h2'
        _ ≤ C₀ * (m.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m.natAbs : ℝ) + 1) := by
            have : 0 ≤ (m.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m.natAbs : ℝ) + 1) := by positivity
            nlinarith
        _ ≤ C₀ * (m.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m.natAbs : ℝ) + 1) ^ 2 := by
            have : 0 ≤ C₀ * (m.natAbs : ℝ) ^ (1 / 2 : ℝ) := by positivity
            nlinarith
    · have hm_gt1 : 1 < m := by omega
      have h3 := hC₃ m hm hm_gt1
      have h3' : (quadCl3 m : ℝ) *
          ((max 1 (splitPrimes m (Nat.floor (((m.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)))).card : ℕ) : ℝ) ≤
          C₃ * (m.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m.natAbs : ℝ) + 1) ^ 2 := h3
      have : 0 ≤ (m.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m.natAbs : ℝ) + 1) ^ 2 := by positivity
      nlinarith
  -- Choose large cutoff D0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K_div, hK_div_pos, hK_div_eq⟩ :
      ∃ K_div : ℝ, 0 < K_div ∧ K_div = (24 : ℝ) ^ (1 / 6 : ℝ) * 2304 / (c * Real.log 2) :=
    ⟨(24 : ℝ) ^ (1 / 6 : ℝ) * 2304 / (c * Real.log 2), by positivity, rfl⟩
  obtain ⟨D₀, hD0_100, hD0_X, hD0_K⟩ :
      ∃ D₀ : ℕ, 100 ≤ D₀ ∧ 24 * (max X₀ 16 + 1) ^ 6 ≤ D₀ ∧ Nat.ceil (K_div ^ (12 : ℕ)) + 1 ≤ D₀ :=
    ⟨max (max 100 (24 * (max X₀ 16 + 1) ^ 6)) (Nat.ceil (K_div ^ (12 : ℕ)) + 1),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_max_right _ _⟩
  obtain ⟨c_S, hc_S_pos, hc_S_eq⟩ :
      ∃ c_S : ℝ, 0 < c_S ∧ c_S = c / (8 * (24 : ℝ) ^ (1 / 6 : ℝ)) :=
    ⟨c / (8 * (24 : ℝ) ^ (1 / 6 : ℝ)), by positivity, rfl⟩
  obtain ⟨C_large, hC_large_pos, hC_large_eq⟩ :
      ∃ C_large : ℝ, 0 < C_large ∧
        C_large = 3 * C₀ * (3 : ℝ) ^ (1 / 2 : ℝ) * (2000 * (3 : ℝ) ^ (1 / 1800 : ℝ)) ^ 3 / c_S :=
    ⟨3 * C₀ * (3 : ℝ) ^ (1 / 2 : ℝ) * (2000 * (3 : ℝ) ^ (1 / 1800 : ℝ)) ^ 3 / c_S,
      by positivity, rfl⟩
  obtain ⟨C_small, hC_small⟩ := exists_small_d_bound D₀
  refine ⟨max C_large C_small, fun d hd => ?_⟩
  change (quadCl3 d : ℝ) ≤ max C_large C_small * (d.natAbs : ℝ) ^ (67 / 200 : ℝ)
  have hd_ne : d ≠ 0 := hd.ne_zero
  have hd_pos_nat : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd_ne
  have hd_pos : (0 : ℝ) < (d.natAbs : ℝ) := by exact_mod_cast hd_pos_nat
  have hd_ge1 : (1 : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast hd_pos_nat
  by_cases hsmall : d.natAbs ≤ D₀
  · have hsupR : (quadCl3 d : ℝ) ≤ C_small := hC_small d hsmall
    have hpow1 : (1 : ℝ) ≤ (d.natAbs : ℝ) ^ (67 / 200 : ℝ) :=
      Real.one_le_rpow hd_ge1 (by norm_num)
    have hCsm_le : C_small ≤ max C_large C_small := le_max_right _ _
    have hCmax_nn : 0 ≤ max C_large C_small := le_trans hC_large_pos.le (le_max_left _ _)
    calc (quadCl3 d : ℝ)
        ≤ C_small := hsupR
      _ ≤ max C_large C_small := hCsm_le
      _ = max C_large C_small * 1 := (mul_one _).symm
      _ ≤ max C_large C_small * (d.natAbs : ℝ) ^ (67 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow1 hCmax_nn
  · have hd_ge_D0 : D₀ ≤ d.natAbs := le_of_not_ge hsmall
    have hd_ge_100 : 100 ≤ d.natAbs := le_trans hD0_100 hd_ge_D0
    have hd_ge_X : 24 * (max X₀ 16 + 1) ^ 6 ≤ d.natAbs := le_trans hD0_X hd_ge_D0
    have hd_ge_K : Nat.ceil (K_div ^ (12 : ℕ)) + 1 ≤ d.natAbs := le_trans hD0_K hd_ge_D0
    set d' : ℤ := reflect d
    have hd'_sq : Squarefree d' := reflect_squarefree hd
    have hbounds := reflect_natAbs_bounds d
    have hd_ne1 : d ≠ 1 := by omega
    have hd'_ne1 : d' ≠ 1 := by
      intro h1
      have habs : d'.natAbs = 1 := by rw [h1]; rfl
      omega
    set Z : ℕ := Nat.floor (((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ))
    have hZ_ge_max : max X₀ 16 + 1 ≤ Z := by
      refine Nat.le_floor ?_
      have hcast : (24 : ℝ) * ((max X₀ 16 + 1 : ℕ) : ℝ) ^ (6 : ℕ) ≤ (d.natAbs : ℝ) := by
        exact_mod_cast hd_ge_X
      have hdiv : ((max X₀ 16 + 1 : ℕ) : ℝ) ^ (6 : ℕ) ≤ (d.natAbs : ℝ) / 24 := by linarith
      have hr := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
      exact hr
    have hZ_ge_X0 : X₀ ≤ Z := le_trans (le_max_left X₀ 16) (by omega)
    have hZ_ge_16 : 16 ≤ Z := le_trans (le_max_right X₀ 16) (by omega)
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
    have hZ_half : (1 / 2 : ℝ) * ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) ≤ (Z : ℝ) := by
      have hfl : ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) - 1 ≤ (Z : ℝ) := by
        have := Nat.lt_floor_add_one (((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ))
        linarith
      have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (by omega : 2 ≤ Z)
      linarith
    have hZ_le_d : (Z : ℝ) ≤ (d.natAbs : ℝ) := by
      have h1 : (Z : ℝ) ≤ ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) := Nat.floor_le (by positivity)
      have h2 : ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) ≤ (d.natAbs : ℝ) ^ (1 : ℝ) := by
        have hle1 : (d.natAbs : ℝ) / 24 ≤ (d.natAbs : ℝ) := by linarith
        have h3 : ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) ≤ (d.natAbs : ℝ) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle1 (by norm_num)
        have h4 : (d.natAbs : ℝ) ^ (1 / 6 : ℝ) ≤ (d.natAbs : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
        exact h3.trans h4
      rw [Real.rpow_one] at h2
      exact h1.trans h2
    have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
    have hlogZ_le : Real.log (Z : ℝ) ≤ Real.log (d.natAbs : ℝ) :=
      Real.log_le_log hZ_pos hZ_le_d
    have hlogd_pos : 0 < Real.log (d.natAbs : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < d.natAbs))
    -- Lower bound on splitPrimes d Z + splitPrimes d' Z
    have hH1_Z := hX₀ Z hZ_ge_X0
    have hset_diff :
        (((Nat.primesBelow Z).filter (fun p : ℕ => 3 < p ∧ p % 3 = 2)).card : ℝ) -
        (((Nat.primesBelow Z).filter (fun p : ℕ => (p : ℤ) ∣ d)).card : ℝ) ≤
        (((Nat.primesBelow Z).filter (fun p : ℕ => 3 < p ∧ p % 3 = 2 ∧ ¬ ((p : ℤ) ∣ d))).card : ℝ) := by
      have hsub :
          (Nat.primesBelow Z).filter (fun p : ℕ => 3 < p ∧ p % 3 = 2) ⊆
            (Nat.primesBelow Z).filter (fun p : ℕ => 3 < p ∧ p % 3 = 2 ∧ ¬ ((p : ℤ) ∣ d)) ∪
            (Nat.primesBelow Z).filter (fun p : ℕ => (p : ℤ) ∣ d) := by
        intro p hp
        obtain ⟨hpb, hp3, hmod⟩ := Finset.mem_filter.mp hp
        by_cases hdvd : (p : ℤ) ∣ d
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpb, hdvd⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpb, hp3, hmod, hdvd⟩)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcardR :
          (((Nat.primesBelow Z).filter (fun p : ℕ => 3 < p ∧ p % 3 = 2)).card : ℝ) ≤
          (((Nat.primesBelow Z).filter (fun p : ℕ => 3 < p ∧ p % 3 = 2 ∧ ¬ ((p : ℤ) ∣ d))).card : ℝ) +
          (((Nat.primesBelow Z).filter (fun p : ℕ => (p : ℤ) ∣ d)).card : ℝ) := by
        exact_mod_cast hcard
      linarith
    have hdvd_card := card_primes_dvd_le d hd_ne Z
    have hunion_card :
        (((Nat.primesBelow Z).filter (fun p : ℕ => 3 < p ∧ p % 3 = 2 ∧ ¬ ((p : ℤ) ∣ d))).card : ℝ) ≤
          ((splitPrimes d Z).card : ℝ) + ((splitPrimes d' Z).card : ℝ) := by
      exact_mod_cast split_union_card_ge d Z
    have hmain_term :
        (c / 2) * ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) ≤
          c * (Z : ℝ) / Real.log (Z : ℝ) := by
      have h1 : (c / 2) * ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) ≤ c * (Z : ℝ) := by
        nlinarith [hZ_half]
      have h2 : c * (Z : ℝ) / Real.log (d.natAbs : ℝ) ≤ c * (Z : ℝ) / Real.log (Z : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogZ_pos hlogZ_le
      have h3 : (c / 2) * ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) ≤
          c * (Z : ℝ) / Real.log (d.natAbs : ℝ) :=
        div_le_div_of_nonneg_right h1 hlogd_pos.le
      exact h3.trans h2
    have hdvd_small :
        Real.log (d.natAbs : ℝ) / Real.log 2 ≤
          (c / 4) * ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) := by
      have hlog_sq : Real.log (d.natAbs : ℝ) ^ 2 ≤ 576 * (d.natAbs : ℝ) ^ (1 / 12 : ℝ) := by
        have h1 := log_le_rpow_div hd_pos (by norm_num : (0 : ℝ) < 1 / 24)
        have h2 : Real.log (d.natAbs : ℝ) ≤ 24 * (d.natAbs : ℝ) ^ (1 / 24 : ℝ) := by
          linarith [show (d.natAbs : ℝ) ^ (1 / 24 : ℝ) / (1 / 24 : ℝ) =
            24 * (d.natAbs : ℝ) ^ (1 / 24 : ℝ) by ring]
        have h3 : Real.log (d.natAbs : ℝ) ^ 2 ≤ (24 * (d.natAbs : ℝ) ^ (1 / 24 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlogd_pos.le h2 2
        have h4 : ((d.natAbs : ℝ) ^ (1 / 24 : ℝ)) ^ (2 : ℕ) = (d.natAbs : ℝ) ^ (1 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
          norm_num
        calc Real.log (d.natAbs : ℝ) ^ 2
            ≤ (24 * (d.natAbs : ℝ) ^ (1 / 24 : ℝ)) ^ 2 := h3
          _ = 576 * ((d.natAbs : ℝ) ^ (1 / 24 : ℝ)) ^ (2 : ℕ) := by ring
          _ = 576 * (d.natAbs : ℝ) ^ (1 / 12 : ℝ) := by rw [h4]
      have hK_le : K_div ≤ (d.natAbs : ℝ) ^ (1 / 12 : ℝ) := by
        have h1 : K_div ^ (12 : ℕ) ≤ (d.natAbs : ℝ) := by
          have hceil : K_div ^ (12 : ℕ) ≤ (Nat.ceil (K_div ^ (12 : ℕ)) : ℝ) := Nat.le_ceil _
          have hnat : (Nat.ceil (K_div ^ (12 : ℕ)) : ℝ) ≤ (d.natAbs : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil (K_div ^ (12 : ℕ)) ≤ d.natAbs)
          exact hceil.trans hnat
        have hr := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 12)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK_div_pos.le,
          show ((12 : ℕ) : ℝ) * (1 / 12 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
        exact hr
      have hsplit16 : ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) =
          (d.natAbs : ℝ) ^ (1 / 12 : ℝ) * (d.natAbs : ℝ) ^ (1 / 12 : ℝ) / (24 : ℝ) ^ (1 / 6 : ℝ) := by
        rw [Real.div_rpow hd_pos.le (by norm_num), ← Real.rpow_add hd_pos]
        norm_num
      rw [div_le_div_iff₀ hlog2_pos hlogd_pos]
      rw [hsplit16]
      have h24pos : (0 : ℝ) < (24 : ℝ) ^ (1 / 6 : ℝ) := by positivity
      have hK_eq : K_div * (c * Real.log 2) = 2304 * (24 : ℝ) ^ (1 / 6 : ℝ) := by
        rw [hK_div_eq]
        field_simp [hc.ne', hlog2_pos.ne']
      have hmulK : 2304 * (24 : ℝ) ^ (1 / 6 : ℝ) ≤
          (c * Real.log 2) * (d.natAbs : ℝ) ^ (1 / 12 : ℝ) := by
        rw [← hK_eq, mul_comm K_div (c * Real.log 2)]
        exact mul_le_mul_of_nonneg_left hK_le (mul_pos hc hlog2_pos).le
      have hmul_all : 2304 * (24 : ℝ) ^ (1 / 6 : ℝ) * (d.natAbs : ℝ) ^ (1 / 12 : ℝ) ≤
          (c * Real.log 2) * ((d.natAbs : ℝ) ^ (1 / 12 : ℝ) * (d.natAbs : ℝ) ^ (1 / 12 : ℝ)) := by
        have hnn : 0 ≤ (d.natAbs : ℝ) ^ (1 / 12 : ℝ) := by positivity
        exact (mul_le_mul_of_nonneg_right hmulK hnn).trans_eq (by ring)
      have hdiv24 : 576 * (d.natAbs : ℝ) ^ (1 / 12 : ℝ) ≤
          (c / 4) * ((d.natAbs : ℝ) ^ (1 / 12 : ℝ) * (d.natAbs : ℝ) ^ (1 / 12 : ℝ) /
            (24 : ℝ) ^ (1 / 6 : ℝ)) * Real.log 2 := by
        have hstep : 576 * (d.natAbs : ℝ) ^ (1 / 12 : ℝ) * (4 * (24 : ℝ) ^ (1 / 6 : ℝ)) ≤
            (c * Real.log 2) * ((d.natAbs : ℝ) ^ (1 / 12 : ℝ) * (d.natAbs : ℝ) ^ (1 / 12 : ℝ)) := by
          exact (le_of_eq (by ring)).trans hmul_all
        have h424 : (0 : ℝ) < 4 * (24 : ℝ) ^ (1 / 6 : ℝ) := by positivity
        have hrew : (c / 4) * ((d.natAbs : ℝ) ^ (1 / 12 : ℝ) * (d.natAbs : ℝ) ^ (1 / 12 : ℝ) /
              (24 : ℝ) ^ (1 / 6 : ℝ)) * Real.log 2 =
            (c * Real.log 2) * ((d.natAbs : ℝ) ^ (1 / 12 : ℝ) * (d.natAbs : ℝ) ^ (1 / 12 : ℝ)) /
              (4 * (24 : ℝ) ^ (1 / 6 : ℝ)) := by
          field_simp [h24pos.ne']
        rw [hrew, le_div_iff₀ h424]
        exact hstep
      calc Real.log (d.natAbs : ℝ) * Real.log (d.natAbs : ℝ)
          = Real.log (d.natAbs : ℝ) ^ 2 := (sq _).symm
        _ ≤ 576 * (d.natAbs : ℝ) ^ (1 / 12 : ℝ) := hlog_sq
        _ ≤ (c / 4) * ((d.natAbs : ℝ) ^ (1 / 12 : ℝ) * (d.natAbs : ℝ) ^ (1 / 12 : ℝ) /
              (24 : ℝ) ^ (1 / 6 : ℝ)) * Real.log 2 := hdiv24
    have hsum_S :
        2 * (c_S * (d.natAbs : ℝ) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ)) ≤
          ((splitPrimes d Z).card : ℝ) + ((splitPrimes d' Z).card : ℝ) := by
      have hrew : 2 * (c_S * (d.natAbs : ℝ) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ)) =
          (c / 4) * ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) := by
        rw [hc_S_eq]
        rw [Real.div_rpow hd_pos.le (by norm_num)]
        have h24ne : (24 : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := by positivity
        field_simp [h24ne, hlogd_pos.ne']
        ring
      have hdiff_c :
          (c / 2) * ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) -
          (c / 4) * ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) =
          (c / 4) * ((d.natAbs : ℝ) / 24) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) := by ring
      rw [hrew]
      linarith only [hH1_Z, hset_diff, hdvd_card, hunion_card, hmain_term, hdvd_small, hdiff_c]
    have hlog_3d_pow :
        (Real.log (3 * (d.natAbs : ℝ)) + 1) ^ 2 * Real.log (d.natAbs : ℝ) ≤
          (2000 * (3 : ℝ) ^ (1 / 1800 : ℝ)) ^ 3 * (d.natAbs : ℝ) ^ (1 / 600 : ℝ) :=
      log_3d_pow_le hd_ge1
    -- Helper: from (quadCl3 m) * S_m <= C0 * |m|^(1/2) * (log |m| + 1)^2 and |m| <= 3|d| and S_m >= c_S |d|^(1/6)/log|d|
    have hclose : ∀ m : ℤ, Squarefree m → m ≠ 1 →
        (m.natAbs : ℝ) ≤ 3 * (d.natAbs : ℝ) →
        (d.natAbs : ℝ) / 24 ≤ (m.natAbs : ℝ) / 8 →
        c_S * (d.natAbs : ℝ) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) ≤ ((splitPrimes m Z).card : ℝ) →
        (quadCl3 m : ℝ) ≤ (C_large / 3) * (d.natAbs : ℝ) ^ (67 / 200 : ℝ) := by
      intro m hm hm1 hm_ub hm_lb hSm
      have hZ_le_m : Z ≤ Nat.floor (((m.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)) :=
        Nat.floor_mono (Real.rpow_le_rpow (by positivity) hm_lb (by norm_num))
      have hcard_le :
          ((splitPrimes m Z).card : ℝ) ≤
          ((max 1 (splitPrimes m (Nat.floor (((m.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)))).card : ℕ) : ℝ) := by
        exact_mod_cast le_trans (splitPrimes_mono m hZ_le_m) (le_max_right 1 _)
      have hS_lb : c_S * (d.natAbs : ℝ) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) ≤
          ((max 1 (splitPrimes m (Nat.floor (((m.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)))).card : ℕ) : ℝ) :=
        hSm.trans hcard_le
      have hEV_m := hEV_any m hm hm1
      have hm_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm.ne_zero
      have hm_ge1 : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm.ne_zero
      have hpow_m : (m.natAbs : ℝ) ^ (1 / 2 : ℝ) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) hd_pos.le]
        exact Real.rpow_le_rpow hm_pos.le hm_ub (by norm_num)
      have hlog_m : (Real.log (m.natAbs : ℝ) + 1) ^ 2 ≤ (Real.log (3 * (d.natAbs : ℝ)) + 1) ^ 2 := by
        have h1 : Real.log (m.natAbs : ℝ) ≤ Real.log (3 * (d.natAbs : ℝ)) :=
          Real.log_le_log hm_pos hm_ub
        have hnn : 0 ≤ Real.log (m.natAbs : ℝ) + 1 := by
          have := Real.log_nonneg hm_ge1; linarith
        exact pow_le_pow_left₀ hnn (by linarith) 2
      have hRHS_ub :
          C₀ * (m.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m.natAbs : ℝ) + 1) ^ 2 ≤
            C₀ * (3 : ℝ) ^ (1 / 2 : ℝ) * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) *
              (Real.log (3 * (d.natAbs : ℝ)) + 1) ^ 2 := by
        have h1 := mul_le_mul hpow_m hlog_m (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 hC₀_pos.le
        linarith
      have hS_pos : 0 < c_S * (d.natAbs : ℝ) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) := by positivity
      have hprod_le :
          (quadCl3 m : ℝ) * (c_S * (d.natAbs : ℝ) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ)) ≤
            C₀ * (3 : ℝ) ^ (1 / 2 : ℝ) * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) *
              (Real.log (3 * (d.natAbs : ℝ)) + 1) ^ 2 := by
        calc (quadCl3 m : ℝ) * (c_S * (d.natAbs : ℝ) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ))
            ≤ (quadCl3 m : ℝ) *
              ((max 1 (splitPrimes m (Nat.floor (((m.natAbs : ℝ) / 8) ^ (1 / 6 : ℝ)))).card : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hS_lb (Nat.cast_nonneg _)
          _ ≤ C₀ * (m.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (m.natAbs : ℝ) + 1) ^ 2 := hEV_m
          _ ≤ C₀ * (3 : ℝ) ^ (1 / 2 : ℝ) * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) *
                (Real.log (3 * (d.natAbs : ℝ)) + 1) ^ 2 := hRHS_ub
      have hq_div := (le_div_iff₀ hS_pos).mpr hprod_le
      have hexp_main :
          (d.natAbs : ℝ) ^ (1 / 2 : ℝ) / (d.natAbs : ℝ) ^ (1 / 6 : ℝ) * (d.natAbs : ℝ) ^ (1 / 600 : ℝ) =
            (d.natAbs : ℝ) ^ (67 / 200 : ℝ) := by
        rw [← Real.rpow_sub hd_pos, ← Real.rpow_add hd_pos]
        norm_num
      have hrew_div :
          C₀ * (3 : ℝ) ^ (1 / 2 : ℝ) * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) *
            (Real.log (3 * (d.natAbs : ℝ)) + 1) ^ 2 /
            (c_S * (d.natAbs : ℝ) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ)) =
          (C₀ * (3 : ℝ) ^ (1 / 2 : ℝ) / c_S) *
            ((d.natAbs : ℝ) ^ (1 / 2 : ℝ) / (d.natAbs : ℝ) ^ (1 / 6 : ℝ)) *
            ((Real.log (3 * (d.natAbs : ℝ)) + 1) ^ 2 * Real.log (d.natAbs : ℝ)) := by
        have hd16ne : (d.natAbs : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := by positivity
        field_simp [hc_S_pos.ne', hd16ne, hlogd_pos.ne']
      rw [hrew_div] at hq_div
      calc (quadCl3 m : ℝ)
          ≤ (C₀ * (3 : ℝ) ^ (1 / 2 : ℝ) / c_S) *
              ((d.natAbs : ℝ) ^ (1 / 2 : ℝ) / (d.natAbs : ℝ) ^ (1 / 6 : ℝ)) *
              ((Real.log (3 * (d.natAbs : ℝ)) + 1) ^ 2 * Real.log (d.natAbs : ℝ)) := hq_div
        _ ≤ (C₀ * (3 : ℝ) ^ (1 / 2 : ℝ) / c_S) *
              ((d.natAbs : ℝ) ^ (1 / 2 : ℝ) / (d.natAbs : ℝ) ^ (1 / 6 : ℝ)) *
              ((2000 * (3 : ℝ) ^ (1 / 1800 : ℝ)) ^ 3 * (d.natAbs : ℝ) ^ (1 / 600 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_3d_pow (by positivity)
        _ = (C_large / 3) *
              ((d.natAbs : ℝ) ^ (1 / 2 : ℝ) / (d.natAbs : ℝ) ^ (1 / 6 : ℝ) *
                (d.natAbs : ℝ) ^ (1 / 600 : ℝ)) := by
              rw [hC_large_eq]; ring
        _ = (C_large / 3) * (d.natAbs : ℝ) ^ (67 / 200 : ℝ) := by rw [hexp_main]
    have hcase :
        c_S * (d.natAbs : ℝ) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) ≤ ((splitPrimes d Z).card : ℝ) ∨
        c_S * (d.natAbs : ℝ) ^ (1 / 6 : ℝ) / Real.log (d.natAbs : ℝ) ≤ ((splitPrimes d' Z).card : ℝ) := by
      by_contra hcon
      rcases not_or.mp hcon with ⟨h1, h2⟩
      linarith only [hsum_S, lt_of_not_ge h1, lt_of_not_ge h2]
    have hClarge_le : C_large ≤ max C_large C_small := le_max_left _ _
    have hpow_nn : 0 ≤ (d.natAbs : ℝ) ^ (67 / 200 : ℝ) := by positivity
    rcases hcase with hSd | hSd'
    · have hbd := hclose d hd hd_ne1 (by linarith only [hd_pos]) (by linarith only [hd_pos]) hSd
      have hle3 : C_large / 3 ≤ C_large := by linarith only [hC_large_pos]
      exact hbd.trans (mul_le_mul_of_nonneg_right (hle3.trans hClarge_le) hpow_nn)
    · have hd'_ub : (d'.natAbs : ℝ) ≤ 3 * (d.natAbs : ℝ) := by exact_mod_cast hbounds.2
      have hd'_lb : (d.natAbs : ℝ) / 24 ≤ (d'.natAbs : ℝ) / 8 := by
        have h1 : (d.natAbs : ℝ) ≤ 3 * (d'.natAbs : ℝ) := by exact_mod_cast hbounds.1
        linarith only [h1]
      have hbd := hclose d' hd'_sq hd'_ne1 hd'_ub hd'_lb hSd'
      have hsch : (quadCl3 d : ℝ) ≤ 3 * (quadCl3 d' : ℝ) := by
        exact_mod_cast hScholz d hd
      have h3bd : 3 * (quadCl3 d' : ℝ) ≤ C_large * (d.natAbs : ℝ) ^ (67 / 200 : ℝ) := by
        calc 3 * (quadCl3 d' : ℝ)
            ≤ 3 * ((C_large / 3) * (d.natAbs : ℝ) ^ (67 / 200 : ℝ)) :=
              mul_le_mul_of_nonneg_left hbd (by norm_num)
          _ = C_large * (d.natAbs : ℝ) ^ (67 / 200 : ℝ) := by ring
      exact (hsch.trans h3bd).trans (mul_le_mul_of_nonneg_right hClarge_le hpow_nn)

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1
