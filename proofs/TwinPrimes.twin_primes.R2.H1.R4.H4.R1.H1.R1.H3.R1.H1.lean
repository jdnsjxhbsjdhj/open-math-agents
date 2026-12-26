import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H3_R1
import Mathlib

section
open Filter Finset Real
open scoped Classical Topology Interval BigOperators

namespace RoughInput
def ProductData : Prop :=
  ∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n
structure Facts : Prop where
  products : ProductData
private theorem same_primes : ∀ (n : ℕ), (Ioc 0 n).filter Nat.Prime = (range (n+1)).filter Nat.Prime := @TailPrimeProduct.same_primes
theorem second (h : ProductData) :
    ∃ B C : ℝ, ∀ n : ℕ, 2 ≤ n →
      |(∑ p ∈ (range (n+1)).filter Nat.Prime, (1:ℝ)/p) - (log (log n)+B)| ≤ C / log n := by
  obtain ⟨B,C,_,hb⟩ := h
  refine ⟨B,C,fun n hn => ?_⟩
  rw [← same_primes n]
  exact (hb n hn).1

theorem product_limit (h : ProductData) :
    Tendsto (fun n : ℕ => (∏ p ∈ (range (n+1)).filter Nat.Prime, (1-(1:ℝ)/p))*log n)
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  obtain ⟨_,C,_,hb⟩ := h
  have hex (n : ℕ) : ∃ v : ℝ, 2 ≤ n → |v| ≤ C/log n ∧
      (∏ p ∈ (range (n+1)).filter Nat.Prime, (1-(1:ℝ)/p)) =
        exp (-eulerMascheroniConstant)*exp v/log n := by
    by_cases hn : 2 ≤ n
    · obtain ⟨v,hv,he⟩ := (hb n hn).2
      rw [same_primes n] at he
      exact ⟨v,fun _ => ⟨hv,he⟩⟩
    · exact ⟨0,fun h' => (hn h').elim⟩
  choose v hv using hex
  have hl : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto v atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hl :
      Tendsto (fun n : ℕ => C/log (n:ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact (hv n hn).1
  have hlim : Tendsto (fun n : ℕ => exp (-eulerMascheroniConstant)*exp (v n))
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
    simpa only [Function.comp_apply, Real.exp_zero, mul_one] using
      (((Real.continuous_exp.tendsto 0).comp hzero).const_mul (exp (-eulerMascheroniConstant)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hm : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [(hv n hn).2,div_mul_cancel₀ _ hm.ne']

end RoughInput
end
/-!
Odd-density limit for a signed single-mark sieve.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
/- TwinH2Shells -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def twinEulerConstant : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
end TwinH2
end
/- TwinH2LinearSieve -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
theorem odd_linear_product_factorization (S : Finset ℕ) (hS : ∀ p ∈ S, 2 < p) :
    (∏ p ∈ S, (1 - 1 / ((p:ℝ)-1))) =
      (∏ p ∈ S, (1 - 1 / (p:ℝ))) * (∏ p ∈ S, (1 - 1 / ((p:ℝ)-1)^2)) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (2:ℝ) < p := by exact_mod_cast hS p hp
  have h₀ : (p:ℝ) ≠ 0 := by linarith
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp [h₀,h₁]
  <;> ring
noncomputable def oddSievePrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
theorem mem_oddSievePrimes {z : ℝ} {p : ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z := by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)), hp⟩
end TwinH2
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]
noncomputable def primeProduct (x : ℕ) : ℝ :=
  (primesUpTo x).prod fun p => 1 - 1 / (p : ℝ)
end AnalyticNumberTheory.Mertens
end
/- TwinH2IwaniecProduct -/
section
open Filter Finset Real
open scoped BigOperators Topology
namespace TwinH2.Iwaniec
open AnalyticNumberTheory.Mertens
noncomputable def oddDensity (z : ℝ) : ℝ :=
  ∏ p ∈ oddSievePrimes z, (1 - 1 / ((p : ℝ) - 1))
section
theorem mertens_product_log_tendsto (hh:RoughInput.Facts) :
    Tendsto (fun n : ℕ => primeProduct n * log (n : ℝ)) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) :=
  RoughInput.product_limit hh.products
end
theorem tendsto_log_floor_half_div_log :
    Tendsto (fun z : ℝ => log (⌊z / 2⌋₊ : ℝ) / log z) atTop (𝓝 1) := by
  have hlower : Tendsto (fun z : ℝ => 1 - log 4 / log z) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop : Tendsto
        (fun z : ℝ => log 4 / log z) atTop (𝓝 0)))
  have hb : ∀ᶠ z : ℝ in atTop,
      1 - log 4 / log z ≤ log (⌊z / 2⌋₊ : ℝ) / log z ∧
        log (⌊z / 2⌋₊ : ℝ) / log z ≤ 1 := by
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with z hz
    have hz0 : 0 < z := by linarith
    have hL : 0 < log z := Real.log_pos (by linarith)
    have hnlo : z / 4 ≤ (⌊z / 2⌋₊ : ℝ) := by
      have hh := Nat.sub_one_lt_floor (z / 2)
      linarith
    have hn0 : 0 < (⌊z / 2⌋₊ : ℝ) :=
      (by positivity : 0 < z / 4).trans_le hnlo
    have hnhi : (⌊z / 2⌋₊ : ℝ) ≤ z :=
      (Nat.floor_le (by positivity : 0 ≤ z / 2)).trans (by linarith)
    have hlo := Real.log_le_log (by positivity : 0 < z / 4) hnlo
    rw [Real.log_div hz0.ne' (by norm_num)] at hlo
    have hhi := Real.log_le_log hn0 hnhi
    constructor
    · apply (le_div_iff₀ hL).mpr
      calc
        _ = log z - log 4 := by field_simp
        _ ≤ _ := hlo
    · exact (div_le_one hL).mpr hhi
  exact hlower.squeeze' tendsto_const_nhds
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
section
theorem mertens_floor_half_log_tendsto (hh:RoughInput.Facts) :
    Tendsto (fun z : ℝ => primeProduct ⌊z / 2⌋₊ * log z) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) := by
  have hhalf : Tendsto (fun z : ℝ => z / 2) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hfloor : Tendsto (fun z : ℝ => ⌊z / 2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hhalf
  have hratio : Tendsto (fun z : ℝ => log z / log (⌊z / 2⌋₊ : ℝ))
      atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using
      tendsto_log_floor_half_div_log.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have h := ((mertens_product_log_tendsto hh).comp hfloor).mul hratio
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [hfloor.eventually_ge_atTop 2] with z hz
  have hlog : log (⌊z / 2⌋₊ : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < ⌊z / 2⌋₊ by omega))).ne'
  dsimp only [Function.comp_def]
  field_simp
end
end TwinH2.Iwaniec
end
/- H1EulerDensity -/
section
open Filter Finset Real AnalyticNumberTheory.Mertens
open scoped BigOperators Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1
private def oddFactor (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ)-1)
def twinPartial (n : ℕ) : ℝ := ∏ p ∈ range (n+1), twinFactor p
private def oddPartial (n : ℕ) : ℝ := ∏ p ∈ (primesUpTo n).erase 2, oddFactor p
private theorem two_lt_of_mem_oddPrimes {n p : ℕ} (hp : p ∈ (primesUpTo n).erase 2) :
    2 < p := by
  obtain ⟨hne, hprime⟩ := mem_erase.mp hp
  exact lt_of_le_of_ne (mem_primesUpTo.mp hprime).1.two_le (Ne.symm hne)
private theorem oddFactor_bounds {p : ℕ} (hp : 2 < p) :
    0 ≤ oddFactor p ∧ oddFactor p ≤ 1 := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  have hp1 : 1 ≤ (p : ℝ)-1 := by linarith
  have hpos : 0 < (p : ℝ)-1 := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hpos).mpr hp1),
    sub_le_self _ (div_nonneg (by norm_num) hpos.le)⟩
theorem twinFactor_bounds (p : ℕ) : 0 ≤ twinFactor p ∧ twinFactor p ≤ 1 := by
  unfold twinFactor
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
    have hpos : 0 < (p : ℝ)-1 := by linarith
    have hden : 1 ≤ ((p : ℝ)-1)^2 := by nlinarith [sq_nonneg ((p : ℝ)-2)]
    exact ⟨sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hpos)).mpr hden),
      sub_le_self _ (div_nonneg (by norm_num) (sq_nonneg _))⟩
  · norm_num
theorem tendsto_twinPartial : Tendsto twinPartial atTop (𝓝 twinEulerConstant) := by
  let F : Finset ℕ → ℝ := fun s => ∏ p ∈ s, twinFactor p
  have hmono : Antitone F := fun _ _ h =>
    prod_le_prod_of_subset_of_le_one h
      (fun p _ => (twinFactor_bounds p).1) (fun p _ _ => (twinFactor_bounds p).2)
  have hbd : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact prod_nonneg fun p _ => (twinFactor_bounds p).1
  have hp : HasProd twinFactor (⨅ s, F s) := tendsto_atTop_ciInf hmono hbd
  have hr : Tendsto (fun n : ℕ => range (n+1)) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (s.sup id)] with n hn
    intro p hps
    exact mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f := id) hps).trans hn))
  change Tendsto twinPartial atTop (𝓝 (∏' p, twinFactor p))
  rw [hp.tprod_eq]
  exact (tendsto_atTop_ciInf hmono hbd).comp hr
theorem twinPartial_eq_prime_product (n : ℕ) :
    twinPartial n = ∏ p ∈ (primesUpTo n).erase 2, (1 - 1 / ((p : ℝ)-1)^2) := by
  have hfilter : (range (n+1)).filter (fun p : ℕ => p.Prime ∧ 2 < p) =
      (primesUpTo n).erase 2 := by
    ext p
    simp only [mem_filter, mem_range, mem_erase, mem_primesUpTo]
    constructor
    · rintro ⟨h₁, hp, h₂⟩
      exact ⟨by omega, hp, by omega⟩
    · rintro ⟨h₂, hp, h₁⟩
      have htwo := hp.two_le
      exact ⟨by omega, hp, by omega⟩
  unfold twinPartial twinFactor
  rw [← hfilter, prod_filter]
private theorem oddPartial_factorization {n : ℕ} (hn : 2 ≤ n) :
    oddPartial n = 2 * primeProduct n * twinPartial n := by
  let S := (primesUpTo n).erase 2
  have hS : ∀ p ∈ S, 2 < p := fun _ hp => two_lt_of_mem_oddPrimes hp
  have hbase : (∏ p ∈ S, (1 - 1 / (p : ℝ))) = 2 * primeProduct n := by
    have h := prod_erase_mul (primesUpTo n) (fun p : ℕ => 1 - 1 / (p : ℝ))
      (mem_primesUpTo.mpr ⟨Nat.prime_two, hn⟩)
    change (∏ p ∈ S, (1 - 1 / (p : ℝ))) * (1 - 1 / (2 : ℝ)) = primeProduct n at h
    linarith
  unfold oddPartial oddFactor
  rw [odd_linear_product_factorization S hS, hbase, twinPartial_eq_prime_product]
theorem tendsto_log_div_log_double :
    Tendsto (fun z : ℝ => log z / log (2*z)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun z : ℝ => log 2 / log z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hzero) (by norm_num)
  change Tendsto (fun z : ℝ => 1 / (1 + log 2 / log z)) atTop (𝓝 (1 / (1+0))) at h
  simp only [add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hlog := log_pos hz
  have hlogs : 0 < log 2 + log z := add_pos (log_pos (by norm_num)) hlog
  rw [log_mul (by norm_num) (by linarith : z ≠ 0)]
  field_simp
  ring
section
theorem mertens_floor_log_tendsto (hh:RoughInput.Facts) :
    Tendsto (fun z : ℝ => primeProduct ⌊z⌋₊ * log z) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) := by
  have hd : Tendsto (fun z : ℝ => 2*z) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h := ((mertens_floor_half_log_tendsto hh).comp hd).mul tendsto_log_div_log_double
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hlog := log_pos (show 1 < 2*z by linarith)
  change primeProduct ⌊2*z/2⌋₊ * log (2*z) * (log z / log (2*z)) = _
  rw [show 2*z/2 = z by ring]
  field_simp
end
section
theorem oddDensity_log_tendsto (hh:RoughInput.Facts) :
    Tendsto (fun z : ℝ => oddDensity z * log z) atTop
      (𝓝 (2 * (exp (-Real.eulerMascheroniConstant) * TwinH2.twinEulerConstant))) := by
  have hfloor : Tendsto (fun z : ℝ => ⌊z⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hhalf : Tendsto (fun z : ℝ => ⌊z/2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hbelow :
      Tendsto (fun z : ℝ => oddPartial ⌊z⌋₊ * log z) atTop
        (𝓝 (2 * (exp (-Real.eulerMascheroniConstant) * TwinH2.twinEulerConstant))) := by
    have h := ((mertens_floor_log_tendsto hh).mul (tendsto_twinPartial.comp hfloor)).const_mul 2
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
    rw [oddPartial_factorization (Nat.le_floor hz)]
    simp only [Function.comp_apply]
    ring
  have habove :
      Tendsto (fun z : ℝ => oddPartial ⌊z/2⌋₊ * log z) atTop
        (𝓝 (2 * (exp (-Real.eulerMascheroniConstant) * TwinH2.twinEulerConstant))) := by
    have h := ((mertens_floor_half_log_tendsto hh).mul (tendsto_twinPartial.comp hhalf)).const_mul 2
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with z hz
    rw [oddPartial_factorization (Nat.le_floor (by linarith : (2 : ℝ) ≤ z/2))]
    simp only [Function.comp_apply]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbelow habove ?_ ?_
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with z hz
    have hs : oddSievePrimes z ⊆ (primesUpTo ⌊z⌋₊).erase 2 := by
      intro p hp
      obtain ⟨hprime, htwo, hpz⟩ := mem_oddSievePrimes.mp hp
      exact mem_erase.mpr ⟨by omega, mem_primesUpTo.mpr ⟨hprime, Nat.le_floor hpz.le⟩⟩
    have hprod : oddPartial ⌊z⌋₊ ≤ oddDensity z :=
      prod_le_prod_of_subset_of_le_one hs
        (fun _ hp => (oddFactor_bounds (two_lt_of_mem_oddPrimes hp)).1)
        (fun _ hp _ => (oddFactor_bounds (two_lt_of_mem_oddPrimes hp)).2)
    exact mul_le_mul_of_nonneg_right hprod (log_nonneg (by linarith))
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with z hz
    have hs : (primesUpTo ⌊z/2⌋₊).erase 2 ⊆ oddSievePrimes z := by
      intro p hp
      obtain ⟨hne, h₁⟩ := mem_erase.mp hp
      obtain ⟨hprime, hpN⟩ := mem_primesUpTo.mp h₁
      have hpN' : (p : ℝ) ≤ (⌊z/2⌋₊ : ℝ) := by exact_mod_cast hpN
      have hfloor' := Nat.floor_le (by linarith : 0 ≤ z/2)
      exact mem_oddSievePrimes.mpr
        ⟨hprime, lt_of_le_of_ne hprime.two_le (Ne.symm hne), by linarith⟩
    have hprod : oddDensity z ≤ oddPartial ⌊z/2⌋₊ :=
      prod_le_prod_of_subset_of_le_one hs
        (fun p hp => (oddFactor_bounds (mem_oddSievePrimes.mp hp).2.1).1)
        (fun p hp _ => (oddFactor_bounds (mem_oddSievePrimes.mp hp).2.1).2)
    exact mul_le_mul_of_nonneg_right hprod (log_nonneg (by linarith))
end
end
end TwinH2.Iwaniec
end
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H3_R1.H1 := by
  intro hm
  let hh : RoughInput.Facts := ⟨hm⟩
  exact ⟨RoughInput.second hm,TwinH2.Iwaniec.oddDensity_log_tendsto hh⟩

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
