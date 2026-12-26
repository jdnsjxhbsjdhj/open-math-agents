import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1
import Mathlib
/-!
Recover all the marked occurrences, including multiplicities, from the three bands.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace H1Head
end H1Head
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail
end H1Tail
namespace H1Transfer
end H1Transfer
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
namespace MathlibNt.SieveTheory.MertensTheorem
end MathlibNt.SieveTheory.MertensTheorem
namespace TwinH2
end TwinH2
namespace TwinH2.CommonModulusLS
end TwinH2.CommonModulusLS
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
/- H1ShellCounts -/
section
open Filter Finset Real
open scoped Topology
namespace H1ShellCounts
noncomputable section
def countScale (x : ℝ) : ℝ := x / (log x)^2
def shell (coeff : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, coeff n
theorem mem_shell_interval {x : ℝ} {n : ℕ} (hx : 0 ≤ x) :
    n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ 2*x := by
  rw [mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by linarith)]
end
end H1ShellCounts
end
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
end AnalyticNumberTheory.Mertens
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedRemainder -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
variable {ι : Type*}
noncomputable def sequenceSifted (I : Finset ι) (a : ι → ℕ) (P : Finset ℕ) : ℝ :=
  ∑ i ∈ I, if (a i).Coprime (P.prod id) then 1 else 0
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- H1Transfer -/
section
open Finset Filter Real
open scoped BigOperators Topology
namespace H1Transfer
def roughPrimes (X : ℕ) : Finset ℕ :=
  (Icc 32 X).filter (fun p => p.Prime ∧ ∀ q ∈ (p+2).primeFactorsList, p < q^10)
def marked (p : ℕ) : List ℕ :=
  (p+2).primeFactorsList.filter (fun q => decide (q^5 ≤ p^2))
end H1Transfer
end
/- H1Budget -/
section
open Filter Real
namespace H1Transfer
def throughCubeRoot (p q : ℕ) : Bool := decide (q ^ 3 ≤ p)
end H1Transfer
end
/- H1ShellTransfer -/
section
open Filter Finset Real H1ShellCounts
namespace H1Transfer
noncomputable section
open scoped Classical
def roughCoeff (p : ℕ) : ℝ := if p ∈ roughPrimes p then 1 else 0
def markedCoeff (select : ℕ → ℕ → Bool) (p : ℕ) : ℝ :=
  roughCoeff p * ((marked p).filter (select p)).length
theorem roughCoeff_nonneg (p : ℕ) : 0 ≤ roughCoeff p := by
  unfold roughCoeff
  split <;> norm_num
end
end H1Transfer
end
/- H1SiftedShell -/
section
open Finset H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Transfer
noncomputable section
open scoped Classical
def shellPrimes (x : ℝ) : Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
theorem mem_shellPrimes {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ shellPrimes x ↔ (x < (p : ℝ) ∧ (p : ℝ) ≤ 2*x) ∧ p.Prime := by
  rw [shellPrimes, mem_filter, mem_shell_interval hx]
theorem coprime_shift_of_rough_of_cutoff {p : ℕ} {z : ℝ}
    (h : p ∈ roughPrimes p) (hcut : z^10 ≤ (p : ℝ)) :
    (p+2).Coprime ((oddSievePrimes z).prod id) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hqp, _, hqz⟩ := mem_oddSievePrimes.mp hq
  apply Nat.Coprime.symm
  apply hqp.coprime_iff_not_dvd.mpr
  intro hd
  have hl := (Nat.mem_primeFactorsList_iff_dvd (by omega) hqp).mpr hd
  have hpq : (p : ℝ) < (q : ℝ)^10 := by exact_mod_cast (mem_filter.mp h).2.2 q hl
  have hqpo : (q : ℝ)^10 < z^10 := pow_lt_pow_left₀ hqz (by positivity) (by norm_num)
  exact (hpq.trans hqpo).not_ge hcut
end
end H1Transfer
end
/- H1SquareExceptions -/
section
open Filter Finset Real H1ShellCounts
open scoped Topology Classical
namespace H1Transfer
noncomputable section
private theorem inv_sq_step {b : ℝ} (hb : 1 ≤ b) :
    1/(b+1)^2 ≤ 1/b - 1/(b+1) := by
  have hb' : 0 < b := by linarith
  have hs : 0 < b+1 := by linarith
  rw [show 1/b - 1/(b+1) = 1/(b*(b+1)) by
    field_simp
    ring]
  exact one_div_le_one_div_of_le (mul_pos hb' hs) (by nlinarith)
theorem sum_inv_sq_le {k N : ℕ} (hk : 0 < k) :
    (∑ q ∈ Ioc k N, 1/(q : ℝ)^2) ≤ 1/(k : ℝ) := by
  by_cases h : k ≤ N
  · have hstrong : (∑ q ∈ Ioc k N, 1/(q : ℝ)^2) ≤ 1/(k : ℝ)-1/(N : ℝ) := by
      induction N, h using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [sum_Ioc_succ_top hb]
        push_cast
        have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (hk.trans_le hb)
        linarith [inv_sq_step hb']
    exact hstrong.trans (sub_le_self _ (by positivity))
  · have he : Ioc k N = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      h ((mem_Ioc.mp hq).1.le.trans (mem_Ioc.mp hq).2)
    rw [he, sum_empty]
    positivity
private def squareMultipleUnion (N k : ℕ) : Finset ℕ :=
  (Ioc k N).biUnion (fun q => (Ioc 0 N).filter (fun n => q^2 ∣ n))
private theorem squareMultipleUnion_card_le {N k : ℕ} (hk : 0 < k) :
    ((squareMultipleUnion N k).card : ℝ) ≤ (N : ℝ)/k := by
  calc
    _ ≤ ∑ q ∈ Ioc k N, ((N / q^2 : ℕ) : ℝ) := by
      unfold squareMultipleUnion
      have h :
        ((Ioc k N).biUnion (fun q => (Ioc 0 N).filter (fun n => q^2 ∣ n))).card ≤
          ∑ q ∈ Ioc k N, ((Ioc 0 N).filter (fun n => q^2 ∣ n)).card := card_biUnion_le
      simp_rw [Nat.Ioc_filter_dvd_card_eq_div] at h
      exact_mod_cast h
    _ ≤ ∑ q ∈ Ioc k N, (N : ℝ) * (1/(q : ℝ)^2) := by
      apply sum_le_sum
      intro q hq
      have hp : 0 < (q : ℝ)^2 := sq_pos_of_pos (by
        exact_mod_cast (hk.trans (mem_Ioc.mp hq).1))
      rw [mul_one_div]
      apply (le_div_iff₀ hp).2
      exact_mod_cast (Nat.div_mul_le_self N (q^2))
    _ ≤ _ := by
      rw [← mul_sum, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_le hk) (Nat.cast_nonneg _)
def squareExceptionShell (x z : ℝ) : Finset ℕ :=
  (shellPrimes x).filter fun p => ∃ q : ℕ, z < (q : ℝ) ∧ q^2 ∣ p+2
theorem squareExceptionShell_card_le {x z : ℝ} (hz : 1 ≤ z) :
    ((squareExceptionShell x z).card : ℝ) ≤ ((⌊2*x⌋₊ + 2 : ℕ) : ℝ) / (⌊z⌋₊ : ℝ) := by
  have hk : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hz)
  refine (Nat.cast_le.mpr ?_).trans (squareMultipleUnion_card_le hk)
  have hinj : Function.Injective (fun p : ℕ => p+2) := by
    intro p r h
    change p+2 = r+2 at h
    omega
  refine card_le_card_of_injOn (fun p : ℕ => p+2) ?_ hinj.injOn
  intro p hp
  obtain ⟨hps, q, hqz, hqd⟩ := mem_filter.mp hp
  have hpN := (mem_Ioc.mp (mem_filter.mp hps).1).2
  have hqk : ⌊z⌋₊ < q := by
    by_contra! hle
    exact hqz.not_ge ((by exact_mod_cast hle : (q : ℝ) ≤ ⌊z⌋₊).trans
      (Nat.floor_le (by linarith)))
  have hq₂ : q ≤ q^2 := by
    rw [pow_two]
    exact (Nat.mul_one q).symm.le.trans (Nat.mul_le_mul_left q (by omega))
  have hpos : 0 < p+2 := Nat.zero_lt_succ _
  exact mem_biUnion.mpr ⟨q, mem_Ioc.mpr ⟨hqk, hq₂.trans
    ((Nat.le_of_dvd hpos hqd).trans (Nat.add_le_add_right hpN _))⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos, Nat.add_le_add_right hpN _⟩, hqd⟩⟩
theorem squareExceptionShell_tendsto {η : ℝ} (hη : 0 < η) :
    Tendsto (fun x : ℝ => ((squareExceptionShell x (x^η)).card : ℝ) / countScale x) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ => x^η) atTop atTop := tendsto_rpow_atTop hη
  have hsmall : Tendsto (fun x : ℝ => 6 * log x^2 / x^η) atTop (𝓝 0) := by
    simpa [Real.rpow_two, mul_div_assoc] using
      ((isLittleO_log_rpow_rpow_atTop 2 hη).tendsto_div_nhds_zero).const_mul 6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (sq_nonneg _))
  · filter_upwards [eventually_ge_atTop (2 : ℝ), hpow.eventually_ge_atTop 2] with x hx hz
    have hfloor : x^η/2 ≤ (⌊x^η⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x^η)]
    have hN : ((⌊2*x⌋₊ + 2 : ℕ) : ℝ) ≤ 3*x := by
      push_cast
      linarith [Nat.floor_le (by linarith : 0 ≤ 2*x)]
    have hscale : 0 ≤ countScale x := div_nonneg (by linarith) (sq_nonneg _)
    have hx' : 0 < x := by linarith
    have hlog : 0 < log x := log_pos (by linarith)
    calc
      _ ≤ (3*x/(x^η/2)) / countScale x := by
        apply div_le_div_of_nonneg_right _ hscale
        exact (squareExceptionShell_card_le (by linarith)).trans
          (div_le_div₀ (by positivity) hN (by positivity) hfloor)
      _ = _ := by
        rw [countScale]
        field_simp
        <;> ring
def distinctMarkedCoeff (select : ℕ → ℕ → Bool) (p : ℕ) : ℝ :=
  roughCoeff p * (((marked p).filter (select p)).toFinset.card : ℝ)
theorem distinctMarkedCoeff_le (select : ℕ → ℕ → Bool) (p : ℕ) :
    distinctMarkedCoeff select p ≤ markedCoeff select p := by
  apply mul_le_mul_of_nonneg_left _ (roughCoeff_nonneg p)
  exact_mod_cast (List.toFinset_card_le ((marked p).filter (select p)))
private theorem marked_filter_sublist (select : ℕ → ℕ → Bool) (p : ℕ) :
    List.Sublist ((marked p).filter (select p)) (p+2).primeFactorsList := by
  have h₁ : List.Sublist ((marked p).filter (select p)) (marked p) := List.filter_sublist
  have h₂ : List.Sublist (marked p) (p+2).primeFactorsList := List.filter_sublist
  exact h₁.trans h₂
theorem markedCoeff_eq_distinct_of_no_square_exception (select : ℕ → ℕ → Bool)
    {x : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp : p ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊)
    (hn : p ∉ squareExceptionShell x (x^(1/10 : ℝ))) :
    markedCoeff select p = distinctMarkedCoeff select p := by
  by_cases hr : p ∈ roughPrimes p
  · have hpx := ((mem_shell_interval hx).mp hp).1
    let l := (marked p).filter (select p)
    have hsub : List.Sublist l (p+2).primeFactorsList := marked_filter_sublist select p
    have hd : l.Nodup := by
      apply List.nodup_iff_count_le_one.mpr
      intro q
      by_contra! hqcount
      have hq : q ∈ (p+2).primeFactorsList := hsub.subset (List.count_pos_iff.mp (by omega))
      have hqd : q^2 ∣ p+2 := by
        apply ((Nat.prime_of_mem_primeFactorsList hq).pow_dvd_iff_le_factorization (by omega)).2
        rw [← Nat.primeFactorsList_count_eq]
        have hlarge := hsub.count_le q
        omega
      have hcut : x^(1/10 : ℝ) < (q : ℝ) := by
        by_contra! hle
        have hxpow : (x^(1/10 : ℝ))^10 = x := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
          norm_num
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg q) hle 10
        rw [hxpow] at hpow
        have hqp : (p : ℝ) < (q : ℝ)^10 := by exact_mod_cast (mem_filter.mp hr).2.2 q hq
        exact (not_le_of_gt (hpx.trans hqp)) hpow
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨hp, (mem_filter.mp hr).2.1⟩, q, hcut, hqd⟩)
    exact congrArg (fun n : ℕ => roughCoeff p * (n : ℝ)) (List.toFinset_card_of_nodup hd).symm
  · simp [markedCoeff, distinctMarkedCoeff, roughCoeff, hr]
private theorem pow_length_le_factor_prod {p : ℕ} {l : List ℕ}
    (h : ∀ q ∈ l, p ≤ q^10) : p^l.length ≤ l.prod^10 := by
  induction l with
  | nil => simp
  | cons q l ih =>
      rw [List.length_cons, List.prod_cons, pow_succ', mul_pow]
      exact Nat.mul_le_mul (h q (by simp)) (ih fun r hr => h r (by simp [hr]))
private theorem rough_list_length_le {p : ℕ} (hp : 1024 < p) (hr : p ∈ roughPrimes p) :
    (p+2).primeFactorsList.length ≤ 10 := by
  have hprod := pow_length_le_factor_prod (fun q hq => ((mem_filter.mp hr).2.2 q hq).le)
  rw [Nat.prod_primeFactorsList (by omega)] at hprod
  by_contra! hlen
  have hlen' : 11 ≤ (p+2).primeFactorsList.length := by omega
  have h1 : p^11 ≤ (p+2)^10 := (Nat.pow_le_pow_right (by omega : 0 < p) hlen').trans hprod
  have h2 := Nat.pow_le_pow_left (show p+2 ≤ 2*p by omega) 10
  rw [mul_pow] at h2
  norm_num at h2
  have h := h1.trans h2
  change p^(10+1) ≤ 1024*p^10 at h
  rw [pow_succ'] at h
  exact hp.not_ge (Nat.le_of_mul_le_mul_right h (pow_pos (by omega) _))
private theorem markedCoeff_le_ten (select : ℕ → ℕ → Bool) {p : ℕ} (hp : 1024 < p) :
    markedCoeff select p ≤ 10 := by
  by_cases hr : p ∈ roughPrimes p
  · have h := (marked_filter_sublist select p).length_le.trans (rough_list_length_le hp hr)
    simpa [markedCoeff, roughCoeff, hr] using (show
      ((marked p).filter (select p)).length ≤ (10 : ℝ) by exact_mod_cast h)
  · norm_num [markedCoeff, roughCoeff, hr]
theorem marked_shell_distinct_error_tendsto (select : ℕ → ℕ → Bool) :
    Tendsto (fun x : ℝ => (shell (markedCoeff select) x - shell (distinctMarkedCoeff select) x) /
      countScale x) atTop (𝓝 0) := by
  have hsmall := (squareExceptionShell_tendsto (by norm_num : (0 : ℝ) < 1/10)).const_mul 10
  simp only [mul_zero] at hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    apply div_nonneg _ (div_nonneg (by linarith) (sq_nonneg _))
    exact sub_nonneg.mpr (sum_le_sum fun p _ => distinctMarkedCoeff_le select p)
  · filter_upwards [eventually_ge_atTop (1024 : ℝ)] with x hx
    have hx₀ : 0 ≤ x := by linarith
    let S := squareExceptionShell x (x^(1/10 : ℝ))
    have hfilter : (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (· ∈ S) = S := by
      ext p
      exact ⟨fun h => (mem_filter.mp h).2, fun h =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, h⟩⟩
    have hcount : shell (markedCoeff select) x - shell (distinctMarkedCoeff select) x ≤
        10 * (S.card : ℝ) := by
      unfold shell
      rw [← sum_sub_distrib]
      calc
        _ ≤ ∑ p ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, if p ∈ S then (10 : ℝ) else 0 := by
          apply sum_le_sum
          intro p hp
          by_cases he : p ∈ S
          · rw [if_pos he]
            have hpx := ((mem_shell_interval hx₀).mp hp).1
            have hp' : 1024 < p := by exact_mod_cast hx.trans_lt hpx
            have hnonnull : 0 ≤ distinctMarkedCoeff select p :=
              mul_nonneg (roughCoeff_nonneg p) (Nat.cast_nonneg _)
            linarith [markedCoeff_le_ten select hp']
          · rw [markedCoeff_eq_distinct_of_no_square_exception select hx₀ hp he, if_neg he, sub_self]
        _ = _ := by rw [← sum_filter, hfilter]; simp [mul_comm]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcount (div_nonneg hx₀ (sq_nonneg _))
theorem eventually_marked_shell_upper_of_distinct (select : ℕ → ℕ → Bool)
    {m a : ℝ} (hgap : m < a)
    (hm : ∀ᶠ x : ℝ in atTop, shell (distinctMarkedCoeff select) x ≤ m * countScale x) :
    ∀ᶠ x : ℝ in atTop, shell (markedCoeff select) x ≤ a * countScale x := by
  have h := (marked_shell_distinct_error_tendsto select).eventually_lt_const (sub_pos.mpr hgap)
  filter_upwards [h, hm, eventually_ge_atTop (2 : ℝ)] with x hx hmx hx₂
  have hscale : 0 < countScale x := div_pos (by linarith) (sq_pos_of_pos (log_pos (by linarith)))
  have herr := (div_lt_iff₀ hscale).mp hx
  linarith
end
end H1Transfer
end
/- H1MarkedSieve -/
section
open Finset ArithmeticFunction H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Transfer
noncomputable section
def primeShiftMultiples (x : ℝ) (k : ℕ) : Finset ℕ :=
  (shellPrimes x).filter fun p => k ∣ p+2
def markedSifted (x z : ℝ) (k : ℕ) : ℝ :=
  sequenceSifted (primeShiftMultiples x k) (fun p => (p+2)/k) (oddSievePrimes z)
theorem distinctMarkedShell_le_sum_markedSifted {x z : ℝ}
    (hx : 0 ≤ x) (hz : z^10 ≤ x) (select : ℕ → ℕ → Bool) (S : Finset ℕ)
    (hS : ∀ p ∈ shellPrimes x, p ∈ roughPrimes p →
      ∀ q ∈ ((marked p).filter (select p)).toFinset, q ∈ S) :
    shell (distinctMarkedCoeff select) x ≤ ∑ q ∈ S, markedSifted x z q := by
  let A (p q : ℕ) : ℝ := if q ∣ p+2 then
    if ((p+2)/q).Coprime ((oddSievePrimes z).prod id) then 1 else 0 else 0
  have hn (p q : ℕ) : 0 ≤ A p q := by unfold A; split_ifs <;> norm_num
  calc
    _ = ∑ p ∈ shellPrimes x, distinctMarkedCoeff select p := by
      unfold shell shellPrimes
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : p.Prime
      · simp [hp]
      · have hr : p ∉ roughPrimes p := fun h => hp (mem_filter.mp h).2.1
        simp [hp, hr, distinctMarkedCoeff, roughCoeff]
    _ = ∑ p ∈ shellPrimes x, ∑ _ ∈ ((marked p).filter (select p)).toFinset, roughCoeff p := by
      apply sum_congr rfl
      intro p _
      simp [distinctMarkedCoeff, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ shellPrimes x, ∑ q ∈ S, A p q := by
      apply sum_le_sum
      intro p hp
      by_cases hr : p ∈ roughPrimes p
      · have hpr := coprime_shift_of_rough_of_cutoff hr (hz.trans ((mem_shellPrimes hx).mp hp).1.1.le)
        calc
          _ = ∑ q ∈ ((marked p).filter (select p)).toFinset, A p q := by
            apply sum_congr rfl
            intro q hq
            have hf := (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
            have hfac := (List.mem_filter.mp hf).1
            have hdiv := (Nat.mem_primeFactorsList_iff_dvd (by omega)
              (Nat.prime_of_mem_primeFactorsList hfac)).mp hfac
            have hd : (p+2)/q ∣ p+2 :=
              ⟨q, (Nat.div_mul_cancel hdiv).symm⟩
            change roughCoeff p = (if q ∣ p+2 then
              if ((p+2)/q).Coprime ((oddSievePrimes z).prod id) then 1 else 0 else 0)
            rw [if_pos hdiv, if_pos (hpr.of_dvd_left hd)]
            simp [roughCoeff, hr]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (hS p hp hr) (fun q _ _ => hn p q)
      · simpa [roughCoeff, hr] using (sum_nonneg fun q (_ : q ∈ S) => hn p q)
    _ = _ := by
      rw [sum_comm]
      unfold markedSifted sequenceSifted primeShiftMultiples
      simp only [sum_filter, A]
end
end H1Transfer
end
/- H1EulerDensity -/
section
open Filter Finset Real AnalyticNumberTheory.Mertens
open scoped BigOperators Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1
def twinPartial (n : ℕ) : ℝ := ∏ p ∈ range (n+1), twinFactor p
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
end
end TwinH2.Iwaniec
end
/- H1MarkedDistribution -/
section
open ArithmeticFunction Filter Finset Real H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology
namespace H1Transfer
noncomputable section
def markedPrimeBand (x a b : ℝ) : Finset ℕ :=
  (Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime
theorem mem_markedPrimeBand {q : ℕ} {x a b : ℝ} (hx : 0 ≤ x) :
    q ∈ markedPrimeBand x a b ↔ x^a < (q : ℝ) ∧ (q : ℝ) ≤ x^b ∧ q.Prime := by
  rw [markedPrimeBand, mem_filter, mem_Ioc, Nat.floor_lt (rpow_nonneg hx _),
    Nat.le_floor_iff (rpow_nonneg hx _), and_assoc]
end
end H1Transfer
end
/- H1HeadRanges -/
section
open Filter Finset Real H1ShellCounts H1Transfer
namespace H1Head
noncomputable section
theorem fifth_power_le_of_cube_le {p q : ℕ} (h : q ^ 3 ≤ p) :
    q ^ 5 ≤ p ^ 2 := by
  by_cases hq : q = 0
  · simp [hq]
  calc
    q ^ 5 ≤ q ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (q ^ 3) ^ 2 := by ring
    _ ≤ p ^ 2 := Nat.pow_le_pow_left h 2
theorem head_mark_properties {p q : ℕ} (hr : p ∈ roughPrimes p)
    (hq : q ∈ ((marked p).filter (throughCubeRoot p)).toFinset) :
    q.Prime ∧ q ∣ p + 2 ∧ p < q ^ 10 ∧ q ^ 3 ≤ p ∧ q ^ 5 ≤ p ^ 2 := by
  have hmem := List.mem_filter.mp (List.mem_toFinset.mp hq)
  have hfac := (List.mem_filter.mp hmem.1).1
  have hprime := Nat.prime_of_mem_primeFactorsList hfac
  have hcube : q ^ 3 ≤ p := by
    simpa [throughCubeRoot] using hmem.2
  exact ⟨hprime,
    (Nat.mem_primeFactorsList_iff_dvd (by omega) hprime).mp hfac,
    (mem_filter.mp hr).2.2 q hfac, hcube, fifth_power_le_of_cube_le hcube⟩
theorem head_mark_shell_powers {x : ℝ} {p q : ℕ} (hx : 0 ≤ x)
    (hp : p ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊) (hr : p ∈ roughPrimes p)
    (hq : q ∈ ((marked p).filter (throughCubeRoot p)).toFinset) :
    x < (q : ℝ) ^ 10 ∧ (q : ℝ) ^ 3 ≤ 2 * x := by
  have h := head_mark_properties hr hq
  have hs := (mem_shell_interval hx).mp hp
  constructor
  · exact hs.1.trans (by exact_mod_cast h.2.2.1)
  · exact (show (q : ℝ) ^ 3 ≤ (p : ℝ) by exact_mod_cast h.2.2.2.1).trans hs.2
end
end H1Head
end
/- H1HeadBoundaries -/
section
open ArithmeticFunction Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
namespace H1Head
noncomputable section
def endpointRadius : ℝ := 1 / 10000000
theorem eventually_power_strip_in_band {k : ℕ} (hk : 0 < k) {v C δ : ℝ}
    (hv : 0 < v) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, q.Prime →
      x^v < (q : ℝ)^k → (q : ℝ)^k ≤ C*x^v →
      q ∈ markedPrimeBand x (v/(k : ℝ)-δ) (v/(k : ℝ)+δ) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkd : 0 < (k : ℝ)*δ := mul_pos hkR hδ
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop hkd).eventually_ge_atTop C] with x hx hscale
  intro q hq hlo hhi
  have hx₀ : 0 < x := by linarith
  have hq₀ : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  apply (mem_markedPrimeBand hx₀.le).2
  refine ⟨?_, ?_, hq⟩
  · by_contra! h
    have hpow := pow_le_pow_left₀ hq₀ h k
    have hpow' : (q : ℝ)^k ≤ x^(v-(k : ℝ)*δ) := by
      calc
        _ ≤ (x^(v/(k : ℝ)-δ))^k := hpow
        _ = x^((v/(k : ℝ)-δ)*(k : ℝ)) := by
          rw [← rpow_natCast, ← rpow_mul hx₀.le]
        _ = _ := by congr 1; field_simp [hkR.ne'] <;> ring
    have he : v-(k : ℝ)*δ ≤ v := by linarith [hkd]
    exact hlo.not_ge (hpow'.trans (rpow_le_rpow_of_exponent_le hx.le he))
  · have hpow : (q : ℝ)^k ≤ (x^(v/(k : ℝ)+δ))^k := by
      calc
        _ ≤ C*x^v := hhi
        _ ≤ x^((k : ℝ)*δ)*x^v :=
          mul_le_mul_of_nonneg_right hscale (rpow_nonneg hx₀.le _)
        _ = x^((k : ℝ)*δ+v) := by rw [← rpow_add hx₀]
        _ = x^((v/(k : ℝ)+δ)*(k : ℝ)) := by congr 1; field_simp [hkR.ne'] <;> ring
        _ = _ := by rw [← rpow_natCast, ← rpow_mul hx₀.le]
    have hroot := rpow_le_rpow (pow_nonneg hq₀ _) hpow
      (le_of_lt (one_div_pos.mpr hkR))
    have hleft : ((q : ℝ)^k)^(1/(k : ℝ)) = (q : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul hq₀]
      simp [hkR.ne']
    have hright : ((x^(v/(k : ℝ)+δ))^k)^(1/(k : ℝ)) =
        x^(v/(k : ℝ)+δ) := by
      rw [← rpow_natCast, ← rpow_mul (rpow_nonneg hx₀.le _)]
      simp [hkR.ne']
    rwa [hleft, hright] at hroot
theorem eventually_cube_root_strip_in_band :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, q.Prime →
      x < (q : ℝ)^3 → (q : ℝ)^3 ≤ 2*x →
      q ∈ markedPrimeBand x (1/3-endpointRadius) (1/3+endpointRadius) := by
  simpa only [Nat.cast_ofNat, rpow_one] using
    (eventually_power_strip_in_band (k := 3) (by norm_num)
      (v := 1) (C := 2) (δ := endpointRadius)
      (by norm_num) (by norm_num) (by norm_num [endpointRadius]))
end
end H1Head
end
/- H1TwinConstantRefined -/
section
open Filter Finset TwinH2 AnalyticNumberTheory.Mertens
open scoped Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
private theorem twinRefined_prefix : (66060418/100000000 : ℝ) ≤ twinPartial 229 := by
  have hp : (primesUpTo 229).erase 2 =
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
        67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
        139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
        223, 227, 229} : Finset ℕ) := by decide +kernel
  rw [twinPartial_eq_prime_product, hp]
  norm_num
private theorem twinRefined_sum_split {M : Type*} [AddCommMonoid M]
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → M) :
    (∑ p ∈ Ioc a c, f p) = (∑ p ∈ Ioc a b, f p) + (∑ p ∈ Ioc b c, f p) := by
  have hU : Ioc a b ∪ Ioc b c = Ioc a c := by
    ext p
    simp only [mem_union, mem_Ioc]
    omega
  have hD : Disjoint (Ioc a b) (Ioc b c) := disjoint_left.mpr fun p hp hq =>
    (mem_Ioc.mp hq).1.not_ge (mem_Ioc.mp hp).2
  rw [← hU, sum_union hD]
private def twinRefinedTrialDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]
private def twinRefinedScaledDeficit (p : ℕ) : ℕ :=
  let d := (p-1)^2
  if twinRefinedTrialDivisors.all (fun q => decide (¬ q ∣ p)) then (100000000000+d-1)/d else 0
private theorem twinRefined_deficit_le_scaled {p : ℕ} (hp : 229 < p) :
    1-twinFactor p ≤ (twinRefinedScaledDeficit p : ℝ)/100000000000 := by
  by_cases hprime : p.Prime
  · have htest : twinRefinedTrialDivisors.all (fun q => decide (¬ q ∣ p)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro q hq hqp
      have hq' : 1 < q ∧ q ≤ 79 := by
        simp only [twinRefinedTrialDivisors, List.mem_cons, List.not_mem_nil, or_false] at hq
        omega
      rcases (Nat.dvd_prime hprime).mp hqp with h₁ | h₂ <;> omega
    let d := (p-1)^2
    have hd : 0 < d := pow_pos (by omega) 2
    let m := (100000000000+d-1)/d
    have hscaled : 100000000000 ≤ m*d := by
      have h₁ := Nat.mod_add_div (100000000000+d-1) d
      have h₂ := Nat.mod_lt (100000000000+d-1) hd
      dsimp [m]
      rw [mul_comm]
      omega
    have hdR : (d : ℝ) = ((p : ℝ)-1)^2 := by
      dsimp [d]
      rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
    have hnum : (100000000000 : ℝ) ≤ (m : ℝ)*(d : ℝ) := by exact_mod_cast hscaled
    have hbound := (div_le_div_iff₀ hd₀ (by norm_num : (0 : ℝ) < 100000000000)).2
      (by simpa using hnum : (1 : ℝ)*100000000000 ≤ (m : ℝ)*(d : ℝ))
    rw [twinFactor, if_pos ⟨hprime, by omega⟩, sub_sub_cancel, ← hdR,
      twinRefinedScaledDeficit, if_pos htest]
    exact hbound
  · simp [twinFactor, hprime]
    positivity
private theorem twinRefined_tail_residue {n a : ℕ} {S : Finset ℕ} (ha : 1 ≤ a)
    (hS : ∀ p ∈ S, p ∈ Ioc 15000 n ∧ p%6 = a) :
    (∑ p ∈ S, 1/((p : ℝ)-1)^2) ≤ 1/(36*2499 : ℝ) := by
  let f (p : ℕ) := p/6
  have hUpper (p : ℕ) (hp : p ∈ S) : 2499 < f p ∧ f p ≤ n := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (hS p hp).1
    dsimp only [f]
    omega
  have hInj : Set.InjOn f (↑S : Set ℕ) := by
    intro p hp q hq he
    have h₁ := (hS p hp).2
    have h₂ := (hS q hq).2
    dsimp only [f] at he
    omega
  have hImage : S.image f ⊆ Ioc 2499 n := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_Ioc.mpr (hUpper p hp)
  calc
    _ ≤ ∑ p ∈ S, (1/36 : ℝ)*(1/(f p : ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      have hrem := (hS p hp).2
      have hfloor : 6*f p ≤ p-1 := by dsimp only [f]; omega
      have hp₀ : 1 ≤ p := by have h := (mem_Ioc.mp (hS p hp).1).1; omega
      have hf₀ : 0 < (f p : ℝ) := Nat.cast_pos.mpr (by have h := (hUpper p hp).1; omega)
      have hf : 6*(f p : ℝ) ≤ (p : ℝ)-1 := by exact_mod_cast hfloor
      calc
        _ ≤ 1/(6*(f p : ℝ))^2 := div_le_div_of_nonneg_left zero_le_one
          (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) hf _)
        _ = _ := by field_simp [hf₀.ne'] <;> ring
    _ = (1/36 : ℝ)*∑ j ∈ S.image f, 1/(j : ℝ)^2 := by rw [mul_sum, sum_image hInj]
    _ ≤ (1/36 : ℝ)*∑ j ∈ Ioc 2499 n, 1/(j : ℝ)^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hImage (fun _ _ _ => by positivity))
        (by norm_num)
    _ ≤ (1/36 : ℝ)*(1/2499) := mul_le_mul_of_nonneg_left
      (H1Transfer.sum_inv_sq_le (k := 2499) (N := n) (by decide)) (by norm_num)
    _ = _ := by norm_num
private theorem twinRefined_tail (n : ℕ) :
    (∑ p ∈ Ioc 15000 n, (1-twinFactor p)) ≤ 1/(18*2499 : ℝ) := by
  let S := (Ioc 15000 n).filter Nat.Prime
  let A := S.filter (fun p => p%6 = 1)
  let B := S.filter (fun p => p%6 = 5)
  have hmod (p : ℕ) (hp : p ∈ S) : p%6 = 1 ∨ p%6 = 5 := by
    have hlo := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hprime := (mem_filter.mp hp).2
    have h₂ : p%2 ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h) with hh | hh <;> omega
    have h₃ : p%3 ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h) with hh | hh <;> omega
    have hr₂ : p%6%2 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]
    have hr₃ : p%6%3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]
    have hr := Nat.mod_lt p (by decide : 0 < 6)
    omega
  have hU : A ∪ B = S := by
    ext p
    simp only [A,B,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hp =>
      (hmod p hp).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)⟩
  have hD : Disjoint A B := disjoint_left.mpr fun p hp hq => by
    have h₁ := (mem_filter.mp hp).2
    have h₂ := (mem_filter.mp hq).2
    omega
  calc
    _ = ∑ p ∈ S, 1/((p : ℝ)-1)^2 := by
      rw [show S = (Ioc 15000 n).filter Nat.Prime from rfl, sum_filter]
      apply sum_congr rfl
      intro p hp
      have hlo := (mem_Ioc.mp hp).1
      have htwo : 2 < p := by omega
      by_cases h : p.Prime <;> simp [twinFactor,h,htwo]
    _ = (∑ p ∈ A, 1/((p : ℝ)-1)^2) + (∑ p ∈ B, 1/((p : ℝ)-1)^2) := by
      rw [← hU, sum_union hD]
    _ ≤ 1/(36*2499 : ℝ) + 1/(36*2499 : ℝ) := add_le_add
      (twinRefined_tail_residue (a := 1) le_rfl (fun p hp =>
        ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩))
      (twinRefined_tail_residue (a := 5) (by decide) (fun p hp =>
        ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩))
    _ = _ := by norm_num
private theorem twinRefined_product_deficit (S : Finset ℕ) :
    1-(∑ p ∈ S, (1-twinFactor p)) ≤ ∏ p ∈ S, twinFactor p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
      rw [sum_insert hp, prod_insert hp]
      have hc := twinFactor_bounds p
      have hsum : 0 ≤ ∑ q ∈ S, (1-twinFactor q) :=
        sum_nonneg fun q _ => sub_nonneg.mpr (twinFactor_bounds q).2
      have h := mul_le_mul_of_nonneg_left ih hc.1
      nlinarith only [h, mul_nonneg (sub_nonneg.mpr hc.2) hsum]
private theorem twinRefined_block_1000 :
    (∑ p ∈ Ioc 229 1000, twinRefinedScaledDeficit p) ≤ 54274714 := by decide +kernel
private theorem twinRefined_block_2000 :
    (∑ p ∈ Ioc 1000 2000, twinRefinedScaledDeficit p) ≤ 6878047 := by decide +kernel
private theorem twinRefined_block_3000 :
    (∑ p ∈ Ioc 2000 3000, twinRefinedScaledDeficit p) ≤ 2126866 := by decide +kernel
private theorem twinRefined_block_4000 :
    (∑ p ∈ Ioc 3000 4000, twinRefinedScaledDeficit p) ≤ 1000938 := by decide +kernel
private theorem twinRefined_block_5000 :
    (∑ p ∈ Ioc 4000 5000, twinRefinedScaledDeficit p) ≤ 597824 := by decide +kernel
private theorem twinRefined_block_6000 :
    (∑ p ∈ Ioc 5000 6000, twinRefinedScaledDeficit p) ≤ 380551 := by decide +kernel
private theorem twinRefined_block_7000 :
    (∑ p ∈ Ioc 6000 7000, twinRefinedScaledDeficit p) ≤ 280729 := by decide +kernel
private theorem twinRefined_block_8000 :
    (∑ p ∈ Ioc 7000 8000, twinRefinedScaledDeficit p) ≤ 194272 := by decide +kernel
private theorem twinRefined_block_9000 :
    (∑ p ∈ Ioc 8000 9000, twinRefinedScaledDeficit p) ≤ 160974 := by decide +kernel
private theorem twinRefined_block_10000 :
    (∑ p ∈ Ioc 9000 10000, twinRefinedScaledDeficit p) ≤ 133739 := by decide +kernel
private theorem twinRefined_block_11000 :
    (∑ p ∈ Ioc 10000 11000, twinRefinedScaledDeficit p) ≤ 105602 := by decide +kernel
private theorem twinRefined_block_12000 :
    (∑ p ∈ Ioc 11000 12000, twinRefinedScaledDeficit p) ≤ 87129 := by decide +kernel
private theorem twinRefined_block_13000 :
    (∑ p ∈ Ioc 12000 13000, twinRefinedScaledDeficit p) ≤ 76375 := by decide +kernel
private theorem twinRefined_block_14000 :
    (∑ p ∈ Ioc 13000 14000, twinRefinedScaledDeficit p) ≤ 65471 := by decide +kernel
private theorem twinRefined_block_15000 :
    (∑ p ∈ Ioc 14000 15000, twinRefinedScaledDeficit p) ≤ 56095 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem twinRefined_certificate :
    (∑ p ∈ Ioc 229 15000, twinRefinedScaledDeficit p) ≤ 66419326 := by
  rw [
    twinRefined_sum_split (a := 229) (b := 1000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 1000) (b := 2000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 2000) (b := 3000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 3000) (b := 4000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 4000) (b := 5000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 5000) (b := 6000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 6000) (b := 7000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 7000) (b := 8000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 8000) (b := 9000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 9000) (b := 10000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 10000) (b := 11000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 11000) (b := 12000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 12000) (b := 13000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 13000) (b := 14000) (c := 15000) (by decide) (by decide)]
  let term : ℕ → ℕ→ℕ := fun a b => ∑ p ∈ Ioc a b, twinRefinedScaledDeficit p
  have addBound {a b c : ℕ} (d e : ℕ) (h : term d e ≤ a) (j : b ≤ c) : term d e+b≤a+c := by omega
  have h15 : term 14000 15000 ≤ 56095 := twinRefined_block_15000
  have h14 : term 13000 14000+(term 14000 15000) ≤ 121566 :=
    @addBound 65471 (term 14000 15000) 56095 13000 14000 twinRefined_block_14000 h15
  have h13 : term 12000 13000+(term 13000 14000+(term 14000 15000)) ≤ 197941 :=
    @addBound 76375 (term 13000 14000+(term 14000 15000)) 121566 12000 13000 twinRefined_block_13000 h14
  have h12 : term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))) ≤ 285070 :=
    @addBound 87129 (term 12000 13000+(term 13000 14000+(term 14000 15000))) 197941 11000 12000 twinRefined_block_12000 h13
  have h11 : term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))) ≤ 390672 :=
    @addBound 105602 (term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))) 285070 10000 11000 twinRefined_block_11000 h12
  have h10 : term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))) ≤ 524411 :=
    @addBound 133739 (term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))) 390672 9000 10000 twinRefined_block_10000 h11
  have h9 : term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))) ≤ 685385 :=
    @addBound 160974 (term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))) 524411 8000 9000 twinRefined_block_9000 h10
  have h8 : term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))) ≤ 879657 :=
    @addBound 194272 (term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))) 685385 7000 8000 twinRefined_block_8000 h9
  have h7 : term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))) ≤ 1160386 :=
    @addBound 280729 (term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))) 879657 6000 7000 twinRefined_block_7000 h8
  have h6 : term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))) ≤ 1540937 :=
    @addBound 380551 (term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))) 1160386 5000 6000 twinRefined_block_6000 h7
  have h5 : term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))) ≤ 2138761 :=
    @addBound 597824 (term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))) 1540937 4000 5000 twinRefined_block_5000 h6
  have h4 : term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))) ≤ 3139699 :=
    @addBound 1000938 (term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))) 2138761 3000 4000 twinRefined_block_4000 h5
  have h3 : term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))) ≤ 5266565 :=
    @addBound 2126866 (term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))) 3139699 2000 3000 twinRefined_block_3000 h4
  have h2 : term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))))) ≤ 12144612 :=
    @addBound 6878047 (term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))))) 5266565 1000 2000 twinRefined_block_2000 h3
  have h1 : term 229 1000+(term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))))) ≤ 66419326 :=
    @addBound 54274714 (term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))))) 12144612 229 1000 twinRefined_block_1000 h2
  change (term 229 1000+(term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))))))≤66419326
  exact h1
theorem twinEulerConstant_ge_66015 : (66015/100000 : ℝ) ≤ twinEulerConstant := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_twinPartial ?_
  filter_upwards [eventually_ge_atTop (15000 : ℕ)] with n hn
  have hbounded : (∑ p ∈ Ioc 229 15000, (1-twinFactor p)) ≤ 66419326/100000000000 := by
    calc
      _ ≤ ∑ p ∈ Ioc 229 15000, (twinRefinedScaledDeficit p : ℝ)/100000000000 :=
        sum_le_sum fun p hp => twinRefined_deficit_le_scaled (mem_Ioc.mp hp).1
      _ ≤ _ := by
        rw [← sum_div, ← Nat.cast_sum]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr twinRefined_certificate) (by norm_num)
  have hdef : (∑ p ∈ Ioc 229 n, (1-twinFactor p)) ≤
      66419326/100000000000 + 1/(18*2499 : ℝ) := by
    rw [twinRefined_sum_split (b := 15000) (by decide) hn]
    exact add_le_add hbounded (twinRefined_tail n)
  have htail := (sub_le_sub_left hdef 1).trans (twinRefined_product_deficit (Ioc 229 n))
  have hI : Ico 230 (n+1) = Ioc 229 n := by
    ext p
    simp only [mem_Ioc, mem_Ico]
    omega
  have hprod := prod_range_mul_prod_Ico twinFactor (show 230 ≤ n+1 by omega)
  rw [hI] at hprod
  change twinPartial 229 * (∏ p ∈ Ioc 229 n, twinFactor p) = twinPartial n at hprod
  rw [← hprod]
  calc
    _ ≤ (66060418/100000000 : ℝ)*(1-(66419326/100000000000 + 1/(18*2499))) := by norm_num
    _ ≤ _ := mul_le_mul twinRefined_prefix htail (by norm_num)
      ((by norm_num : (0 : ℝ) ≤ 66060418/100000000).trans twinRefined_prefix)
end
end TwinH2.Iwaniec
end
/- H1JointReturn -/
section
noncomputable section
open Filter Finset Real H1ShellCounts TwinH2 H1Transfer H1Tail
open ArithmeticFunction hiding log
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped ArithmeticFunction Topology
namespace H1Joint
def Front : Prop :=
  ∃ c : ℝ, c < 722773/1000000 ∧ ∀ᶠ x : ℝ in atTop,
    shell (distinctMarkedCoeff throughCubeRoot) x ≤ 20*twinEulerConstant*c*countScale x
private theorem positive : 0 < twinEulerConstant :=
  (by norm_num : (0 : ℝ) < 66015/100000).trans_le TwinH2.Iwaniec.twinEulerConstant_ge_66015
theorem front_with_multiplicities (h : Front) :
    ∀ᶠ x : ℝ in atTop, shell (markedCoeff throughCubeRoot) x ≤
      20*twinEulerConstant*(722773/1000000)*countScale x := by
  obtain ⟨c,hc,h⟩ := h
  exact eventually_marked_shell_upper_of_distinct throughCubeRoot
    (mul_lt_mul_of_pos_left hc (mul_pos (by norm_num) positive)) h
end H1Joint
end
end
/- H1FrontCentered -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec H1Head
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.MertensTheorem
open scoped Classical Topology Interval
namespace H1Joint.Mark
def sifted (x a b : ℝ) :=
  ∑ q ∈ markedPrimeBand x a b, markedSifted x (x^(1/10:ℝ)) q
end H1Joint.Mark
end
end
/- H1FrontIntegral -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec H1Head
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.MertensTheorem
open scoped Classical Topology Interval
namespace H1Joint.Mark
open MeasureTheory
def Limit (a b L : ℝ) : Prop :=
  ∀ c : ℝ, L < c → ∀ᶠ x : ℝ in atTop, sifted x a b ≤ 20*twinEulerConstant*c*countScale x
theorem sifted_join {x a b c : ℝ} (hx : 1 ≤ x) (hac : a ≤ c) (hcb : c ≤ b) :
    sifted x a b = sifted x a c + sifted x c b := by
  have hx₀ := zero_le_one.trans hx
  have hu : markedPrimeBand x a b = markedPrimeBand x a c ∪ markedPrimeBand x c b := by
    ext q
    simp only [mem_union,mem_markedPrimeBand hx₀]
    have hk := rpow_le_rpow_of_exponent_le hx hac
    have hl := rpow_le_rpow_of_exponent_le hx hcb
    constructor
    · rintro ⟨h₁,h₂,hp⟩
      exact (le_or_gt (q:ℝ) (x^c)).imp (fun h => ⟨h₁,h,hp⟩) (fun h => ⟨h,h₂,hp⟩)
    · rintro (⟨h₁,h₂,hp⟩|⟨h₁,h₂,hp⟩)
      · exact ⟨h₁,h₂.trans hl,hp⟩
      exact ⟨hk.trans_lt h₁,h₂,hp⟩
  have hd : Disjoint (markedPrimeBand x a c) (markedPrimeBand x c b) := by
    refine disjoint_left.mpr fun q hq hq' => ?_
    exact ((mem_markedPrimeBand hx₀).mp hq').1.not_ge ((mem_markedPrimeBand hx₀).mp hq).2.1
  unfold sifted
  rw [hu,sum_union hd]
theorem Limit.join {a b c u v : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : Limit a c u) (h₂ : Limit c b v) : Limit a b (u+v) := by
  intro d hd
  let e := (d-u-v)/2
  have he : 0 < e := by unfold e; linarith only [hd]
  filter_upwards [eventually_ge_atTop (1:ℝ),h₁ (u+e) (lt_add_of_pos_right _ he),
    h₂ (v+e) (lt_add_of_pos_right _ he)] with x hx h₁x h₂x
  rw [sifted_join hx hac hcb]
  exact (add_le_add h₁x h₂x).trans_eq (by unfold e; ring)
end H1Joint.Mark
end
end
open Filter Finset Real H1Joint H1Joint.Mark H1Transfer H1ShellCounts TwinH2 H1Head
open scoped BigOperators Topology Classical
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1.H4 := by
  intro hl hm he
  have hl' : Limit (1/10) (2/7) (6068629/10000000) := hl
  have hm' : Limit (2/7) (1/3-1/50000) (115837045/1000000000) := hm
  have he' : Limit (1/3-1/50000) (1/3+endpointRadius) (729/10000000) := he
  have h₀ := Limit.join (by norm_num) (by norm_num) hl' hm'
  have h₁ := Limit.join (by norm_num) (by norm_num [endpointRadius]) h₀ he'
  have hfront : H1Joint.Front := by
    refine ⟨72277299/100000000,by norm_num,?_⟩
    filter_upwards [h₁ (72277299/100000000) (by norm_num),
      eventually_ge_atTop (1 : ℝ), eventually_cube_root_strip_in_band] with x hs hx ht
    have hx₀ := zero_le_one.trans hx
    have hz : (x^(1/10:ℝ))^10 ≤ x := by
      rw [← rpow_natCast,← rpow_mul hx₀]
      norm_num
    refine le_trans (distinctMarkedShell_le_sum_markedSifted hx₀ hz throughCubeRoot
      (markedPrimeBand x (1/10) (1/3+endpointRadius)) ?_) hs
    intro p hp hr q hq
    have hpq := (head_mark_properties hr hq).1
    obtain ⟨hlo,hhi⟩ := head_mark_shell_powers hx₀ (mem_filter.mp hp).1 hr hq
    refine (mem_markedPrimeBand hx₀).mpr ⟨?_,?_,hpq⟩
    · exact lt_of_not_ge fun h => not_le_of_gt hlo
        ((pow_le_pow_left₀ (by positivity) h 10).trans hz)
    · rcases le_or_gt (q:ℝ) (x^(1/3:ℝ)) with h | h
      · exact h.trans (rpow_le_rpow_of_exponent_le hx (by norm_num [endpointRadius]))
      have hc : (x^(1/3:ℝ))^3 = x := by rw [← rpow_mul_natCast hx₀]; norm_num
      have hg := pow_lt_pow_left₀ h (rpow_nonneg hx₀ _) (by decide : 3 ≠ 0)
      rw [hc] at hg
      exact ((mem_markedPrimeBand hx₀).mp (ht q hpq hg hhi)).2.1
  filter_upwards [H1Joint.front_with_multiplicities hfront] with x hx
  dsimp only
  rw [Finset.sum_filter]
  unfold shell markedCoeff roughCoeff at hx
  simp only [roughPrimes,Finset.mem_filter,Finset.mem_Icc,le_refl,and_true,
    ite_mul,one_mul,zero_mul,marked,throughCubeRoot,countScale,twinEulerConstant] at hx
  exact hx.trans_eq (by ring)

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
