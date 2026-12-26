import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
The zero-frequency Ramanujan bound and truncated Fourier error restore the physical reciprocal row.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

namespace H1.ShortC2
end H1.ShortC2
namespace H1AWu
end H1AWu
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1Spectrum
end H1Spectrum
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanDescent -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1APascadiRamanujan -/
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Head.Pascadi
noncomputable section
def zeroFrequencyPhase (q : ℕ) (m : ℤ) (j : ℕ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    ZMod.stdAddChar ((m : ZMod q) * (j : ZMod q))
def ramanujan (q : ℕ) (m : ℤ) : ℂ :=
  ∑ j ∈ (range q).filter (fun j => j.Coprime q), zeroFrequencyPhase q m j
theorem ramanujan_eq_unit_sum {q : ℕ} [NeZero q] (m : ℤ) (v : (ZMod q)ˣ) :
    ramanujan q m =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((m : ZMod q) * (↑((v * u)⁻¹) : ZMod q)) := by
  classical
  let E : (ZMod q)ˣ ≃ (ZMod q)ˣ := (Equiv.mulLeft v).trans (Equiv.inv _)
  have hE (u : (ZMod q)ˣ) : E u = (v * u)⁻¹ := rfl
  have hu (u : (ZMod q)ˣ) : ((u : ZMod q).val).Coprime q := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit
  have hmain : (∑ u : (ZMod q)ˣ,
      ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q))) = ramanujan q m := by
    unfold ramanujan
    refine sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
    · intro u _
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), hu u⟩
    · intro u _ w _ h
      exact Units.ext (ZMod.val_injective q h)
    · intro j hj
      have ha := (mem_filter.mp hj)
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime j q).mpr ha.2
      exact ⟨u, mem_univ _, by rw [hu, ZMod.val_cast_of_lt (mem_range.mp ha.1)]⟩
    · intro u _
      unfold zeroFrequencyPhase
      rw [dif_neg (NeZero.ne q), ZMod.natCast_zmod_val]
  apply hmain.symm.trans
  simpa only [hE] using
    (E.sum_comp (fun u => ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q)))).symm
private theorem moebius_coprime_indicator {q : ℕ} (hq : 0 < q) (j : ℕ) :
    (∑ d ∈ q.divisors, if d ∣ j then ((μ d : ℤ) : ℂ) else 0) =
      (if j.Coprime q then 1 else 0) := by
  have hg : q.gcd j ≠ 0 := (Nat.gcd_pos_of_pos_left j hq).ne'
  have he : q.divisors.filter (fun d => d ∣ j) = (q.gcd j).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, hg⟩, fun h => ⟨⟨h.1.1, hq.ne'⟩, h.1.2⟩⟩
  rw [← sum_filter, he]
  calc
    _ = ((μ : ArithmeticFunction ℂ) * ζ) (q.gcd j) := by
      rw [coe_mul_zeta_apply]
      simp only [intCoe_apply]
    _ = _ := by
      rw [coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      by_cases h : j.Coprime q
      · have hg1 : q.gcd j = 1 := Nat.coprime_comm.mp h
        simp only [if_pos hg1, if_pos h]
      · have hg1 : q.gcd j ≠ 1 := fun g => h (Nat.coprime_comm.mp g)
        simp only [if_neg hg1, if_neg h]
private theorem sum_phase_multiples {q d : ℕ} (hq : 0 < q) (hdq : d ∣ q) (m : ℤ) :
    (∑ j ∈ range q, if d ∣ j then zeroFrequencyPhase q m j else 0) =
      (if q/d ∣ m.natAbs then ((q/d : ℕ) : ℂ) else 0) := by
  obtain ⟨k, rfl⟩ := hdq
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) hq
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have : NeZero (d * k) := ⟨hq.ne'⟩
  rw [Nat.mul_div_cancel_left _ hd, ← sum_filter]
  let z : ℂ := ZMod.stdAddChar ((m : ZMod (d*k)) * (d : ZMod (d*k)))
  have hpower (j : ℕ) : zeroFrequencyPhase (d*k) m (d*j) = z^j := by
    unfold zeroFrequencyPhase
    rw [dif_neg hq.ne']
    dsimp only [z]
    rw [← AddChar.map_nsmul_eq_pow]
    simp only [Nat.cast_mul, nsmul_eq_mul]
    congr 1
    ring
  have hsum : (∑ j ∈ range k, z^j) =
      ∑ j ∈ (range (d*k)).filter (fun j => d ∣ j), zeroFrequencyPhase (d*k) m j := by
    refine sum_bij (fun j _ => d*j) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hd),
        dvd_mul_right _ _⟩
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hd h
    · intro i hi
      obtain ⟨j,rfl⟩ := (mem_filter.mp hi).2
      exact ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp (mem_filter.mp hi).1)),rfl⟩
    · intro j _
      exact (hpower j).symm
  rw [← hsum]
  have hz_1 : z = 1 ↔ k ∣ m.natAbs := by
    change (ZMod.stdAddChar ((m : ZMod (d*k)) * (d : ZMod (d*k))) = 1) ↔ _
    rw [← (ZMod.stdAddChar (N := d*k)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff, ← Int.cast_natCast d, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
    have hnat : k ∣ m.natAbs ↔ (k : ℤ) ∣ m := by
      simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a := (k : ℤ)) (b := m))
    rw [hnat]
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨t, mul_right_cancel₀ hdZ ?_⟩
      calc
        _ = ((d : ℤ) * (k : ℤ)) * t := ht
        _ = _ := by ring
    · rintro ⟨t,ht⟩
      exact ⟨t,by rw [ht]; ring⟩
  by_cases hk : k ∣ m.natAbs
  · simp [hk, hz_1.mpr hk]
  · rw [if_neg hk]
    have hp : z^k = 1 := by
      rw [← hpower, zeroFrequencyPhase, dif_neg hq.ne']
      simp
    have hgeom := geom_sum_mul z k
    rw [hp, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (fun h => hk (hz_1.mp h)))
theorem ramanujan_divisor_formula {q : ℕ} (hq : 0 < q) (m : ℤ) :
    ramanujan q m =
      ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) * (if q/d ∣ m.natAbs then ((q/d : ℕ) : ℂ) else 0) := by
  classical
  unfold ramanujan
  rw [sum_filter]
  calc
    _ = ∑ j ∈ range q, (∑ d ∈ q.divisors, if d ∣ j then ((μ d : ℤ) : ℂ) else 0) *
        zeroFrequencyPhase q m j := by
      apply sum_congr rfl
      intro j _
      rw [moebius_coprime_indicator hq]
      split_ifs <;> simp
    _ = ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) *
        (∑ j ∈ range q, if d ∣ j then zeroFrequencyPhase q m j else 0) := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro j _
      split_ifs <;> simp
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [sum_phase_multiples hq (Nat.dvd_of_mem_divisors hd)]
theorem ramanujan_norm_le_divisor_majorant {q : ℕ} (hq : 0 < q) {m : ℤ} (hm : m ≠ 0) :
    ‖ramanujan q m‖ ≤ ∑ r ∈ m.natAbs.divisors, if r ∣ q then (r : ℝ) else 0 := by
  rw [ramanujan_divisor_formula hq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ q.divisors, if q/d ∣ m.natAbs then ((q/d : ℕ) : ℝ) else 0 := by
      apply sum_le_sum
      intro d _
      by_cases h : q/d ∣ m.natAbs
      · simp only [if_pos h, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
        have hmub : |((μ d : ℤ) : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]
          exact_mod_cast (abs_moebius_le_one (n := d))
        exact (mul_le_mul_of_nonneg_right hmub (Nat.cast_nonneg _)).trans_eq (one_mul _)
      · simp [h]
    _ = ∑ d ∈ q.divisors, if d ∣ m.natAbs then (d : ℝ) else 0 :=
      Nat.sum_div_divisors q (fun d => if d ∣ m.natAbs then (d : ℝ) else 0)
    _ = _ := by
      rw [← sum_filter, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨⟨h.2, Int.natAbs_ne_zero.mpr hm⟩, h.1.1⟩,
        fun h => ⟨⟨h.2, hq.ne'⟩, h.1.1⟩⟩
end
end H1Head.Pascadi
end
/- H1APascadiW6 -/
section
open Finset
open scoped ComplexConjugate
namespace H1Head.Pascadi
noncomputable section
theorem sum_dvd_scaled_reciprocal_le
    (Q : Finset ℕ) {L U d : ℕ} (hL : 0 < L) (hQ : Q ⊆ Icc L U) :
    (∑ c ∈ Q, if d ∣ c then (d : ℝ)/(c : ℝ) else 0) ≤ (U : ℝ)/L := by
  by_cases hd : d = 0
  · simp only [hd, Nat.cast_zero, zero_div, ite_self, sum_const_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  rw [← sum_filter]
  let T := Q.filter (d ∣ ·)
  change (∑ c ∈ T, (d : ℝ)/(c : ℝ)) ≤ _
  have hcount : T.card ≤ U/d := by
    have hI : (Icc 1 (U/d)).card = U/d := by simp
    rw [← hI]
    refine card_le_card_of_injOn (fun c => c/d) ?_ ?_
    · intro c hc
      have htc : c ∈ T := hc
      have hmem := mem_filter.mp htc
      have hpos := hL.trans_le (mem_Icc.mp (hQ hmem.1)).1
      have hn : c/d ≠ 0 := by
        intro he
        have hz := Nat.div_mul_cancel hmem.2
        rw [he,zero_mul] at hz
        omega
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn,
        Nat.div_le_div_right (mem_Icc.mp (hQ hmem.1)).2⟩
    · intro c hc c' hc' he
      have htc : c ∈ T := hc
      have htc' : c' ∈ T := hc'
      change c/d = c'/d at he
      exact (Nat.div_mul_cancel (mem_filter.mp htc).2).symm.trans
        ((congrArg (fun n : ℕ => n*d) he).trans (Nat.div_mul_cancel (mem_filter.mp htc').2))
  have hmass : (T.card : ℝ)*(d : ℝ) ≤ U := by
    exact_mod_cast (Nat.mul_le_mul_right d hcount).trans (Nat.div_mul_le_self U d)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ ≤ ∑ _ ∈ T, (d : ℝ)/L := by
      apply sum_le_sum
      intro c hc
      have hLc := (mem_Icc.mp (hQ (mem_filter.mp hc).1)).1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL' (by exact_mod_cast hLc)
    _ = (T.card : ℝ)*(d/L) := by simp
    _ = ((T.card : ℝ)*d)/L := by rw [mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right hmass hL'.le
end
end H1Head.Pascadi
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_le_one (x : ℝ) : dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
theorem scaledDyadicCutoff_hasCompactSupport {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (scaledDyadicCutoff M) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (scaledDyadicCutoff_tsupport_subset hM)
def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
@[simp]
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
def scaledDyadicCutoffSchwartz (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))
theorem scaledDyadicCutoff_fourier {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (fun x ↦ (scaledDyadicCutoff M x : ℂ)) w =
      M • (𝓕 dyadicCutoffSchwartz) (M * w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : x / M * (M * w) = x * w := by
    field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x / M * (M * w))) •
        dyadicCutoffSchwartz (x / M) := by
      simp only [hphase, dyadicCutoffSchwartz_apply, scaledDyadicCutoff]
    _ = |M| • ∫ x : ℝ, Real.fourierChar (-(x * (M * w))) •
        dyadicCutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ ↦ Real.fourierChar (-(x * (M * w))) • dyadicCutoffSchwartz x) M
    _ = _ := by rw [abs_of_pos hM]
theorem schwartz_norm_le_rapidDecay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := by
  let B : ℝ := 2 ^ k *
    (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  change (1 + |x|) ^ k * ‖f x‖ ≤ B at h
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem scaledDyadicCutoffSchwartz_apply
    (M : ℝ) (hM : 0 < M) (x : ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x : ℂ) := rfl

theorem scaledDyadicCutoff_poisson_rescaled {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) =
      ∑' h : ℤ, (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
        fourier h (b / D : UnitAddCircle) := by
  have hMD : 0 < M / D := div_pos hM hD
  have hscale (z : ℤ) :
      (b / D + (z : ℝ)) / (M / D) = (b + D * z) / M := by
    field_simp
  convert (scaledDyadicCutoffSchwartz (M / D) hMD).tsum_eq_tsum_fourier (b / D)
      using 1
  · apply tsum_congr
    intro z
    simp only [scaledDyadicCutoffSchwartz_apply, scaledDyadicCutoff, hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v : ℂ ↦ v * fourier h (b / D : UnitAddCircle))
      (scaledDyadicCutoff_fourier hMD h).symm
theorem poisson_decay_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := by
  have hA : 0 < 1 + t * (n : ℝ) := by positivity
  have hB : 0 < 1 + t * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ t / ((1 + t * n) * (1 + t * (n + 1))) := by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _ = _ := by field_simp; ring
theorem poisson_decay_sum_range_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n : ℝ) + 1))) :=
      Finset.sum_le_sum (fun n _ ↦ poisson_decay_step ht n)
    _ = 1 - 1 / (1 + t * (N : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, div_one]
        using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (1 + t * (n : ℝ))) N
    _ ≤ 1 := sub_le_self _ (by positivity)
theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2
theorem poissonNonzeroDecay_summable_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2
  have ha : Summable a := poisson_decay_summable_nat ht
  have hbound : (∑' n : ℕ, a n) ≤ 1 := poisson_decay_tsum_nat_le ht
  have hnat (n : ℕ) : poissonNonzeroDecay t ((n : ℤ) + 1) = a n := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [poissonNonzeroDecay, hn, abs_mul, abs_of_pos ht,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), a]
  have hneg (n : ℕ) : poissonNonzeroDecay t (-((n : ℤ) + 1)) = a n := by
    simpa only [poissonNonzeroDecay, neg_eq_zero, Int.cast_neg, mul_neg, abs_neg]
      using hnat n
  have hpos : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (n : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
  have hminus : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (-((n : ℤ) + 1))) := by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus, tsum_eq_zero_add']
  · simp only [Nat.cast_zero, show poissonNonzeroDecay t 0 = 0 from rfl,
      zero_add, Nat.cast_add, Nat.cast_one, hnat, hneg]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)
theorem dyadicCutoffPoissonRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) ∧
        ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 2
  refine ⟨2 * C, by positivity, fun t ht x ↦ ?_⟩
  obtain ⟨hmajor, hsum⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) :
      ‖dyadicCutoffPoissonRemainder t x h‖ ≤ C * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, hh]
    · simp only [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, if_neg hh,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one]
      calc
        _ ≤ t * (C / (1 + |t * h|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = _ := by ring
  have hnorm : Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC.le
    _ = 2 * C := by ring
theorem scaledDyadicCutoff_poisson_mainTerm {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
        (M / D) • (𝓕 dyadicCutoffSchwartz) 0 =
      ∑' h : ℤ, dyadicCutoffPoissonRemainder (M / D) (b / D) h := by
  obtain ⟨C, _, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  have hr := (hbound (M / D) (div_pos hM hD) (b / D)).1.of_norm
  let f : ℤ → ℂ := fun h ↦
    (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
      fourier h (b / D : UnitAddCircle)
  have hs : Summable (Function.update f 0 0) := by
    apply hr.congr
    intro h
    by_cases hh : h = 0 <;>
      simp [f, dyadicCutoffPoissonRemainder, hh]
  have heq := Summable.tsum_eq_add_tsum_ite' (f := f) 0 hs
  rw [scaledDyadicCutoff_poisson_rescaled hM hD]
  change (∑' h : ℤ, f h) - _ = _
  rw [heq]
  simp only [f, Int.cast_zero, mul_zero, fourier_zero, mul_one,
    add_sub_cancel_left, dyadicCutoffPoissonRemainder]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1S1Poisson -/
section
open Finset
open scoped BigOperators FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Spectrum
noncomputable section
def bfiPoissonWeight (D c : ℝ) (j : ℤ) : ℂ :=
  (D / c) • (𝓕 dyadicCutoffSchwartz) ((D / c) * j)
theorem bfiS1_fourierCoefficient {c : ℕ} [NeZero c] (r : (ZMod c)ˣ) (j n : ℤ) :
    (∑ u : (ZMod c)ˣ, ZMod.stdAddChar ((j : ZMod c)*(u : ZMod c)) *
      ZMod.stdAddChar ((n : ZMod c)*(↑((r*u)⁻¹) : ZMod c))) =
      completeKloosterman c ((j : ZMod c)*(↑r⁻¹ : ZMod c)) n := by
  rw [completeKloosterman_eq_sum_units]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft r).symm
  intro v
  obtain ⟨u, rfl⟩ := (Equiv.mulLeft r).surjective v
  rw [(Equiv.mulLeft r).symm_apply_apply u]
  change ZMod.stdAddChar ((j : ZMod c)*(↑r⁻¹ : ZMod c) * ((r*u : (ZMod c)ˣ) : ZMod c) +
      (n : ZMod c)*(↑((r*u)⁻¹) : ZMod c)) = _
  rw [AddChar.map_add_eq_mul, Units.val_mul, mul_assoc (j : ZMod c),
    ← mul_assoc (↑r⁻¹ : ZMod c), ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
end
end H1Spectrum
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoissonTail -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicPoissonTail (t x : ℝ) (H : ℕ) (h : ℤ) : ℂ :=
  if h.natAbs ≤ H then 0 else dyadicCutoffPoissonRemainder t x h
theorem dyadicPoissonTail_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ H : ℕ,
      Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) ∧
        ‖∑' h : ℤ, dyadicPoissonTail t x H h‖ ≤ C / (1 + t * H) ^ k := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k + 2)
  refine ⟨2 * C, by positivity, fun t ht x H ↦ ?_⟩
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hp (h : ℤ) :
      ‖dyadicPoissonTail t x H h‖ ≤
        (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ H
    · simp only [dyadicPoissonTail, if_pos hh, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne : h ≠ 0 := by intro hz; subst h; simp at hh
      have hH : (H : ℝ) ≤ |(h : ℝ)| := by
        have hi : (H : ℤ) ≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase : 1 + t * (H : ℝ) ≤ 1 + |t * (h : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : (1 + t * (H : ℝ)) ^ k ≤ (1 + |t * (h : ℝ)|) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [dyadicPoissonTail, if_neg hh, dyadicCutoffPoissonRemainder,
        if_neg hne, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one, poissonNonzeroDecay]
      calc
        _ ≤ t * (C / (1 + |t * (h : ℝ)|) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = (C * t / (1 + |t * (h : ℝ)|) ^ 2) /
            (1 + |t * (h : ℝ)|) ^ k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C * t / (1 + |t * (h : ℝ)|) ^ 2) / (1 + t * H) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by ring
  have hn : Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) :=
    (hs.mul_left (C / (1 + t * H) ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hp
  refine ⟨hn, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hp (hs.mul_left _)
    _ = (C / (1 + t * H) ^ k) * ∑' h : ℤ, poissonNonzeroDecay t h :=
      tsum_mul_left
    _ ≤ (C / (1 + t * H) ^ k) * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring
theorem dyadicPoissonRemainder_eq_truncation {t : ℝ} (ht : 0 < t)
    (x : ℝ) (H : ℕ) :
    (∑' h : ℤ, dyadicCutoffPoissonRemainder t x h) =
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, dyadicCutoffPoissonRemainder t x h) +
        ∑' h : ℤ, dyadicPoissonTail t x H h := by
  classical
  let g : ℤ → ℂ := fun h ↦
    if h ∈ Finset.Icc (-(H : ℤ)) H then dyadicCutoffPoissonRemainder t x h else 0
  have hmem (h : ℤ) : h ∈ Finset.Icc (-(H : ℤ)) H ↔ h.natAbs ≤ H := by
    rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : h.natAbs ≤ H ↔ h.natAbs ≤ H)
  have hg : Summable g := summable_of_ne_finset_zero
    (s := Finset.Icc (-(H : ℤ)) H) (fun h hh ↦ by simp only [g, if_neg hh])
  obtain ⟨C, _, htail⟩ := dyadicPoissonTail_uniform 0
  have hr := (htail t ht x H).1.of_norm
  have he : dyadicCutoffPoissonRemainder t x =
      fun h ↦ g h + dyadicPoissonTail t x H h := by
    funext h
    by_cases hh : h.natAbs ≤ H <;> simp [g, hmem, dyadicPoissonTail, hh]
  calc
    _ = ∑' h : ℤ, (g h + dyadicPoissonTail t x H h) := congrArg tsum he
    _ = (∑' h : ℤ, g h) + ∑' h : ℤ, dyadicPoissonTail t x H h := hg.tsum_add hr
    _ = _ := by
      congr 1
      rw [tsum_eq_sum (s := Finset.Icc (-(H : ℤ)) H)
        (fun h hh ↦ by simp only [g, if_neg hh])]
      apply Finset.sum_congr rfl
      intro h hh
      simp only [g, if_pos hh]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhase -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def wPhaseInverse (n m : ℕ) : ℤ := n.gcdA m
theorem wPhaseInverse_spec {n m : ℕ} (h : n.Coprime m) :
    Int.ModEq m ((n : ℤ) * wPhaseInverse n m) 1 := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨n.gcdB m, ?_⟩
  have hb := Nat.gcd_eq_gcd_ab n m
  rw [h.gcd_eq_one, Nat.cast_one] at hb
  dsimp [wPhaseInverse]
  linarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSquare -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ComplexConjugate FourierTransform
namespace H1LowTail
def fouvrySmallFactorProductPhase (b r : ℕ) (key : (ℕ × ℕ) × ℤ) : ℂ :=
  if (b*key.1.1).Coprime (r*key.1.2) then
    fourier 1 (((key.2 : ℝ)*(wPhaseInverse (b*key.1.1) (r*key.1.2) : ℝ)/
      ((r : ℝ)*key.1.2) : ℝ) : UnitAddCircle)
  else 0
end H1LowTail
end
end
/- H1AWuLiZeroAverage -/
section
open Finset
namespace H1AWu
theorem sum_scaled_dvd_mul_reciprocal_le
    (Q : Finset ℕ) {L U d : ℕ} (hL : 0 < L) (hQ : Q ⊆ Icc L U) (hd : 0 < d)
    (s : ℕ) :
    (∑ c ∈ Q, if d ∣ c*s then (d : ℝ)/(c : ℝ) else 0) ≤
      ((U : ℝ)/L)*(d.gcd s : ℝ) := by
  let g := d.gcd s
  let d₀ := d/g
  let s₀ := s/g
  have hg : g ≠ 0 := Nat.gcd_ne_zero_left hd.ne'
  have hd₀ : d₀*g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d s)
  have hs₀ : s₀*g = s := Nat.div_mul_cancel (Nat.gcd_dvd_right d s)
  have hc : d₀.Coprime s₀ := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg)
  have hRed (c : ℕ) : d ∣ c*s ↔ d₀ ∣ c := calc
    d ∣ c*s ↔ d₀*g ∣ (c*s₀)*g := by rw [hd₀,mul_assoc,hs₀]
    _ ↔ d₀ ∣ c*s₀ := mul_dvd_mul_iff_right hg
    _ ↔ d₀ ∣ c := ⟨hc.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  have hCast : (d : ℝ) = (g : ℝ)*(d₀ : ℝ) := by
    exact_mod_cast (hd₀.symm.trans (mul_comm d₀ g))
  calc
    _ = (g : ℝ)*∑ c ∈ Q, if d₀ ∣ c then (d₀ : ℝ)/(c : ℝ) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro c _
      by_cases hh : d₀ ∣ c
      · rw [if_pos ((hRed c).2 hh),if_pos hh,hCast,mul_div_assoc]
      · have hu : ¬ d ∣ c*s := fun h => hh ((hRed c).1 h)
        simp only [if_neg hu,if_neg hh,mul_zero]
    _ ≤ (g : ℝ)*((U : ℝ)/L) := mul_le_mul_of_nonneg_left
      (H1Head.Pascadi.sum_dvd_scaled_reciprocal_le (d := d₀) Q hL hQ)
      (Nat.cast_nonneg _)
    _ = _ := mul_comm ..
theorem sum_norm_ramanujan_fixed_factor_div_le (Q : Finset ℕ) {L U s : ℕ}
    (hL : 0 < L) (hs : 0 < s) (hQ : Q ⊆ Icc L U) {y : ℤ} (hy : y ≠ 0) :
    (∑ c ∈ Q, ‖H1Head.Pascadi.ramanujan (c*s) y‖/(c : ℝ)) ≤
      ((U : ℝ)/L)*∑ d ∈ y.natAbs.divisors, (d.gcd s : ℝ) := by
  calc
    _ ≤ ∑ c ∈ Q, ∑ d ∈ y.natAbs.divisors, if d ∣ c*s then (d : ℝ)/(c : ℝ) else 0 := by
      apply sum_le_sum
      intro c hc
      have hc' := hL.trans_le (mem_Icc.mp (hQ hc)).1
      apply (div_le_div_of_nonneg_right
        (H1Head.Pascadi.ramanujan_norm_le_divisor_majorant (Nat.mul_pos hc' hs) hy)
        (Nat.cast_nonneg _)).trans
      rw [div_eq_mul_inv, sum_mul]
      apply le_of_eq
      apply sum_congr rfl
      intro d _
      by_cases h : d ∣ c*s <;> simp [h,div_eq_mul_inv]
    _ = ∑ d ∈ y.natAbs.divisors, ∑ c ∈ Q, if d ∣ c*s then (d : ℝ)/(c : ℝ) else 0 := by
      rw [sum_comm]
    _ ≤ ∑ d ∈ y.natAbs.divisors, ((U : ℝ)/L)*(d.gcd s : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd' : 0 < d := Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.mp hd).1 (Int.natAbs_pos.mpr hy)
      exact sum_scaled_dvd_mul_reciprocal_le Q hL hQ hd' s
    _ = _ := (mul_sum ..).symm
theorem sum_norm_ramanujan_fixed_factor_div_le_gcd (Q : Finset ℕ) {L U s : ℕ}
    (hL : 0 < L) (hs : 0 < s) (hQ : Q ⊆ Icc L U) {y : ℤ} (hy : y ≠ 0) :
    (∑ c ∈ Q, ‖H1Head.Pascadi.ramanujan (c*s) y‖/(c : ℝ)) ≤
      ((U : ℝ)/L)*(y.natAbs.divisors.card : ℝ)*(y.natAbs.gcd s : ℝ) := by
  apply (sum_norm_ramanujan_fixed_factor_div_le Q hL hs hQ hy).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ y.natAbs.divisors, (y.natAbs.gcd s : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hDvd := Nat.dvd_gcd
        ((Nat.gcd_dvd_left d s).trans (Nat.mem_divisors.mp hd).1) (Nat.gcd_dvd_right d s)
      exact_mod_cast Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Int.natAbs_ne_zero.mpr hy))) hDvd
    _ = _ := by simp
end H1AWu
end
/- H1BTypeIIFullLevelWuLiSmallFactorPoissonZero -/
section
noncomputable section
open Finset H1Head.Pascadi H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform
namespace H1LowTail
private theorem fouvrySmallFactor_levelUnit_inv {u q : ℕ} [NeZero q] (hu : u.Coprime q) :
    (↑(ZMod.unitOfCoprime u hu)⁻¹ : ZMod q) = (wPhaseInverse u q : ZMod q) := by
  rw [← ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime]
  apply ZMod.inv_eq_of_mul_eq_one
  have he := (ZMod.intCast_eq_intCast_iff ((u : ℤ)*wPhaseInverse u q) 1 q).mpr
    (wPhaseInverse_spec hu)
  simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_one] using he
theorem fouvrySmallFactor_completeKloosterman_level_unit {q u : ℕ} [NeZero q]
    (hu : u.Coprime q) (j ℓ : ℤ) :
    completeKloosterman q (j : ZMod q) (ℓ*wPhaseInverse u q) =
      completeKloosterman q ((j : ZMod q)*(u : ZMod q)⁻¹) ℓ := by
  let v := ZMod.unitOfCoprime u hu
  have hV : (↑v⁻¹ : ZMod q) = (wPhaseInverse u q : ZMod q) :=
    fouvrySmallFactor_levelUnit_inv hu
  have hAct : (↑v⁻¹ : ZMod q) = (u : ZMod q)⁻¹ := by
    rw [← ZMod.inv_coe_unit,show (v : ZMod q) = u from rfl]
  have hInv : (↑v⁻¹ : ZMod q)*(v : ZMod q) = 1 := by
    rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
  rw [← hAct,completeKloosterman_eq_sum_units,completeKloosterman_eq_sum_units]
  apply Fintype.sum_equiv (Equiv.mulLeft v)
  intro z
  change ZMod.stdAddChar ((j : ZMod q)*(z : ZMod q) +
    ((ℓ*wPhaseInverse u q : ℤ) : ZMod q)*(↑z⁻¹ : ZMod q)) =
      ZMod.stdAddChar (((j : ZMod q)*(↑v⁻¹ : ZMod q))*((v*z : (ZMod q)ˣ) : ZMod q) +
        (ℓ : ZMod q)*(↑((v*z)⁻¹) : ZMod q))
  simp only [Int.cast_mul,← hV,mul_inv_rev,Units.val_mul]
  congr 1
  calc
    _ = (j : ZMod q)*(z : ZMod q) + (ℓ : ZMod q)*((↑z⁻¹ : ZMod q)*(↑v⁻¹ : ZMod q)) := by ring
    _ = _ := by
      rw [show ((j : ZMod q)*(↑v⁻¹ : ZMod q))*((v : ZMod q)*(z : ZMod q)) =
        (j : ZMod q)*((↑v⁻¹ : ZMod q)*(v : ZMod q))*(z : ZMod q) by ring,hInv,mul_one]
theorem fouvrySmallFactor_poissonZero_eq (d r : ℕ) (key : (ℕ × ℕ) × ℤ)
    [NeZero (r*key.1.2)] (D : ℝ) :
    let q := r*key.1.2
    let u := d*key.1.1
    (if u.Coprime q then
      ((D/(q : ℝ)) • (𝓕 dyadicCutoffSchwartz) 0) *
        completeKloosterman q 0 (key.2*wPhaseInverse u q)
    else 0) = if u.Coprime q then
      ((D : ℂ)*(𝓕 dyadicCutoffSchwartz) 0)*ramanujan q key.2/(q : ℂ)
    else 0 := by
  intro q u
  by_cases hu : u.Coprime q
  · have hK : completeKloosterman q 0 (key.2*wPhaseInverse u q) = ramanujan q key.2 := by
      have h := fouvrySmallFactor_completeKloosterman_level_unit hu 0 key.2
      simp only [Int.cast_zero,zero_mul] at h
      rw [h,completeKloosterman_eq_sum_units,ramanujan_eq_unit_sum key.2 (1 : (ZMod q)ˣ)]
      simp only [zero_mul,zero_add,one_mul]
    rw [if_pos hu,if_pos hu,hK]
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  · rw [if_neg hu,if_neg hu]
theorem norm_fouvrySmallFactor_poissonZero_sum_le (R : Finset ℕ) {L U s : ℕ}
    (hL : 0 < L) (hs : 0 < s) (hR : R ⊆ Icc L U) (u : ℕ) {ℓ : ℤ} (hℓ : ℓ ≠ 0)
    (w : ℕ → ℂ) (hw : ∀ r ∈ R, ‖w r‖ ≤ 1) (F : ℂ) :
    ‖∑ r ∈ R, w r*(if u.Coprime (r*s) then F*ramanujan (r*s) ℓ/(↑(r*s) : ℂ) else 0)‖ ≤
      ‖F‖*((U : ℝ)/L)*(ℓ.natAbs.divisors.card : ℝ) := by
  have hTerm (r : ℕ) (hr : r ∈ R) :
      ‖w r*(if u.Coprime (r*s) then F*ramanujan (r*s) ℓ/(↑(r*s) : ℂ) else 0)‖ ≤
        (‖F‖/(s : ℝ))*(‖ramanujan (r*s) ℓ‖/(r : ℝ)) := by
    by_cases hu : u.Coprime (r*s)
    · have hr₀ : 0 < (r : ℝ) := Nat.cast_pos.mpr (hL.trans_le (mem_Icc.mp (hR hr)).1)
      have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
      simp only [if_pos hu,norm_mul,norm_div,Complex.norm_natCast,Nat.cast_mul]
      calc
        _ ≤ 1*(‖F‖*‖ramanujan (r*s) ℓ‖/((r : ℝ)*s)) :=
          mul_le_mul_of_nonneg_right (hw r hr) (by positivity)
        _ = _ := by field_simp [hr₀.ne',hs₀.ne']
    · simp only [if_neg hu,mul_zero,norm_zero]
      positivity
  calc
    _ ≤ ∑ r ∈ R, (‖F‖/(s : ℝ))*(‖ramanujan (r*s) ℓ‖/(r : ℝ)) :=
      (norm_sum_le _ _).trans (sum_le_sum hTerm)
    _ = (‖F‖/(s : ℝ))*∑ r ∈ R, ‖ramanujan (r*s) ℓ‖/(r : ℝ) :=
      (mul_sum ..).symm
    _ ≤ (‖F‖/(s : ℝ))*(((U : ℝ)/L)*(ℓ.natAbs.divisors.card : ℝ)*(ℓ.natAbs.gcd s : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_norm_ramanujan_fixed_factor_div_le_gcd R hL hs hR hℓ)
        (by positivity)
    _ ≤ (‖F‖/(s : ℝ))*(((U : ℝ)/L)*(ℓ.natAbs.divisors.card : ℝ)*(s : ℝ)) := by
      gcongr
      exact_mod_cast Nat.gcd_le_right ℓ.natAbs hs
    _ = _ := by field_simp [(Nat.cast_pos.mpr hs : (0 : ℝ) < s).ne']
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorCusp -/
section
noncomputable section
open Finset Real MeasureTheory Set H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform ComplexConjugate InnerProductSpace
namespace H1LowTail
def fouvrySmallFactorCompletedFrequency (u q : ℕ) (D : ℝ) (j ℓ : ℤ) : ℂ :=
  if hq : 0 < q then
    letI : NeZero q := ⟨hq.ne'⟩
    ((D/(q:ℝ)) • (𝓕 dyadicCutoffSchwartz) ((D/(q:ℝ))*j)) *
      completeKloosterman q (j : ZMod q) (ℓ*wPhaseInverse u q)
  else 0
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorAbelReturn -/
section
noncomputable section
open Finset MeasureTheory Real Set H1Spectrum H1.ShortC2 H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff FourierTransform
namespace H1LowTail
def fouvrySmallFactorPoissonRow {u s : ℕ} (K : ℕ) (w : ℝ → ℂ) (C D : ℝ) (j ℓ : ℤ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 (K/s), w ((r:ℝ)/C) * (if u.Coprime (r*s) then
    fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSignedReturn -/
section
section
noncomputable section
open Finset Real H1.ShortC2
open scoped ContDiff
namespace H1LowTail
def fouvrySmallFactorNonzero (M : ℕ) := (Icc (-(M:ℤ)) (M:ℤ)).erase 0
end H1LowTail
end
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSmoothing -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff FourierTransform
namespace H1LowTail
def fouvrySmallFactorLeft (C : ℝ) := ⌈C/2⌉₊
def fouvrySmallFactorRight (C : ℝ) := ⌊3*C⌋₊
theorem fouvrySmallFactor_dyadic_support (u : ℝ) (hu : u ∉ Set.Icc (1/2:ℝ) 3) :
    dyadicCutoff u = 0 := by
  by_contra h
  exact hu (dyadicCutoff_tsupport_subset (subset_closure
    (show u ∈ Function.support dyadicCutoff from h)))
theorem fouvrySmallFactor_endpoints {C : ℝ} (hC : 1 ≤ C) :
    let l := fouvrySmallFactorLeft C
    let b := fouvrySmallFactorRight C
    0 < l ∧ l ≤ b ∧ C/2 ≤ (l:ℝ) ∧ (b:ℝ) ≤ 3*C ∧ (b:ℝ)/l ≤ 6 := by
  intro l b
  have hC₀ := zero_lt_one.trans_le hC
  have hleft : C/2 ≤ (l:ℝ) := Nat.le_ceil _
  have hright : (b:ℝ) ≤ 3*C := Nat.floor_le (by positivity)
  have hl₀ : 0 < (l:ℝ) := lt_of_lt_of_le (by positivity) hleft
  refine ⟨Nat.cast_pos.mp hl₀,Nat.le_floor ?_,hleft,hright,(div_le_iff₀ hl₀).mpr ?_⟩
  · have hlt : (l:ℝ) < C/2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt,hC]
  · linarith only [hleft,hright]
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchTranslate -/
section
noncomputable section
open Finset Real H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1Tail
def chenTranslateSupport (M W : ℝ) := Finset.Icc 0 ⌈W+3*M⌉₊
theorem chenTranslate_mem {M W : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M ((m:ℝ)-W) ≠ 0) : m ∈ chenTranslateSupport M W := by
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.cast_le.mp (le_trans (by linarith only [h] : (m:ℝ) ≤ W+3*M) (Nat.le_ceil _))⟩
theorem chenTranslate_tsum
    {M W : ℝ} (hM : 0 < M) (hW : 0 ≤ W)
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ chenTranslateSupport M W, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M ((m:ℝ)-W) : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M (((a : ℝ) + q * z)-W) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun m ↦
    if Int.ModEq q (m : ℤ) a then (scaledDyadicCutoff M ((m:ℝ)-W) : ℂ) else 0
  let g : ℤ → ℂ := fun z ↦ (scaledDyadicCutoff M (((a : ℝ) + q * z)-W) : ℂ)
  have hnonneg (z : Function.support g) : 0 ≤ a + (q : ℤ) * z.val := by
    have hz : scaledDyadicCutoff M (((a : ℝ) + q * z.val)-W) ≠ 0 := by
      simpa only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using z.property
    have hp := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
    have hp' : (0 : ℝ) ≤ a + (q : ℝ) * z.val := by linarith
    exact_mod_cast hp'
  let i : Function.support g → ℕ := fun z ↦ (a + (q : ℤ) * z.val).toNat
  have hcast (z : Function.support g) : (i z : ℤ) = a + (q : ℤ) * z.val :=
    Int.toNat_of_nonneg (hnonneg z)
  have hi : Function.Injective i := by
    intro z z' h
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hcast, hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel he)
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : Int.ModEq q (m : ℤ) a ∧ scaledDyadicCutoff M ((m:ℝ)-W) ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff,
        Complex.ofReal_eq_zero, Classical.not_imp] using hm
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he : a + (q : ℤ) * z = m := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = m := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [Function.mem_support, g, heR, ne_eq, Complex.ofReal_eq_zero] using hm'.2
    refine ⟨⟨z, hg⟩, ?_⟩
    simp only [i, he, Int.toNat_natCast]
  have hfg (z : Function.support g) : f (i z) = g z := by
    have hc : Int.ModEq q (i z : ℤ) a := by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by ring⟩
    have hr : (i z : ℝ) = (a : ℝ) + (q : ℝ) * z.val := by
      exact_mod_cast hcast z
    simp only [f, hc, if_pos, hr, g]
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw : scaledDyadicCutoff M ((m:ℝ)-W) = 0 := by
        by_contra hw
        exact hm (chenTranslate_mem hM m hw)
      simp [f, hw]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hfg
def chenTranslateRow (c : ℕ) [NeZero c] (D W : ℝ) (r : (ZMod c)ˣ) (n : ℤ) : ℂ :=
  ∑ u : (ZMod c)ˣ,
    (∑ d ∈ chenTranslateSupport D W, if Int.ModEq c (d : ℤ) ((u : ZMod c).val : ℤ)
      then (scaledDyadicCutoff D ((d:ℝ)-W) : ℂ) else 0) *
        ZMod.stdAddChar ((n : ZMod c) * (↑((r*u)⁻¹) : ZMod c))
theorem chenTranslateRow_eq_original {c : ℕ} [NeZero c] (D W : ℝ) (r : (ZMod c)ˣ) (n : ℤ) :
    chenTranslateRow c D W r n = ∑ d ∈ chenTranslateSupport D W,
      if d.Coprime c then
        (scaledDyadicCutoff D ((d:ℝ)-W) : ℂ) * ZMod.stdAddChar ((n : ZMod c)*((r : ZMod c)*(d : ZMod c))⁻¹)
      else 0 := by
  classical
  have hcond (d : ℕ) (u : (ZMod c)ˣ) : Int.ModEq c (d : ℤ) ((u : ZMod c).val : ℤ) ↔
      (d : ZMod c) = (u : ZMod c) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  unfold chenTranslateRow
  simp_rw [sum_mul, ite_mul, zero_mul, hcond]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.Coprime c
  · rw [if_pos hd]
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d c).2 hd
    rw [sum_eq_single u]
    · rw [if_pos hu.symm, ← hu, ← Units.val_mul, ZMod.inv_coe_unit]
    · intro v _ hv
      exact if_neg (fun he => hv (Units.ext (he.symm.trans hu.symm)))
    · simp
  · rw [if_neg hd]
    exact sum_eq_zero fun u _ => if_neg (fun hu => hd ((ZMod.isUnit_iff_coprime d c).1 ⟨u, hu.symm⟩))
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchTranslateTail -/
section
noncomputable section
open Finset Real H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1Tail
private theorem tail_fourier_residue {c : ℕ} [NeZero c] (a : ZMod c) (j : ℤ) :
    fourier j (((a.val:ℝ)/(c:ℝ)):UnitAddCircle) = ZMod.stdAddChar ((j:ZMod c)*a) := by
  have ha : ((a.val:ℤ):ZMod c) = a := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [fourier_coe_apply]
  conv_rhs => rw [← ha,← Int.cast_mul,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring
theorem chenTranslateRow_error (A : ℕ) :
    ∃ C > (0:ℝ), ∀ {c : ℕ} [NeZero c] {D W : ℝ} (hD : 0 < D) (hW : 0 ≤ W)
      (r : (ZMod c)ˣ) (n : ℤ) (J : ℕ),
      ‖chenTranslateRow c D W r n-∑ j ∈ Finset.Icc (-(J:ℤ)) (J:ℤ),
        fourier j (((-W/(c:ℝ)):ℝ):UnitAddCircle)*bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n‖ ≤
        C*(c:ℝ)/(1+(D/c)*(J:ℝ))^A := by
  obtain ⟨C,hC,hBound⟩ := dyadicPoissonTail_uniform A
  refine ⟨C,hC,?_⟩
  intro c hc D W hD hW r n J
  let t := D/(c:ℝ)
  let S := Finset.Icc (-(J:ℤ)) (J:ℤ)
  let e (u : (ZMod c)ˣ) := ZMod.stdAddChar ((n:ZMod c)*(↑((r*u)⁻¹):ZMod c))
  let x (u : (ZMod c)ˣ) := (((u:ZMod c).val:ℝ)-W)/(c:ℝ)
  let F (u : (ZMod c)ˣ) (j : ℤ) := bfiPoissonWeight D c j * fourier j (x u:UnitAddCircle)
  let E (u : (ZMod c)ˣ) := ∑' j : ℤ, dyadicPoissonTail t (x u) J j
  have hc₀ : (0:ℝ) < c := Nat.cast_pos.2 (NeZero.pos c)
  have ht : 0 < t := div_pos hD hc₀
  have hS : (0:ℤ) ∈ S := mem_Icc.2 ⟨neg_nonpos.2 (Int.natCast_nonneg _),Int.natCast_nonneg _⟩
  have hTerms (u : (ZMod c)ˣ) :
      (∑ m ∈ chenTranslateSupport D W, if Int.ModEq c (m:ℤ) ((u:ZMod c).val:ℤ)
        then (scaledDyadicCutoff D ((m:ℝ)-W):ℂ) else 0) = (∑ j ∈ S, F u j)+E u := by
    rw [chenTranslate_tsum hD hW (NeZero.pos c)]
    have h := scaledDyadicCutoff_poisson_mainTerm hD hc₀ (((u:ZMod c).val:ℝ)-W)
    have hZero : bfiPoissonWeight D c 0 = (D/(c:ℝ)) • (𝓕 dyadicCutoffSchwartz) 0 := by simp [bfiPoissonWeight]
    rw [← hZero] at h
    simp only [Int.cast_natCast,show ∀ z : ℤ, ((u:ZMod c).val:ℝ)+c*z-W = ((u:ZMod c).val:ℝ)-W+c*z from fun _ => by ring]
    change (∑' z : ℤ,(scaledDyadicCutoff D (((u:ZMod c).val:ℝ)-W+(c:ℝ)*z):ℂ))-bfiPoissonWeight D c 0 =
      ∑' j : ℤ, dyadicCutoffPoissonRemainder t (x u) j at h
    rw [dyadicPoissonRemainder_eq_truncation ht (x u) J] at h
    have hSum : (∑ j ∈ S, dyadicCutoffPoissonRemainder t (x u) j) =
        (∑ j ∈ S,F u j)-bfiPoissonWeight D c 0 := by
      have hEq (j : ℤ) : dyadicCutoffPoissonRemainder t (x u) j =
          F u j - if j = 0 then bfiPoissonWeight D c 0 else 0 := by
        by_cases hj : j = 0 <;> simp [dyadicCutoffPoissonRemainder,F,bfiPoissonWeight,hj,t]
      simp_rw [hEq,sum_sub_distrib,sum_ite_eq',hS,if_true]
    rw [hSum] at h
    dsimp only [E]
    exact (eq_add_of_sub_eq h).trans (by ring)
  have hFinite : (∑ u : (ZMod c)ˣ,(∑ j ∈ S,F u j)*e u) =
      ∑ j ∈ S,fourier j (((-W/(c:ℝ)):ℝ):UnitAddCircle)*bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n := by
    simp only [Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← bfiS1_fourierCoefficient r j n,mul_sum]
    apply sum_congr rfl
    intro u _
    have he : fourier j (x u:UnitAddCircle) =
        fourier j (((-W/(c:ℝ)):ℝ):UnitAddCircle)*ZMod.stdAddChar ((j:ZMod c)*(u:ZMod c)) := by
      rw [← tail_fourier_residue (u:ZMod c) j,show x u = -W/(c:ℝ)+((u:ZMod c).val:ℝ)/c by
        unfold x; ring,AddCircle.coe_add]
      simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
    simp only [F,e,he]
    ring
  have hRow : chenTranslateRow c D W r n =
      (∑ j ∈ S,fourier j (((-W/(c:ℝ)):ℝ):UnitAddCircle)*bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n)+
      ∑ u : (ZMod c)ˣ,E u*e u := by
    simp only [chenTranslateRow,hTerms]
    change (∑ u : (ZMod c)ˣ,((∑ j ∈ S,F u j)+E u)*e u) = _
    simp only [add_mul,sum_add_distrib,hFinite]
  change ‖chenTranslateRow c D W r n-∑ j ∈ S,fourier j (((-W/(c:ℝ)):ℝ):UnitAddCircle)*bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n‖ ≤ _
  rw [hRow,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _u : (ZMod c)ˣ,C/(1+t*J)^A := by
      apply sum_le_sum
      intro u _
      rw [norm_mul,show ‖e u‖ = 1 from Circle.norm_coe _,mul_one]
      exact (hBound t ht (x u) J).2
    _ ≤ (c:ℝ)*(C/(1+t*J)^A) := by
      rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le c) (by positivity)
    _ = _ := by dsimp only [t]; ring
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchTranslateInverse -/
section
noncomputable section
open Finset H1Spectrum H1Head.Pascadi
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
open H1LowTail
namespace H1Tail
theorem chenTranslate_inverse_error (A : ℕ) :
    ∃ C > (0:ℝ), ∀ {u r s : ℕ} (hr : 0 < r) (hs : 0 < s)
      {D W : ℝ} (hD : 0 < D) (hW : 0 ≤ W) (ℓ : ℤ) (J : ℕ),
      ‖(∑ k ∈ chenTranslateSupport D W, (scaledDyadicCutoff D ((k:ℝ)-W):ℂ) *
          fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ)) -
        (if u.Coprime (r*s) then ∑ j ∈ Icc (-(J:ℤ)) (J:ℤ),
          fourier j (((-W/((r*s:ℕ):ℝ)):ℝ):UnitAddCircle) * fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0)‖ ≤
        C*((r*s:ℕ):ℝ)/(1+(D/((r*s:ℕ):ℝ))*(J:ℝ))^A := by
  obtain ⟨C,hC,hBound⟩ := chenTranslateRow_error A
  refine ⟨C,hC,?_⟩
  intro u r s hr hs D W hD hW ℓ J
  let q := r*s
  have hq : 0 < q := Nat.mul_pos hr hs
  have : NeZero q := ⟨hq.ne'⟩
  by_cases hu : u.Coprime q
  · let U := ZMod.unitOfCoprime u hu
    have hU : (U:ZMod q) = (u:ZMod q) := rfl
    have hUinv : (↑U⁻¹:ZMod q) = (u:ZMod q)⁻¹ := by rw [← ZMod.inv_coe_unit,hU]
    have hf (z : ℤ) :
        fourier 1 ((((z:ℝ)/(q:ℝ)):ℝ):UnitAddCircle) = ZMod.stdAddChar (z:ZMod q) := by
      rw [fourier_coe_apply,ZMod.stdAddChar_coe]
      push_cast
      ring_nf
    have hInv {k : ℕ} (hk : (u*k).Coprime q) :
        (wPhaseInverse (u*k) q:ZMod q) = (((u*k:ℕ):ZMod q))⁻¹ := by
      symm
      apply ZMod.inv_eq_of_mul_eq_one
      have h := (ZMod.intCast_eq_intCast_iff (((u*k:ℕ):ℤ)*wPhaseInverse (u*k) q) 1 q).mpr
        (wPhaseInverse_spec hk)
      simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_one] using h
    have hEq :
        (∑ k ∈ chenTranslateSupport D W, (scaledDyadicCutoff D ((k:ℝ)-W):ℂ) *
          fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ)) = chenTranslateRow q D W U ℓ := by
      rw [chenTranslateRow_eq_original]
      apply sum_congr rfl
      intro k _
      let Ck := (scaledDyadicCutoff D ((k:ℝ)-W):ℂ)
      have hProd : ((u*k)*1).Coprime q ↔ k.Coprime q := by
        rw [mul_one,Nat.coprime_mul_iff_left]
        exact ⟨And.right,fun hk => ⟨hu,hk⟩⟩
      change Ck * (if ((u*k)*1).Coprime q then
        fourier 1 ((((ℓ:ℝ)*(wPhaseInverse ((u*k)*1) q:ℝ)/((r:ℝ)*s)):ℝ):UnitAddCircle)
        else 0) = _
      simp only [hProd]
      by_cases hk : k.Coprime q
      · have hCast : (r:ℝ)*(s:ℝ) = (q:ℝ) := by simp only [q,Nat.cast_mul]
        rw [if_pos hk,if_pos hk,mul_one,hCast,show
          ((ℓ:ℝ)*(wPhaseInverse (u*k) q:ℝ)) = ((ℓ*wPhaseInverse (u*k) q:ℤ):ℝ) by
            norm_cast,hf]
        rw [Int.cast_mul,hInv (hu.mul_left hk),Nat.cast_mul,hU]
      · rw [if_neg hk,if_neg hk,mul_zero]
    have hTerms (j : ℤ) :
        fouvrySmallFactorCompletedFrequency u q D j ℓ =
          bfiPoissonWeight D q j * completeKloosterman q ((j:ZMod q)*(↑U⁻¹:ZMod q)) ℓ := by
      simp only [fouvrySmallFactorCompletedFrequency,dif_pos hq,bfiPoissonWeight,hUinv,
        fouvrySmallFactor_completeKloosterman_level_unit hu]
    change ‖_-(if u.Coprime q then ∑ j ∈ Icc (-(J:ℤ)) (J:ℤ),
      fourier j (((-W/(q:ℝ)):ℝ):UnitAddCircle) * fouvrySmallFactorCompletedFrequency u q D j ℓ else 0)‖ ≤ _
    rw [hEq,if_pos hu]
    simp_rw [hTerms]
    simpa only [mul_assoc] using hBound hD hW U ℓ J
  · have hZero (k : ℕ) : fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ) = 0 := by
      simp only [fouvrySmallFactorProductPhase,mul_one]
      exact if_neg (fun h => hu (Nat.coprime_mul_iff_left.mp h).1)
    change ‖_-(if u.Coprime q then _ else 0)‖ ≤ _
    rw [if_neg hu,sum_eq_zero (fun k _ => by rw [hZero,mul_zero]),sub_zero,norm_zero]
    positivity
theorem chenTranslate_phase (j : ℤ) (α : ℝ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    fourier j (((-(α*r)/((r*s:ℕ):ℝ)):ℝ):UnitAddCircle) =
      fourier j (((-α/(s:ℝ)):ℝ):UnitAddCircle) := by
  rw [Nat.cast_mul,show -(α*(r:ℝ))/((r:ℝ)*s) = -α/(s:ℝ) by field_simp]
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchTranslatedReturn -/
section
noncomputable section
open Finset H1Spectrum H1Head.Pascadi H1Head.BFI H1.ShortC2 H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1LowTail
def chenTranslatedInverseRow (u s a b : ℕ) (w : ℝ → ℂ) (C D α : ℝ) (ℓ : ℤ) : ℂ :=
  ∑ r ∈ Icc a b, w ((r:ℝ)/C) * ∑ k ∈ H1Tail.chenTranslateSupport D (α*r),
    (scaledDyadicCutoff D ((k:ℝ)-α*r):ℂ) * fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ)
theorem norm_chenTranslatedInverseRow_sub_nonzero_le (A : ℕ) :
    ∃ V > (0:ℝ), ∀ (u s a b J K : ℕ) (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s)
      (hK : b*s ≤ K) (w : ℝ → ℂ) (C : ℝ) {D : ℝ} (hD : 0 < D) {α : ℝ} (hα : 0 ≤ α)
      (hw : ∀ r ∈ Icc a b, ‖w ((r:ℝ)/C)‖ ≤ 1)
      (hws : ∀ r ∈ Icc 1 (K/s), r ∉ Icc a b → w ((r:ℝ)/C) = 0)
      {ℓ : ℤ} (hℓ : ℓ ≠ 0),
      let U := (Icc (-(J:ℤ)) (J:ℤ)).erase 0
      ‖chenTranslatedInverseRow u s a b w C D α ℓ -
        ∑ j ∈ U, fourier j (((-α/(s:ℝ)):ℝ):UnitAddCircle) * fouvrySmallFactorPoissonRow (u := u) (s := s) K w C D j ℓ‖ ≤
        (b:ℝ)*(V*((b*s:ℕ):ℝ)/(1+(D/((b*s:ℕ):ℝ))*(J:ℝ))^A) +
        ‖(D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0‖*((b:ℝ)/a)*(ℓ.natAbs.divisors.card:ℝ) := by
  obtain ⟨V,hV,hTail⟩ := H1Tail.chenTranslate_inverse_error A
  refine ⟨V,hV,?_⟩
  intro u s a b J K ha hab hs hK w C D hD α hα hw hws ℓ hℓ U
  let T := Icc a b
  let I := Icc (-(J:ℤ)) (J:ℤ)
  let W (r : ℕ) := w ((r:ℝ)/C)
  let f (r : ℕ) (j : ℤ) := if u.Coprime (r*s) then
    fourier j (((-α/(s:ℝ)):ℝ):UnitAddCircle) * fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0
  let g (r : ℕ) := ∑ k ∈ H1Tail.chenTranslateSupport D (α*r),
    (scaledDyadicCutoff D ((k:ℝ)-α*r):ℂ) * fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ)
  let E := V*((b*s:ℕ):ℝ)/(1+(D/((b*s:ℕ):ℝ))*(J:ℝ))^A
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hb := ha.trans_le hab
  have h0 : (0:ℤ) ∈ I := mem_Icc.mpr ⟨by omega,by omega⟩
  have hsub : T ⊆ Icc 1 (K/s) := fun r hr =>
    mem_Icc.mpr ⟨ha.trans_le (mem_Icc.mp hr).1,(mem_Icc.mp hr).2.trans ((Nat.le_div_iff_mul_le hs).mpr hK)⟩
  have hrPos (r : ℕ) (hr : r ∈ T) := ha.trans_le (mem_Icc.mp hr).1
  have hf (r : ℕ) : (∑ j ∈ I, f r j) =
      (if u.Coprime (r*s) then ∑ j ∈ I, fourier j (((-α/(s:ℝ)):ℝ):UnitAddCircle) * fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0) := by
    by_cases hc : u.Coprime (r*s)
    · simp only [f,if_pos hc]
    · simp only [f,if_neg hc,sum_const_zero]
  have hCut (r : ℕ) (hr : r ∈ T) : ‖W r*g r-W r*(∑ j ∈ I,f r j)‖ ≤ E := by
    have hr₀ := hrPos r hr
    have hrs : 0 < ((r*s:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hr₀ hs)
    have hbs : ((r*s:ℕ):ℝ) ≤ ((b*s:ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right s (mem_Icc.mp hr).2)
    have hD' := div_le_div_of_nonneg_left hD.le hrs hbs
    rw [← mul_sub,norm_mul,hf]
    calc
      _ ≤ ‖g r-(if u.Coprime (r*s) then ∑ j ∈ I,
            fourier j (((-α/(s:ℝ)):ℝ):UnitAddCircle) * fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (hw r hr)
      _ ≤ V*((r*s:ℕ):ℝ)/(1+(D/((r*s:ℕ):ℝ))*(J:ℝ))^A := by
        simpa only [H1Tail.chenTranslate_phase _ _ hr₀ hs] using
          hTail (u := u) hr₀ hs hD (mul_nonneg hα (Nat.cast_nonneg r)) ℓ J
      _ ≤ E := by
        dsimp only [E]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hbs hV.le)
          (by positivity) (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right hD' (Nat.cast_nonneg _))) A)
  have hAll : ‖(∑ r ∈ T,W r*g r)-(∑ r ∈ T,W r*∑ j ∈ I,f r j)‖ ≤ (b:ℝ)*E := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hCut).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have hcard : T.card ≤ b := by rw [show T = Icc a b from rfl,Nat.card_Icc]; omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hE
  have hZero : ‖∑ r ∈ T,W r*f r 0‖ ≤
      ‖(D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0‖*((b:ℝ)/a)*(ℓ.natAbs.divisors.card:ℝ) := by
    let F := (D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0
    have he (r : ℕ) (hr : r ∈ T) : f r 0 = if u.Coprime (r*s) then
        F*ramanujan (r*s) ℓ/(↑(r*s):ℂ) else 0 := by
      have hrs := Nat.mul_pos (hrPos r hr) hs
      haveI : NeZero (r*s) := ⟨hrs.ne'⟩
      simpa only [f,fourier_zero,one_mul,fouvrySmallFactorCompletedFrequency,dif_pos hrs,Int.cast_zero,mul_zero,F,mul_one]
        using fouvrySmallFactor_poissonZero_eq u r ((1,s),ℓ) D
    rw [sum_congr rfl (fun r hr => congrArg (fun z => W r*z) (he r hr))]
    exact norm_fouvrySmallFactor_poissonZero_sum_le T ha hs (U := b) (Subset.rfl) u hℓ W hw F
  have hExt (j : ℤ) :
      fourier j (((-α/(s:ℝ)):ℝ):UnitAddCircle) * fouvrySmallFactorPoissonRow (u := u) (s := s) K w C D j ℓ = ∑ r ∈ T,W r*f r j := by
    unfold fouvrySmallFactorPoissonRow
    rw [mul_sum]
    symm
    refine (sum_subset hsub (fun r hr hn => by rw [show W r = 0 from hws r hr hn,zero_mul])).trans ?_
    apply sum_congr rfl
    intro r _
    by_cases h : u.Coprime (r*s)
    · simp only [W,f,if_pos h]
      ring
    · simp only [W,f,if_neg h,mul_zero]
  have hSplit : (∑ r ∈ T,W r*∑ j ∈ I,f r j) =
      (∑ j ∈ U, fourier j (((-α/(s:ℝ)):ℝ):UnitAddCircle) * fouvrySmallFactorPoissonRow (u := u) (s := s) K w C D j ℓ) +
      ∑ r ∈ T,W r*f r 0 := by
    simp_rw [hExt]
    rw [sum_comm (s := U) (t := T),← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    rw [← mul_sum,← mul_add,sum_erase_add _ _ h0]
  change ‖(∑ r ∈ T,W r*g r)-_‖ ≤ _
  rw [hSplit] at hAll
  have hCombine (a b c : ℂ) : ‖a-b‖ ≤ ‖a-(b+c)‖ + ‖c‖ := by
    simpa only [sub_add_eq_sub_sub,sub_add_cancel] using norm_add_le (a-(b+c)) c
  exact (hCombine _ _ _).trans (add_le_add hAll hZero)
end H1LowTail
end
end
/- H1DoubleSpectrum -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
def length (E R : ℝ) := ⌊E^9*R^2⌋₊
def heightCut (E R : ℝ) := ⌊16*R^4/E^10⌋₊
variable {x ν R E N J L S P F : ℝ} {u : ℕ} {f : ℤ}
theorem available_axes (hE : 4096 ≤ E) (hmin : E^12 ≤ R^2) :
    0 < length E R ∧ 0 < heightCut E R ∧
      E^9*R^2 ≤ 2*(length E R:ℝ) ∧ (heightCut E R:ℝ) ≤ 16*R^4/E^10 := by
  have ho : 1 ≤ E := by linarith only [hE]
  have hp := zero_lt_one.trans_le ho
  have hr := (one_le_pow₀ ho (n := 12)).trans hmin
  have ha := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ho (n := 9)) hr
  have hc : 1 ≤ length E R := Nat.le_floor (by simpa only [Nat.cast_one] using ha)
  have hb : 1 ≤ 16*R^4/E^10 := by
    rw [one_le_div (by positivity)]
    calc
      _ ≤ E^12 := pow_le_pow_right₀ ho (by decide)
      _ ≤ R^2 := hmin
      _ ≤ R^2*R^2 := le_mul_of_one_le_right (sq_nonneg R) hr
      _ ≤ _ := by nlinarith only [show 0 ≤ R^4 by positivity]
  have hc' : (1:ℝ) ≤ length E R := by exact_mod_cast hc
  have hfloor : E^9*R^2 < (length E R:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨hc,Nat.le_floor (by simpa only [Nat.cast_one] using hb),
    by linarith only [hc',hfloor],Nat.floor_le (by positivity)⟩
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoubleSigns -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {Q : Finset Pair} {C D α P F : ℝ} {M J K n j : ℕ}
def weight (t : ℝ) := (dyadicCutoff t:ℂ)
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
end

open Filter Finset Real H1LowTail
open H1Tail.Flow.PrimeBox.Two.Double H1Tail.Flow.PrimeBox.Two.Double.Translate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap

private theorem poisson_one_explicit {C D : ℝ} {K u s : ℕ} {j l : ℤ}
    (hC : 1 ≤ C) (hs : 0 < s) (hK : ⌊3*C⌋₊*s ≤ K) :
    let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
      ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
       (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
    let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
    let f(C D:ℝ)(u s:ℕ)(j l:ℤ):=
      ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(let q:=r*s;
        if u.Coprime q then (v (r/C):ℂ)*(((D/q:ℝ) • (𝓕 (fun z:ℝ=>(v z:ℂ))) (D/q*j))*
          k q j (l*u.gcdA q)) else 0)
    fouvrySmallFactorPoissonRow (u := u) (s := s) K weight C D j l = f C D u s j l := by
  intro k v f
  let A := Icc ⌈C/2⌉₊ ⌊3*C⌋₊
  have hsub : A ⊆ Icc 1 (K/s) := by
    intro r hr
    exact mem_Icc.mpr ⟨(fouvrySmallFactor_endpoints hC).1.trans_le (mem_Icc.mp hr).1,
      (mem_Icc.mp hr).2.trans ((Nat.le_div_iff_mul_le hs).mpr hK)⟩
  have hw : (fun z:ℝ => (v z:ℂ)) = (dyadicCutoffSchwartz : ℝ → ℂ) := rfl
  unfold fouvrySmallFactorPoissonRow
  dsimp only [f]
  rw [← sum_subset hsub]
  · refine sum_congr rfl (fun r hr => ?_)
    have hp : 0 < r*s := Nat.mul_pos ((fouvrySmallFactor_endpoints hC).1.trans_le
      (mem_Icc.mp hr).1) hs
    by_cases hcop : u.Coprime (r*s)
    · simp only [if_pos hcop, dif_pos hp, fouvrySmallFactorCompletedFrequency,
        completeKloosterman, reciprocalPhase, wPhaseInverse, hw, SchwartzMap.fourier_coe, k,
        weight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast] <;> rfl
    · simp only [if_neg hcop, mul_zero]
  · intro r _ hr
    have hC' : 0 < C := zero_lt_one.trans_le hC
    have he : weight ((r:ℝ)/C) = 0 := by
      rw [weight, Complex.ofReal_eq_zero]
      apply fouvrySmallFactor_dyadic_support
      rintro ⟨ha,hb⟩
      exact hr (mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith only [(le_div_iff₀ hC').mp ha]),
        Nat.le_floor ((div_le_iff₀ hC').mp hb)⟩)
    rw [he,zero_mul]

private theorem poisson_row_explicit {E R C D a : ℝ} {K : ℕ} (y : (ℕ×ℕ)×ℤ)
    (hC : 1 ≤ C) (hs : 0 < y.1.2) (hK : ⌊3*C⌋₊*y.1.2 ≤ K) :
    let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
      ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
       (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
    let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
    let f(C D:ℝ)(u s:ℕ)(j l:ℤ):=
      ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(let q:=r*s;
        if u.Coprime q then (v (r/C):ℂ)*(((D/q:ℝ) • (𝓕 (fun z:ℝ=>(v z:ℂ))) (D/q*j))*
          k q j (l*u.gcdA q)) else 0)
    (∑ j ∈ fouvrySmallFactorNonzero (length E R),
      fourier j ((-a/(y.1.2:ℝ):ℝ):UnitAddCircle)*
        fouvrySmallFactorPoissonRow (u := y.1.1) (s := y.1.2) K weight C D j y.2) =
    (∑ j∈(Icc (-(⌊E^9*R^2⌋₊:ℤ)) (⌊E^9*R^2⌋₊:ℤ)).erase 0,
  fourier j ((-a/(y.1.2:ℝ):ℝ):UnitAddCircle)*f C D y.1.1 y.1.2 j y.2) := by
  intro k v f
  refine sum_congr rfl (fun j _ => congrArg (_ * ·) ?_)
  exact poisson_one_explicit hC hs hK

open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1.H4 := by
  classical
  dsimp only [OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1.H4]
  intro k
  obtain ⟨V,hV,hv⟩ := norm_chenTranslatedInverseRow_sub_nonzero_le k
  let F := (𝓕 dyadicCutoffSchwartz) 0
  refine ⟨V+6*‖F‖,by positivity,?_⟩
  intro E R C D a y hE hR hroom hC hD hD' htranslate hpower hs hsu ha hn hdiv
  let b := fouvrySmallFactorRight C
  let l := fouvrySmallFactorLeft C
  let s := y.1.2
  let K := b*s
  have hC₁ : 1 ≤ C := by linarith only [hC]
  have hC₀ : 0 < C := zero_lt_one.trans_le hC₁
  obtain ⟨hl,hlb,_,hb,hratio⟩ := fouvrySmallFactor_endpoints hC₁
  have hb₀ : 0 < b := hl.trans_le hlb
  have hE₁ : 1 ≤ E := by linarith only [hE]
  have hE₀ : 0 < E := zero_lt_one.trans_le hE₁
  have hw (r : ℕ) (_ : r ∈ Icc l b) : ‖weight ((r:ℝ)/C)‖ ≤ 1 := by
    rw [weight,Complex.norm_of_nonneg (dyadicCutoff_nonneg _)]
    exact dyadicCutoff_le_one _
  have hws (r : ℕ) (_ : r ∈ Icc 1 (K/s)) (hr : r ∉ Icc l b) :
      weight ((r:ℝ)/C) = 0 := by
    rw [weight,Complex.ofReal_eq_zero]
    apply fouvrySmallFactor_dyadic_support
    rintro ⟨h₀,h₁⟩
    exact hr (mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith only [(le_div_iff₀ hC₀).mp h₀]),
      Nat.le_floor ((div_le_iff₀ hC₀).mp h₁)⟩)
  have h := hv y.1.1 s l b (length E R) K hl hlb hs le_rfl weight C hD ha hw hws hn
  have htail : (b:ℝ)*(V*((b*s:ℕ):ℝ)/(1+(D/((b*s:ℕ):ℝ))*(length E R:ℝ))^k) ≤ V := by
    have hbs : (0:ℝ) < ((b*s:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb₀ hs)
    have hbs' : ((b*s:ℕ):ℝ) ≤ 6*C*R^2 := by
      rw [Nat.cast_mul]
      exact (mul_le_mul hb hsu (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    have hj := (available_axes hE hroom).2.2.1
    have hz : E ≤ D/((b*s:ℕ):ℝ)*(length E R:ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hbs]
      calc
        _ ≤ E*(6*C*R^2) := by gcongr
        _ = 12*C*(E*R^2/2) := by ring
        _ ≤ D*E^8*(E*R^2/2) := mul_le_mul_of_nonneg_right htranslate (by positivity)
        _ = D*(E^9*R^2/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hj]) hD.le
    have hp : (b:ℝ)*((b*s:ℕ):ℝ) ≤ (1+D/((b*s:ℕ):ℝ)*(length E R:ℝ))^k :=
      (mul_le_mul hb hbs' hbs.le (by positivity)).trans ((show 3*C*(6*C*R^2) = 18*C^2*R^2
        by ring).trans_le (hpower.trans (pow_le_pow_left₀ hE₀.le
          (hz.trans (le_add_of_nonneg_left zero_le_one)) k)))
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hp hV.le)
  have hrow := poisson_row_explicit (E := E) (R := R) (D := D) (a := a) y hC₁ hs
    (K := K) le_rfl
  change ‖chenTranslatedInverseRow y.1.1 s l b weight C D a y.2 -
    ∑ j ∈ fouvrySmallFactorNonzero (length E R),
      fourier j ((-a/(y.1.2:ℝ):ℝ):UnitAddCircle)*
        fouvrySmallFactorPoissonRow (u := y.1.1) (s := y.1.2) K weight C D j y.2‖ ≤ _ at h
  rw [hrow] at h
  change ‖chenTranslatedInverseRow y.1.1 s l b weight C D a y.2 - _‖ ≤ _
  refine h.trans ?_
  rw [norm_mul,Complex.norm_of_nonneg hD.le]
  have hDE : 1 ≤ D*E := one_le_mul_of_one_le_of_one_le hD' hE₁
  calc
    _ ≤ V*(D*E) + D*‖F‖*6*E :=
      add_le_add (htail.trans (le_mul_of_one_le_right hV.le hDE))
        (mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hdiv
          (Nat.cast_nonneg _) (by positivity))
    _ = _ := by ring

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
