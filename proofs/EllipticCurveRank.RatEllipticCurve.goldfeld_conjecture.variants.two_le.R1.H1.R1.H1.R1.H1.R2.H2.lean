import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-! Proof of the Hardy–Ramanujan–Turán normal order theorem for `ω(a)` around `∑_{p ≤ H} 1/p`. -/

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H2

open Finset Filter
open scoped Topology Classical

lemma card_multiples_Icc (H m : ℕ) (hm : 0 < m) :
    ((Icc 1 H).filter (fun a : ℕ ↦ m ∣ a)).card = H / m := by
  have himg : (Icc 1 (H / m)).image (fun k ↦ m * k) = (Icc 1 H).filter (fun a ↦ m ∣ a) := by
    ext a
    simp only [mem_image, mem_Icc, mem_filter]
    constructor
    · rintro ⟨k, ⟨hk1, hkH⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hm hk1, ?_⟩, dvd_mul_right m k⟩
      exact (Nat.mul_le_mul_left m hkH).trans (Nat.mul_div_le H m)
    · rintro ⟨⟨ha1, haH⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have hk : k = 0 := by omega
        subst hk
        omega
      · exact (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using haH)
  rw [← himg, card_image_of_injective _ (mul_right_injective₀ hm.ne')]
  simp [Nat.card_Icc]

lemma cardDistinctFactors_eq_sum_primesBelow {H a : ℕ} (ha1 : 1 ≤ a) (haH : a ≤ H) :
    (ArithmeticFunction.cardDistinctFactors a : ℝ) =
      ∑ p ∈ (H + 1).primesBelow, if p ∣ a then (1 : ℝ) else 0 := by
  rw [sum_boole]
  norm_cast
  rw [ArithmeticFunction.cardDistinctFactors_apply]
  have h1 : a.primeFactorsList.dedup.length = a.primeFactors.card := by
    rw [← List.card_toFinset, Nat.toFinset_factors]
  rw [h1]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, Nat.mem_primesBelow]
  constructor
  · rintro ⟨hp, hpa, _⟩
    exact ⟨⟨(Nat.le_of_dvd (by omega) hpa).trans_lt (Nat.lt_succ_of_le haH), hp⟩, hpa⟩
  · rintro ⟨⟨_, hp⟩, hpa⟩
    exact ⟨hp, hpa, by omega⟩

lemma sum_omega_eq (H : ℕ) :
    ∑ a ∈ Icc 1 H, (ArithmeticFunction.cardDistinctFactors a : ℝ) =
      ∑ p ∈ (H + 1).primesBelow, ((H / p : ℕ) : ℝ) := by
  calc
    ∑ a ∈ Icc 1 H, (ArithmeticFunction.cardDistinctFactors a : ℝ)
        = ∑ a ∈ Icc 1 H, ∑ p ∈ (H + 1).primesBelow, if p ∣ a then (1 : ℝ) else 0 := by
          refine sum_congr rfl fun a ha ↦ ?_
          obtain ⟨ha1, haH⟩ := mem_Icc.mp ha
          exact cardDistinctFactors_eq_sum_primesBelow ha1 haH
    _ = ∑ p ∈ (H + 1).primesBelow, ∑ a ∈ Icc 1 H, if p ∣ a then (1 : ℝ) else 0 := sum_comm
    _ = ∑ p ∈ (H + 1).primesBelow, ((H / p : ℕ) : ℝ) := by
          refine sum_congr rfl fun p hp ↦ ?_
          rw [sum_boole]
          exact_mod_cast card_multiples_Icc H p (Nat.prime_of_mem_primesBelow hp).pos

lemma sum_omega_ge (H : ℕ) :
    (H : ℝ) * (∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p) - (H : ℝ) ≤
      ∑ a ∈ Icc 1 H, (ArithmeticFunction.cardDistinctFactors a : ℝ) := by
  rw [sum_omega_eq, mul_sum]
  have hcard : ((H + 1).primesBelow.card : ℝ) ≤ H := by
    have hsub : (H + 1).primesBelow ⊆ Icc 1 H := by
      intro p hp
      have hlt := Nat.lt_of_mem_primesBelow hp
      have hpr := Nat.prime_of_mem_primesBelow hp
      exact mem_Icc.mpr ⟨hpr.one_le, by omega⟩
    exact_mod_cast (card_le_card hsub).trans (by simp [Nat.card_Icc])
  have h1 : ∑ p ∈ (H + 1).primesBelow, ((H : ℝ) * ((1 : ℝ) / p) - 1) ≤
      ∑ p ∈ (H + 1).primesBelow, ((H / p : ℕ) : ℝ) := by
    refine sum_le_sum fun p hp ↦ ?_
    have hppos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos
    have hlt : H < (H / p + 1) * p := by
      have := Nat.lt_div_mul_add (a := H) (Nat.prime_of_mem_primesBelow hp).pos
      linarith
    have hltR : (H : ℝ) < (((H / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
    have hdiv : (H : ℝ) / p < ((H / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hppos).mpr hltR
    linarith [mul_one_div (H : ℝ) (p : ℝ)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h1
  linarith

lemma sum_omega_sq_le (H : ℕ) :
    ∑ a ∈ Icc 1 H, (ArithmeticFunction.cardDistinctFactors a : ℝ) ^ 2 ≤
      (H : ℝ) * (∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p) +
        (H : ℝ) * (∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p) ^ 2 := by
  set P := (H + 1).primesBelow
  set S : ℝ := ∑ p ∈ P, (1 : ℝ) / p
  have hexp :
      ∑ a ∈ Icc 1 H, (ArithmeticFunction.cardDistinctFactors a : ℝ) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, (((Icc 1 H).filter (fun a : ℕ ↦ p ∣ a ∧ q ∣ a)).card : ℝ) := by
    calc
      ∑ a ∈ Icc 1 H, (ArithmeticFunction.cardDistinctFactors a : ℝ) ^ 2
          = ∑ a ∈ Icc 1 H, ∑ p ∈ P, ∑ q ∈ P,
              (if p ∣ a then (1 : ℝ) else 0) * (if q ∣ a then (1 : ℝ) else 0) := by
            refine sum_congr rfl fun a ha ↦ ?_
            obtain ⟨ha1, haH⟩ := mem_Icc.mp ha
            rw [cardDistinctFactors_eq_sum_primesBelow ha1 haH, sq, sum_mul_sum]
      _ = ∑ p ∈ P, ∑ a ∈ Icc 1 H, ∑ q ∈ P,
            (if p ∣ a then (1 : ℝ) else 0) * (if q ∣ a then (1 : ℝ) else 0) := sum_comm
      _ = ∑ p ∈ P, ∑ q ∈ P, ∑ a ∈ Icc 1 H,
            (if p ∣ a then (1 : ℝ) else 0) * (if q ∣ a then (1 : ℝ) else 0) := by
            refine sum_congr rfl fun p _ ↦ sum_comm
      _ = ∑ p ∈ P, ∑ q ∈ P, (((Icc 1 H).filter (fun a : ℕ ↦ p ∣ a ∧ q ∣ a)).card : ℝ) := by
            refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
            rw [← sum_boole]
            refine sum_congr rfl fun a _ ↦ ?_
            by_cases hp : p ∣ a <;> by_cases hq : q ∣ a <;> simp [hp, hq]
  rw [hexp]
  have hterm : ∀ p ∈ P, ∀ q ∈ P,
      (((Icc 1 H).filter (fun a : ℕ ↦ p ∣ a ∧ q ∣ a)).card : ℝ) ≤
        (if p = q then (H : ℝ) * ((1 : ℝ) / p) else 0) +
          (H : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / q) := by
    intro p hp q hq
    have hp_pr : p.Prime := Nat.prime_of_mem_primesBelow hp
    have hq_pr : q.Prime := Nat.prime_of_mem_primesBelow hq
    by_cases hpq : p = q
    · subst hpq
      have hfil : ((Icc 1 H).filter (fun a : ℕ ↦ p ∣ a ∧ p ∣ a)).card = H / p := by
        simpa [and_self] using card_multiples_Icc H p hp_pr.pos
      rw [hfil, if_pos rfl]
      have hle : ((H / p : ℕ) : ℝ) ≤ (H : ℝ) / p := Nat.cast_div_le
      have hnonneg : 0 ≤ (H : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / p) := by positivity
      linarith [mul_one_div (H : ℝ) (p : ℝ)]
    · rw [if_neg hpq, zero_add]
      have hcop : p.Coprime q := (Nat.coprime_primes hp_pr hq_pr).mpr hpq
      have hfil : ((Icc 1 H).filter (fun a : ℕ ↦ p ∣ a ∧ q ∣ a)).card = H / (p * q) := by
        have heq : (Icc 1 H).filter (fun a : ℕ ↦ p ∣ a ∧ q ∣ a) =
            (Icc 1 H).filter (fun a : ℕ ↦ p * q ∣ a) := by
          ext a
          simp only [mem_filter]
          exact and_congr_right fun _ ↦
            ⟨fun ⟨h1, h2⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd h1 h2,
             fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
        rw [heq]
        exact card_multiples_Icc H (p * q) (Nat.mul_pos hp_pr.pos hq_pr.pos)
      rw [hfil]
      have hle : ((H / (p * q) : ℕ) : ℝ) ≤ (H : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
      calc
        ((H / (p * q) : ℕ) : ℝ) ≤ (H : ℝ) / ((p * q : ℕ) : ℝ) := hle
        _ = (H : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / q) := by push_cast; ring
  calc
    ∑ p ∈ P, ∑ q ∈ P, (((Icc 1 H).filter (fun a : ℕ ↦ p ∣ a ∧ q ∣ a)).card : ℝ)
        ≤ ∑ p ∈ P, ∑ q ∈ P,
            ((if p = q then (H : ℝ) * ((1 : ℝ) / p) else 0) +
              (H : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / q)) :=
          sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ hterm p hp q hq
    _ = (∑ p ∈ P, ∑ q ∈ P, if p = q then (H : ℝ) * ((1 : ℝ) / p) else 0) +
          ∑ p ∈ P, ∑ q ∈ P, (H : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / q) := by
          simp_rw [sum_add_distrib]
    _ = (H : ℝ) * S + (H : ℝ) * S ^ 2 := by
          have hdiag : (∑ p ∈ P, ∑ q ∈ P, if p = q then (H : ℝ) * ((1 : ℝ) / p) else 0) =
              (H : ℝ) * S := by
            rw [mul_sum]
            refine sum_congr rfl fun p hp ↦ ?_
            rw [sum_ite_eq P p (fun _ ↦ (H : ℝ) * ((1 : ℝ) / p)), if_pos hp]
          have hoff : (∑ p ∈ P, ∑ q ∈ P, (H : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / q)) =
              (H : ℝ) * S ^ 2 := by
            calc
              ∑ p ∈ P, ∑ q ∈ P, (H : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / q)
                  = ∑ p ∈ P, ((H : ℝ) * ((1 : ℝ) / p) * S) := by
                    refine sum_congr rfl fun p _ ↦ by rw [← mul_sum]
              _ = (H : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) * S := by
                    rw [← sum_mul, ← mul_sum]
              _ = (H : ℝ) * S ^ 2 := by ring
          rw [hdiag, hoff]

lemma turan_variance_le (H : ℕ) :
    ∑ a ∈ Icc 1 H, ((ArithmeticFunction.cardDistinctFactors a : ℝ) -
        ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p) ^ 2 ≤
      3 * (H : ℝ) * ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p := by
  set S : ℝ := ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p
  have hS_nonneg : 0 ≤ S := sum_nonneg fun p _ ↦ by positivity
  have hexp :
      ∑ a ∈ Icc 1 H, ((ArithmeticFunction.cardDistinctFactors a : ℝ) - S) ^ 2 =
        (∑ a ∈ Icc 1 H, (ArithmeticFunction.cardDistinctFactors a : ℝ) ^ 2) -
          2 * S * (∑ a ∈ Icc 1 H, (ArithmeticFunction.cardDistinctFactors a : ℝ)) +
          (H : ℝ) * S ^ 2 := by
    have h1 : ∀ a : ℕ, ((ArithmeticFunction.cardDistinctFactors a : ℝ) - S) ^ 2 =
        (ArithmeticFunction.cardDistinctFactors a : ℝ) ^ 2 -
          2 * S * (ArithmeticFunction.cardDistinctFactors a : ℝ) + S ^ 2 := fun _ ↦ by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    simp [Nat.card_Icc]
  rw [hexp]
  have h1 := sum_omega_ge H
  have h2 := sum_omega_sq_le H
  nlinarith

lemma tendsto_sum_primesBelow_atTop :
    Tendsto (fun H : ℕ ↦ ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p) atTop atTop := by
  let f : ℕ → ℝ := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦
    Set.indicator_nonneg (fun _ _ ↦ by positivity) n
  have hdiv : Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, f i) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hf_nonneg).mp not_summable_one_div_on_primes
  have hcomp := hdiv.comp (tendsto_add_atTop_nat 1)
  refine hcomp.congr fun H ↦ ?_
  dsimp only [Function.comp_def, f]
  rw [← sum_filter_of_ne (p := Nat.Prime)]
  · refine sum_congr ?_ fun p hp ↦ ?_
    · ext p
      simp only [mem_filter, mem_range, Nat.mem_primesBelow]
    · exact Set.indicator_of_mem (mem_filter.mp hp).2 _
  · intro x _ hne
    by_contra hp
    exact hne (Set.indicator_of_notMem hp _)

end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H2

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2.H2 := by
  open Finset Filter in
  open scoped Topology Classical in
  intro ε hε
  let S (H : ℕ) : ℝ := ∑ p ∈ (H + 1).primesBelow, (1 : ℝ) / p
  have hS : Tendsto S atTop atTop :=
    OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H2.tendsto_sum_primesBelow_atTop
  have hbound0 : Tendsto (fun H : ℕ ↦ 3 / (ε ^ 2 * S H)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun H : ℕ ↦ ε ^ 2 * S H) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hS
    exact tendsto_const_nhds.div_atTop hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound0 ?_ ?_
  · exact Eventually.of_forall fun H ↦ by positivity
  · filter_upwards [eventually_ge_atTop 2, hS.eventually_gt_atTop 0] with H hH2 hSpos
    have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    let B : Finset ℕ := (Icc 1 H).filter (fun a : ℕ ↦
      ε * S H < |(ArithmeticFunction.cardDistinctFactors a : ℝ) - S H|)
    have hmarkov : (B.card : ℝ) * (ε * S H) ^ 2 ≤ 3 * (H : ℝ) * S H := by
      calc
        (B.card : ℝ) * (ε * S H) ^ 2
            = ∑ _a ∈ B, (ε * S H) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ B, ((ArithmeticFunction.cardDistinctFactors a : ℝ) - S H) ^ 2 := by
            refine sum_le_sum fun a ha ↦ ?_
            have hlt := (mem_filter.mp ha).2
            have hsq : (ε * S H) ^ 2 ≤ |(ArithmeticFunction.cardDistinctFactors a : ℝ) - S H| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlt.le 2
            simpa [sq_abs] using hsq
        _ ≤ ∑ a ∈ Icc 1 H, ((ArithmeticFunction.cardDistinctFactors a : ℝ) - S H) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
        _ ≤ 3 * (H : ℝ) * S H :=
            OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H2.turan_variance_le H
    rw [div_le_div_iff₀ hHpos (by positivity)]
    have hmul : (B.card : ℝ) * (ε ^ 2 * S H) * S H ≤ 3 * (H : ℝ) * S H := by
      linarith [show (ε * S H) ^ 2 = ε ^ 2 * S H * S H by ring]
    exact le_of_mul_le_mul_right hmul hSpos
