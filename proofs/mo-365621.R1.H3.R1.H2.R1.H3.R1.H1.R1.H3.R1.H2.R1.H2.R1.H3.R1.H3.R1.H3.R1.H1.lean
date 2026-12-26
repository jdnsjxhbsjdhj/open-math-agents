import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

open scoped BigOperators

private lemma liouville_div_sq {c d : ℕ} (hc : c ≠ 0) (hd : d ^ 2 ∣ c) :
    ((-1 : ℝ) ^ ArithmeticFunction.cardFactors (c / d ^ 2)) =
      ((-1 : ℝ) ^ ArithmeticFunction.cardFactors c) := by
  have hd0 : d ≠ 0 := by
    intro h0
    subst h0
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_dvd_iff] at hd
    exact hc hd
  have hd2_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  have hmul : d ^ 2 * (c / d ^ 2) = c := Nat.mul_div_cancel' hd
  have hdiv_ne : c / d ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hc hmul.symm
  have hΩ : ArithmeticFunction.cardFactors c =
      2 * ArithmeticFunction.cardFactors d + ArithmeticFunction.cardFactors (c / d ^ 2) := by
    conv_lhs => rw [← hmul]
    rw [ArithmeticFunction.cardFactors_mul hd2_ne hdiv_ne, ArithmeticFunction.cardFactors_pow]
  rw [hΩ, pow_add, pow_mul]
  norm_num

private lemma sum_moebius_divisors_eq {s : ℕ} (hs : 0 < s) :
    (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℝ)) = if s = 1 then 1 else 0 := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n : ℕ => if n = 1 then (1 : ℝ) else 0)
    (g := fun _ : ℕ => (1 : ℝ))).mp (by
      intro n hn
      have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
      simp [Finset.sum_ite_eq', h1]) s hs
  simp only [mul_one] at hinv
  rw [← hinv]
  exact (Nat.sum_divisorsAntidiagonal (fun d _ => (ArithmeticFunction.moebius d : ℝ))).symm

private lemma moebius_eq_sum_sq_divisors {c : ℕ} (hc : 1 ≤ c) :
    (ArithmeticFunction.moebius c : ℝ) =
      ∑ d ∈ (Finset.Icc 1 c).filter (fun d => d ^ 2 ∣ c),
        (ArithmeticFunction.moebius d : ℝ) *
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors (c / d ^ 2)) := by
  have hc_ne : c ≠ 0 := by omega
  let f : ℕ →₀ ℕ := c.factorization.mapRange (· / 2) (by norm_num)
  have hf_le : f ≤ c.factorization := by
    intro p
    simp only [f, Finsupp.mapRange_apply]
    exact Nat.div_le_self _ 2
  let s : ℕ := f.prod (· ^ ·)
  have hs_dvd : s ∣ c := Nat.prod_pow_dvd_of_le_factorization hf_le
  have hs_ne : s ≠ 0 := ne_zero_of_dvd_ne_zero hc_ne hs_dvd
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs_ne
  have hs_fac : s.factorization = f := Nat.factorization_prod_pow_eq_self_of_le_factorization hf_le
  have hset : (Finset.Icc 1 c).filter (fun d => d ^ 2 ∣ c) = s.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd2⟩
      have hd_ne : d ≠ 0 := by omega
      have hd2_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
      have hfac := (Nat.factorization_le_iff_dvd hd2_ne hc_ne).mpr hd2
      refine ⟨?_, hs_ne⟩
      rw [← Nat.factorization_le_iff_dvd hd_ne hs_ne, hs_fac]
      intro p
      have hp := hfac p
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp
      simp only [f, Finsupp.mapRange_apply]
      omega
    · rintro ⟨hds, _⟩
      have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero hs_ne hds
      have hd2_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
      have hfac := (Nat.factorization_le_iff_dvd hd_ne hs_ne).mpr hds
      have hd2_dvd : d ^ 2 ∣ c := by
        rw [← Nat.factorization_le_iff_dvd hd2_ne hc_ne]
        intro p
        have hp := hfac p
        rw [hs_fac] at hp
        simp only [f, Finsupp.mapRange_apply] at hp
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        omega
      have hd2_le : d ^ 2 ≤ c := Nat.le_of_dvd (by omega) hd2_dvd
      have hd_le : d ≤ c := by nlinarith
      exact ⟨⟨by omega, hd_le⟩, hd2_dvd⟩
  have hcongr :
      ∑ d ∈ (Finset.Icc 1 c).filter (fun d => d ^ 2 ∣ c),
          (ArithmeticFunction.moebius d : ℝ) *
            ((-1 : ℝ) ^ ArithmeticFunction.cardFactors (c / d ^ 2)) =
        ∑ d ∈ (Finset.Icc 1 c).filter (fun d => d ^ 2 ∣ c),
          (ArithmeticFunction.moebius d : ℝ) *
            ((-1 : ℝ) ^ ArithmeticFunction.cardFactors c) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [liouville_div_sq hc_ne (Finset.mem_filter.mp hd).2]
  rw [hcongr, hset, ← Finset.sum_mul, sum_moebius_divisors_eq hs_pos]
  have hs1_iff : s = 1 ↔ Squarefree c := by
    rw [Nat.squarefree_iff_factorization_le_one hc_ne]
    constructor
    · intro hs1 p
      have h0 : s.factorization = 0 := (Nat.factorization_eq_zero_iff' s).mpr (Or.inr hs1)
      have hp : s.factorization p = 0 := by rw [h0]; rfl
      rw [hs_fac] at hp
      simp only [f, Finsupp.mapRange_apply] at hp
      omega
    · intro hle
      have h0 : s.factorization = 0 := by
        ext p
        rw [hs_fac]
        simp only [f, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]
        have := hle p
        omega
      rcases (Nat.factorization_eq_zero_iff' s).mp h0 with h | h
      · exact absurd h hs_ne
      · exact h
  by_cases hsf : Squarefree c
  · have hs1 : s = 1 := hs1_iff.mpr hsf
    rw [if_pos hs1, one_mul, ArithmeticFunction.moebius_apply_of_squarefree hsf]
    push_cast
    rfl
  · have hs1 : s ≠ 1 := fun h => hsf (hs1_iff.mp h)
    rw [if_neg hs1, zero_mul, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp

private lemma harmonic_moebius_eq_double_sum (X : ℕ) (_hX : 1 ≤ X) :
    (∑ m ∈ Finset.Icc 1 X,
        (∑ c ∈ m.divisors, (c : ℝ) * (ArithmeticFunction.moebius c : ℝ)) / (m : ℝ)) =
      ∑ c ∈ Finset.Icc 1 X,
        (ArithmeticFunction.moebius c : ℝ) * ∑ r ∈ Finset.Icc 1 (X / c), (1 / (r : ℝ)) := by
  have h1 :
      (∑ m ∈ Finset.Icc 1 X,
          (∑ c ∈ m.divisors, (c : ℝ) * (ArithmeticFunction.moebius c : ℝ)) / (m : ℝ)) =
        ∑ m ∈ Finset.Icc 1 X,
          ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℝ) * (1 / ((m / c : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcm : c ∣ m := (Nat.mem_divisors.mp hc).1
    have hc_ne : c ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hcm
    have hmul : c * (m / c) = m := Nat.mul_div_cancel' hcm
    have hmc_ne : m / c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    have hm_r : (m : ℝ) = (c : ℝ) * ((m / c : ℕ) : ℝ) := by exact_mod_cast hmul.symm
    have hc_r : (c : ℝ) ≠ 0 := by exact_mod_cast hc_ne
    have hmc_r : ((m / c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hmc_ne
    rw [hm_r]
    field_simp [hc_r, hmc_r]
  rw [h1]
  have hrhs :
      (∑ c ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius c : ℝ) * ∑ r ∈ Finset.Icc 1 (X / c), (1 / (r : ℝ))) =
        ∑ c ∈ Finset.Icc 1 X,
          ∑ r ∈ Finset.Icc 1 (X / c), (ArithmeticFunction.moebius c : ℝ) * (1 / (r : ℝ)) := by
    refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
  rw [hrhs]
  have hL :
      (∑ m ∈ Finset.Icc 1 X,
          ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℝ) * (1 / ((m / c : ℕ) : ℝ))) =
        ∑ p ∈ (Finset.Icc 1 X).sigma (fun m => m.divisors),
          (ArithmeticFunction.moebius p.2 : ℝ) * (1 / ((p.1 / p.2 : ℕ) : ℝ)) :=
    Finset.sum_sigma' (Finset.Icc 1 X) (fun m => m.divisors)
      (fun m c => (ArithmeticFunction.moebius c : ℝ) * (1 / ((m / c : ℕ) : ℝ)))
  have hR :
      (∑ c ∈ Finset.Icc 1 X,
          ∑ r ∈ Finset.Icc 1 (X / c), (ArithmeticFunction.moebius c : ℝ) * (1 / (r : ℝ))) =
        ∑ q ∈ (Finset.Icc 1 X).sigma (fun c => Finset.Icc 1 (X / c)),
          (ArithmeticFunction.moebius q.1 : ℝ) * (1 / (q.2 : ℝ)) :=
    Finset.sum_sigma' (Finset.Icc 1 X) (fun c => Finset.Icc 1 (X / c))
      (fun c r => (ArithmeticFunction.moebius c : ℝ) * (1 / (r : ℝ)))
  rw [hL, hR]
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ))
    (fun q : Σ _ : ℕ, ℕ => (⟨q.1 * q.2, q.1⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, c⟩ hmc
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hmc ⊢
    rcases hmc with ⟨⟨hm1, hmX⟩, ⟨hcm, _⟩⟩
    have hc_ne : c ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hcm
    have hc_le_m : c ≤ m := Nat.le_of_dvd (by omega) hcm
    refine ⟨⟨by omega, le_trans hc_le_m hmX⟩, ?_, ?_⟩
    · exact Nat.div_pos hc_le_m (by omega)
    · exact Nat.div_le_div_right hmX
  · rintro ⟨c, r⟩ hcr
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hcr ⊢
    rcases hcr with ⟨⟨hc1, _⟩, ⟨hr1, hrX⟩⟩
    have hcr_le : c * r ≤ X := by
      calc c * r ≤ c * (X / c) := Nat.mul_le_mul_left c hrX
        _ ≤ X := Nat.mul_div_le X c
    have hcr_pos : 0 < c * r := Nat.mul_pos (by omega) (by omega)
    exact ⟨⟨by omega, hcr_le⟩, dvd_mul_right c r, by omega⟩
  · rintro ⟨m, c⟩ hmc
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hmc
    ext
    · exact Nat.mul_div_cancel' hmc.2.1
    · rfl
  · rintro ⟨c, r⟩ hcr
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hcr
    rcases hcr with ⟨⟨hc1, _⟩, _⟩
    ext
    · rfl
    · exact heq_of_eq (Nat.mul_div_cancel_left r hc1)
  · rintro ⟨m, c⟩ _
    rfl

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

open scoped BigOperators in
theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro X hX
  open OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1 in
  rw [harmonic_moebius_eq_double_sum X hX]
  have h1 :
      (∑ c ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius c : ℝ) * ∑ r ∈ Finset.Icc 1 (X / c), (1 / (r : ℝ))) =
        ∑ c ∈ Finset.Icc 1 X,
          ∑ d ∈ (Finset.Icc 1 c).filter (fun d => d ^ 2 ∣ c),
            ∑ r ∈ Finset.Icc 1 (X / c),
              (ArithmeticFunction.moebius d : ℝ) * (1 / (r : ℝ)) *
                ((-1 : ℝ) ^ ArithmeticFunction.cardFactors (c / d ^ 2)) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    rw [OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1.moebius_eq_sum_sq_divisors hc1,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have h2 :
      (∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          (ArithmeticFunction.moebius d : ℝ) *
            ∑ r ∈ Finset.Icc 1 (X / d ^ 2),
              (1 / (r : ℝ)) *
                ∑ k ∈ Finset.Icc 1 (X / (d ^ 2 * r)),
                  ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k)) =
        ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          ∑ r ∈ Finset.Icc 1 (X / d ^ 2),
            ∑ k ∈ Finset.Icc 1 (X / (d ^ 2 * r)),
              (ArithmeticFunction.moebius d : ℝ) * (1 / (r : ℝ)) *
                ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1, h2]
  set S1 : Finset ((Σ _ : ℕ, ℕ) × ℕ) :=
    ((Finset.Icc 1 X).sigma fun c => (Finset.Icc 1 c).filter fun d => d ^ 2 ∣ c).biUnion
      fun cd => (Finset.Icc 1 (X / cd.1)).image fun r => (cd, r)
  set S2 : Finset ((Σ _ : ℕ, ℕ) × ℕ) :=
    ((Finset.Icc 1 (Nat.sqrt X)).sigma fun d => Finset.Icc 1 (X / d ^ 2)).biUnion
      fun dr => (Finset.Icc 1 (X / (dr.1 ^ 2 * dr.2))).image fun k => (dr, k)
  have hS1_eq :
      (∑ c ∈ Finset.Icc 1 X,
          ∑ d ∈ (Finset.Icc 1 c).filter (fun d => d ^ 2 ∣ c),
            ∑ r ∈ Finset.Icc 1 (X / c),
              (ArithmeticFunction.moebius d : ℝ) * (1 / (r : ℝ)) *
                ((-1 : ℝ) ^ ArithmeticFunction.cardFactors (c / d ^ 2))) =
        ∑ p ∈ S1,
          (ArithmeticFunction.moebius p.1.2 : ℝ) * (1 / (p.2 : ℝ)) *
            ((-1 : ℝ) ^ ArithmeticFunction.cardFactors (p.1.1 / p.1.2 ^ 2)) := by
    have hsig :
        (∑ c ∈ Finset.Icc 1 X,
            ∑ d ∈ (Finset.Icc 1 c).filter (fun d => d ^ 2 ∣ c),
              ∑ r ∈ Finset.Icc 1 (X / c),
                (ArithmeticFunction.moebius d : ℝ) * (1 / (r : ℝ)) *
                  ((-1 : ℝ) ^ ArithmeticFunction.cardFactors (c / d ^ 2))) =
          ∑ cd ∈ (Finset.Icc 1 X).sigma (fun c => (Finset.Icc 1 c).filter (fun d => d ^ 2 ∣ c)),
            ∑ r ∈ Finset.Icc 1 (X / cd.1),
              (ArithmeticFunction.moebius cd.2 : ℝ) * (1 / (r : ℝ)) *
                ((-1 : ℝ) ^ ArithmeticFunction.cardFactors (cd.1 / cd.2 ^ 2)) :=
      Finset.sum_sigma' _ _ _
    rw [hsig]
    dsimp only [S1]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun cd _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    · intro x _ y _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨r1, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨r2, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hS2_eq :
      (∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          ∑ r ∈ Finset.Icc 1 (X / d ^ 2),
            ∑ k ∈ Finset.Icc 1 (X / (d ^ 2 * r)),
              (ArithmeticFunction.moebius d : ℝ) * (1 / (r : ℝ)) *
                ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k)) =
        ∑ q ∈ S2,
          (ArithmeticFunction.moebius q.1.1 : ℝ) * (1 / (q.1.2 : ℝ)) *
            ((-1 : ℝ) ^ ArithmeticFunction.cardFactors q.2) := by
    have hsig :
        (∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
            ∑ r ∈ Finset.Icc 1 (X / d ^ 2),
              ∑ k ∈ Finset.Icc 1 (X / (d ^ 2 * r)),
                (ArithmeticFunction.moebius d : ℝ) * (1 / (r : ℝ)) *
                  ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k)) =
          ∑ dr ∈ (Finset.Icc 1 (Nat.sqrt X)).sigma (fun d => Finset.Icc 1 (X / d ^ 2)),
            ∑ k ∈ Finset.Icc 1 (X / (dr.1 ^ 2 * dr.2)),
              (ArithmeticFunction.moebius dr.1 : ℝ) * (1 / (dr.2 : ℝ)) *
                ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k) :=
      Finset.sum_sigma' _ _ _
    rw [hsig]
    dsimp only [S2]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun dr _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    · intro x _ y _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨k2, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  rw [hS1_eq, hS2_eq]
  refine Finset.sum_nbij'
    (fun p : (Σ _ : ℕ, ℕ) × ℕ => ((⟨p.1.2, p.2⟩ : Σ _ : ℕ, ℕ), p.1.1 / p.1.2 ^ 2))
    (fun q : (Σ _ : ℕ, ℕ) × ℕ => ((⟨q.1.1 ^ 2 * q.2, q.1.1⟩ : Σ _ : ℕ, ℕ), q.1.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨c, d⟩, r⟩ hp
    simp only [S1, S2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq] at hp ⊢
    rcases hp with ⟨⟨c0, d0⟩, ⟨⟨hc1, hcX⟩, ⟨hd1, hdc⟩, hd2c⟩, r0, ⟨hr1, hrX⟩, hcd, hr_eq⟩
    cases hcd
    cases hr_eq
    dsimp only at hc1 hcX hd1 hdc hd2c hr1 hrX ⊢
    have hd2_pos : 0 < d ^ 2 := by positivity
    have hd2_le_c : d ^ 2 ≤ c := Nat.le_of_dvd (by omega) hd2c
    have hcr_le : c * r ≤ X := by
      calc c * r ≤ c * (X / c) := Nat.mul_le_mul_left c hrX
        _ ≤ X := Nat.mul_div_le X c
    have hd2r_le : d ^ 2 * r ≤ X := le_trans (Nat.mul_le_mul_right r hd2_le_c) hcr_le
    have hd2rk_eq : d ^ 2 * r * (c / d ^ 2) = c * r := by
      calc d ^ 2 * r * (c / d ^ 2) = (d ^ 2 * (c / d ^ 2)) * r := by ring
        _ = c * r := by rw [Nat.mul_div_cancel' hd2c]
    refine ⟨⟨d, r⟩, ⟨⟨hd1, Nat.le_sqrt.mpr (by nlinarith)⟩, hr1,
        (Nat.le_div_iff_mul_le hd2_pos).mpr (by nlinarith)⟩,
      c / d ^ 2, ⟨Nat.div_pos hd2_le_c hd2_pos,
        (Nat.le_div_iff_mul_le (Nat.mul_pos hd2_pos hr1)).mpr (by nlinarith)⟩, rfl, rfl⟩
  · rintro ⟨⟨d, r⟩, k⟩ hq
    simp only [S1, S2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq] at hq ⊢
    rcases hq with ⟨⟨d0, r0⟩, ⟨⟨hd1, hdsq⟩, hr1, hrX⟩, k0, ⟨hk1, hkX⟩, hdr, hk_eq⟩
    cases hdr
    cases hk_eq
    dsimp only at hd1 hdsq hr1 hrX hk1 hkX ⊢
    have hd2_pos : 0 < d ^ 2 := by positivity
    have hd2rk_le : d ^ 2 * r * k ≤ X := by
      calc d ^ 2 * r * k ≤ d ^ 2 * r * (X / (d ^ 2 * r)) := Nat.mul_le_mul_left _ hkX
        _ ≤ X := Nat.mul_div_le X (d ^ 2 * r)
    have hd2k_pos : 0 < d ^ 2 * k := Nat.mul_pos hd2_pos (by omega)
    have hd2k_le : d ^ 2 * k ≤ X := by
      have : d ^ 2 * k ≤ d ^ 2 * k * r := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have hd_le_d2k : d ≤ d ^ 2 * k := by nlinarith
    refine ⟨⟨d ^ 2 * k, d⟩, ⟨⟨hd2k_pos, hd2k_le⟩, ⟨hd1, hd_le_d2k⟩, dvd_mul_right (d ^ 2) k⟩,
      r, ⟨hr1, (Nat.le_div_iff_mul_le hd2k_pos).mpr (by nlinarith)⟩, rfl, rfl⟩
  · rintro ⟨⟨c, d⟩, r⟩ hp
    simp only [S1, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq] at hp
    rcases hp with ⟨⟨c0, d0⟩, ⟨_, _, hd2c⟩, r0, _, hcd, hr_eq⟩
    cases hcd
    cases hr_eq
    dsimp only at hd2c ⊢
    ext
    · simp only [Nat.mul_div_cancel' hd2c]
    · rfl
    · rfl
  · rintro ⟨⟨d, r⟩, k⟩ hq
    simp only [S2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_Icc, Prod.mk.injEq] at hq
    rcases hq with ⟨⟨d0, r0⟩, ⟨⟨hd1, _⟩, _⟩, k0, _, hdr, hk_eq⟩
    cases hdr
    cases hk_eq
    dsimp only at hd1 ⊢
    have hd2_pos : 0 < d ^ 2 := by positivity
    ext
    · rfl
    · rfl
    · exact Nat.mul_div_cancel_left k hd2_pos
  · rintro ⟨⟨c, d⟩, r⟩ _
    rfl
