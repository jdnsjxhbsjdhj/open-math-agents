import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-!
# Six repeated odd prime factors in the exponent-eight branch of Erdős 1052

A prime chain starting from 7 may continue to 13, but its next doubling
step would give the composite 25. This lowers the factors for 7 and 13
to 32/25 and 28/25. The two divisibility alternatives leave four possible
initial supports. A finite Euler-product certificate for each group of
extensions excludes supports of cardinality at most five, including those
with arbitrarily large last primes.

The forced alternatives, smooth reciprocal argument, and finite-cover
argument follow reduction R1 of this same step. The sharper weights and
the five-prime support certificates are specific to this reduction.
-/

namespace OMA.SixPrimeChoices

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

theorem simple_mod_of_three_free {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hn3 : ¬ 3 ∣ n) :
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1 := by
  intro p hp _ hsimple
  have h0 : p % 3 ≠ 0 := fun h => hn3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hp))
  by_contra hne
  have hd : 3 ∣ 1 + p ^ n.factorization p := by rw [hsimple, pow_one]; omega
  exact hn3 (dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn hp hd))


theorem forced_choices {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (ha : 18913 ∣ n) (hb : 184417 ∣ n) :
    (7 ∈ S ∨ 18913 ∈ S) ∧ (184417 ∈ S ∨ (41 ∈ S ∧ 173 ∈ S)) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have single {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n) (habsent : p ∉ S) :
      n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn0 hd
    have hsmall : ¬ 2 ≤ n.factorization p :=
      fun h => habsent ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have repeated {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n) (hmod : p % 3 ≠ 1) :
      p ∈ S := by
    by_contra h
    exact hmod (hsimple p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩) hp2 (single hp hp2 hd h))
  constructor
  · by_cases h : 18913 ∈ S
    · exact Or.inr h
    · have he := single (by norm_num : Nat.Prime 18913) (by decide) ha h
      have hpf : 18913 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, ha, hn0⟩
      have hsrc : 7 ^ 2 ∣ 1 + 18913 ^ n.factorization 18913 := by rw [he]; norm_num
      exact Or.inl ((hS 7).mpr ⟨by norm_num, by decide, dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn hpf hsrc)⟩)
  · by_cases h : 184417 ∈ S
    · exact Or.inl h
    · have he := single (by norm_num : Nat.Prime 184417) (by decide) hb h
      have hpf : 184417 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hb, hn0⟩
      have hsrc41 : 41 ∣ 1 + 184417 ^ n.factorization 184417 := by rw [he]; norm_num
      have hsrc173 : 173 ∣ 1 + 184417 ^ n.factorization 184417 := by rw [he]; norm_num
      exact Or.inr ⟨repeated (by norm_num) (by decide) (dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn hpf hsrc41)) (by decide),
        repeated (by norm_num) (by decide) (dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn hpf hsrc173)) (by decide)⟩


end OMA.SixPrimeChoices

namespace Erdos1052SixWeights
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance master_gen one_add_le_B)

theorem weight_bounds (p : ℕ) (hp : 2 ≤ p) :
    1 + 1/(p:ℚ) ≤ (if p = 7 then (32/25 : ℚ) else if p = 13 then 28/25 else ((p:ℚ)+1)/((p:ℚ)-1)) ∧ (if p = 7 then (32/25 : ℚ) else if p = 13 then 28/25 else ((p:ℚ)+1)/((p:ℚ)-1)) ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  by_cases h7 : p = 7
  · subst p; norm_num
  by_cases h13 : p = 13
  · subst p; norm_num
  simp only [if_neg h7, if_neg h13]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem weight_step {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : c ∣ p+1)
    (hn : (if c = 7 then (32/25 : ℚ) else if c = 13 then 28/25 else ((c:ℚ)+1)/((c:ℚ)-1)) ≠ ((c:ℚ)+1)/((c:ℚ)-1)) :
    (1+1/(c:ℚ))*(if p = 7 then (32/25 : ℚ) else if p = 13 then 28/25 else ((p:ℚ)+1)/((p:ℚ)-1)) ≤ (if c = 7 then (32/25 : ℚ) else if c = 13 then 28/25 else ((c:ℚ)+1)/((c:ℚ)-1)) := by
  have upper := (weight_bounds p hp.two_le).2
  obtain ⟨j, hj⟩ := hd
  by_cases hc : c = 7
  · subst c
    by_cases h13 : p = 13
    · subst p; norm_num
    have hp1 := hp.one_lt
    have nod : p ≠ 6 := fun eq => (by decide : ¬ Nat.Prime 6) (eq ▸ hp)
    have hb : 20 ≤ p := by omega
    have hq : (20 : ℚ) ≤ p := by exact_mod_cast hb
    change (1+1/(7:ℚ))*_ ≤ 32/25
    calc
      _ ≤ (1+1/(7:ℚ))*(((p:ℚ)+1)/((p:ℚ)-1)) :=
        mul_le_mul_of_nonneg_left upper (by norm_num)
      _ ≤ 32/25 := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        linarith
  by_cases hc' : c = 13
  · subst c
    have hp1 := hp.one_lt
    have h12 : p ≠ 12 := fun eq => (by decide : ¬ Nat.Prime 12) (eq ▸ hp)
    have h25 : p ≠ 25 := fun eq => (by decide : ¬ Nat.Prime 25) (eq ▸ hp)
    have h38 : p ≠ 38 := fun eq => (by decide : ¬ Nat.Prime 38) (eq ▸ hp)
    have hb : 51 ≤ p := by omega
    have hq : (51 : ℚ) ≤ p := by exact_mod_cast hb
    change (1+1/(13:ℚ))*_ ≤ 28/25
    calc
      _ ≤ (1+1/(13:ℚ))*(((p:ℚ)+1)/((p:ℚ)-1)) :=
        mul_le_mul_of_nonneg_left upper (by norm_num)
      _ ≤ 28/25 := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        linarith
  exact False.elim (hn (by simp only [if_neg hc, if_neg hc']))

theorem root_witness {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (ha : 10 ≤ padicValNat 2 n)
    (hmod : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) :
    ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q + 1).primeFactors ⊆ insert 2 S) ∧
      (2 : ℚ) ≤ (1025 / 1024) * (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) *
        ∏ q ∈ L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)) := by
  have hn0 := hn.2.ne'
  have hm : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp hp2 hps
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h => hps ((hS p).2 ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).2 h⟩)
    omega
  have E := kernel_balance hn h2 hs
  have hfilter : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
    ext p
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      obtain ⟨hp, hp2, hsq⟩ := (hS p).1 h
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq, hn0⟩⟩, h⟩
  rw [hfilter] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have he := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase he), Finset.ne_of_mem_erase he⟩
  have hK : ∀ r : ℕ, r.Prime → r ∣ ∏ z ∈ S, z ^ n.factorization z → r ∈ S := by
    intro r hr hd
    obtain ⟨p, hp, hpow⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hr ((hS p).1 hp).1).mp (hr.dvd_of_dvd_pow hpow)]
  have hKpos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
    Finset.prod_pos fun p hp => pow_pos ((hS p).1 hp).1.pos _
  obtain ⟨L, hLP, hleaf, hineq⟩ := master_gen hP hK hKpos E
    (fun p => (if p = 7 then (32/25 : ℚ) else if p = 13 then 28/25 else ((p:ℚ)+1)/((p:ℚ)-1)))
    (fun p hp => weight_bounds p (hP p hp).1.two_le)
    (fun p hp c _ hd _ hn => weight_step (hP p hp).1 (hP p hp).2 hd hn)
  have hratio : ((∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      (∏ p ∈ S, p ^ n.factorization p : ℕ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ 2) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_le_prod (fun p _ => by positivity)
    intro p hp
    obtain ⟨hpp, _, hsq⟩ := (hS p).1 hp
    have he := (hpp.pow_dvd_iff_le_factorization hn0).1 hsq
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p := pow_le_pow_right₀ hp1 he
    have hpositive : (0 : ℚ) < p := by linarith
    have hpos : (0 : ℚ) < (p : ℚ) ^ n.factorization p := pow_pos hpositive _
    rw [add_div, div_self hpos.ne']
    linarith [one_div_le_one_div_of_le (pow_pos hpositive 2) hpow]
  have hbinary : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have hp := pow_le_pow_right₀ (show (1 : ℚ) ≤ 2 by norm_num) hm
    norm_num at hp
    linarith [one_div_le_one_div_of_le (show (0 : ℚ) < 1024 by norm_num) hp]
  refine ⟨L, ?_, hineq.trans ?_⟩
  · intro q hq
    have hqP := hLP hq
    obtain ⟨he, hns⟩ := Finset.mem_filter.mp hqP
    have hpf := Finset.mem_of_mem_erase he
    have hq2 := (hP q hqP).2
    refine ⟨(hP q hqP).1, hq2, hmod q hpf hq2 (hs q hpf hq2 hns), hns, ?_⟩
    intro c hc
    by_cases hc2 : c = 2
    · simp [hc2]
    · exact Finset.mem_insert_of_mem (hleaf q hq c (Nat.prime_of_mem_primeFactors hc) hc2 (Nat.dvd_of_mem_primeFactors hc))
  · apply mul_le_mul_of_nonneg_right (mul_le_mul hbinary hratio (by positivity) (by norm_num))
    apply Finset.prod_nonneg
    intro q hq
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast (hP q (hLP hq)).1.two_le
    exact le_trans (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)) (weight_bounds q (hP q (hLP hq)).1.two_le).1

end Erdos1052SixWeights

namespace Erdos1052SixTail

-- The following three lemmas are from Erdos1052C7 in reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.
theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0


theorem product_le_disjoint (L S C : Finset ℕ) (B : ℕ) (δ : ℚ)
    (hS : ∀ z ∈ S, z.Prime) (hB : 2 ≤ B)
    (hL : ∀ q ∈ L, B < q ∧ 2 ∣ q + 1 ∧ (q + 1).primeFactors ⊆ S)
    (hC : ∀ t ∈ C, 0 < t ∧ t.primeFactors ⊆ S)
    (hsep : ∀ q ∈ L, (q + 1) / 2 ∉ C)
    (hδ : (((B : ℚ) + 2) / B) *
      ((∏ z ∈ S, (z : ℚ) / (z - 1 : ℚ)) - ∑ t ∈ C, 1 / (t : ℚ)) ≤ δ)
    (hδ1 : δ < 1) :
    ∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ 1 / (1 - δ) := by
  let half (q : ℕ) := (q + 1) / 2
  have hx (q : ℕ) (hq : q ∈ L) : 2 * half q = q + 1 := by
    obtain ⟨_, heven, _⟩ := hL q hq
    exact Nat.mul_div_cancel' heven
  have hinj : ∀ u ∈ L, ∀ v ∈ L, half u = half v → u = v := by
    intro u hu v hv eq
    have hu' := hx u hu
    have hv' := hx v hv
    rw [eq] at hu'
    omega
  have disj : Disjoint C (L.image half) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht'
    exact hsep q hq ht
  have hs := smooth_recip S hS (C ∪ L.image half) (by
    intro t ht
    rcases Finset.mem_union.mp ht with hc | hl
    · obtain ⟨hpos, hsupp⟩ := hC t hc
      exact ⟨hpos.ne', fun r hr hd => hsupp (Nat.mem_primeFactors.mpr ⟨hr, hd, hpos.ne'⟩)⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hl
      have he := hx q hq
      refine ⟨by omega, fun r hr hd => (hL q hq).2.2 ?_⟩
      apply Nat.mem_primeFactors.mpr
      refine ⟨hr, ?_, by omega⟩
      rw [← he]
      exact hd.trans (dvd_mul_left _ _))
  rw [Finset.sum_union disj, Finset.sum_image hinj] at hs
  let c : ℚ := ((B : ℚ) + 2) / B
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint (q : ℕ) (hq : q ∈ L) :
      2 / ((q : ℚ) - 1) ≤ c * (1 / (half q : ℚ)) := by
    have hqℕ : B + 1 ≤ q := (hL q hq).1
    have hqℚ : (B : ℚ) + 1 ≤ q := by exact_mod_cast hqℕ
    have he : 2 * (half q : ℚ) = (q : ℚ) + 1 := by exact_mod_cast hx q hq
    have ht : 0 < (half q : ℚ) := by linarith
    dsimp [c]
    rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (mul_pos (by linarith) ht)]
    nlinarith [congrArg (fun x : ℚ => (B : ℚ) * x) he]
  have hsum : (∑ q ∈ L, 2 / ((q : ℚ) - 1)) ≤ δ := by
    calc
      _ ≤ ∑ q ∈ L, c * (1 / (half q : ℚ)) := Finset.sum_le_sum hpoint
      _ = c * ∑ q ∈ L, 1 / (half q : ℚ) := (Finset.mul_sum ..).symm
      _ ≤ c * ((∏ z ∈ S, (z : ℚ) / (z - 1 : ℚ)) - ∑ t ∈ C, 1 / (t : ℚ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      _ ≤ δ := hδ
  have hp (q : ℕ) (hq : q ∈ L) : (0 : ℚ) < (q : ℚ) - 1 := by
    have ht := (hL q hq).1
    have hq' : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    linarith
  have heq : (∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1)) =
      ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) := by
    apply Finset.prod_congr rfl
    intro q hq
    field_simp [(hp q hq).ne']
    ring
  rw [heq, le_div_iff₀ (by linarith)]
  have hprod : 0 ≤ ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => by have := hp q hq; positivity
  have hbig := one_sub_sum_mul_prod_le L (fun q => 2 / ((q : ℚ) - 1))
    (fun q hq => by have := hp q hq; positivity)
  calc
    _ = (1 - δ) * ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) := mul_comm _ _
    _ ≤ (1 - ∑ q ∈ L, 2 / ((q : ℚ) - 1)) * ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hprod
    _ ≤ 1 := hbig

theorem excluded (S C Q : Finset ℕ) (B : ℕ) (δ K : ℚ)
    (hS : ∀ z ∈ S, z.Prime) (hB : 2 ≤ B)
    (hC : ∀ t ∈ C, 0 < t ∧ t.primeFactors ⊆ insert 2 S)
    (hQ : ∀ q ∈ Q, 1 < q)
    (hcover : ∀ q : ℕ, q.Prime → q ≠ 2 → q % 3 = 1 → q ∉ S →
      (q + 1).primeFactors ⊆ insert 2 S → q ∉ Q → B < q ∧ (q + 1) / 2 ∉ C)
    (hδ : (((B : ℚ) + 2) / B) *
      ((∏ z ∈ insert 2 S, (z : ℚ) / (z - 1 : ℚ)) - ∑ t ∈ C, 1 / (t : ℚ)) ≤ δ)
    (hδ1 : δ < 1) (hK : 0 ≤ K)
    (hnum : K * (∏ q ∈ Q, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1))) * (1 / (1 - δ)) < 2)
    (hwit : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q + 1).primeFactors ⊆ insert 2 S) ∧
      (2 : ℚ) ≤ K * ∏ q ∈ L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1))) : False := by
  obtain ⟨L, hroot, htwo⟩ := hwit
  let β : ℕ → ℚ := fun q => (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1))
  have hβ {q : ℕ} (hq : 1 < q) : 1 ≤ β q := by
    exact le_trans (show (1:ℚ) ≤ 1+1/(q:ℚ) by linarith [show (0:ℚ) ≤ 1/(q:ℚ) by positivity]) (Erdos1052SixWeights.weight_bounds q hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q ∈ Q) β
  have hsmall : L.filter (fun q => q ∈ Q) ⊆ Q := fun q hq => (Finset.mem_filter.mp hq).2
  have hsmall_le := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsmall
    (fun q hq => (zero_le_one.trans (hβ (hQ q (hsmall hq)))))
    (fun q hq _ => hβ (hQ q hq))
  have htail (q : ℕ) (hq : q ∈ L.filter (fun q => q ∉ Q)) :
      B < q ∧ 2 ∣ q + 1 ∧ (q + 1).primeFactors ⊆ insert 2 S ∧ (q + 1) / 2 ∉ C := by
    obtain ⟨hqL, hqQ⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hne, hm, hns, hsupp⟩ := hroot q hqL
    obtain ⟨hlt, hnc⟩ := hcover q hp hne hm hns hsupp hqQ
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hne
    exact ⟨hlt, by omega, hsupp, hnc⟩
  have htail_le := product_le_disjoint (L.filter (fun q => q ∉ Q)) (insert 2 S) C B δ
    (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hm
                    · exact Nat.prime_two
                    · exact hS _ hm) hB
    (fun q hq => ⟨(htail q hq).1, (htail q hq).2.1, (htail q hq).2.2.1⟩)
    hC (fun q hq => (htail q hq).2.2.2) hδ hδ1
  change (2 : ℚ) ≤ K * ∏ q ∈ L, β q at htwo
  rw [← hsplit] at htwo
  have htail0 : 0 ≤ ∏ q ∈ L.filter (fun q => q ∉ Q), β q := by
    apply Finset.prod_nonneg
    intro q hq
    exact zero_le_one.trans (hβ (hroot q (Finset.mem_filter.mp hq).1).1.one_lt)
  have hQ0 : 0 ≤ ∏ q ∈ Q, β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ (hQ q hq))
  have hrel : (∏ q ∈ L.filter (fun q => q ∉ Q), β q) ≤
      ∏ q ∈ L.filter (fun q => q ∉ Q), ((q:ℚ)+1)/((q:ℚ)-1) :=
    Finset.prod_le_prod (fun q hq => zero_le_one.trans (hβ (hroot q (Finset.mem_filter.mp hq).1).1.one_lt))
      (fun q hq => (Erdos1052SixWeights.weight_bounds q (hroot q (Finset.mem_filter.mp hq).1).1.two_le).2)
  have hab := mul_le_mul hsmall_le (hrel.trans htail_le) htail0 hQ0
  have hh := htwo.trans (mul_le_mul_of_nonneg_left hab hK)
  exact (not_lt_of_ge hh) (mul_assoc K _ _ ▸ hnum)



end Erdos1052SixTail

namespace Erdos1052SixCases

private theorem finite_root_cover {F S C Q : Finset ℕ} {B d : ℕ}
    (hf : F ⊆ S) (hs : ∀ p ∈ S, p ∈ F ∨ d ≤ p)
    (small : ∀ i : Fin (B+1), let q := i.val; q.Prime → q ≠ 2 → q % 3 = 1 → q ∉ F →
       (∀ p ∈ (q+1).primeFactors, p ∈ insert 2 F ∨ d ≤ p) → q ∈ Q)
    (half : ∀ t ∈ C, let q := 2*t-1; q.Prime → q % 3 = 1 → q ∉ F → q ∈ Q)
    (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hm : q % 3 = 1) (hF : q ∉ S)
    (hpf : (q+1).primeFactors ⊆ insert 2 S) (nout : q ∉ Q) : B < q ∧ (q+1)/2 ∉ C := by
  have noF : q ∉ F := fun h => hF (hf h)
  constructor
  · by_contra! hb
    apply nout
    apply small ⟨q, by omega⟩ hq h2 hm noF
    intro p hp
    rcases Finset.mem_insert.mp (hpf hp) with rfl | hp'
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact (hs p hp').imp_left (fun ht => Finset.mem_insert_of_mem ht)
  · intro hi
    have odd := (hq.odd_of_ne_two h2)
    obtain ⟨k,hk⟩ := odd
    have he : 2*((q+1)/2)-1=q := by omega
    have hh := half _ hi
    dsimp only at hh
    rw [he] at hh
    exact nout (hh hq hm noF)

private theorem contradiction_of_certificate (S F C Q : Finset ℕ) (B d : ℕ) (E V δ : ℚ)
    (hp : ∀ p ∈ S, p.Prime) (hf : F ⊆ S) (hs : ∀ p ∈ S, p ∈ F ∨ d ≤ p)
    (hB : 2 ≤ B)
    (hC : ∀ t ∈ C, 0<t ∧ t.primeFactors ⊆ insert 2 F) (hQ : ∀ q∈Q, 1<q)
    (small : ∀ i : Fin (B+1), let q := i.val; q.Prime → q ≠ 2 → q % 3 = 1 → q ∉ F →
       (∀ p ∈ (q+1).primeFactors, p ∈ insert 2 F ∨ d ≤ p) → q ∈ Q)
    (half : ∀ t ∈ C, let q := 2*t-1; q.Prime → q % 3 = 1 → q ∉ F → q ∈ Q)
    (hEuler : (∏ z ∈ insert 2 S, (z:ℚ)/((z:ℚ)-1)) ≤ E)
    (hpref : (1025/1024 : ℚ)*(∏ z∈S, (1+1/(z:ℚ)^2)) ≤ V)
    (hδ : (((B:ℚ)+2)/B)*(E-∑ t∈C, 1/(t:ℚ)) ≤ δ) (hδ1 : δ<1)
    (hV : 0≤V) (hnumeric : V*(∏ q∈Q, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))*(1/(1-δ))<2)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  apply Erdos1052SixTail.excluded S C Q B δ V hp hB
  · intro t ht
    obtain ⟨htpos, hsup⟩ := hC t ht
    exact ⟨htpos, hsup.trans (Finset.insert_subset_insert _ hf)⟩
  · exact hQ
  · exact finite_root_cover hf hs small half
  · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hEuler _) ?_) hδ
    positivity
  · exact hδ1
  · exact hV
  · exact hnumeric
  · obtain ⟨L, hL, hab⟩ := w
    refine ⟨L, hL, hab.trans (mul_le_mul_of_nonneg_right hpref (Finset.prod_nonneg (fun q hq => ?_)))⟩
    have hl : (1:ℚ) < q := by exact_mod_cast (hL q hq).1.one_lt
    exact le_trans (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)) (Erdos1052SixWeights.weight_bounds q (hL q hq).1.two_le).1

private theorem product_bound {S F : Finset ℕ} {r : ℕ} (f : ℕ → ℚ) (b : ℚ)
    (hf : F ⊆ S) (hc : (S \ F).card ≤ r) (hb : 1 ≤ b)
    (h0 : ∀ p ∈ S, 0 ≤ f p) (h1 : ∀ p ∈ S, p ∉ F → f p ≤ b) :
    (∏ p ∈ S, f p) ≤ b^r * ∏ p ∈ F, f p := by
  have le : (∏ p ∈ S \ F, f p) ≤ ∏ _p ∈ S \ F, b :=
    Finset.prod_le_prod (fun p hp => h0 p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => h1 p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2)
  rw [Finset.prod_const] at le
  rw [← Finset.prod_sdiff (f := f) hf]
  exact mul_le_mul_of_nonneg_right (le.trans (pow_le_pow_right₀ hb hc))
    (Finset.prod_nonneg (fun p hp => h0 p (hf hp)))

private theorem control_extra {S F : Finset ℕ} {d r : ℕ} (hp : ∀ p ∈ S, p.Prime)
    (h2 : 2 ∉ S) (hf : F ⊆ S) (hc : (S \ F).card ≤ r)
    (hd : 2 ≤ d) (hr : ∀ p ∈ S, p ∉ F → d ≤ p) :
    (∏ p ∈ insert 2 S, (p:ℚ)/((p:ℚ)-1)) ≤
      2 * (((d:ℚ)/((d:ℚ)-1))^r * ∏ p ∈ F, (p:ℚ)/((p:ℚ)-1)) ∧
    (1025/1024 : ℚ)*(∏ p ∈ S, (1+1/(p:ℚ)^2)) ≤
      (1025/1024)*((1+1/(d:ℚ)^2)^r * ∏ p ∈ F, (1+1/(p:ℚ)^2)) := by
  have hD : (2:ℚ) ≤ d := by exact_mod_cast hd
  constructor
  · rw [Finset.prod_insert h2]
    norm_num only [Nat.cast_ofNat, show (2:ℚ)-1=1 by norm_num, div_one]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply product_bound _ _ hf hc
    · rw [le_div_iff₀ (by linarith)]; linarith
    · intro p hin
      have hP : (2:ℚ) ≤ p := by exact_mod_cast (hp p hin).two_le
      exact div_nonneg (by linarith) (by linarith)
    · intro p hin hout
      have hP : (d:ℚ) ≤ p := by exact_mod_cast hr p hin hout
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply product_bound _ _ hf hc
    · linarith [show (0:ℚ) ≤ 1/(d:ℚ)^2 by positivity]
    · intro _ _; positivity
    · intro p hin hout
      have hP : (d:ℚ) ≤ p := by exact_mod_cast hr p hin hout
      have hsq : (d:ℚ)^2 ≤ (p:ℚ)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hP) (show 0 ≤ (p:ℚ)+d by positivity)]
      linarith [one_div_le_one_div_of_le (pow_pos (show 0 < (d:ℚ) by linarith) 2) hsq]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_7_17_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({7, 17, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({7, 17, 184417} : Finset ℕ) → 23 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({7, 17, 184417} : Finset ℕ).card = 3 := by decide
  have size : (S \ ({7, 17, 184417} : Finset ℕ)).card ≤ 2 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 23) hr
  apply contradiction_of_certificate S ({7, 17, 184417} : Finset ℕ)
    ({1, 2, 4, 7, 8, 14, 16, 17, 28, 32, 34, 49, 56, 64, 68, 98, 119, 128, 196, 224, 238, 256} : Finset ℕ)
    ({13, 31, 67, 97, 127} : Finset ℕ) 12 23
    (2*(((23:ℚ)/((23:ℚ)-1))^2 * ∏ p ∈ ({7, 17, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(23:ℚ)^2)^2 * ∏ p ∈ ({7, 17, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (8697436841/25706115072:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({7, 17, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_7_17_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 7, 17, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 7, 17, 184417} : Finset ℕ) → 29 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 7, 17, 184417} : Finset ℕ).card = 4 := by decide
  have size : (S \ ({5, 7, 17, 184417} : Finset ℕ)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 29) hr
  apply contradiction_of_certificate S ({5, 7, 17, 184417} : Finset ℕ)
    ({1, 2, 4, 5, 7, 8, 10, 14, 16, 17, 20, 25, 28, 32, 34, 35, 40, 49, 50, 56, 64, 68, 70, 80, 85, 98, 100, 112, 119, 125, 128, 136, 140, 160, 170, 175, 196, 200, 224, 238, 245, 250, 256, 272, 280, 289, 320, 340, 343, 350, 392, 400, 425, 448, 476, 490, 500, 512, 560, 578, 595, 680, 686, 800, 833, 875, 896, 952, 980, 1024, 1088, 1190, 1225, 1250, 1280, 1372} : Finset ℕ)
    ({13, 19, 31, 67, 79, 97, 127, 139, 199, 223, 271, 349, 499, 577} : Finset ℕ) 12 29
    (2*(((29:ℚ)/((29:ℚ)-1))^1 * ∏ p ∈ ({5, 7, 17, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(29:ℚ)^2)^1 * ∏ p ∈ ({5, 7, 17, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (11389207878553/63203051520000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 7, 17, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_7_11_17_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 7, 11, 17, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 7, 11, 17, 184417} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 7, 11, 17, 184417} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({5, 7, 11, 17, 184417} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({5, 7, 11, 17, 184417} : Finset ℕ)
    ({1, 2, 4, 5, 7, 8, 10, 11, 14, 16, 17, 20, 22, 25, 28, 32, 34, 35, 40, 44, 49, 50, 55, 56, 64, 68, 70, 77, 80, 85, 88, 98, 100, 110, 112, 119, 121, 125, 128, 136, 140, 154, 160, 170, 175, 176, 187, 196, 200, 220, 224, 238, 242, 245, 250, 256, 272, 275, 280, 289, 308, 320, 340, 343, 350, 352, 374, 392, 400, 425, 440, 448, 476, 490, 500, 512, 539, 550, 560, 578, 595, 605, 680, 686, 704, 748, 770, 800, 833, 875, 896, 935, 952, 968, 980, 1024, 1078, 1088, 1100, 1190, 1210} : Finset ℕ)
    ({13, 19, 31, 43, 67, 79, 97, 109, 127, 139, 199, 223, 241, 271, 307, 349, 373, 439, 499, 577} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({5, 7, 11, 17, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({5, 7, 11, 17, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (47014862054681/486663496704000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 7, 11, 17, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_7_13_17_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 7, 13, 17, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 7, 13, 17, 184417} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 7, 13, 17, 184417} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({5, 7, 13, 17, 184417} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({5, 7, 13, 17, 184417} : Finset ℕ)
    ({1, 2, 4, 5, 7, 8, 10, 13, 14, 16, 17, 20, 25, 26, 28, 32, 34, 35, 40, 49, 50, 52, 56, 65, 68, 80, 85, 98, 104, 119, 125, 128, 130, 140, 160, 170, 182, 196, 200, 208, 221, 224, 238} : Finset ℕ)
    ({19, 31, 67, 79, 97, 103} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({5, 7, 13, 17, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({5, 7, 13, 17, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (1231650002681/4142721024000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 7, 13, 17, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_7_17_19_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 7, 17, 19, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 7, 17, 19, 184417} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 7, 17, 19, 184417} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({5, 7, 17, 19, 184417} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({5, 7, 17, 19, 184417} : Finset ℕ)
    ({1, 2, 4, 5, 7, 8, 10, 14, 16, 17, 19, 20, 25, 28, 32, 34, 35, 38, 40, 49, 50, 56, 64, 68, 80, 85, 95, 98, 119, 125, 128, 133, 140, 152, 160, 170, 196, 200, 224, 238, 245, 256, 266} : Finset ℕ)
    ({13, 31, 37, 67, 79, 97, 127} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({5, 7, 17, 19, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({5, 7, 17, 19, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (16313159949119/63574834176000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 7, 17, 19, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_7_17_23_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 7, 17, 23, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 7, 17, 23, 184417} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 7, 17, 23, 184417} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({5, 7, 17, 23, 184417} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({5, 7, 17, 23, 184417} : Finset ℕ)
    ({1, 2, 4, 5, 7, 8, 10, 14, 16, 17, 20, 23, 25, 28, 32, 34, 35, 40, 46, 49, 50, 56, 64, 68, 70, 80, 85, 92, 98, 119, 125, 128, 140, 160, 161, 170, 196, 200, 224, 230, 238, 245, 256, 272, 280, 320, 340, 343} : Finset ℕ)
    ({13, 19, 31, 67, 79, 97, 127, 139} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({5, 7, 17, 23, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({5, 7, 17, 23, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (137353865421569/658427083776000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 7, 17, 23, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_7_11_17_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({7, 11, 17, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({7, 11, 17, 184417} : Finset ℕ) → 19 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({7, 11, 17, 184417} : Finset ℕ).card = 4 := by decide
  have size : (S \ ({7, 11, 17, 184417} : Finset ℕ)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 19) hr
  apply contradiction_of_certificate S ({7, 11, 17, 184417} : Finset ℕ)
    ({1, 2, 4, 7, 8, 11, 14, 16, 17, 22, 28, 32, 34, 44, 49, 56, 64, 68, 77, 88, 98, 119, 128, 176, 196, 224, 238, 242, 256, 272} : Finset ℕ)
    ({13, 31, 43, 67, 97, 127} : Finset ℕ) 12 19
    (2*(((19:ℚ)/((19:ℚ)-1))^1 * ∏ p ∈ ({7, 11, 17, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(19:ℚ)^2)^1 * ∏ p ∈ ({7, 11, 17, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (353581959169/1156775178240:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({7, 11, 17, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_7_11_13_17_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({7, 11, 13, 17, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({7, 11, 13, 17, 184417} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({7, 11, 13, 17, 184417} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({7, 11, 13, 17, 184417} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({7, 11, 13, 17, 184417} : Finset ℕ)
    ({1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 26, 28, 32, 44, 56, 68, 77, 88, 98} : Finset ℕ)
    ({31} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({7, 11, 13, 17, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({7, 11, 13, 17, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (2833167329543/6379790376960:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({7, 11, 13, 17, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_7_13_17_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({7, 13, 17, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({7, 13, 17, 184417} : Finset ℕ) → 19 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({7, 13, 17, 184417} : Finset ℕ).card = 4 := by decide
  have size : (S \ ({7, 13, 17, 184417} : Finset ℕ)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 19) hr
  apply contradiction_of_certificate S ({7, 13, 17, 184417} : Finset ℕ)
    ({1, 2, 4, 7, 8, 13, 14, 16, 17, 26, 28, 32, 56, 68, 98, 104, 119} : Finset ℕ)
    ({31} : Finset ℕ) 12 19
    (2*(((19:ℚ)/((19:ℚ)-1))^1 * ∏ p ∈ ({7, 13, 17, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(19:ℚ)^2)^1 * ∏ p ∈ ({7, 13, 17, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (35718491105/80305053696:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({7, 13, 17, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_7_17_19_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({7, 17, 19, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({7, 17, 19, 184417} : Finset ℕ) → 23 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({7, 17, 19, 184417} : Finset ℕ).card = 4 := by decide
  have size : (S \ ({7, 17, 19, 184417} : Finset ℕ)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 23) hr
  apply contradiction_of_certificate S ({7, 17, 19, 184417} : Finset ℕ)
    ({1, 2, 4, 7, 8, 14, 16, 17, 19, 28, 32, 34, 38, 56, 68, 98, 119, 128, 133} : Finset ℕ)
    ({13, 31, 37, 67} : Finset ℕ) 12 23
    (2*(((23:ℚ)/((23:ℚ)-1))^1 * ∏ p ∈ ({7, 17, 19, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(23:ℚ)^2)^1 * ∏ p ∈ ({7, 17, 19, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (924971127769/2797292703744:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({7, 17, 19, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_17_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({17, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({17, 18913, 184417} : Finset ℕ) → 23 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({17, 18913, 184417} : Finset ℕ).card = 3 := by decide
  have size : (S \ ({17, 18913, 184417} : Finset ℕ)).card ≤ 2 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 23) hr
  apply contradiction_of_certificate S ({17, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 8, 16, 17, 32, 34, 68, 128} : Finset ℕ)
    ({7, 31, 67} : Finset ℕ) 12 23
    (2*(((23:ℚ)/((23:ℚ)-1))^2 * ∏ p ∈ ({17, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(23:ℚ)^2)^2 * ∏ p ∈ ({17, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (22990066850471/81025674706944:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({17, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_17_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 17, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 17, 18913, 184417} : Finset ℕ) → 29 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 17, 18913, 184417} : Finset ℕ).card = 4 := by decide
  have size : (S \ ({5, 17, 18913, 184417} : Finset ℕ)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 29) hr
  apply contradiction_of_certificate S ({5, 17, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 5, 8, 10, 16, 17, 20, 25, 32, 34, 40, 50, 64, 68, 80, 85, 100, 125, 128, 136, 160, 170, 200, 250, 256, 272, 289, 320, 340, 400, 425, 500, 512, 544, 578, 625, 640, 680, 800, 850, 1000, 1024, 1088, 1156, 1250, 1280, 1360, 1445, 1600, 1700, 2000, 2048, 2125, 2176, 2312, 2720, 3125, 3200, 3400, 4000} : Finset ℕ)
    ({7, 19, 31, 67, 79, 127, 199, 271, 499, 577, 1087, 1249, 1279, 1699, 1999, 2311, 2719} : Finset ℕ) 12 29
    (2*(((29:ℚ)/((29:ℚ)-1))^1 * ∏ p ∈ ({5, 17, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(29:ℚ)^2)^1 * ∏ p ∈ ({5, 17, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (16929533685556901/142297155993600000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 17, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_7_17_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 7, 17, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 7, 17, 18913, 184417} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 7, 17, 18913, 184417} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({5, 7, 17, 18913, 184417} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({5, 7, 17, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 5, 7, 8, 10, 14, 16, 17, 20, 25, 28, 32, 34, 35, 40, 50, 56, 68, 80, 85, 98, 119, 125, 128, 140, 160, 170, 196} : Finset ℕ)
    ({13, 19, 31, 67, 79} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({5, 7, 17, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({5, 7, 17, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (873445915610519/3515576795136000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 7, 17, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_11_17_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 11, 17, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 11, 17, 18913, 184417} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 11, 17, 18913, 184417} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({5, 11, 17, 18913, 184417} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({5, 11, 17, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 5, 8, 10, 11, 16, 17, 20, 22, 25, 32, 34, 40, 44, 50, 55, 64, 68, 80, 85, 88, 100, 110, 121, 125, 128, 136, 160, 170, 176, 187, 200, 220, 242, 250, 256, 272, 275, 289, 320, 340, 352, 374, 400, 425, 440, 500, 512, 550, 578, 605, 680, 704, 748, 800, 935, 968, 1024, 1088, 1100, 1210, 1250, 1280, 1331, 1408, 1445} : Finset ℕ)
    ({7, 19, 31, 43, 67, 79, 109, 127, 199, 241, 271, 373, 439, 499, 577} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({5, 11, 17, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({5, 11, 17, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (49367359614128087/1114103027220480000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 11, 17, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_13_17_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 13, 17, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 13, 17, 18913, 184417} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 13, 17, 18913, 184417} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({5, 13, 17, 18913, 184417} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({5, 13, 17, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 5, 8, 10, 13, 16, 17, 20, 25, 26, 32, 34, 40, 50, 52, 64, 65, 68, 80, 85, 104, 125, 128, 130, 160, 170, 200, 208, 221, 256, 260, 272, 320} : Finset ℕ)
    ({7, 19, 31, 67, 79, 103, 127} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({5, 13, 17, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({5, 13, 17, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (1630848677707487/13057856667648000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 13, 17, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_17_19_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 17, 19, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 17, 19, 18913, 184417} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 17, 19, 18913, 184417} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({5, 17, 19, 18913, 184417} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({5, 17, 19, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 5, 8, 10, 16, 17, 19, 20, 25, 32, 34, 38, 50, 68, 80, 85, 95, 125, 128, 152} : Finset ℕ)
    ({7, 31, 37, 67} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({5, 17, 19, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({5, 17, 19, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (6217431035865119/28626839617536000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 17, 19, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_17_23_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 17, 23, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 17, 23, 18913, 184417} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 17, 23, 18913, 184417} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({5, 17, 23, 18913, 184417} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({5, 17, 23, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 5, 8, 10, 16, 17, 20, 23, 25, 32, 34, 40, 46, 50, 68, 80, 85, 92, 125, 128, 160, 170, 200} : Finset ℕ)
    ({7, 19, 31, 67, 79} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({5, 17, 23, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({5, 17, 23, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (6777680264405687/42354329960448000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 17, 23, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_7_17_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({7, 17, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({7, 17, 18913, 184417} : Finset ℕ) → 11 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({7, 17, 18913, 184417} : Finset ℕ).card = 4 := by decide
  have size : (S \ ({7, 17, 18913, 184417} : Finset ℕ)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 11) hr
  apply contradiction_of_certificate S ({7, 17, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 7, 8, 14, 16, 17, 28, 32, 34, 49, 56, 64, 68, 98, 112, 119, 128, 196, 224, 238, 256, 272, 343, 392, 448, 476} : Finset ℕ)
    ({13, 31, 67, 97, 127, 223} : Finset ℕ) 12 11
    (2*(((11:ℚ)/((11:ℚ)-1))^1 * ∏ p ∈ ({7, 17, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(11:ℚ)^2)^1 * ∏ p ∈ ({7, 17, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (163743202405147/492180751319040:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({7, 17, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_11_17_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({11, 17, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({11, 17, 18913, 184417} : Finset ℕ) → 19 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({11, 17, 18913, 184417} : Finset ℕ).card = 4 := by decide
  have size : (S \ ({11, 17, 18913, 184417} : Finset ℕ)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 19) hr
  apply contradiction_of_certificate S ({11, 17, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 8, 11, 16, 17, 22, 32, 34, 44, 68, 88, 128, 176} : Finset ℕ)
    ({7, 31, 43, 67} : Finset ℕ) 12 19
    (2*(((19:ℚ)/((19:ℚ)-1))^1 * ∏ p ∈ ({11, 17, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(19:ℚ)^2)^1 * ∏ p ∈ ({11, 17, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (81931012220141/331468669255680:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({11, 17, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_11_13_17_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({11, 13, 17, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({11, 13, 17, 18913, 184417} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({11, 13, 17, 18913, 184417} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({11, 13, 17, 18913, 184417} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({11, 13, 17, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 8, 11, 13, 16, 17, 26, 32, 44, 68, 88} : Finset ℕ)
    ({7, 31} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({11, 13, 17, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({11, 13, 17, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (76102359177061/261157133352960:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({11, 13, 17, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_13_17_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({13, 17, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({13, 17, 18913, 184417} : Finset ℕ) → 19 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({13, 17, 18913, 184417} : Finset ℕ).card = 4 := by decide
  have size : (S \ ({13, 17, 18913, 184417} : Finset ℕ)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 19) hr
  apply contradiction_of_certificate S ({13, 17, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 8, 13, 16, 17, 26, 32, 68, 104} : Finset ℕ)
    ({7, 31} : Finset ℕ) 12 19
    (2*(((19:ℚ)/((19:ℚ)-1))^1 * ∏ p ∈ ({13, 17, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(19:ℚ)^2)^1 * ∏ p ∈ ({13, 17, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (11088372743441/36160218464256:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({13, 17, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_17_19_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({17, 19, 18913, 184417} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({17, 19, 18913, 184417} : Finset ℕ) → 23 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({17, 19, 18913, 184417} : Finset ℕ).card = 4 := by decide
  have size : (S \ ({17, 19, 18913, 184417} : Finset ℕ)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 23) hr
  apply contradiction_of_certificate S ({17, 19, 18913, 184417} : Finset ℕ)
    ({1, 2, 4, 8, 16, 17, 19, 32, 38, 68} : Finset ℕ)
    ({7, 31, 37} : Finset ℕ) 12 23
    (2*(((23:ℚ)/((23:ℚ)-1))^1 * ∏ p ∈ ({17, 19, 18913, 184417} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(23:ℚ)^2)^1 * ∏ p ∈ ({17, 19, 18913, 184417} : Finset ℕ), (1+1/(p:ℚ)^2))) (329056685556697/1259580943171584:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({17, 19, 18913, 184417} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_7_17_41_173 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({7, 17, 41, 173} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({7, 17, 41, 173} : Finset ℕ) → 11 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({7, 17, 41, 173} : Finset ℕ).card = 4 := by decide
  have size : (S \ ({7, 17, 41, 173} : Finset ℕ)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 11) hr
  apply contradiction_of_certificate S ({7, 17, 41, 173} : Finset ℕ)
    ({1, 2, 4, 7, 8, 14, 16, 17, 28, 32, 34, 41, 49, 56, 64, 68, 82, 98, 112, 119, 128, 136, 164, 173, 196, 224, 238, 256, 272, 287, 289, 328, 343, 346, 392, 448, 476, 512, 544, 574, 578, 656, 686, 692, 697, 784, 833, 896, 952, 1024, 1088, 1148, 1156, 1211, 1312, 1372, 1384, 1394, 1568, 1666, 1904, 2009, 2023, 2048, 2176, 2312, 2422, 2624, 2744, 2768, 2788, 3332, 3362, 3584, 3808, 4018, 4046} : Finset ℕ)
    ({13, 31, 67, 97, 127, 163, 223, 271, 577, 691, 1087, 1567, 2311, 2767, 3331} : Finset ℕ) 12 11
    (2*(((11:ℚ)/((11:ℚ)-1))^1 * ∏ p ∈ ({7, 17, 41, 173} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(11:ℚ)^2)^1 * ∏ p ∈ ({7, 17, 41, 173} : Finset ℕ), (1+1/(p:ℚ)^2))) (51012983404936549/163199438806118400:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({7, 17, 41, 173} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_7_17_41_173 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 7, 17, 41, 173} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 7, 17, 41, 173} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 7, 17, 41, 173} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({5, 7, 17, 41, 173} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({5, 7, 17, 41, 173} : Finset ℕ)
    ({1, 2, 4, 5, 7, 8, 10, 14, 16, 17, 20, 25, 28, 32, 34, 35, 40, 41, 49, 50, 56, 64, 68, 70, 80, 85, 98, 119, 125, 128, 140, 160, 164, 170, 173, 196, 200, 224, 238, 245, 256, 272, 280, 287, 320, 328, 340} : Finset ℕ)
    ({13, 19, 31, 67, 79, 97, 127, 139} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({5, 7, 17, 41, 173} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({5, 7, 17, 41, 173} : Finset ℕ), (1+1/(p:ℚ)^2))) (35244799514987/167246811648000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 7, 17, 41, 173} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_17_41_173_18913 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({17, 41, 173, 18913} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({17, 41, 173, 18913} : Finset ℕ) → 13 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({17, 41, 173, 18913} : Finset ℕ).card = 4 := by decide
  have size : (S \ ({17, 41, 173, 18913} : Finset ℕ)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 13) hr
  apply contradiction_of_certificate S ({17, 41, 173, 18913} : Finset ℕ)
    ({1, 2, 4, 8, 16, 17, 32, 34, 41, 64, 68, 128, 164, 173, 256, 272} : Finset ℕ)
    ({7, 31, 67, 127} : Finset ℕ) 12 13
    (2*(((13:ℚ)/((13:ℚ)-1))^1 * ∏ p ∈ ({17, 41, 173, 18913} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(13:ℚ)^2)^1 * ∏ p ∈ ({17, 41, 173, 18913} : Finset ℕ), (1+1/(p:ℚ)^2))) (2472391371900163/9037062005391360:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({17, 41, 173, 18913} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_5_17_41_173_18913 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({5, 17, 41, 173, 18913} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({5, 17, 41, 173, 18913} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({5, 17, 41, 173, 18913} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({5, 17, 41, 173, 18913} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({5, 17, 41, 173, 18913} : Finset ℕ)
    ({1, 2, 4, 5, 8, 10, 16, 17, 20, 25, 32, 34, 40, 41, 50, 68, 80, 85, 125, 128, 160, 164, 170, 173, 200} : Finset ℕ)
    ({7, 19, 31, 67, 79} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({5, 17, 41, 173, 18913} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({5, 17, 41, 173, 18913} : Finset ℕ), (1+1/(p:ℚ)^2))) (12165277782412307/75308850044928000:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({5, 17, 41, 173, 18913} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_7_17_41_173_18913 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({7, 17, 41, 173, 18913} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({7, 17, 41, 173, 18913} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({7, 17, 41, 173, 18913} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({7, 17, 41, 173, 18913} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({7, 17, 41, 173, 18913} : Finset ℕ)
    ({1, 2, 4, 7, 8, 14, 17, 28, 32} : Finset ℕ)
    ({13} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({7, 17, 41, 173, 18913} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({7, 17, 41, 173, 18913} : Finset ℕ), (1+1/(p:ℚ)^2))) (253422390949/637040885760:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({7, 17, 41, 173, 18913} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem case_11_17_41_173_18913 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (hc : S.card ≤ 5) (hf : ({11, 17, 41, 173, 18913} : Finset ℕ) ⊆ S)
    (hr : ∀ p ∈ S, p ∉ ({11, 17, 41, 173, 18913} : Finset ℕ) → 5 ≤ p)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  have cardF : ({11, 17, 41, 173, 18913} : Finset ℕ).card = 5 := by decide
  have size : (S \ ({11, 17, 41, 173, 18913} : Finset ℕ)).card ≤ 0 := by rw [Finset.card_sdiff_of_subset hf]; omega
  obtain ⟨he, hv⟩ := control_extra hp h2 hf size (by decide : 2 ≤ 5) hr
  apply contradiction_of_certificate S ({11, 17, 41, 173, 18913} : Finset ℕ)
    ({1, 2, 4, 8, 11, 17, 32, 41, 44, 68} : Finset ℕ)
    ({7} : Finset ℕ) 12 5
    (2*(((5:ℚ)/((5:ℚ)-1))^0 * ∏ p ∈ ({11, 17, 41, 173, 18913} : Finset ℕ), (p:ℚ)/((p:ℚ)-1)))
    ((1025/1024:ℚ)*((1+1/(5:ℚ)^2)^0 * ∏ p ∈ ({11, 17, 41, 173, 18913} : Finset ℕ), (1+1/(p:ℚ)^2))) (163231103127827/478842399129600:ℚ) hp hf
  · intro p hin
    by_cases h : p ∈ ({11, 17, 41, 173, 18913} : Finset ℕ)
    · exact Or.inl h
    · exact Or.inr (hr p hin h)
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact he
  · exact hv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w

private theorem small_prime {p : ℕ} (hp : p.Prime) (hb : p < 32) :
    p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 := by
  let i : Fin 32 := ⟨p,hb⟩
  exact (show ∀ j : Fin 32, j.val.Prime → j.val=2 ∨ j.val=3 ∨ j.val=5 ∨ j.val=7 ∨ j.val=11 ∨
    j.val=13 ∨ j.val=17 ∨ j.val=19 ∨ j.val=23 ∨ j.val=29 ∨ j.val=31 by decide) i hp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem family_7_17_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (h3 : 3 ∉ S) (hc : S.card ≤ 5) (h7 : 7 ∈ S) (h17 : 17 ∈ S) (h184417 : 184417 ∈ S)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  by_cases h5 : 5 ∈ S
  ·
    by_cases h11 : 11 ∈ S
    ·
      apply case_5_7_11_17_184417 hp h2 hc _ _ w
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨h5, h7, h11, h17, h184417⟩
      · intro p hin hout
        by_contra! hlt
        rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide)
    ·
      by_cases h13 : 13 ∈ S
      ·
        apply case_5_7_13_17_184417 hp h2 hc _ _ w
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨h5, h7, h13, h17, h184417⟩
        · intro p hin hout
          by_contra! hlt
          rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h11 hin
      ·
        by_cases h19 : 19 ∈ S
        ·
          apply case_5_7_17_19_184417 hp h2 hc _ _ w
          · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨h5, h7, h17, h19, h184417⟩
          · intro p hin hout
            by_contra! hlt
            rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h11 hin | exact h13 hin
        ·
          by_cases h23 : 23 ∈ S
          ·
            apply case_5_7_17_23_184417 hp h2 hc _ _ w
            · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨h5, h7, h17, h23, h184417⟩
            · intro p hin hout
              by_contra! hlt
              rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h11 hin | exact h13 hin | exact h19 hin
          ·
            apply case_5_7_17_184417 hp h2 hc _ _ w
            · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨h5, h7, h17, h184417⟩
            · intro p hin hout
              by_contra! hlt
              rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h11 hin | exact h13 hin | exact h19 hin | exact h23 hin
  ·
    by_cases h11 : 11 ∈ S
    ·
      by_cases h13 : 13 ∈ S
      ·
        apply case_7_11_13_17_184417 hp h2 hc _ _ w
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨h7, h11, h13, h17, h184417⟩
        · intro p hin hout
          by_contra! hlt
          rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin
      ·
        apply case_7_11_17_184417 hp h2 hc _ _ w
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨h7, h11, h17, h184417⟩
        · intro p hin hout
          by_contra! hlt
          rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin | exact h13 hin
    ·
      by_cases h13 : 13 ∈ S
      ·
        apply case_7_13_17_184417 hp h2 hc _ _ w
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨h7, h13, h17, h184417⟩
        · intro p hin hout
          by_contra! hlt
          rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin | exact h11 hin
      ·
        by_cases h19 : 19 ∈ S
        ·
          apply case_7_17_19_184417 hp h2 hc _ _ w
          · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨h7, h17, h19, h184417⟩
          · intro p hin hout
            by_contra! hlt
            rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin | exact h11 hin | exact h13 hin
        ·
          apply case_7_17_184417 hp h2 hc _ _ w
          · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨h7, h17, h184417⟩
          · intro p hin hout
            by_contra! hlt
            rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin | exact h11 hin | exact h13 hin | exact h19 hin

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem family_17_18913_184417 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (h3 : 3 ∉ S) (hc : S.card ≤ 5) (h17 : 17 ∈ S) (h18913 : 18913 ∈ S) (h184417 : 184417 ∈ S)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  by_cases h5 : 5 ∈ S
  ·
    by_cases h7 : 7 ∈ S
    ·
      apply case_5_7_17_18913_184417 hp h2 hc _ _ w
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨h5, h7, h17, h18913, h184417⟩
      · intro p hin hout
        by_contra! hlt
        rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide)
    ·
      by_cases h11 : 11 ∈ S
      ·
        apply case_5_11_17_18913_184417 hp h2 hc _ _ w
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨h5, h11, h17, h18913, h184417⟩
        · intro p hin hout
          by_contra! hlt
          rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h7 hin
      ·
        by_cases h13 : 13 ∈ S
        ·
          apply case_5_13_17_18913_184417 hp h2 hc _ _ w
          · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨h5, h13, h17, h18913, h184417⟩
          · intro p hin hout
            by_contra! hlt
            rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h7 hin | exact h11 hin
        ·
          by_cases h19 : 19 ∈ S
          ·
            apply case_5_17_19_18913_184417 hp h2 hc _ _ w
            · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨h5, h17, h19, h18913, h184417⟩
            · intro p hin hout
              by_contra! hlt
              rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h7 hin | exact h11 hin | exact h13 hin
          ·
            by_cases h23 : 23 ∈ S
            ·
              apply case_5_17_23_18913_184417 hp h2 hc _ _ w
              · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
                exact ⟨h5, h17, h23, h18913, h184417⟩
              · intro p hin hout
                by_contra! hlt
                rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h7 hin | exact h11 hin | exact h13 hin | exact h19 hin
            ·
              apply case_5_17_18913_184417 hp h2 hc _ _ w
              · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
                exact ⟨h5, h17, h18913, h184417⟩
              · intro p hin hout
                by_contra! hlt
                rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h7 hin | exact h11 hin | exact h13 hin | exact h19 hin | exact h23 hin
  ·
    by_cases h7 : 7 ∈ S
    ·
      apply case_7_17_18913_184417 hp h2 hc _ _ w
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨h7, h17, h18913, h184417⟩
      · intro p hin hout
        by_contra! hlt
        rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin
    ·
      by_cases h11 : 11 ∈ S
      ·
        by_cases h13 : 13 ∈ S
        ·
          apply case_11_13_17_18913_184417 hp h2 hc _ _ w
          · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨h11, h13, h17, h18913, h184417⟩
          · intro p hin hout
            by_contra! hlt
            rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin | exact h7 hin
        ·
          apply case_11_17_18913_184417 hp h2 hc _ _ w
          · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨h11, h17, h18913, h184417⟩
          · intro p hin hout
            by_contra! hlt
            rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin | exact h7 hin | exact h13 hin
      ·
        by_cases h13 : 13 ∈ S
        ·
          apply case_13_17_18913_184417 hp h2 hc _ _ w
          · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨h13, h17, h18913, h184417⟩
          · intro p hin hout
            by_contra! hlt
            rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin | exact h7 hin | exact h11 hin
        ·
          by_cases h19 : 19 ∈ S
          ·
            apply case_17_19_18913_184417 hp h2 hc _ _ w
            · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨h17, h19, h18913, h184417⟩
            · intro p hin hout
              by_contra! hlt
              rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin | exact h7 hin | exact h11 hin | exact h13 hin
          ·
            apply case_17_18913_184417 hp h2 hc _ _ w
            · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨h17, h18913, h184417⟩
            · intro p hin hout
              by_contra! hlt
              rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin | exact h7 hin | exact h11 hin | exact h13 hin | exact h19 hin

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem family_7_17_41_173 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (h3 : 3 ∉ S) (hc : S.card ≤ 5) (h7 : 7 ∈ S) (h17 : 17 ∈ S) (h41 : 41 ∈ S) (h173 : 173 ∈ S)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  by_cases h5 : 5 ∈ S
  ·
    apply case_5_7_17_41_173 hp h2 hc _ _ w
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨h5, h7, h17, h41, h173⟩
    · intro p hin hout
      by_contra! hlt
      rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide)
  ·
    apply case_7_17_41_173 hp h2 hc _ _ w
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨h7, h17, h41, h173⟩
    · intro p hin hout
      by_contra! hlt
      rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem family_17_41_173_18913 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (h3 : 3 ∉ S) (hc : S.card ≤ 5) (h17 : 17 ∈ S) (h41 : 41 ∈ S) (h173 : 173 ∈ S) (h18913 : 18913 ∈ S)
    (w : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q+1).primeFactors ⊆ insert 2 S) ∧
        (2:ℚ) ≤ (1025/1024)*(∏ z∈S, (1+1/(z:ℚ)^2))*(∏ q∈L, (if q = 7 then (32/25 : ℚ) else if q = 13 then 28/25 else ((q:ℚ)+1)/((q:ℚ)-1)))) : False := by
  by_cases h5 : 5 ∈ S
  ·
    apply case_5_17_41_173_18913 hp h2 hc _ _ w
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨h5, h17, h41, h173, h18913⟩
    · intro p hin hout
      by_contra! hlt
      rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide)
  ·
    by_cases h7 : 7 ∈ S
    ·
      apply case_7_17_41_173_18913 hp h2 hc _ _ w
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨h7, h17, h41, h173, h18913⟩
      · intro p hin hout
        by_contra! hlt
        rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin
    ·
      by_cases h11 : 11 ∈ S
      ·
        apply case_11_17_41_173_18913 hp h2 hc _ _ w
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨h11, h17, h41, h173, h18913⟩
        · intro p hin hout
          by_contra! hlt
          rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin | exact h7 hin
      ·
        apply case_17_41_173_18913 hp h2 hc _ _ w
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨h17, h41, h173, h18913⟩
        · intro p hin hout
          by_contra! hlt
          rcases small_prime (hp p hin) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first | omega | exact h2 hin | exact h3 hin | exact hout (by decide) | exact h5 hin | exact h7 hin | exact h11 hin

end Erdos1052SixCases

namespace Erdos1052SixWeights

theorem six_repeated {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hn3 : ¬ 3 ∣ n)
    (ha : 10 ≤ padicValNat 2 n) (h17 : 17 ∈ S) (hx : 18913 ∣ n) (hy : 184417 ∣ n) :
    6 ≤ S.card := by
  have hsimple := OMA.SixPrimeChoices.simple_mod_of_three_free hn hn3
  obtain ⟨hfirst,hsecond⟩ := OMA.SixPrimeChoices.forced_choices hn hS hsimple hx hy
  have hp := fun p (h : p ∈ S) => ((hS p).1 h).1
  have h2 : 2 ∉ S := fun h => ((hS 2).1 h).2.1 rfl
  have h3 : 3 ∉ S := fun h => hn3 ((dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hS 3).1 h).2.2)
  have w := root_witness hn hS ha hsimple
  by_contra! hc
  have hc5 : S.card ≤ 5 := by omega
  rcases hsecond with hy' | ⟨h41,h173⟩
  · rcases hfirst with h7 | hx'
    · exact Erdos1052SixCases.family_7_17_184417 hp h2 h3 hc5 h7 h17 hy' w
    · exact Erdos1052SixCases.family_17_18913_184417 hp h2 h3 hc5 h17 hx' hy' w
  · rcases hfirst with h7 | hx'
    · exact Erdos1052SixCases.family_7_17_41_173 hp h2 h3 hc5 h7 h17 h41 h173 w
    · exact Erdos1052SixCases.family_17_41_173_18913 hp h2 h3 hc5 h17 h41 h173 hx' w

end Erdos1052SixWeights

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 6 →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    n.factorization 17 % 16 = 8 → 18913 ∣ n → 184417 ∣ n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 7 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    n.factorization 17 % 16 = 8 → 18913 ∣ n → 184417 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hc hna hthree heven ha hsimple hmod hex hpar hsupply ha8 h17 hnot17 hq hqr hqr24 h3a h11a h19a h41a he17 hx hy
  have hsix := Erdos1052SixWeights.six_repeated hn hS hthree (show 10 ≤ padicValNat 2 n by omega) h17 hx hy
  by_cases h : S.card = 6
  · exact (hA n hn S hS h hna hthree heven ha hsimple hmod hex hpar hsupply ha8 h17 hnot17 hq hqr hqr24 h3a h11a h19a h41a he17 hx hy).trans (le_max_left _ _)
  · exact (hB n hn S hS (by omega) hna hthree heven ha hsimple hmod hex hpar hsupply ha8 h17 hnot17 hq hqr hqr24 h3a h11a h19a h41a he17 hx hy).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R2
