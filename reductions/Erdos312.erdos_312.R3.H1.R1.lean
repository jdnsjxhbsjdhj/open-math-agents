import OMAReductions.R_Erdos312_erdos_312_R3
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos312.erdos_312.R3.H1.R1 of step Erdos312.erdos_312.R3.H1
-- Credit: @erubboli

/-!
Linear-cost pruning for the compressed prime case of Erdős 312.
Put t=cK. Remove *all* primes ≤ max(t,t log t) and all multiplicities
at most log p. The first cost is bounded by Chebyshev's theta estimate;
the second follows by double counting log prime divisors of integers up
to floor(exp t). The remaining two bands are separated by comparing the
reciprocal mass at p to log p / t. Their linear estimates are inputs.

The small-multiplicity idea is related to the t-cutoff reduction
`Erdos312.erdos_312.R1.H1.R2`; the larger cutoff and the finite divisibility
count below are proved here. For the band threshold see Cinna Davis,
<https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-312-unit-fractions/heavy-primes.md>.
-/

namespace OMA.R_Erdos312_erdos_312_R3_H1_R1

open Finset Real

/-- Large primes of mass at most log p / t, after low-multiplicity pruning. -/
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p ∧ max t (t * log t) < (p:ℝ) ∧ (p:ℝ) < exp t ∧
      log p < (A.count p:ℝ) ∧ A.count p < p ∧ t * (A.count p:ℝ) ≤ p * log p) →
    (∀ S ≤ A, (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1 →
      (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1 - exp (-t)) →
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ C*t

/-- Large primes of mass greater than log p / t. -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p ∧ max t (t * log t) < (p:ℝ) ∧ (p:ℝ) < exp t ∧
      log p < (A.count p:ℝ) ∧ A.count p < p ∧ p * log p < t * (A.count p:ℝ)) →
    (∀ S ≤ A, (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1 →
      (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1 - exp (-t)) →
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ C*t

lemma divisor_logs (N n : ℕ) (hn : n ∈ Ioc 0 N) :
    (∑ p ∈ N.primesLE, if p ∣ n then log (p:ℝ) else 0) ≤ log N := by
  obtain ⟨h0,hle⟩ := mem_Ioc.mp hn
  let S := N.primesLE.filter (fun p => p ∣ n)
  have hs : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,hd,h0.ne'⟩
  have hd : (∏ p ∈ S, p) ∣ n :=
    (prod_dvd_prod_of_subset S n.primeFactors id hs).trans (Nat.prod_primeFactors_dvd n)
  have pos (p : ℕ) (hp : p ∈ S) : (0:ℝ) < p := by
    exact_mod_cast (Nat.mem_primeFactors.mp (hs hp)).1.pos
  rw [← sum_filter]
  change (∑ p ∈ S, log (p:ℝ)) ≤ _
  rw [← Real.log_prod (fun p hp => (pos p hp).ne')]
  exact Real.log_le_log (prod_pos pos) (by rw [← Nat.cast_prod]; exact_mod_cast (Nat.le_of_dvd h0 hd).trans hle)

lemma prime_log_mass (N : ℕ) (hn : 1 ≤ N) :
    (∑ p ∈ N.primesLE, log (p:ℝ) / p) ≤ 2 * log N := by
  have hs : (∑ p ∈ N.primesLE, ((N/p:ℕ):ℝ)*log p) ≤ (N:ℝ)*log N := by
    have h := sum_le_sum (s := Ioc 0 N) (divisor_logs N)
    rw [sum_comm] at h
    simp_rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div] at h
    simpa using h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ N.primesLE, 2 * (((N/p:ℕ):ℝ) * log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpN,hp⟩ := Nat.mem_primesLE.mp hp
      have hp0 := hp.pos
      have hdiv := Nat.div_pos hpN hp0
      have hnp : (N:ℝ) ≤ 2 * ((N/p:ℕ):ℝ) * p := by
        exact_mod_cast (Nat.lt_mul_div_succ N hp0).le.trans
          (show p*(N/p+1) ≤ 2*(N/p)*p by rw [mul_comm p]; gcongr; omega)
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (p:ℝ))]
      exact (mul_le_mul_of_nonneg_right hnp (log_natCast_nonneg p)).trans_eq (by ring)
    _ ≤ _ := by rw [← mul_sum]; linarith only [hs]

lemma prime_count (t : ℝ) (ht : 0 < t) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ max t (t * log t)) : (S.card:ℝ) ≤ 5*t := by
  let U := S.filter fun p : ℕ => (p:ℝ) ≤ t
  let V := S.filter fun p : ℕ => ¬ (p:ℝ) ≤ t
  have small : (U.card:ℝ) ≤ t := by
    have h : U ⊆ Ioc 0 ⌊t⌋₊ := by
      intro p hp
      obtain ⟨hp,hle⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(hs p hp).1.pos, Nat.le_floor hle⟩
    have hle := card_le_card h
    rw [Nat.card_Ioc,Nat.sub_zero] at hle
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le ht.le)
  have large : (V.card:ℝ) ≤ 4*t := by
    rcases V.eq_empty_or_nonempty with he|⟨p,hp⟩
    · rw [he,card_empty,Nat.cast_zero]; positivity
    have hgt : t < t*log t := by
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      have := (hs p hp).2
      rcases le_max_iff.mp this with he | he
      · exact False.elim (h he)
      · exact (not_le.mp h).trans_le he
    have hlog : 0 < log t := pos_of_mul_pos_right (ht.trans hgt) ht.le
    have sub : V ⊆ (⌊t*log t⌋₊).primesLE := by
      intro q hq
      obtain ⟨hq,_⟩ := mem_filter.mp hq
      obtain ⟨hp,hle⟩ := hs q hq
      rw [max_eq_right hgt.le] at hle
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hle,hp⟩
    apply le_of_mul_le_mul_right _ hlog
    calc
      _ = ∑ _q ∈ V, log t := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ q ∈ V, log (q:ℝ) := sum_le_sum fun q hq =>
        Real.log_le_log ht (not_le.mp (mem_filter.mp hq).2).le
      _ ≤ Chebyshev.theta (t*log t) := by
        rw [Chebyshev.theta_eq_sum_primesLE]
        exact sum_le_sum_of_subset_of_nonneg sub fun q _ _ => log_natCast_nonneg q
      _ ≤ _ := (Chebyshev.theta_le_log4_mul_x (ht.trans hgt).le).trans
        ((mul_le_mul_of_nonneg_right (show log 4 ≤ 4 by
          linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]) (ht.trans hgt).le).trans_eq (by ring))
  have he : U.card + V.card = S.card := card_filter_add_card_filter_not (fun p : ℕ => (p:ℝ) ≤ t)
  rw [← he,Nat.cast_add]
  linarith

lemma mass_by_support (A : Multiset ℕ) :
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum = ∑ p ∈ A.toFinset, (A.count p:ℝ) / p := by
  let F : Multiset ℕ →+ ℝ := {
    toFun := fun B => (B.map (fun n : ℕ => (n:ℝ)⁻¹)).sum
    map_zero' := by simp
    map_add' := by intro B C; simp }
  have h := congrArg F A.toFinset_sum_count_nsmul_eq
  rw [map_sum] at h
  change F A = _
  rw [← h]
  refine sum_congr rfl fun p _ => ?_
  rw [map_nsmul,nsmul_eq_mul,div_eq_mul_inv]
  have : F {p} = (p:ℝ)⁻¹ := by change (Multiset.map (fun n : ℕ => (n:ℝ)⁻¹) {p}).sum = _; simp
  rw [this]

lemma pruning_cost (t : ℝ) (ht : 0 < t) (A : Multiset ℕ)
    (ha : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) < exp t ∧ A.count p < p ∧
      ((p:ℝ) ≤ max t (t*log t) ∨ (A.count p:ℝ) ≤ log p)) :
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 7*t := by
  let N := ⌊exp t⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by simpa using Real.one_le_exp ht.le)
  let small (p : ℕ) := (p:ℝ) ≤ max t (t*log t)
  let S := A.toFinset.filter small
  let T := A.toFinset.filter fun p => ¬small p
  have hS : (S.card:ℝ) ≤ 5*t := by
    apply prime_count t ht
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact ⟨(ha p (Multiset.mem_toFinset.mp hp)).1,he⟩
  have hT : T ⊆ N.primesLE := by
    intro p hp
    obtain ⟨hpr,hle,_⟩ := ha p (Multiset.mem_toFinset.mp (mem_filter.mp hp).1)
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hle.le,hpr⟩
  have lo : ∑ p ∈ S, (A.count p:ℝ) / p ≤ 5*t := by
    refine le_trans (b := ∑ _p ∈ S, (1:ℝ)) (sum_le_sum ?_) (by simpa using hS)
    intro p hp
    have hm := ha p (Multiset.mem_toFinset.mp (mem_filter.mp hp).1)
    exact (div_le_one (by exact_mod_cast hm.1.pos : (0:ℝ) < p)).mpr (by exact_mod_cast hm.2.2.1.le)
  have hi : ∑ p ∈ T, (A.count p:ℝ) / p ≤ 2*t := by
    calc
      _ ≤ ∑ p ∈ T, log (p:ℝ)/p := by
        refine sum_le_sum fun p hp => div_le_div_of_nonneg_right ?_ (by positivity)
        obtain ⟨hp,hn⟩ := mem_filter.mp hp
        exact (ha p (Multiset.mem_toFinset.mp hp)).2.2.2.resolve_left hn
      _ ≤ ∑ p ∈ N.primesLE, log (p:ℝ)/p := sum_le_sum_of_subset_of_nonneg hT
        (fun p _ _ => div_nonneg (log_natCast_nonneg p) (by positivity))
      _ ≤ 2 * log N := prime_log_mass N hN
      _ ≤ 2*t := by
        have h := Real.log_le_log (by positivity : (0:ℝ) < N) (Nat.floor_le (exp_pos t).le)
        rw [Real.log_exp] at h
        linarith
  rw [mass_by_support,← sum_filter_add_sum_filter_not A.toFinset small]
  exact (add_le_add lo hi).trans_eq (by ring)

lemma split_mass (A : Multiset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum =
      ((A.filter P).map (fun n : ℕ => (n:ℝ)⁻¹)).sum +
      ((A.filter (fun p => ¬ P p)).map (fun n : ℕ => (n:ℝ)⁻¹)).sum := by
  rw [← Multiset.sum_add,← Multiset.map_add,Multiset.filter_add_not]

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R3.H1 := by
  classical
  rintro ⟨C,hC,light⟩ ⟨D,hD,heavy⟩
  let M := 7+C+D
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M⁻¹,by positivity,?_⟩
  intro K hK A hpr hcount hmass
  let t := M⁻¹*K
  have ht : 0 < t := by
    have : 0 < K := by linarith
    unfold t
    positivity
  have htK : M*t = K := mul_inv_cancel_left₀ hM.ne' K
  by_contra hno
  have avoid (B : Multiset ℕ) (hb : B ≤ A) (S : Multiset ℕ) (hs : S ≤ B)
      (h : (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1) :
      (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1-exp (-t) :=
    le_of_not_gt fun hgt => hno ⟨S,hs.trans hb,hgt,h⟩
  let cheap (p : ℕ) := (p:ℝ) ≤ max t (t*log t) ∨ (A.count p:ℝ) ≤ log p
  let B := A.filter (fun p => ¬ cheap p)
  have sub : B ≤ A := Multiset.filter_le _ _
  have cost : ((A.filter cheap).map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 7*t := by
    apply pruning_cost t ht
    intro p hp
    obtain ⟨hm,hc⟩ := Multiset.mem_filter.mp hp
    rw [Multiset.count_filter_of_pos hc]
    exact ⟨(hpr p hm).1,(hpr p hm).2,hcount p hm,hc⟩
  have core (p : ℕ) (h : p ∈ B) : Nat.Prime p ∧ max t (t*log t) < (p:ℝ) ∧
      (p:ℝ) < exp t ∧ log p < (B.count p:ℝ) ∧ B.count p < p := by
    obtain ⟨hm,hc⟩ := Multiset.mem_filter.mp h
    unfold B
    rw [Multiset.count_filter_of_pos (p := fun q => ¬cheap q) hc]
    exact ⟨(hpr p hm).1,lt_of_not_ge (fun h => hc (Or.inl h)),(hpr p hm).2,
      lt_of_not_ge (fun h => hc (Or.inr h)),hcount p hm⟩
  let low (p : ℕ) := t * (B.count p:ℝ) ≤ p * log p
  have lo : ((B.filter low).map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ C*t := by
    apply light t ht _ _ (avoid _ ((Multiset.filter_le _ B).trans sub))
    intro p hp
    obtain ⟨hm,hl⟩ := Multiset.mem_filter.mp hp
    obtain ⟨h1,h2,h3,h4,h5⟩ := core p hm
    rw [Multiset.count_filter_of_pos hl]
    exact ⟨h1,h2,h3,h4,h5,hl⟩
  have hi : ((B.filter (fun p => ¬low p)).map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ D*t := by
    apply heavy t ht _ _ (avoid _ ((Multiset.filter_le _ B).trans sub))
    intro p hp
    obtain ⟨hm,hl⟩ := Multiset.mem_filter.mp hp
    obtain ⟨h1,h2,h3,h4,h5⟩ := core p hm
    rw [Multiset.count_filter_of_pos (p := fun q => ¬low q) hl]
    exact ⟨h1,h2,h3,h4,h5,lt_of_not_ge hl⟩
  apply hmass.not_ge
  rw [split_mass A cheap]
  have hb := (split_mass B low).trans_le (add_le_add lo hi)
  refine (add_le_add cost hb).trans_eq ?_
  exact (show 7*t+(C*t+D*t) = M*t by unfold M; ring).trans htK

end OMA.R_Erdos312_erdos_312_R3_H1_R1
