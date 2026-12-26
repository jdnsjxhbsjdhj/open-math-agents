import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2

open MeasureTheory
open scoped BigOperators

private def fareyFinset (N : ℕ) : Finset ℚ :=
  (Finset.Icc 1 N).biUnion fun q =>
    ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)

private noncomputable def fareyCount (N : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ fareyFinset N, Set.indicator (Set.Ici (r : ℝ)) (fun _ => (1 : ℝ)) x

private noncomputable def mertens (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)

private noncomputable def sawtooth (y : ℝ) : ℝ :=
  Int.fract y - 1 / 2

private noncomputable def jordan2 (d : ℕ) : ℝ :=
  ∑ c ∈ d.divisors, (ArithmeticFunction.moebius c : ℝ) * ((d / c : ℕ) : ℝ) ^ 2

private noncomputable def harmonicMertens (X : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 X,
    (∑ c ∈ m.divisors, (c : ℝ) * (ArithmeticFunction.moebius c : ℝ)) / (m : ℝ)

private lemma sum_moebius_divisors_real {n : ℕ} :
    ∑ c ∈ n.divisors, (ArithmeticFunction.moebius c : ℝ) = if n = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have hr : ((∑ c ∈ n.divisors, ArithmeticFunction.moebius c : ℤ) : ℝ) =
      ((if n = 1 then (1 : ℤ) else 0) : ℝ) := by
    exact_mod_cast h
  push_cast at hr
  convert hr using 1

private lemma sum_sigma_mul_eq {N : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / k), f k d =
      ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, f (m / d) d := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨k, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors, ne_eq] at hp ⊢
    have hkd : k * d ≤ N := by
      calc k * d ≤ k * (N / k) := Nat.mul_le_mul_left k hp.2.2
        _ ≤ N := Nat.mul_div_le N k
    refine ⟨⟨Nat.mul_pos hp.1.1 hp.2.1, hkd⟩, ⟨dvd_mul_left d k, (Nat.mul_pos hp.1.1 hp.2.1).ne'⟩⟩
  · intro ⟨k1, d1⟩ hp1 ⟨k2, d2⟩ hp2 heq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp1 hp2
    have hd : d1 = d2 := by simpa using congrArg Sigma.snd heq
    have hm : k1 * d1 = k2 * d2 := by simpa using congrArg Sigma.fst heq
    subst hd
    have hk : k1 = k2 := Nat.eq_of_mul_eq_mul_right hp1.2.1 hm
    subst hk
    rfl
  · intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors, ne_eq] at hp
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.2.1 hp.1.1
    have hd_le_m : d ≤ m := Nat.le_of_dvd hp.1.1 hp.2.1
    refine ⟨⟨m / d, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]
      refine ⟨⟨Nat.div_pos hd_le_m hd_pos, le_trans (Nat.div_le_self m d) hp.1.2⟩, ⟨hd_pos, ?_⟩⟩
      exact (Nat.le_div_iff_mul_le (Nat.div_pos hd_le_m hd_pos)).mpr (by
        rw [Nat.mul_div_cancel' hp.2.1]; exact hp.1.2)
    · ext
      · simp [Nat.div_mul_cancel hp.2.1]
      · simp
  · intro ⟨k, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    simp [Nat.mul_div_cancel k hp.2.1]

private lemma sum_mertens_div {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, mertens (N / k) = 1 := by
  unfold mertens
  rw [sum_sigma_mul_eq (fun _ d => (ArithmeticFunction.moebius d : ℝ))]
  have h1 : ∀ m ∈ Finset.Icc 1 N,
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) = if m = 1 then (1 : ℝ) else 0 :=
    fun _ _ => sum_moebius_divisors_real
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  simp [hN]

private lemma fareyCount_eq_mertens_floor (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    fareyCount N x = ∑ k ∈ Finset.Icc 1 N, mertens (N / k) * (Nat.floor ((k : ℝ) * x) : ℝ) := by
  unfold fareyCount fareyFinset
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) (fun q =>
      ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)) := by
    intro q1 hq1 q2 hq2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [Finset.mem_image] at hr1 hr2
    rcases hr1 with ⟨a1, ha1, rfl⟩
    rcases hr2 with ⟨a2, ha2, heq⟩
    have hq1_pos : 0 < q1 := (Finset.mem_Icc.mp hq1).1
    have hq2_pos : 0 < q2 := (Finset.mem_Icc.mp hq2).1
    have hcop1 : Nat.Coprime a1 q1 := (Finset.mem_filter.mp ha1).2
    have hcop2 : Nat.Coprime a2 q2 := (Finset.mem_filter.mp ha2).2
    have hq1_ne : (q1 : ℚ) ≠ 0 := by exact_mod_cast hq1_pos.ne'
    have hq2_ne : (q2 : ℚ) ≠ 0 := by exact_mod_cast hq2_pos.ne'
    have hcross_q : (a2 : ℚ) * (q1 : ℚ) = (a1 : ℚ) * (q2 : ℚ) := (div_eq_div_iff hq2_ne hq1_ne).mp heq
    have hcross : a2 * q1 = a1 * q2 := by exact_mod_cast hcross_q
    have hdvd1 : q1 ∣ q2 := hcop1.symm.dvd_of_dvd_mul_left ⟨a2, by linarith⟩
    have hdvd2 : q2 ∣ q1 := hcop2.symm.dvd_of_dvd_mul_left ⟨a1, by linarith⟩
    exact hne (Nat.dvd_antisymm hdvd1 hdvd2)
  rw [Finset.sum_biUnion hdisj]
  have hinner : ∀ q ∈ Finset.Icc 1 N,
      (∑ r ∈ ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image (fun a : ℕ => (a : ℚ) / (q : ℚ)),
        Set.indicator (Set.Ici (r : ℝ)) (fun _ => (1 : ℝ)) x) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (Nat.floor (((q / d : ℕ) : ℝ) * x) : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq0_q : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [Finset.sum_image (fun a _ b _ hab => by
      have : (a : ℚ) = (b : ℚ) := (div_left_inj' hq0_q).mp hab
      exact_mod_cast this)]
    have hfilt_eq :
        (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          Set.indicator (Set.Ici ((((a : ℚ) / (q : ℚ) : ℚ) : ℝ))) (fun _ => (1 : ℝ)) x) =
        ∑ a ∈ Finset.Icc 1 (Nat.floor ((q : ℝ) * x)),
          if Nat.gcd a q = 1 then (1 : ℝ) else 0 := by
      have hfloor_le : Nat.floor ((q : ℝ) * x) ≤ q := by
        refine Nat.floor_le_of_le ?_
        nlinarith
      rw [← Finset.sum_filter]
      have hset_eq : (Finset.Icc 1 (Nat.floor ((q : ℝ) * x))).filter (fun a => Nat.gcd a q = 1) =
          ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).filter (fun a : ℕ => ((a : ℝ) / (q : ℝ)) ≤ x) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.Coprime]
        constructor
        · rintro ⟨⟨ha1, hafl⟩, hcop⟩
          refine ⟨⟨⟨ha1, le_trans hafl hfloor_le⟩, hcop⟩, ?_⟩
          rw [div_le_iff₀ hq_pos_r]
          have h1 : (a : ℝ) ≤ (Nat.floor ((q : ℝ) * x) : ℝ) := by exact_mod_cast hafl
          have h2 : (Nat.floor ((q : ℝ) * x) : ℝ) ≤ (q : ℝ) * x := Nat.floor_le (by positivity)
          linarith
        · rintro ⟨⟨⟨ha1, _⟩, hcop⟩, hdiv⟩
          refine ⟨⟨ha1, ?_⟩, hcop⟩
          rw [div_le_iff₀ hq_pos_r] at hdiv
          exact Nat.le_floor (by linarith)
      rw [hset_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          Set.indicator (Set.Ici ((((a : ℚ) / (q : ℚ) : ℚ) : ℝ))) (fun _ => (1 : ℝ)) x =
            if ((a : ℝ) / (q : ℝ)) ≤ x then (1 : ℝ) else 0 := by
        intro a _
        simp only [Set.indicator, Set.mem_Ici, Rat.cast_div, Rat.cast_natCast]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hfilt_eq]
    have hmob : ∑ a ∈ Finset.Icc 1 (Nat.floor ((q : ℝ) * x)), (if Nat.gcd a q = 1 then (1 : ℝ) else 0) =
        ∑ a ∈ Finset.Icc 1 (Nat.floor ((q : ℝ) * x)),
          ∑ d ∈ q.divisors, if d ∣ a then (ArithmeticFunction.moebius d : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sum_moebius_divisors_real, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq]
      have hg0 : Nat.gcd a q ≠ 0 := by
        intro h0
        have := Nat.gcd_eq_zero_iff.mp h0
        omega
      constructor
      · rintro ⟨hdg, _⟩
        rw [Nat.dvd_gcd_iff] at hdg
        exact ⟨⟨hdg.2, by omega⟩, hdg.1⟩
      · rintro ⟨⟨hdq, _⟩, hda⟩
        exact ⟨Nat.dvd_gcd hda hdq, hg0⟩
    rw [hmob, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdq (by omega)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard_eq : ((Finset.Icc 1 (Nat.floor ((q : ℝ) * x))).filter (fun a => d ∣ a)).card =
        Nat.floor (((q / d : ℕ) : ℝ) * x) := by
      have heq : (Finset.Icc 1 (Nat.floor ((q : ℝ) * x))).filter (fun a => d ∣ a) =
          (Finset.Icc 1 (Nat.floor (((q / d : ℕ) : ℝ) * x))).image fun b => d * b := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        have hq_eq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdq).symm
        have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        constructor
        · rintro ⟨⟨ha1, hafl⟩, ⟨b, rfl⟩⟩
          refine ⟨b, ⟨?_, ?_⟩, rfl⟩
          · by_contra hb0
            have hb : b = 0 := by omega
            subst hb
            omega
          · refine Nat.le_floor ?_
            have h1 : ((d * b : ℕ) : ℝ) ≤ (q : ℝ) * x :=
              le_trans (by exact_mod_cast hafl) (Nat.floor_le (by positivity))
            push_cast at h1
            rw [hq_eq] at h1
            nlinarith
        · rintro ⟨b, ⟨hb1, hbfl⟩, rfl⟩
          refine ⟨⟨Nat.mul_pos hd1 hb1, ?_⟩, ⟨b, rfl⟩⟩
          refine Nat.le_floor ?_
          have h1 : (b : ℝ) ≤ ((q / d : ℕ) : ℝ) * x :=
            le_trans (by exact_mod_cast hbfl) (Nat.floor_le (by positivity))
          push_cast
          rw [hq_eq]
          nlinarith
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
      rw [Nat.card_Icc]
      exact Nat.add_sub_cancel (Nat.floor (((q / d : ℕ) : ℝ) * x)) 1
    exact_mod_cast hcard_eq
  rw [Finset.sum_congr rfl hinner]
  rw [← sum_sigma_mul_eq (fun k d => (ArithmeticFunction.moebius d : ℝ) * (Nat.floor ((k : ℝ) * x) : ℝ))]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold mertens
  rw [Finset.sum_mul]

private lemma fareyCard_eq_mertens_mul (N : ℕ) :
    ((fareyFinset N).card : ℝ) = ∑ k ∈ Finset.Icc 1 N, mertens (N / k) * (k : ℝ) := by
  have h1 := fareyCount_eq_mertens_floor N (x := 1) (by norm_num) le_rfl
  have hcount : fareyCount N 1 = ((fareyFinset N).card : ℝ) := by
    unfold fareyCount
    have hmem : ∀ r ∈ fareyFinset N,
        Set.indicator (Set.Ici (r : ℝ)) (fun _ => (1 : ℝ)) 1 = 1 := by
      intro r hr
      apply Set.indicator_of_mem
      rw [Set.mem_Ici]
      unfold fareyFinset at hr
      rw [Finset.mem_biUnion] at hr
      rcases hr with ⟨q, hq, hrq⟩
      rw [Finset.mem_image] at hrq
      rcases hrq with ⟨a, ha, rfl⟩
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have haq : a ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_one hq_pos]
      exact_mod_cast haq
    rw [Finset.sum_congr rfl hmem, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hcount, h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

private lemma fareyDiff_eq_sawtooth {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    fareyCount N x - x * ((fareyFinset N).card : ℝ) =
      -(1 / 2) - ∑ k ∈ Finset.Icc 1 N, mertens (N / k) * sawtooth ((k : ℝ) * x) := by
  rw [fareyCount_eq_mertens_floor N hx0 hx1, fareyCard_eq_mertens_mul N, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      mertens (N / k) * (Nat.floor ((k : ℝ) * x) : ℝ) - x * (mertens (N / k) * (k : ℝ)) =
        -(1 / 2) * mertens (N / k) - mertens (N / k) * sawtooth ((k : ℝ) * x) := by
    intro k _
    have hfl : (Nat.floor ((k : ℝ) * x) : ℝ) = (⌊(k : ℝ) * x⌋ : ℝ) := by
      have hnn : 0 ≤ (k : ℝ) * x := by positivity
      exact_mod_cast (Int.natCast_floor_eq_floor hnn)
    unfold sawtooth Int.fract
    rw [hfl]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mertens_div hN]
  ring

private lemma sawtooth_add_int (z : ℤ) (y : ℝ) : sawtooth ((z : ℝ) + y) = sawtooth y := by
  unfold sawtooth
  rw [add_comm, Int.fract_add_intCast]

private lemma sawtooth_on_subinterval {k r : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx1 : (r : ℝ) / (k : ℝ) < x) (hx2 : x < ((r + 1 : ℕ) : ℝ) / (k : ℝ)) :
    sawtooth ((k : ℝ) * x) = (k : ℝ) * x - (r : ℝ) - 1 / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlo : (r : ℝ) < (k : ℝ) * x := by
    have := (div_lt_iff₀ hk_pos).mp hx1
    linarith
  have hhi : (k : ℝ) * x < (r : ℝ) + 1 := by
    have := (lt_div_iff₀ hk_pos).mp hx2
    push_cast at this
    linarith
  have hfl : ⌊(k : ℝ) * x⌋ = (r : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi⟩
  unfold sawtooth Int.fract
  rw [hfl]
  push_cast
  ring

private lemma intervalIntegrable_and_integral_sawtooth_mul {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable (fun x : ℝ => sawtooth ((k : ℝ) * x)) volume 0 1 ∧
    ∫ x in (0 : ℝ)..(1 : ℝ), sawtooth ((k : ℝ) * x) = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let p : ℕ → ℝ := fun r => (r : ℝ) / (k : ℝ)
  have hpiece : ∀ r : ℕ,
      IntervalIntegrable (fun x : ℝ => sawtooth ((k : ℝ) * x)) volume (p r) (p (r + 1)) ∧
      ∫ x in (p r)..(p (r + 1)), sawtooth ((k : ℝ) * x) = 0 := by
    intro r
    have hlt : p r < p (r + 1) := by
      dsimp only [p]
      rw [div_lt_div_iff_of_pos_right hk_pos]
      push_cast
      linarith
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (p r) (p (r + 1)) →
        sawtooth ((k : ℝ) * x) = (k : ℝ) * x - (r : ℝ) - 1 / 2 := by
      have hne_ae : ∀ᵐ x ∂volume, x ≠ p (r + 1) := by rw [ae_iff]; simp
      filter_upwards [hne_ae] with x hxb hxmem
      rw [Set.uIoc_of_le hlt.le] at hxmem
      exact sawtooth_on_subinterval hk hxmem.1 (lt_of_le_of_ne hxmem.2 hxb)
    have hcont : Continuous (fun x : ℝ => (k : ℝ) * x - (r : ℝ) - 1 / 2) := by fun_prop
    have hint : IntervalIntegrable (fun x : ℝ => sawtooth ((k : ℝ) * x)) volume (p r) (p (r + 1)) :=
      (hcont.intervalIntegrable _ _).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun x hx hmem => (hx hmem).symm))
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr_ae hae]
    have hderiv : ∀ x ∈ Set.uIcc (p r) (p (r + 1)),
        HasDerivAt (fun t : ℝ => (k : ℝ) * t ^ 2 / 2 - ((r : ℝ) + 1 / 2) * t)
          ((k : ℝ) * x - (r : ℝ) - 1 / 2) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t ^ 2 / 2) ((k : ℝ) * x) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have hd := (hp.const_mul (k : ℝ)).div_const 2
        have hsimp : (k : ℝ) * (2 * x) / 2 = (k : ℝ) * x := by ring
        rwa [hsimp] at hd
      have h2 : HasDerivAt (fun t : ℝ => ((r : ℝ) + 1 / 2) * t) ((r : ℝ) + 1 / 2) x := by
        simpa using (hasDerivAt_id x).const_mul ((r : ℝ) + 1 / 2)
      have hsub := h1.sub h2
      have hsimp : (k : ℝ) * x - ((r : ℝ) + 1 / 2) = (k : ℝ) * x - (r : ℝ) - 1 / 2 := by ring
      rwa [hsimp] at hsub
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp only [p]
    push_cast
    field_simp [hk_pos.ne']
    ring
  have hp0 : p 0 = 0 := by simp [p]
  have hpk : p k = 1 := by dsimp only [p]; exact div_self hk_pos.ne'
  have hint_all : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ => sawtooth ((k : ℝ) * x)) volume (p 0) (p n) := by
    intro n
    induction n with
    | zero => exact IntervalIntegrable.refl
    | succ m ih => exact ih.trans (hpiece m).1
  refine ⟨by rw [← hp0, ← hpk]; exact hint_all k, ?_⟩
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := k)
    (f := fun x : ℝ => sawtooth ((k : ℝ) * x)) (μ := volume) (fun r _ => (hpiece r).1)
  rw [hp0, hpk] at hadj
  rw [← hadj]
  exact Finset.sum_eq_zero fun r _ => (hpiece r).2

private lemma sum_centered_grid {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ∑ u ∈ Finset.range m, (((u : ℝ) + t) / (m : ℝ) - 1 / 2) = t - 1 / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsum_u : 2 * ∑ u ∈ Finset.range m, (u : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    have hnat : 2 * ∑ u ∈ Finset.range m, u = m * (m - 1) := by
      clear hm hm_pos
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub]
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · zify [show 1 ≤ n by omega] at ih ⊢
          nlinarith
    have hcast : ((2 * ∑ u ∈ Finset.range m, u : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one] at hcast
    exact hcast
  have hrew : ∀ u ∈ Finset.range m, (((u : ℝ) + t) / (m : ℝ) - 1 / 2) =
      (u : ℝ) / (m : ℝ) + (t / (m : ℝ) - 1 / 2) := fun _ _ => by ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp [hm_pos.ne']
  linarith

private lemma crt_sum_range {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b)
    (f g : ℕ → ℝ) :
    ∑ r ∈ Finset.range (a * b), f (r % b) * g (r % a) =
      (∑ u ∈ Finset.range b, f u) * (∑ v ∈ Finset.range a, g v) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun r _ => (r % b, r % a)) ?_ ?_ ?_ ?_
  · intro r _
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt r (by omega), Nat.mod_lt r (by omega)⟩
  · intro r1 hr1 r2 hr2 heq
    have hr1_lt : r1 < a * b := Finset.mem_range.mp hr1
    have hr2_lt : r2 < a * b := Finset.mem_range.mp hr2
    have hmod_b : r1 % b = r2 % b := (Prod.mk.inj heq).1
    have hmod_a : r1 % a = r2 % a := (Prod.mk.inj heq).2
    have hcon_a : r1 ≡ r2 [MOD a] := hmod_a
    have hcon_b : r1 ≡ r2 [MOD b] := hmod_b
    have hcon_ab : r1 ≡ r2 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hcon_a, hcon_b⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr1_lt, Nat.mod_eq_of_lt hr2_lt] at hcon_ab
    exact hcon_ab
  · intro ⟨u, v⟩ huv
    simp only [Finset.mem_product, Finset.mem_range] at huv
    let x := Nat.chineseRemainder hcop v u
    refine ⟨x.val, Finset.mem_range.mpr (Nat.chineseRemainder_lt_mul hcop v u (by omega) (by omega)), ?_⟩
    have hmod_a : x.val % a = v := by
      have hx := x.property.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt huv.2] at hx
      exact hx
    have hmod_b : x.val % b = u := by
      have hx := x.property.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt huv.1] at hx
      exact hx
    exact Prod.ext hmod_b hmod_a
  · intro _ _
    rfl

private lemma integral_centered_sq :
    ∫ t in (0 : ℝ)..(1 : ℝ), (t - 1 / 2) ^ 2 = 1 / 12 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 3 / 3) ((t - 1 / 2) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
    have h2 : HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 3 / 3) ((t - 1 / 2) ^ 2) t := by
      have hm : HasDerivAt (fun x : ℝ => (x - 1 / 2) * (x - 1 / 2) * (x - 1 / 2) / 3)
          (((1 * (t - 1 / 2) + (t - 1 / 2) * 1) * (t - 1 / 2) + (t - 1 / 2) * (t - 1 / 2) * 1) / 3) t :=
        (((h1.mul h1).mul h1).div_const 3)
      have hfun : (fun x : ℝ => (x - 1 / 2) * (x - 1 / 2) * (x - 1 / 2) / 3) =
          fun x : ℝ => (x - 1 / 2) ^ 3 / 3 := by ext x; ring
      have hval : ((1 * (t - 1 / 2) + (t - 1 / 2) * 1) * (t - 1 / 2) + (t - 1 / 2) * (t - 1 / 2) * 1) / 3 =
          (t - 1 / 2) ^ 2 := by ring
      rw [hfun, hval] at hm
      exact hm
    exact h2
  have hcont : Continuous (fun t : ℝ => (t - 1 / 2) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  norm_num

private lemma sawtooth_piece_coprime {a b r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {x : ℝ}
    (hx1 : (r : ℝ) / ((a * b : ℕ) : ℝ) < x)
    (hx2 : x < ((r + 1 : ℕ) : ℝ) / ((a * b : ℕ) : ℝ)) :
    sawtooth ((a : ℝ) * x) = (a : ℝ) * x - ((r / b : ℕ) : ℝ) - 1 / 2 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hab_pos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hdiv_mod : (r : ℝ) = (b : ℝ) * ((r / b : ℕ) : ℝ) + ((r % b : ℕ) : ℝ) := by
    have h := (Nat.div_add_mod r b).symm
    exact_mod_cast h
  have hrem_lt : ((r % b : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
    have : r % b + 1 ≤ b := Nat.mod_lt r (by omega)
    exact_mod_cast this
  have hlo : ((r / b : ℕ) : ℝ) < (a : ℝ) * x := by
    have h1 := (div_lt_iff₀ hab_pos).mp hx1
    push_cast at h1
    have hrem_nn : (0 : ℝ) ≤ ((r % b : ℕ) : ℝ) := Nat.cast_nonneg (α := ℝ) _
    nlinarith
  have hhi : (a : ℝ) * x < ((r / b : ℕ) : ℝ) + 1 := by
    have h1 := (lt_div_iff₀ hab_pos).mp hx2
    push_cast at h1
    nlinarith
  have hfl : ⌊(a : ℝ) * x⌋ = ((r / b : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi⟩
  unfold sawtooth Int.fract
  rw [hfl, Int.cast_natCast]

private lemma intervalIntegrable_and_integral_sawtooth_coprime {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    IntervalIntegrable (fun x : ℝ => sawtooth ((a : ℝ) * x) * sawtooth ((b : ℝ) * x)) volume 0 1 ∧
    ∫ x in (0 : ℝ)..(1 : ℝ), sawtooth ((a : ℝ) * x) * sawtooth ((b : ℝ) * x) =
      1 / (12 * (a : ℝ) * (b : ℝ)) := by
  set m : ℕ := a * b
  have hm_pos_nat : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  let p : ℕ → ℝ := fun r => (r : ℝ) / (m : ℝ)
  have hpiece : ∀ r : ℕ,
      IntervalIntegrable (fun x : ℝ => sawtooth ((a : ℝ) * x) * sawtooth ((b : ℝ) * x))
        volume (p r) (p (r + 1)) ∧
      ∫ x in (p r)..(p (r + 1)), sawtooth ((a : ℝ) * x) * sawtooth ((b : ℝ) * x) =
        (1 / (m : ℝ)) *
          ∫ t in (0 : ℝ)..(1 : ℝ),
            ((((r % b : ℕ) : ℝ) + t) / (b : ℝ) - 1 / 2) *
            ((((r % a : ℕ) : ℝ) + t) / (a : ℝ) - 1 / 2) := by
    intro r
    have hlt : p r < p (r + 1) := by
      dsimp only [p]
      rw [div_lt_div_iff_of_pos_right hm_pos]
      push_cast
      linarith
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (p r) (p (r + 1)) →
        sawtooth ((a : ℝ) * x) * sawtooth ((b : ℝ) * x) =
          ((a : ℝ) * x - ((r / b : ℕ) : ℝ) - 1 / 2) *
          ((b : ℝ) * x - ((r / a : ℕ) : ℝ) - 1 / 2) := by
      have hne_ae : ∀ᵐ x ∂volume, x ≠ p (r + 1) := by rw [ae_iff]; simp
      filter_upwards [hne_ae] with x hxb hxmem
      rw [Set.uIoc_of_le hlt.le] at hxmem
      have hx1 : (r : ℝ) / ((a * b : ℕ) : ℝ) < x := hxmem.1
      have hx2 : x < ((r + 1 : ℕ) : ℝ) / ((a * b : ℕ) : ℝ) := lt_of_le_of_ne hxmem.2 hxb
      have h1 := sawtooth_piece_coprime ha hb hx1 hx2
      have hba : (b * a : ℕ) = a * b := Nat.mul_comm b a
      have hx1' : (r : ℝ) / ((b * a : ℕ) : ℝ) < x := by rwa [hba]
      have hx2' : x < ((r + 1 : ℕ) : ℝ) / ((b * a : ℕ) : ℝ) := by rwa [hba]
      have h2 := sawtooth_piece_coprime hb ha hx1' hx2'
      rw [h1, h2]
    have hcont : Continuous (fun x : ℝ =>
        ((a : ℝ) * x - ((r / b : ℕ) : ℝ) - 1 / 2) *
        ((b : ℝ) * x - ((r / a : ℕ) : ℝ) - 1 / 2)) := by fun_prop
    have hint : IntervalIntegrable (fun x : ℝ => sawtooth ((a : ℝ) * x) * sawtooth ((b : ℝ) * x))
        volume (p r) (p (r + 1)) :=
      (hcont.intervalIntegrable _ _).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun x hx hmem => (hx hmem).symm))
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr_ae hae]
    let g : ℝ → ℝ := fun x =>
      ((a : ℝ) * x - ((r / b : ℕ) : ℝ) - 1 / 2) *
      ((b : ℝ) * x - ((r / a : ℕ) : ℝ) - 1 / 2)
    have hsub := intervalIntegral.smul_integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := (1 : ℝ))
      (c := (m : ℝ)⁻¹) (d := p r)
    have hlo : (m : ℝ)⁻¹ * 0 + p r = p r := by ring
    have hhi : (m : ℝ)⁻¹ * 1 + p r = p (r + 1) := by
      dsimp only [p]
      push_cast
      field_simp [hm_pos.ne']
      ring
    rw [hlo, hhi, smul_eq_mul] at hsub
    rw [← hsub, inv_eq_one_div]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [g, p]
    have hm_eq : (m : ℝ) = (a : ℝ) * (b : ℝ) := by exact_mod_cast rfl
    have hrb : (r : ℝ) = (b : ℝ) * ((r / b : ℕ) : ℝ) + ((r % b : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod r b).symm
    have hra : (r : ℝ) = (a : ℝ) * ((r / a : ℕ) : ℝ) + ((r % a : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod r a).symm
    have hf1 : (a : ℝ) * (1 / (m : ℝ) * t + (r : ℝ) / (m : ℝ)) - ((r / b : ℕ) : ℝ) - 1 / 2 =
        (((r % b : ℕ) : ℝ) + t) / (b : ℝ) - 1 / 2 := by
      rw [hm_eq]
      field_simp [ha_pos.ne', hb_pos.ne']
      linarith
    have hf2 : (b : ℝ) * (1 / (m : ℝ) * t + (r : ℝ) / (m : ℝ)) - ((r / a : ℕ) : ℝ) - 1 / 2 =
        (((r % a : ℕ) : ℝ) + t) / (a : ℝ) - 1 / 2 := by
      rw [hm_eq]
      field_simp [ha_pos.ne', hb_pos.ne']
      linarith
    rw [hf1, hf2]
  have hp0 : p 0 = 0 := by simp [p]
  have hpm : p m = 1 := by dsimp only [p]; exact div_self hm_pos.ne'
  have hint_all : ∀ n : ℕ,
      IntervalIntegrable (fun x : ℝ => sawtooth ((a : ℝ) * x) * sawtooth ((b : ℝ) * x))
        volume (p 0) (p n) := by
    intro n
    induction n with
    | zero => exact IntervalIntegrable.refl
    | succ k ih => exact ih.trans (hpiece k).1
  refine ⟨by rw [← hp0, ← hpm]; exact hint_all m, ?_⟩
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := m)
    (f := fun x : ℝ => sawtooth ((a : ℝ) * x) * sawtooth ((b : ℝ) * x)) (μ := volume)
    (fun r _ => (hpiece r).1)
  rw [hp0, hpm] at hadj
  rw [← hadj]
  have hsum_eq : ∑ r ∈ Finset.range m,
      ∫ x in (p r)..(p (r + 1)), sawtooth ((a : ℝ) * x) * sawtooth ((b : ℝ) * x) =
      (1 / (m : ℝ)) *
        ∑ r ∈ Finset.range m,
          ∫ t in (0 : ℝ)..(1 : ℝ),
            ((((r % b : ℕ) : ℝ) + t) / (b : ℝ) - 1 / 2) *
            ((((r % a : ℕ) : ℝ) + t) / (a : ℝ) - 1 / 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => (hpiece r).2
  rw [hsum_eq]
  rw [← intervalIntegral.integral_finsetSum (fun r _ =>
    (show Continuous (fun t : ℝ =>
      ((((r % b : ℕ) : ℝ) + t) / (b : ℝ) - 1 / 2) *
      ((((r % a : ℕ) : ℝ) + t) / (a : ℝ) - 1 / 2)) by fun_prop).intervalIntegrable 0 1)]
  have hint_fn : ∀ t : ℝ,
      ∑ r ∈ Finset.range m,
        ((((r % b : ℕ) : ℝ) + t) / (b : ℝ) - 1 / 2) *
        ((((r % a : ℕ) : ℝ) + t) / (a : ℝ) - 1 / 2) =
      (t - 1 / 2) ^ 2 := by
    intro t
    have hcrt := crt_sum_range ha hb hcop
      (fun u => ((u : ℝ) + t) / (b : ℝ) - 1 / 2)
      (fun v => ((v : ℝ) + t) / (a : ℝ) - 1 / 2)
    rw [hcrt, sum_centered_grid hb t, sum_centered_grid ha t, sq]
  simp_rw [hint_fn]
  rw [integral_centered_sq]
  have hm_eq : (m : ℝ) = (a : ℝ) * (b : ℝ) := by exact_mod_cast rfl
  rw [hm_eq]
  field_simp [ha_pos.ne', hb_pos.ne']

private lemma intervalIntegrable_and_integral_sawtooth_general {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) :
    IntervalIntegrable (fun x : ℝ => sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x)) volume 0 1 ∧
    ∫ x in (0 : ℝ)..(1 : ℝ), sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x) =
      ((Nat.gcd j k : ℝ) ^ 2) / (12 * (j : ℝ) * (k : ℝ)) := by
  set g : ℕ := Nat.gcd j k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k (by omega)
  have hg_pos_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  set a : ℕ := j / g
  set b : ℕ := k / g
  have hgj : g * a = j := Nat.mul_div_cancel' (Nat.gcd_dvd_left j k)
  have hgk : g * b = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right j k)
  have ha1 : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left j k)) hg_pos
  have hb1 : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right j k)) hg_pos
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hbase := intervalIntegrable_and_integral_sawtooth_coprime ha1 hb1 hcop
  let p : ℕ → ℝ := fun r => (r : ℝ) / (g : ℝ)
  have hpiece : ∀ r : ℕ,
      IntervalIntegrable (fun x : ℝ => sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x))
        volume (p r) (p (r + 1)) ∧
      ∫ x in (p r)..(p (r + 1)), sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x) =
        (1 / (g : ℝ)) * (1 / (12 * (a : ℝ) * (b : ℝ))) := by
    intro r
    let F : ℝ → ℝ := fun x => sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x)
    have hcomp : ∀ u : ℝ, F ((g : ℝ)⁻¹ * u + p r) = sawtooth ((a : ℝ) * u) * sawtooth ((b : ℝ) * u) := by
      intro u
      dsimp only [F, p]
      have hj_eq : (j : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast hgj.symm
      have hk_eq : (k : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hgk.symm
      have h1 : (j : ℝ) * ((g : ℝ)⁻¹ * u + (r : ℝ) / (g : ℝ)) = (((a * r : ℕ) : ℤ) : ℝ) + (a : ℝ) * u := by
        rw [hj_eq]
        push_cast
        field_simp [hg_pos_r.ne']
        ring
      have h2 : (k : ℝ) * ((g : ℝ)⁻¹ * u + (r : ℝ) / (g : ℝ)) = (((b * r : ℕ) : ℤ) : ℝ) + (b : ℝ) * u := by
        rw [hk_eq]
        push_cast
        field_simp [hg_pos_r.ne']
        ring
      rw [h1, h2, sawtooth_add_int, sawtooth_add_int]
    have hlo : (g : ℝ)⁻¹ * 0 + p r = p r := by ring
    have hhi : (g : ℝ)⁻¹ * 1 + p r = p (r + 1) := by
      dsimp only [p]
      push_cast
      field_simp [hg_pos_r.ne']
      ring
    have hint_F : IntervalIntegrable F volume (p r) (p (r + 1)) := by
      have h1 : IntervalIntegrable (fun y : ℝ =>
          sawtooth ((a : ℝ) * (y + -(r : ℝ))) * sawtooth ((b : ℝ) * (y + -(r : ℝ))))
          volume (0 - -(r : ℝ)) (1 - -(r : ℝ)) :=
        hbase.1.comp_add_right (-(r : ℝ))
      have h2 : IntervalIntegrable (fun x : ℝ =>
          sawtooth ((a : ℝ) * ((g : ℝ) * x + -(r : ℝ))) *
          sawtooth ((b : ℝ) * ((g : ℝ) * x + -(r : ℝ))))
          volume ((0 - -(r : ℝ)) / (g : ℝ)) ((1 - -(r : ℝ)) / (g : ℝ)) :=
        h1.comp_mul_left (c := (g : ℝ))
      have hlo' : (0 - -(r : ℝ)) / (g : ℝ) = p r := by dsimp only [p]; ring
      have hhi' : (1 - -(r : ℝ)) / (g : ℝ) = p (r + 1) := by
        dsimp only [p]; push_cast; ring
      rw [hlo', hhi'] at h2
      have hfun_eq : (fun x : ℝ =>
          sawtooth ((a : ℝ) * ((g : ℝ) * x + -(r : ℝ))) *
          sawtooth ((b : ℝ) * ((g : ℝ) * x + -(r : ℝ)))) = F := by
        ext x
        dsimp only [F]
        have hj_eq : (j : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast hgj.symm
        have hk_eq : (k : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hgk.symm
        have ha_eq : (a : ℝ) * ((g : ℝ) * x + -(r : ℝ)) = ((-((a * r : ℕ) : ℤ) : ℤ) : ℝ) + (j : ℝ) * x := by
          rw [hj_eq]; push_cast; ring
        have hb_eq : (b : ℝ) * ((g : ℝ) * x + -(r : ℝ)) = ((-((b * r : ℕ) : ℤ) : ℤ) : ℝ) + (k : ℝ) * x := by
          rw [hk_eq]; push_cast; ring
        rw [ha_eq, hb_eq, sawtooth_add_int, sawtooth_add_int]
      rwa [hfun_eq] at h2
    refine ⟨hint_F, ?_⟩
    have hsub := intervalIntegral.smul_integral_comp_mul_add (f := F) (a := (0 : ℝ)) (b := (1 : ℝ))
      (c := (g : ℝ)⁻¹) (d := p r)
    rw [hlo, hhi, smul_eq_mul] at hsub
    have h_eq : (∫ u in (0 : ℝ)..(1 : ℝ), F ((g : ℝ)⁻¹ * u + p r)) = 1 / (12 * (a : ℝ) * (b : ℝ)) := by
      simpa only [hcomp] using hbase.2
    rw [← hsub, h_eq, inv_eq_one_div]
  have hp0 : p 0 = 0 := by simp [p]
  have hpg : p g = 1 := by dsimp only [p]; exact div_self hg_pos_r.ne'
  have hint_all : ∀ n : ℕ,
      IntervalIntegrable (fun x : ℝ => sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x))
        volume (p 0) (p n) := by
    intro n
    induction n with
    | zero => exact IntervalIntegrable.refl
    | succ m ih => exact ih.trans (hpiece m).1
  refine ⟨by rw [← hp0, ← hpg]; exact hint_all g, ?_⟩
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := g)
    (f := fun x : ℝ => sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x)) (μ := volume)
    (fun r _ => (hpiece r).1)
  rw [hp0, hpg] at hadj
  rw [← hadj, Finset.sum_congr rfl (fun r _ => (hpiece r).2), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have hj_eq : (j : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast hgj.symm
  have hk_eq : (k : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hgk.symm
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [hj_eq, hk_eq]
  field_simp [hg_pos_r.ne', ha_ne, hb_ne]

private lemma sum_jordan2_divisors {g : ℕ} (hg : 1 ≤ g) :
    ∑ d ∈ g.divisors, jordan2 d = (g : ℝ) ^ 2 := by
  unfold jordan2
  rw [Finset.sum_sigma']
  have hbij : ∑ p ∈ g.divisors.sigma (fun d => d.divisors),
        (ArithmeticFunction.moebius p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) ^ 2 =
      ∑ q ∈ g.divisors.sigma (fun k => (g / k).divisors),
        (ArithmeticFunction.moebius q.2 : ℝ) * (q.1 : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, c⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors, ne_eq] at hp ⊢
      have hcd : c ∣ d := hp.2.1
      have hdg : d ∣ g := hp.1.1
      have hc_pos : 0 < c := Nat.pos_of_dvd_of_pos hcd (Nat.pos_of_dvd_of_pos hdg (by omega))
      have hk_dvd : d / c ∣ g := dvd_trans (Nat.div_dvd_of_dvd hcd) hdg
      have hgk_ne : g / (d / c) ≠ 0 := by
        have hle : d / c ≤ g := Nat.le_of_dvd (by omega) hk_dvd
        have hk_pos : 0 < d / c := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdg (by omega)) hcd) hc_pos
        exact (Nat.div_pos hle hk_pos).ne'
      have hc_dvd_gk : c ∣ g / (d / c) := by
        rcases hdg with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hmul : (d / c) * (c * t) = g := by
          rw [← mul_assoc, Nat.div_mul_cancel hcd, ← ht]
        have hk_pos : 0 < d / c := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos ⟨t, ht⟩ (by omega)) hcd) hc_pos
        exact Nat.eq_of_mul_eq_mul_left hk_pos (by rw [Nat.mul_div_cancel' hk_dvd, hmul])
      exact ⟨⟨hk_dvd, by omega⟩, ⟨hc_dvd_gk, hgk_ne⟩⟩
    · intro ⟨d1, c1⟩ hp1 ⟨d2, c2⟩ hp2 heq
      simp only [Finset.mem_sigma, Nat.mem_divisors, ne_eq] at hp1 hp2
      have hc : c1 = c2 := by simpa using congrArg Sigma.snd heq
      have hk : d1 / c1 = d2 / c2 := by simpa using congrArg Sigma.fst heq
      subst hc
      have hd : d1 = d2 := by
        calc d1 = (d1 / c1) * c1 := (Nat.div_mul_cancel hp1.2.1).symm
          _ = (d2 / c1) * c1 := by rw [hk]
          _ = d2 := Nat.div_mul_cancel hp2.2.1
      subst hd
      rfl
    · intro ⟨k, c⟩ hq
      simp only [Finset.mem_sigma, Nat.mem_divisors, ne_eq] at hq
      have hkg : k ∣ g := hq.1.1
      have hcgk : c ∣ g / k := hq.2.1
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkg (by omega)
      have hc_pos : 0 < c := Nat.pos_of_dvd_of_pos hcgk (Nat.div_pos (Nat.le_of_dvd (by omega) hkg) hk_pos)
      have hkc_dvd : k * c ∣ g := by
        rcases hcgk with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        calc g = k * (g / k) := (Nat.mul_div_cancel' hkg).symm
          _ = k * (c * t) := by rw [ht]
          _ = k * c * t := by ring
      refine ⟨⟨k * c, c⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Nat.mem_divisors, ne_eq]
        exact ⟨⟨hkc_dvd, by omega⟩, ⟨dvd_mul_left c k, by positivity⟩⟩
      · ext
        · simp [Nat.mul_div_cancel k hc_pos]
        · simp
    · intro _ _
      rfl
  have hunsig : ∑ q ∈ g.divisors.sigma (fun k => (g / k).divisors),
        (ArithmeticFunction.moebius q.2 : ℝ) * (q.1 : ℝ) ^ 2 =
      ∑ k ∈ g.divisors, ∑ c ∈ (g / k).divisors, (ArithmeticFunction.moebius c : ℝ) * (k : ℝ) ^ 2 :=
    Finset.sum_sigma g.divisors (fun k => (g / k).divisors)
      (fun q => (ArithmeticFunction.moebius q.2 : ℝ) * (q.1 : ℝ) ^ 2)
  rw [hbij, hunsig]
  have hinner : ∀ k ∈ g.divisors,
      ∑ c ∈ (g / k).divisors, (ArithmeticFunction.moebius c : ℝ) * (k : ℝ) ^ 2 =
        if k = g then (g : ℝ) ^ 2 else 0 := by
    intro k hk
    have hkg : k ∣ g := (Nat.mem_divisors.mp hk).1
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkg (by omega)
    rw [← Finset.sum_mul, sum_moebius_divisors_real]
    have hiff : g / k = 1 ↔ k = g := by
      constructor
      · intro h1
        have := Nat.mul_div_cancel' hkg
        rw [h1, mul_one] at this
        exact this
      · intro heq
        subst heq
        exact Nat.div_self hk_pos
    by_cases hkg_eq : k = g
    · rw [if_pos (hiff.mpr hkg_eq), if_pos hkg_eq, hkg_eq, one_mul]
    · rw [if_neg (mt hiff.mp hkg_eq), if_neg hkg_eq, zero_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [show g ∈ g.divisors from Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩]

private lemma harmonicMertens_eq_sum_mertens_div (X : ℕ) :
    harmonicMertens X = ∑ u ∈ Finset.Icc 1 X, mertens (X / u) / (u : ℝ) := by
  symm
  unfold mertens harmonicMertens
  have h1 : ∑ u ∈ Finset.Icc 1 X, (∑ c ∈ Finset.Icc 1 (X / u), (ArithmeticFunction.moebius c : ℝ)) / (u : ℝ) =
      ∑ u ∈ Finset.Icc 1 X, ∑ c ∈ Finset.Icc 1 (X / u), (ArithmeticFunction.moebius c : ℝ) / (u : ℝ) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
  rw [h1, sum_sigma_mul_eq (fun u c => (ArithmeticFunction.moebius c : ℝ) / (u : ℝ))]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcm : c ∣ m := (Nat.mem_divisors.mp hc).1
  have hc_pos : 0 < c := Nat.pos_of_dvd_of_pos hcm (by omega)
  have hm_eq : (m : ℝ) = ((m / c : ℕ) : ℝ) * (c : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hcm).symm
  have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hmc_ne : ((m / c : ℕ) : ℝ) ≠ 0 := by
    have : 0 < m / c := Nat.div_pos (Nat.le_of_dvd (by omega) hcm) hc_pos
    exact_mod_cast this.ne'
  rw [hm_eq]
  field_simp [hc_ne, hmc_ne]

private lemma double_sum_gcd_sq_eq (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        mertens (N / j) * mertens (N / k) * (((Nat.gcd j k : ℝ) ^ 2) / ((j : ℝ) * (k : ℝ))) =
      ∑ d ∈ Finset.Icc 1 N, (jordan2 d / (d : ℝ) ^ 2) * (harmonicMertens (N / d)) ^ 2 := by
  have hstep1 :
      ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          mertens (N / j) * mertens (N / k) * (((Nat.gcd j k : ℝ) ^ 2) / ((j : ℝ) * (k : ℝ))) =
        ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          if d ∣ j ∧ d ∣ k then
            jordan2 d * (mertens (N / j) / (j : ℝ)) * (mertens (N / k) / (k : ℝ))
          else 0 := by
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    have hg1 : 1 ≤ Nat.gcd j k := Nat.gcd_pos_of_pos_left k (by omega)
    rw [← sum_jordan2_divisors hg1, Finset.sum_div, Finset.mul_sum, ← Finset.sum_filter]
    have hset : (Nat.gcd j k).divisors = (Finset.Icc 1 N).filter (fun d => d ∣ j ∧ d ∣ k) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, ne_eq]
      constructor
      · rintro ⟨hdg, _⟩
        rw [Nat.dvd_gcd_iff] at hdg
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdg.1 (by omega), le_trans (Nat.le_of_dvd (by omega) hdg.1) hjN⟩, hdg⟩
      · rintro ⟨_, hdj, hdk⟩
        exact ⟨Nat.dvd_gcd hdj hdk, by omega⟩
    rw [hset]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hstep1]
  have hswap :
      ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          (if d ∣ j ∧ d ∣ k then
            jordan2 d * (mertens (N / j) / (j : ℝ)) * (mertens (N / k) / (k : ℝ))
          else 0) =
        ∑ d ∈ Finset.Icc 1 N,
          ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            (if d ∣ j ∧ d ∣ k then
              jordan2 d * (mertens (N / j) / (j : ℝ)) * (mertens (N / k) / (k : ℝ))
            else 0) := by
    calc ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
            (if d ∣ j ∧ d ∣ k then
              jordan2 d * (mertens (N / j) / (j : ℝ)) * (mertens (N / k) / (k : ℝ))
            else 0)
        = ∑ j ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            (if d ∣ j ∧ d ∣ k then
              jordan2 d * (mertens (N / j) / (j : ℝ)) * (mertens (N / k) / (k : ℝ))
            else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hinner :
      ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          (if d ∣ j ∧ d ∣ k then
            jordan2 d * (mertens (N / j) / (j : ℝ)) * (mertens (N / k) / (k : ℝ))
          else 0) =
        jordan2 d * (∑ j ∈ (Finset.Icc 1 N).filter (fun j => d ∣ j), mertens (N / j) / (j : ℝ)) ^ 2 := by
    have hsplit_ite : ∀ j ∈ Finset.Icc 1 N,
        ∑ k ∈ Finset.Icc 1 N,
          (if d ∣ j ∧ d ∣ k then
            jordan2 d * (mertens (N / j) / (j : ℝ)) * (mertens (N / k) / (k : ℝ))
          else 0) =
        if d ∣ j then
          (jordan2 d * (mertens (N / j) / (j : ℝ))) *
            ∑ k ∈ (Finset.Icc 1 N).filter (fun k => d ∣ k), mertens (N / k) / (k : ℝ)
        else 0 := by
      intro j _
      split_ifs with hdj
      · have hfilt : (Finset.Icc 1 N).filter (fun k => d ∣ j ∧ d ∣ k) =
            (Finset.Icc 1 N).filter (fun k => d ∣ k) := by
          ext k; simp [hdj]
        rw [Finset.mul_sum, ← Finset.sum_filter, hfilt]
      · exact Finset.sum_eq_zero fun k _ => by simp [hdj]
    rw [Finset.sum_congr rfl hsplit_ite, ← Finset.sum_filter, ← Finset.sum_mul]
    have hpull : ∑ j ∈ (Finset.Icc 1 N).filter (fun j => d ∣ j), jordan2 d * (mertens (N / j) / (j : ℝ)) =
        jordan2 d * ∑ j ∈ (Finset.Icc 1 N).filter (fun j => d ∣ j), mertens (N / j) / (j : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    rw [hpull, mul_assoc, sq]
  rw [hinner]
  have hmult :
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => d ∣ j), mertens (N / j) / (j : ℝ) =
        (1 / (d : ℝ)) * harmonicMertens (N / d) := by
    rw [harmonicMertens_eq_sum_mertens_div (N / d), Finset.mul_sum]
    have heq_set : (Finset.Icc 1 N).filter (fun j => d ∣ j) =
        (Finset.Icc 1 (N / d)).image fun u => d * u := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hj1, hjN⟩, ⟨u, rfl⟩⟩
        refine ⟨u, ⟨?_, ?_⟩, rfl⟩
        · by_contra hu0
          have hu : u = 0 := by omega
          subst hu
          omega
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hjN)
      · rintro ⟨u, ⟨hu1, huN⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd1 hu1, ?_⟩, ⟨u, rfl⟩⟩
        calc d * u ≤ d * (N / d) := Nat.mul_le_mul_left d huN
          _ ≤ N := Nat.mul_div_le N d
    rw [heq_set, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Nat.div_div_eq_div_mul]
    push_cast
    ring
  rw [hmult]
  field_simp [hd_ne]

theorem main :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro N hN
  have hN1 : 1 ≤ N := by omega
  change (∫ x in (0 : ℝ)..(1 : ℝ),
      (fareyCount N x - x * ((fareyFinset N).card : ℝ)) ^ 2) =
    1 / 4 + (1 / 12) *
      ∑ d ∈ Finset.Icc 1 N, (jordan2 d / (d : ℝ) ^ 2) * (harmonicMertens (N / d)) ^ 2
  let S : ℝ → ℝ := fun x => ∑ k ∈ Finset.Icc 1 N, mertens (N / k) * sawtooth ((k : ℝ) * x)
  have hcongr : ∫ x in (0 : ℝ)..(1 : ℝ), (fareyCount N x - x * ((fareyFinset N).card : ℝ)) ^ 2 =
      ∫ x in (0 : ℝ)..(1 : ℝ), (1 / 4 + S x + S x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    rw [fareyDiff_eq_sawtooth hN1 hx.1 hx.2]
    dsimp only [S]
    ring
  rw [hcongr]
  have hint_const : IntervalIntegrable (fun _ : ℝ => (1 / 4 : ℝ)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hint_S : IntervalIntegrable S MeasureTheory.volume 0 1 := by
    have h := IntervalIntegrable.sum (Finset.Icc 1 N)
      (f := fun k (x : ℝ) => mertens (N / k) * sawtooth ((k : ℝ) * x))
      fun k hk => (intervalIntegrable_and_integral_sawtooth_mul (Finset.mem_Icc.mp hk).1).1.const_mul _
    have heq : (∑ k ∈ Finset.Icc 1 N, fun x : ℝ => mertens (N / k) * sawtooth ((k : ℝ) * x)) = S := by
      ext x; simp [S]
    rwa [heq] at h
  have hS_sq_eq : (fun x : ℝ => S x ^ 2) =
      fun x => ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (mertens (N / j) * mertens (N / k)) * (sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x)) := by
    ext x
    dsimp only [S]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hint_inner : ∀ j ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun x : ℝ => ∑ k ∈ Finset.Icc 1 N,
        (mertens (N / j) * mertens (N / k)) * (sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x)))
        MeasureTheory.volume 0 1 := by
    intro j hj
    have h := IntervalIntegrable.sum (Finset.Icc 1 N)
      (f := fun k (x : ℝ) => (mertens (N / j) * mertens (N / k)) * (sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x)))
      fun k hk => (intervalIntegrable_and_integral_sawtooth_general
        (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1).1.const_mul _
    have heq : (∑ k ∈ Finset.Icc 1 N, fun x : ℝ =>
        (mertens (N / j) * mertens (N / k)) * (sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x))) =
        fun x : ℝ => ∑ k ∈ Finset.Icc 1 N,
          (mertens (N / j) * mertens (N / k)) * (sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x)) := by
      ext x; simp
    rwa [heq] at h
  have hint_S_sq : IntervalIntegrable (fun x : ℝ => S x ^ 2) MeasureTheory.volume 0 1 := by
    rw [hS_sq_eq]
    have h := IntervalIntegrable.sum (Finset.Icc 1 N)
      (f := fun j (x : ℝ) => ∑ k ∈ Finset.Icc 1 N,
        (mertens (N / j) * mertens (N / k)) * (sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x)))
      hint_inner
    have heq : (∑ j ∈ Finset.Icc 1 N, fun x : ℝ => ∑ k ∈ Finset.Icc 1 N,
        (mertens (N / j) * mertens (N / k)) * (sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x))) =
        fun x : ℝ => ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          (mertens (N / j) * mertens (N / k)) * (sawtooth ((j : ℝ) * x) * sawtooth ((k : ℝ) * x)) := by
      ext x; simp
    rwa [heq] at h
  rw [intervalIntegral.integral_add (hint_const.add hint_S) hint_S_sq,
    intervalIntegral.integral_add hint_const hint_S]
  have hint1 : ∫ _x in (0 : ℝ)..(1 : ℝ), (1 / 4 : ℝ) = 1 / 4 := by simp
  have hint2 : ∫ x in (0 : ℝ)..(1 : ℝ), S x = 0 := by
    dsimp only [S]
    rw [intervalIntegral.integral_finsetSum fun k hk =>
      (intervalIntegrable_and_integral_sawtooth_mul (Finset.mem_Icc.mp hk).1).1.const_mul _]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [intervalIntegral.integral_const_mul,
      (intervalIntegrable_and_integral_sawtooth_mul (Finset.mem_Icc.mp hk).1).2, mul_zero]
  have hint3 : ∫ x in (0 : ℝ)..(1 : ℝ), S x ^ 2 =
      (1 / 12) * ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        mertens (N / j) * mertens (N / k) * (((Nat.gcd j k : ℝ) ^ 2) / ((j : ℝ) * (k : ℝ))) := by
    rw [hS_sq_eq, intervalIntegral.integral_finsetSum hint_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [intervalIntegral.integral_finsetSum fun k hk =>
      (intervalIntegrable_and_integral_sawtooth_general
        (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1).1.const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [intervalIntegral.integral_const_mul,
      (intervalIntegrable_and_integral_sawtooth_general
        (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1).2]
    ring
  rw [hint1, hint2, hint3, add_zero, double_sum_gcd_sq_eq N]

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.main
