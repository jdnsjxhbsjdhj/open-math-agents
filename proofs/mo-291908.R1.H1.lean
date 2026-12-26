import OMAReductions.R_mo_291908_R1

-- Credit: @GusEllerm

namespace OMA.P_mo_291908_R1_H1

open Finset Filter Real
open scoped Topology

private lemma card_sieved_mod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ((Finset.range (∏ p ∈ P, p ^ 2)).filter (fun r => ∀ p ∈ P, ¬ p ^ 2 ∣ r)).card =
      ∏ p ∈ P, (p ^ 2 - 1) := by
  induction P using Finset.induction_on with
  | empty =>
    simp
  | @insert q s hqs ih =>
    have hq_prime : q.Prime := hP q (mem_insert_self q s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hq2_pos : 0 < q ^ 2 := pow_pos hq_prime.pos 2
    set Qs : ℕ := ∏ p ∈ s, p ^ 2
    have hQs_pos : 0 < Qs := Finset.prod_pos fun p hp => pow_pos (hs_prime p hp).pos 2
    have hcop : Nat.Coprime (q ^ 2) Qs := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : q ≠ p := fun h => hqs (h ▸ hp)
      exact ((Nat.coprime_primes hq_prime (hs_prime p hp)).mpr hne).pow 2 2
    rw [Finset.prod_insert hqs, Finset.prod_insert hqs]
    let A := (Finset.range (q ^ 2)).filter (fun a => ¬ q ^ 2 ∣ a)
    let B := (Finset.range Qs).filter (fun b => ∀ p ∈ s, ¬ p ^ 2 ∣ b)
    have hcard_eq :
        ((Finset.range (q ^ 2 * Qs)).filter (fun r => ∀ p ∈ insert q s, ¬ p ^ 2 ∣ r)).card =
          (A ×ˢ B).card := by
      refine Finset.card_bij (fun r _ => (r % q ^ 2, r % Qs)) ?_ ?_ ?_
      · intro r hr
        simp only [mem_filter, mem_range, mem_product, A, B] at hr ⊢
        refine ⟨⟨Nat.mod_lt r hq2_pos, ?_⟩, ⟨Nat.mod_lt r hQs_pos, ?_⟩⟩
        · intro hdvd
          exact hr.2 q (mem_insert_self q s) ((Nat.dvd_mod_iff dvd_rfl).mp hdvd)
        · intro p hp hdvd
          have hp2_dvd_Qs : p ^ 2 ∣ Qs := Finset.dvd_prod_of_mem (fun x => x ^ 2) hp
          exact hr.2 p (mem_insert_of_mem hp) ((Nat.dvd_mod_iff hp2_dvd_Qs).mp hdvd)
      · intro r1 hr1 r2 hr2 heq
        simp only [mem_filter, mem_range] at hr1 hr2
        simp only [Prod.mk.injEq] at heq
        have hmod : r1 ≡ r2 [MOD q ^ 2 * Qs] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1, heq.2⟩
        change r1 % (q ^ 2 * Qs) = r2 % (q ^ 2 * Qs) at hmod
        rwa [Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at hmod
      · intro ab hab
        simp only [mem_product, mem_filter, mem_range, A, B] at hab
        obtain ⟨⟨ha_lt, ha_ndvd⟩, ⟨hb_lt, hb_ndvd⟩⟩ := hab
        obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop ab.1 ab.2
        refine ⟨c % (q ^ 2 * Qs), ?_, ?_⟩
        · simp only [mem_filter, mem_range]
          refine ⟨Nat.mod_lt c (mul_pos hq2_pos hQs_pos), ?_⟩
          intro p hp hdvd
          rcases mem_insert.mp hp with hpq | hps
          · subst hpq
            have hmod1 : (c % (p ^ 2 * Qs)) % p ^ 2 = ab.1 := by
              rw [Nat.mod_mod_of_dvd c (dvd_mul_right (p ^ 2) Qs)]
              exact Eq.trans hc1 (Nat.mod_eq_of_lt ha_lt)
            exact ha_ndvd (hmod1 ▸ (Nat.dvd_mod_iff dvd_rfl).mpr hdvd)
          · have hp2_dvd_Qs : p ^ 2 ∣ Qs := Finset.dvd_prod_of_mem (fun x => x ^ 2) hps
            have hmod2 : (c % (q ^ 2 * Qs)) % Qs = ab.2 := by
              rw [Nat.mod_mod_of_dvd c (dvd_mul_left Qs (q ^ 2))]
              exact Eq.trans hc2 (Nat.mod_eq_of_lt hb_lt)
            exact hb_ndvd p hps (hmod2 ▸ (Nat.dvd_mod_iff hp2_dvd_Qs).mpr hdvd)
        · ext
          · change (c % (q ^ 2 * Qs)) % q ^ 2 = ab.1
            rw [Nat.mod_mod_of_dvd c (dvd_mul_right (q ^ 2) Qs)]
            exact Eq.trans hc1 (Nat.mod_eq_of_lt ha_lt)
          · change (c % (q ^ 2 * Qs)) % Qs = ab.2
            rw [Nat.mod_mod_of_dvd c (dvd_mul_left Qs (q ^ 2))]
            exact Eq.trans hc2 (Nat.mod_eq_of_lt hb_lt)
    have hA_card : A.card = q ^ 2 - 1 := by
      have hA_eq : A = (Finset.range (q ^ 2)).erase 0 := by
        ext a
        simp only [mem_filter, mem_range, mem_erase, A]
        constructor
        · rintro ⟨ha, hnd⟩
          refine ⟨?_, ha⟩
          rintro rfl
          exact hnd (dvd_zero _)
        · rintro ⟨ha0, ha_lt⟩
          refine ⟨ha_lt, fun hdvd => ?_⟩
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdvd
          omega
      rw [hA_eq, Finset.card_erase_of_mem (mem_range.mpr hq2_pos), Finset.card_range]
    rw [hcard_eq, Finset.card_product, hA_card, ih hs_prime]

private lemma card_sieved_Icc_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ) :
    let Q := ∏ p ∈ P, p ^ 2
    let R := ∏ p ∈ P, (p ^ 2 - 1)
    ((Finset.Icc 1 k).filter (fun m => ∀ p ∈ P, ¬ p ^ 2 ∣ m)).card ≤ (k / Q + 1) * R := by
  intro Q R
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hP p hp).pos 2
  let S_mod := (Finset.range Q).filter (fun r => ∀ p ∈ P, ¬ p ^ 2 ∣ r)
  have hS_card : S_mod.card = R := card_sieved_mod P hP
  have hle : ((Finset.Icc 1 k).filter (fun m => ∀ p ∈ P, ¬ p ^ 2 ∣ m)).card ≤
      ((Finset.range (k / Q + 1)) ×ˢ S_mod).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m / Q, m % Q)) ?_ ?_
    · intro m hm
      simp only [mem_coe, mem_filter, mem_Icc, mem_product, mem_range, S_mod] at hm ⊢
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2), Nat.mod_lt m hQ_pos, ?_⟩
      intro p hp hdvd
      have hp2_dvd_Q : p ^ 2 ∣ Q := Finset.dvd_prod_of_mem (fun x => x ^ 2) hp
      exact hm.2 p hp ((Nat.dvd_mod_iff hp2_dvd_Q).mp hdvd)
    · intro m1 _ m2 _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 := Nat.div_add_mod m1 Q
      have h2 := Nat.div_add_mod m2 Q
      rw [← h1, ← h2, heq.1, heq.2]
  simpa [Finset.card_product, Finset.card_range, hS_card] using hle

private lemma prod_factorization_primes_eq {w m : ℕ} (hm1 : 1 ≤ m) (hmw : m ≤ w) :
    ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ (m.factorization p) = m := by
  have hm0 : m ≠ 0 := by omega
  have hsub : m.primeFactors ⊆ (Finset.range (w + 1)).filter Nat.Prime := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ m := Nat.le_of_dvd (by omega) hp_dvd
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp_prime⟩
  have hprod := Finset.prod_subset hsub (f := fun p => p ^ (m.factorization p)) (by
    intro p _ hp_not
    have hzero : m.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp_not
    simp [hzero])
  rw [← hprod]
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0

private lemma sum_inv_sq_le_inv_euler_prod (w : ℕ) :
    let P := (Finset.range (w + 1)).filter Nat.Prime
    ∑ m ∈ Finset.Icc 1 w, (1 : ℝ) / (m : ℝ) ^ 2 ≤
      (∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2))⁻¹ := by
  intro P
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hgeom : ∀ p ∈ P,
      ∑ j ∈ Finset.range (w + 1), (1 / (p : ℝ) ^ 2) ^ j ≤ (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).two_le
    have hr_nn : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
    have hr_lt1 : 1 / (p : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have hne : 1 / (p : ℝ) ^ 2 ≠ 1 := ne_of_lt hr_lt1
    rw [geom_sum_eq hne]
    have hden_pos : 0 < 1 - 1 / (p : ℝ) ^ 2 := by linarith
    have hnum_le : 1 - (1 / (p : ℝ) ^ 2) ^ (w + 1) ≤ 1 := by
      have : 0 ≤ (1 / (p : ℝ) ^ 2) ^ (w + 1) := pow_nonneg hr_nn _
      linarith
    have hdiv : ((1 / (p : ℝ) ^ 2) ^ (w + 1) - 1) / (1 / (p : ℝ) ^ 2 - 1) =
        (1 - (1 / (p : ℝ) ^ 2) ^ (w + 1)) / (1 - 1 / (p : ℝ) ^ 2) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [hdiv, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hnum_le hden_pos.le
  have hprod_le :
      ∏ p ∈ P, (∑ j ∈ Finset.range (w + 1), (1 / (p : ℝ) ^ 2) ^ j) ≤
        (∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod
      (fun p _ => Finset.sum_nonneg fun _ _ => by positivity)
      hgeom
  refine le_trans ?_ hprod_le
  rw [Finset.prod_sum]
  let φ : ℕ → ∀ p ∈ P, ℕ := fun m p _ => m.factorization p
  have hφ_mem : ∀ m ∈ Finset.Icc 1 w, φ m ∈ P.pi (fun _ => Finset.range (w + 1)) := by
    intro m hm
    rw [Finset.mem_pi]
    intro p hp
    rw [mem_range]
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hmw : m ≤ w := (mem_Icc.mp hm).2
    have hpow_le : p ^ (m.factorization p) ≤ m :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
    have hp2 : 2 ≤ p := (hP_prime p hp).two_le
    have hlt_pow : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
    have h2_le_p : 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) :=
      Nat.pow_le_pow_left hp2 _
    dsimp only [φ]
    omega
  have hφ_inj : Set.InjOn φ (Finset.Icc 1 w : Set ℕ) := by
    intro m1 hm1 m2 hm2 heq
    rw [mem_coe, mem_Icc] at hm1 hm2
    have h1 := prod_factorization_primes_eq hm1.1 hm1.2
    have h2 := prod_factorization_primes_eq hm2.1 hm2.2
    rw [← h1, ← h2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hval := congrFun (congrFun heq p) hp
    dsimp [φ] at hval
    rw [hval]
  have hterm : ∀ m ∈ Finset.Icc 1 w,
      (∏ p ∈ P.attach, (1 / (p.1 : ℝ) ^ 2) ^ (φ m p.1 p.2)) = (1 : ℝ) / (m : ℝ) ^ 2 := by
    intro m hm
    rw [mem_Icc] at hm
    have hprod_eq : ∏ p ∈ P.attach, (1 / (p.1 : ℝ) ^ 2) ^ (m.factorization p.1) =
        ∏ p ∈ P, (1 / (p : ℝ) ^ 2) ^ (m.factorization p) := by
      exact Finset.prod_attach P (fun p => (1 / (p : ℝ) ^ 2) ^ (m.factorization p))
    dsimp only [φ]
    rw [hprod_eq]
    have hstep : ∀ p ∈ P, (1 / (p : ℝ) ^ 2) ^ (m.factorization p) =
        (1 : ℝ) / (((p ^ (m.factorization p) : ℕ) : ℝ) ^ 2) := by
      intro p _
      rw [one_div, inv_pow, ← pow_mul, mul_comm, pow_mul, one_div]
      push_cast
      rfl
    rw [Finset.prod_congr rfl hstep]
    simp only [one_div, Finset.prod_inv_distrib]
    congr 1
    rw [Finset.prod_pow]
    congr 1
    have hnat := prod_factorization_primes_eq hm.1 hm.2
    exact_mod_cast hnat
  calc
    ∑ m ∈ Finset.Icc 1 w, (1 : ℝ) / (m : ℝ) ^ 2
        = ∑ m ∈ Finset.Icc 1 w, ∏ p ∈ P.attach, (1 / (p.1 : ℝ) ^ 2) ^ (φ m p.1 p.2) :=
          Finset.sum_congr rfl fun m hm => (hterm m hm).symm
    _ = ∑ f ∈ (Finset.Icc 1 w).image φ, ∏ p ∈ P.attach, (1 / (p.1 : ℝ) ^ 2) ^ (f p.1 p.2) :=
          (Finset.sum_image (f := fun f => ∏ p ∈ P.attach, (1 / (p.1 : ℝ) ^ 2) ^ (f p.1 p.2))
            (fun m1 hm1 m2 hm2 heq => hφ_inj hm1 hm2 heq)).symm
    _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range (w + 1)),
          ∏ p ∈ P.attach, (1 / (p.1 : ℝ) ^ 2) ^ (f p.1 p.2) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro f hf
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
        exact hφ_mem m hm
      · intro f _ _
        exact Finset.prod_nonneg fun _ _ => by positivity

theorem main : OMA.R_mo_291908_R1.H1 := by
  intro δ hδ
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hzeta_pos : 0 < Real.pi ^ 2 / 6 := by positivity
  have hL_lt : (Real.pi ^ 2 / 6) / (1 + δ / 2) < Real.pi ^ 2 / 6 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := hasSum_zeta_two.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (htend.eventually (lt_mem_nhds hL_lt)))
  let w : ℕ := max N 2
  have hw2 : 2 ≤ w := le_max_right N 2
  let P : Finset ℕ := (Finset.range (w + 1)).filter Nat.Prime
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hsum_gt : (Real.pi ^ 2 / 6) / (1 + δ / 2) <
      ∑ m ∈ Finset.Icc 1 w, (1 : ℝ) / (m : ℝ) ^ 2 := by
    have hN_le : N ≤ w + 1 := Nat.le_succ_of_le (le_max_left N 2)
    have hgt := hN (w + 1) hN_le
    have heq : ∑ n ∈ Finset.range (w + 1), (1 : ℝ) / (n : ℝ) ^ 2 =
        ∑ m ∈ Finset.Icc 1 w, (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [Finset.range_eq_Ico]
      have hsplit : Finset.Ico 0 (w + 1) = insert 0 (Finset.Icc 1 w) := by
        ext x
        simp only [mem_Ico, mem_insert, mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp
    rwa [← heq]
  have hprod_pos : 0 < ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).two_le
    have : 1 / (p : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  have hprod_lt : ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2) < (1 + δ / 2) * (6 / Real.pi ^ 2) := by
    have h1 : (Real.pi ^ 2 / 6) / (1 + δ / 2) < (∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2))⁻¹ :=
      lt_of_lt_of_le hsum_gt (sum_inv_sq_le_inv_euler_prod w)
    have hL_pos : 0 < (Real.pi ^ 2 / 6) / (1 + δ / 2) := by positivity
    have hinv := inv_strictAnti₀ hL_pos h1
    rw [inv_inv] at hinv
    have hL_inv : ((Real.pi ^ 2 / 6) / (1 + δ / 2))⁻¹ = (1 + δ / 2) * (6 / Real.pi ^ 2) := by
      field_simp
    rwa [hL_inv] at hinv
  let Q : ℕ := ∏ p ∈ P, p ^ 2
  let R : ℕ := ∏ p ∈ P, (p ^ 2 - 1)
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hP_prime p hp).pos 2
  have hRQ : (R : ℝ) / (Q : ℝ) = ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2) := by
    have hR_cast : (R : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ 2 - 1) := by
      simp only [R, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p ^ 2 := by
        have := (hP_prime p hp).two_le
        nlinarith
      rw [Nat.cast_sub hp1]
      push_cast
      rfl
    have hQ_cast : (Q : ℝ) = ∏ p ∈ P, (p : ℝ) ^ 2 := by
      simp [Q]
    rw [hR_cast, hQ_cast, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (hP_prime p hp).ne_zero
    field_simp
  obtain ⟨q, hq_gt, hq_prime⟩ := Nat.exists_infinite_primes (w + 1)
  let c : ℝ := (δ / 2) * (6 / Real.pi ^ 2)
  have hc_pos : 0 < c := by positivity
  let K₁ : ℕ := Nat.ceil ((R : ℝ) / c)
  refine ⟨w, max K₁ q, hw2, fun k hk => ?_⟩
  have hk_K1 : K₁ ≤ k := le_trans (le_max_left K₁ q) hk
  have hk_q : q ≤ k := le_trans (le_max_right K₁ q) hk
  let U := (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)
  have hU_eq : U = (Finset.Icc 1 k).filter (fun m => ∀ p ∈ P, ¬ p ^ 2 ∣ m) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_range, U, P]
    constructor
    · rintro ⟨hm, h⟩
      exact ⟨hm, fun p ⟨hp_lt, hp_prime⟩ => h p (Nat.lt_succ_iff.mp hp_lt) hp_prime⟩
    · rintro ⟨hm, h⟩
      exact ⟨hm, fun p hpw hp_prime => h p ⟨Nat.lt_succ_of_le hpw, hp_prime⟩⟩
  constructor
  · have hcard_nat : U.card ≤ (k / Q + 1) * R := by
      rw [hU_eq]
      exact card_sieved_Icc_le P hP_prime k
    have hcard_real : (U.card : ℝ) ≤ ((k / Q : ℕ) : ℝ) * (R : ℝ) + (R : ℝ) := by
      have hcast : (U.card : ℝ) ≤ (((k / Q + 1) * R : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      push_cast at hcast
      linarith
    have hdiv_le : ((k / Q : ℕ) : ℝ) ≤ (k : ℝ) / (Q : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hQ_pos)]
      exact_mod_cast Nat.div_mul_le_self k Q
    have hstep1 : (U.card : ℝ) ≤ (k : ℝ) * ((R : ℝ) / (Q : ℝ)) + (R : ℝ) := by
      have h1 : ((k / Q : ℕ) : ℝ) * (R : ℝ) ≤ (k : ℝ) / (Q : ℝ) * (R : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg R)
      have h2 : (k : ℝ) / (Q : ℝ) * (R : ℝ) = (k : ℝ) * ((R : ℝ) / (Q : ℝ)) := by ring
      linarith
    have hR_le : (R : ℝ) ≤ c * (k : ℝ) := by
      have hceil : (R : ℝ) / c ≤ (K₁ : ℝ) := Nat.le_ceil _
      have hk_real : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_K1
      have hle' : (R : ℝ) / c ≤ (k : ℝ) := le_trans hceil hk_real
      rwa [div_le_iff₀ hc_pos, mul_comm] at hle'
    have hmain_term : (k : ℝ) * ((R : ℝ) / (Q : ℝ)) ≤
        (k : ℝ) * ((1 + δ / 2) * (6 / Real.pi ^ 2)) := by
      rw [hRQ]
      exact mul_le_mul_of_nonneg_left hprod_lt.le (Nat.cast_nonneg k)
    have hlin : (k : ℝ) * ((1 + δ / 2) * (6 / Real.pi ^ 2)) + c * (k : ℝ) =
        (1 + δ) * (6 / Real.pi ^ 2) * (k : ℝ) := by
      dsimp only [c]
      ring
    linarith
  · have h1_mem : 1 ∈ U := by
      simp only [mem_filter, mem_Icc, U]
      refine ⟨⟨le_rfl, ?_⟩, fun p _ hp_prime hdvd => ?_⟩
      · have := hq_prime.one_lt
        omega
      · have hle := Nat.le_of_dvd Nat.one_pos hdvd
        have hp2 := hp_prime.two_le
        nlinarith
    have hq_mem : q ∈ U := by
      simp only [mem_filter, mem_Icc, U]
      refine ⟨⟨hq_prime.one_lt.le, hk_q⟩, fun p hpw hp_prime hdvd => ?_⟩
      have hp_dvd_q : p ∣ q := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hdvd
      rcases (Nat.dvd_prime hq_prime).mp hp_dvd_q with h1 | hpq
      · exact hp_prime.ne_one h1
      · omega
    have h1_ne_q : (1 : ℕ) ≠ q := ne_of_lt hq_prime.one_lt
    have hsub : ({1, q} : Finset ℕ) ⊆ U := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact h1_mem
      · rw [mem_singleton.mp hx']; exact hq_mem
    have hcard_pair : ({1, q} : Finset ℕ).card = 2 := Finset.card_pair h1_ne_q
    calc
      2 = ({1, q} : Finset ℕ).card := hcard_pair.symm
      _ ≤ U.card := Finset.card_le_card hsub

end OMA.P_mo_291908_R1_H1

theorem OMA.solution : OMA.R_mo_291908_R1.H1 := OMA.P_mo_291908_R1_H1.main
