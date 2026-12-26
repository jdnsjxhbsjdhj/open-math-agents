import OMAReductions.R_oeis_a275345_R2_H1_R1

-- Step oeis-a275345.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a275345.R2.H1.R1
-- Credit: @seionwon
-- Sections 1-3 (sigPolyVal, HR, and spectral radius characterization b_eq_inv_of_HR_eq_one)
-- are adapted from the merged proof proofs/oeis-a275345.R2.H2.lean by @zlutao663939-hub.

namespace OeisA275345H1Proof
open OMA.S_oeis_a275345
open Filter Topology Polynomial

/-! ### 一、素数签名多项式值与曲棍球棒因子求和恒等式 -/

/-- 素数签名对应的组合计数多项式在自然数 j 处的取值 -/
private def sigPolyVal (sig : Multiset ℕ) (j : ℕ) : ℕ :=
  (sig.map fun e => (e + j - 1).choose e).prod

private lemma signature_pos {n e : ℕ} (he : e ∈ signature n) : 1 ≤ e := by
  unfold signature at he
  rcases Multiset.mem_map.mp he with ⟨p, hp, rfl⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hp
  exact (hpp.dvd_iff_one_le_factorization hn0).mp hpdvd

private lemma signature_one : signature 1 = 0 := by
  simp [signature]

private lemma signature_eq_zero_iff {n : ℕ} (hn : 0 < n) : signature n = 0 ↔ n = 1 := by
  constructor
  · intro h
    have hpf : n.primeFactors = ∅ := by
      unfold signature at h
      have hcard := congrArg Multiset.card h
      simp only [Multiset.card_map, Multiset.card_zero] at hcard
      exact Finset.card_eq_zero.mp hcard
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.ne'⟩
    rw [hpf] at hmem
    simp at hmem
  · rintro rfl
    exact signature_one

private lemma signature_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    signature (p ^ a) = {a} := by
  unfold signature
  have ha0 : a ≠ 0 := by omega
  rw [Nat.primeFactors_pow p ha0, hp.primeFactors]
  simp [Nat.Prime.factorization_pow hp]

private lemma signature_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    signature (a * b) = signature a + signature b := by
  unfold signature
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hpp := Nat.prime_of_mem_primeFactors hpa
    have hd : p ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
    rw [hcop.gcd_eq_one] at hd
    exact hpp.not_dvd_one hd
  rw [Nat.primeFactors_mul ha hb, ← Finset.disjUnion_eq_union _ _ hdisj,
    Finset.disjUnion_val, Multiset.map_add]
  congr 1
  · refine Multiset.map_congr rfl fun p hp => ?_
    have hnot : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hnb : ¬ p ∣ b := fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hb⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnb, add_zero]
  · refine Multiset.map_congr rfl fun p hp => ?_
    have hnot : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hna : ¬ p ∣ a := fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, ha⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hna, zero_add]

private lemma sigPolyVal_empty (j : ℕ) : sigPolyVal 0 j = 1 := by
  simp [sigPolyVal]

private lemma sigPolyVal_singleton (e j : ℕ) : sigPolyVal {e} j = (e + j - 1).choose e := by
  simp [sigPolyVal]

private lemma sigPolyVal_add (s₁ s₂ : Multiset ℕ) (j : ℕ) :
    sigPolyVal (s₁ + s₂) j = sigPolyVal s₁ j * sigPolyVal s₂ j := by
  simp [sigPolyVal, Multiset.map_add, Multiset.prod_add]

private lemma sigPolyVal_replicate_one (k j : ℕ) :
    sigPolyVal (Multiset.replicate k 1) j = j ^ k := by
  simp [sigPolyVal, Multiset.map_replicate, Multiset.prod_replicate]

private lemma sigPolyVal_zero_of_ne_zero {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e)
    (hne : sig ≠ 0) : sigPolyVal sig 0 = 0 := by
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne
  have he1 : 1 ≤ e := hpos e he
  unfold sigPolyVal
  refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨e, he, ?_⟩)
  exact Nat.choose_eq_zero_of_lt (by omega)

private lemma sigPolyVal_one (sig : Multiset ℕ) : sigPolyVal sig 1 = 1 := by
  unfold sigPolyVal
  have h : sig.map (fun e => (e + 1 - 1).choose e) = sig.map (fun _ => 1) := by
    refine Multiset.map_congr rfl fun e _ => ?_
    simp
  rw [h, Multiset.map_const', Multiset.prod_replicate, one_pow]

private lemma sigPolyVal_pos {sig : Multiset ℕ} {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ sigPolyVal sig j := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton]
    have h1 : 1 ≤ (e + j - 1).choose e := Nat.choose_pos (by omega)
    exact Nat.mul_pos h1 ih

private lemma sigPolyVal_mono {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) :
    Monotone (sigPolyVal sig) := by
  intro j₁ j₂ hj
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    have he1 : 1 ≤ e := hpos e (Multiset.mem_cons_self e s)
    have hs : ∀ x ∈ s, 1 ≤ x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_add,
      sigPolyVal_singleton, sigPolyVal_singleton]
    exact Nat.mul_le_mul (Nat.choose_le_choose e (by omega)) (ih hs)

private lemma sigPolyVal_two_ge {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    2 ≤ sigPolyVal sig 2 := by
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem he
  have he1 : 1 ≤ e := hpos e (Multiset.mem_cons_self e s)
  rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton]
  have h1 : 2 ≤ (e + 2 - 1).choose e := by
    rw [show e + 2 - 1 = e + 1 by omega, Nat.choose_succ_self_right]
    omega
  have h2 : 1 ≤ sigPolyVal s 2 := sigPolyVal_pos (by omega)
  exact le_trans (by omega : 2 ≤ (e + 2 - 1).choose e * 1) (Nat.mul_le_mul_left _ h2)

private lemma choose_le_pow_clean (e j : ℕ) : (e + j - 1).choose e ≤ (j + e) ^ e := by
  have h1 : (e + j - 1).choose e ≤ (e + j - 1) ^ e := by
    have hmul := Nat.descFactorial_eq_factorial_mul_choose (e + j - 1) e
    have hle : (e + j - 1).descFactorial e ≤ (e + j - 1) ^ e := Nat.descFactorial_le_pow _ _
    have hfac : 1 ≤ e.factorial := Nat.factorial_pos e
    nlinarith
  exact le_trans h1 (Nat.pow_le_pow_left (by omega) e)

private lemma sigPolyVal_le_pow (sig : Multiset ℕ) (j : ℕ) :
    sigPolyVal sig j ≤ (j + sig.sum) ^ sig.sum := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton,
      Multiset.sum_add, Multiset.sum_singleton, pow_add]
    have h1 : (e + j - 1).choose e ≤ (j + (e + s.sum)) ^ e :=
      le_trans (choose_le_pow_clean e j) (Nat.pow_le_pow_left (by omega) e)
    have h2 : sigPolyVal s j ≤ (j + (e + s.sum)) ^ s.sum :=
      le_trans ih (Nat.pow_le_pow_left (by omega) s.sum)
    exact Nat.mul_le_mul h1 h2

/-- 曲棍球棒恒等式：∑_{a=0}^e C(a + j - 1, a) = C(e + j, e) -/
private lemma sum_choose_hockey (e j : ℕ) :
    ∑ a ∈ Finset.range (e + 1), (a + j - 1).choose a = (e + j).choose e := by
  cases j with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp
    · intro a _ ha0
      exact Nat.choose_eq_zero_of_lt (by omega)
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos e)))
  | succ j =>
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : e + 1 + (j + 1) - 1 = e + (j + 1) := by omega
      have h2 : e + 1 + (j + 1) = (e + (j + 1)) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]

/-- 因子求和恒等式：∑_{d ∣ n} sigPolyVal (signature d) j = sigPolyVal (signature n) (j + 1) -/
private lemma sum_divisors_sigPolyVal {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∑ d ∈ n.divisors, sigPolyVal (signature d) j = sigPolyVal (signature n) (j + 1) := by
  suffices h : ∀ k : ℕ, ∀ n : ℕ, 0 < n → n.primeFactors.card = k →
      ∑ d ∈ n.divisors, sigPolyVal (signature d) j = sigPolyVal (signature n) (j + 1) by
    exact h n.primeFactors.card n hn rfl
  intro k
  induction k with
  | zero =>
    intro n hn hk
    have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp hk
    have hn1 : n = 1 := (signature_eq_zero_iff hn).mp (by simp [signature, hpf])
    subst hn1
    simp [signature_one, sigPolyVal_empty]
  | succ k ih =>
    intro n hn hk
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < n.primeFactors.card)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    let e := n.factorization p
    have he1 : 1 ≤ e :=
      (hpp.dvd_iff_one_le_factorization hn.ne').mp (Nat.dvd_of_mem_primeFactors hp)
    let m := n / p ^ e
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hmul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hmul; exact hn.ne' hmul.symm
    have hnot_pm : ¬ p ∣ m := by
      intro hpm
      have hpe1 : p ^ (e + 1) ∣ n := by
        rw [← hmul, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ e) hpm
      have hle := (hpp.pow_dvd_iff_le_factorization hn.ne').mp hpe1
      dsimp [e] at hle
      omega
    have hcop : Nat.Coprime (p ^ e) m := (hpp.coprime_iff_not_dvd.mpr hnot_pm).pow_left e
    have hm_card : m.primeFactors.card = k := by
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [← hmul, Nat.primeFactors_mul (pow_ne_zero e hpp.ne_zero) hm_pos.ne',
          Nat.primeFactors_pow p (by omega), hpp.primeFactors]
        ext x; simp
      have hpnot : p ∉ m.primeFactors := fun hmem =>
        hnot_pm (Nat.dvd_of_mem_primeFactors hmem)
      rw [hpf_eq, Finset.card_insert_of_notMem hpnot] at hk
      omega
    have hdiv_eq :
        n.divisors = ((Finset.range (e + 1)) ×ˢ m.divisors).image (fun x => p ^ x.1 * x.2) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨hdn, _⟩
        have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdn; exact hn.ne' hdn
        let a := d.factorization p
        have ha_le : a ≤ e := Nat.factorization_le_iff_dvd hd0 hn.ne' |>.mpr hdn p
        let d2 := d / p ^ a
        have hda_mul : p ^ a * d2 = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
        have hd2_dvd : d2 ∣ m := by
          have hcop_d2 : Nat.Coprime d2 (p ^ e) := by
            have hnot : ¬ p ∣ d2 := by
              intro hpd2
              have hpa1 : p ^ (a + 1) ∣ d := by
                rw [← hda_mul, pow_succ]
                exact Nat.mul_dvd_mul_left (p ^ a) hpd2
              have hle := (hpp.pow_dvd_iff_le_factorization hd0).mp hpa1
              dsimp [a] at hle; omega
            exact ((hpp.coprime_iff_not_dvd.mpr hnot).pow_left e).symm
          have hd2_n : d2 ∣ p ^ e * m := by
            rw [hmul]
            exact dvd_trans (by rw [← hda_mul]; exact dvd_mul_left d2 (p ^ a)) hdn
          exact hcop_d2.dvd_of_dvd_mul_left hd2_n
        exact ⟨(a, d2), ⟨by omega, hd2_dvd, hm_pos.ne'⟩, hda_mul⟩
      · rintro ⟨⟨a, d2⟩, ⟨ha, hd2m, _⟩, rfl⟩
        refine ⟨?_, hn.ne'⟩
        rw [← hmul]
        exact mul_dvd_mul (pow_dvd_pow p (by omega)) hd2m
    have hinj : Set.InjOn (fun x : ℕ × ℕ => p ^ x.1 * x.2)
        (((Finset.range (e + 1)) ×ˢ m.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
      dsimp only at heq
      have hd1m : d₁ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).2).1
      have hd2m : d₂ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).2).1
      have hd1_0 : d₁ ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd1m; exact hm_pos.ne' hd1m
      have hd2_0 : d₂ ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd2m; exact hm_pos.ne' hd2m
      have hnp1 : ¬ p ∣ d₁ := fun hp1 => hnot_pm (dvd_trans hp1 hd1m)
      have hnp2 : ¬ p ∣ d₂ := fun hp2 => hnot_pm (dvd_trans hp2 hd2m)
      have ha_eq : a₁ = a₂ := by
        have hfac := congrArg (fun x => x.factorization p) heq
        rw [Nat.factorization_mul (pow_ne_zero a₁ hpp.ne_zero) hd1_0,
          Nat.factorization_mul (pow_ne_zero a₂ hpp.ne_zero) hd2_0,
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow hpp, Nat.Prime.factorization_pow hpp,
          Finsupp.single_eq_same, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnp1,
          Nat.factorization_eq_zero_of_not_dvd hnp2, add_zero, add_zero] at hfac
        exact hfac
      subst ha_eq
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos a₁) heq)
    rw [hdiv_eq, Finset.sum_image (f := fun d => sigPolyVal (signature d) j) hinj,
      Finset.sum_product]
    have hsplit :
        (∑ a ∈ Finset.range (e + 1), ∑ d2 ∈ m.divisors, sigPolyVal (signature (p ^ a * d2)) j) =
        (∑ a ∈ Finset.range (e + 1), (a + j - 1).choose a) *
          (∑ d2 ∈ m.divisors, sigPolyVal (signature d2) j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 hd2 => ?_
      have hd2m : d2 ∣ m := (Nat.mem_divisors.mp hd2).1
      have hd2_0 : d2 ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd2m; exact hm_pos.ne' hd2m
      have hcop_ad2 : Nat.Coprime (p ^ a) d2 :=
        (hcop.coprime_dvd_left (pow_dvd_pow p (by have := Finset.mem_range.mp ha; omega))).coprime_dvd_right hd2m
      rw [signature_mul_of_coprime (pow_ne_zero a hpp.ne_zero) hd2_0 hcop_ad2, sigPolyVal_add]
      congr 1
      cases a with
      | zero => simp [signature_one, sigPolyVal_empty]
      | succ a =>
        rw [signature_prime_pow hpp (Nat.succ_pos a), sigPolyVal_singleton]
    rw [hsplit, sum_choose_hockey e j, ih m hm_pos hm_card, ← hmul,
      signature_mul_of_coprime (pow_ne_zero e hpp.ne_zero) hm_pos.ne' hcop,
      sigPolyVal_add, signature_prime_pow hpp he1, sigPolyVal_singleton]
    simp

/-! ### 二、复/实幂级数 FC、HC、HR 及其收敛性与严格单调性 -/

private lemma summable_add_pow_mul_geom (S K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => ((j + S : ℕ) : ℝ) ^ K * r ^ j) := by
  have hbase0 : Summable (fun j : ℕ => (j : ℝ) ^ K * r ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one K (by rwa [Real.norm_of_nonneg hr0])
  have hbase : Summable (fun j : ℕ => ((j + S : ℕ) : ℝ) ^ K * r ^ (j + S)) :=
    (summable_nat_add_iff S).mpr hbase0
  by_cases hr_eq : r = 0
  · subst hr_eq
    refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    have hj0 : j ≠ 0 := by simpa using hj
    simp [zero_pow hj0]
  · have hmul := hbase.mul_right ((r ^ S)⁻¹)
    refine hmul.congr fun j => ?_
    rw [pow_add]
    have hne : r ^ S ≠ 0 := pow_ne_zero S hr_eq
    field_simp

private lemma summable_sigPolyVal_norm (sig : Multiset ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => (sigPolyVal sig j : ℝ) * r ^ j) := by
  have hbound := summable_add_pow_mul_geom sig.sum sig.sum hr0 hr1
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hbound
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 j)
  exact_mod_cast sigPolyVal_le_pow sig j

private lemma summable_sigPolyVal_complex (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    Summable (fun j : ℕ => (sigPolyVal sig j : ℂ) * u ^ j) := by
  refine Summable.of_norm ?_
  have h := summable_sigPolyVal_norm sig (norm_nonneg u) hu
  refine h.congr fun j => ?_
  simp [norm_pow]

/-- 复幂级数 F(sig, u) = (1 - u) * ∑' j, P_sig(j) * u^j -/
private noncomputable def FC (sig : Multiset ℕ) (u : ℂ) : ℂ :=
  (1 - u) * ∑' j : ℕ, (sigPolyVal sig j : ℂ) * u ^ j

private lemma FC_empty {u : ℂ} (hu : ‖u‖ < 1) : FC 0 u = 1 := by
  unfold FC
  simp only [sigPolyVal_empty, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hu]
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := sub_eq_zero.mp h |>.symm
    rw [this, norm_one] at hu
    linarith
  field_simp

/-- 核心复特征方程递推：对 n ≥ 2 且 0 < ‖u‖ < 1，∑_{d ∣ n} FC (signature d) u = u⁻¹ * FC (signature n) u -/
private lemma sum_divisors_FC {n : ℕ} (hn : 2 ≤ n) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    ∑ d ∈ n.divisors, FC (signature d) u = u⁻¹ * FC (signature n) u := by
  have hn_pos : 0 < n := by omega
  have hs : ∀ d ∈ n.divisors, Summable (fun j : ℕ => (sigPolyVal (signature d) j : ℂ) * u ^ j) :=
    fun d _ => summable_sigPolyVal_complex (signature d) hu1
  unfold FC
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hs]
  have hinner :
      (∑' j : ℕ, ∑ d ∈ n.divisors, (sigPolyVal (signature d) j : ℂ) * u ^ j) =
        ∑' j : ℕ, (sigPolyVal (signature n) (j + 1) : ℂ) * u ^ j := by
    refine tsum_congr fun j => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast sum_divisors_sigPolyVal hn_pos j
  rw [hinner]
  have hshift :
      (∑' j : ℕ, (sigPolyVal (signature n) j : ℂ) * u ^ j) =
        u * ∑' j : ℕ, (sigPolyVal (signature n) (j + 1) : ℂ) * u ^ j := by
    have hsum := summable_sigPolyVal_complex (signature n) hu1
    rw [hsum.tsum_eq_zero_add]
    have hne : signature n ≠ 0 := by
      intro h0
      have := (signature_eq_zero_iff hn_pos).mp h0
      omega
    have h0 : sigPolyVal (signature n) 0 = 0 := sigPolyVal_zero_of_ne_zero (fun _ => signature_pos) hne
    simp only [h0, Nat.cast_zero, zero_mul, zero_add]
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [pow_succ']
    ring
  rw [hshift]
  field_simp

/-- 差分系数 Δ_j = P_sig(j + 1) - P_sig(j) ≥ 0 -/
private def sigDiff (sig : Multiset ℕ) (j : ℕ) : ℕ :=
  sigPolyVal sig (j + 1) - sigPolyVal sig j

private lemma sigDiff_le (sig : Multiset ℕ) (j : ℕ) : sigDiff sig j ≤ sigPolyVal sig (j + 1) :=
  Nat.sub_le _ _

private lemma sigDiff_zero {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    sigDiff sig 0 = 1 := by
  unfold sigDiff
  rw [sigPolyVal_one, sigPolyVal_zero_of_ne_zero hpos hne]

private lemma sigDiff_one_ge {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    1 ≤ sigDiff sig 1 := by
  change 1 ≤ sigPolyVal sig 2 - sigPolyVal sig 1
  have h2 := sigPolyVal_two_ge hpos hne
  rw [sigPolyVal_one]
  omega

/-- 实/复幂级数 H(sig, t) = ∑' j, (P_sig(j+1) - P_sig(j)) * t^(j+2) -/
private noncomputable def HR (sig : Multiset ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, (sigDiff sig j : ℝ) * t ^ (j + 2)

private noncomputable def HC (sig : Multiset ℕ) (u : ℂ) : ℂ :=
  ∑' j : ℕ, (sigDiff sig j : ℂ) * u ^ (j + 2)

private lemma summable_sigDiff_real (sig : Multiset ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => (sigDiff sig j : ℝ) * r ^ (j + 2)) := by
  have h1 := (summable_nat_add_iff 1).mpr (summable_sigPolyVal_norm sig hr0 hr1)
  have h2 : Summable (fun j : ℕ => (sigPolyVal sig (j + 1) : ℝ) * r ^ (j + 2)) := by
    have := h1.mul_right r
    refine this.congr fun j => ?_
    rw [pow_succ (a := r) (n := j + 1)]
    ring
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h2
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
  exact_mod_cast sigDiff_le sig j

private lemma summable_sigDiff_complex (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    Summable (fun j : ℕ => (sigDiff sig j : ℂ) * u ^ (j + 2)) := by
  refine Summable.of_norm ?_
  have h := summable_sigDiff_real sig (norm_nonneg u) hu
  refine h.congr fun j => ?_
  simp [norm_pow]

/-- 核心代数恒等式：对非空正签名 sig 与 ‖u‖ < 1，HC sig u = u * FC sig u -/
private lemma HC_eq_mul_FC {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0)
    {u : ℂ} (hu : ‖u‖ < 1) :
    HC sig u = u * FC sig u := by
  have hsum := summable_sigPolyVal_complex sig hu
  have hsum1 : Summable (fun j : ℕ => (sigPolyVal sig (j + 1) : ℂ) * u ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable (fun j : ℕ => (sigPolyVal sig j : ℂ) * u ^ (j + 1)) := by
    have := hsum.mul_right u
    refine this.congr fun j => ?_
    rw [pow_succ]; ring
  have hP0 : sigPolyVal sig 0 = 0 := sigPolyVal_zero_of_ne_zero hpos hne
  have hFC_diff :
      FC sig u = ∑' j : ℕ, (sigDiff sig j : ℂ) * u ^ (j + 1) := by
    unfold FC
    rw [sub_mul, one_mul, ← tsum_mul_left]
    have hmul : (∑' j : ℕ, u * ((sigPolyVal sig j : ℂ) * u ^ j)) =
        ∑' j : ℕ, (sigPolyVal sig j : ℂ) * u ^ (j + 1) := by
      refine tsum_congr fun j => ?_; rw [pow_succ]; ring
    rw [hmul, hsum.tsum_eq_zero_add]
    simp only [hP0, Nat.cast_zero, zero_mul, zero_add]
    rw [← hsum1.tsum_sub hsum2]
    refine tsum_congr fun j => ?_
    have hmono : sigPolyVal sig j ≤ sigPolyVal sig (j + 1) := sigPolyVal_mono hpos (Nat.le_succ j)
    have hcast : (sigDiff sig j : ℂ) = (sigPolyVal sig (j + 1) : ℂ) - (sigPolyVal sig j : ℂ) := by
      unfold sigDiff
      exact Nat.cast_sub hmono
    rw [hcast]
    ring
  rw [hFC_diff, ← tsum_mul_left]
  unfold HC
  refine tsum_congr fun j => ?_
  rw [pow_succ]
  ring

private lemma HC_ofReal (sig : Multiset ℕ) (t : ℝ) : HC sig (t : ℂ) = (HR sig t : ℂ) := by
  unfold HC HR
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  simp

private lemma norm_HC_le_HR (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖HC sig u‖ ≤ HR sig ‖u‖ := by
  unfold HC HR
  have h := norm_tsum_le_tsum_norm (summable_sigDiff_complex sig hu).norm
  refine le_trans h (le_of_eq (tsum_congr fun j => ?_))
  simp [norm_pow]

private lemma HR_zero (sig : Multiset ℕ) : HR sig 0 = 0 := by
  unfold HR
  simp

private lemma HR_strictMono {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0)
    {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (hlt : t₁ < t₂) (h2 : t₂ < 1) :
    HR sig t₁ < HR sig t₂ := by
  have hs1 := summable_sigDiff_real sig h0 (lt_trans hlt h2)
  have hs2 := summable_sigDiff_real sig (le_trans h0 (le_of_lt hlt)) h2
  unfold HR
  refine Summable.tsum_lt_tsum (i := 0) (fun j => ?_) ?_ hs1 hs2
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ h0 (le_of_lt hlt) (j + 2)
  · rw [sigDiff_zero hpos hne]
    simp only [Nat.cast_one, one_mul, zero_add]
    exact pow_lt_pow_left₀ hlt h0 (by norm_num)

private lemma HR_four_fifths_gt_one {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    1 < HR sig (4 / 5) := by
  have hs := summable_sigDiff_real sig (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
  have hge :
      (∑ j ∈ Finset.range 2, (sigDiff sig j : ℝ) * (4 / 5 : ℝ) ^ (j + 2)) ≤ HR sig (4 / 5) :=
    hs.sum_le_tsum (Finset.range 2) fun j _ => by positivity
  have h0 : sigDiff sig 0 = 1 := sigDiff_zero hpos hne
  have h1 : (1 : ℝ) ≤ (sigDiff sig 1 : ℝ) := by exact_mod_cast sigDiff_one_ge hpos hne
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0] at hge
  norm_num at hge ⊢
  nlinarith

private lemma HR_continuousOn (sig : Multiset ℕ) :
    ContinuousOn (HR sig) (Set.Icc (0 : ℝ) (4 / 5)) := by
  have hbound : Summable (fun j : ℕ => (sigDiff sig j : ℝ) * (4 / 5 : ℝ) ^ (j + 2)) :=
    summable_sigDiff_real sig (by norm_num) (by norm_num)
  have hcont : Continuous (fun x : Set.Icc (0 : ℝ) (4 / 5) => HR sig x.val) := by
    unfold HR
    refine continuous_tsum (fun j => ?_) hbound (fun j x => ?_)
    · exact continuous_const.mul (continuous_subtype_val.pow (j + 2))
    · rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg x.property.1 _))]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ x.property.1 x.property.2 (j + 2)
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

/-- 对任意非空正签名 sig，存在唯一的实根 u ∈ (0, 4/5) 满足 HR sig u = 1 -/
private lemma exists_unique_HR_root {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    ∃! u : ℝ, 0 < u ∧ u < 1 ∧ HR sig u = 1 := by
  have hmem : (1 : ℝ) ∈ Set.Icc (HR sig 0) (HR sig (4 / 5)) := by
    rw [HR_zero]
    exact ⟨by norm_num, le_of_lt (HR_four_fifths_gt_one hpos hne)⟩
  obtain ⟨u, huIcc, huEq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4 / 5) (HR_continuousOn sig) hmem
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le huIcc.1 with rfl | hlt
    · rw [HR_zero] at huEq; norm_num at huEq
    · exact hlt
  have hu_lt1 : u < 1 := lt_of_le_of_lt huIcc.2 (by norm_num)
  refine ⟨u, ⟨hu_pos, hu_lt1, huEq⟩, ?_⟩
  rintro v ⟨hv0, hv1, hvEq⟩
  rcases lt_trichotomy v u with hlt | heq | hgt
  · have := HR_strictMono hpos hne (le_of_lt hv0) hlt hu_lt1
    linarith
  · exact heq
  · have := HR_strictMono hpos hne (le_of_lt hu_pos) hgt hv1
    linarith

/-- HR sig u = 1 在实数上的等价展开：∑' j, P_sig(j) * u^j = (u * (1 - u))⁻¹ -/
private lemma tsum_sigPolyVal_of_HR_eq_one {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e)
    (hne : sig ≠ 0) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hHR : HR sig u = 1) :
    (∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j) = (u * (1 - u))⁻¹ := by
  have hunorm : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
    exact hu1
  have hC := HC_eq_mul_FC hpos hne hunorm
  rw [HC_ofReal, hHR] at hC
  unfold FC at hC
  have htsum_cast :
      (∑' j : ℕ, (sigPolyVal sig j : ℂ) * (u : ℂ) ^ j) =
        ((∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    simp
  rw [htsum_cast] at hC
  have hR : (1 : ℝ) = u * ((1 - u) * ∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j) := by
    exact_mod_cast hC
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have h1u_ne : 1 - u ≠ 0 := by linarith
  field_simp at hR ⊢
  linarith

/-! ### 三、Granvik 矩阵 B(N) 谱半径的精确刻画 -/

private lemma mem_spectrum_matrix_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ A ↔ ∃ v : Fin N → ℂ, v ≠ 0 ∧ A.mulVec v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor <;> rintro ⟨v, hv, hmul⟩ <;> refine ⟨v, hv, ?_⟩
  · have h1 : (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - A).mulVec v = μ • v - A.mulVec v := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, sub_eq_zero] at hmul
    exact hmul.symm
  · rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      hmul, sub_self]

private lemma B_mulVec_zero {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℂ) :
    (B N).mulVec v ⟨0, by omega⟩ = v ⟨0, by omega⟩ + v ⟨N - 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have h1 :
      ∑ j : Fin N, B N ⟨0, by omega⟩ j * v j =
        ∑ j : Fin N,
          if j = ⟨0, by omega⟩ then v ⟨0, by omega⟩
          else if j = ⟨N - 1, by omega⟩ then v ⟨N - 1, by omega⟩
          else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    by_cases hjN : j.val + 1 = N
    · have hj_eq : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hj_ne0 : j ≠ ⟨0, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [if_pos hjN, if_pos rfl, one_mul, if_neg hj_ne0, if_pos hj_eq, hj_eq]
    · by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hdvd1 : j.val + 1 ∣ 1 := by rw [hj0]
        rw [if_neg hjN, if_pos hdvd1, one_mul, if_pos hj_eq, hj_eq]
      · have hj_ne0 : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
        have hj_neN : j ≠ ⟨N - 1, by omega⟩ := fun h => hjN (by
          have hv := congrArg Fin.val h; dsimp at hv; omega)
        have hndvd : ¬ (j.val + 1 ∣ 1) := by
          intro h; have := Nat.le_of_dvd (by omega) h; omega
        rw [if_neg hjN, if_neg hndvd, zero_mul, if_neg hj_ne0, if_neg hj_neN]
  rw [h1]
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
  simp only [ite_true]
  congr 1
  rw [Finset.sum_eq_single_of_mem ⟨N - 1, by omega⟩
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  · simp [hne.symm]
  · intro j hj hneN
    have hne0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
    simp [hne0, hneN]

/-- 将向量 v : Fin N → ℂ 延拓为 1-based 自然数函数，避免 Fin 下标依赖 -/
private def vNat {N : ℕ} (v : Fin N → ℂ) (d : ℕ) : ℂ :=
  if h : 1 ≤ d ∧ d ≤ N then v ⟨d - 1, by omega⟩ else 0

private lemma vNat_of_fin {N : ℕ} (v : Fin N → ℂ) (j : Fin N) : vNat v (j.val + 1) = v j := by
  unfold vNat
  rw [dif_pos ⟨Nat.succ_pos _, j.isLt⟩]
  congr 1

private lemma B_mulVec_pos {N : ℕ} (v : Fin N → ℂ) (i : Fin N) (hi : 0 < i.val) :
    (B N).mulVec v i = ∑ d ∈ (i.val + 1).divisors.erase N, vNat v d := by
  rw [Matrix.mulVec, dotProduct]
  have h1 :
      ∑ j : Fin N, B N i j * v j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1), v j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    by_cases hjN : j.val + 1 = N
    · have hi0 : i.val ≠ 0 := by omega
      simp [hjN, hi0]
    · by_cases hdvd : j.val + 1 ∣ i.val + 1
      · simp [hjN, hdvd]
      · simp [hjN, hdvd]
  rw [h1]
  have hbij :
      (Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1)).image
        (fun j : Fin N => j.val + 1) = (i.val + 1).divisors.erase N := by
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨j, ⟨hjN, hdvd⟩, rfl⟩
      exact ⟨hjN, hdvd, Nat.succ_ne_zero _⟩
    · rintro ⟨hdN, hdvd, _⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_dvd_iff] at hdvd; exact Nat.succ_ne_zero _ hdvd
      have hdle : d ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      have hdlt : d - 1 < N := by omega
      have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
      exact ⟨⟨d - 1, hdlt⟩, ⟨by dsimp; omega, by dsimp; rwa [hd_sub]⟩, by dsimp; exact hd_sub⟩
  have hinj : Set.InjOn (fun j : Fin N => j.val + 1)
      ((Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1) : Finset (Fin N)) :
        Set (Fin N)) := by
    intro j₁ _ j₂ _ heq
    dsimp only at heq
    exact Fin.ext (by omega)
  rw [← hbij, Finset.sum_image (f := vNat v) hinj]
  refine Finset.sum_congr rfl fun j _ => (vNat_of_fin v j).symm

/-- N = 1 时，B 1 = 1，谱半径 b 1 = 1 -/
private lemma b_one : OMA.S_oeis_a275345.b 1 = 1 := by
  have hB1 : B 1 = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [B]
  have hspec : spectrum ℂ (B 1) = {1} := by
    ext μ
    rw [mem_spectrum_matrix_iff, Set.mem_singleton_iff, hB1]
    constructor
    · rintro ⟨v, hv, hmul⟩
      rw [Matrix.one_mulVec] at hmul
      have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i; exact h0)
      have h0 := congrFun hmul 0
      simp only [Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_right_cancel₀ hv0 (by rw [one_mul]; exact h0)).symm
    · rintro rfl
      refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
      rw [Matrix.one_mulVec, one_smul]
  unfold OMA.S_oeis_a275345.b spectralRadius
  rw [hspec]
  simp

/-- 对任意 N ≥ 2，若 u ∈ (0, 1) 满足 HR (signature N) u = 1，则谱半径 b N = u⁻¹ -/
private lemma b_eq_inv_of_HR_eq_one {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hHR : HR (signature N) u = 1) :
    OMA.S_oeis_a275345.b N = u⁻¹ := by
  have hN_pos : 0 < N := by omega
  have hsig_ne : signature N ≠ 0 := by
    intro h0; have := (signature_eq_zero_iff hN_pos).mp h0; omega
  have hsig_pos : ∀ e ∈ signature N, 1 ≤ e := fun _ => signature_pos
  have huC_norm : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
    exact hu1
  have huC_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu0)
  -- 第一步：构造特征值 u⁻¹ 的显式非零特征向量，证 u⁻¹ ∈ spectrum ℂ (B N)
  have hmem : ((u⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ (B N) := by
    rw [mem_spectrum_matrix_iff]
    let v : Fin N → ℂ := fun i =>
      if i.val + 1 = N then ((u⁻¹ - 1 : ℝ) : ℂ) else FC (signature (i.val + 1)) (u : ℂ)
    have hv0 : v ⟨0, by omega⟩ = 1 := by
      dsimp [v]
      have h0N : (0 : ℕ) + 1 ≠ N := by omega
      rw [if_neg h0N, signature_one, FC_empty huC_norm]
    refine ⟨v, fun h0 => one_ne_zero (hv0.symm.trans (congrFun h0 ⟨0, by omega⟩)), ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      subst hi_eq
      rw [B_mulVec_zero hN v, hv0]
      have hvN : v ⟨N - 1, by omega⟩ = ((u⁻¹ - 1 : ℝ) : ℂ) := by
        dsimp [v]; rw [if_pos (by omega)]
      rw [hvN]
      push_cast; ring
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      rw [B_mulVec_pos v i hi_pos]
      have hvNat_eq : ∀ d ∈ (i.val + 1).divisors.erase N,
          vNat v d = FC (signature d) (u : ℂ) := by
        intro d hd
        have hdN : d ≠ N := (Finset.mem_erase.mp hd).1
        have hddvd : d ∣ i.val + 1 := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
        have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_dvd_iff] at hddvd; exact Nat.succ_ne_zero _ hddvd
        have hdle : d ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hddvd
        have hdleN : d ≤ N := le_trans hdle i.isLt
        unfold vNat
        rw [dif_pos ⟨hdpos, hdleN⟩]
        dsimp [v]
        have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
        rw [hsub, if_neg hdN]
      rw [Finset.sum_congr rfl hvNat_eq]
      by_cases hiN : i.val + 1 = N
      · have hNmem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hN_pos.ne'⟩
        rw [hiN]
        have hsum_all := sum_divisors_FC hN huC_ne huC_norm
        have hsum_erase :
            ∑ d ∈ N.divisors.erase N, FC (signature d) (u : ℂ) =
              ((u : ℂ)⁻¹ - 1) * FC (signature N) (u : ℂ) := by
          have hadd := Finset.add_sum_erase N.divisors (fun d => FC (signature d) (u : ℂ)) hNmem
          rw [hsum_all] at hadd
          linear_combination hadd
        have hFC_N : FC (signature N) (u : ℂ) = (u : ℂ)⁻¹ := by
          have hHC := HC_eq_mul_FC hsig_pos hsig_ne huC_norm
          rw [HC_ofReal, hHR] at hHC
          have h1 : (1 : ℂ) = (u : ℂ) * FC (signature N) (u : ℂ) := by simpa using hHC
          field_simp [huC_ne]
          rw [mul_comm]
          exact h1.symm
        rw [hsum_erase, hFC_N]
        dsimp [v]
        rw [if_pos hiN]
        push_cast; ring
      · have hNnot : N ∉ (i.val + 1).divisors := by
          intro hmemN
          have := Nat.le_of_dvd (Nat.succ_pos _) (Nat.mem_divisors.mp hmemN).1
          omega
        rw [Finset.erase_eq_of_notMem hNnot, sum_divisors_FC (by omega) huC_ne huC_norm]
        dsimp [v]
        rw [if_neg hiN]
        push_cast; rfl
  -- 第二步：对任意 μ ∈ spectrum ℂ (B N)，证 ‖μ‖ ≤ u⁻¹
  have hub : ∀ μ ∈ spectrum ℂ (B N), ‖μ‖ ≤ u⁻¹ := by
    intro μ hμ
    by_cases hle1 : ‖μ‖ ≤ 1
    · have h1u : (1 : ℝ) ≤ u⁻¹ := (one_le_inv₀ hu0).mpr (le_of_lt hu1)
      exact le_trans hle1 h1u
    · push Not at hle1
      have hμ_ne0 : μ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hle1; linarith
      have hμ_ne1 : μ ≠ 1 := by
        intro h1; rw [h1, norm_one] at hle1; linarith
      let w : ℂ := μ⁻¹
      have hw_ne0 : w ≠ 0 := inv_ne_zero hμ_ne0
      have hw_lt1 : ‖w‖ < 1 := by
        dsimp [w]
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hle1
      obtain ⟨v, hv_ne, hmul⟩ := (mem_spectrum_matrix_iff (B N) μ).mp hμ
      -- 强归纳证对所有 i < N - 1，v i = v 0 * FC (signature (i + 1)) w
      have hind : ∀ k : ℕ, (hk : k + 1 < N) →
          v ⟨k, by omega⟩ = v ⟨0, by omega⟩ * FC (signature (k + 1)) w := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          cases k with
          | zero =>
            rw [show (0 : ℕ) + 1 = 1 from rfl, signature_one, FC_empty hw_lt1, mul_one]
          | succ k =>
            have hrow := congrFun hmul ⟨k + 1, by omega⟩
            simp only [Pi.smul_apply, smul_eq_mul] at hrow
            rw [B_mulVec_pos v ⟨k + 1, by omega⟩ (Nat.succ_pos k)] at hrow
            have hNnot : N ∉ (k + 2).divisors := by
              intro hmemN
              have := Nat.le_of_dvd (Nat.succ_pos _) (Nat.mem_divisors.mp hmemN).1
              omega
            rw [Finset.erase_eq_of_notMem hNnot] at hrow
            have hself_mem : k + 2 ∈ (k + 2).divisors :=
              Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.succ_ne_zero _⟩
            rw [← Finset.add_sum_erase _ _ hself_mem] at hrow
            have hv_self : vNat v (k + 2) = v ⟨k + 1, by omega⟩ := vNat_of_fin v ⟨k + 1, by omega⟩
            rw [hv_self] at hrow
            have hproper :
                ∑ d ∈ (k + 2).divisors.erase (k + 2), vNat v d =
                  v ⟨0, by omega⟩ * ∑ d ∈ (k + 2).divisors.erase (k + 2), FC (signature d) w := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd_ne : d ≠ k + 2 := (Finset.mem_erase.mp hd).1
              have hddvd : d ∣ k + 2 := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
              have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
                rw [h0, zero_dvd_iff] at hddvd; exact Nat.succ_ne_zero _ hddvd
              have hdlt : d < k + 2 := lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos _) hddvd) hd_ne
              unfold vNat
              rw [dif_pos ⟨hdpos, by omega⟩]
              have hih := ih (d - 1) (by omega) (by omega)
              simpa [Nat.sub_add_cancel hdpos] using hih
            rw [hproper] at hrow
            have hsum_all := sum_divisors_FC (n := k + 2) (by omega) hw_ne0 hw_lt1
            have hw_inv : w⁻¹ = μ := inv_inv μ
            rw [hw_inv] at hsum_all
            have hsum_er :
                ∑ d ∈ (k + 2).divisors.erase (k + 2), FC (signature d) w =
                  (μ - 1) * FC (signature (k + 2)) w := by
              have hadd := Finset.add_sum_erase (k + 2).divisors (fun d => FC (signature d) w) hself_mem
              rw [hsum_all] at hadd
              linear_combination hadd
            rw [hsum_er] at hrow
            have hdiff : (μ - 1) * v ⟨k + 1, by omega⟩ =
                (μ - 1) * (v ⟨0, by omega⟩ * FC (signature (k + 2)) w) := by
              linear_combination -hrow
            exact mul_left_cancel₀ (sub_ne_zero.mpr hμ_ne1) hdiff
      -- 由第 0 行得 v (N - 1) = (μ - 1) * v 0，从而 v 0 ≠ 0
      have hrow0 := congrFun hmul ⟨0, by omega⟩
      simp only [Pi.smul_apply, smul_eq_mul] at hrow0
      rw [B_mulVec_zero hN v] at hrow0
      have hvN_eq : v ⟨N - 1, by omega⟩ = (μ - 1) * v ⟨0, by omega⟩ := by
        linear_combination hrow0
      have hv0_ne : v ⟨0, by omega⟩ ≠ 0 := by
        intro hv0
        apply hv_ne
        funext i
        by_cases hiN : i.val + 1 = N
        · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq, hvN_eq, hv0, mul_zero]; rfl
        · have hi_lt : i.val + 1 < N := by omega
          have := hind i.val hi_lt
          simpa [hv0] using this
      -- 由第 N - 1 行得 HC (signature N) w = 1
      have hrowN := congrFun hmul ⟨N - 1, by omega⟩
      simp only [Pi.smul_apply, smul_eq_mul] at hrowN
      rw [B_mulVec_pos v ⟨N - 1, by omega⟩ (by dsimp; omega)] at hrowN
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1] at hrowN
      have hproperN :
          ∑ d ∈ N.divisors.erase N, vNat v d =
            v ⟨0, by omega⟩ * ∑ d ∈ N.divisors.erase N, FC (signature d) w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdN : d ≠ N := (Finset.mem_erase.mp hd).1
        have hddvd : d ∣ N := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
        have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_dvd_iff] at hddvd; exact hN_pos.ne' hddvd
        have hdlt : d < N := lt_of_le_of_ne (Nat.le_of_dvd hN_pos hddvd) hdN
        unfold vNat
        rw [dif_pos ⟨hdpos, by omega⟩]
        have hih := hind (d - 1) (by omega)
        simpa [Nat.sub_add_cancel hdpos] using hih
      rw [hproperN] at hrowN
      have hNmem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hN_pos.ne'⟩
      have hsum_allN := sum_divisors_FC hN hw_ne0 hw_lt1
      have hw_inv : w⁻¹ = μ := inv_inv μ
      rw [hw_inv] at hsum_allN
      have hsum_erN :
          ∑ d ∈ N.divisors.erase N, FC (signature d) w = (μ - 1) * FC (signature N) w := by
        have hadd := Finset.add_sum_erase N.divisors (fun d => FC (signature d) w) hNmem
        rw [hsum_allN] at hadd
        linear_combination hadd
      rw [hsum_erN, hvN_eq] at hrowN
      have hFC_eq : FC (signature N) w = μ := by
        have hmul_cancel : (v ⟨0, by omega⟩ * (μ - 1)) * FC (signature N) w =
            (v ⟨0, by omega⟩ * (μ - 1)) * μ := by
          linear_combination hrowN
        exact mul_left_cancel₀ (mul_ne_zero hv0_ne (sub_ne_zero.mpr hμ_ne1)) hmul_cancel
      have hHC_one : HC (signature N) w = 1 := by
        rw [HC_eq_mul_FC hsig_pos hsig_ne hw_lt1, hFC_eq]
        dsimp [w]
        exact inv_mul_cancel₀ hμ_ne0
      have hHR_ge : 1 ≤ HR (signature N) ‖w‖ := by
        calc
          (1 : ℝ) = ‖HC (signature N) w‖ := by rw [hHC_one, norm_one]
          _ ≤ HR (signature N) ‖w‖ := norm_HC_le_HR (signature N) hw_lt1
      have hu_le_w : u ≤ ‖w‖ := by
        by_contra hlt
        push Not at hlt
        have := HR_strictMono hsig_pos hsig_ne (norm_nonneg w) hlt hu1
        linarith
      have hnorm_w : ‖w‖ = ‖μ‖⁻¹ := norm_inv μ
      rw [hnorm_w] at hu_le_w
      have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne0
      calc
        ‖μ‖ = (‖μ‖⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ u⁻¹ := inv_anti₀ hu0 hu_le_w
  -- 第三步：合并上下界得到 spectralRadius ℂ (B N) = ENNReal.ofReal (u⁻¹)
  have hsr : spectralRadius ℂ (B N) = ENNReal.ofReal (u⁻¹) := by
    unfold spectralRadius
    apply le_antisymm
    · refine iSup₂_le fun μ hμ => ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
      exact ENNReal.ofReal_le_ofReal (hub μ hμ)
    · have hle := le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ (B N)) => (‖μ‖₊ : ENNReal))
        ((u⁻¹ : ℝ) : ℂ) hmem
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu0))] at hle
      exact hle
  unfold OMA.S_oeis_a275345.b
  rw [hsr, ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hu0))]

/-- 推论（反向）：若正整数 M, N 素数签名相同，则谱半径相等 b M = b N -/
private lemma b_eq_of_signature_eq {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hsig : signature M = signature N) :
    OMA.S_oeis_a275345.b M = OMA.S_oeis_a275345.b N := by
  by_cases hM1 : M = 1
  · subst hM1
    have hN1 : N = 1 := (signature_eq_zero_iff hN).mp (hsig.symm.trans signature_one)
    subst hN1; rfl
  · have hM2 : 2 ≤ M := by omega
    have hsig_ne : signature M ≠ 0 := fun h0 => hM1 ((signature_eq_zero_iff hM).mp h0)
    have hN1 : N ≠ 1 := fun h1 => hsig_ne (hsig.trans (h1 ▸ signature_one))
    have hN2 : 2 ≤ N := by omega
    obtain ⟨u, ⟨hu0, hu1, hHR⟩, _⟩ := exists_unique_HR_root (fun _ => signature_pos) hsig_ne
    rw [b_eq_inv_of_HR_eq_one hM2 hu0 hu1 hHR,
      b_eq_inv_of_HR_eq_one hN2 hu0 hu1 (hsig ▸ hHR)]


/-! ### Part 4: Exact binomial-basis evaluation of `HR` and domination monotonicity -/

private lemma HR_eq_t_mul_one_sub_mul_tsum {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e)
    (hne : sig ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HR sig t = t * (1 - t) * ∑' j : ℕ, (sigPolyVal sig j : ℝ) * t ^ j := by
  have htnorm : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht0]; exact ht1
  have hC := HC_eq_mul_FC hpos hne htnorm
  rw [HC_ofReal] at hC
  unfold FC at hC
  have htsum_cast :
      (∑' j : ℕ, (sigPolyVal sig j : ℂ) * (t : ℂ) ^ j) =
        ((∑' j : ℕ, (sigPolyVal sig j : ℝ) * t ^ j : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    simp
  rw [htsum_cast] at hC
  have hR : HR sig t = t * ((1 - t) * ∑' j : ℕ, (sigPolyVal sig j : ℝ) * t ^ j) := by
    exact_mod_cast hC
  linarith

private def SigDom (l₁ l₂ : List ℕ) : Prop :=
  l₁.length ≤ l₂.length ∧ ∀ i, i < l₁.length → l₁.getD i 0 ≤ l₂.getD i 0

private lemma sigPolyVal_le_of_dom :
    ∀ (l₁ l₂ : List ℕ), SigDom l₁ l₂ → (∀ e ∈ l₂, 1 ≤ e) →
    ∀ j : ℕ, 1 ≤ j → sigPolyVal (l₁ : Multiset ℕ) j ≤ sigPolyVal (l₂ : Multiset ℕ) j := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ _ _ j hj
      change sigPolyVal 0 j ≤ sigPolyVal (l₂ : Multiset ℕ) j
      rw [sigPolyVal_empty]
      exact sigPolyVal_pos hj
  | cons e₁ t₁ ih =>
      intro l₂ hdom hpos₂ j hj
      cases l₂ with
      | nil => exact absurd hdom.1 (by simp)
      | cons e₂ t₂ =>
          have he : e₁ ≤ e₂ := by simpa using hdom.2 0 (by simp)
          have hdom' : SigDom t₁ t₂ :=
            ⟨by simpa using hdom.1, fun i hi => by simpa using hdom.2 (i + 1) (by simp; omega)⟩
          have hpos₂' : ∀ e ∈ t₂, 1 ≤ e := fun e h => hpos₂ e (List.mem_cons_of_mem e₂ h)
          change sigPolyVal (e₁ ::ₘ (t₁ : Multiset ℕ)) j ≤ sigPolyVal (e₂ ::ₘ (t₂ : Multiset ℕ)) j
          rw [show e₁ ::ₘ (t₁ : Multiset ℕ) = {e₁} + (t₁ : Multiset ℕ) from rfl,
            show e₂ ::ₘ (t₂ : Multiset ℕ) = {e₂} + (t₂ : Multiset ℕ) from rfl,
            sigPolyVal_add, sigPolyVal_add, sigPolyVal_singleton, sigPolyVal_singleton]
          have hch : (e₁ + j - 1).choose e₁ ≤ (e₂ + j - 1).choose e₂ := by
            have h1 : (e₁ + j - 1).choose e₁ = (e₁ + j - 1).choose (j - 1) := by
              rw [← Nat.choose_symm (by omega : e₁ ≤ e₁ + j - 1)]
              congr 1; omega
            have h2 : (e₂ + j - 1).choose e₂ = (e₂ + j - 1).choose (j - 1) := by
              rw [← Nat.choose_symm (by omega : e₂ ≤ e₂ + j - 1)]
              congr 1; omega
            rw [h1, h2]
            exact Nat.choose_le_choose (j - 1) (by omega)
          exact Nat.mul_le_mul hch (ih t₂ hdom' hpos₂' j hj)

private lemma HR_le_of_dom {l₁ l₂ : List ℕ} (hdom : SigDom l₁ l₂) (hl₁ : l₁ ≠ [])
    (hpos₁ : ∀ e ∈ l₁, 1 ≤ e) (hpos₂ : ∀ e ∈ l₂, 1 ≤ e)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HR (l₁ : Multiset ℕ) t ≤ HR (l₂ : Multiset ℕ) t := by
  have hl₂ : l₂ ≠ [] := by intro h; subst h; cases l₁ with | nil => exact hl₁ rfl | cons _ _ => exact absurd hdom.1 (by simp)
  have hne₁ : (l₁ : Multiset ℕ) ≠ 0 := by simpa using hl₁
  have hne₂ : (l₂ : Multiset ℕ) ≠ 0 := by simpa using hl₂
  have hp₁ : ∀ e ∈ (l₁ : Multiset ℕ), 1 ≤ e := fun e h => hpos₁ e (by simpa using h)
  have hp₂ : ∀ e ∈ (l₂ : Multiset ℕ), 1 ≤ e := fun e h => hpos₂ e (by simpa using h)
  rw [HR_eq_t_mul_one_sub_mul_tsum hp₁ hne₁ ht0.le ht1,
    HR_eq_t_mul_one_sub_mul_tsum hp₂ hne₂ ht0.le ht1]
  have hfac : 0 ≤ t * (1 - t) := by nlinarith
  refine mul_le_mul_of_nonneg_left ?_ hfac
  refine Summable.tsum_le_tsum (fun j => ?_) (summable_sigPolyVal_norm _ ht0.le ht1)
    (summable_sigPolyVal_norm _ ht0.le ht1)
  cases j with
  | zero =>
      rw [sigPolyVal_zero_of_ne_zero hp₁ hne₁, sigPolyVal_zero_of_ne_zero hp₂ hne₂]
  | succ j =>
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0.le _)
      exact_mod_cast sigPolyVal_le_of_dom l₁ l₂ hdom hpos₂ (j + 1) (Nat.succ_pos j)

private lemma summable_choose_pow (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun j : ℕ => (j.choose k : ℝ) * t ^ j) := by
  have hbase : Summable (fun j : ℕ => (j : ℝ) ^ k * t ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg ht0])
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hbase
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0 j)
  have hle : j.choose k ≤ j ^ k := by
    have hmul := Nat.descFactorial_eq_factorial_mul_choose j k
    have hd : j.descFactorial k ≤ j ^ k := Nat.descFactorial_le_pow j k
    have hf : 1 ≤ k.factorial := Nat.factorial_pos k
    nlinarith
  exact_mod_cast hle

private lemma tsum_choose_pow (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∑' j : ℕ, (j.choose k : ℝ) * t ^ j) = t ^ k / (1 - t) ^ (k + 1) := by
  have h1t : 1 - t ≠ 0 := by linarith
  induction k with
  | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, zero_add, pow_one]
      rw [tsum_geometric_of_lt_one ht0 ht1, one_div]
  | succ k ih =>
      have hs1 := summable_choose_pow (k + 1) ht0 ht1
      have hs0 := summable_choose_pow k ht0 ht1
      have hshift :
          (∑' j : ℕ, ((j + 1).choose (k + 1) : ℝ) * t ^ (j + 1)) =
            ∑' j : ℕ, (j.choose (k + 1) : ℝ) * t ^ j := by
        rw [hs1.tsum_eq_zero_add]
        simp [Nat.choose_zero_succ]
      have hpas :
          (∑' j : ℕ, ((j + 1).choose (k + 1) : ℝ) * t ^ (j + 1)) =
            t * (∑' j : ℕ, (j.choose (k + 1) : ℝ) * t ^ j) +
            t * (∑' j : ℕ, (j.choose k : ℝ) * t ^ j) := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left t).tsum_add (hs0.mul_left t)]
        refine tsum_congr fun j => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ']
        ring
      have heq : (1 - t) * (∑' j : ℕ, (j.choose (k + 1) : ℝ) * t ^ j) =
          t * (∑' j : ℕ, (j.choose k : ℝ) * t ^ j) := by
        linarith [hshift, hpas]
      rw [ih] at heq
      have hpow : (1 - t) ^ (k + 2) = (1 - t) * (1 - t) ^ (k + 1) := by rw [pow_succ']
      rw [hpow, pow_succ']
      field_simp [h1t] at heq ⊢
      linarith

private lemma choose_add_sub_one_eq_sum {e : ℕ} (he : 1 ≤ e) (j : ℕ) :
    (e + j - 1).choose e =
      ∑ k ∈ Finset.range (e + 1), (if k = 0 then 0 else (e - 1).choose (k - 1)) * j.choose k := by
  have hv := Nat.add_choose_eq (e - 1) j e
  rw [show e - 1 + j = e + j - 1 by omega] at hv
  rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hke : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only
  rw [show e + 1 - 1 - k = e - k by omega]
  by_cases hk0 : k = 0
  · subst hk0
    simp [Nat.choose_eq_zero_of_lt (by omega : e - 1 < e)]
  · rw [if_neg hk0]
    have hsub : e - (e - k) = k := by omega
    rw [hsub]
    have hsym : (e - 1).choose (e - k) = (e - 1).choose (k - 1) := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ e - 1)]
      congr 1; omega
    rw [hsym]

private lemma choose_mul_choose_eq_sum (a b j : ℕ) :
    j.choose a * j.choose b =
      ∑ r ∈ Finset.range (a + b + 1),
        (if r ≤ a + b then r.choose a * a.choose (a + b - r) else 0) * j.choose r := by
  by_cases haj : a ≤ j
  · have hv := Nat.add_choose_eq a (j - a) b
    rw [Nat.add_sub_of_le haj, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    rw [hv, Finset.mul_sum]
    have hsplit : Finset.range (a + b + 1) = Finset.range a ∪ Finset.Ico a (a + b + 1) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range a) (Finset.Ico a (a + b + 1)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      have := Finset.mem_range.mp hr1; have := (Finset.mem_Ico.mp hr2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlo : ∑ r ∈ Finset.range a,
        (if r ≤ a + b then r.choose a * a.choose (a + b - r) else 0) * j.choose r = 0 := by
      apply Finset.sum_eq_zero; intro r hr
      have hra : r < a := Finset.mem_range.mp hr
      simp [Nat.choose_eq_zero_of_lt hra]
    rw [hlo, zero_add]
    refine Finset.sum_bij (fun i _ => a + (b - i)) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; omega
    · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_range] at hi1 hi2; omega
    · intro r hr; simp only [Finset.mem_Ico] at hr
      exact ⟨a + b - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      dsimp only
      have hib : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [if_pos (by omega : a + (b - i) ≤ a + b)]
      have hsub1 : a + b - (a + (b - i)) = i := by omega
      rw [hsub1]
      by_cases hle : a + (b - i) ≤ j
      · have hm := Nat.choose_mul (n := j) (k := a + (b - i)) (s := a) (by omega)
        -- Nat.choose_mul : j.choose k * k.choose s = j.choose s * (j - s).choose (k - s)
        have hksub : a + (b - i) - a = b - i := by omega
        rw [hksub] at hm
        calc j.choose a * (a.choose i * (j - a).choose (b - i))
            = a.choose i * (j.choose a * (j - a).choose (b - i)) := by ring
          _ = a.choose i * (j.choose (a + (b - i)) * (a + (b - i)).choose a) := by rw [← hm]
          _ = (a + (b - i)).choose a * a.choose i * j.choose (a + (b - i)) := by ring
      · have h1 : (j - a).choose (b - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : j.choose (a + (b - i)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h1, h2]; ring
  · have hza : j.choose a = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hza, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro r _
    by_cases hrj : r ≤ j
    · have hra : r < a := by omega
      simp [Nat.choose_eq_zero_of_lt hra]
    · simp [Nat.choose_eq_zero_of_lt (by omega : j < r)]

private def singleCoeffs (e : ℕ) : List ℕ :=
  (List.range (e + 1)).map fun k => if k = 0 then 0 else (e - 1).choose (k - 1)

private def mulBinomCoeffs (c₁ c₂ : List ℕ) : List ℕ :=
  (List.range (c₁.length + c₂.length)).map fun r =>
    ∑ a ∈ Finset.range c₁.length, ∑ b ∈ Finset.range c₂.length,
      if r ≤ a + b then c₁.getD a 0 * c₂.getD b 0 * (r.choose a * a.choose (a + b - r)) else 0

private def sigCoeffs : List ℕ → List ℕ
  | [] => [1]
  | e :: es => mulBinomCoeffs (singleCoeffs e) (sigCoeffs es)

private lemma mulBinomCoeffs_eval (c₁ c₂ : List ℕ) (j : ℕ) :
    (∑ r ∈ Finset.range (mulBinomCoeffs c₁ c₂).length, (mulBinomCoeffs c₁ c₂).getD r 0 * j.choose r) =
      (∑ a ∈ Finset.range c₁.length, c₁.getD a 0 * j.choose a) *
      (∑ b ∈ Finset.range c₂.length, c₂.getD b 0 * j.choose b) := by
  have hlen : (mulBinomCoeffs c₁ c₂).length = c₁.length + c₂.length := by simp [mulBinomCoeffs]
  rw [hlen, Finset.sum_mul]
  have hterm : ∀ r ∈ Finset.range (c₁.length + c₂.length),
      (mulBinomCoeffs c₁ c₂).getD r 0 * j.choose r =
      ∑ a ∈ Finset.range c₁.length, ∑ b ∈ Finset.range c₂.length,
        (if r ≤ a + b then c₁.getD a 0 * c₂.getD b 0 * (r.choose a * a.choose (a + b - r)) else 0) * j.choose r := by
    intro r hr
    have hlt : r < c₁.length + c₂.length := Finset.mem_range.mp hr
    have hget : (mulBinomCoeffs c₁ c₂).getD r 0 =
        ∑ a ∈ Finset.range c₁.length, ∑ b ∈ Finset.range c₂.length,
          if r ≤ a + b then c₁.getD a 0 * c₂.getD b 0 * (r.choose a * a.choose (a + b - r)) else 0 := by
      unfold mulBinomCoeffs
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
      rfl
    rw [hget, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have ha_lt : a < c₁.length := Finset.mem_range.mp ha
  have hb_lt : b < c₂.length := Finset.mem_range.mp hb
  have hsub : Finset.range (a + b + 1) ⊆ Finset.range (c₁.length + c₂.length) := by
    intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
  have hsum_eq :
      ∑ r ∈ Finset.range (c₁.length + c₂.length),
        (if r ≤ a + b then c₁.getD a 0 * c₂.getD b 0 * (r.choose a * a.choose (a + b - r)) else 0) * j.choose r =
      ∑ r ∈ Finset.range (a + b + 1),
        (c₁.getD a 0 * c₂.getD b 0) * ((if r ≤ a + b then r.choose a * a.choose (a + b - r) else 0) * j.choose r) := by
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro r hr
      have hrle : r ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [if_pos hrle]; ring
    · intro r _ hrnot
      have hgt : ¬ r ≤ a + b := by simp only [Finset.mem_range] at hrnot; omega
      simp [hgt]
  rw [hsum_eq, ← Finset.mul_sum, ← choose_mul_choose_eq_sum a b j]
  ring

private lemma sigPolyVal_eq_sum_sigCoeffs :
    ∀ (l : List ℕ), (∀ e ∈ l, 1 ≤ e) → ∀ j : ℕ,
    sigPolyVal (l : Multiset ℕ) j =
      ∑ k ∈ Finset.range (sigCoeffs l).length, (sigCoeffs l).getD k 0 * j.choose k := by
  intro l
  induction l with
  | nil =>
      intro _ j
      change sigPolyVal 0 j = _
      simp [sigPolyVal_empty, sigCoeffs]
  | cons e es ih =>
      intro hpos j
      have he1 : 1 ≤ e := hpos e List.mem_cons_self
      have hes : ∀ x ∈ es, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem e hx)
      change sigPolyVal (e ::ₘ (es : Multiset ℕ)) j = _
      rw [show e ::ₘ (es : Multiset ℕ) = {e} + (es : Multiset ℕ) from rfl,
        sigPolyVal_add, sigPolyVal_singleton, sigCoeffs, mulBinomCoeffs_eval, ← ih hes j]
      congr 1
      rw [choose_add_sub_one_eq_sum he1 j]
      have hlen : (singleCoeffs e).length = e + 1 := by simp [singleCoeffs]
      rw [hlen]
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : k < e + 1 := Finset.mem_range.mp hk
      have hget : (singleCoeffs e).getD k 0 = if k = 0 then 0 else (e - 1).choose (k - 1) := by
        unfold singleCoeffs
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
        rfl
      rw [hget]

private def hrNum (l : List ℕ) (p q : ℕ) : ℕ :=
  let cs := sigCoeffs l
  let D := cs.length - 1
  ∑ k ∈ Finset.range cs.length, cs.getD k 0 * p ^ (k + 1) * (q - p) ^ (D - k)

private def hrDen (l : List ℕ) (p q : ℕ) : ℕ :=
  let D := (sigCoeffs l).length - 1
  q * (q - p) ^ D

private lemma HR_eq_div_rat {l : List ℕ} (hl : l ≠ []) (hpos : ∀ e ∈ l, 1 ≤ e)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    HR (l : Multiset ℕ) ((p : ℝ) / (q : ℝ)) = (hrNum l p q : ℝ) / (hrDen l p q : ℝ) := by
  have hne : (l : Multiset ℕ) ≠ 0 := by simpa using hl
  have hpm : ∀ e ∈ (l : Multiset ℕ), 1 ≤ e := fun e h => hpos e (by simpa using h)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := by positivity
  have ht1 : (p : ℝ) / (q : ℝ) < 1 := (div_lt_one hqpos).mpr (by exact_mod_cast hpq)
  rw [HR_eq_t_mul_one_sub_mul_tsum hpm hne ht0 ht1]
  set cs := sigCoeffs l
  set D := cs.length - 1
  have hcs_len : 1 ≤ cs.length := by
    cases l with
    | nil => exact absurd rfl hl
    | cons e es => simp [cs, sigCoeffs, mulBinomCoeffs, singleCoeffs]; omega
  have htsum_eq :
      (∑' j : ℕ, (sigPolyVal (l : Multiset ℕ) j : ℝ) * ((p : ℝ) / (q : ℝ)) ^ j) =
      ∑ k ∈ Finset.range cs.length,
        (cs.getD k 0 : ℝ) * (((p : ℝ) / (q : ℝ)) ^ k / (1 - (p : ℝ) / (q : ℝ)) ^ (k + 1)) := by
    have hcongr : ∀ j : ℕ,
        (sigPolyVal (l : Multiset ℕ) j : ℝ) * ((p : ℝ) / (q : ℝ)) ^ j =
        ∑ k ∈ Finset.range cs.length, ((cs.getD k 0 : ℝ) * (j.choose k : ℝ) * ((p : ℝ) / (q : ℝ)) ^ j) := by
      intro j
      rw [sigPolyVal_eq_sum_sigCoeffs l hpos j, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; push_cast; ring
    rw [tsum_congr hcongr, Summable.tsum_finsetSum (fun k _ => by
      have hs := (summable_choose_pow k ht0 ht1).mul_left (cs.getD k 0 : ℝ)
      exact hs.congr (fun j => by ring))]
    apply Finset.sum_congr rfl; intro k _
    have h1 : (∑' j : ℕ, (cs.getD k 0 : ℝ) * (j.choose k : ℝ) * ((p : ℝ) / (q : ℝ)) ^ j) =
        (cs.getD k 0 : ℝ) * ∑' j : ℕ, (j.choose k : ℝ) * ((p : ℝ) / (q : ℝ)) ^ j := by
      rw [← tsum_mul_left]; refine tsum_congr fun j => by ring
    rw [h1, tsum_choose_pow k ht0 ht1]
  rw [htsum_eq, Finset.mul_sum]
  have hqp_pos : (0 : ℝ) < ((q - p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1mt : 1 - (p : ℝ) / (q : ℝ) = ((q - p : ℕ) : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub hpq.le]; field_simp [hqpos.ne']
  unfold hrNum hrDen
  dsimp only
  change (∑ k ∈ Finset.range cs.length,
      (p : ℝ) / (q : ℝ) * (1 - (p : ℝ) / (q : ℝ)) *
      ((cs.getD k 0 : ℝ) * (((p : ℝ) / (q : ℝ)) ^ k / (1 - (p : ℝ) / (q : ℝ)) ^ (k + 1)))) =
    ((∑ k ∈ Finset.range cs.length, cs.getD k 0 * p ^ (k + 1) * (q - p) ^ (D - k) : ℕ) : ℝ) /
    ((q * (q - p) ^ D : ℕ) : ℝ)
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkD : k ≤ D := by have := Finset.mem_range.mp hk; omega
  have hpowD : ((q - p : ℕ) : ℝ) ^ D = ((q - p : ℕ) : ℝ) ^ k * ((q - p : ℕ) : ℝ) ^ (D - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkD]
  rw [h1mt, div_pow, div_pow]
  push_cast
  rw [hpowD, pow_succ, pow_succ, pow_succ]
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  have hqpne : ((q - p : ℕ) : ℝ) ≠ 0 := hqp_pos.ne'
  field_simp [hqne, hqpne]

private lemma HR_lt_one_of_hrNum_lt {l : List ℕ} (hl : l ≠ []) (hpos : ∀ e ∈ l, 1 ≤ e)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hlt : hrNum l p q < hrDen l p q) :
    HR (l : Multiset ℕ) ((p : ℝ) / (q : ℝ)) < 1 := by
  rw [HR_eq_div_rat hl hpos hp hpq]
  have hden_pos : (0 : ℝ) < (hrDen l p q : ℝ) := by
    unfold hrDen
    have h1 : 0 < q * (q - p) ^ ((sigCoeffs l).length - 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    exact_mod_cast h1
  rw [div_lt_one hden_pos]
  exact_mod_cast hlt

private lemma HR_gt_one_of_hrDen_lt {l : List ℕ} (hl : l ≠ []) (hpos : ∀ e ∈ l, 1 ≤ e)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hgt : hrDen l p q < hrNum l p q) :
    1 < HR (l : Multiset ℕ) ((p : ℝ) / (q : ℝ)) := by
  rw [HR_eq_div_rat hl hpos hp hpq]
  have hden_pos : (0 : ℝ) < (hrDen l p q : ℝ) := by
    unfold hrDen
    have h1 : 0 < q * (q - p) ^ ((sigCoeffs l).length - 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    exact_mod_cast h1
  rw [one_lt_div hden_pos]
  exact_mod_cast hgt

/-! ### Part 5: 30 inside signatures, 9 minimal boundary signatures, and exact separation -/

private def inside30 : List (List ℕ) :=
  [ [1], [2], [1, 1], [3], [4], [2, 1], [5], [1, 1, 1], [3, 1], [6],
    [2, 2], [7], [4, 1], [2, 1, 1], [8], [3, 2], [5, 1], [9], [1, 1, 1, 1], [3, 1, 1],
    [10], [6, 1], [4, 2], [2, 2, 1], [3, 3], [11], [7, 1], [12], [4, 1, 1], [5, 2] ]

private def seps29 : List (ℕ × ℕ) :=
  [ (3, 5), (5, 11), (4, 9), (2, 5), (3, 8), (4, 11), (10, 29), (1, 3), (7, 22), (5, 16),
    (3, 10), (5, 17), (2, 7), (5, 18), (3, 11), (4, 15), (6, 23), (8, 31), (1, 4), (13, 53),
    (8, 33), (7, 29), (5, 21), (4, 17), (7, 30), (3, 13), (2, 9), (13, 59), (9, 41) ]

private def boundary9 : List (List ℕ) :=
  [ [1, 1, 1, 1, 1], [2, 1, 1, 1], [2, 2, 2], [3, 2, 1], [4, 3], [5, 1, 1], [6, 2], [8, 1], [13] ]

private def checkSepsGo : List (List ℕ) → List (ℕ × ℕ) → Bool
  | l₁ :: l₂ :: ls, (p, q) :: ss =>
      decide (0 < p ∧ p < q ∧ hrNum l₁ p q < hrDen l₁ p q ∧ hrDen l₂ p q < hrNum l₂ p q) &&
      checkSepsGo (l₂ :: ls) ss
  | [_], [] => true
  | _, _ => false

private def checkBoundary : Bool :=
  decide (hrNum [5, 2] 5 23 < hrDen [5, 2] 5 23) &&
  boundary9.all fun c => decide (hrDen c 5 23 < hrNum c 5 23)

private lemma checkSeps_ok : checkSepsGo inside30 seps29 = true := by decide +kernel
private lemma checkBoundary_ok : checkBoundary = true := by decide +kernel

private lemma inside30_nonempty_pos (l : List ℕ) (hl : l ∈ inside30) :
    l ≠ [] ∧ ∀ e ∈ l, 1 ≤ e := by
  revert l hl
  decide

private lemma boundary9_nonempty_pos (c : List ℕ) (hc : c ∈ boundary9) :
    c ≠ [] ∧ ∀ e ∈ c, 1 ≤ e := by
  revert c hc
  decide

/-- The unique `HR`-root `u` of a non-empty positive list signature. -/
private noncomputable def rootOf (l : List ℕ) : ℝ :=
  if h : l ≠ [] ∧ ∀ e ∈ l, 1 ≤ e then
    Classical.choose (exists_unique_HR_root (sig := (l : Multiset ℕ))
      (fun e he => h.2 e (by simpa using he)) (by simpa using h.1))
  else 0

private lemma rootOf_spec {l : List ℕ} (hl : l ≠ []) (hpos : ∀ e ∈ l, 1 ≤ e) :
    0 < rootOf l ∧ rootOf l < 1 ∧ HR (l : Multiset ℕ) (rootOf l) = 1 := by
  have h : l ≠ [] ∧ ∀ e ∈ l, 1 ≤ e := ⟨hl, hpos⟩
  unfold rootOf
  rw [dif_pos h]
  exact (Classical.choose_spec (exists_unique_HR_root (sig := (l : Multiset ℕ))
    (fun e he => hpos e (by simpa using he)) (by simpa using hl))).1

private lemma rootOf_eq_of_HR_eq_one {l : List ℕ} (hl : l ≠ []) (hpos : ∀ e ∈ l, 1 ≤ e)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hHR : HR (l : Multiset ℕ) u = 1) :
    rootOf l = u := by
  have h : l ≠ [] ∧ ∀ e ∈ l, 1 ≤ e := ⟨hl, hpos⟩
  have hspec := Classical.choose_spec (exists_unique_HR_root (sig := (l : Multiset ℕ))
    (fun e he => hpos e (by simpa using he)) (by simpa using hl))
  have hr : rootOf l = Classical.choose (exists_unique_HR_root (sig := (l : Multiset ℕ))
    (fun e he => hpos e (by simpa using he)) (by simpa using hl)) := by
    unfold rootOf; rw [dif_pos h]
  rw [hr]
  exact (hspec.2 u ⟨hu0, hu1, hHR⟩).symm

private lemma rootOf_lt_of_HR_gt_one {l : List ℕ} (hl : l ≠ []) (hpos : ∀ e ∈ l, 1 ≤ e)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hgt : 1 < HR (l : Multiset ℕ) t) :
    rootOf l < t := by
  obtain ⟨hr0, hr1, hrEq⟩ := rootOf_spec hl hpos
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith
  · have := HR_strictMono (sig := (l : Multiset ℕ))
      (fun e he => hpos e (by simpa using he)) (by simpa using hl) ht0.le hlt hr1
    linarith

private lemma lt_rootOf_of_HR_lt_one {l : List ℕ} (hl : l ≠ []) (hpos : ∀ e ∈ l, 1 ≤ e)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hlt : HR (l : Multiset ℕ) t < 1) :
    t < rootOf l := by
  obtain ⟨hr0, hr1, hrEq⟩ := rootOf_spec hl hpos
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt'
  · linarith
  · have := HR_strictMono (sig := (l : Multiset ℕ))
      (fun e he => hpos e (by simpa using he)) (by simpa using hl) hr0.le hlt' ht1
    linarith

private lemma checkSepsGo_strictAnti :
    ∀ ls ss, checkSepsGo ls ss = true →
    (∀ l ∈ ls, l ≠ [] ∧ ∀ e ∈ l, 1 ≤ e) →
    ls.Pairwise (fun l₁ l₂ => rootOf l₂ < rootOf l₁) := by
  intro ls
  induction ls with
  | nil => intro _ _ _; exact List.Pairwise.nil
  | cons l₁ rest ih =>
      cases rest with
      | nil => intro _ _ _; exact List.pairwise_singleton _ _
      | cons l₂ tail =>
          intro ss hck hall
          cases ss with
          | nil => simp [checkSepsGo] at hck
          | cons pq ss' =>
              obtain ⟨p, q⟩ := pq
              simp only [checkSepsGo, Bool.and_eq_true, decide_eq_true_eq] at hck
              obtain ⟨⟨hp, hpq, hlt, hgt⟩, hrest⟩ := hck
              have h1 := hall l₁ List.mem_cons_self
              have h2 := hall l₂ (List.mem_cons_of_mem _ List.mem_cons_self)
              have ht0 : (0 : ℝ) < (p : ℝ) / (q : ℝ) :=
                div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr (by omega))
              have ht1 : (p : ℝ) / (q : ℝ) < 1 :=
                (div_lt_one (Nat.cast_pos.mpr (by omega : 0 < q))).mpr (by exact_mod_cast hpq)
              have hsep1 : (p : ℝ) / (q : ℝ) < rootOf l₁ :=
                lt_rootOf_of_HR_lt_one h1.1 h1.2 ht0 ht1 (HR_lt_one_of_hrNum_lt h1.1 h1.2 hp hpq hlt)
              have hsep2 : rootOf l₂ < (p : ℝ) / (q : ℝ) :=
                rootOf_lt_of_HR_gt_one h2.1 h2.2 ht0 ht1 (HR_gt_one_of_hrDen_lt h2.1 h2.2 hp hpq hgt)
              have hlt12 : rootOf l₂ < rootOf l₁ := lt_trans hsep2 hsep1
              have hpw := ih ss' hrest (fun l hl => hall l (List.mem_cons_of_mem _ hl))
              refine List.Pairwise.cons ?_ hpw
              intro l hl
              rcases List.mem_cons.mp hl with rfl | htail
              · exact hlt12
              · have h2l : rootOf l < rootOf l₂ := (List.pairwise_cons.mp hpw).1 l htail
                exact lt_trans h2l hlt12

private lemma inside30_rootOf_gt_threshold {l : List ℕ} (hl : l ∈ inside30) :
    (5 : ℝ) / 23 < rootOf l := by
  have h52 : (5 : ℝ) / 23 < rootOf [5, 2] := by
    have hck := (Bool.and_eq_true_iff.mp checkBoundary_ok).1
    have hlt : hrNum [5, 2] 5 23 < hrDen [5, 2] 5 23 := of_decide_eq_true hck
    have hp : ([5, 2] : List ℕ) ≠ [] ∧ ∀ e ∈ ([5, 2] : List ℕ), 1 ≤ e := by decide
    exact lt_rootOf_of_HR_lt_one hp.1 hp.2 (by norm_num) (by norm_num)
      (HR_lt_one_of_hrNum_lt hp.1 hp.2 (by decide) (by decide) hlt)
  by_cases heq : l = [5, 2]
  · subst heq; exact h52
  · have hpw := checkSepsGo_strictAnti inside30 seps29 checkSeps_ok inside30_nonempty_pos
    -- [5, 2] is the last element of inside30, so any other element l ∈ inside30 precedes [5, 2]!
    have hgt : rootOf [5, 2] < rootOf l := by
      -- Prove via pairwise: in inside30 = init ++ [[5, 2]], every element of init precedes [5, 2]!
      have hidx : ∀ (xs : List (List ℕ)), xs.Pairwise (fun a b => rootOf b < rootOf a) →
          xs.getLast? = some [5, 2] → ∀ x ∈ xs, x ≠ [5, 2] → rootOf [5, 2] < rootOf x := by
        intro xs
        induction xs with
        | nil => intro _ hlast; simp at hlast
        | cons x xs ih =>
            intro hpx hlast y hy hne
            rcases List.mem_cons.mp hy with rfl | hmem
            · cases xs with
              | nil => simp at hlast; exact absurd hlast hne
              | cons x2 xs' =>
                  have hlast' : (x2 :: xs').getLast? = some [5, 2] := by simpa using hlast
                  have h52_mem : [5, 2] ∈ x2 :: xs' := List.mem_of_getLast? hlast'
                  exact (List.pairwise_cons.mp hpx).1 [5, 2] h52_mem
            · cases xs with
              | nil => simp at hmem
              | cons x2 xs' =>
                  exact ih (List.pairwise_cons.mp hpx).2 (by simpa using hlast) y hmem hne
      exact hidx inside30 hpw (by decide) l hl heq
    exact lt_trans h52 hgt

private lemma inside30_inj {l₁ l₂ : List ℕ} (h₁ : l₁ ∈ inside30) (h₂ : l₂ ∈ inside30)
    (heq : rootOf l₁ = rootOf l₂) : l₁ = l₂ := by
  have hpw := checkSepsGo_strictAnti inside30 seps29 checkSeps_ok inside30_nonempty_pos
  have hnd : inside30.Nodup := by decide
  have haux : ∀ (xs : List (List ℕ)), xs.Pairwise (fun a b => rootOf b < rootOf a) →
      ∀ a ∈ xs, ∀ b ∈ xs, rootOf a = rootOf b → a = b := by
    intro xs
    induction xs with
    | nil => intro _ a ha; simp at ha
    | cons x xs ih =>
        intro hpx a ha b hb hab
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · have := (List.pairwise_cons.mp hpx).1 b hb'; linarith
        · have := (List.pairwise_cons.mp hpx).1 a ha'; linarith
        · exact ih (List.pairwise_cons.mp hpx).2 a ha' b hb' hab
  exact haux inside30 hpw l₁ h₁ l₂ h₂ heq

private lemma boundary9_rootOf_lt_threshold {c : List ℕ} (hc : c ∈ boundary9) :
    rootOf c < (5 : ℝ) / 23 := by
  have hall := (Bool.and_eq_true_iff.mp checkBoundary_ok).2
  have hgt : hrDen c 5 23 < hrNum c 5 23 := of_decide_eq_true (List.all_eq_true.mp hall c hc)
  have hp := boundary9_nonempty_pos c hc
  exact rootOf_lt_of_HR_gt_one hp.1 hp.2 (by norm_num) (by norm_num)
    (HR_gt_one_of_hrDen_lt hp.1 hp.2 (by decide) (by decide) hgt)

private lemma dom_boundary9_rootOf_lt_threshold {l : List ℕ} (hpos : ∀ e ∈ l, 1 ≤ e)
    {c : List ℕ} (hc : c ∈ boundary9) (hdom : SigDom c l) :
    l ≠ [] ∧ rootOf l < (5 : ℝ) / 23 := by
  have hcp := boundary9_nonempty_pos c hc
  have hl_ne : l ≠ [] := by
    intro h0; subst h0; cases c with | nil => exact hcp.1 rfl | cons _ _ => exact absurd hdom.1 (by simp)
  have hhall := (Bool.and_eq_true_iff.mp checkBoundary_ok).2
  have hgt : hrDen c 5 23 < hrNum c 5 23 := of_decide_eq_true (List.all_eq_true.mp hhall c hc)
  have hHRc : 1 < HR (c : Multiset ℕ) ((5 : ℝ) / 23) :=
    HR_gt_one_of_hrDen_lt hcp.1 hcp.2 (by decide) (by decide) hgt
  have hle := HR_le_of_dom hdom hcp.1 hcp.2 hpos (by norm_num : (0 : ℝ) < 5 / 23) (by norm_num : (5 : ℝ) / 23 < 1)
  exact ⟨hl_ne, rootOf_lt_of_HR_gt_one hl_ne hpos (by norm_num) (by norm_num) (lt_of_lt_of_le hHRc hle)⟩

/-! ### Part 6: Universal dichotomy and minimum-integer bound `m > 300` for boundary9 -/

private lemma sorted_dichotomy (l : List ℕ) (hl : l ≠ [])
    (hsort : l.Pairwise (· ≥ ·)) (hpos : ∀ e ∈ l, 1 ≤ e) :
    l ∈ inside30 ∨ ∃ c ∈ boundary9, SigDom c l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t1 =>
      have ha : 1 ≤ a := hpos a (by simp)
      cases t1 with
      | nil =>
          by_cases h12 : a ≤ 12
          · left; interval_cases a <;> decide
          · right; refine ⟨[13], by decide, by simp, fun i hi => ?_⟩
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; simp; omega
      | cons b t2 =>
          have hb : 1 ≤ b := hpos b (by simp)
          have hab : a ≥ b := (List.pairwise_cons.mp hsort).1 b (by simp)
          cases t2 with
          | nil =>
              by_cases hb1 : b = 1
              · subst hb1
                by_cases ha7 : a ≤ 7
                · left; interval_cases a <;> decide
                · right; refine ⟨[8, 1], by decide, by simp, fun i hi => ?_⟩
                  have hi2 : i < 2 := by simpa using hi
                  interval_cases i <;> simp <;> omega
              · by_cases hb2 : b = 2
                · subst hb2
                  by_cases ha5 : a ≤ 5
                  · left; interval_cases a <;> decide
                  · right; refine ⟨[6, 2], by decide, by simp, fun i hi => ?_⟩
                    have hi2 : i < 2 := by simpa using hi
                    interval_cases i <;> simp <;> omega
                · by_cases ha3 : a = 3 ∧ b = 3
                  · left; obtain ⟨rfl, rfl⟩ := ha3; decide
                  · right; refine ⟨[4, 3], by decide, by simp, fun i hi => ?_⟩
                    have hi2 : i < 2 := by simpa using hi
                    interval_cases i <;> simp <;> omega
          | cons c t3 =>
              have hc : 1 ≤ c := hpos c (by simp)
              have hbc : b ≥ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)
              cases t3 with
              | nil =>
                  by_cases hc2 : 2 ≤ c
                  · right; refine ⟨[2, 2, 2], by decide, by simp, fun i hi => ?_⟩
                    have hi3 : i < 3 := by simpa using hi
                    interval_cases i <;> simp <;> omega
                  · have hc1 : c = 1 := by omega
                    subst hc1
                    by_cases hb2 : 2 ≤ b
                    · by_cases ha3 : 3 ≤ a
                      · right; refine ⟨[3, 2, 1], by decide, by simp, fun i hi => ?_⟩
                        have hi3 : i < 3 := by simpa using hi
                        interval_cases i <;> simp <;> omega
                      · left
                        have ha2 : a = 2 := by omega
                        have hb2' : b = 2 := by omega
                        subst ha2; subst hb2'; decide
                    · have hb1 : b = 1 := by omega
                      subst hb1
                      by_cases ha4 : a ≤ 4
                      · left; interval_cases a <;> decide
                      · right; refine ⟨[5, 1, 1], by decide, by simp, fun i hi => ?_⟩
                        have hi3 : i < 3 := by simpa using hi
                        interval_cases i <;> simp <;> omega
              | cons d t4 =>
                  have hd : 1 ≤ d := hpos d (by simp)
                  have hcd : c ≥ d := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2).1 d (by simp)
                  cases t4 with
                  | nil =>
                      by_cases ha2 : 2 ≤ a
                      · right; refine ⟨[2, 1, 1, 1], by decide, by simp, fun i hi => ?_⟩
                        have hi4 : i < 4 := by simpa using hi
                        interval_cases i <;> simp <;> omega
                      · left
                        have ha1 : a = 1 := by omega
                        have hb1 : b = 1 := by omega
                        have hc1 : c = 1 := by omega
                        have hd1 : d = 1 := by omega
                        subst ha1; subst hb1; subst hc1; subst hd1; decide
                  | cons e t5 =>
                      have he : 1 ≤ e := hpos e (by simp)
                      right; refine ⟨[1, 1, 1, 1, 1], by decide, by simp, fun i hi => ?_⟩
                      have hi5 : i < 5 := by simpa using hi
                      interval_cases i <;> simp <;> omega

private lemma exists_distinct_primes_of_dom :
    ∀ (c l : List ℕ) (s : Finset ℕ) (f : ℕ → ℕ),
    (l : Multiset ℕ) = s.val.map f → SigDom c l →
    ∃ ps : List ℕ, ps.Nodup ∧ (∀ q ∈ ps, q ∈ s) ∧ ps.length = c.length ∧
      ∀ i, i < c.length → c.getD i 0 ≤ f (ps.getD i 0) := by
  intro c
  induction c with
  | nil =>
      intro l s f _ _
      exact ⟨[], List.nodup_nil, by simp, rfl, fun i hi => by simp at hi⟩
  | cons c₀ cs ih =>
      intro l s f hmap hdom
      cases l with
      | nil => exact absurd hdom.1 (by simp)
      | cons a l' =>
          have hmap_cons : a ::ₘ (l' : Multiset ℕ) = s.val.map f := hmap
          have ha_mem : a ∈ s.val.map f := by
            rw [← hmap_cons]; exact Multiset.mem_cons_self a _
          rcases Multiset.mem_map.mp ha_mem with ⟨q, hqs, hfq⟩
          have hqs' : q ∈ s := hqs
          have hs_eq : s.val = q ::ₘ (s.erase q).val := by
            rw [Finset.erase_val, Multiset.cons_erase hqs]
          have hmap' : (l' : Multiset ℕ) = (s.erase q).val.map f := by
            have h1 : f q ::ₘ (l' : Multiset ℕ) = f q ::ₘ (s.erase q).val.map f := by
              rw [← Multiset.map_cons, ← hs_eq, hfq]; exact hmap_cons
            exact (Multiset.cons_inj_right (f q)).mp h1
          have hdom' : SigDom cs l' :=
            ⟨by simpa using hdom.1, fun i hi => by simpa using hdom.2 (i + 1) (by simp; omega)⟩
          obtain ⟨ps', hnd', hmem', hlen', hle'⟩ := ih l' (s.erase q) f hmap' hdom'
          have hq_not : q ∉ ps' := fun h => (Finset.mem_erase.mp (hmem' q h)).1 rfl
          refine ⟨q :: ps', List.nodup_cons.mpr ⟨hq_not, hnd'⟩, ?_, by simp [hlen'], ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hqs'
            · exact Finset.mem_of_mem_erase (hmem' x hx')
          · intro i hi
            cases i with
            | zero =>
                have hc0 : c₀ ≤ a := by simpa using hdom.2 0 (by simp)
                simpa [hfq] using hc0
            | succ i' =>
                simpa using hle' i' (by simp at hi; omega)

private lemma prime_pow_prod_le_of_distinct {m : ℕ} (hm : 0 < m) :
    ∀ (ps cs : List ℕ), ps.Nodup → (∀ q ∈ ps, q ∈ m.primeFactors) →
    ps.length = cs.length → (∀ i, i < cs.length → cs.getD i 0 ≤ m.factorization (ps.getD i 0)) →
    (List.zipWith (· ^ ·) ps cs).prod ∣ m := by
  intro ps
  induction ps with
  | nil => intro cs _ _ _ _; simp
  | cons q ps' ih =>
      intro cs hnd hmem hlen hle
      cases cs with
      | nil => simp at hlen
      | cons e cs' =>
          obtain ⟨hq_not, hnd'⟩ := List.nodup_cons.mp hnd
          have hq_mem : q ∈ m.primeFactors := hmem q List.mem_cons_self
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
          have he_le : e ≤ m.factorization q := by simpa using hle 0 (by simp)
          have hq_dvd : q ^ e ∣ m := (hqp.pow_dvd_iff_le_factorization hm.ne').mpr he_le
          have hrest_dvd : (List.zipWith (· ^ ·) ps' cs').prod ∣ m :=
            ih cs' hnd' (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) (by simpa using hlen)
              (fun i hi => by simpa using hle (i + 1) (by simp; omega))
          have hcop : Nat.Coprime (q ^ e) (List.zipWith (· ^ ·) ps' cs').prod := by
            apply Nat.Coprime.pow_left
            have haux : ∀ (xs ys : List ℕ), (∀ x ∈ xs, x.Prime ∧ x ≠ q) →
                Nat.Coprime q (List.zipWith (· ^ ·) xs ys).prod := by
              intro xs
              induction xs with
              | nil => intro ys _; simp
              | cons x xs' ihx =>
                  intro ys hxs
                  cases ys with
                  | nil => simp
                  | cons y ys' =>
                      simp only [List.zipWith_cons_cons, List.prod_cons]
                      have ⟨hxp, hxne⟩ := hxs x List.mem_cons_self
                      have hcqx : Nat.Coprime q x := (Nat.coprime_primes hqp hxp).mpr hxne.symm
                      exact (hcqx.pow_right y).mul_right (ihx ys' (fun z hz => hxs z (List.mem_cons_of_mem _ hz)))
            exact haux ps' cs' (fun x hx => ⟨Nat.prime_of_mem_primeFactors (hmem x (List.mem_cons_of_mem _ hx)),
              fun h => hq_not (h ▸ hx)⟩)
          simp only [List.zipWith_cons_cons, List.prod_cons]
          exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd hrest_dvd

private lemma prime_prod_ge_two {p : ℕ} (hp : p.Prime) : 2 ≤ p := hp.two_le

private lemma distinct_primes_prod2 {p₁ p₂ : ℕ} (h₁ : p₁.Prime) (h₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    6 ≤ p₁ * p₂ := by
  have a := h₁.two_le; have b := h₂.two_le
  by_cases h12 : p₁ = 2
  · subst h12; have : 3 ≤ p₂ := by omega
    nlinarith
  · have : 3 ≤ p₁ := by omega
    nlinarith

private lemma distinct_primes_prod3 {p₁ p₂ p₃ : ℕ} (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    30 ≤ p₁ * p₂ * p₃ := by
  have h4 : ∀ p : ℕ, p.Prime → p ≠ 4 := fun p hp h => by subst h; exact (by decide : ¬ Nat.Prime 4) hp
  have a := h₁.two_le; have b := h₂.two_le; have c := h₃.two_le
  have a4 := h4 p₁ h₁; have b4 := h4 p₂ h₂; have c4 := h4 p₃ h₃
  by_cases ha : p₁ ≤ 5 <;> by_cases hb : p₂ ≤ 5 <;> by_cases hc : p₃ ≤ 5
  · interval_cases p₁ <;> interval_cases p₂ <;> interval_cases p₃ <;> omega
  · have h12' := distinct_primes_prod2 h₁ h₂ h12
    have h3' : 6 ≤ p₃ := by omega
    calc 30 ≤ 6 * 6 := by norm_num
      _ ≤ (p₁ * p₂) * p₃ := Nat.mul_le_mul h12' h3'
  · have h13' := distinct_primes_prod2 h₁ h₃ h13
    have h2' : 6 ≤ p₂ := by omega
    calc 30 ≤ 6 * 6 := by norm_num
      _ ≤ (p₁ * p₃) * p₂ := Nat.mul_le_mul h13' h2'
      _ = p₁ * p₂ * p₃ := by ring
  · have h2' : 6 ≤ p₂ := by omega
    have h3' : 6 ≤ p₃ := by omega
    calc 30 ≤ 2 * (6 * 6) := by norm_num
      _ ≤ p₁ * (p₂ * p₃) := Nat.mul_le_mul a (Nat.mul_le_mul h2' h3')
      _ = p₁ * p₂ * p₃ := by ring
  · have h23' := distinct_primes_prod2 h₂ h₃ h23
    have h1' : 6 ≤ p₁ := by omega
    calc 30 ≤ 6 * 6 := by norm_num
      _ ≤ p₁ * (p₂ * p₃) := Nat.mul_le_mul h1' h23'
      _ = p₁ * p₂ * p₃ := by ring
  · have h1' : 6 ≤ p₁ := by omega
    have h3' : 6 ≤ p₃ := by omega
    calc 30 ≤ 2 * (6 * 6) := by norm_num
      _ ≤ p₂ * (p₁ * p₃) := Nat.mul_le_mul b (Nat.mul_le_mul h1' h3')
      _ = p₁ * p₂ * p₃ := by ring
  · have h1' : 6 ≤ p₁ := by omega
    have h2' : 6 ≤ p₂ := by omega
    calc 30 ≤ (6 * 6) * 2 := by norm_num
      _ ≤ (p₁ * p₂) * p₃ := Nat.mul_le_mul (Nat.mul_le_mul h1' h2') c
  · have h1' : 6 ≤ p₁ := by omega
    have h2' : 6 ≤ p₂ := by omega
    have h3' : 6 ≤ p₃ := by omega
    calc 30 ≤ (6 * 6) * 6 := by norm_num
      _ ≤ (p₁ * p₂) * p₃ := Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'

private lemma distinct_primes_prod4 {p₁ p₂ p₃ p₄ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime)
    (hnd : [p₁, p₂, p₃, p₄].Nodup) :
    210 ≤ p₁ * p₂ * p₃ * p₄ := by
  have hge7 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 → 7 ≤ p := by
    intro p hp h2 h3 h5
    have h4 : p ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hp
    have h6 : p ≠ 6 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 6) hp
    have := hp.two_le; omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd
  by_cases h1 : p₁ ∈ ({2, 3, 5} : Finset ℕ)
  · by_cases h2 : p₂ ∈ ({2, 3, 5} : Finset ℕ)
    · by_cases h3 : p₃ ∈ ({2, 3, 5} : Finset ℕ)
      · have h4 : 7 ≤ p₄ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
          exact hge7 p₄ h₄ (by omega) (by omega) (by omega)
        have h30 := distinct_primes_prod3 h₁ h₂ h₃ h12 h13 h23
        nlinarith
      · have h3' : 7 ≤ p₃ := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
          exact hge7 p₃ h₃ h3.1 h3.2.1 h3.2.2
        have h30 := distinct_primes_prod3 h₁ h₂ h₄ h12 h14 h24
        calc 210 = 30 * 7 := by norm_num
          _ ≤ (p₁ * p₂ * p₄) * p₃ := Nat.mul_le_mul h30 h3'
          _ = p₁ * p₂ * p₃ * p₄ := by ring
    · have h2' : 7 ≤ p₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
        exact hge7 p₂ h₂ h2.1 h2.2.1 h2.2.2
      have h30 := distinct_primes_prod3 h₁ h₃ h₄ h13 h14 h34
      calc 210 = 30 * 7 := by norm_num
        _ ≤ (p₁ * p₃ * p₄) * p₂ := Nat.mul_le_mul h30 h2'
        _ = p₁ * p₂ * p₃ * p₄ := by ring
  · have h1' : 7 ≤ p₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
      exact hge7 p₁ h₁ h1.1 h1.2.1 h1.2.2
    have h30 := distinct_primes_prod3 h₂ h₃ h₄ h23 h24 h34
    calc 210 = 7 * 30 := by norm_num
      _ ≤ p₁ * (p₂ * p₃ * p₄) := Nat.mul_le_mul h1' h30
      _ = p₁ * p₂ * p₃ * p₄ := by ring

private lemma distinct_primes_prod5 {p₁ p₂ p₃ p₄ p₅ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime) (h₅ : p₅.Prime)
    (hnd : [p₁, p₂, p₃, p₄, p₅].Nodup) :
    2310 ≤ p₁ * p₂ * p₃ * p₄ * p₅ := by
  have hge11 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 7 → 11 ≤ p := by
    intro p hp h2 h3 h5 h7
    have hcomp : ∀ k ∈ ([4, 6, 8, 9, 10] : List ℕ), ¬ k.Prime := by decide
    have h2p := hp.two_le
    have h4 : p ≠ 4 := fun h => hcomp 4 (by decide) (h ▸ hp)
    have h6 : p ≠ 6 := fun h => hcomp 6 (by decide) (h ▸ hp)
    have h8 : p ≠ 8 := fun h => hcomp 8 (by decide) (h ▸ hp)
    have h9 : p ≠ 9 := fun h => hcomp 9 (by decide) (h ▸ hp)
    have h10 : p ≠ 10 := fun h => hcomp 10 (by decide) (h ▸ hp)
    omega
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ := hnd'
  have mk4 : ∀ a b c d : ℕ, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → [a, b, c, d].Nodup := by
    intro a b c d hab hac had hbc hbd hcd; simp [hab, hac, had, hbc, hbd, hcd]
  by_cases h1 : p₁ ∈ ({2, 3, 5, 7} : Finset ℕ)
  · by_cases h2 : p₂ ∈ ({2, 3, 5, 7} : Finset ℕ)
    · by_cases h3 : p₃ ∈ ({2, 3, 5, 7} : Finset ℕ)
      · by_cases h4 : p₄ ∈ ({2, 3, 5, 7} : Finset ℕ)
        · have h5 : 11 ≤ p₅ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
            exact hge11 p₅ h₅ (by omega) (by omega) (by omega) (by omega)
          have h210 := distinct_primes_prod4 h₁ h₂ h₃ h₄ (mk4 _ _ _ _ h12 h13 h14 h23 h24 h34)
          nlinarith
        · have h4' : 11 ≤ p₄ := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h4
            exact hge11 p₄ h₄ h4.1 h4.2.1 h4.2.2.1 h4.2.2.2
          have h210 := distinct_primes_prod4 h₁ h₂ h₃ h₅ (mk4 _ _ _ _ h12 h13 h15 h23 h25 h35)
          calc 2310 = 210 * 11 := by norm_num
            _ ≤ (p₁ * p₂ * p₃ * p₅) * p₄ := Nat.mul_le_mul h210 h4'
            _ = p₁ * p₂ * p₃ * p₄ * p₅ := by ring
      · have h3' : 11 ≤ p₃ := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
          exact hge11 p₃ h₃ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2
        have h210 := distinct_primes_prod4 h₁ h₂ h₄ h₅ (mk4 _ _ _ _ h12 h14 h15 h24 h25 h45)
        calc 2310 = 210 * 11 := by norm_num
          _ ≤ (p₁ * p₂ * p₄ * p₅) * p₃ := Nat.mul_le_mul h210 h3'
          _ = p₁ * p₂ * p₃ * p₄ * p₅ := by ring
    · have h2' : 11 ≤ p₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
        exact hge11 p₂ h₂ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
      have h210 := distinct_primes_prod4 h₁ h₃ h₄ h₅ (mk4 _ _ _ _ h13 h14 h15 h34 h35 h45)
      calc 2310 = 210 * 11 := by norm_num
        _ ≤ (p₁ * p₃ * p₄ * p₅) * p₂ := Nat.mul_le_mul h210 h2'
        _ = p₁ * p₂ * p₃ * p₄ * p₅ := by ring
  · have h1' : 11 ≤ p₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
      exact hge11 p₁ h₁ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
    have h210 := distinct_primes_prod4 h₂ h₃ h₄ h₅ (mk4 _ _ _ _ h23 h24 h25 h34 h35 h45)
    calc 2310 = 11 * 210 := by norm_num
      _ ≤ p₁ * (p₂ * p₃ * p₄ * p₅) := Nat.mul_le_mul h1' h210
      _ = p₁ * p₂ * p₃ * p₄ * p₅ := by ring

private lemma gt_300_of_dom_boundary9 {m : ℕ} (hm : 0 < m)
    {c : List ℕ} (hc : c ∈ boundary9) (hdom : SigDom c ((signature m).sort (· ≥ ·))) :
    300 < m := by
  have hmap : (((signature m).sort (· ≥ ·) : List ℕ) : Multiset ℕ) = m.primeFactors.val.map m.factorization := by
    rw [Multiset.sort_eq]; rfl
  obtain ⟨ps, hnd, hmem, hlen, hle⟩ := exists_distinct_primes_of_dom c _ m.primeFactors m.factorization hmap hdom
  have hdvd := prime_pow_prod_le_of_distinct hm ps c hnd hmem hlen hle
  have hprod_le : (List.zipWith (· ^ ·) ps c).prod ≤ m := Nat.le_of_dvd hm hdvd
  have hpr : ∀ q ∈ ps, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (hmem q hq)
  simp only [boundary9, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- [1, 1, 1, 1, 1]
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    have h := distinct_primes_prod5 (hpr p1 (by simp)) (hpr p2 (by simp)) (hpr p3 (by simp))
      (hpr p4 (by simp)) (hpr p5 (by simp)) hnd
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
      pow_one, mul_one] at hprod_le
    linarith
  · -- [2, 1, 1, 1]
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩ <;> simp at hlen
    have h4 := distinct_primes_prod4 (hpr p1 (by simp)) (hpr p2 (by simp)) (hpr p3 (by simp))
      (hpr p4 (by simp)) hnd
    have h1 := (hpr p1 (by simp)).two_le
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
      pow_one, mul_one] at hprod_le
    have hfact : p1 ^ 2 * (p2 * (p3 * p4)) = p1 * (p1 * p2 * p3 * p4) := by ring
    nlinarith
  · -- [2, 2, 2]
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩ <;> simp at hlen
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true] at hnd
    have h3 := distinct_primes_prod3 (hpr p1 (by simp)) (hpr p2 (by simp)) (hpr p3 (by simp))
      hnd.1.1 hnd.1.2 hnd.2
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
      mul_one] at hprod_le
    have hfact : p1 ^ 2 * (p2 ^ 2 * p3 ^ 2) = (p1 * p2 * p3) ^ 2 := by ring
    nlinarith
  · -- [3, 2, 1]
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩ <;> simp at hlen
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true] at hnd
    have h1 := (hpr p1 (by simp)).two_le
    have h2 := distinct_primes_prod2 (hpr p1 (by simp)) (hpr p2 (by simp)) hnd.1.1
    have h3 := distinct_primes_prod3 (hpr p1 (by simp)) (hpr p2 (by simp)) (hpr p3 (by simp))
      hnd.1.1 hnd.1.2 hnd.2
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
      pow_one, mul_one] at hprod_le
    have hfact : p1 ^ 3 * (p2 ^ 2 * p3) = p1 * (p1 * p2) * (p1 * p2 * p3) := by ring
    have h12 : 12 ≤ p1 * (p1 * p2) := Nat.mul_le_mul h1 h2
    have h360 : 360 ≤ p1 * (p1 * p2) * (p1 * p2 * p3) := Nat.mul_le_mul h12 h3
    omega
  · -- [4, 3]
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true] at hnd
    have h1 := (hpr p1 (by simp)).two_le
    have h2 := distinct_primes_prod2 (hpr p1 (by simp)) (hpr p2 (by simp)) hnd
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
      mul_one] at hprod_le
    have hfact : p1 ^ 4 * p2 ^ 3 = p1 * (p1 * p2) ^ 3 := by ring
    have hp3 : 6 ^ 3 ≤ (p1 * p2) ^ 3 := Nat.pow_le_pow_left h2 3
    have h432 : 2 * 6 ^ 3 ≤ p1 * (p1 * p2) ^ 3 := Nat.mul_le_mul h1 hp3
    omega
  · -- [5, 1, 1]
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩ <;> simp at hlen
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true] at hnd
    have h1 := (hpr p1 (by simp)).two_le
    have h3 := distinct_primes_prod3 (hpr p1 (by simp)) (hpr p2 (by simp)) (hpr p3 (by simp))
      hnd.1.1 hnd.1.2 hnd.2
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
      pow_one, mul_one] at hprod_le
    have hfact : p1 ^ 5 * (p2 * p3) = p1 ^ 4 * (p1 * p2 * p3) := by ring
    have hp4 : 2 ^ 4 ≤ p1 ^ 4 := Nat.pow_le_pow_left h1 4
    have h480 : 2 ^ 4 * 30 ≤ p1 ^ 4 * (p1 * p2 * p3) := Nat.mul_le_mul hp4 h3
    omega
  · -- [6, 2]
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true] at hnd
    have h1 := (hpr p1 (by simp)).two_le
    have h2 := distinct_primes_prod2 (hpr p1 (by simp)) (hpr p2 (by simp)) hnd
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
      mul_one] at hprod_le
    have hfact : p1 ^ 6 * p2 ^ 2 = p1 ^ 4 * (p1 * p2) ^ 2 := by ring
    have hp4 : 2 ^ 4 ≤ p1 ^ 4 := Nat.pow_le_pow_left h1 4
    have hp2 : 6 ^ 2 ≤ (p1 * p2) ^ 2 := Nat.pow_le_pow_left h2 2
    have h576 : 2 ^ 4 * 6 ^ 2 ≤ p1 ^ 4 * (p1 * p2) ^ 2 := Nat.mul_le_mul hp4 hp2
    omega
  · -- [8, 1]
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true] at hnd
    have h1 := (hpr p1 (by simp)).two_le
    have h2 := distinct_primes_prod2 (hpr p1 (by simp)) (hpr p2 (by simp)) hnd
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
      pow_one, mul_one] at hprod_le
    have hfact : p1 ^ 8 * p2 = p1 ^ 7 * (p1 * p2) := by ring
    have hp7 : 2 ^ 7 ≤ p1 ^ 7 := Nat.pow_le_pow_left h1 7
    have h768 : 2 ^ 7 * 6 ≤ p1 ^ 7 * (p1 * p2) := Nat.mul_le_mul hp7 h2
    omega
  · -- [13]
    rcases ps with _ | ⟨p1, _ | _⟩ <;> simp at hlen
    have h1 := (hpr p1 (by simp)).two_le
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
      mul_one] at hprod_le
    have hp13 : 2 ^ 13 ≤ p1 ^ 13 := Nat.pow_le_pow_left h1 13
    omega

/-! ### Part 7: Main theorem -/

private lemma b_gt_one_of_ge_two {N : ℕ} (hN : 2 ≤ N) : 1 < OMA.S_oeis_a275345.b N := by
  have hsig_ne : signature N ≠ 0 := by
    intro h0; have := (signature_eq_zero_iff (by omega)).mp h0; omega
  obtain ⟨u, ⟨hu0, hu1, hHR⟩, _⟩ := exists_unique_HR_root (fun _ => signature_pos) hsig_ne
  rw [b_eq_inv_of_HR_eq_one hN hu0 hu1 hHR]
  exact (one_lt_inv₀ hu0).mpr hu1

private lemma b_eq_inv_rootOf {N : ℕ} (hN : 2 ≤ N) :
    OMA.S_oeis_a275345.b N = (rootOf ((signature N).sort (· ≥ ·)))⁻¹ := by
  set l := (signature N).sort (· ≥ ·)
  have hcoe : (l : Multiset ℕ) = signature N := Multiset.sort_eq _ _
  have hne : l ≠ [] := by
    intro h0
    have hsig0 : signature N = 0 := by rw [← hcoe, h0]; rfl
    have := (signature_eq_zero_iff (by omega)).mp hsig0
    omega
  have hpos : ∀ e ∈ l, 1 ≤ e := fun e he => signature_pos (by rw [← hcoe]; exact Multiset.mem_coe.mpr he)
  obtain ⟨hr0, hr1, hrEq⟩ := rootOf_spec hne hpos
  rw [hcoe] at hrEq
  exact b_eq_inv_of_HR_eq_one hN hr0 hr1 hrEq

private lemma signature_eq_of_b_eq_le_300 {m n : ℕ} (hm300 : m ≤ 300) (hm : 0 < m) (hn : 0 < n)
    (hb : OMA.S_oeis_a275345.b m = OMA.S_oeis_a275345.b n) :
    signature m = signature n := by
  by_cases hm1 : m = 1
  · subst hm1
    by_cases hn1 : n = 1
    · subst hn1; rfl
    · have := b_gt_one_of_ge_two (by omega : 2 ≤ n)
      rw [b_one] at hb; linarith
  · have hm2 : 2 ≤ m := by omega
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      have := b_gt_one_of_ge_two hm2
      rw [b_one] at hb; linarith
    set lm := (signature m).sort (· ≥ ·)
    set ln := (signature n).sort (· ≥ ·)
    have hcoem : (lm : Multiset ℕ) = signature m := Multiset.sort_eq _ _
    have hcoen : (ln : Multiset ℕ) = signature n := Multiset.sort_eq _ _
    have hnem : lm ≠ [] := by
      intro h0; have := (signature_eq_zero_iff hm).mp (by rw [← hcoem, h0]; rfl); omega
    have hnen : ln ≠ [] := by
      intro h0; have := (signature_eq_zero_iff hn).mp (by rw [← hcoen, h0]; rfl); omega
    have hposm : ∀ e ∈ lm, 1 ≤ e := fun e he => signature_pos (by rw [← hcoem]; exact Multiset.mem_coe.mpr he)
    have hposn : ∀ e ∈ ln, 1 ≤ e := fun e he => signature_pos (by rw [← hcoen]; exact Multiset.mem_coe.mpr he)
    have hsortm : lm.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    have hsortn : ln.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    have hlm_in : lm ∈ inside30 := by
      rcases sorted_dichotomy lm hnem hsortm hposm with hin | ⟨c, hc, hdom⟩
      · exact hin
      · exfalso; have := gt_300_of_dom_boundary9 hm hc hdom; omega
    have hroot_eq : rootOf lm = rootOf ln := by
      rw [b_eq_inv_rootOf hm2, b_eq_inv_rootOf hn2] at hb
      exact inv_injective hb
    have hrm_gt : (5 : ℝ) / 23 < rootOf lm := inside30_rootOf_gt_threshold hlm_in
    have hln_in : ln ∈ inside30 := by
      rcases sorted_dichotomy ln hnen hsortn hposn with hin | ⟨c, hc, hdom⟩
      · exact hin
      · exfalso
        have hrn_lt := (dom_boundary9_rootOf_lt_threshold hposn hc hdom).2
        linarith
    have hlist_eq : lm = ln := inside30_inj hlm_in hln_in hroot_eq
    rw [← hcoem, ← hcoen, hlist_eq]

theorem solve_H1 : OMA.R_oeis_a275345_R2_H1_R1.H1 := by
  intro m n hm300 hm hn hb p hp hpm hpn
  have hsig := signature_eq_of_b_eq_le_300 hm300 hm hn hb
  have hcopm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
  have hcopn : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hpn
  have hsig_mul : OMA.S_oeis_a275345.signature (p * m) = OMA.S_oeis_a275345.signature (p * n) := by
    rw [signature_mul_of_coprime hp.ne_zero hm.ne' hcopm,
      signature_mul_of_coprime hp.ne_zero hn.ne' hcopn, hsig]
  exact b_eq_of_signature_eq (Nat.mul_pos hp.pos hm) (Nat.mul_pos hp.pos hn) hsig_mul

end OeisA275345H1Proof

theorem OMA.solution : OMA.R_oeis_a275345_R2_H1_R1.H1 :=
  OeisA275345H1Proof.solve_H1
