-- Credit: @GusEllerm
import OMAReductions.R_Erdos1210_erdos_1210_R1_H2_R2

namespace Erdos1210H2Proof

open Finset ArithmeticFunction

private lemma coprime_of_squarefree_mul {a b : ℕ} (h : Squarefree (a * b)) : a.Coprime b := by
  by_contra hnc
  have hgt : 1 < Nat.gcd a b := by
    have hne : Nat.gcd a b ≠ 1 := hnc
    have hpos : 0 < Nat.gcd a b := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp at h
      · exact Nat.gcd_pos_of_pos_left b ha
    omega
  set p := (Nat.gcd a b).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ Nat.gcd a b := Nat.minFac_dvd _
  have hpa : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := dvd_trans hpd (Nat.gcd_dvd_right a b)
  have hpp : p * p ∣ a * b := mul_dvd_mul hpa hpb
  exact hp.not_isUnit (h p hpp)

private lemma squarefree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : a.Coprime b) : Squarefree (a * b) := by
  intro x hx
  rw [Nat.isUnit_iff]
  by_contra hx1
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    simp only [zero_mul, zero_dvd_iff, mul_eq_zero] at hx
    rcases hx with rfl | rfl
    · exact absurd (ha 2 (by simp)) (by decide)
    · exact absurd (hb 2 (by simp)) (by decide)
  set p := x.minFac
  have hp : p.Prime := Nat.minFac_prime hx1
  have hpx : p ∣ x := Nat.minFac_dvd x
  have hpp : p * p ∣ a * b := dvd_trans (mul_dvd_mul hpx hpx) hx
  rcases hp.dvd_mul.mp (dvd_trans (dvd_mul_left p p) hpp) with hpa | hpb
  · have hcop_pb : p.Coprime b := Nat.Coprime.coprime_dvd_left hpa hcop
    have hcop_pp_b : (p * p).Coprime b := hcop_pb.mul_left hcop_pb
    have hppa : p * p ∣ a := hcop_pp_b.dvd_of_dvd_mul_right hpp
    exact hp.not_isUnit (ha p hppa)
  · have hcop_pa : p.Coprime a := Nat.Coprime.coprime_dvd_left hpb hcop.symm
    have hcop_pp_a : (p * p).Coprime a := hcop_pa.mul_left hcop_pa
    have hppb : p * p ∣ b := hcop_pp_a.dvd_of_dvd_mul_left hpp
    exact hp.not_isUnit (hb p hppb)

private lemma moebius_sq_of_squarefree {r : ℕ} (hr : Squarefree r) :
    ((ArithmeticFunction.moebius r : ℤ) : ℚ) * ((ArithmeticFunction.moebius r : ℤ) : ℚ) = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hr]
  push_cast
  rw [← pow_two, ← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma abs_moebius_of_squarefree {r : ℕ} (hr : Squarefree r) :
    |((ArithmeticFunction.moebius r : ℤ) : ℚ)| = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hr]
  push_cast
  simp

private lemma sum_moebius_divisors (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℚ) = if n = 1 then 1 else 0 := by
  have hmz : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
      (1 : ArithmeticFunction ℤ) n := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmz
  have hsum : ∑ x ∈ n.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
    rw [Nat.sum_divisorsAntidiagonal
      (f := fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
    apply Finset.sum_congr rfl
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hnd0 : n / d ≠ 0 := by
      intro h0
      have : n = 0 := by
        have := Nat.mul_div_cancel' hdn
        rw [h0, mul_zero] at this
        exact this.symm
      omega
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hnd0]
  rw [hsum] at hmz
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hmz
  push_cast at hq
  split_ifs at hq ⊢ <;> simpa using hq

private lemma div_totient_eq_sum_inv_totient {d : ℕ} (hd : Squarefree d) :
    (d : ℚ) / (d.totient : ℚ) = ∑ e ∈ d.divisors, (1 : ℚ) / (e.totient : ℚ) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hphi_pos : (0 : ℚ) < (d.totient : ℚ) := by exact_mod_cast Nat.totient_pos.mpr hd0
  rw [div_eq_iff (ne_of_gt hphi_pos), Finset.sum_mul]
  have hterm : ∑ e ∈ d.divisors, (1 : ℚ) / (e.totient : ℚ) * (d.totient : ℚ) =
      ∑ e ∈ d.divisors, ((d / e).totient : ℚ) := by
    apply Finset.sum_congr rfl
    intro e he
    have hed : e ∣ d := Nat.dvd_of_mem_divisors he
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos hed hd0
    have hephi : (0 : ℚ) < (e.totient : ℚ) := by exact_mod_cast Nat.totient_pos.mpr he0
    have hmul : e * (d / e) = d := Nat.mul_div_cancel' hed
    have hcop : e.Coprime (d / e) := coprime_of_squarefree_mul (by rwa [hmul])
    have htot : d.totient = e.totient * (d / e).totient := by
      conv_lhs => rw [← hmul]
      exact Nat.totient_mul hcop
    rw [htot]
    push_cast
    field_simp [ne_of_gt hephi]
  rw [hterm]
  have hbij : ∑ e ∈ d.divisors, ((d / e).totient : ℚ) = ∑ f ∈ d.divisors, (f.totient : ℚ) := by
    refine Finset.sum_bij (fun e _ => d / e) ?_ ?_ ?_ ?_
    · intro e he
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hd.ne_zero⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he₁)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he₂)
      have hne : d / e₁ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h1; exact hd.ne_zero h1.symm
      rw [heq] at h1
      have : e₁ * (d / e₂) = e₂ * (d / e₂) := h1.trans h2.symm
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (heq ▸ hne)) this
    · intro f hf
      refine ⟨d / f, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hf), hd.ne_zero⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hf) hd.ne_zero
    · intro _ _; rfl
  rw [hbij]
  exact_mod_cast (Nat.sum_totient d).symm

-- Step 1: Finite geometric sum bound for prime p
private lemma geom_prime_sum_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, (1 : ℚ) / (p : ℚ) ^ a ≤ (1 : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hp0 : (0 : ℚ) < (p : ℚ) := by linarith
  rw [le_div_iff₀ hp1]
  cases N with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := rfl
    rw [hempty, Finset.sum_empty, zero_mul]
    norm_num
  | succ N =>
    have htele : ∑ a ∈ Finset.Icc 1 (N + 1), ((1 : ℚ) / (p : ℚ) ^ (a - 1) - 1 / (p : ℚ) ^ a) =
        1 - 1 / (p : ℚ) ^ (N + 1) := by
      induction N with
      | zero => simp
      | succ m ihm =>
        rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), ihm, show m + 2 - 1 = m + 1 by omega]
        ring
    have hmul : (∑ a ∈ Finset.Icc 1 (N + 1), (1 : ℚ) / (p : ℚ) ^ a) * ((p : ℚ) - 1) =
        ∑ a ∈ Finset.Icc 1 (N + 1), ((1 : ℚ) / (p : ℚ) ^ (a - 1) - 1 / (p : ℚ) ^ a) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_Icc] at ha
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha.1
      have hpow : (p : ℚ) ^ (1 + b) = (p : ℚ) * (p : ℚ) ^ b := by
        rw [add_comm, pow_succ, mul_comm]
      have hsub : 1 + b - 1 = b := by omega
      rw [hsub, hpow]
      have hpb : (p : ℚ) ^ b ≠ 0 := pow_ne_zero b (ne_of_gt hp0)
      field_simp [ne_of_gt hp0, hpb]
    rw [hmul, htele]
    have hnn : (0 : ℚ) ≤ 1 / (p : ℚ) ^ (N + 1) := by positivity
    linarith

private lemma sum_inv_primeFactors_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ N : ℕ, ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors = P), (1 : ℚ) / (m : ℚ) ≤
      ∏ p ∈ P, (1 : ℚ) / ((p : ℚ) - 1) := by
  induction P using Finset.induction_on with
  | empty =>
    intro N
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 N).filter (fun m => m.primeFactors = ∅) ⊆ {1} := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hm ⊢
      by_contra hm1
      have hp : m.minFac.Prime := Nat.minFac_prime hm1
      have hmem : m.minFac ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
      rw [hm.2] at hmem
      exact Finset.notMem_empty _ hmem
    calc ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors = ∅), (1 : ℚ) / (m : ℚ)
        ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ℚ) / (m : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p P' hpP' ih =>
    intro N
    have hp : p.Prime := hP p (Finset.mem_insert_self p P')
    have hP' : ∀ q ∈ P', q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpP']
    set S := (Finset.Icc 1 N).filter (fun m => m.primeFactors = insert p P')
    set S' := (Finset.Icc 1 N).filter (fun m => m.primeFactors = P')
    let f : ℕ × ℕ → ℕ := fun x => p ^ x.1 * x.2
    have hcov : S ⊆ (Finset.Icc 1 N ×ˢ S').image f := by
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmN⟩, hpf⟩ := hm
      set a := m.factorization p
      have hpm : p ∣ m := (Nat.mem_primeFactors.mp (by rw [hpf]; exact Finset.mem_insert_self p P')).2.1
      have ha1 : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpm
      have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
      have hpa_le : p ^ a ≤ m := Nat.le_of_dvd (by omega) hpa_dvd
      have haN : a ≤ N := by
        have hlt : a < 2 ^ a := Nat.lt_two_pow_self
        have h2p : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp.two_le a
        omega
      set m' := m / p ^ a
      have hm_eq : p ^ a * m' = m := Nat.mul_div_cancel' hpa_dvd
      have hm'1 : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | hpos
        · rw [h0, mul_zero] at hm_eq; omega
        · exact hpos
      have hm'N : m' ≤ N := le_trans (Nat.div_le_self m _) hmN
      have hpnd : ¬ p ∣ m' := by
        intro hdiv
        have : p ^ (a + 1) ∣ m := by
          rw [pow_succ, ← hm_eq]
          exact mul_dvd_mul_left (p ^ a) hdiv
        have hle := (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mp this
        omega
      have hm'pf : m'.primeFactors = P' := by
        ext q
        constructor
        · intro hq
          have hq' := Nat.mem_primeFactors.mp hq
          have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hq'.1, dvd_trans hq'.2.1 (by rw [← hm_eq]; exact dvd_mul_left _ _), by omega⟩
          rw [hpf, Finset.mem_insert] at hqm
          rcases hqm with rfl | hqP'
          · exact absurd hq'.2.1 hpnd
          · exact hqP'
        · intro hqP'
          have hq : q.Prime := hP' q hqP'
          have hqp : q ≠ p := fun heq => hpP' (heq ▸ hqP')
          have hqm : q ∣ m := (Nat.mem_primeFactors.mp (by rw [hpf]; exact Finset.mem_insert_of_mem hqP')).2.1
          rw [← hm_eq] at hqm
          have hcop : q.Coprime (p ^ a) := (hq.coprime_iff_not_dvd.mpr (fun hd =>
            hqp ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one))).pow_right a
          exact Nat.mem_primeFactors.mpr ⟨hq, hcop.dvd_of_dvd_mul_left hqm, by omega⟩
      refine Finset.mem_image.mpr ⟨(a, m'), ?_, hm_eq⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'1, hm'N⟩, hm'pf⟩⟩
    calc ∑ m ∈ S, (1 : ℚ) / (m : ℚ)
        ≤ ∑ m ∈ (Finset.Icc 1 N ×ˢ S').image f, (1 : ℚ) / (m : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ Finset.Icc 1 N ×ˢ S', (1 : ℚ) / (f x : ℚ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ a ∈ Finset.Icc 1 N, (1 : ℚ) / (p : ℚ) ^ a) *
          (∑ m' ∈ S', (1 : ℚ) / (m' : ℚ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m' _
          simp only [f, Nat.cast_mul, Nat.cast_pow]
          ring
      _ ≤ ((1 : ℚ) / ((p : ℚ) - 1)) * ∏ q ∈ P', (1 : ℚ) / ((q : ℚ) - 1) := by
          apply mul_le_mul (geom_prime_sum_le hp N) (ih hP' N)
          · exact Finset.sum_nonneg (fun _ _ => by positivity)
          · have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
            have : (0 : ℚ) < (p : ℚ) - 1 := by linarith
            positivity

private lemma totient_eq_prod_sub_one_of_squarefree : ∀ r : ℕ, Squarefree r →
    (r.totient : ℚ) = ∏ p ∈ r.primeFactors, ((p : ℚ) - 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    have hr0 : 0 < r := Nat.pos_of_ne_zero hr.ne_zero
    by_cases hr1 : r = 1
    · subst hr1; simp
    · set p := r.minFac
      have hp : p.Prime := Nat.minFac_prime hr1
      have hpr : p ∣ r := Nat.minFac_dvd r
      set m := r / p
      have hrm : p * m = r := Nat.mul_div_cancel' hpr
      have hm_lt : m < r := Nat.div_lt_self hr0 hp.one_lt
      have hm_sf : Squarefree m := hr.squarefree_of_dvd (by rw [← hrm]; exact dvd_mul_left m p)
      have hcop : p.Coprime m := coprime_of_squarefree_mul (by rwa [hrm])
      have hpm_nd : ¬ p ∣ m := fun hd => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
      have hpf : r.primeFactors = insert p m.primeFactors := by
        rw [← hrm, Nat.primeFactors_mul hp.ne_zero hm_sf.ne_zero, hp.primeFactors]
        ext q; simp
      have hp_not_m : p ∉ m.primeFactors := fun h => hpm_nd (Nat.mem_primeFactors.mp h).2.1
      rw [hpf, Finset.prod_insert hp_not_m, ← hrm, Nat.totient_mul hcop, Nat.totient_prime hp]
      push_cast
      rw [Nat.cast_sub hp.one_le, Nat.cast_one, ih m hm_lt hm_sf]

private lemma harmonic_le_G (z : ℕ) :
    ∑ m ∈ Finset.Icc 1 z, (1 : ℚ) / (m : ℚ) ≤
      ∑ r ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℚ) / (r.totient : ℚ) := by
  set D := (Finset.Icc 1 z).filter Squarefree
  let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
  have hmaps : ∀ m ∈ Finset.Icc 1 z, rad m ∈ D := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hrad_dvd : rad m ∣ m := Nat.prod_primeFactors_dvd m
    have hrad_pos : 0 < rad m := Nat.pos_of_dvd_of_pos hrad_dvd (by omega)
    have hrad_le : rad m ≤ z := le_trans (Nat.le_of_dvd (by omega) hrad_dvd) hm.2
    have hrad_sf : Squarefree (rad m) := by
      have aux : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → Squarefree (∏ p ∈ P, p) := by
        intro P
        induction P using Finset.induction_on with
        | empty => intro _; simp
        | @insert p P' hpP' ih =>
          intro hP
          rw [Finset.prod_insert hpP']
          have hp := hP p (Finset.mem_insert_self p P')
          have hP' := fun q hq => hP q (Finset.mem_insert_of_mem hq)
          have hcop : p.Coprime (∏ q ∈ P', q) := by
            refine Nat.Coprime.prod_right (fun q hq => ?_)
            have hqP := hP' q hq
            exact hp.coprime_iff_not_dvd.mpr (fun hd =>
              hpP' (((hqP.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one) ▸ hq))
          exact squarefree_mul_of_coprime hp.squarefree (ih hP') hcop
      exact aux m.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrad_pos, hrad_le⟩, hrad_sf⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro r hr
  have hr_sf : Squarefree r := (Finset.mem_filter.mp hr).2
  have hsub : (Finset.Icc 1 z).filter (fun m => rad m = r) ⊆
      (Finset.Icc 1 z).filter (fun m => m.primeFactors = r.primeFactors) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    refine ⟨hm.1, ?_⟩
    rw [← hm.2]
    have aux : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∏ p ∈ P, p).primeFactors = P := by
      intro P
      induction P using Finset.induction_on with
      | empty => intro _; simp
      | @insert p P' hpP' ih =>
        intro hP
        have hp := hP p (Finset.mem_insert_self p P')
        have hP' := fun q hq => hP q (Finset.mem_insert_of_mem hq)
        have hprod0 : ∏ q ∈ P', q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP' q hq).ne_zero)
        rw [Finset.prod_insert hpP', Nat.primeFactors_mul hp.ne_zero hprod0, hp.primeFactors, ih hP']
        ext q; simp
    exact (aux m.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)).symm
  calc ∑ m ∈ (Finset.Icc 1 z).filter (fun m => rad m = r), (1 : ℚ) / (m : ℚ)
      ≤ ∑ m ∈ (Finset.Icc 1 z).filter (fun m => m.primeFactors = r.primeFactors), (1 : ℚ) / (m : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∏ p ∈ r.primeFactors, (1 : ℚ) / ((p : ℚ) - 1) :=
        sum_inv_primeFactors_eq r.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1) z
    _ = (1 : ℚ) / (∏ p ∈ r.primeFactors, ((p : ℚ) - 1)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
    _ = (1 : ℚ) / (r.totient : ℚ) := by
        rw [totient_eq_prod_sub_one_of_squarefree r hr_sf]

private lemma harmonic_pow_two_ge (k : ℕ) :
    1 + (k : ℚ) / 2 ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ k), (1 : ℚ) / (m : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Ioc (2 ^ k) (2 ^ (k + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Ioc (2 ^ k) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hm1 hm2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 : ℚ) / 2 ≤ ∑ m ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (1 : ℚ) / (m : ℚ) := by
      have hle : ∑ _m ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ) ≤
          ∑ m ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (1 : ℚ) / (m : ℚ) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.mem_Ioc] at hm
        have hmpos : (0 : ℚ) < (m : ℚ) := by
          have : 0 < 2 ^ k := Nat.two_pow_pos k
          exact_mod_cast (by omega : 0 < m)
        exact one_div_le_one_div_of_le hmpos (by exact_mod_cast hm.2)
      refine le_trans ?_ hle
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      have hcard : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
        rw [pow_succ]; omega
      rw [hcard]
      push_cast
      rw [pow_succ]
      have hpos : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [hpos]
      rfl
    push_cast
    linarith

-- Step 2: Count multiples of M in Ioc L R (upper and lower bounds)
private lemma card_mult_Ioc_bounds (L R M : ℕ) (hM : 0 < M) :
    |((((Finset.Ioc L R).filter (M ∣ ·)).card : ℚ) - ((R - L : ℕ) : ℚ) / (M : ℚ))| ≤ 1 := by
  set F := (Finset.Ioc L R).filter (M ∣ ·)
  have hmaps : Set.MapsTo (· / M) (F : Set ℕ) (Finset.Ioc (L / M) (R / M) : Set ℕ) := by
    intro m hm
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    obtain ⟨⟨hLm, hmR⟩, hd⟩ := hm
    have hmul : M * (m / M) = m := Nat.mul_div_cancel' hd
    refine ⟨?_, Nat.div_le_div_right hmR⟩
    by_contra hle
    have : M * (m / M) ≤ M * (L / M) := Nat.mul_le_mul_left M (Nat.not_lt.mp hle)
    have hL : M * (L / M) ≤ L := Nat.mul_div_le L M
    omega
  have hinj : Set.InjOn (· / M) (F : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    simp only [F, Finset.mem_coe, Finset.mem_filter] at ha hb
    have h1 := Nat.mul_div_cancel' ha.2
    have h2 := Nat.mul_div_cancel' hb.2
    rw [heq] at h1
    omega
  have hcard_ub : F.card ≤ R / M - L / M := by
    have := Finset.card_le_card_of_injOn (· / M) hmaps hinj
    rwa [Nat.card_Ioc] at this
  have hmaps_rev : Set.MapsTo (fun q => M * q) (Finset.Ioc (L / M) (R / M) : Set ℕ) (F : Set ℕ) := by
    intro q hq
    simp only [F, Finset.mem_coe, Finset.mem_Ioc, Finset.mem_filter] at hq ⊢
    refine ⟨⟨?_, ?_⟩, dvd_mul_right M q⟩
    · have hL : L < M * (L / M) + M := by
        have := Nat.div_add_mod L M
        have := Nat.mod_lt L hM
        omega
      have hqge : L / M + 1 ≤ q := hq.1
      have : M * (L / M) + M ≤ M * q := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left M hqge
      omega
    · exact le_trans (Nat.mul_le_mul_left M hq.2) (Nat.mul_div_le R M)
  have hinj_rev : Set.InjOn (fun q => M * q) (Finset.Ioc (L / M) (R / M) : Set ℕ) := by
    intro a _ b _ heq
    dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_left hM heq
  have hcard_lb : R / M - L / M ≤ F.card := by
    have := Finset.card_le_card_of_injOn (fun q => M * q) hmaps_rev hinj_rev
    rwa [Nat.card_Ioc] at this
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hnat_ub : M * F.card ≤ (R - L) + M := by
    have h1 : M * (R / M) ≤ R := Nat.mul_div_le R M
    have h2 : L < M * (L / M) + M := by
      have := Nat.div_add_mod L M
      have := Nat.mod_lt L hM
      omega
    have h3 : M * F.card ≤ M * (R / M - L / M) := Nat.mul_le_mul_left M hcard_ub
    by_cases hLR : L ≤ R
    · have h4 : L / M ≤ R / M := Nat.div_le_div_right hLR
      rw [Nat.mul_sub_left_distrib] at h3
      have h5 : M * (L / M) ≤ M * (R / M) := Nat.mul_le_mul_left M h4
      omega
    · have h4 : R / M ≤ L / M := Nat.div_le_div_right (by omega)
      have h5 : R / M - L / M = 0 := by omega
      have h6 : F.card = 0 := by omega
      simp [h6]
  have hnat_lb : R - L ≤ M * F.card + M := by
    have h1 : R < M * (R / M) + M := by
      have := Nat.div_add_mod R M
      have := Nat.mod_lt R hM
      omega
    have h2 : M * (L / M) ≤ L := Nat.mul_div_le L M
    by_cases hLR : L ≤ R
    · have h3 : L / M ≤ R / M := Nat.div_le_div_right hLR
      have h4 : M * (R / M - L / M) ≤ M * F.card := Nat.mul_le_mul_left M hcard_lb
      rw [Nat.mul_sub_left_distrib] at h4
      have h5 : M * (L / M) ≤ M * (R / M) := Nat.mul_le_mul_left M h3
      omega
    · omega
  have hq_ub : (M : ℚ) * (F.card : ℚ) ≤ ((R - L : ℕ) : ℚ) + (M : ℚ) := by exact_mod_cast hnat_ub
  have hq_lb : ((R - L : ℕ) : ℚ) ≤ (M : ℚ) * (F.card : ℚ) + (M : ℚ) := by exact_mod_cast hnat_lb
  rw [abs_le]
  constructor
  · have : -1 ≤ ((F.card : ℚ) * (M : ℚ) - ((R - L : ℕ) : ℚ)) / (M : ℚ) := by
      rw [le_div_iff₀ hMpos]; linarith
    calc (-1 : ℚ) ≤ ((F.card : ℚ) * (M : ℚ) - ((R - L : ℕ) : ℚ)) / (M : ℚ) := this
      _ = (F.card : ℚ) - ((R - L : ℕ) : ℚ) / (M : ℚ) := by field_simp [ne_of_gt hMpos]
  · have : ((F.card : ℚ) * (M : ℚ) - ((R - L : ℕ) : ℚ)) / (M : ℚ) ≤ 1 := by
      rw [div_le_iff₀ hMpos]; linarith
    calc (F.card : ℚ) - ((R - L : ℕ) : ℚ) / (M : ℚ)
        = ((F.card : ℚ) * (M : ℚ) - ((R - L : ℕ) : ℚ)) / (M : ℚ) := by field_simp [ne_of_gt hMpos]
      _ ≤ 1 := this

-- Step 3: Modular Selberg Sieve definitions & lemmas
private noncomputable def selD (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter Squarefree

private noncomputable def selG (z : ℕ) : ℚ :=
  ∑ r ∈ selD z, (1 : ℚ) / (r.totient : ℚ)

private noncomputable def selY (z : ℕ) (r : ℕ) : ℚ :=
  if r ∈ selD z then ((ArithmeticFunction.moebius r : ℤ) : ℚ) / ((r.totient : ℚ) * selG z) else 0

private noncomputable def selLam (z : ℕ) (d : ℕ) : ℚ :=
  if d ∈ selD z then
    (d : ℚ) * ∑ r ∈ (selD z).filter (d ∣ ·), ((ArithmeticFunction.moebius (r / d) : ℤ) : ℚ) * selY z r
  else 0

private lemma selG_pos {z : ℕ} (hz : 1 ≤ z) : 0 < selG z := by
  have hmem : (1 : ℕ) ∈ Finset.Icc (1 : ℕ) z := Finset.mem_Icc.mpr ⟨le_rfl, hz⟩
  have h1 : (1 : ℚ) ≤ ∑ m ∈ Finset.Icc (1 : ℕ) z, (1 : ℚ) / (m : ℚ) := by
    have hle := Finset.single_le_sum (f := fun m : ℕ => (1 : ℚ) / (m : ℚ))
      (fun m _ => div_nonneg zero_le_one (Nat.cast_nonneg m)) hmem
    simpa using hle
  have h2 : ∑ m ∈ Finset.Icc (1 : ℕ) z, (1 : ℚ) / (m : ℚ) ≤ selG z := harmonic_le_G z
  linarith

private lemma selLam_one {z : ℕ} (hz : 1 ≤ z) : selLam z 1 = 1 := by
  have h1D : 1 ∈ selD z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  have hGpos := selG_pos hz
  simp only [selLam, if_pos h1D, Nat.cast_one, one_mul]
  have hf1 : (selD z).filter (1 ∣ ·) = selD z := Finset.filter_true_of_mem (fun _ _ => one_dvd _)
  rw [hf1]
  have hterm : ∑ r ∈ selD z, ((ArithmeticFunction.moebius (r / 1) : ℤ) : ℚ) * selY z r =
      (1 / selG z) * selG z := by
    have h1 : ∑ r ∈ selD z, ((ArithmeticFunction.moebius (r / 1) : ℤ) : ℚ) * selY z r =
        ∑ r ∈ selD z, (1 / selG z) * ((1 : ℚ) / (r.totient : ℚ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrsf : Squarefree r := (Finset.mem_filter.mp hr).2
      simp only [Nat.div_one, selY, if_pos hr]
      have hsq := moebius_sq_of_squarefree hrsf
      have hrr : ((ArithmeticFunction.moebius r : ℤ) : ℚ) *
          (((ArithmeticFunction.moebius r : ℤ) : ℚ) / ((r.totient : ℚ) * selG z)) =
          (((ArithmeticFunction.moebius r : ℤ) : ℚ) * ((ArithmeticFunction.moebius r : ℤ) : ℚ)) /
            ((r.totient : ℚ) * selG z) := by ring
      rw [hrr, hsq]
      ring
    rw [h1, ← Finset.mul_sum, selG]
  rw [hterm, one_div_mul_cancel (ne_of_gt hGpos)]

private lemma selLam_inv {z r : ℕ} (hr : r ∈ selD z) :
    ∑ d ∈ (selD z).filter (r ∣ ·), selLam z d / (d : ℚ) = selY z r := by
  have hr0 : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  have hstep1 : ∑ d ∈ (selD z).filter (r ∣ ·), selLam z d / (d : ℚ) =
      ∑ d ∈ (selD z).filter (r ∣ ·),
        ∑ m ∈ (selD z).filter (d ∣ ·), ((ArithmeticFunction.moebius (m / d) : ℤ) : ℚ) * selY z m := by
    apply Finset.sum_congr rfl
    intro d hd
    have hdD : d ∈ selD z := (Finset.mem_filter.mp hd).1
    have hdpos : (0 : ℚ) < (d : ℚ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hdD).1).1
    simp only [selLam, if_pos hdD]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hdpos)]
  rw [hstep1]
  have hswap : ∑ d ∈ (selD z).filter (r ∣ ·),
        ∑ m ∈ (selD z).filter (d ∣ ·), ((ArithmeticFunction.moebius (m / d) : ℤ) : ℚ) * selY z m =
      ∑ m ∈ (selD z).filter (r ∣ ·),
        selY z m * ∑ d ∈ (selD z).filter (fun d => r ∣ d ∧ d ∣ m),
          ((ArithmeticFunction.moebius (m / d) : ℤ) : ℚ) := by
    trans ∑ d ∈ selD z, ∑ m ∈ selD z,
        if (r ∣ d ∧ d ∣ m) then ((ArithmeticFunction.moebius (m / d) : ℤ) : ℚ) * selY z m else 0
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hrd : r ∣ d
      · rw [if_pos hrd, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hdm : d ∣ m <;> simp [hrd, hdm]
      · rw [if_neg hrd]
        symm
        apply Finset.sum_eq_zero
        intro m _
        simp [hrd]
    · rw [Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hrm : r ∣ m
      · rw [if_pos hrm, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hcond : r ∣ d ∧ d ∣ m
        · rw [if_pos hcond, if_pos hcond, mul_comm]
        · rw [if_neg hcond, if_neg hcond]
      · rw [if_neg hrm]
        apply Finset.sum_eq_zero
        intro d _
        have hno : ¬ (r ∣ d ∧ d ∣ m) := fun h => hrm (dvd_trans h.1 h.2)
        rw [if_neg hno]
  rw [hswap]
  have hinner : ∀ m ∈ (selD z).filter (r ∣ ·),
      ∑ d ∈ (selD z).filter (fun d => r ∣ d ∧ d ∣ m),
        ((ArithmeticFunction.moebius (m / d) : ℤ) : ℚ) = if m = r then 1 else 0 := by
    intro m hm
    have hmD := (Finset.mem_filter.mp hm).1
    have hrm : r ∣ m := (Finset.mem_filter.mp hm).2
    have hmIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmD).1
    have hmsf := (Finset.mem_filter.mp hmD).2
    have hmr0 : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) hr0
    have hbij : ∑ d ∈ (selD z).filter (fun d => r ∣ d ∧ d ∣ m),
          ((ArithmeticFunction.moebius (m / d) : ℤ) : ℚ) =
        ∑ e ∈ (m / r).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℚ) := by
      refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
      · intro d hd
        have hcond := (Finset.mem_filter.mp hd).2
        refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
        obtain ⟨k, hk⟩ := hcond.1
        obtain ⟨l, hl⟩ := hcond.2
        have hmkl : m = r * (k * l) := by rw [hl, hk, mul_assoc]
        have hmd : m / d = l := by
          rw [hl]
          have hd0 : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
          exact Nat.mul_div_cancel_left l hd0
        have hmr : m / r = k * l := by rw [hmkl, Nat.mul_div_cancel_left _ hr0]
        rw [hmd, hmr]
        exact dvd_mul_left l k
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2.2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2.2
        have hne : m / d₁ ≠ 0 := by
          intro h0; rw [h0, mul_zero] at h1; omega
        rw [heq] at h1
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (heq ▸ hne)) (h1.trans h2.symm)
      · intro e he
        have hed := Nat.dvd_of_mem_divisors he
        have he0 : 0 < e := Nat.pos_of_dvd_of_pos hed hmr0
        set d := m / e
        have he_dvd_m : e ∣ m := dvd_trans hed (Nat.div_dvd_of_dvd hrm)
        have hdm : d ∣ m := Nat.div_dvd_of_dvd he_dvd_m
        have hrd : r ∣ d := by
          obtain ⟨t, ht⟩ := hed
          have h1 : m = r * (e * t) := by
            have := Nat.mul_div_cancel' hrm
            rw [ht] at this; exact this.symm
          have hd_eq : d = r * t := by
            unfold d
            rw [show m = e * (r * t) by linarith, Nat.mul_div_cancel_left _ he0]
          exact ⟨t, hd_eq⟩
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
        have hdz : d ≤ z := le_trans (Nat.le_of_dvd (by omega) hdm) hmIcc.2
        have hdD : d ∈ selD z := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hd0, hdz⟩, hmsf.squarefree_of_dvd hdm⟩
        refine ⟨d, Finset.mem_filter.mpr ⟨hdD, hrd, hdm⟩, ?_⟩
        exact Nat.div_div_self he_dvd_m (by omega)
      · intro _ _; rfl
    rw [hbij, sum_moebius_divisors (m / r) hmr0]
    have hiff : m / r = 1 ↔ m = r := by
      constructor
      · intro h1; have := Nat.mul_div_cancel' hrm; rw [h1, mul_one] at this; exact this.symm
      · intro h1; subst h1; exact Nat.div_self hr0
    simp [hiff]
  rw [Finset.sum_congr rfl (fun m hm => by rw [hinner m hm])]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_filter]
  rw [if_pos ⟨hr, dvd_rfl⟩]

private lemma selLam_diag {z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, selLam z d₁ * selLam z d₂ / (Nat.lcm d₁ d₂ : ℚ) = 1 / selG z := by
  have hGpos := selG_pos hz
  have hstep1 : ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, selLam z d₁ * selLam z d₂ / (Nat.lcm d₁ d₂ : ℚ) =
      ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, ∑ r ∈ (selD z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂),
        (r.totient : ℚ) * (selLam z d₁ / (d₁ : ℚ)) * (selLam z d₂ / (d₂ : ℚ)) := by
    apply Finset.sum_congr rfl
    intro d₁ hd₁
    apply Finset.sum_congr rfl
    intro d₂ hd₂
    have hd₁0 : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have hd₂0 : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
    have hd₁sf : Squarefree d₁ := (Finset.mem_filter.mp hd₁).2
    have hgl : (Nat.gcd d₁ d₂ : ℚ) * (Nat.lcm d₁ d₂ : ℚ) = (d₁ : ℚ) * (d₂ : ℚ) := by
      exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
    have hlcm_pos : (0 : ℚ) < (Nat.lcm d₁ d₂ : ℚ) := by
      exact_mod_cast Nat.lcm_pos hd₁0 hd₂0
    have hd₁q : (0 : ℚ) < (d₁ : ℚ) := by exact_mod_cast hd₁0
    have hd₂q : (0 : ℚ) < (d₂ : ℚ) := by exact_mod_cast hd₂0
    have hdiv_eq : (selD z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
      ext r
      simp only [selD, Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left d₂ hd₁0).ne'⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        have hr0 : 0 < r := Nat.pos_of_dvd_of_pos h1 hd₁0
        have hrz : r ≤ z := le_trans (Nat.le_of_dvd hd₁0 h1)
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
        exact ⟨⟨Finset.mem_Icc.mpr ⟨hr0, hrz⟩, hd₁sf.squarefree_of_dvd h1⟩, h1, h2⟩
    rw [hdiv_eq, ← Finset.sum_mul, ← Finset.sum_mul]
    have htot : ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (r.totient : ℚ) = (Nat.gcd d₁ d₂ : ℚ) := by
      exact_mod_cast Nat.sum_totient (Nat.gcd d₁ d₂)
    rw [htot]
    have h1 : (Nat.gcd d₁ d₂ : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) = 1 / (Nat.lcm d₁ d₂ : ℚ) := by
      rw [div_eq_div_iff (by positivity) (ne_of_gt hlcm_pos)]
      linarith
    calc selLam z d₁ * selLam z d₂ / (Nat.lcm d₁ d₂ : ℚ)
        = (1 / (Nat.lcm d₁ d₂ : ℚ)) * (selLam z d₁ * selLam z d₂) := by ring
      _ = ((Nat.gcd d₁ d₂ : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ))) * (selLam z d₁ * selLam z d₂) := by rw [h1]
      _ = (Nat.gcd d₁ d₂ : ℚ) * (selLam z d₁ / (d₁ : ℚ)) * (selLam z d₂ / (d₂ : ℚ)) := by
          field_simp [ne_of_gt hd₁q, ne_of_gt hd₂q]
  rw [hstep1]
  have hswap : ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, ∑ r ∈ (selD z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂),
        (r.totient : ℚ) * (selLam z d₁ / (d₁ : ℚ)) * (selLam z d₂ / (d₂ : ℚ)) =
      ∑ r ∈ selD z, (r.totient : ℚ) * (∑ d₁ ∈ (selD z).filter (r ∣ ·), selLam z d₁ / (d₁ : ℚ)) *
        (∑ d₂ ∈ (selD z).filter (r ∣ ·), selLam z d₂ / (d₂ : ℚ)) := by
    simp_rw [Finset.sum_filter]
    trans ∑ d₁ ∈ selD z, ∑ r ∈ selD z, ∑ d₂ ∈ selD z,
        if (r ∣ d₁ ∧ r ∣ d₂) then
          (r.totient : ℚ) * (selLam z d₁ / (d₁ : ℚ)) * (selLam z d₂ / (d₂ : ℚ))
        else 0
    · apply Finset.sum_congr rfl
      intro d₁ _
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      have hfactor1 : (∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z,
            (if r ∣ d₁ ∧ r ∣ d₂ then
              (r.totient : ℚ) * (selLam z d₁ / (d₁ : ℚ)) * (selLam z d₂ / (d₂ : ℚ))
            else 0)) =
          ∑ d₁ ∈ selD z,
            ((r.totient : ℚ) * (if r ∣ d₁ then selLam z d₁ / (d₁ : ℚ) else 0)) *
            (∑ d₂ ∈ selD z, if r ∣ d₂ then selLam z d₂ / (d₂ : ℚ) else 0) := by
        apply Finset.sum_congr rfl
        intro d₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d₂ _
        by_cases h1 : r ∣ d₁ <;> by_cases h2 : r ∣ d₂ <;> simp [h1, h2]
      rw [hfactor1, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hswap]
  have hval : ∑ r ∈ selD z, (r.totient : ℚ) *
        (∑ d₁ ∈ (selD z).filter (r ∣ ·), selLam z d₁ / (d₁ : ℚ)) *
        (∑ d₂ ∈ (selD z).filter (r ∣ ·), selLam z d₂ / (d₂ : ℚ)) =
      ∑ r ∈ selD z, (1 / selG z ^ 2) * ((1 : ℚ) / (r.totient : ℚ)) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [selLam_inv hr]
    have hrsf : Squarefree r := (Finset.mem_filter.mp hr).2
    have hr0 : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hrphi : (0 : ℚ) < (r.totient : ℚ) := by exact_mod_cast Nat.totient_pos.mpr hr0
    simp only [selY, if_pos hr]
    have hsq := moebius_sq_of_squarefree hrsf
    have hcalc : (r.totient : ℚ) * (((ArithmeticFunction.moebius r : ℤ) : ℚ) / ((r.totient : ℚ) * selG z)) *
        (((ArithmeticFunction.moebius r : ℤ) : ℚ) / ((r.totient : ℚ) * selG z)) =
        (((ArithmeticFunction.moebius r : ℤ) : ℚ) * ((ArithmeticFunction.moebius r : ℤ) : ℚ)) *
          (r.totient : ℚ) / ((r.totient : ℚ) ^ 2 * selG z ^ 2) := by ring
    rw [hcalc, hsq, one_mul]
    field_simp [ne_of_gt hrphi, ne_of_gt hGpos]
  rw [hval, ← Finset.mul_sum, ← selG]
  field_simp [ne_of_gt hGpos]

private lemma selLam_abs_le_one {z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ selD z) :
    |selLam z d| ≤ 1 := by
  have hGpos := selG_pos hz
  have hdIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have hdsf := (Finset.mem_filter.mp hd).2
  have hd0 : 0 < d := hdIcc.1
  have hdphi_pos : (0 : ℚ) < (d.totient : ℚ) := by exact_mod_cast Nat.totient_pos.mpr hd0
  simp only [selLam, if_pos hd]
  set Md := (Finset.Icc 1 (z / d)).filter (fun m => Squarefree m ∧ d.Coprime m)
  have hbij : ∑ r ∈ (selD z).filter (d ∣ ·), ((ArithmeticFunction.moebius (r / d) : ℤ) : ℚ) * selY z r =
      (((ArithmeticFunction.moebius d : ℤ) : ℚ) / ((d.totient : ℚ) * selG z)) *
        ∑ m ∈ Md, (1 : ℚ) / (m.totient : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
    · intro r hr
      have hrD := (Finset.mem_filter.mp hr).1
      have hdr := (Finset.mem_filter.mp hr).2
      have hrIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hrD).1
      have hrsf := (Finset.mem_filter.mp hrD).2
      have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
      have hm0 : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hrIcc.1 hdr) hd0
      have hmle : r / d ≤ z / d := Nat.div_le_div_right hrIcc.2
      have hmsf : Squarefree (r / d) := hrsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hdr)
      have hcop : d.Coprime (r / d) := coprime_of_squarefree_mul (by rwa [hmul])
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm0, hmle⟩, hmsf, hcop⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
      rw [← h1, ← h2, heq]
    · intro m hm
      have hmIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hcond := (Finset.mem_filter.mp hm).2
      have hdm_pos : 1 ≤ d * m := Nat.mul_pos hd0 hmIcc.1
      have hdm_le : d * m ≤ z := le_trans (Nat.mul_le_mul_left d hmIcc.2) (Nat.mul_div_le z d)
      have hdm_sf : Squarefree (d * m) := squarefree_mul_of_coprime hdsf hcond.1 hcond.2
      have hdmD : d * m ∈ selD z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdm_pos, hdm_le⟩, hdm_sf⟩
      exact ⟨d * m, Finset.mem_filter.mpr ⟨hdmD, dvd_mul_right d m⟩, Nat.mul_div_cancel_left m hd0⟩
    · intro r hr
      have hrD := (Finset.mem_filter.mp hr).1
      have hdr := (Finset.mem_filter.mp hr).2
      have hrsf := (Finset.mem_filter.mp hrD).2
      set m := r / d
      have hmul : d * m = r := Nat.mul_div_cancel' hdr
      have hcop : d.Coprime m := coprime_of_squarefree_mul (by rwa [hmul])
      have hmsf : Squarefree m := hrsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hdr)
      simp only [selY, if_pos hrD]
      have hmu : ArithmeticFunction.moebius r =
          ArithmeticFunction.moebius d * ArithmeticFunction.moebius m := by
        rw [← hmul]
        exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      have htot : r.totient = d.totient * m.totient := by
        rw [← hmul]
        exact Nat.totient_mul hcop
      rw [hmu, htot]
      push_cast
      have hsq := moebius_sq_of_squarefree hmsf
      calc ((ArithmeticFunction.moebius m : ℤ) : ℚ) *
              (((ArithmeticFunction.moebius d : ℤ) : ℚ) * ((ArithmeticFunction.moebius m : ℤ) : ℚ) /
                (((d.totient : ℚ) * (m.totient : ℚ)) * selG z))
          = (((ArithmeticFunction.moebius m : ℤ) : ℚ) * ((ArithmeticFunction.moebius m : ℤ) : ℚ)) *
              (((ArithmeticFunction.moebius d : ℤ) : ℚ) / ((d.totient : ℚ) * selG z) * (1 / (m.totient : ℚ))) := by
            ring
        _ = ((ArithmeticFunction.moebius d : ℤ) : ℚ) / ((d.totient : ℚ) * selG z) * (1 / (m.totient : ℚ)) := by
            rw [hsq, one_mul]
  rw [hbij]
  have hprod_le_G : ((d : ℚ) / (d.totient : ℚ)) * ∑ m ∈ Md, (1 : ℚ) / (m.totient : ℚ) ≤ selG z := by
    rw [div_totient_eq_sum_inv_totient hdsf, Finset.sum_mul]
    have hdouble : ∑ e ∈ d.divisors, (1 : ℚ) / (e.totient : ℚ) * ∑ m ∈ Md, (1 : ℚ) / (m.totient : ℚ) =
        ∑ x ∈ d.divisors ×ˢ Md, (1 : ℚ) / ((x.1 * x.2).totient : ℚ) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hed : e ∣ d := Nat.dvd_of_mem_divisors he
      have hcop_dm : d.Coprime m := (Finset.mem_filter.mp hm).2.2
      have hcop_em : e.Coprime m := Nat.Coprime.coprime_dvd_left hed hcop_dm
      rw [Nat.totient_mul hcop_em]
      push_cast
      ring
    rw [hdouble]
    let g : ℕ × ℕ → ℕ := fun x => x.1 * x.2
    have hmaps : ∀ x ∈ d.divisors ×ˢ Md, g x ∈ selD z := by
      intro x hx
      rw [Finset.mem_product] at hx
      obtain ⟨he, hm⟩ := hx
      have hed : x.1 ∣ d := Nat.dvd_of_mem_divisors he
      have he0 : 0 < x.1 := Nat.pos_of_dvd_of_pos hed hd0
      have hed_le : x.1 ≤ d := Nat.le_of_dvd hd0 hed
      have hmIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hcond := (Finset.mem_filter.mp hm).2
      have hcop : x.1.Coprime x.2 := Nat.Coprime.coprime_dvd_left hed hcond.2
      have hsf : Squarefree (x.1 * x.2) :=
        squarefree_mul_of_coprime (hdsf.squarefree_of_dvd hed) hcond.1 hcop
      have hle : x.1 * x.2 ≤ z :=
        le_trans (Nat.mul_le_mul hed_le hmIcc.2) (Nat.mul_div_le z d)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos he0 hmIcc.1, hle⟩, hsf⟩
    have hinj : ∀ x ∈ d.divisors ×ˢ Md, ∀ y ∈ d.divisors ×ˢ Md, g x = g y → x = y := by
      intro x hx y hy heq
      rw [Finset.mem_product] at hx hy
      change x.1 * x.2 = y.1 * y.2 at heq
      have hx1d : x.1 ∣ d := Nat.dvd_of_mem_divisors hx.1
      have hy1d : y.1 ∣ d := Nat.dvd_of_mem_divisors hy.1
      have hcop1 : x.1.Coprime y.2 := Nat.Coprime.coprime_dvd_left hx1d (Finset.mem_filter.mp hy.2).2.2
      have hcop2 : y.1.Coprime x.2 := Nat.Coprime.coprime_dvd_left hy1d (Finset.mem_filter.mp hx.2).2.2
      have hd12 : x.1 ∣ y.1 := hcop1.dvd_of_dvd_mul_right ⟨x.2, heq.symm⟩
      have hd21 : y.1 ∣ x.1 := hcop2.dvd_of_dvd_mul_right ⟨y.2, heq⟩
      have h1 : x.1 = y.1 := Nat.dvd_antisymm hd12 hd21
      have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx1d hd0
      rw [h1] at heq
      have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left (h1 ▸ hx1_pos) heq
      exact Prod.ext h1 h2
    have himg_eq : ∑ x ∈ d.divisors ×ˢ Md, (1 : ℚ) / ((x.1 * x.2).totient : ℚ) =
        ∑ r ∈ (d.divisors ×ˢ Md).image g, (1 : ℚ) / (r.totient : ℚ) := by
      symm
      exact Finset.sum_image (fun x hx y hy hxy => hinj x hx y hy hxy)
    rw [himg_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      exact hmaps x hx
    · intro _ _ _; positivity
  have hrearr : (d : ℚ) * (((ArithmeticFunction.moebius d : ℤ) : ℚ) / ((d.totient : ℚ) * selG z) *
      ∑ m ∈ Md, (1 : ℚ) / (m.totient : ℚ)) =
      (((ArithmeticFunction.moebius d : ℤ) : ℚ) / selG z) *
        (((d : ℚ) / (d.totient : ℚ)) * ∑ m ∈ Md, (1 : ℚ) / (m.totient : ℚ)) := by
    ring
  rw [hrearr, abs_mul, abs_div, abs_moebius_of_squarefree hdsf, abs_of_pos hGpos]
  have hnn : 0 ≤ ((d : ℚ) / (d.totient : ℚ)) * ∑ m ∈ Md, (1 : ℚ) / (m.totient : ℚ) := by
    apply mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
  rw [abs_of_nonneg hnn]
  calc (1 / selG z) * (((d : ℚ) / (d.totient : ℚ)) * ∑ m ∈ Md, (1 : ℚ) / (m.totient : ℚ))
      ≤ (1 / selG z) * selG z := mul_le_mul_of_nonneg_left hprod_le_G (by positivity)
    _ = 1 := one_div_mul_cancel (ne_of_gt hGpos)

private lemma selberg_sieve_bound (L R z : ℕ) (hz : 1 ≤ z)
    (T : Finset ℕ) (hTsub : T ⊆ Finset.Ioc L R)
    (hTrough : ∀ m ∈ T, ∀ d, 1 < d → d ≤ z → ¬ d ∣ m) :
    (T.card : ℚ) ≤ ((R - L : ℕ) : ℚ) / selG z + (z : ℚ) ^ 2 := by
  have h1D : 1 ∈ selD z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  have hlam1 := selLam_one hz
  have hdiag := selLam_diag hz
  have hsieve1 : (T.card : ℚ) ≤ ∑ m ∈ Finset.Ioc L R, (∑ d ∈ (selD z).filter (· ∣ m), selLam z d) ^ 2 := by
    calc (T.card : ℚ)
        = ∑ m ∈ T, (1 : ℚ) := by simp
      _ = ∑ m ∈ T, (∑ d ∈ (selD z).filter (· ∣ m), selLam z d) ^ 2 := by
          apply Finset.sum_congr rfl
          intro m hm
          have hf : (selD z).filter (· ∣ m) = {1} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hdD, hdm⟩
              have hdIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hdD).1
              by_contra hd1
              exact hTrough m hm d (by omega) hdIcc.2 hdm
            · rintro rfl
              exact ⟨h1D, one_dvd m⟩
          rw [hf, Finset.sum_singleton, hlam1]
          norm_num
      _ ≤ ∑ m ∈ Finset.Ioc L R, (∑ d ∈ (selD z).filter (· ∣ m), selLam z d) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ m ∈ Finset.Ioc L R, (∑ d ∈ (selD z).filter (· ∣ m), selLam z d) ^ 2 =
      ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, selLam z d₁ * selLam z d₂ *
        (((Finset.Ioc L R).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℚ) := by
    have hsq : ∀ m, (∑ d ∈ (selD z).filter (· ∣ m), selLam z d) ^ 2 =
        ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, if (Nat.lcm d₁ d₂ ∣ m) then selLam z d₁ * selLam z d₂ else 0 := by
      intro m
      rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d₁ _
      by_cases h1 : d₁ ∣ m
      · rw [if_pos h1]
        apply Finset.sum_congr rfl
        intro d₂ _
        by_cases h2 : d₂ ∣ m
        · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2, if_neg (fun hl => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) hl)), mul_zero]
      · rw [if_neg h1]
        symm
        apply Finset.sum_eq_zero
        intro d₂ _
        rw [if_neg (fun hl => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) hl))]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d₂ _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdiff : ∀ d₁ ∈ selD z, ∀ d₂ ∈ selD z,
      selLam z d₁ * selLam z d₂ * (((Finset.Ioc L R).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℚ) -
      selLam z d₁ * selLam z d₂ * (((R - L : ℕ) : ℚ) / (Nat.lcm d₁ d₂ : ℚ)) ≤
      |selLam z d₁| * |selLam z d₂| := by
    intro d₁ hd₁ d₂ hd₂
    have hd₁0 : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have hd₂0 : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
    have hM : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁0 hd₂0
    have herr := card_mult_Ioc_bounds L R (Nat.lcm d₁ d₂) hM
    set err : ℚ := (((Finset.Ioc L R).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℚ) -
        ((R - L : ℕ) : ℚ) / (Nat.lcm d₁ d₂ : ℚ)
    calc selLam z d₁ * selLam z d₂ * (((Finset.Ioc L R).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℚ) -
            selLam z d₁ * selLam z d₂ * (((R - L : ℕ) : ℚ) / (Nat.lcm d₁ d₂ : ℚ))
        = (selLam z d₁ * selLam z d₂) * err := by ring
      _ ≤ |(selLam z d₁ * selLam z d₂) * err| := le_abs_self _
      _ = |selLam z d₁| * |selLam z d₂| * |err| := by rw [abs_mul, abs_mul]
      _ ≤ |selLam z d₁| * |selLam z d₂| * 1 := mul_le_mul_of_nonneg_left herr (by positivity)
      _ = |selLam z d₁| * |selLam z d₂| := mul_one _
  have hsum_diff : ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, selLam z d₁ * selLam z d₂ *
        (((Finset.Ioc L R).filter (Nat.lcm d₁ d₂ ∣ ·)).card : ℚ) -
      ((R - L : ℕ) : ℚ) * ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, selLam z d₁ * selLam z d₂ / (Nat.lcm d₁ d₂ : ℚ) ≤
      ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, |selLam z d₁| * |selLam z d₂| := by
    have hfactor : ((R - L : ℕ) : ℚ) * ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z,
          selLam z d₁ * selLam z d₂ / (Nat.lcm d₁ d₂ : ℚ) =
        ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, selLam z d₁ * selLam z d₂ *
          (((R - L : ℕ) : ℚ) / (Nat.lcm d₁ d₂ : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₂ _
      ring
    rw [hfactor, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro d₁ hd₁
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro d₂ hd₂
    exact hdiff d₁ hd₁ d₂ hd₂
  rw [hdiag] at hsum_diff
  have habs_sum : ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, |selLam z d₁| * |selLam z d₂| ≤ (z : ℚ) ^ 2 := by
    have h1 : ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, |selLam z d₁| * |selLam z d₂| ≤
        ∑ _d₁ ∈ selD z, ∑ _d₂ ∈ selD z, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro d₁ hd₁
      apply Finset.sum_le_sum
      intro d₂ hd₂
      calc |selLam z d₁| * |selLam z d₂| ≤ 1 * 1 :=
            mul_le_mul (selLam_abs_le_one hz hd₁) (selLam_abs_le_one hz hd₂) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hDcard : (selD z).card ≤ z := by
      calc (selD z).card ≤ (Finset.Icc 1 z).card := Finset.card_filter_le _ _
        _ = z := by simp
    calc ∑ d₁ ∈ selD z, ∑ d₂ ∈ selD z, |selLam z d₁| * |selLam z d₂|
        ≤ ∑ _d₁ ∈ selD z, ∑ _d₂ ∈ selD z, (1 : ℚ) := h1
      _ = ((selD z).card : ℚ) ^ 2 := by simp [sq]
      _ ≤ (z : ℚ) ^ 2 := by
          have : ((selD z).card : ℚ) ≤ (z : ℚ) := by exact_mod_cast hDcard
          nlinarith
  have hmul_div : ((R - L : ℕ) : ℚ) * (1 / selG z) = ((R - L : ℕ) : ℚ) / selG z := by ring
  linarith

-- Step 4: Numeric exponential bounds for i ≥ 16
private lemma quad_le_pow3 (q : ℕ) (hq : 4 ≤ q) : (8 * q + 8) ^ 2 ≤ 2 ^ (3 * q) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have hpow : 2 ^ (3 * (q + 1)) = 8 * 2 ^ (3 * q) := by
      rw [show 3 * (q + 1) = 3 * q + 3 by omega, pow_add]
      norm_num
      ring
    rw [hpow]
    nlinarith

private lemma lin_le_pow2 (q : ℕ) (hq : 4 ≤ q) : 8 * q + 8 ≤ 2 ^ (2 * q) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have hpow : 2 ^ (2 * (q + 1)) = 4 * 2 ^ (2 * q) := by
      rw [show 2 * (q + 1) = 2 * q + 2 by omega, pow_add]
      norm_num
      ring
    rw [hpow]
    omega

private lemma z_times_log_sq_le (i : ℕ) (hi : 16 ≤ i) :
    2 ^ (i / 4) * (2 * i + 2) ^ 2 ≤ 2 ^ i := by
  set q := i / 4
  have hq : 4 ≤ q := by omega
  have h4q : 4 * q ≤ i := by omega
  have hi_le : 2 * i + 2 ≤ 8 * q + 8 := by omega
  have h1 : (2 * i + 2) ^ 2 ≤ 2 ^ (3 * q) :=
    le_trans (Nat.pow_le_pow_left hi_le 2) (quad_le_pow3 q hq)
  calc 2 ^ q * (2 * i + 2) ^ 2
      ≤ 2 ^ q * 2 ^ (3 * q) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (4 * q) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h4q

private lemma z_sq_times_log_le (i : ℕ) (hi : 16 ≤ i) :
    (2 ^ (i / 4)) ^ 2 * (2 * i + 2) ≤ 2 ^ i := by
  set q := i / 4
  have hq : 4 ≤ q := by omega
  have h4q : 4 * q ≤ i := by omega
  have hi_le : 2 * i + 2 ≤ 8 * q + 8 := by omega
  have h1 : 2 * i + 2 ≤ 2 ^ (2 * q) := le_trans hi_le (lin_le_pow2 q hq)
  calc (2 ^ q) ^ 2 * (2 * i + 2)
      = 2 ^ (2 * q) * (2 * i + 2) := by rw [← pow_mul, mul_comm q 2]
    _ ≤ 2 ^ (2 * q) * 2 ^ (2 * q) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (4 * q) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h4q

theorem main_proof : OMA.R_Erdos1210_erdos_1210_R1_H2_R2.H2 := by
  refine ⟨64, ?_⟩
  intro n i S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp
  have hb₀_spec := hS b₀ hb₀
  have hb₀_lt : b₀ < 2 ^ (i + 1) := by
    rw [← hb₀_spec.2.2.2.1]
    exact Nat.lt_pow_succ_log_self (by decide) b₀
  have hn_lt : n < 2 ^ (2 * i + 2) := by
    have hsq : b₀ ^ 2 < (2 ^ (i + 1)) ^ 2 := Nat.pow_lt_pow_left hb₀_lt (by decide)
    have hpow : (2 ^ (i + 1)) ^ 2 = 2 ^ (2 * i + 2) := by
      rw [← pow_mul]; congr 1; omega
    omega
  have hlogn : Nat.log 2 n + 1 ≤ 2 * i + 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have := Nat.log_lt_of_lt_pow hn0.ne' hn_lt
      omega
  have hSsub_ico : S ⊆ Finset.Ico (2 ^ i) (2 ^ (i + 1)) := by
    intro b hb
    have hbs := hS b hb
    rw [Finset.mem_Ico]
    refine ⟨?_, ?_⟩
    · rw [← hbs.2.2.2.1]
      exact Nat.pow_log_le_self 2 (by omega)
    · rw [← hbs.2.2.2.1]
      exact Nat.lt_pow_succ_log_self (by decide) b
  have hScard_le : S.card ≤ 2 ^ i := by
    have := Finset.card_le_card hSsub_ico
    rw [Nat.card_Ico, pow_succ] at this
    omega
  by_cases hi16 : i < 16
  · calc S.card * (Nat.log 2 n + 1)
        ≤ 2 ^ i * 64 := Nat.mul_le_mul hScard_le (by omega)
      _ = 64 * 2 ^ i := mul_comm _ _
  · have hi16' : 16 ≤ i := Nat.not_lt.mp hi16
    set k := i / 4
    set z := 2 ^ k
    have hz1 : 1 ≤ z := Nat.one_le_two_pow
    set T := S.image (fun b => n - b)
    have hinj : Set.InjOn (fun b => n - b) (S : Set ℕ) := by
      intro a ha b hb heq
      dsimp only at heq
      have ha_lt := (hS a ha).2.1
      have hb_lt := (hS b hb).2.1
      omega
    have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj
    set L := n - 2 ^ (i + 1)
    set R := n - 2 ^ i
    have hRL : R - L ≤ 2 ^ i := by
      have hpow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; omega
      omega
    have hTsub : T ⊆ Finset.Ioc L R := by
      intro m hm
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
      have hbs := hS b hb
      have hbIco := Finset.mem_Ico.mp (hSsub_ico hb)
      rw [Finset.mem_Ioc]
      omega
    have hTrough : ∀ m ∈ T, ∀ d, 1 < d → d ≤ z → ¬ d ∣ m := by
      intro m hm d hd1 hdz hdm
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
      have hbs := hS b hb
      have hbIco := Finset.mem_Ico.mp (hSsub_ico hb)
      set p := (n - b).minFac
      have hp_le_n : p ≤ n - b := Nat.minFac_le (by omega)
      have hp_lt : p < 2 ^ (2 * i + 2) := by omega
      have hlogp : Nat.log 2 p + 1 ≤ 2 * i + 2 := by
        rcases Nat.eq_zero_or_pos p with hp0 | hp0
        · simp [hp0]
        · have := Nat.log_lt_of_lt_pow hp0.ne' hp_lt
          omega
      have hz_lt_p : z < p := by
        have h1 : z * (2 * i + 2) ^ 2 ≤ 2 ^ i := z_times_log_sq_le i hi16'
        have h2 : 2 ^ i ≤ b := hbIco.1
        have h3 : b < p * (Nat.log 2 p + 1) ^ 2 := hbs.2.2.2.2
        have h4 : p * (Nat.log 2 p + 1) ^ 2 ≤ p * (2 * i + 2) ^ 2 :=
          Nat.mul_le_mul_left p (Nat.pow_le_pow_left hlogp 2)
        have h5 : z * (2 * i + 2) ^ 2 < p * (2 * i + 2) ^ 2 := by omega
        exact Nat.lt_of_mul_lt_mul_right h5
      have hd_minFac_prime : d.minFac.Prime := Nat.minFac_prime (by omega)
      have hd_minFac_dvd : d.minFac ∣ n - b := dvd_trans (Nat.minFac_dvd d) hdm
      have hp_le_dmf : p ≤ d.minFac := Nat.minFac_le_of_dvd hd_minFac_prime.two_le hd_minFac_dvd
      have hdmf_le_d : d.minFac ≤ d := Nat.minFac_le (by omega)
      omega
    have hsieve := selberg_sieve_bound L R z hz1 T hTsub hTrough
    have hGge : 1 + (k : ℚ) / 2 ≤ selG z :=
      le_trans (harmonic_pow_two_ge k) (harmonic_le_G z)
    have hG_lb : ((2 * i + 2 : ℕ) : ℚ) / 16 ≤ selG z := by
      have hk4 : 4 * k + 3 ≥ i := by omega
      have hkq : (i : ℚ) ≤ 4 * (k : ℚ) + 3 := by exact_mod_cast hk4
      push_cast
      linarith
    have hGpos : 0 < selG z := selG_pos hz1
    have hRLq : ((R - L : ℕ) : ℚ) ≤ ((2 ^ i : ℕ) : ℚ) := by exact_mod_cast hRL
    have hterm1 : ((R - L : ℕ) : ℚ) / selG z * ((2 * i + 2 : ℕ) : ℚ) ≤ 16 * ((2 ^ i : ℕ) : ℚ) := by
      have hdiv : ((R - L : ℕ) : ℚ) / selG z ≤ ((2 ^ i : ℕ) : ℚ) / (((2 * i + 2 : ℕ) : ℚ) / 16) := by
        calc ((R - L : ℕ) : ℚ) / selG z
            ≤ ((2 ^ i : ℕ) : ℚ) / selG z := div_le_div_of_nonneg_right hRLq (le_of_lt hGpos)
          _ ≤ ((2 ^ i : ℕ) : ℚ) / (((2 * i + 2 : ℕ) : ℚ) / 16) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hG_lb
      have hne : ((2 * i + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      calc ((R - L : ℕ) : ℚ) / selG z * ((2 * i + 2 : ℕ) : ℚ)
          ≤ ((2 ^ i : ℕ) : ℚ) / (((2 * i + 2 : ℕ) : ℚ) / 16) * ((2 * i + 2 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = 16 * ((2 ^ i : ℕ) : ℚ) := by field_simp [hne]
    have hterm2 : (z : ℚ) ^ 2 * ((2 * i + 2 : ℕ) : ℚ) ≤ ((2 ^ i : ℕ) : ℚ) := by
      exact_mod_cast z_sq_times_log_le i hi16'
    have hfinal_q : ((S.card * (Nat.log 2 n + 1) : ℕ) : ℚ) ≤ ((64 * 2 ^ i : ℕ) : ℚ) := by
      rw [← hTcard]
      push_cast
      have hlogq : ((Nat.log 2 n + 1 : ℕ) : ℚ) ≤ ((2 * i + 2 : ℕ) : ℚ) := by exact_mod_cast hlogn
      calc (T.card : ℚ) * ((Nat.log 2 n : ℚ) + 1)
          ≤ (T.card : ℚ) * ((2 * i + 2 : ℕ) : ℚ) := by
            push_cast at hlogq ⊢
            exact mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg _)
        _ ≤ (((R - L : ℕ) : ℚ) / selG z + (z : ℚ) ^ 2) * ((2 * i + 2 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_right hsieve (by positivity)
        _ = ((R - L : ℕ) : ℚ) / selG z * ((2 * i + 2 : ℕ) : ℚ) + (z : ℚ) ^ 2 * ((2 * i + 2 : ℕ) : ℚ) := by
            ring
        _ ≤ 16 * ((2 ^ i : ℕ) : ℚ) + ((2 ^ i : ℕ) : ℚ) := add_le_add hterm1 hterm2
        _ ≤ 64 * (2 : ℚ) ^ i := by push_cast; linarith [show (0 : ℚ) ≤ (2 : ℚ) ^ i by positivity]
    exact_mod_cast hfinal_q

end Erdos1210H2Proof

theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_R1_H2_R2.H2 :=
  Erdos1210H2Proof.main_proof
