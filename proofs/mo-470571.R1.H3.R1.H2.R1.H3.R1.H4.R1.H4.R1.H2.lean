import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Source: proofs/mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H2.lean
-- Proof of mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2:
-- Sharp 130560-adic (7680 * 17) and r^4-adic cyclotomic cofactor obstruction for
-- odd m > 100000, p = (2*m)^4 + 1 prime, odd k >= 143 with k | m^4, and
-- 35569 * p^2 <= Phi_{8k}(2) < 1000000 * p^2.

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2

-- Section 1: Fast modular exponentiation and 6k +/- 1 primality checker

private def powModAux (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    match Nat.beq exp 0 with
    | true => acc
    | false =>
      let acc' :=
        match Nat.beq (exp % 2) 1 with
        | true => (acc * base) % M
        | false => acc
      powModAux M fuel ((base * base) % M) (exp / 2) acc'

private lemma powModAux_lt (M : ℕ) (hM : 0 < M) :
    ∀ fuel base exp acc, acc < M → powModAux M fuel base exp acc < M
  | 0, _, _, _, hacc => hacc
  | fuel + 1, base, exp, acc, hacc => by
    simp only [powModAux]
    cases Nat.beq exp 0
    · apply powModAux_lt M hM fuel
      cases Nat.beq (exp % 2) 1
      · exact hacc
      · exact Nat.mod_lt _ hM
    · exact hacc

private lemma powModAux_mod (M : ℕ) :
    ∀ fuel base exp acc, exp < 2 ^ fuel →
      powModAux M fuel base exp acc % M = (acc * base ^ exp) % M
  | 0, base, exp, acc, hexp => by
    have h0 : exp = 0 := by omega
    subst h0
    simp [powModAux]
  | fuel + 1, base, exp, acc, hexp => by
    simp only [powModAux]
    cases hzero : Nat.beq exp 0
    · have hhalf : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hexp
        omega
      rw [powModAux_mod M fuel ((base * base) % M) (exp / 2) _ hhalf]
      have hsq : ((base * base) % M) ^ (exp / 2) % M = base ^ (2 * (exp / 2)) % M := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      cases hodd : Nat.beq (exp % 2) 1
      · have hmod0 : exp % 2 = 0 := by
          have hne : exp % 2 ≠ 1 := by
            intro h
            rw [h] at hodd
            exact Bool.noConfusion hodd
          omega
        have hexp_eq : 2 * (exp / 2) = exp := by omega
        calc
          (acc * ((base * base) % M) ^ (exp / 2)) % M
              = ((acc % M) * (((base * base) % M) ^ (exp / 2) % M)) % M := by rw [Nat.mul_mod]
          _ = ((acc % M) * (base ^ (2 * (exp / 2)) % M)) % M := by rw [hsq]
          _ = (acc * base ^ (2 * (exp / 2))) % M := by rw [← Nat.mul_mod]
          _ = (acc * base ^ exp) % M := by rw [hexp_eq]
      · have hmod1 : exp % 2 = 1 := Nat.eq_of_beq_eq_true hodd
        have hexp_eq : 2 * (exp / 2) + 1 = exp := by omega
        calc
          ((acc * base) % M * ((base * base) % M) ^ (exp / 2)) % M
              = ((((acc * base) % M) % M) * (((base * base) % M) ^ (exp / 2) % M)) % M := by
                  rw [Nat.mul_mod]
          _ = (((acc * base) % M) * (base ^ (2 * (exp / 2)) % M)) % M := by
                  rw [Nat.mod_mod, hsq]
          _ = ((acc * base) * base ^ (2 * (exp / 2))) % M := by rw [← Nat.mul_mod]
          _ = (acc * (base ^ (2 * (exp / 2)) * base)) % M := by ring_nf
          _ = (acc * base ^ (2 * (exp / 2) + 1)) % M := by rw [pow_succ]
          _ = (acc * base ^ exp) % M := by rw [hexp_eq]
    · have h0 : exp = 0 := Nat.eq_of_beq_eq_true hzero
      subst h0
      simp

private def powMod (a e m : ℕ) : ℕ := powModAux m 20 (a % m) e (1 % m)

private lemma powMod_eq {a e m : ℕ} (hm : 1 < m) (he : e < 2 ^ 20) : powMod a e m = a ^ e % m := by
  have hlt : powMod a e m < m :=
    powModAux_lt m (by omega) 20 (a % m) e (1 % m) (Nat.mod_lt _ (by omega))
  have hmod := powModAux_mod m 20 (a % m) e (1 % m) he
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt hm
  rw [← Nat.mod_eq_of_lt hlt]
  change powModAux m 20 (a % m) e (1 % m) % m = a ^ e % m
  rw [hmod, h1m, one_mul, ← Nat.pow_mod]

private lemma zmod_pow_of_powMod {q a e r : ℕ} (hq : 1 < q) (he : e < 2 ^ 20)
    (h : powMod a e q = r) :
    (a : ZMod q) ^ e = (r : ZMod q) := by
  have hmod : a ^ e % q = r := by rw [← powMod_eq hq he, h]
  have hcast := congrArg (fun x : ℕ => (x : ZMod q)) hmod
  rw [ZMod.natCast_mod, Nat.cast_pow] at hcast
  exact hcast

private def noDvd6 (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, d =>
    match Nat.beq (n % d) 0 with
    | true => false
    | false =>
      match Nat.beq (n % (d + 2)) 0 with
      | true => false
      | false => noDvd6 n steps (d + 6)

private lemma noDvd6_spec (n : ℕ) :
    ∀ steps d : ℕ, noDvd6 n steps d = true →
      ∀ x : ℕ, d ≤ x → x < d + 6 * steps → (x - d) % 6 = 0 ∨ (x - d) % 6 = 2 → ¬ (x ∣ n)
  | 0, d, _, x, hdx, hxl, _ => by omega
  | steps + 1, d, htrue, x, hdx, hxl, hmod => by
    simp only [noDvd6] at htrue
    cases h1 : Nat.beq (n % d) 0
    · rw [h1] at htrue
      cases h2 : Nat.beq (n % (d + 2)) 0
      · rw [h2] at htrue
        by_cases hxd : x = d
        · subst hxd
          intro hd
          have h0 : n % x = 0 := Nat.mod_eq_zero_of_dvd hd
          rw [h0] at h1
          exact Bool.noConfusion h1
        · by_cases hxd2 : x = d + 2
          · subst hxd2
            intro hd
            have h0 : n % (d + 2) = 0 := Nat.mod_eq_zero_of_dvd hd
            rw [h0] at h2
            exact Bool.noConfusion h2
          · exact noDvd6_spec n steps (d + 6) htrue x (by omega) (by omega) (by omega)
      · rw [h2] at htrue
        exact Bool.noConfusion htrue
    · rw [h1] at htrue
      exact Bool.noConfusion htrue

private def isPrime6 (n steps : ℕ) : Bool :=
  if n == 2 || n == 3 then true
  else
    decide (5 ≤ n ∧ n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n < (5 + 6 * steps) * (5 + 6 * steps)) &&
      noDvd6 n steps 5

private lemma prime_of_isPrime6 {n steps : ℕ} (h : isPrime6 n steps = true) : n.Prime := by
  unfold isPrime6 at h
  by_cases h23 : (n == 2 || n == 3) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at h23
    rcases h23 with rfl | rfl <;> norm_num
  · rw [if_neg h23] at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hcond, hloop⟩ := h
    obtain ⟨hn5, hn2, hn3, hlim⟩ := of_decide_eq_true hcond
    rw [Nat.prime_def_lt']
    refine ⟨by omega, ?_⟩
    intro m hm2 hmlt hmdvd
    obtain ⟨k, hk⟩ := hmdvd
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 0 ∨ k = 1 := by omega
      rcases hk1 with rfl | rfl <;> omega
    have hmin : m < 5 + 6 * steps ∨ k < 5 + 6 * steps := by
      by_contra hboth
      have h1 : 5 + 6 * steps ≤ m := by omega
      have h2 : 5 + 6 * steps ≤ k := by omega
      have hmul : (5 + 6 * steps) * (5 + 6 * steps) ≤ m * k := Nat.mul_le_mul h1 h2
      omega
    have kill_fac : ∀ x : ℕ, 2 ≤ x → x < 5 + 6 * steps → x ∣ n → False := by
      intro x hx2 hxlt hxn
      have hx_nd2 : x % 2 ≠ 0 := by
        intro h0
        have : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hxn
        omega
      have hx_nd3 : x % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hxn
        omega
      have hx5 : 5 ≤ x := by omega
      have hxmod : (x - 5) % 6 = 0 ∨ (x - 5) % 6 = 2 := by omega
      exact noDvd6_spec n steps 5 hloop x hx5 (by omega) hxmod hxn
    rcases hmin with hm_lt | hk_lt
    · exact kill_fac m hm2 hm_lt ⟨k, hk⟩
    · exact kill_fac k hk2 hk_lt ⟨m, by rw [hk, mul_comm]⟩

-- Section 2: Cyclotomic congruences mod 4096, mod 15, mod 17, and Zsigmondy pinning

private lemma not_squarefree_of_prime_sq_dvd {k q : ℕ} (hq : q.Prime) (h : q * q ∣ k) :
    ¬ Squarefree k := fun hsq => hq.ne_one (Nat.isUnit_iff.mp (hsq q h))

private def altSum (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | t + 1 => a ^ (2 * t + 2) - a ^ (2 * t + 1) + altSum a t

private lemma mul_altSum (a : ℤ) :
    ∀ t : ℕ, (a + 1) * altSum a t = a ^ (2 * t + 1) + 1
  | 0 => by simp [altSum]
  | t + 1 => by
    simp only [altSum]
    have ih := mul_altSum a t
    linear_combination ih

private lemma altSum_cast_zmod {p : ℕ} (a : ℤ) (ha : (a : ZMod p) = -1) :
    ∀ t : ℕ, (altSum a t : ZMod p) = ((2 * t + 1 : ℕ) : ZMod p)
  | 0 => by simp [altSum]
  | t + 1 => by
    simp only [altSum]
    have ih := altSum_cast_zmod a ha t
    push_cast at ih ⊢
    rw [ha, ih]
    have h1 : (-1 : ZMod p) ^ (2 * t + 2) = 1 := by
      rw [show 2 * t + 2 = 2 * (t + 1) by omega, pow_mul]
      norm_num
    have h2 : (-1 : ZMod p) ^ (2 * t + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [h1, h2]
    ring

private lemma even_of_dvd_two_mul_not_dvd {d q : ℕ} (hd1 : d ∣ 2 * q) (hd2 : ¬ (d ∣ q)) :
    2 ∣ d := by
  by_contra h2
  have hcop : Nat.Coprime d 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact h2
  exact hd2 (hcop.dvd_of_dvd_mul_left hd1)

private lemma eight_dvd_of_dvd_eight_mul_not_dvd_four_mul {d q : ℕ}
    (h8 : d ∣ 8 * q) (h4 : ¬ (d ∣ 4 * q)) : ∃ k : ℕ, d = 8 * k ∧ k ∣ q := by
  have h8' : d ∣ 2 * (4 * q) := by simpa [show 2 * (4 * q) = 8 * q by ring] using h8
  obtain ⟨d1, hd1⟩ := even_of_dvd_two_mul_not_dvd h8' h4
  have hd1_4 : d1 ∣ 4 * q := by
    rw [hd1] at h8'
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h8'
  have hd1_n2 : ¬ (d1 ∣ 2 * q) := by
    intro h
    apply h4
    rw [hd1, show 4 * q = 2 * (2 * q) by ring]
    exact Nat.mul_dvd_mul_left 2 h
  have hd1_4' : d1 ∣ 2 * (2 * q) := by simpa [show 2 * (2 * q) = 4 * q by ring] using hd1_4
  obtain ⟨d2, hd2⟩ := even_of_dvd_two_mul_not_dvd hd1_4' hd1_n2
  have hd2_2 : d2 ∣ 2 * q := by
    rw [hd2] at hd1_4'
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd1_4'
  have hd2_n1 : ¬ (d2 ∣ q) := by
    intro h
    apply hd1_n2
    rw [hd2]
    exact Nat.mul_dvd_mul_left 2 h
  obtain ⟨k, hk⟩ := even_of_dvd_two_mul_not_dvd hd2_2 hd2_n1
  have hkq : k ∣ q := by
    rw [hk] at hd2_2
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd2_2
  exact ⟨k, by omega, hkq⟩

private lemma odd_of_dvd_odd {a b : ℕ} (hb : Odd b) (h : a ∣ b) : Odd a := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd a with ⟨j, rfl⟩ | ha
  · exfalso
    obtain ⟨r, hr⟩ := hb
    have h2 : 2 ∣ b := ⟨j * u, by rw [hu]; ring⟩
    obtain ⟨s, hs⟩ := h2
    omega
  · exact ha

private lemma prod_eval_cyclotomic_eight_mul (a : ℤ) (ha : 1 < a) (k : ℕ) (hk : Odd k) :
    ∏ r ∈ k.divisors, Polynomial.eval a (Polynomial.cyclotomic (8 * r) ℤ) =
      a ^ (4 * k) + 1 := by
  classical
  have hk_pos : 0 < k := by obtain ⟨j, hj⟩ := hk; omega
  have h8 := congrArg (Polynomial.eval a)
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 8 * k) ℤ)
  have h4 := congrArg (Polynomial.eval a)
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 4 * k) ℤ)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at h8 h4
  have hsub : (4 * k).divisors ⊆ (8 * k).divisors := by
    intro s hs
    rw [Nat.mem_divisors] at hs ⊢
    exact ⟨dvd_trans hs.1 ⟨2, by ring⟩, by omega⟩
  have hsdiff : (8 * k).divisors \ (4 * k).divisors = k.divisors.image (8 * ·) := by
    ext s
    simp only [Finset.mem_sdiff, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨hs8, _⟩, hnot4⟩
      have hns4 : ¬ (s ∣ 4 * k) := fun h => hnot4 ⟨h, by omega⟩
      obtain ⟨r, rfl, hrk⟩ := eight_dvd_of_dvd_eight_mul_not_dvd_four_mul hs8 hns4
      exact ⟨r, ⟨hrk, by omega⟩, rfl⟩
    · rintro ⟨r, ⟨hrk, _⟩, rfl⟩
      refine ⟨⟨Nat.mul_dvd_mul_left 8 hrk, by omega⟩, ?_⟩
      rintro ⟨h4d, _⟩
      have hrew : 4 * (2 * r) ∣ 4 * k := by
        simpa [show 4 * (2 * r) = 8 * r by ring] using h4d
      have h2rk : 2 * r ∣ k := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hrew
      have h2k : 2 ∣ k := dvd_trans (dvd_mul_right 2 r) h2rk
      obtain ⟨j, hj⟩ := hk
      obtain ⟨t, ht⟩ := h2k
      omega
  have hprod_split :
      (∏ s ∈ (8 * k).divisors \ (4 * k).divisors, Polynomial.eval a (Polynomial.cyclotomic s ℤ)) *
        (∏ s ∈ (4 * k).divisors, Polynomial.eval a (Polynomial.cyclotomic s ℤ)) =
      a ^ (8 * k) - 1 := by
    rw [Finset.prod_sdiff hsub, h8]
  rw [h4, hsdiff, Finset.prod_image (fun _ _ _ _ h => by omega)] at hprod_split
  have hfac : a ^ (8 * k) - 1 = (a ^ (4 * k) + 1) * (a ^ (4 * k) - 1) := by
    have : a ^ (8 * k) = (a ^ (4 * k)) ^ 2 := by
      rw [← pow_mul, show 4 * k * 2 = 8 * k by ring]
    rw [this]
    ring
  rw [hfac] at hprod_split
  have hne : a ^ (4 * k) - 1 ≠ 0 := by
    have hgt : (1 : ℤ) < a ^ (4 * k) := one_lt_pow₀ ha (by omega)
    omega
  exact mul_right_cancel₀ hne hprod_split

private lemma eval_cyclotomic_eight_dvd_pow_add_one (k : ℕ) (hk : Odd k) :
    Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 := by
  have hk_pos : 0 < k := by obtain ⟨j, hj⟩ := hk; omega
  rw [← prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) k hk]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩)

private lemma prod_mod_eq_one {α : Type*} (s : Finset α) (f : α → ℤ) (M : ℤ) (hM : 1 < M)
    (h : ∀ x ∈ s, f x % M = 1) : (∏ x ∈ s, f x) % M = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Int.emod_eq_of_lt (by omega) hM
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Int.mul_emod, h a (Finset.mem_insert_self a s),
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx)), mul_one]
    exact Int.emod_eq_of_lt (by omega) hM

private lemma eval_cyclotomic_eight_mul_mod_4096 (a : ℤ) (ha : 1 < a) (h8 : (8 : ℤ) ∣ a) :
    ∀ k : ℕ, Odd k → Polynomial.eval a (Polynomial.cyclotomic (8 * k) ℤ) % 4096 = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hk_pos : 0 < k := by obtain ⟨j, hj⟩ := hk; omega
    have hprod := prod_eval_cyclotomic_eight_mul a ha k hk
    have hmem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩
    rw [← Finset.mul_prod_erase k.divisors
      (fun r => Polynomial.eval a (Polynomial.cyclotomic (8 * r) ℤ)) hmem] at hprod
    have hrest :
        (∏ r ∈ k.divisors.erase k, Polynomial.eval a (Polynomial.cyclotomic (8 * r) ℤ)) % 4096 = 1 := by
      apply prod_mod_eq_one _ _ 4096 (by decide)
      intro r hr
      rw [Finset.mem_erase, Nat.mem_divisors] at hr
      obtain ⟨hne, hrk, _⟩ := hr
      have hr_lt : r < k := lt_of_le_of_ne (Nat.le_of_dvd hk_pos hrk) hne
      exact ih r hr_lt (odd_of_dvd_odd hk hrk)
    have h4096_dvd : (4096 : ℤ) ∣ a ^ (4 * k) := by
      obtain ⟨t, rfl⟩ := h8
      have h1 : (8 * t) ^ (4 * k) = ((8 * t) ^ 4) ^ k := by rw [← pow_mul]
      rw [h1]
      exact dvd_trans (⟨t ^ 4, by ring⟩ : (4096 : ℤ) ∣ (8 * t) ^ 4) (dvd_pow_self _ (by omega))
    have hrhs : (a ^ (4 * k) + 1) % 4096 = 1 := by
      obtain ⟨u, hu⟩ := h4096_dvd; rw [hu]; omega
    have hmul :
        (Polynomial.eval a (Polynomial.cyclotomic (8 * k) ℤ) *
          ∏ r ∈ k.divisors.erase k, Polynomial.eval a (Polynomial.cyclotomic (8 * r) ℤ)) % 4096 = 1 := by
      rw [hprod, hrhs]
    rw [Int.mul_emod, hrest, mul_one, Int.emod_emod] at hmul
    exact hmul

private lemma eval_two_cyclotomic_eight_mul_mod_4096 :
    ∀ k : ℕ, Odd k →
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) % 4096 =
        if Squarefree k then (if Even k.primeFactors.card then 17 else 241) else 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hk_pos : 0 < k := by obtain ⟨j, hj⟩ := hk; omega
    by_cases hk1 : k = 1
    · subst hk1
      have h1 := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) 1 (by decide)
      have hdiv1 : (1 : ℕ).divisors = {1} := by decide
      rw [hdiv1, Finset.prod_singleton] at h1
      norm_num at h1
      rw [h1]
      simp
    · have hk_gt1 : 1 < k := by omega
      set q : ℕ := k.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ k := Nat.minFac_dvd k
      have hq_ne2 : q ≠ 2 := by
        intro hq2; rw [hq2] at hq_dvd
        obtain ⟨j, hj⟩ := hk; obtain ⟨t, ht⟩ := hq_dvd; omega
      have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
      set k' : ℕ := k / q
      have hk_eq : k' * q = k := Nat.div_mul_cancel hq_dvd
      have hk'_lt : k' < k := Nat.div_lt_self hk_pos hq_prime.one_lt
      have hk'_dvd : k' ∣ k := ⟨q, hk_eq.symm⟩
      have hk'_odd : Odd k' := odd_of_dvd_odd hk hk'_dvd
      have hk'_pos : 0 < k' := by obtain ⟨j, hj⟩ := hk'_odd; omega
      have h2q_gt1 : (1 : ℤ) < (2 : ℤ) ^ q := one_lt_pow₀ (by decide) (by omega)
      have h8_dvd : (8 : ℤ) ∣ (2 : ℤ) ^ q := by
        refine ⟨(2 : ℤ) ^ (q - 3), ?_⟩
        rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num, ← pow_add, show 3 + (q - 3) = q by omega]
      have hexp_mod :
          Polynomial.eval ((2 : ℤ) ^ q) (Polynomial.cyclotomic (8 * k') ℤ) % 4096 = 1 :=
        eval_cyclotomic_eight_mul_mod_4096 ((2 : ℤ) ^ q) h2q_gt1 h8_dvd k' hk'_odd
      have h8k_eq : 8 * k' * q = 8 * k := by rw [mul_assoc, hk_eq]
      by_cases hq_dvd8 : q ∣ 8 * k'
      · have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic hq_prime hq_dvd8 ℤ
        have hev := congrArg (Polynomial.eval (2 : ℤ)) hexp
        rw [Polynomial.expand_eval, h8k_eq] at hev
        have hq_dvdk' : q ∣ k' := by
          have hcop : Nat.Coprime q 8 := by
            have h1 : Nat.Coprime q 2 :=
              (hq_prime.coprime_iff_not_dvd).mpr (fun h => hq_ne2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq_prime.ne_one))
            exact h1.pow_right 3
          exact hcop.dvd_of_dvd_mul_left hq_dvd8
        have hnsq : ¬ Squarefree k :=
          not_squarefree_of_prime_sq_dvd hq_prime (by rw [← hk_eq]; exact Nat.mul_dvd_mul_right hq_dvdk' q)
        rw [← hev, if_neg hnsq]
        exact hexp_mod
      · have hq_ndvdk' : ¬ (q ∣ k') := fun h => hq_dvd8 (dvd_mul_of_dvd_right h 8)
        have hcop : Nat.Coprime k' q := (hq_prime.coprime_iff_not_dvd.mpr hq_ndvdk').symm
        have hsq_iff : Squarefree k ↔ Squarefree k' := by
          rw [← hk_eq, Nat.squarefree_mul hcop]
          exact ⟨fun h => h.1, fun h => ⟨h, hq_prime.squarefree⟩⟩
        have hpf_eq : k.primeFactors = insert q k'.primeFactors := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert]
          constructor
          · rintro ⟨hp, hpk, _⟩
            rw [← hk_eq] at hpk
            rcases hp.dvd_mul.mp hpk with h1 | h2
            · exact Or.inr ⟨hp, h1, by omega⟩
            · exact Or.inl ((Nat.dvd_prime hq_prime).mp h2 |>.resolve_left hp.ne_one)
          · rintro (rfl | ⟨hp, hpk', _⟩)
            · exact ⟨hq_prime, hq_dvd, by omega⟩
            · exact ⟨hp, dvd_trans hpk' hk'_dvd, by omega⟩
        have hq_not_mem : q ∉ k'.primeFactors := by
          simp only [Nat.mem_primeFactors, not_and]
          intro _ h; exact False.elim (hq_ndvdk' h)
        have hcard : k.primeFactors.card = k'.primeFactors.card + 1 := by
          rw [hpf_eq, Finset.card_insert_of_notMem hq_not_mem]
        have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq_prime hq_dvd8 ℤ
        have hev := congrArg (Polynomial.eval (2 : ℤ)) hexp
        rw [Polynomial.expand_eval, Polynomial.eval_mul, h8k_eq] at hev
        have hih := ih k' hk'_lt hk'_odd
        set A : ℤ := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ)
        set B : ℤ := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k') ℤ)
        have hAB : (A * B) % 4096 = 1 := by rw [← hev]; exact hexp_mod
        rw [Int.mul_emod] at hAB
        by_cases hsq' : Squarefree k'
        · have hsq : Squarefree k := hsq_iff.mpr hsq'
          rw [if_pos hsq]
          rw [if_pos hsq'] at hih
          by_cases hev' : Even k'.primeFactors.card
          · have hodd_card : ¬ Even k.primeFactors.card := by
              obtain ⟨r, hr⟩ := hev'; intro ⟨s, hs⟩; omega
            rw [if_neg hodd_card]
            rw [if_pos hev'] at hih
            rw [hih] at hAB
            have hinv : ((A % 4096) * 17 * 241) % 4096 = 241 := by
              rw [Int.mul_emod, hAB]; norm_num
            have hsimp : ((A % 4096) * 17 * 241) % 4096 = A % 4096 := by
              have : (A % 4096) * 17 * 241 = A % 4096 + 4096 * (A % 4096) := by ring
              rw [this, Int.add_mul_emod_self_left, Int.emod_emod]
            rw [← hsimp]; exact hinv
          · have hev_card : Even k.primeFactors.card := by
              have hodd' : Odd k'.primeFactors.card := Nat.not_even_iff_odd.mp hev'
              obtain ⟨r, hr⟩ := hodd'; exact ⟨r + 1, by omega⟩
            rw [if_pos hev_card]
            rw [if_neg hev'] at hih
            rw [hih] at hAB
            have hinv : ((A % 4096) * 241 * 17) % 4096 = 17 := by
              rw [Int.mul_emod, hAB]; norm_num
            have hsimp : ((A % 4096) * 241 * 17) % 4096 = A % 4096 := by
              have : (A % 4096) * 241 * 17 = A % 4096 + 4096 * (A % 4096) := by ring
              rw [this, Int.add_mul_emod_self_left, Int.emod_emod]
            rw [← hsimp]; exact hinv
        · have hnsq : ¬ Squarefree k := fun h => hsq' (hsq_iff.mp h)
          rw [if_neg hnsq]
          rw [if_neg hsq'] at hih
          rw [hih, mul_one, Int.emod_emod] at hAB
          exact hAB

private lemma eval_cyclotomic_eight_eq_two (k : ℕ) :
    Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ) := by
  have h1 : Polynomial.expand ℤ 2 (Polynomial.cyclotomic (4 * k) ℤ) =
      Polynomial.cyclotomic (8 * k) ℤ := by
    have := Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two
      (⟨2 * k, by ring⟩ : 2 ∣ 4 * k) ℤ
    simpa [show 4 * k * 2 = 8 * k by ring] using this
  have h2 : Polynomial.expand ℤ 2 (Polynomial.cyclotomic (2 * k) ℤ) =
      Polynomial.cyclotomic (4 * k) ℤ := by
    have := Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two
      (⟨k, by ring⟩ : 2 ∣ 2 * k) ℤ
    simpa [show 2 * k * 2 = 4 * k by ring] using this
  rw [← h1, Polynomial.expand_eval, ← h2, Polynomial.expand_eval]
  norm_num

private lemma eval_cyclotomic_eight_mul_mod_15 (k : ℕ) (hk : Odd k) (hk1 : 1 < k) :
    Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) % 15 = 1 := by
  have hnotpp : ∀ {p : ℕ}, p.Prime → ∀ e : ℕ, p ^ e ≠ 2 * k := by
    intro p hp e hpe
    have h2 : 2 ∣ p ^ e := ⟨k, hpe⟩
    have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    have hp2 : p = 2 := ((Nat.dvd_prime hp).mp h2p |>.resolve_left (by decide)).symm
    subst hp2
    have hq_prime : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : k.minFac ∣ 2 ^ e := dvd_trans (Nat.minFac_dvd k) ⟨2, by rw [hpe]; ring⟩
    have hq_dvd2 : k.minFac ∣ 2 := hq_prime.dvd_of_dvd_pow hq_dvd
    have hq2 : k.minFac = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hq_dvd2 |>.resolve_left hq_prime.ne_one
    have h2k : 2 ∣ k := hq2 ▸ Nat.minFac_dvd k
    obtain ⟨j, rfl⟩ := hk; obtain ⟨t, ht⟩ := h2k; omega
  have hev1 : Polynomial.eval (1 : ZMod 15) (Polynomial.cyclotomic (2 * k) (ZMod 15)) = 1 :=
    Polynomial.eval_one_cyclotomic_not_prime_pow hnotpp
  rw [eval_cyclotomic_eight_eq_two]
  set v : ℤ := Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ)
  have hcast : (v : ZMod 15) = 1 := by
    have h16 : (16 : ZMod 15) = 1 := by decide
    have hmap := Polynomial.cyclotomic.eval_apply (16 : ℤ) (2 * k) (Int.castRingHom (ZMod 15))
    have hstep : (v : ZMod 15) = Polynomial.eval (16 : ZMod 15) (Polynomial.cyclotomic (2 * k) (ZMod 15)) := by
      simpa [v] using hmap.symm
    rw [hstep, h16, hev1]
  have hdvd15 : ((15 : ℕ) : ℤ) ∣ v - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hcast, sub_self]
  obtain ⟨t, ht⟩ := hdvd15
  omega

private lemma eval_neg_one_cyclotomic_odd :
    ∀ k : ℕ, Odd k → 1 < k → Polynomial.eval (-1 : ℤ) (Polynomial.cyclotomic k ℤ) = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hk1
    have hk_pos : 0 < k := by omega
    have hprod := congrArg (Polynomial.eval (-1 : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk_pos ℤ)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hprod
    rw [hk.neg_one_pow] at hprod
    have hmem1 : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩
    have hmemk : k ∈ k.divisors.erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩⟩
    rw [← Finset.mul_prod_erase k.divisors _ hmem1] at hprod
    rw [← Finset.mul_prod_erase (k.divisors.erase 1) _ hmemk] at hprod
    have h1 : Polynomial.eval (-1 : ℤ) (Polynomial.cyclotomic 1 ℤ) = -2 := by
      rw [Polynomial.cyclotomic_one]; simp
    have hrest :
        ∏ d ∈ (k.divisors.erase 1).erase k, Polynomial.eval (-1 : ℤ) (Polynomial.cyclotomic d ℤ) = 1 := by
      apply Finset.prod_eq_one
      intro d hd
      rw [Finset.mem_erase, Finset.mem_erase, Nat.mem_divisors] at hd
      obtain ⟨hdk_ne, hd1_ne, hdk, _⟩ := hd
      have hd_odd : Odd d := odd_of_dvd_odd hk hdk
      have hd_pos : 0 < d := by obtain ⟨j, hj⟩ := hd_odd; omega
      have hd_gt1 : 1 < d := by omega
      have hd_lt : d < k := lt_of_le_of_ne (Nat.le_of_dvd hk_pos hdk) hdk_ne
      exact ih d hd_lt hd_odd hd_gt1
    rw [h1, hrest, mul_one] at hprod
    omega

private lemma eval_cyclotomic_eight_zmod17 (k : ℕ) (hk : Odd k) (hk1 : 1 < k) :
    ((Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) : ℤ) : ZMod 17) =
      ((Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic k ℤ) : ℤ) : ZMod 17) := by
  have hnd2 : ¬ (2 ∣ k) := by
    intro h2; obtain ⟨j, hj⟩ := hk; obtain ⟨t, ht⟩ := h2; omega
  have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two hnd2 ℤ
  have hev := congrArg (Polynomial.eval (-1 : ℤ)) hexp
  rw [Polynomial.expand_eval, Polynomial.eval_mul, show k * 2 = 2 * k by ring] at hev
  rw [eval_neg_one_cyclotomic_odd k hk hk1, mul_one] at hev
  have hneg1sq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  rw [hneg1sq] at hev
  rw [eval_cyclotomic_eight_eq_two]
  have hmap1 := Polynomial.cyclotomic.eval_apply (16 : ℤ) (2 * k) (Int.castRingHom (ZMod 17))
  have hmap2 := Polynomial.cyclotomic.eval_apply (-1 : ℤ) (2 * k) (Int.castRingHom (ZMod 17))
  have h16 : (16 : ZMod 17) = (-1 : ZMod 17) := by decide
  calc ((Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ) : ℤ) : ZMod 17)
      = Polynomial.eval (16 : ZMod 17) (Polynomial.cyclotomic (2 * k) (ZMod 17)) := by
          simpa using hmap1.symm
    _ = Polynomial.eval (-1 : ZMod 17) (Polynomial.cyclotomic (2 * k) (ZMod 17)) := by
          rw [h16]
    _ = ((Polynomial.eval (-1 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ) : ℤ) : ZMod 17) := by
          simpa using hmap2
    _ = ((Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic k ℤ) : ℤ) : ZMod 17) := by
          rw [hev]

private lemma eval_one_cyclotomic_prime_pow_Z {r a : ℕ} (hr : r.Prime) (ha : 1 ≤ a) :
    Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic (r ^ a) ℤ) = (r : ℤ) := by
  induction a with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      have : Fact r.Prime := ⟨hr⟩
      rw [pow_one, Polynomial.cyclotomic_prime]
      simp [Polynomial.eval_geom_sum]
    · have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic hr
        (dvd_pow_self r hn : r ∣ r ^ n) ℤ
      have hev := congrArg (Polynomial.eval (1 : ℤ)) hexp
      rw [Polynomial.expand_eval, one_pow, show r ^ n * r = r ^ (n + 1) by rw [pow_succ]] at hev
      rw [← hev]
      exact ih (by omega)

private lemma sq_mod_512_of_odd (m : ℕ) (hodd : Odd m) :
    ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) % 512 = 289 := by
  obtain ⟨j, rfl⟩ := hodd
  rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hrew : ((((2 * (2 * (r + r) + 1)) ^ 4 + 1) ^ 2 : ℕ) : ℤ) =
        289 + 512 * (17 * (r : ℤ) + 230 * r ^ 2 + 1808 * r ^ 3 + 8976 * r ^ 4 +
          28672 * r ^ 5 + 57344 * r ^ 6 + 65536 * r ^ 7 + 32768 * r ^ 8) := by
      push_cast; ring
    rw [hrew, Int.add_mul_emod_self_left]; norm_num
  · have hrew : ((((2 * (2 * (2 * r + 1) + 1)) ^ 4 + 1) ^ 2 : ℕ) : ℤ) =
        289 + 512 * (3285 + 35019 * (r : ℤ) + 163350 * r ^ 2 + 435504 * r ^ 3 + 725776 * r ^ 4 +
          774144 * r ^ 5 + 516096 * r ^ 6 + 196608 * r ^ 7 + 32768 * r ^ 8) := by
      push_cast; ring
    rw [hrew, Int.add_mul_emod_self_left]; norm_num

private lemma sq_mod_15 (m : ℕ) :
    ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) % 15 = 1 ∨
    ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) % 15 = 4 := by
  have hz : ∀ x : ZMod 15, ((2 * x) ^ 4 + 1) ^ 2 = 1 ∨ ((2 * x) ^ 4 + 1) ^ 2 = 4 := by decide
  rcases hz (m : ZMod 15) with h1 | h4
  · left
    have hd : ((15 : ℕ) : ℤ) ∣ ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h1, sub_self]
    obtain ⟨t, ht⟩ := hd; omega
  · right
    have hd : ((15 : ℕ) : ℤ) ∣ ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) - 4 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h4, sub_self]
    obtain ⟨t, ht⟩ := hd; omega

private lemma p_sq_zmod17_values (m : ℕ) (hm : 100000 < m) (hp : ((2 * m) ^ 4 + 1).Prime) :
    ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ZMod 17) = 1 ∨
    ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ZMod 17) = 4 ∨
    ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ZMod 17) = 8 ∨
    ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ZMod 17) = 9 := by
  have hne0 : (((2 * m) ^ 4 + 1 : ℕ) : ZMod 17) ≠ 0 := by
    intro h0
    have hd : 17 ∣ (2 * m) ^ 4 + 1 := (ZMod.natCast_eq_zero_iff _ 17).mp h0
    have heq := (Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)
    have hbig : 17 < (2 * m) ^ 4 + 1 := by
      have : 2 * 100000 ≤ 2 * m := by omega
      have hpow : (2 * 100000) ^ 4 ≤ (2 * m) ^ 4 := Nat.pow_le_pow_left this 4
      omega
    omega
  have hz : ∀ x : ZMod 17, (2 * x) ^ 4 + 1 ≠ 0 →
      ((2 * x) ^ 4 + 1) ^ 2 = 1 ∨ ((2 * x) ^ 4 + 1) ^ 2 = 4 ∨
      ((2 * x) ^ 4 + 1) ^ 2 = 8 ∨ ((2 * x) ^ 4 + 1) ^ 2 = 9 := by decide
  have hne0' : (2 * (m : ZMod 17)) ^ 4 + 1 ≠ 0 := by simpa using hne0
  simpa using hz (m : ZMod 17) hne0'

private lemma c_mod17_of_not_prime_pow {m k c : ℕ} (hm : 100000 < m)
    (hp : ((2 * m) ^ 4 + 1).Prime) (hk_odd : Odd k) (hk1 : 1 < k)
    (hnotpp : ∀ {r : ℕ}, r.Prime → ∀ e : ℕ, r ^ e ≠ k)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (c : ℤ)) :
    c % 17 = 1 ∨ c % 17 = 2 ∨ c % 17 = 13 ∨ c % 17 = 15 := by
  have hev1 : Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic k ℤ) = 1 :=
    Polynomial.eval_one_cyclotomic_not_prime_pow hnotpp
  have hphi17 : ((Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) : ℤ) : ZMod 17) = 1 := by
    rw [eval_cyclotomic_eight_zmod17 k hk_odd hk1, hev1]; norm_num
  have hmul17 : ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ZMod 17) * (c : ZMod 17) = 1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod 17)) hc
    rw [hphi17] at h
    simpa using h.symm
  have hinv : ∀ a b : ZMod 17, (a = 1 ∨ a = 4 ∨ a = 8 ∨ a = 9) → a * b = 1 →
      b = 1 ∨ b = 2 ∨ b = 13 ∨ b = 15 := by decide
  have hval : (c : ZMod 17) = 1 ∨ (c : ZMod 17) = 2 ∨ (c : ZMod 17) = 13 ∨ (c : ZMod 17) = 15 :=
    hinv _ _ (p_sq_zmod17_values m hm hp) hmul17
  have to_mod : ∀ r : ℕ, r < 17 → (c : ZMod 17) = (r : ZMod 17) → c % 17 = r := by
    intro r hr heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr] at hv
    exact hv
  rcases hval with h | h | h | h
  · exact Or.inl (to_mod 1 (by decide) (by simpa using h))
  · exact Or.inr (Or.inl (to_mod 2 (by decide) (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (to_mod 13 (by decide) (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (to_mod 15 (by decide) (by simpa using h))))

private lemma not_prime_pow_of_two_primes {k l1 l2 : ℕ} (hl1 : l1.Prime) (hl2 : l2.Prime)
    (hne : l1 ≠ l2) (hd1 : l1 ∣ k) (hd2 : l2 ∣ k) :
    ∀ {r : ℕ}, r.Prime → ∀ e : ℕ, r ^ e ≠ k := by
  intro r hr e hre
  have h1 : l1 ∣ r := hl1.dvd_of_dvd_pow (hre ▸ hd1)
  have h2 : l2 ∣ r := hl2.dvd_of_dvd_pow (hre ▸ hd2)
  have eq1 : l1 = r := (Nat.dvd_prime hr).mp h1 |>.resolve_left hl1.ne_one
  have eq2 : l2 = r := (Nat.dvd_prime hr).mp h2 |>.resolve_left hl2.ne_one
  exact hne (eq1.trans eq2.symm)

private lemma not_prime_pow_of_even_card {k : ℕ} (hk1 : 1 < k) (hevc : Even k.primeFactors.card) :
    ∀ {r : ℕ}, r.Prime → ∀ e : ℕ, r ^ e ≠ k := by
  intro r hr e hre
  have he0 : e ≠ 0 := by rintro rfl; simp at hre; omega
  have hpf : (r ^ e).primeFactors = {r} := Nat.primeFactors_pow r he0 ▸ hr.primeFactors
  rw [← hre, hpf, Finset.card_singleton] at hevc
  obtain ⟨j, hj⟩ := hevc
  omega

private lemma crt_7680 {c r512 r15 r7680 : ℤ}
    (h512 : c % 512 = r512) (h15 : c % 15 = r15)
    (hr1 : r7680 % 512 = r512) (hr2 : r7680 % 15 = r15)
    (hr3 : 0 ≤ r7680) (hr4 : r7680 < 7680) :
    c % 7680 = r7680 := by
  have h1 : (512 : ℤ) ∣ c - r7680 := ⟨(c - r7680) / 512, by omega⟩
  have h2 : (15 : ℤ) ∣ c - r7680 := ⟨(c - r7680) / 15, by omega⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have h3 : (7680 : ℤ) ∣ c - r7680 := ⟨239 * a - 7 * b, by linarith⟩
  obtain ⟨t, ht⟩ := h3
  omega

-- Section 3: Order obstructions and Zsigmondy pinning

private lemma orderOf_two_of_dvd_pow_add_one {k q : ℕ} (hk : Odd k) (hq : q.Prime) (hq2 : 2 < q)
    (hdvd : (q : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) :
    ∃ r : ℕ, orderOf (2 : ZMod q) = 8 * r ∧ r ∣ k ∧ Odd r ∧ (2 : ZMod q) ^ (4 * r) = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hpow_neg : (2 : ZMod q) ^ (4 * k) = -1 := by
    have h0 : (((2 : ℤ) ^ (4 * k) + 1 : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
    push_cast at h0
    linear_combination h0
  set d : ℕ := orderOf (2 : ZMod q)
  have hd_dvd8 : d ∣ 8 * k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 8 * k = 4 * k * 2 by ring, pow_mul, hpow_neg]
    norm_num
  have hd_ndvd4 : ¬ (d ∣ 4 * k) := by
    intro hd4
    have h1 : (2 : ZMod q) ^ (4 * k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd4
    rw [hpow_neg] at h1
    have h2z : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination -h1
      simpa [one_add_one_eq_two] using this
    exact h2ne h2z
  obtain ⟨r, hd_eq, hrk⟩ := eight_dvd_of_dvd_eight_mul_not_dvd_four_mul hd_dvd8 hd_ndvd4
  have hr_odd : Odd r := odd_of_dvd_odd hk hrk
  have hr_pos : 0 < r := by obtain ⟨j, hj⟩ := hr_odd; omega
  have h4r_neg : (2 : ZMod q) ^ (4 * r) = -1 := by
    have hsq : ((2 : ZMod q) ^ (4 * r)) ^ 2 = 1 := by
      rw [← pow_mul, show 4 * r * 2 = 8 * r by ring, ← hd_eq]
      exact pow_orderOf_eq_one (2 : ZMod q)
    have hfac : ((2 : ZMod q) ^ (4 * r) - 1) * ((2 : ZMod q) ^ (4 * r) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exfalso
      have hd4r : d ∣ 4 * r := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp h1)
      have hle : d ≤ 4 * r := Nat.le_of_dvd (by omega) hd4r
      omega
    · linear_combination h2
  exact ⟨r, hd_eq, hrk, hr_odd, h4r_neg⟩

private lemma not_dvd_pow_add_one_of_mod_eight_ne_one
    (k q : ℕ) (hk : Odd k) (hq : q.Prime) (hq2 : 2 < q) (h8 : q % 8 ≠ 1) :
    ¬ ((q : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hd_eq, _, _, _⟩ := orderOf_two_of_dvd_pow_add_one hk hq hq2 hdvd
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hd_dvd : orderOf (2 : ZMod q) ∣ q - 1 := orderOf_dvd_of_pow_eq_one hflt
  rw [hd_eq] at hd_dvd
  have h8dvd : 8 ∣ q - 1 := dvd_trans (dvd_mul_right 8 r) hd_dvd
  obtain ⟨t, ht⟩ := h8dvd
  omega

private lemma exists_prime_mod8_ne_one_of_odd_mod8_ne_one :
    ∀ d : ℕ, d % 2 = 1 → d % 8 ≠ 1 → ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q % 8 ≠ 1 ∧ q ∣ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hodd h8
    have hd2 : 2 ≤ d := by omega
    set q := d.minFac
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ d := Nat.minFac_dvd d
    have hq2 : 2 < q := by
      have := hqp.two_le
      have hne2 : q ≠ 2 := by
        intro hq2
        rw [hq2] at hqd
        obtain ⟨t, ht⟩ := hqd; omega
      omega
    by_cases hq8 : q % 8 ≠ 1
    · exact ⟨q, hqp, hq2, hq8, hqd⟩
    · have hq8_eq : q % 8 = 1 := by omega
      obtain ⟨u, hu⟩ := hqd
      have hu_lt : u < d := by nlinarith
      have hu_odd : u % 2 = 1 := by
        have h := congrArg (· % 2) hu
        rw [Nat.mul_mod, show q % 2 = 1 by omega, one_mul, Nat.mod_mod] at h
        omega
      have hu_8 : u % 8 ≠ 1 := by
        intro hu1
        have : (q * u) % 8 = 1 := by rw [Nat.mul_mod, hq8_eq, hu1]
        rw [← hu] at this
        omega
      obtain ⟨r, hrp, hr2, hr8, hru⟩ := ih u hu_lt hu_odd hu_8
      exact ⟨r, hrp, hr2, hr8, dvd_trans hru ⟨q, by rw [hu, mul_comm]⟩⟩

private lemma not_dvd_pow_add_one_of_odd_mod8_ne_one
    (k d : ℕ) (hk : Odd k) (hd_odd : d % 2 = 1) (hd8 : d % 8 ≠ 1) :
    ¬ ((d : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) := by
  intro hdvd
  obtain ⟨q, hqp, hq2, hq8, hqd⟩ := exists_prime_mod8_ne_one_of_odd_mod8_ne_one d hd_odd hd8
  exact not_dvd_pow_add_one_of_mod_eight_ne_one k q hk hqp hq2 hq8
    (dvd_trans (Int.natCast_dvd_natCast.mpr hqd) hdvd)

private lemma not_dvd_pow_add_one_of_powMod_ne
    (k q e u : ℕ) (hk : Odd k) (hq : q.Prime) (hq2 : 2 < q) (hu : Odd u)
    (h4u : 4 * u < 2 ^ 20)
    (hq1 : q - 1 = 2 ^ e * u) (hpow : powMod 2 (4 * u) q ≠ q - 1) :
    ¬ ((q : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hd_eq, _, hr_odd, h4r_neg⟩ := orderOf_two_of_dvd_pow_add_one hk hq hq2 hdvd
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hd_dvd : orderOf (2 : ZMod q) ∣ q - 1 := orderOf_dvd_of_pow_eq_one hflt
  rw [hd_eq, hq1] at hd_dvd
  have hr_dvd_prod : r ∣ 2 ^ e * u := dvd_trans (dvd_mul_left r 8) hd_dvd
  have hcop : Nat.Coprime r (2 ^ e) := by
    have h2r : Nat.Coprime r 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h2; obtain ⟨j, hj⟩ := hr_odd; obtain ⟨t, ht⟩ := h2; omega
    exact h2r.pow_right e
  have hru : r ∣ u := hcop.dvd_of_dvd_mul_left hr_dvd_prod
  obtain ⟨w, hw⟩ := hru
  have hw_odd : Odd w := odd_of_dvd_odd hu ⟨r, by rw [hw, mul_comm]⟩
  have h4u_neg : (2 : ZMod q) ^ (4 * u) = -1 := by
    rw [hw, show 4 * (r * w) = 4 * r * w by ring, pow_mul, h4r_neg, hw_odd.neg_one_pow]
  have hpm : (2 : ZMod q) ^ (4 * u) = ((powMod 2 (4 * u) q : ℕ) : ZMod q) :=
    zmod_pow_of_powMod (by omega) h4u rfl
  have hneg1 : (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have heqZ : ((powMod 2 (4 * u) q : ℕ) : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
    rw [← hpm, h4u_neg, hneg1]
  have hval := congrArg ZMod.val heqZ
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  have hlt1 : powMod 2 (4 * u) q < q := by
    rw [powMod_eq (by omega) h4u]
    exact Nat.mod_lt _ (by omega)
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : q - 1 < q)] at hval
  exact hpow hval

private lemma prime_pow_dvd_k_of_powMod_ne_one
    (k q ℓ e el t : ℕ) (hk : Odd k) (hq : q.Prime) (hq2 : 2 < q)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (he : 1 ≤ e) (hexp : ℓ ^ (e - 1) * t < 2 ^ 20)
    (hq1 : q - 1 = ℓ ^ el * t)
    (hpow : powMod 2 (ℓ ^ (e - 1) * t) q ≠ 1)
    (hdvd : (q : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) :
    ℓ ^ e ∣ k := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hd_eq, hrk, _, _⟩ := orderOf_two_of_dvd_pow_add_one hk hq hq2 hdvd
  set d : ℕ := orderOf (2 : ZMod q)
  have hd_pos : 0 < d := by
    have : 0 < r := by obtain ⟨j, hj⟩ := odd_of_dvd_odd hk hrk; omega
    omega
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hd_dvd_q1 : d ∣ ℓ ^ el * t := by
    rw [← hq1]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have hℓe_dvd_d : ℓ ^ e ∣ d := by
    by_contra hnd
    set a : ℕ := d.factorization ℓ
    set s : ℕ := d / ℓ ^ a
    have hds : ℓ ^ a * s = d := Nat.ordProj_mul_ordCompl_eq_self d ℓ
    have ha_lt : a < e := by
      by_contra hge
      have hale : e ≤ a := not_lt.mp hge
      exact hnd (dvd_trans (Nat.pow_dvd_pow ℓ hale) ⟨s, hds.symm⟩)
    have hnd_s : ¬ (ℓ ∣ s) := Nat.not_dvd_ordCompl hℓ (by omega)
    have hcop_s : Nat.Coprime s (ℓ ^ el) := ((hℓ.coprime_iff_not_dvd.mpr hnd_s).symm).pow_right el
    have hs_dvd : s ∣ t := hcop_s.dvd_of_dvd_mul_left (dvd_trans ⟨ℓ ^ a, by rw [← hds, mul_comm]⟩ hd_dvd_q1)
    have ha_dvd : ℓ ^ a ∣ ℓ ^ (e - 1) := Nat.pow_dvd_pow ℓ (by omega)
    have hd_dvd_exp : d ∣ ℓ ^ (e - 1) * t := by
      rw [← hds]; exact Nat.mul_dvd_mul ha_dvd hs_dvd
    have hpow1 : (2 : ZMod q) ^ (ℓ ^ (e - 1) * t) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hd_dvd_exp
    have hpm : (2 : ZMod q) ^ (ℓ ^ (e - 1) * t) = ((powMod 2 (ℓ ^ (e - 1) * t) q : ℕ) : ZMod q) :=
      zmod_pow_of_powMod (by omega) hexp rfl
    have heqZ : ((powMod 2 (ℓ ^ (e - 1) * t) q : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [← hpm, hpow1, Nat.cast_one]
    have hval := congrArg ZMod.val heqZ
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    have hlt1 : powMod 2 (ℓ ^ (e - 1) * t) q < q := by
      rw [powMod_eq (by omega) hexp]
      exact Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : 1 < q)] at hval
    exact hpow hval
  have hcop8 : Nat.Coprime (ℓ ^ e) 8 := by
    have h1 : Nat.Coprime ℓ 2 :=
      hℓ.coprime_iff_not_dvd.mpr (fun h => hℓ2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hℓ.ne_one))
    exact (h1.pow_left e).pow_right 3
  have hℓe_dvd_8r : ℓ ^ e ∣ 8 * r := by rwa [← hd_eq]
  exact dvd_trans (hcop8.dvd_of_dvd_mul_left hℓe_dvd_8r) hrk

private lemma eq_prime_pow_of_prime_dvd {q : ℕ} (hq : q.Prime) :
    ∀ u : ℕ, 0 < u → (∀ t : ℕ, t.Prime → t ∣ u → t = q) → ∃ a : ℕ, u = q ^ a := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu_pos hall
    by_cases hu1 : u = 1
    · exact ⟨0, by simp [hu1]⟩
    · set t : ℕ := u.minFac
      have ht_prime : t.Prime := Nat.minFac_prime hu1
      have ht_dvd : t ∣ u := Nat.minFac_dvd u
      have htq : t = q := hall t ht_prime ht_dvd
      have hqu : q ∣ u := htq ▸ ht_dvd
      obtain ⟨v, hv⟩ := hqu
      have hv_pos : 0 < v := by
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · simp at hv; omega
        · exact hpos
      have hv_lt : v < u := by have hq2 : 2 ≤ q := hq.two_le; nlinarith
      obtain ⟨a, ha⟩ := ih v hv_lt hv_pos (fun s hs hsv => hall s hs (dvd_trans hsv ⟨q, by rw [hv, mul_comm]⟩))
      exact ⟨a + 1, by rw [hv, ha, pow_succ, mul_comm]⟩

private lemma prime_dvd_cyclotomic_imp_eq_mul_pow
    (k q r : ℕ) (hk : Odd k) (hq : q.Prime) (hq2 : 2 < q)
    (h4r : 4 * r < 2 ^ 20)
    (hrk : r ∣ k) (hpow : powMod 2 (4 * r) q = q - 1)
    (hdvd : (q : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ)) :
    ∃ a : ℕ, k = r * q ^ a := by
  have : Fact q.Prime := ⟨hq⟩
  have hk_pos : 0 < k := by obtain ⟨w, hw⟩ := hk; omega
  obtain ⟨u, hu⟩ := hrk
  have hu_odd : Odd u := odd_of_dvd_odd hk ⟨r, by rw [hu, mul_comm]⟩
  have hu_pos : 0 < u := by obtain ⟨j, hj⟩ := hu_odd; omega
  have hr_odd : Odd r := odd_of_dvd_odd hk ⟨u, hu⟩
  have hr_pos : 0 < r := by obtain ⟨j, hj⟩ := hr_odd; omega
  have h4r_neg : (2 : ZMod q) ^ (4 * r) = -1 := by
    have hpm := zmod_pow_of_powMod (by omega) h4r hpow
    have hneg1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, Nat.cast_one, zero_sub]
    simpa [hneg1] using hpm
  have hall : ∀ t : ℕ, t.Prime → t ∣ u → t = q := by
    intro t ht htu
    obtain ⟨v, hv⟩ := htu
    have ht_odd : Odd t := odd_of_dvd_odd hu_odd ⟨v, hv⟩
    have hv_odd : Odd v := odd_of_dvd_odd hu_odd ⟨t, by rw [hv, mul_comm]⟩
    obtain ⟨j, hj⟩ := ht_odd
    set k' : ℕ := r * v
    have hk_eq : k = k' * t := by rw [hu, hv]; ring
    have hk'_odd : Odd k' := hr_odd.mul hv_odd
    have hk'_pos : 0 < k' := by obtain ⟨w, hw⟩ := hk'_odd; omega
    have hsub : k'.divisors ⊆ k.divisors := by
      intro s hs; rw [Nat.mem_divisors] at hs ⊢
      exact ⟨dvd_trans hs.1 ⟨t, hk_eq⟩, by omega⟩
    have hprod_k := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) k hk
    have hprod_k' := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) k' hk'_odd
    have hsplit :
        (∏ s ∈ k.divisors \ k'.divisors, Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * s) ℤ)) *
          (∏ s ∈ k'.divisors, Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * s) ℤ)) =
        (2 : ℤ) ^ (4 * k) + 1 := by
      rw [Finset.prod_sdiff hsub, hprod_k]
    rw [hprod_k'] at hsplit
    have halt : ((2 : ℤ) ^ (4 * k') + 1) * altSum ((2 : ℤ) ^ (4 * k')) j = (2 : ℤ) ^ (4 * k) + 1 := by
      rw [mul_altSum, ← pow_mul, ← hj, show 4 * k' * t = 4 * (k' * t) by ring, ← hk_eq]
    rw [← halt, mul_comm ((2 : ℤ) ^ (4 * k') + 1)] at hsplit
    have hne : (2 : ℤ) ^ (4 * k') + 1 ≠ 0 := by positivity
    have heq_alt :
        ∏ s ∈ k.divisors \ k'.divisors, Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * s) ℤ) =
          altSum ((2 : ℤ) ^ (4 * k')) j :=
      mul_right_cancel₀ hne hsplit
    have hmem : k ∈ k.divisors \ k'.divisors := by
      rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨dvd_refl k, by omega⟩, ?_⟩
      rintro ⟨hkk', _⟩
      have ht2 : 2 ≤ t := ht.two_le
      have hle : k ≤ k' := Nat.le_of_dvd hk'_pos hkk'
      rw [hk_eq] at hle; nlinarith
    have hq_dvd_alt : (q : ℤ) ∣ altSum ((2 : ℤ) ^ (4 * k')) j :=
      dvd_trans hdvd (heq_alt ▸ Finset.dvd_prod_of_mem _ hmem)
    have h0 : (altSum ((2 : ℤ) ^ (4 * k')) j : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd_alt
    have h4k'_neg : (((2 : ℤ) ^ (4 * k') : ℤ) : ZMod q) = -1 := by
      push_cast
      rw [show 4 * k' = 4 * r * v by simp [k']; ring, pow_mul, h4r_neg, hv_odd.neg_one_pow]
    rw [altSum_cast_zmod _ h4k'_neg j, ← hj] at h0
    have hqt : q ∣ t := (ZMod.natCast_eq_zero_iff t q).mp h0
    exact ((Nat.dvd_prime ht).mp hqt |>.resolve_left hq.ne_one).symm
  obtain ⟨a, ha⟩ := eq_prime_pow_of_prime_dvd hq u hu_pos hall
  exact ⟨a, by rw [hu, ha]⟩

-- Section 4: r^4-adic obstruction and ZMod cyclotomic evaluation helpers

private lemma c_eq_phi_zmod_rpow {m k c r e : ℕ} (hr : r.Prime) (he : e ≤ 4)
    (hrk : r ∣ k) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (c : ℤ)) :
    ((Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) : ℤ) : ZMod (r ^ e)) =
      (c : ZMod (r ^ e)) := by
  have hrm : r ∣ m := hr.dvd_of_dvd_pow (dvd_trans hrk hk_dvd)
  obtain ⟨u, rfl⟩ := hrm
  have hre : (r ^ e : ℕ) ∣ (r ^ 4 : ℕ) := Nat.pow_dvd_pow r he
  have hp1 : (((2 * (r * u)) ^ 4 + 1 : ℕ) : ZMod (r ^ e)) = 1 := by
    have hd : r ^ e ∣ (2 * (r * u)) ^ 4 := dvd_trans hre ⟨16 * u ^ 4, by ring⟩
    have h0 : (((2 * (r * u)) ^ 4 : ℕ) : ZMod (r ^ e)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, h0, Nat.cast_one, zero_add]
  have hcast := congrArg (fun z : ℤ => (z : ZMod (r ^ e))) hc
  rw [hcast]
  push_cast
  have hsq : ((((2 * (r * u)) ^ 4 + 1 : ℕ) : ZMod (r ^ e))) ^ 2 = 1 := by rw [hp1]; norm_num
  simpa [sq] using congrArg (· * (c : ZMod (r ^ e))) hsq

private lemma eval_cyclotomic_8_zmod {M : ℕ} (a : ZMod M) :
    Polynomial.eval a (Polynomial.cyclotomic 8 (ZMod M)) = a ^ 4 + 1 := by
  have h1 : Polynomial.expand (ZMod M) 2 (Polynomial.cyclotomic 4 (ZMod M)) =
      Polynomial.cyclotomic 8 (ZMod M) := by
    simpa using Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 4) (ZMod M)
  have h2 : Polynomial.expand (ZMod M) 2 (Polynomial.cyclotomic 2 (ZMod M)) =
      Polynomial.cyclotomic 4 (ZMod M) := by
    simpa using Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 2) (ZMod M)
  rw [← h1, Polynomial.expand_eval, ← h2, Polynomial.expand_eval, Polynomial.cyclotomic_two]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  ring

private lemma eval_cyclotomic_expand_dvd_zmod {M n p : ℕ} (hp : p.Prime) (hd : p ∣ n) (a : ZMod M) :
    Polynomial.eval a (Polynomial.cyclotomic (n * p) (ZMod M)) =
      Polynomial.eval (a ^ p) (Polynomial.cyclotomic n (ZMod M)) := by
  have h := congrArg (Polynomial.eval a) (Polynomial.cyclotomic_expand_eq_cyclotomic hp hd (ZMod M))
  simpa [Polynomial.expand_eval] using h.symm

private lemma eval_cyclotomic_expand_ndvd_zmod {M n p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ n) (a : ZMod M) :
    Polynomial.eval a (Polynomial.cyclotomic (n * p) (ZMod M)) *
      Polynomial.eval a (Polynomial.cyclotomic n (ZMod M)) =
      Polynomial.eval (a ^ p) (Polynomial.cyclotomic n (ZMod M)) := by
  have h := congrArg (Polynomial.eval a) (Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hnd (ZMod M))
  simpa [Polynomial.expand_eval, Polynomial.eval_mul] using h.symm

private lemma eval_cyclotomic_zmod_cast (M n : ℕ) (a : ℤ) :
    ((Polynomial.eval a (Polynomial.cyclotomic n ℤ) : ℤ) : ZMod M) =
      Polynomial.eval (a : ZMod M) (Polynomial.cyclotomic n (ZMod M)) := by
  simpa using (Polynomial.cyclotomic.eval_apply a n (Int.castRingHom (ZMod M))).symm

private lemma eval_cyclotomic_8_1p_zmod {M p1 : ℕ} (hp1 : p1.Prime) (hnd1 : ¬ p1 ∣ 8) (x : ZMod M) :
    Polynomial.eval x (Polynomial.cyclotomic (8 * p1) (ZMod M)) * (x ^ 4 + 1) =
      x ^ (4 * p1) + 1 := by
  have h := eval_cyclotomic_expand_ndvd_zmod hp1 hnd1 x
  rw [eval_cyclotomic_8_zmod, eval_cyclotomic_8_zmod, ← pow_mul, mul_comm p1 4] at h
  exact h

private lemma eval_cyclotomic_8_2p_zmod {M p1 p2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hnd1 : ¬ p1 ∣ 8) (hnd2 : ¬ p2 ∣ 8 * p1) (x : ZMod M) :
    Polynomial.eval x (Polynomial.cyclotomic (8 * (p1 * p2)) (ZMod M)) *
      (x ^ (4 * p1) + 1) * (x ^ (4 * p2) + 1) =
      (x ^ (4 * (p1 * p2)) + 1) * (x ^ 4 + 1) := by
  have h1 := eval_cyclotomic_expand_ndvd_zmod hp2 hnd2 x
  rw [show 8 * p1 * p2 = 8 * (p1 * p2) by ring] at h1
  have h2 := eval_cyclotomic_8_1p_zmod hp1 hnd1 x
  have h3 := eval_cyclotomic_8_1p_zmod hp1 hnd1 (x ^ p2)
  rw [← pow_mul, ← pow_mul, show p2 * 4 = 4 * p2 by ring, show p2 * (4 * p1) = 4 * (p1 * p2) by ring] at h3
  set A := Polynomial.eval x (Polynomial.cyclotomic (8 * (p1 * p2)) (ZMod M))
  set B := Polynomial.eval x (Polynomial.cyclotomic (8 * p1) (ZMod M))
  set C := Polynomial.eval (x ^ p2) (Polynomial.cyclotomic (8 * p1) (ZMod M))
  calc A * (x ^ (4 * p1) + 1) * (x ^ (4 * p2) + 1)
      = A * (B * (x ^ 4 + 1)) * (x ^ (4 * p2) + 1) := by rw [← h2]
    _ = (A * B) * (x ^ (4 * p2) + 1) * (x ^ 4 + 1) := by ring
    _ = C * (x ^ (4 * p2) + 1) * (x ^ 4 + 1) := by rw [h1]
    _ = (x ^ (4 * (p1 * p2)) + 1) * (x ^ 4 + 1) := by rw [h3]

private lemma eval_cyclotomic_8_3p_zmod {M p1 p2 p3 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hnd1 : ¬ p1 ∣ 8) (hnd2 : ¬ p2 ∣ 8 * p1) (hnd3 : ¬ p3 ∣ 8 * (p1 * p2)) (x : ZMod M) :
    Polynomial.eval x (Polynomial.cyclotomic (8 * (p1 * p2 * p3)) (ZMod M)) *
      (x ^ (4 * (p1 * p2)) + 1) * (x ^ (4 * (p1 * p3)) + 1) * (x ^ (4 * (p2 * p3)) + 1) * (x ^ 4 + 1) =
      (x ^ (4 * (p1 * p2 * p3)) + 1) * (x ^ (4 * p1) + 1) * (x ^ (4 * p2) + 1) * (x ^ (4 * p3) + 1) := by
  have h1 := eval_cyclotomic_expand_ndvd_zmod hp3 hnd3 x
  rw [show 8 * (p1 * p2) * p3 = 8 * (p1 * p2 * p3) by ring] at h1
  have h2 := eval_cyclotomic_8_2p_zmod hp1 hp2 hnd1 hnd2 x
  have h3 := eval_cyclotomic_8_2p_zmod hp1 hp2 hnd1 hnd2 (x ^ p3)
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    show p3 * 4 = 4 * p3 by ring,
    show p3 * (4 * p1) = 4 * (p1 * p3) by ring,
    show p3 * (4 * p2) = 4 * (p2 * p3) by ring,
    show p3 * (4 * (p1 * p2)) = 4 * (p1 * p2 * p3) by ring] at h3
  set A := Polynomial.eval x (Polynomial.cyclotomic (8 * (p1 * p2 * p3)) (ZMod M))
  set B := Polynomial.eval x (Polynomial.cyclotomic (8 * (p1 * p2)) (ZMod M))
  set C := Polynomial.eval (x ^ p3) (Polynomial.cyclotomic (8 * (p1 * p2)) (ZMod M))
  have hlhs :
      A * (x ^ (4 * (p1 * p2)) + 1) * (x ^ (4 * (p1 * p3)) + 1) * (x ^ (4 * (p2 * p3)) + 1) * (x ^ 4 + 1) =
      A * ((x ^ (4 * (p1 * p2)) + 1) * (x ^ 4 + 1)) * (x ^ (4 * (p1 * p3)) + 1) * (x ^ (4 * (p2 * p3)) + 1) := by ring
  rw [hlhs, ← h2]
  calc A * (B * (x ^ (4 * p1) + 1) * (x ^ (4 * p2) + 1)) * (x ^ (4 * (p1 * p3)) + 1) * (x ^ (4 * (p2 * p3)) + 1)
      = (A * B) * (x ^ (4 * (p1 * p3)) + 1) * (x ^ (4 * (p2 * p3)) + 1) * (x ^ (4 * p1) + 1) * (x ^ (4 * p2) + 1) := by ring
    _ = C * (x ^ (4 * (p1 * p3)) + 1) * (x ^ (4 * (p2 * p3)) + 1) * (x ^ (4 * p1) + 1) * (x ^ (4 * p2) + 1) := by rw [h1]
    _ = ((x ^ (4 * (p1 * p2 * p3)) + 1) * (x ^ (4 * p3) + 1)) * (x ^ (4 * p1) + 1) * (x ^ (4 * p2) + 1) := by rw [h3]
    _ = (x ^ (4 * (p1 * p2 * p3)) + 1) * (x ^ (4 * p1) + 1) * (x ^ (4 * p2) + 1) * (x ^ (4 * p3) + 1) := by ring

private lemma pow_mod_of_pow_eq_one {M : ℕ} {a : ZMod M} {per : ℕ} (_hper : 0 < per)
    (h1 : a ^ per = 1) (e : ℕ) : a ^ e = a ^ (e % per) := by
  conv_lhs => rw [← Nat.div_add_mod e per, pow_add, pow_mul, h1, one_pow, one_mul]

private lemma eval_cyclotomic_mul_prime_pow_zmod {M n q : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ n)
    (a : ZMod M) :
    ∀ t : ℕ,
      Polynomial.eval a (Polynomial.cyclotomic (n * q ^ (t + 1)) (ZMod M)) *
        Polynomial.eval (a ^ (q ^ t)) (Polynomial.cyclotomic n (ZMod M)) =
        Polynomial.eval (a ^ (q ^ (t + 1))) (Polynomial.cyclotomic n (ZMod M))
  | 0 => by
    simp only [zero_add, pow_zero, pow_one]
    exact eval_cyclotomic_expand_ndvd_zmod hq hnd a
  | t + 1 => by
    have hd : q ∣ n * q ^ (t + 1) := dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) n
    have hstep := eval_cyclotomic_expand_dvd_zmod hq hd a
    rw [show n * q ^ (t + 1) * q = n * q ^ (t + 2) by ring] at hstep
    rw [hstep]
    have ih := eval_cyclotomic_mul_prime_pow_zmod hq hnd (a ^ q) t
    simpa [← pow_mul, pow_succ'] using ih

private lemma kill_ge1_of_base_fixed {r e rk q a : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hr8 : r % 8 ≠ 1)
    (hq : q.Prime) (hnd : ¬ q ∣ 8 * rk) (hrk_odd : Odd rk) (ha : 1 ≤ a)
    (heq : ((Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * (rk * q ^ a)) ℤ) : ℤ) : ZMod (r ^ e)) =
      (q : ZMod (r ^ e)))
    (hfix : (2 : ZMod (r ^ e)) ^ q = 2)
    (hne1 : (q : ZMod (r ^ e)) ≠ 1) : False := by
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
  have hpow_fix : ∀ j : ℕ, (2 : ZMod (r ^ e)) ^ (q ^ j) = 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, hfix]
  have hmul := eval_cyclotomic_mul_prime_pow_zmod hq hnd (2 : ZMod (r ^ e)) t
  rw [hpow_fix t, hpow_fix (t + 1)] at hmul
  rw [show 8 * rk * q ^ (t + 1) = 8 * (rk * q ^ (t + 1)) by ring] at hmul
  have hcast_lhs : Polynomial.eval (2 : ZMod (r ^ e)) (Polynomial.cyclotomic (8 * (rk * q ^ (t + 1))) (ZMod (r ^ e))) =
      ((Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * (rk * q ^ (t + 1))) ℤ) : ℤ) : ZMod (r ^ e)) := by
    simpa using (eval_cyclotomic_zmod_cast (r ^ e) (8 * (rk * q ^ (t + 1))) 2).symm
  rw [hcast_lhs, heq] at hmul
  have hphi_cast : Polynomial.eval (2 : ZMod (r ^ e)) (Polynomial.cyclotomic (8 * rk) (ZMod (r ^ e))) =
      ((Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * rk) ℤ) : ℤ) : ZMod (r ^ e)) := by
    simpa using (eval_cyclotomic_zmod_cast (r ^ e) (8 * rk) 2).symm
  rw [hphi_cast] at hmul
  set v : ℤ := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * rk) ℤ)
  have hr_ndvd : ¬ ((r : ℤ) ∣ v) := fun hd =>
    not_dvd_pow_add_one_of_mod_eight_ne_one rk r hrk_odd hr hr2 hr8
      (dvd_trans hd (eval_cyclotomic_eight_dvd_pow_add_one rk hrk_odd))
  have hcop : Nat.Coprime v.natAbs (r ^ e) := by
    have h1 : Nat.Coprime v.natAbs r := by
      rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
      intro h; exact hr_ndvd (Int.natCast_dvd.mpr h)
    exact h1.pow_right e
  have hunit : IsUnit (v : ZMod (r ^ e)) := by
    have hu : IsUnit ((v.natAbs : ℕ) : ZMod (r ^ e)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    rcases Int.natAbs_eq v with h | h
    · rw [h]; simpa using hu
    · rw [h]; simpa using hu.neg
  have hq1 : (q : ZMod (r ^ e)) = 1 := hunit.mul_right_cancel (by simpa [one_mul] using hmul)
  exact hne1 hq1

private lemma kill_ge1_of_cube_fixed {r e k0 q a : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hr8 : r % 8 ≠ 1)
    (hq : q.Prime) (hnd : ¬ q ∣ 8 * (3 * k0)) (hk0_odd : Odd k0) (h3k0 : 3 ∣ k0) (ha : 1 ≤ a)
    (heq : ((Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * (3 * k0 * q ^ a)) ℤ) : ℤ) : ZMod (r ^ e)) =
      (q : ZMod (r ^ e)))
    (hfix : ((2 : ZMod (r ^ e)) ^ 3) ^ q = (2 : ZMod (r ^ e)) ^ 3)
    (hne1 : (q : ZMod (r ^ e)) ≠ 1) : False := by
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
  have hpow_fix : ∀ j : ℕ, ((2 : ZMod (r ^ e)) ^ 3) ^ (q ^ j) = (2 : ZMod (r ^ e)) ^ 3 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ q j, pow_mul, ih, hfix]
  have h3dvd : 3 ∣ 8 * k0 := dvd_mul_of_dvd_right h3k0 8
  have hmul := eval_cyclotomic_mul_prime_pow_zmod hq hnd (2 : ZMod (r ^ e)) t
  rw [show 8 * (3 * k0) = 8 * k0 * 3 by ring] at hmul
  rw [eval_cyclotomic_expand_dvd_zmod (by norm_num : Nat.Prime 3) h3dvd,
    eval_cyclotomic_expand_dvd_zmod (by norm_num : Nat.Prime 3) h3dvd] at hmul
  rw [← pow_mul, ← pow_mul, mul_comm (q ^ t) 3, mul_comm (q ^ (t + 1)) 3, pow_mul, pow_mul] at hmul
  rw [hpow_fix t, hpow_fix (t + 1)] at hmul
  rw [← eval_cyclotomic_expand_dvd_zmod (by norm_num : Nat.Prime 3) h3dvd (2 : ZMod (r ^ e))] at hmul
  rw [show 8 * k0 * 3 * q ^ (t + 1) = 8 * (3 * k0 * q ^ (t + 1)) by ring] at hmul
  rw [show 8 * k0 * 3 = 8 * (3 * k0) by ring] at hmul
  have hcast_lhs : Polynomial.eval (2 : ZMod (r ^ e)) (Polynomial.cyclotomic (8 * (3 * k0 * q ^ (t + 1))) (ZMod (r ^ e))) =
      ((Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * (3 * k0 * q ^ (t + 1))) ℤ) : ℤ) : ZMod (r ^ e)) := by
    simpa using (eval_cyclotomic_zmod_cast (r ^ e) (8 * (3 * k0 * q ^ (t + 1))) 2).symm
  rw [hcast_lhs, heq] at hmul
  have hphi_cast : Polynomial.eval (2 : ZMod (r ^ e)) (Polynomial.cyclotomic (8 * (3 * k0)) (ZMod (r ^ e))) =
      ((Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * (3 * k0)) ℤ) : ℤ) : ZMod (r ^ e)) := by
    simpa using (eval_cyclotomic_zmod_cast (r ^ e) (8 * (3 * k0)) 2).symm
  rw [hphi_cast] at hmul
  set v : ℤ := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * (3 * k0)) ℤ)
  have h3k0_odd : Odd (3 * k0) := (by decide : Odd 3).mul hk0_odd
  have hr_ndvd : ¬ ((r : ℤ) ∣ v) := fun hd =>
    not_dvd_pow_add_one_of_mod_eight_ne_one (3 * k0) r h3k0_odd hr hr2 hr8
      (dvd_trans hd (eval_cyclotomic_eight_dvd_pow_add_one (3 * k0) h3k0_odd))
  have hcop : Nat.Coprime v.natAbs (r ^ e) := by
    have h1 : Nat.Coprime v.natAbs r := by
      rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
      intro h; exact hr_ndvd (Int.natCast_dvd.mpr h)
    exact h1.pow_right e
  have hunit : IsUnit (v : ZMod (r ^ e)) := by
    have hu : IsUnit ((v.natAbs : ℕ) : ZMod (r ^ e)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    rcases Int.natAbs_eq v with h | h
    · rw [h]; simpa using hu
    · rw [h]; simpa using hu.neg
  have hq1 : (q : ZMod (r ^ e)) = 1 := hunit.mul_right_cancel (by simpa [one_mul] using hmul)
  exact hne1 hq1

private lemma primeFactors_card_mul_prime {r q : ℕ} (hr_pos : 0 < r) (hq : q.Prime) (hnd : ¬ q ∣ r) :
    (r * q).primeFactors.card = r.primeFactors.card + 1 := by
  have hpf : (r * q).primeFactors = insert q r.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert]
    constructor
    · rintro ⟨hp, hprq, _⟩
      rcases hp.dvd_mul.mp hprq with h1 | h2
      · exact Or.inr ⟨hp, h1, by omega⟩
      · exact Or.inl ((Nat.dvd_prime hq).mp h2 |>.resolve_left hp.ne_one)
    · rintro (hpq | ⟨hp, hpr, _⟩)
      · subst hpq
        exact ⟨hq, dvd_mul_left _ _, Nat.mul_ne_zero (by omega) hq.ne_zero⟩
      · exact ⟨hp, dvd_mul_of_dvd_left hpr q, Nat.mul_ne_zero (by omega) hq.ne_zero⟩
  have hq_nm : q ∉ r.primeFactors := by
    simp only [Nat.mem_primeFactors, not_and]; intro _ h _; exact hnd h
  rw [hpf, Finset.card_insert_of_notMem hq_nm]

private lemma card_pf_1p {p1 : ℕ} (h1 : p1.Prime) : p1.primeFactors.card = 1 := by
  rw [h1.primeFactors, Finset.card_singleton]

private lemma card_pf_2p {p1 p2 : ℕ} (h1 : p1.Prime) (h2 : p2.Prime) (hnd : ¬ p2 ∣ p1) :
    (p1 * p2).primeFactors.card = 2 := by
  rw [primeFactors_card_mul_prime h1.pos h2 hnd, card_pf_1p h1]

private lemma card_pf_3p {p1 p2 p3 : ℕ} (h1 : p1.Prime) (h2 : p2.Prime) (h3 : p3.Prime)
    (hnd2 : ¬ p2 ∣ p1) (hnd3 : ¬ p3 ∣ p1 * p2) :
    (p1 * p2 * p3).primeFactors.card = 3 := by
  rw [primeFactors_card_mul_prime (Nat.mul_pos h1.pos h2.pos) h3 hnd3, card_pf_2p h1 h2 hnd2]

private lemma a_eq_zero_of_sqfree_parity {k rk q a : ℕ}
    (hq : q.Prime) (hrk_pos : 0 < rk) (hnd : ¬ q ∣ rk)
    (hsq : Squarefree k) (hk_eq : k = rk * q ^ a)
    (hpar : Even k.primeFactors.card ↔ Even rk.primeFactors.card) : a = 0 := by
  by_cases ha0 : a = 0
  · exact ha0
  · by_cases ha1 : a = 1
    · exfalso
      subst ha1
      rw [pow_one] at hk_eq
      rw [hk_eq, primeFactors_card_mul_prime hrk_pos hq hnd] at hpar
      have : ¬ (Even (rk.primeFactors.card + 1) ↔ Even rk.primeFactors.card) := by
        intro h
        rcases Nat.even_or_odd rk.primeFactors.card with ⟨j, hj⟩ | ⟨j, hj⟩
        · obtain ⟨s, hs⟩ := h.mpr ⟨j, hj⟩; omega
        · obtain ⟨s, hs⟩ := h.mp ⟨j + 1, by omega⟩; omega
      exact this hpar
    · exfalso
      have hq2 : q * q ∣ k := by
        rw [hk_eq]
        exact dvd_mul_of_dvd_right (by rw [← sq]; exact Nat.pow_dvd_pow q (by omega)) rk
      exact not_squarefree_of_prime_sq_dvd hq hq2 hsq

private lemma a_eq_one_of_sqfree_opp_parity {k rk q a : ℕ}
    (hq : q.Prime) (hrk_pos : 0 < rk) (hnd : ¬ q ∣ rk)
    (hsq : Squarefree k) (hk_eq : k = rk * q ^ a)
    (hpar : Even k.primeFactors.card ↔ ¬ Even rk.primeFactors.card) : a = 1 := by
  by_cases ha0 : a = 0
  · exfalso
    subst ha0
    simp only [pow_zero, mul_one] at hk_eq
    subst hk_eq
    tauto
  · by_cases ha1 : a = 1
    · exact ha1
    · exfalso
      have hq2 : q * q ∣ k := by
        rw [hk_eq]
        exact dvd_mul_of_dvd_right (by rw [← sq]; exact Nat.pow_dvd_pow q (by omega)) rk
      exact not_squarefree_of_prime_sq_dvd hq hq2 hsq

-- Section 5: Decidable certificate table for all 754 candidates in [35569, 1000000)

private inductive Cert
  | mod8 (d : ℕ)
  | powModKill (q e u steps : ℕ)
  | kill17 (q l el t stepsQ stepsL : ℕ)
  | mod17Even
  | sqfree (q l el t stepsQ stepsL : ℕ)
  | mod17Two (q1 l1 el1 t1 sq1 sl1 q2 l2 el2 t2 sq2 sl2 : ℕ)
  | surv

private def isSurvivor (c : ℕ) : Bool :=
  c == 58081 || c == 631249 ||
  c == 116689 || c == 147409 || c == 150769 || c == 216289 || c == 234721 ||
  c == 304081 || c == 334561 || c == 368881 || c == 377809 || c == 439009 ||
  c == 539089 || c == 572881 || c == 596209

private def checkCert (br c : ℕ) : Cert → Bool
  | Cert.mod8 d =>
    decide (c % d = 0 ∧ d % 2 = 1 ∧ d % 8 ≠ 1)
  | Cert.powModKill q e u steps =>
    isPrime6 q steps &&
    decide (c % q = 0 ∧ 2 < q ∧ u % 2 = 1 ∧ 4 * u < 2 ^ 20 ∧
      q - 1 = 2 ^ e * u ∧ powMod 2 (4 * u) q ≠ q - 1)
  | Cert.kill17 q l el t stepsQ stepsL =>
    isPrime6 q stepsQ && isPrime6 l stepsL &&
    decide (c % 17 = 0 ∧ c % q = 0 ∧ 2 < q ∧ l ≠ 2 ∧ l ≠ 17 ∧
      t < 2 ^ 20 ∧ q - 1 = l ^ el * t ∧ powMod 2 t q ≠ 1)
  | Cert.mod17Even =>
    decide (br = 0 ∧ c % 17 ≠ 1 ∧ c % 17 ≠ 2 ∧ c % 17 ≠ 13 ∧ c % 17 ≠ 15)
  | Cert.sqfree q l el t stepsQ stepsL =>
    isPrime6 q stepsQ && isPrime6 l stepsL &&
    decide ((br = 0 ∨ br = 1) ∧ c % q = 0 ∧ 2 < q ∧ l ≠ 2 ∧
      l * t < 2 ^ 20 ∧ q - 1 = l ^ el * t ∧ powMod 2 (l * t) q ≠ 1)
  | Cert.mod17Two q1 l1 el1 t1 sq1 sl1 q2 l2 el2 t2 sq2 sl2 =>
    isPrime6 q1 sq1 && isPrime6 l1 sl1 && isPrime6 q2 sq2 && isPrime6 l2 sl2 &&
    decide (c % 17 ≠ 1 ∧ c % 17 ≠ 2 ∧ c % 17 ≠ 13 ∧ c % 17 ≠ 15 ∧
      c % q1 = 0 ∧ 2 < q1 ∧ l1 ≠ 2 ∧ t1 < 2 ^ 20 ∧ q1 - 1 = l1 ^ el1 * t1 ∧ powMod 2 t1 q1 ≠ 1 ∧
      c % q2 = 0 ∧ 2 < q2 ∧ l2 ≠ 2 ∧ t2 < 2 ^ 20 ∧ q2 - 1 = l2 ^ el2 * t2 ∧ powMod 2 t2 q2 ≠ 1 ∧
      l1 ≠ l2)
  | Cert.surv => isSurvivor c

private def checkCertListAux (r7680 br : ℕ) : ℕ → List Cert → Bool
  | _, [] => true
  | q, cert :: rest => checkCert br (r7680 + 7680 * q) cert && checkCertListAux r7680 br (q + 1) rest

private def checkCertList (r7680 qMin br : ℕ) (ls : List Cert) : Bool :=
  checkCertListAux r7680 br qMin ls

private lemma checkCertListAux_spec (r7680 br : ℕ) :
    ∀ (ls : List Cert) (q i : ℕ), checkCertListAux r7680 br q ls = true → i < ls.length →
      checkCert br (r7680 + 7680 * (q + i)) (ls.getD i Cert.surv) = true
  | [], _, _, _, hi => by simp at hi
  | cert :: rest, q, 0, h, _ => by
    simp only [checkCertListAux, Bool.and_eq_true] at h
    simpa using h.1
  | cert :: rest, q, i + 1, h, hi => by
    simp only [checkCertListAux, Bool.and_eq_true] at h
    have ih := checkCertListAux_spec r7680 br rest (q + 1) i h.2 (by simpa using hi)
    simpa [show q + 1 + i = q + (i + 1) by omega] using ih

private lemma elim_of_checkCert {m k c br : ℕ} (hm : 100000 < m)
    (hp : ((2 * m) ^ 4 + 1).Prime) (hk_odd : Odd k) (hk1 : 1 < k)
    (hbr : (br = 0 → Squarefree k ∧ Even k.primeFactors.card) ∧
           (br = 1 → Squarefree k ∧ ¬ Even k.primeFactors.card))
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (c : ℤ))
    (hc_dvd_pow : (c : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1)
    (cert : Cert) (hok : checkCert br c cert = true) :
    isSurvivor c = true := by
  cases cert with
  | mod8 d =>
    unfold checkCert at hok
    obtain ⟨hcd, hodd, h8⟩ := of_decide_eq_true hok
    have hd_dvd : (d : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hcd)) hc_dvd_pow
    exact False.elim (not_dvd_pow_add_one_of_odd_mod8_ne_one k d hk_odd hodd h8 hd_dvd)
  | powModKill q e u steps =>
    unfold checkCert at hok
    rw [Bool.and_eq_true] at hok
    have hqp : q.Prime := prime_of_isPrime6 hok.1
    obtain ⟨hcq, hq2, hu, h4u, hq1, hpm⟩ := of_decide_eq_true hok.2
    have hq_dvd : (q : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hcq)) hc_dvd_pow
    have hu_odd : Odd u := ⟨u / 2, by omega⟩
    exact False.elim (not_dvd_pow_add_one_of_powMod_ne k q e u hk_odd hqp hq2 hu_odd h4u hq1 hpm hq_dvd)
  | kill17 q l el t stepsQ stepsL =>
    unfold checkCert at hok
    simp only [Bool.and_eq_true] at hok
    have hqp : q.Prime := prime_of_isPrime6 hok.1.1
    have hlp : l.Prime := prime_of_isPrime6 hok.1.2
    obtain ⟨hc17, hcq, hq2, hl2, hl17, ht, hq1, hpm⟩ := of_decide_eq_true hok.2
    have h17_phi : (17 : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) := by
      rw [hc]
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hc17)) _
    obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 17 1 hk_odd (by norm_num) (by decide)
      (by decide) (one_dvd k) (by decide +kernel) h17_phi
    rw [one_mul] at ha
    have hq_dvd : (q : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hcq)) hc_dvd_pow
    have hlk : l ^ 1 ∣ k := prime_pow_dvd_k_of_powMod_ne_one k q l 1 el t hk_odd hqp hq2 hlp hl2
      (by decide) (by simpa using ht) hq1 (by simpa using hpm) hq_dvd
    rw [pow_one, ha] at hlk
    have hl17' : l ∣ 17 := hlp.dvd_of_dvd_pow hlk
    exact False.elim (hl17 ((Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hl17' |>.resolve_left hlp.ne_one))
  | mod17Even =>
    unfold checkCert at hok
    obtain ⟨hbr0, h1, h2, h13, h15⟩ := of_decide_eq_true hok
    have hevc := (hbr.1 hbr0).2
    have h17 := c_mod17_of_not_prime_pow hm hp hk_odd hk1 (not_prime_pow_of_even_card hk1 hevc) hc
    rcases h17 with h | h | h | h <;> contradiction
  | sqfree q l el t stepsQ stepsL =>
    unfold checkCert at hok
    simp only [Bool.and_eq_true] at hok
    have hqp : q.Prime := prime_of_isPrime6 hok.1.1
    have hlp : l.Prime := prime_of_isPrime6 hok.1.2
    obtain ⟨hbr01, hcq, hq2, hl2, hlt, hq1, hpm⟩ := of_decide_eq_true hok.2
    have hsq : Squarefree k := by
      rcases hbr01 with rfl | rfl
      · exact (hbr.1 rfl).1
      · exact (hbr.2 rfl).1
    have hq_dvd : (q : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hcq)) hc_dvd_pow
    have hl2k : l ^ 2 ∣ k := prime_pow_dvd_k_of_powMod_ne_one k q l 2 el t hk_odd hqp hq2 hlp hl2
      (by decide) (by simpa using hlt) hq1 (by simpa using hpm) hq_dvd
    exact False.elim (not_squarefree_of_prime_sq_dvd hlp (by simpa [sq] using hl2k) hsq)
  | mod17Two q1 l1 el1 t1 sq1 sl1 q2 l2 el2 t2 sq2 sl2 =>
    unfold checkCert at hok
    simp only [Bool.and_eq_true] at hok
    have hq1p : q1.Prime := prime_of_isPrime6 hok.1.1.1.1
    have hl1p : l1.Prime := prime_of_isPrime6 hok.1.1.1.2
    have hq2p : q2.Prime := prime_of_isPrime6 hok.1.1.2
    have hl2p : l2.Prime := prime_of_isPrime6 hok.1.2
    obtain ⟨h1, h2, h13, h15, hcq1, hq1_2, hl1_2, ht1, hq1_eq, hpm1,
      hcq2, hq2_2, hl2_2, ht2, hq2_eq, hpm2, hlne⟩ := of_decide_eq_true hok.2
    have hq1_dvd : (q1 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hcq1)) hc_dvd_pow
    have hq2_dvd : (q2 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hcq2)) hc_dvd_pow
    have hl1k : l1 ∣ k := by
      simpa using prime_pow_dvd_k_of_powMod_ne_one k q1 l1 1 el1 t1 hk_odd hq1p hq1_2 hl1p hl1_2
        (by decide) (by simpa using ht1) hq1_eq (by simpa using hpm1) hq1_dvd
    have hl2k : l2 ∣ k := by
      simpa using prime_pow_dvd_k_of_powMod_ne_one k q2 l2 1 el2 t2 hk_odd hq2p hq2_2 hl2p hl2_2
        (by decide) (by simpa using ht2) hq2_eq (by simpa using hpm2) hq2_dvd
    have h17 := c_mod17_of_not_prime_pow hm hp hk_odd hk1
      (not_prime_pow_of_two_primes hl1p hl2p hlne hl1k hl2k) hc
    rcases h17 with h | h | h | h <;> contradiction
  | surv => exact hok

private def certs_241 : List Cert := [
  Cert.kill17 2273 71 1 32 8 1,
  Cert.mod8 11,
  Cert.powModKill 54001 4 3375 38,
  Cert.mod17Even,
  Cert.mod8 139,
  Cert.mod17Even,
  Cert.mod8 7,
  Cert.mod17Even,
  Cert.powModKill 41 3 5 1,
  Cert.powModKill 107761 4 6735 54,
  Cert.mod8 67,
  Cert.powModKill 123121 4 7695 58,
  Cert.mod8 11,
  Cert.mod8 7,
  Cert.mod17Even,
  Cert.mod17Even,
  Cert.powModKill 161521 4 10095 67,
  Cert.mod8 37,
  Cert.mod8 79,
  Cert.mod8 13,
  Cert.mod8 7,
  Cert.powModKill 199921 4 12495 74,
  Cert.mod8 53,
  Cert.mod8 11,
  Cert.mod8 59,
  Cert.mod8 19,
  Cert.powModKill 238321 4 14895 81,
  Cert.mod8 7,
  Cert.powModKill 253681 4 15855 84,
  Cert.mod8 31,
  Cert.mod17Even,
  Cert.powModKill 276721 4 17295 87,
  Cert.mod8 13,
  Cert.powModKill 292081 4 18255 90,
  Cert.mod8 7,
  Cert.mod8 23,
  Cert.mod8 181,
  Cert.mod8 43,
  Cert.mod8 563,
  Cert.powModKill 338161 4 21135 97,
  Cert.mod8 71,
  Cert.mod8 7,
  Cert.powModKill 601 3 75 4,
  Cert.surv,
  Cert.mod8 19,
  Cert.mod8 11,
  Cert.mod17Even,
  Cert.powModKill 399601 4 24975 105,
  Cert.mod8 7,
  Cert.mod8 29,
  Cert.mod8 263,
  Cert.kill17 1489 3 1 496 6 0,
  Cert.sqfree 438001 5 3 3504 110 0,
  Cert.mod8 103,
  Cert.mod8 37,
  Cert.mod8 7,
  Cert.mod8 11,
  Cert.powModKill 476401 4 29775 115,
  Cert.mod8 13,
  Cert.mod8 47,
  Cert.mod8 31,
  Cert.mod8 101,
  Cert.mod8 7,
  Cert.mod8 19,
  Cert.mod8 151,
  Cert.powModKill 537841 4 33615 122,
  Cert.powModKill 545521 4 34095 123,
  Cert.mod8 11,
  Cert.powModKill 32993 5 1031 30,
  Cert.mod8 7,
  Cert.mod8 211,
  Cert.mod8 13,
  Cert.powModKill 591601 4 36975 128,
  Cert.mod17Even,
  Cert.mod17Even,
  Cert.mod8 53,
  Cert.mod8 7,
  Cert.mod8 67,
  Cert.mod8 11,
  Cert.mod8 227,
  Cert.mod8 43,
  Cert.mod8 23,
  Cert.mod8 19,
  Cert.mod8 7,
  Cert.mod8 13,
  Cert.powModKill 89 3 11 1,
  Cert.mod8 61,
  Cert.mod17Even,
  Cert.powModKill 714481 4 44655 141,
  Cert.mod8 11,
  Cert.mod8 7,
  Cert.mod8 31,
  Cert.powModKill 745201 4 46575 144,
  Cert.powModKill 752881 4 47055 144,
  Cert.powModKill 760561 4 47535 145,
  Cert.powModKill 768241 4 48015 146,
  Cert.powModKill 769 8 3 4,
  Cert.mod8 7,
  Cert.mod8 647,
  Cert.powModKill 798961 4 49935 149,
  Cert.mod8 11,
  Cert.mod8 19,
  Cert.powModKill 48353 5 1511 36,
  Cert.mod8 659,
  Cert.mod8 7,
  Cert.powModKill 845041 4 52815 153,
  Cert.mod8 47,
  Cert.mod8 29,
  Cert.mod17Even,
  Cert.mod17Even,
  Cert.mod8 13,
  Cert.mod8 7,
  Cert.powModKill 193 6 3 2,
  Cert.mod17Even,
  Cert.mod17Even,
  Cert.powModKill 921841 4 57615 160,
  Cert.mod8 677,
  Cert.mod8 383,
  Cert.mod8 7,
  Cert.powModKill 137 3 17 2,
  Cert.mod8 19,
  Cert.powModKill 937 3 117 5,
  Cert.mod8 11,
  Cert.mod8 13,
  Cert.powModKill 990961 4 61935 166,
  Cert.mod8 7
]
private theorem certs_241_len : certs_241.length = 126 := by
  dsimp -iota only [certs_241]; decide +kernel
private theorem certs_241_ok : checkCertList 241 5 0 certs_241 = true := by
  dsimp -iota only [certs_241, checkCertList, checkCertListAux, checkCert, isPrime6, noDvd6, powMod, powModAux, isSurvivor]
  decide +kernel

private def certs_4849 : List Cert := [
  Cert.mod17Even,
  Cert.mod8 61,
  Cert.mod17Even,
  Cert.mod8 29,
  Cert.mod8 151,
  Cert.mod8 7,
  Cert.powModKill 81649 4 5103 47,
  Cert.powModKill 89329 4 5583 49,
  Cert.mod8 11,
  Cert.mod8 13,
  Cert.mod8 37,
  Cert.powModKill 120049 4 7503 57,
  Cert.mod8 7,
  Cert.powModKill 135409 4 8463 61,
  Cert.mod8 19,
  Cert.surv,
  Cert.mod17Even,
  Cert.mod8 23,
  Cert.mod8 179,
  Cert.mod8 7,
  Cert.mod17Even,
  Cert.mod8 101,
  Cert.mod8 13,
  Cert.powModKill 212209 4 13263 76,
  Cert.mod17Even,
  Cert.powModKill 227569 4 14223 79,
  Cert.mod8 7,
  Cert.mod8 277,
  Cert.powModKill 73 3 9 1,
  Cert.mod8 173,
  Cert.mod8 11,
  Cert.powModKill 16097 5 503 21,
  Cert.mod8 29,
  Cert.mod8 7,
  Cert.mod8 227,
  Cert.mod8 13,
  Cert.powModKill 97 5 3 1,
  Cert.powModKill 319729 4 19983 94,
  Cert.mod17Even,
  Cert.sqfree 335089 3 2 37232 96 0,
  Cert.mod8 7,
  Cert.mod8 11,
  Cert.mod8 107,
  Cert.powModKill 365809 4 22863 100,
  Cert.powModKill 373489 4 23343 102,
  Cert.powModKill 381169 4 23823 103,
  Cert.mod8 43,
  Cert.mod8 7,
  Cert.mod8 13,
  Cert.mod8 347,
  Cert.mod8 47,
  Cert.mod17Even,
  Cert.mod8 11,
  Cert.mod17Even,
  Cert.mod8 7,
  Cert.mod8 157,
  Cert.powModKill 465649 4 29103 113,
  Cert.mod8 127,
  Cert.mod17Even,
  Cert.powModKill 488689 4 30543 116,
  Cert.mod8 139,
  Cert.mod8 7,
  Cert.mod8 61,
  Cert.mod8 11,
  Cert.mod8 67,
  Cert.mod8 83,
  Cert.mod8 359,
  Cert.mod17Even,
  Cert.mod8 7,
  Cert.powModKill 565489 4 35343 125,
  Cert.mod8 307,
  Cert.mod8 19,
  Cert.powModKill 588529 4 36783 128,
  Cert.surv,
  Cert.mod8 11,
  Cert.mod8 7,
  Cert.mod8 239,
  Cert.powModKill 626929 4 39183 132,
  Cert.mod17Even,
  Cert.mod8 31,
  Cert.mod17Even,
  Cert.powModKill 657649 4 41103 135,
  Cert.mod8 7,
  Cert.mod8 71,
  Cert.mod8 37,
  Cert.mod8 11,
  Cert.mod8 23,
  Cert.mod8 13,
  Cert.mod17Even,
  Cert.mod8 7,
  Cert.mod8 19,
  Cert.powModKill 857 3 107 5,
  Cert.powModKill 137 3 17 2,
  Cert.mod17Even,
  Cert.mod17Even,
  Cert.mod17Even,
  Cert.mod8 7,
  Cert.mod8 47,
  Cert.powModKill 788209 4 49263 148,
  Cert.kill17 46817 7 1 6688 36 0,
  Cert.mod8 13,
  Cert.powModKill 73 3 9 1,
  Cert.mod8 197,
  Cert.mod8 7,
  Cert.powModKill 281 3 35 2,
  Cert.mod8 199,
  Cert.powModKill 849649 4 53103 153,
  Cert.mod8 11,
  Cert.mod8 839,
  Cert.mod8 19,
  Cert.mod8 7,
  Cert.mod8 131,
  Cert.mod17Even,
  Cert.mod8 13,
  Cert.powModKill 911089 4 56943 159,
  Cert.powModKill 41 3 5 1,
  Cert.kill17 54497 13 1 4192 39 0,
  Cert.mod8 7,
  Cert.mod8 11,
  Cert.mod8 29,
  Cert.powModKill 957169 4 59823 163,
  Cert.mod8 37,
  Cert.mod8 101,
  Cert.mod8 61,
  Cert.mod8 7,
  Cert.mod8 269
]
private theorem certs_4849_len : certs_4849.length = 126 := by
  dsimp -iota only [certs_4849]; decide +kernel
private theorem certs_4849_ok : checkCertList 4849 4 0 certs_4849 = true := by
  dsimp -iota only [certs_4849, checkCertList, checkCertListAux, checkCert, isPrime6, noDvd6, powMod, powModAux, isSurvivor]
  decide +kernel

private def certs_1489 : List Cert := [
  Cert.powModKill 113 4 7 1,
  Cert.powModKill 47569 4 2973 36,
  Cert.mod17Two 55249 3 1 18416 39 0 55249 1151 1 48 39 5,
  Cert.powModKill 62929 4 3933 41,
  Cert.mod8 7,
  Cert.mod8 79,
  Cert.mod8 13,
  Cert.mod8 71,
  Cert.mod8 107,
  Cert.mod8 67,
  Cert.surv,
  Cert.mod8 7,
  Cert.powModKill 132049 4 8253 60,
  Cert.mod17Two 139729 3 1 46576 62 0 139729 41 1 3408 62 1,
  Cert.surv,
  Cert.mod8 11,
  Cert.mod8 139,
  Cert.mod8 19,
  Cert.mod8 7,
  Cert.mod8 13,
  Cert.mod8 181,
  Cert.mod8 37,
  Cert.powModKill 457 3 57 3,
  Cert.mod8 47,
  Cert.sqfree 224209 3 4 2768 79 0,
  Cert.mod8 7,
  Cert.mod8 11,
  Cert.powModKill 247249 4 15453 83,
  Cert.mod17Two 254929 47 1 5424 84 1 254929 113 1 2256 84 1,
  Cert.mod8 59,
  Cert.mod8 31,
  Cert.powModKill 233 3 29 2,
  Cert.mod8 7,
  Cert.sqfree 293329 3 3 10864 90 0,
  Cert.powModKill 1249 5 39 6,
  Cert.powModKill 41 3 5 1,
  Cert.mod8 19,
  Cert.mod8 11,
  Cert.mod8 23,
  Cert.mod8 7,
  Cert.powModKill 1201 4 75 5,
  Cert.mod8 149,
  Cert.sqfree 362449 3 3 13424 100 0,
  Cert.mod8 359,
  Cert.surv,
  Cert.mod8 13,
  Cert.mod8 7,
  Cert.mod17Two 400849 3 1 133616 105 0 400849 7 1 57264 105 0,
  Cert.mod8 11,
  Cert.mod8 53,
  Cert.mod8 61,
  Cert.mod8 179,
  Cert.mod8 101,
  Cert.mod8 7,
  Cert.powModKill 454609 4 28413 112,
  Cert.mod8 19,
  Cert.powModKill 469969 4 29373 114,
  Cert.powModKill 28097 6 439 28,
  Cert.mod8 13,
  Cert.mod8 11,
  Cert.mod8 7,
  Cert.mod8 23,
  Cert.mod17Two 516049 3 1 172016 119 0 516049 13 1 39696 119 0,
  Cert.powModKill 523729 4 32733 120,
  Cert.mod8 223,
  Cert.surv,
  Cert.powModKill 193 6 3 2,
  Cert.mod8 7,
  Cert.mod17Two 562129 3 1 187376 125 0 562129 7 2 11472 125 0,
  Cert.sqfree 569809 3 3 21104 125 0,
  Cert.mod8 11,
  Cert.mod8 13,
  Cert.powModKill 592849 4 37053 128,
  Cert.powModKill 600529 4 37533 129,
  Cert.mod8 7,
  Cert.mod8 43,
  Cert.mod8 67,
  Cert.surv,
  Cert.mod8 71,
  Cert.mod17Two 646609 19 1 34032 134 0 646609 709 1 912 134 4,
  Cert.mod8 83,
  Cert.mod8 7,
  Cert.powModKill 669649 4 41853 136,
  Cert.mod8 823,
  Cert.mod8 13,
  Cert.powModKill 692689 4 43293 138,
  Cert.mod8 263,
  Cert.sqfree 708049 3 3 26224 140 0,
  Cert.mod8 7,
  Cert.mod17Two 723409 3 1 241136 141 0 723409 7 1 103344 141 0,
  Cert.powModKill 97 5 3 1,
  Cert.powModKill 43457 6 679 34,
  Cert.mod8 11,
  Cert.mod8 19,
  Cert.powModKill 761809 4 47613 145,
  Cert.mod8 7,
  Cert.sqfree 777169 3 3 28784 147 0,
  Cert.mod8 13,
  Cert.powModKill 792529 4 49533 148,
  Cert.sqfree 800209 3 2 88912 149 0,
  Cert.powModKill 137 3 17 2,
  Cert.powModKill 815569 4 50973 150,
  Cert.mod8 7,
  Cert.mod8 11,
  Cert.powModKill 838609 4 52413 152,
  Cert.powModKill 73 3 9 1,
  Cert.powModKill 853969 4 53373 154,
  Cert.mod8 23,
  Cert.powModKill 51137 6 799 37,
  Cert.mod8 7,
  Cert.mod8 13,
  Cert.mod8 61,
  Cert.mod8 19,
  Cert.mod8 29,
  Cert.mod8 11,
  Cert.mod8 107,
  Cert.mod8 7,
  Cert.mod8 47,
  Cert.mod8 43,
  Cert.mod8 461,
  Cert.mod8 109,
  Cert.powModKill 281 3 35 2,
  Cert.mod17Two 976849 3 1 325616 164 0 976849 47 1 20784 164 1,
  Cert.mod8 7,
  Cert.mod8 463,
  Cert.mod8 11
]
private theorem certs_1489_len : certs_1489.length = 126 := by
  dsimp -iota only [certs_1489]; decide +kernel
private theorem certs_1489_ok : checkCertList 1489 5 1 certs_1489 = true := by
  dsimp -iota only [certs_1489, checkCertList, checkCertListAux, checkCert, isPrime6, noDvd6, powMod, powModAux, isSurvivor]
  decide +kernel

private def certs_4561 : List Cert := [
  Cert.powModKill 42961 4 2685 34,
  Cert.powModKill 89 3 11 1,
  Cert.sqfree 58321 3 6 80 40 0,
  Cert.mod8 13,
  Cert.mod17Two 73681 3 1 24560 45 0 73681 5 1 14736 45 0,
  Cert.mod8 7,
  Cert.mod17Two 89041 3 1 29680 49 0 89041 5 1 17808 49 0,
  Cert.mod8 311,
  Cert.mod8 11,
  Cert.mod8 19,
  Cert.mod8 23,
  Cert.mod8 31,
  Cert.mod8 7,
  Cert.mod8 61,
  Cert.mod8 29,
  Cert.powModKill 158161 4 9885 66,
  Cert.mod8 13,
  Cert.powModKill 73 3 9 1,
  Cert.powModKill 181201 4 11325 71,
  Cert.mod8 7,
  Cert.mod17Two 196561 3 3 7280 74 0 196561 5 1 39312 74 0,
  Cert.mod8 167,
  Cert.mod8 67,
  Cert.mod8 43,
  Cert.powModKill 227281 4 14205 79,
  Cert.mod17Two 234961 3 1 78320 80 0 234961 5 1 46992 80 0,
  Cert.mod8 7,
  Cert.powModKill 193 6 3 2,
  Cert.mod8 19,
  Cert.mod8 13,
  Cert.mod8 11,
  Cert.mod8 463,
  Cert.mod8 47,
  Cert.mod8 7,
  Cert.surv,
  Cert.mod8 71,
  Cert.sqfree 319441 11 3 240 94 0,
  Cert.mod8 373,
  Cert.mod8 53,
  Cert.powModKill 342481 4 21405 97,
  Cert.mod8 7,
  Cert.mod8 11,
  Cert.mod8 13,
  Cert.mod8 29,
  Cert.sqfree 380881 3 2 42320 103 0,
  Cert.powModKill 337 4 21 3,
  Cert.mod8 103,
  Cert.mod8 7,
  Cert.mod8 523,
  Cert.mod17Two 419281 3 1 139760 108 0 419281 5 1 83856 108 0,
  Cert.mod8 419,
  Cert.powModKill 41 3 5 1,
  Cert.mod8 11,
  Cert.powModKill 450001 4 28125 111,
  Cert.mod8 7,
  Cert.mod8 13,
  Cert.mod8 23,
  Cert.mod8 647,
  Cert.powModKill 488401 4 30525 116,
  Cert.mod8 431,
  Cert.powModKill 29633 6 463 28,
  Cert.mod8 7,
  Cert.mod17Two 519121 3 2 57680 120 0 519121 5 1 103824 120 0,
  Cert.mod8 11,
  Cert.mod8 59,
  Cert.mod8 37,
  Cert.mod8 19,
  Cert.powModKill 557521 4 34845 124,
  Cert.mod8 7,
  Cert.surv,
  Cert.mod17Two 580561 3 1 193520 127 0 580561 5 1 116112 127 0,
  Cert.powModKill 588241 4 36765 127,
  Cert.mod8 29,
  Cert.mod8 31,
  Cert.mod8 11,
  Cert.mod8 7,
  Cert.mod8 109,
  Cert.powModKill 37313 6 583 32,
  Cert.powModKill 1601 6 25 6,
  Cert.mod8 23,
  Cert.powModKill 657361 4 41085 135,
  Cert.mod8 13,
  Cert.mod8 7,
  Cert.powModKill 680401 4 42525 137,
  Cert.mod8 239,
  Cert.mod8 11,
  Cert.sqfree 703441 3 2 78160 139 0,
  Cert.powModKill 711121 4 44445 140,
  Cert.powModKill 718801 4 44925 141,
  Cert.mod8 7,
  Cert.powModKill 73 3 9 1,
  Cert.mod8 53,
  Cert.mod8 101,
  Cert.sqfree 757201 5 2 30288 145 0,
  Cert.mod8 13,
  Cert.mod8 821,
  Cert.mod8 7,
  Cert.mod8 499,
  Cert.sqfree 795601 3 2 88400 148 0,
  Cert.mod8 139,
  Cert.mod17Two 810961 3 1 270320 150 0 810961 31 1 26160 150 1,
  Cert.mod8 29,
  Cert.mod8 23,
  Cert.mod8 7,
  Cert.mod8 19,
  Cert.mod8 229,
  Cert.mod8 71,
  Cert.mod8 11,
  Cert.powModKill 641 7 5 4,
  Cert.mod8 43,
  Cert.mod8 7,
  Cert.kill17 52673 823 1 64 38 4,
  Cert.mod8 619,
  Cert.powModKill 457 3 57 3,
  Cert.mod17Two 918481 5 1 183696 159 0 918481 43 1 21360 159 1,
  Cert.powModKill 926161 4 57885 160,
  Cert.mod8 599,
  Cert.mod8 7,
  Cert.mod8 11,
  Cert.powModKill 956881 4 59805 163,
  Cert.mod8 13,
  Cert.mod8 227,
  Cert.sqfree 979921 3 2 108880 165 0,
  Cert.mod8 19,
  Cert.mod8 7
]
private theorem certs_4561_len : certs_4561.length = 125 := by
  dsimp -iota only [certs_4561]; decide +kernel
private theorem certs_4561_ok : checkCertList 4561 5 1 certs_4561 = true := by
  dsimp -iota only [certs_4561, checkCertList, checkCertListAux, checkCert, isPrime6, noDvd6, powMod, powModAux, isSurvivor]
  decide +kernel

private def certs_1249 : List Cert := [
  Cert.mod8 31,
  Cert.mod8 19,
  Cert.powModKill 55009 5 1719 39,
  Cert.mod8 11,
  Cert.mod8 13,
  Cert.powModKill 78049 5 2439 46,
  Cert.mod8 7,
  Cert.mod8 29,
  Cert.powModKill 101089 5 3159 53,
  Cert.powModKill 108769 5 3399 55,
  Cert.mod8 23,
  Cert.mod8 101,
  Cert.powModKill 89 3 11 1,
  Cert.mod8 7,
  Cert.mod8 11,
  Cert.powModKill 154849 5 4839 65,
  Cert.powModKill 162529 5 5079 67,
  Cert.mod8 13,
  Cert.powModKill 177889 5 5559 70,
  Cert.powModKill 185569 5 5799 71,
  Cert.mod8 7,
  Cert.powModKill 200929 5 6279 74,
  Cert.powModKill 208609 5 6519 76,
  Cert.surv,
  Cert.mod17Two 223969 3 1 74656 79 0 223969 2333 1 96 79 8,
  Cert.mod8 11,
  Cert.mod17Two 239329 3 3 8864 81 0 239329 277 1 864 81 2,
  Cert.mod8 7,
  Cert.mod8 43,
  Cert.powModKill 262369 5 8199 85,
  Cert.mod8 13,
  Cert.mod8 31,
  Cert.mod8 269,
  Cert.mod8 23,
  Cert.mod8 7,
  Cert.mod8 167,
  Cert.mod8 11,
  Cert.mod8 181,
  Cert.powModKill 331489 5 10359 96,
  Cert.mod8 19,
  Cert.powModKill 346849 5 10839 98,
  Cert.mod8 7,
  Cert.powModKill 281 3 35 2,
  Cert.mod8 13,
  Cert.powModKill 41 3 5 1,
  Cert.powModKill 385249 5 12039 103,
  Cert.powModKill 392929 5 12279 104,
  Cert.mod8 11,
  Cert.mod8 7,
  Cert.powModKill 415969 5 12999 107,
  Cert.powModKill 423649 5 13239 108,
  Cert.powModKill 431329 5 13479 109,
  Cert.surv,
  Cert.mod8 59,
  Cert.mod8 53,
  Cert.mod8 7,
  Cert.mod8 13,
  Cert.powModKill 477409 5 14919 115,
  Cert.mod8 11,
  Cert.powModKill 492769 5 15399 117,
  Cert.powModKill 193 6 3 2,
  Cert.powModKill 508129 5 15879 118,
  Cert.mod8 7,
  Cert.powModKill 523489 5 16359 120,
  Cert.powModKill 531169 5 16599 121,
  Cert.mod8 29,
  Cert.powModKill 521 3 65 3,
  Cert.mod17Two 554209 3 1 184736 124 0 554209 23 1 24096 124 0,
  Cert.mod8 239,
  Cert.mod8 7,
  Cert.powModKill 577249 5 18039 126,
  Cert.mod8 43,
  Cert.powModKill 592609 5 18519 128,
  Cert.powModKill 600289 5 18759 129,
  Cert.mod8 419,
  Cert.powModKill 761 3 95 4,
  Cert.mod8 7,
  Cert.mod8 19,
  Cert.powModKill 638689 5 19959 133,
  Cert.mod8 23,
  Cert.mod8 11,
  Cert.mod8 347,
  Cert.mod8 13,
  Cert.mod8 7,
  Cert.powModKill 684769 5 21399 138,
  Cert.powModKill 41 3 5 1,
  Cert.powModKill 700129 5 21879 139,
  Cert.powModKill 97 5 3 1,
  Cert.powModKill 715489 5 22359 141,
  Cert.mod17Two 723169 3 6 992 141 0 723169 31 1 23328 141 1,
  Cert.mod8 7,
  Cert.mod8 11,
  Cert.mod17Two 746209 3 2 82912 144 0 746209 2591 1 288 144 8,
  Cert.mod8 31,
  Cert.mod8 29,
  Cert.mod8 13,
  Cert.mod8 19,
  Cert.mod8 7,
  Cert.mod8 71,
  Cert.powModKill 47057 4 2941 36,
  Cert.mod8 379,
  Cert.powModKill 89 3 11 1,
  Cert.mod8 11,
  Cert.mod8 109,
  Cert.mod8 7,
  Cert.mod8 107,
  Cert.powModKill 2129 4 133 7,
  Cert.mod8 53,
  Cert.mod8 13,
  Cert.powModKill 876769 5 27399 156,
  Cert.mod8 647,
  Cert.mod8 7,
  Cert.mod8 59,
  Cert.mod8 11,
  Cert.mod8 43,
  Cert.mod8 19,
  Cert.mod8 127,
  Cert.mod8 37,
  Cert.mod8 7,
  Cert.mod8 643,
  Cert.mod8 67,
  Cert.mod8 13,
  Cert.powModKill 457 3 57 3,
  Cert.mod8 29,
  Cert.mod8 11,
  Cert.mod8 7
]
private theorem certs_1249_len : certs_1249.length = 126 := by
  dsimp -iota only [certs_1249]; decide +kernel
private theorem certs_1249_ok : checkCertList 1249 5 2 certs_1249 = true := by
  dsimp -iota only [certs_1249, checkCertList, checkCertListAux, checkCert, isPrime6, noDvd6, powMod, powModAux, isSurvivor]
  decide +kernel

private def certs_4321 : List Cert := [
  Cert.mod8 7,
  Cert.mod8 13,
  Cert.surv,
  Cert.powModKill 65761 5 2055 42,
  Cert.mod8 271,
  Cert.mod8 23,
  Cert.powModKill 88801 5 2775 49,
  Cert.mod8 7,
  Cert.powModKill 104161 5 3255 53,
  Cert.powModKill 97 5 3 1,
  Cert.mod8 47,
  Cert.mod8 131,
  Cert.mod8 19,
  Cert.mod8 37,
  Cert.mod8 7,
  Cert.mod8 79,
  Cert.powModKill 165601 5 5175 67,
  Cert.kill17 10193 7 2 208 16 0,
  Cert.mod8 11,
  Cert.mod8 43,
  Cert.powModKill 137 3 17 2,
  Cert.mod8 7,
  Cert.powModKill 211681 5 6615 76,
  Cert.mod17Two 219361 5 1 43872 78 0 219361 457 1 480 78 3,
  Cert.mod8 29,
  Cert.surv,
  Cert.mod8 223,
  Cert.mod8 13,
  Cert.mod8 7,
  Cert.mod8 11,
  Cert.powModKill 113 4 7 1,
  Cert.mod8 19,
  Cert.powModKill 288481 5 9015 89,
  Cert.powModKill 73 3 9 1,
  Cert.mod8 61,
  Cert.mod8 7,
  Cert.powModKill 319201 5 9975 94,
  Cert.mod17Two 326881 3 2 36320 95 0 326881 5 1 65376 95 0,
  Cert.surv,
  Cert.powModKill 342241 5 10695 97,
  Cert.mod8 11,
  Cert.mod8 541,
  Cert.mod8 7,
  Cert.mod8 31,
  Cert.powModKill 380641 5 11895 102,
  Cert.powModKill 577 6 9 4,
  Cert.mod17Two 396001 3 2 44000 105 0 396001 5 3 3168 105 0,
  Cert.mod17Two 403681 5 1 80736 106 0 403681 29 2 480 106 1,
  Cert.powModKill 411361 5 12855 107,
  Cert.mod8 7,
  Cert.mod8 19,
  Cert.mod8 11,
  Cert.mod8 653,
  Cert.mod8 13,
  Cert.mod8 619,
  Cert.mod8 71,
  Cert.mod8 7,
  Cert.mod8 47,
  Cert.powModKill 488161 5 15255 116,
  Cert.mod8 109,
  Cert.powModKill 41 3 5 1,
  Cert.powModKill 511201 5 15975 119,
  Cert.mod8 11,
  Cert.mod8 7,
  Cert.mod17Two 534241 5 1 106848 121 0 534241 7 1 76320 121 0,
  Cert.powModKill 89 3 11 1,
  Cert.mod8 13,
  Cert.mod17Two 557281 5 1 111456 124 0 557281 43 1 12960 124 1,
  Cert.mod8 167,
  Cert.mod8 19,
  Cert.mod8 7,
  Cert.powModKill 617 3 77 4,
  Cert.mod8 373,
  Cert.mod8 11,
  Cert.mod8 23,
  Cert.mod8 103,
  Cert.mod8 83,
  Cert.mod8 7,
  Cert.powModKill 641761 5 20055 133,
  Cert.mod8 13,
  Cert.mod17Two 657121 5 1 131424 135 0 657121 37 2 480 135 1,
  Cert.mod8 389,
  Cert.mod8 29,
  Cert.powModKill 680161 5 21255 137,
  Cert.mod8 7,
  Cert.mod8 163,
  Cert.mod8 139,
  Cert.mod8 37,
  Cert.mod8 19,
  Cert.mod8 691,
  Cert.mod17Two 733921 3 1 244640 142 0 733921 11 1 66720 142 0,
  Cert.mod8 7,
  Cert.mod8 13,
  Cert.powModKill 756961 5 23655 145,
  Cert.mod8 79,
  Cert.mod8 11,
  Cert.mod8 53,
  Cert.mod8 23,
  Cert.mod8 7,
  Cert.powModKill 803041 5 25095 149,
  Cert.mod8 683,
  Cert.powModKill 41 3 5 1,
  Cert.powModKill 48593 4 3037 36,
  Cert.mod8 349,
  Cert.mod8 47,
  Cert.mod8 7,
  Cert.mod8 11,
  Cert.mod8 19,
  Cert.mod17Two 872161 3 1 290720 155 0 872161 23 1 37920 155 0,
  Cert.mod8 181,
  Cert.mod8 157,
  Cert.mod8 29,
  Cert.mod8 7,
  Cert.powModKill 910561 5 28455 159,
  Cert.mod8 757,
  Cert.powModKill 925921 5 28935 160,
  Cert.powModKill 933601 5 29175 161,
  Cert.mod8 11,
  Cert.mod8 13,
  Cert.mod8 7,
  Cert.mod8 23,
  Cert.powModKill 972001 5 30375 164,
  Cert.mod8 197,
  Cert.powModKill 987361 5 30855 165,
  Cert.mod8 37
]
private theorem certs_4321_len : certs_4321.length = 125 := by
  dsimp -iota only [certs_4321]; decide +kernel
private theorem certs_4321_ok : checkCertList 4321 5 2 certs_4321 = true := by
  dsimp -iota only [certs_4321, checkCertList, checkCertListAux, checkCert, isPrime6, noDvd6, powMod, powModAux, isSurvivor]
  decide +kernel

-- Section 6: Elimination of the 2 special cases and 13 survivors

private lemma kill_58081 {m k : ℕ} (hm : 100000 < m) (hp : ((2 * m) ^ 4 + 1).Prime)
    (hk_odd : Odd k) (hk143 : 143 ≤ k)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (58081 : ℤ))
    (hc_dvd_pow : (58081 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have h241_p : Nat.Prime 241 := prime_of_isPrime6 (n := 241) (steps := 2) (by decide +kernel)
  have h241_dvd_pow : (241 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
    dvd_trans ⟨241, by norm_num⟩ hc_dvd_pow
  have h3k : 3 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 241 3 1 1 80 hk_odd h241_p (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h241_dvd_pow
  have h241_phi : (241 : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) := by
    rw [hc]; exact dvd_mul_of_dvd_right ⟨241, by norm_num⟩ _
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 241 3 hk_odd h241_p (by decide)
    (by decide) h3k (by decide +kernel) h241_phi
  have ha1 : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    subst this; simp at ha; omega
  have h241k : 241 ∣ k := by
    rw [ha]; exact dvd_mul_of_dvd_right (dvd_pow_self 241 (by omega)) 3
  have h17 := c_mod17_of_not_prime_pow hm hp hk_odd (by omega)
    (not_prime_pow_of_two_primes (by norm_num : Nat.Prime 3) h241_p (by decide) h3k h241k) hc
  rcases h17 with h | h | h | h <;> norm_num at h

private lemma kill_631249 {m k : ℕ} (hm : 100000 < m) (hp : ((2 * m) ^ 4 + 1).Prime)
    (hk_odd : Odd k) (hk143 : 143 ≤ k)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (631249 : ℤ))
    (hc_dvd_pow : (631249 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 631249 := prime_of_isPrime6 (n := 631249) (steps := 132) (by decide +kernel)
  have hl : Nat.Prime 13151 := prime_of_isPrime6 (n := 13151) (steps := 19) (by decide +kernel)
  have hlk : 13151 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 631249 13151 1 1 48 hk_odd hq (by decide)
      hl (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  by_cases hpp : ∃ r e : ℕ, r.Prime ∧ r ^ e = k
  · obtain ⟨r, e, hr, hre⟩ := hpp
    have hl_eq : 13151 = r := (Nat.dvd_prime hr).mp (hl.dvd_of_dvd_pow (hre ▸ hlk)) |>.resolve_left hl.ne_one
    subst hl_eq
    have he1 : 1 ≤ e := by
      by_contra h0; have : e = 0 := by omega
      subst this; simp at hre; omega
    have hphi17 : ((Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) : ℤ) : ZMod 17) = 10 := by
      rw [eval_cyclotomic_eight_zmod17 k hk_odd (by omega), ← hre,
        eval_one_cyclotomic_prime_pow_Z hl he1]
      decide
    have hmul17 : ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ZMod 17) * (631249 : ZMod 17) = 10 := by
      have h := congrArg (fun z : ℤ => (z : ZMod 17)) hc
      rw [hphi17] at h
      simpa using h.symm
    have hno : ∀ a : ZMod 17, (a = 1 ∨ a = 4 ∨ a = 8 ∨ a = 9) → a * (631249 : ZMod 17) ≠ 10 := by decide
    exact hno _ (p_sq_zmod17_values m hm hp) hmul17
  · push Not at hpp
    have h17 := c_mod17_of_not_prime_pow hm hp hk_odd (by omega)
      (fun {r} hr e => hpp r e hr) hc
    rcases h17 with h | h | h | h <;> norm_num at h

private lemma kill_116689 {m k : ℕ} (hk_odd : Odd k) (hsq : Squarefree k)
    (hoddc : ¬ Even k.primeFactors.card) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (116689 : ℤ))
    (hc_dvd_pow : (116689 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 116689 := prime_of_isPrime6 (n := 116689) (steps := 57) (by decide +kernel)
  have h11 : 11 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 116689 11 1 1 10608 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h13 : 13 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 116689 13 1 1 8976 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h17 : 17 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 116689 17 1 1 6864 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have hrk : 2431 ∣ k := by
    have h1 : 11 * 13 ∣ k := (by decide : Nat.Coprime 11 13).mul_dvd_of_dvd_of_dvd h11 h13
    simpa using (by decide : Nat.Coprime (11 * 13) 17).mul_dvd_of_dvd_of_dvd h1 h17
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 116689 2431 hk_odd hq (by decide)
    (by decide) hrk (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have hcard : (2431 : ℕ).primeFactors.card = 3 := by
    rw [show (2431 : ℕ) = 11 * 13 * 17 by norm_num]
    exact card_pf_3p (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  have ha0 : a = 0 := a_eq_zero_of_sqfree_parity hq (by decide) (by decide) hsq ha
    (by rw [hcard]; exact ⟨fun h => False.elim (hoddc h), fun h => False.elim ((by decide : ¬ Even 3) h)⟩)
  subst ha0; simp only [pow_zero, mul_one] at ha; subst ha
  have heq := c_eq_phi_zmod_rpow (r := 11) (e := 2) (by norm_num) (by decide) h11 hk_dvd hc
  rw [eval_cyclotomic_zmod_cast] at heq
  have hid := eval_cyclotomic_8_3p_zmod (M := 11 ^ 2) (p1 := 11) (p2 := 13) (p3 := 17)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (2 : ZMod (11 ^ 2))
  rw [show 8 * (11 * 13 * 17) = 8 * 2431 by norm_num] at hid
  rw [show ((2 : ℤ) : ZMod (11 ^ 2)) = (2 : ZMod (11 ^ 2)) by norm_num] at heq
  rw [heq] at hid
  have hper : (2 : ZMod (11 ^ 2)) ^ 110 = 1 := by decide +kernel
  rw [pow_mod_of_pow_eq_one (by decide) hper (4 * (11 * 13)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (11 * 17)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (13 * 17)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (11 * 13 * 17)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 11),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 13),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 17)] at hid
  exact (by decide +kernel : ¬ ((116689 : ZMod (11 ^ 2)) * ((2 : ZMod (11 ^ 2)) ^ (4 * (11 * 13) % 110) + 1) *
    ((2 : ZMod (11 ^ 2)) ^ (4 * (11 * 17) % 110) + 1) * ((2 : ZMod (11 ^ 2)) ^ (4 * (13 * 17) % 110) + 1) *
    ((2 : ZMod (11 ^ 2)) ^ 4 + 1) =
    ((2 : ZMod (11 ^ 2)) ^ (4 * (11 * 13 * 17) % 110) + 1) * ((2 : ZMod (11 ^ 2)) ^ (4 * 11 % 110) + 1) *
    ((2 : ZMod (11 ^ 2)) ^ (4 * 13 % 110) + 1) * ((2 : ZMod (11 ^ 2)) ^ (4 * 17 % 110) + 1))) hid

private lemma kill_147409 {m k : ℕ} (hk_odd : Odd k) (hsq : Squarefree k)
    (hoddc : ¬ Even k.primeFactors.card) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (147409 : ℤ))
    (hc_dvd_pow : (147409 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 147409 := prime_of_isPrime6 (n := 147409) (steps := 64) (by decide +kernel)
  have h3 : 3 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 147409 3 1 1 49136 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h37 : 37 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 147409 37 1 1 3984 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h83 : 83 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 147409 83 1 1 1776 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have hrk : 9213 ∣ k := by
    have h1 : 3 * 37 ∣ k := (by decide : Nat.Coprime 3 37).mul_dvd_of_dvd_of_dvd h3 h37
    simpa using (by decide : Nat.Coprime (3 * 37) 83).mul_dvd_of_dvd_of_dvd h1 h83
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 147409 9213 hk_odd hq (by decide)
    (by decide) hrk (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have hcard : (9213 : ℕ).primeFactors.card = 3 := by
    rw [show (9213 : ℕ) = 3 * 37 * 83 by norm_num]
    exact card_pf_3p (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  have ha0 : a = 0 := a_eq_zero_of_sqfree_parity hq (by decide) (by decide) hsq ha
    (by rw [hcard]; exact ⟨fun h => False.elim (hoddc h), fun h => False.elim ((by decide : ¬ Even 3) h)⟩)
  subst ha0; simp only [pow_zero, mul_one] at ha; subst ha
  have heq := c_eq_phi_zmod_rpow (r := 3) (e := 2) (by norm_num) (by decide) h3 hk_dvd hc
  rw [eval_cyclotomic_zmod_cast] at heq
  have hid := eval_cyclotomic_8_3p_zmod (M := 3 ^ 2) (p1 := 3) (p2 := 37) (p3 := 83)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (2 : ZMod (3 ^ 2))
  rw [show 8 * (3 * 37 * 83) = 8 * 9213 by norm_num] at hid
  rw [show ((2 : ℤ) : ZMod (3 ^ 2)) = (2 : ZMod (3 ^ 2)) by norm_num] at heq
  rw [heq] at hid
  have hper : (2 : ZMod (3 ^ 2)) ^ 6 = 1 := by decide
  rw [pow_mod_of_pow_eq_one (by decide) hper (4 * (3 * 37)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (3 * 83)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (37 * 83)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (3 * 37 * 83)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 3),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 37),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 83)] at hid
  exact (by decide +kernel : ¬ ((147409 : ZMod (3 ^ 2)) * ((2 : ZMod (3 ^ 2)) ^ (4 * (3 * 37) % 6) + 1) *
    ((2 : ZMod (3 ^ 2)) ^ (4 * (3 * 83) % 6) + 1) * ((2 : ZMod (3 ^ 2)) ^ (4 * (37 * 83) % 6) + 1) *
    ((2 : ZMod (3 ^ 2)) ^ 4 + 1) =
    ((2 : ZMod (3 ^ 2)) ^ (4 * (3 * 37 * 83) % 6) + 1) * ((2 : ZMod (3 ^ 2)) ^ (4 * 3 % 6) + 1) *
    ((2 : ZMod (3 ^ 2)) ^ (4 * 37 % 6) + 1) * ((2 : ZMod (3 ^ 2)) ^ (4 * 83 % 6) + 1))) hid

private lemma kill_150769 {m k : ℕ} (hk_odd : Odd k) (hsq : Squarefree k)
    (hevc : Even k.primeFactors.card) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (150769 : ℤ))
    (hc_dvd_pow : (150769 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 150769 := prime_of_isPrime6 (n := 150769) (steps := 65) (by decide +kernel)
  have h349p : Nat.Prime 349 := prime_of_isPrime6 (n := 349) (steps := 3) (by decide +kernel)
  have h349 : 349 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 150769 349 1 1 432 hk_odd hq (by decide)
      h349p (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 150769 349 hk_odd hq (by decide)
    (by decide) h349 (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have hcard : (349 : ℕ).primeFactors.card = 1 := card_pf_1p h349p
  have ha1 : a = 1 := a_eq_one_of_sqfree_opp_parity hq (by decide) (by decide) hsq ha
    (by rw [hcard]; exact ⟨fun _ => by decide, fun _ => hevc⟩)
  subst ha1; simp only [pow_one] at ha; subst ha
  have heq := c_eq_phi_zmod_rpow (r := 349) (e := 2) h349p (by decide) h349 hk_dvd hc
  rw [eval_cyclotomic_zmod_cast] at heq
  have hid := eval_cyclotomic_8_2p_zmod (M := 349 ^ 2) (p1 := 349) (p2 := 150769)
    h349p hq (by decide) (by decide) (2 : ZMod (349 ^ 2))
  rw [show ((2 : ℤ) : ZMod (349 ^ 2)) = (2 : ZMod (349 ^ 2)) by norm_num] at heq
  rw [heq] at hid
  have hper : (2 : ZMod (349 ^ 2)) ^ 121452 = 1 := by
    have hpm : powMod 2 121452 (349 ^ 2) = 1 := by decide +kernel
    simpa using zmod_pow_of_powMod (by decide) (by decide) hpm
  rw [pow_mod_of_pow_eq_one (by decide) hper (4 * 349),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 150769),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (349 * 150769))] at hid
  have hp1 : (2 : ZMod (349 ^ 2)) ^ (4 * 349 % 121452) = ((powMod 2 (4 * 349 % 121452) (349 ^ 2) : ℕ) : ZMod (349 ^ 2)) :=
    zmod_pow_of_powMod (by decide) (by decide) rfl
  have hp2 : (2 : ZMod (349 ^ 2)) ^ (4 * 150769 % 121452) = ((powMod 2 (4 * 150769 % 121452) (349 ^ 2) : ℕ) : ZMod (349 ^ 2)) :=
    zmod_pow_of_powMod (by decide) (by decide) rfl
  have hp3 : (2 : ZMod (349 ^ 2)) ^ (4 * (349 * 150769) % 121452) = ((powMod 2 (4 * (349 * 150769) % 121452) (349 ^ 2) : ℕ) : ZMod (349 ^ 2)) :=
    zmod_pow_of_powMod (by decide) (by decide) rfl
  rw [hp1, hp2, hp3] at hid
  have hv1 : powMod 2 (4 * 349 % 121452) (349 ^ 2) = 72957 := by decide +kernel
  have hv2 : powMod 2 (4 * 150769 % 121452) (349 ^ 2) = 110299 := by decide +kernel
  have hv3 : powMod 2 (4 * (349 * 150769) % 121452) (349 ^ 2) = 94943 := by decide +kernel
  rw [hv1, hv2, hv3] at hid
  exact (by decide +kernel : ¬ ((150769 : ZMod (349 ^ 2)) * ((72957 : ZMod (349 ^ 2)) + 1) *
    ((110299 : ZMod (349 ^ 2)) + 1) = ((94943 : ZMod (349 ^ 2)) + 1) * ((2 : ZMod (349 ^ 2)) ^ 4 + 1))) hid

private lemma kill_216289 {m k : ℕ} (hk_odd : Odd k) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (216289 : ℤ))
    (hc_dvd_pow : (216289 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 216289 := prime_of_isPrime6 (n := 216289) (steps := 77) (by decide +kernel)
  have h751p : Nat.Prime 751 := prime_of_isPrime6 (n := 751) (steps := 4) (by decide +kernel)
  have h9 : 3 ^ 2 ∣ k :=
    prime_pow_dvd_k_of_powMod_ne_one k 216289 3 2 2 24032 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h751 : 751 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 216289 751 1 1 288 hk_odd hq (by decide)
      h751p (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have hrk : 6759 ∣ k := by
    simpa using (by decide : Nat.Coprime (3 ^ 2) 751).mul_dvd_of_dvd_of_dvd h9 h751
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 216289 6759 hk_odd hq (by decide)
    (by decide) hrk (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have h3k : 3 ∣ k := dvd_trans ⟨3, by norm_num⟩ h9
  have heq := c_eq_phi_zmod_rpow (r := 3) (e := 4) (by norm_num) (by decide) h3k hk_dvd hc
  by_cases ha0 : a = 0
  · subst ha0; simp only [pow_zero, mul_one] at ha; subst ha
    rw [eval_cyclotomic_zmod_cast] at heq
    rw [show 8 * 6759 = 8 * (3 * 751) * 3 by norm_num] at heq
    rw [eval_cyclotomic_expand_dvd_zmod (by norm_num : Nat.Prime 3) (by decide)] at heq
    have hid := eval_cyclotomic_8_2p_zmod (M := 3 ^ 4) (p1 := 3) (p2 := 751)
      (by norm_num) h751p (by decide) (by decide) ((2 : ZMod (3 ^ 4)) ^ 3)
    rw [show ((2 : ℤ) : ZMod (3 ^ 4)) = (2 : ZMod (3 ^ 4)) by norm_num] at heq
    rw [heq] at hid
    have hper : ((2 : ZMod (3 ^ 4)) ^ 3) ^ 18 = 1 := by decide
    rw [pow_mod_of_pow_eq_one (by decide) hper (4 * 3),
      pow_mod_of_pow_eq_one (by decide) hper (4 * 751),
      pow_mod_of_pow_eq_one (by decide) hper (4 * (3 * 751))] at hid
    exact (by decide +kernel : ¬ ((216289 : ZMod (3 ^ 4)) * (((2 : ZMod (3 ^ 4)) ^ 3) ^ (4 * 3 % 18) + 1) *
      (((2 : ZMod (3 ^ 4)) ^ 3) ^ (4 * 751 % 18) + 1) =
      (((2 : ZMod (3 ^ 4)) ^ 3) ^ (4 * (3 * 751) % 18) + 1) * (((2 : ZMod (3 ^ 4)) ^ 3) ^ 4 + 1))) hid
  · rw [ha, show 6759 * 216289 ^ a = 3 * 2253 * 216289 ^ a by ring] at heq
    have hfix : ((2 : ZMod (3 ^ 4)) ^ 3) ^ 216289 = (2 : ZMod (3 ^ 4)) ^ 3 := by
      have hper : ((2 : ZMod (3 ^ 4)) ^ 3) ^ 18 = 1 := by decide
      rw [pow_mod_of_pow_eq_one (by decide) hper 216289]
      decide +kernel
    exact kill_ge1_of_cube_fixed (r := 3) (e := 4) (k0 := 2253) (q := 216289) (a := a)
      (by norm_num) (by decide) (by decide) hq (by decide) (by decide) (by decide) (by omega)
      heq hfix (by decide +kernel)

private lemma kill_234721 {m k : ℕ} (hk_odd : Odd k) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (234721 : ℤ))
    (hc_dvd_pow : (234721 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 234721 := prime_of_isPrime6 (n := 234721) (steps := 81) (by decide +kernel)
  have h163p : Nat.Prime 163 := prime_of_isPrime6 (n := 163) (steps := 2) (by decide +kernel)
  have h9 : 3 ^ 2 ∣ k :=
    prime_pow_dvd_k_of_powMod_ne_one k 234721 3 2 2 26080 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h5 : 5 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 234721 5 1 1 46944 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h163 : 163 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 234721 163 1 1 1440 hk_odd hq (by decide)
      h163p (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have hrk : 7335 ∣ k := by
    have h1 : 3 ^ 2 * 5 ∣ k := (by decide : Nat.Coprime (3 ^ 2) 5).mul_dvd_of_dvd_of_dvd h9 h5
    simpa using (by decide : Nat.Coprime (3 ^ 2 * 5) 163).mul_dvd_of_dvd_of_dvd h1 h163
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 234721 7335 hk_odd hq (by decide)
    (by decide) hrk (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have heq := c_eq_phi_zmod_rpow (r := 5) (e := 2) (by norm_num) (by decide) h5 hk_dvd hc
  by_cases ha0 : a = 0
  · subst ha0; simp only [pow_zero, mul_one] at ha; subst ha
    rw [eval_cyclotomic_zmod_cast] at heq
    rw [show 8 * 7335 = 8 * (3 * 5 * 163) * 3 by norm_num] at heq
    rw [eval_cyclotomic_expand_dvd_zmod (by norm_num : Nat.Prime 3) (by decide)] at heq
    have hid := eval_cyclotomic_8_3p_zmod (M := 5 ^ 2) (p1 := 3) (p2 := 5) (p3 := 163)
      (by norm_num) (by norm_num) h163p (by decide) (by decide) (by decide) ((2 : ZMod (5 ^ 2)) ^ 3)
    rw [show ((2 : ℤ) : ZMod (5 ^ 2)) = (2 : ZMod (5 ^ 2)) by norm_num] at heq
    rw [heq] at hid
    have hper : ((2 : ZMod (5 ^ 2)) ^ 3) ^ 20 = 1 := by decide
    rw [pow_mod_of_pow_eq_one (by decide) hper (4 * (3 * 5)),
      pow_mod_of_pow_eq_one (by decide) hper (4 * (3 * 163)),
      pow_mod_of_pow_eq_one (by decide) hper (4 * (5 * 163)),
      pow_mod_of_pow_eq_one (by decide) hper (4 * (3 * 5 * 163)),
      pow_mod_of_pow_eq_one (by decide) hper (4 * 3),
      pow_mod_of_pow_eq_one (by decide) hper (4 * 5),
      pow_mod_of_pow_eq_one (by decide) hper (4 * 163)] at hid
    exact (by decide +kernel : ¬ ((234721 : ZMod (5 ^ 2)) * (((2 : ZMod (5 ^ 2)) ^ 3) ^ (4 * (3 * 5) % 20) + 1) *
      (((2 : ZMod (5 ^ 2)) ^ 3) ^ (4 * (3 * 163) % 20) + 1) * (((2 : ZMod (5 ^ 2)) ^ 3) ^ (4 * (5 * 163) % 20) + 1) *
      (((2 : ZMod (5 ^ 2)) ^ 3) ^ 4 + 1) =
      (((2 : ZMod (5 ^ 2)) ^ 3) ^ (4 * (3 * 5 * 163) % 20) + 1) * (((2 : ZMod (5 ^ 2)) ^ 3) ^ (4 * 3 % 20) + 1) *
      (((2 : ZMod (5 ^ 2)) ^ 3) ^ (4 * 5 % 20) + 1) * (((2 : ZMod (5 ^ 2)) ^ 3) ^ (4 * 163 % 20) + 1))) hid
  · rw [ha] at heq
    have hfix : (2 : ZMod (5 ^ 2)) ^ 234721 = 2 := by
      have hper : (2 : ZMod (5 ^ 2)) ^ 20 = 1 := by decide
      rw [pow_mod_of_pow_eq_one (by decide) hper 234721]
      decide +kernel
    exact kill_ge1_of_base_fixed (r := 5) (e := 2) (rk := 7335) (q := 234721) (a := a)
      (by norm_num) (by decide) (by decide) hq (by decide) (by decide) (by omega)
      heq hfix (by decide +kernel)

private lemma kill_304081 {m k : ℕ} (hk_odd : Odd k) (hsq : Squarefree k)
    (hoddc : ¬ Even k.primeFactors.card) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (304081 : ℤ))
    (hc_dvd_pow : (304081 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 304081 := prime_of_isPrime6 (n := 304081) (steps := 92) (by decide +kernel)
  have h181p : Nat.Prime 181 := prime_of_isPrime6 (n := 181) (steps := 2) (by decide +kernel)
  have h181 : 181 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 304081 181 1 1 1680 hk_odd hq (by decide)
      h181p (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 304081 181 hk_odd hq (by decide)
    (by decide) h181 (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have hcard : (181 : ℕ).primeFactors.card = 1 := card_pf_1p h181p
  have ha0 : a = 0 := a_eq_zero_of_sqfree_parity hq (by decide) (by decide) hsq ha
    (by rw [hcard]; exact ⟨fun h => False.elim (hoddc h), fun h => False.elim ((by decide : ¬ Even 1) h)⟩)
  subst ha0; simp only [pow_zero, mul_one] at ha; subst ha
  have heq := c_eq_phi_zmod_rpow (r := 181) (e := 2) h181p (by decide) h181 hk_dvd hc
  rw [eval_cyclotomic_zmod_cast] at heq
  have hid := eval_cyclotomic_8_1p_zmod (M := 181 ^ 2) (p1 := 181) h181p (by decide) (2 : ZMod (181 ^ 2))
  rw [show ((2 : ℤ) : ZMod (181 ^ 2)) = (2 : ZMod (181 ^ 2)) by norm_num] at heq
  rw [heq] at hid
  have hp1 : (2 : ZMod (181 ^ 2)) ^ (4 * 181) = ((powMod 2 (4 * 181) (181 ^ 2) : ℕ) : ZMod (181 ^ 2)) :=
    zmod_pow_of_powMod (by decide) (by decide) rfl
  rw [hp1] at hid
  have hv1 : powMod 2 (4 * 181) (181 ^ 2) = 10876 := by decide +kernel
  rw [hv1] at hid
  exact (by decide +kernel : ¬ ((304081 : ZMod (181 ^ 2)) * ((2 : ZMod (181 ^ 2)) ^ 4 + 1) = (10876 : ZMod (181 ^ 2)) + 1)) hid

private lemma kill_334561 {m k : ℕ} (hk_odd : Odd k) (hnsq : ¬ Squarefree k) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (334561 : ℤ))
    (hc_dvd_pow : (334561 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 334561 := prime_of_isPrime6 (n := 334561) (steps := 96) (by decide +kernel)
  have h5 : 5 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 334561 5 1 1 66912 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h17 : 17 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 334561 17 1 1 19680 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h41 : 41 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 334561 41 1 1 8160 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have hrk : 3485 ∣ k := by
    have h1 : 5 * 17 ∣ k := (by decide : Nat.Coprime 5 17).mul_dvd_of_dvd_of_dvd h5 h17
    simpa using (by decide : Nat.Coprime (5 * 17) 41).mul_dvd_of_dvd_of_dvd h1 h41
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 334561 3485 hk_odd hq (by decide)
    (by decide) hrk (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have ha1 : 1 ≤ a := by
    by_contra h0; have : a = 0 := by omega
    subst this; simp only [pow_zero, mul_one] at ha; subst ha
    have hsq3485 : Squarefree 3485 := by
      have h1 : Squarefree (5 * 17) :=
        (Nat.squarefree_mul (by decide : Nat.Coprime 5 17)).mpr
          ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩
      simpa using (Nat.squarefree_mul (by decide : Nat.Coprime (5 * 17) 41)).mpr
        ⟨h1, (by norm_num : Nat.Prime 41).squarefree⟩
    exact hnsq hsq3485
  have heq := c_eq_phi_zmod_rpow (r := 5) (e := 2) (by norm_num) (by decide) h5 hk_dvd hc
  rw [ha] at heq
  have hfix : (2 : ZMod (5 ^ 2)) ^ 334561 = 2 := by
    have hper : (2 : ZMod (5 ^ 2)) ^ 20 = 1 := by decide
    rw [pow_mod_of_pow_eq_one (by decide) hper 334561]
    decide +kernel
  exact kill_ge1_of_base_fixed (r := 5) (e := 2) (rk := 3485) (q := 334561) (a := a)
    (by norm_num) (by decide) (by decide) hq (by decide) (by decide) ha1 heq hfix (by decide +kernel)

private lemma kill_368881 {m k : ℕ} (hk_odd : Odd k) (hsq : Squarefree k)
    (hevc : Even k.primeFactors.card) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (368881 : ℤ))
    (hc_dvd_pow : (368881 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 368881 := prime_of_isPrime6 (n := 368881) (steps := 101) (by decide +kernel)
  have h29 : 29 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 368881 29 1 1 12720 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h53 : 53 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 368881 53 1 1 6960 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have hrk : 1537 ∣ k := by
    simpa using (by decide : Nat.Coprime 29 53).mul_dvd_of_dvd_of_dvd h29 h53
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 368881 1537 hk_odd hq (by decide)
    (by decide) hrk (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have hcard : (1537 : ℕ).primeFactors.card = 2 := by
    rw [show (1537 : ℕ) = 29 * 53 by norm_num]
    exact card_pf_2p (by norm_num) (by norm_num) (by decide)
  have ha0 : a = 0 := a_eq_zero_of_sqfree_parity hq (by decide) (by decide) hsq ha
    (by rw [hcard]; exact ⟨fun _ => ⟨1, rfl⟩, fun _ => hevc⟩)
  subst ha0; simp only [pow_zero, mul_one] at ha; subst ha
  have heq := c_eq_phi_zmod_rpow (r := 29) (e := 2) (by norm_num) (by decide) h29 hk_dvd hc
  rw [eval_cyclotomic_zmod_cast] at heq
  have hid := eval_cyclotomic_8_2p_zmod (M := 29 ^ 2) (p1 := 29) (p2 := 53)
    (by norm_num) (by norm_num) (by decide) (by decide) (2 : ZMod (29 ^ 2))
  rw [show 8 * (29 * 53) = 8 * 1537 by norm_num] at hid
  rw [show ((2 : ℤ) : ZMod (29 ^ 2)) = (2 : ZMod (29 ^ 2)) by norm_num] at heq
  rw [heq] at hid
  have hper : (2 : ZMod (29 ^ 2)) ^ 812 = 1 := by decide +kernel
  rw [pow_mod_of_pow_eq_one (by decide) hper (4 * 29),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 53),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (29 * 53))] at hid
  exact (by decide +kernel : ¬ ((368881 : ZMod (29 ^ 2)) * ((2 : ZMod (29 ^ 2)) ^ (4 * 29 % 812) + 1) *
    ((2 : ZMod (29 ^ 2)) ^ (4 * 53 % 812) + 1) =
    ((2 : ZMod (29 ^ 2)) ^ (4 * (29 * 53) % 812) + 1) * ((2 : ZMod (29 ^ 2)) ^ 4 + 1))) hid

private lemma kill_377809 {m k : ℕ} (hk_odd : Odd k) (hsq : Squarefree k)
    (hoddc : ¬ Even k.primeFactors.card) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (377809 : ℤ))
    (hc_dvd_pow : (377809 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 377809 := prime_of_isPrime6 (n := 377809) (steps := 102) (by decide +kernel)
  have h463p : Nat.Prime 463 := prime_of_isPrime6 (n := 463) (steps := 3) (by decide +kernel)
  have h3 : 3 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 377809 3 1 1 125936 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h17 : 17 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 377809 17 1 1 22224 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h463 : 463 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 377809 463 1 1 816 hk_odd hq (by decide)
      h463p (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have hrk : 23613 ∣ k := by
    have h1 : 3 * 17 ∣ k := (by decide : Nat.Coprime 3 17).mul_dvd_of_dvd_of_dvd h3 h17
    simpa using (by decide : Nat.Coprime (3 * 17) 463).mul_dvd_of_dvd_of_dvd h1 h463
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 377809 23613 hk_odd hq (by decide)
    (by decide) hrk (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have hcard : (23613 : ℕ).primeFactors.card = 3 := by
    rw [show (23613 : ℕ) = 3 * 17 * 463 by norm_num]
    exact card_pf_3p (by norm_num) (by norm_num) h463p (by decide) (by decide)
  have ha0 : a = 0 := a_eq_zero_of_sqfree_parity hq (by decide) (by decide) hsq ha
    (by rw [hcard]; exact ⟨fun h => False.elim (hoddc h), fun h => False.elim ((by decide : ¬ Even 3) h)⟩)
  subst ha0; simp only [pow_zero, mul_one] at ha; subst ha
  have heq := c_eq_phi_zmod_rpow (r := 3) (e := 2) (by norm_num) (by decide) h3 hk_dvd hc
  rw [eval_cyclotomic_zmod_cast] at heq
  have hid := eval_cyclotomic_8_3p_zmod (M := 3 ^ 2) (p1 := 3) (p2 := 17) (p3 := 463)
    (by norm_num) (by norm_num) h463p (by decide) (by decide) (by decide) (2 : ZMod (3 ^ 2))
  rw [show 8 * (3 * 17 * 463) = 8 * 23613 by norm_num] at hid
  rw [show ((2 : ℤ) : ZMod (3 ^ 2)) = (2 : ZMod (3 ^ 2)) by norm_num] at heq
  rw [heq] at hid
  have hper : (2 : ZMod (3 ^ 2)) ^ 6 = 1 := by decide
  rw [pow_mod_of_pow_eq_one (by decide) hper (4 * (3 * 17)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (3 * 463)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (17 * 463)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (3 * 17 * 463)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 3),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 17),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 463)] at hid
  exact (by decide +kernel : ¬ ((377809 : ZMod (3 ^ 2)) * ((2 : ZMod (3 ^ 2)) ^ (4 * (3 * 17) % 6) + 1) *
    ((2 : ZMod (3 ^ 2)) ^ (4 * (3 * 463) % 6) + 1) * ((2 : ZMod (3 ^ 2)) ^ (4 * (17 * 463) % 6) + 1) *
    ((2 : ZMod (3 ^ 2)) ^ 4 + 1) =
    ((2 : ZMod (3 ^ 2)) ^ (4 * (3 * 17 * 463) % 6) + 1) * ((2 : ZMod (3 ^ 2)) ^ (4 * 3 % 6) + 1) *
    ((2 : ZMod (3 ^ 2)) ^ (4 * 17 % 6) + 1) * ((2 : ZMod (3 ^ 2)) ^ (4 * 463 % 6) + 1))) hid

private lemma kill_439009 {m k : ℕ} (hk_odd : Odd k) (hnsq : ¬ Squarefree k) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (439009 : ℤ))
    (hc_dvd_pow : (439009 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 439009 := prime_of_isPrime6 (n := 439009) (steps := 110) (by decide +kernel)
  have h269p : Nat.Prime 269 := prime_of_isPrime6 (n := 269) (steps := 2) (by decide +kernel)
  have h3 : 3 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 439009 3 1 1 146336 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h17 : 17 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 439009 17 1 1 25824 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h269 : 269 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 439009 269 1 1 1632 hk_odd hq (by decide)
      h269p (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have hrk : 13719 ∣ k := by
    have h1 : 3 * 17 ∣ k := (by decide : Nat.Coprime 3 17).mul_dvd_of_dvd_of_dvd h3 h17
    simpa using (by decide : Nat.Coprime (3 * 17) 269).mul_dvd_of_dvd_of_dvd h1 h269
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 439009 13719 hk_odd hq (by decide)
    (by decide) hrk (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have ha1 : 1 ≤ a := by
    by_contra h0; have : a = 0 := by omega
    subst this; simp only [pow_zero, mul_one] at ha; subst ha
    have hsq13719 : Squarefree 13719 := by
      have h1 : Squarefree (3 * 17) :=
        (Nat.squarefree_mul (by decide : Nat.Coprime 3 17)).mpr
          ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩
      simpa using (Nat.squarefree_mul (by decide : Nat.Coprime (3 * 17) 269)).mpr
        ⟨h1, h269p.squarefree⟩
    exact hnsq hsq13719
  have heq := c_eq_phi_zmod_rpow (r := 3) (e := 2) (by norm_num) (by decide) h3 hk_dvd hc
  rw [ha] at heq
  have hfix : (2 : ZMod (3 ^ 2)) ^ 439009 = 2 := by
    have hper : (2 : ZMod (3 ^ 2)) ^ 6 = 1 := by decide
    rw [pow_mod_of_pow_eq_one (by decide) hper 439009]
    decide +kernel
  exact kill_ge1_of_base_fixed (r := 3) (e := 2) (rk := 13719) (q := 439009) (a := a)
    (by norm_num) (by decide) (by decide) hq (by decide) (by decide) ha1 heq hfix (by decide +kernel)

private lemma kill_539089 {m k : ℕ} (hk_odd : Odd k) (hsq : Squarefree k)
    (hoddc : ¬ Even k.primeFactors.card) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (539089 : ℤ))
    (hc_dvd_pow : (539089 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 539089 := prime_of_isPrime6 (n := 539089) (steps := 122) (by decide +kernel)
  have h1021p : Nat.Prime 1021 := prime_of_isPrime6 (n := 1021) (steps := 5) (by decide +kernel)
  have h11 : 11 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 539089 11 1 1 49008 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h1021 : 1021 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 539089 1021 1 1 528 hk_odd hq (by decide)
      h1021p (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have hrk : 11231 ∣ k := by
    simpa using (by decide : Nat.Coprime 11 1021).mul_dvd_of_dvd_of_dvd h11 h1021
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 539089 11231 hk_odd hq (by decide)
    (by decide) hrk (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have hcard : (11231 : ℕ).primeFactors.card = 2 := by
    rw [show (11231 : ℕ) = 11 * 1021 by norm_num]
    exact card_pf_2p (by norm_num) h1021p (by decide)
  have ha1 : a = 1 := a_eq_one_of_sqfree_opp_parity hq (by decide) (by decide) hsq ha
    (by rw [hcard]; exact ⟨fun h => False.elim (hoddc h), fun h => False.elim (h ⟨1, rfl⟩)⟩)
  subst ha1; simp only [pow_one] at ha; subst ha
  have heq := c_eq_phi_zmod_rpow (r := 11) (e := 2) (by norm_num) (by decide) h11 hk_dvd hc
  rw [eval_cyclotomic_zmod_cast] at heq
  have hid := eval_cyclotomic_8_3p_zmod (M := 11 ^ 2) (p1 := 11) (p2 := 1021) (p3 := 539089)
    (by norm_num) h1021p hq (by decide) (by decide) (by decide) (2 : ZMod (11 ^ 2))
  rw [show 8 * (11 * 1021 * 539089) = 8 * (11231 * 539089) by norm_num] at hid
  rw [show ((2 : ℤ) : ZMod (11 ^ 2)) = (2 : ZMod (11 ^ 2)) by norm_num] at heq
  rw [heq] at hid
  have hper : (2 : ZMod (11 ^ 2)) ^ 110 = 1 := by decide +kernel
  rw [pow_mod_of_pow_eq_one (by decide) hper (4 * (11 * 1021)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (11 * 539089)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (1021 * 539089)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (11 * 1021 * 539089)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 11),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 1021),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 539089)] at hid
  exact (by decide +kernel : ¬ ((539089 : ZMod (11 ^ 2)) * ((2 : ZMod (11 ^ 2)) ^ (4 * (11 * 1021) % 110) + 1) *
    ((2 : ZMod (11 ^ 2)) ^ (4 * (11 * 539089) % 110) + 1) * ((2 : ZMod (11 ^ 2)) ^ (4 * (1021 * 539089) % 110) + 1) *
    ((2 : ZMod (11 ^ 2)) ^ 4 + 1) =
    ((2 : ZMod (11 ^ 2)) ^ (4 * (11 * 1021 * 539089) % 110) + 1) * ((2 : ZMod (11 ^ 2)) ^ (4 * 11 % 110) + 1) *
    ((2 : ZMod (11 ^ 2)) ^ (4 * 1021 % 110) + 1) * ((2 : ZMod (11 ^ 2)) ^ (4 * 539089 % 110) + 1))) hid

private lemma kill_572881 {m k : ℕ} (hk_odd : Odd k) (hsq : Squarefree k)
    (hoddc : ¬ Even k.primeFactors.card) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (572881 : ℤ))
    (hc_dvd_pow : (572881 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 572881 := prime_of_isPrime6 (n := 572881) (steps := 126) (by decide +kernel)
  have h7 : 7 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 572881 7 1 1 81840 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h11 : 11 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 572881 11 1 1 52080 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h31 : 31 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 572881 31 1 1 18480 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have hrk : 2387 ∣ k := by
    have h1 : 7 * 11 ∣ k := (by decide : Nat.Coprime 7 11).mul_dvd_of_dvd_of_dvd h7 h11
    simpa using (by decide : Nat.Coprime (7 * 11) 31).mul_dvd_of_dvd_of_dvd h1 h31
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 572881 2387 hk_odd hq (by decide)
    (by decide) hrk (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have hcard : (2387 : ℕ).primeFactors.card = 3 := by
    rw [show (2387 : ℕ) = 7 * 11 * 31 by norm_num]
    exact card_pf_3p (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  have ha0 : a = 0 := a_eq_zero_of_sqfree_parity hq (by decide) (by decide) hsq ha
    (by rw [hcard]; exact ⟨fun h => False.elim (hoddc h), fun h => False.elim ((by decide : ¬ Even 3) h)⟩)
  subst ha0; simp only [pow_zero, mul_one] at ha; subst ha
  have heq := c_eq_phi_zmod_rpow (r := 7) (e := 2) (by norm_num) (by decide) h7 hk_dvd hc
  rw [eval_cyclotomic_zmod_cast] at heq
  have hid := eval_cyclotomic_8_3p_zmod (M := 7 ^ 2) (p1 := 7) (p2 := 11) (p3 := 31)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (2 : ZMod (7 ^ 2))
  rw [show 8 * (7 * 11 * 31) = 8 * 2387 by norm_num] at hid
  rw [show ((2 : ℤ) : ZMod (7 ^ 2)) = (2 : ZMod (7 ^ 2)) by norm_num] at heq
  rw [heq] at hid
  have hper : (2 : ZMod (7 ^ 2)) ^ 21 = 1 := by decide
  rw [pow_mod_of_pow_eq_one (by decide) hper (4 * (7 * 11)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (7 * 31)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (11 * 31)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (7 * 11 * 31)),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 7),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 11),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 31)] at hid
  exact (by decide +kernel : ¬ ((572881 : ZMod (7 ^ 2)) * ((2 : ZMod (7 ^ 2)) ^ (4 * (7 * 11) % 21) + 1) *
    ((2 : ZMod (7 ^ 2)) ^ (4 * (7 * 31) % 21) + 1) * ((2 : ZMod (7 ^ 2)) ^ (4 * (11 * 31) % 21) + 1) *
    ((2 : ZMod (7 ^ 2)) ^ 4 + 1) =
    ((2 : ZMod (7 ^ 2)) ^ (4 * (7 * 11 * 31) % 21) + 1) * ((2 : ZMod (7 ^ 2)) ^ (4 * 7 % 21) + 1) *
    ((2 : ZMod (7 ^ 2)) ^ (4 * 11 % 21) + 1) * ((2 : ZMod (7 ^ 2)) ^ (4 * 31 % 21) + 1))) hid

private lemma kill_596209 {m k : ℕ} (hk_odd : Odd k) (hsq : Squarefree k)
    (hevc : Even k.primeFactors.card) (hk_dvd : k ∣ m ^ 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (596209 : ℤ))
    (hc_dvd_pow : (596209 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hq : Nat.Prime 596209 := prime_of_isPrime6 (n := 596209) (steps := 128) (by decide +kernel)
  have h12421p : Nat.Prime 12421 := prime_of_isPrime6 (n := 12421) (steps := 18) (by decide +kernel)
  have h3 : 3 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 596209 3 1 1 198736 hk_odd hq (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have h12421 : 12421 ∣ k := by
    simpa using prime_pow_dvd_k_of_powMod_ne_one k 596209 12421 1 1 48 hk_odd hq (by decide)
      h12421p (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hc_dvd_pow
  have hrk : 37263 ∣ k := by
    simpa using (by decide : Nat.Coprime 3 12421).mul_dvd_of_dvd_of_dvd h3 h12421
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 596209 37263 hk_odd hq (by decide)
    (by decide) hrk (by decide +kernel) (hc ▸ dvd_mul_left _ _)
  have hcard : (37263 : ℕ).primeFactors.card = 2 := by
    rw [show (37263 : ℕ) = 3 * 12421 by norm_num]
    exact card_pf_2p (by norm_num) h12421p (by decide)
  have ha0 : a = 0 := a_eq_zero_of_sqfree_parity hq (by decide) (by decide) hsq ha
    (by rw [hcard]; exact ⟨fun _ => ⟨1, rfl⟩, fun _ => hevc⟩)
  subst ha0; simp only [pow_zero, mul_one] at ha; subst ha
  have heq := c_eq_phi_zmod_rpow (r := 3) (e := 2) (by norm_num) (by decide) h3 hk_dvd hc
  rw [eval_cyclotomic_zmod_cast] at heq
  have hid := eval_cyclotomic_8_2p_zmod (M := 3 ^ 2) (p1 := 3) (p2 := 12421)
    (by norm_num) h12421p (by decide) (by decide) (2 : ZMod (3 ^ 2))
  rw [show 8 * (3 * 12421) = 8 * 37263 by norm_num] at hid
  rw [show ((2 : ℤ) : ZMod (3 ^ 2)) = (2 : ZMod (3 ^ 2)) by norm_num] at heq
  rw [heq] at hid
  have hper : (2 : ZMod (3 ^ 2)) ^ 6 = 1 := by decide
  rw [pow_mod_of_pow_eq_one (by decide) hper (4 * 3),
    pow_mod_of_pow_eq_one (by decide) hper (4 * 12421),
    pow_mod_of_pow_eq_one (by decide) hper (4 * (3 * 12421))] at hid
  exact (by decide +kernel : ¬ ((596209 : ZMod (3 ^ 2)) * ((2 : ZMod (3 ^ 2)) ^ (4 * 3 % 6) + 1) *
    ((2 : ZMod (3 ^ 2)) ^ (4 * 12421 % 6) + 1) =
    ((2 : ZMod (3 ^ 2)) ^ (4 * (3 * 12421) % 6) + 1) * ((2 : ZMod (3 ^ 2)) ^ 4 + 1))) hid

private lemma elim_survivors {m k c : ℕ} (hm : 100000 < m)
    (hp : ((2 * m) ^ 4 + 1).Prime) (hk_odd : Odd k) (hk143 : 143 ≤ k) (hk_dvd : k ∣ m ^ 4)
    (hbr_spec : (c % 512 = 241 → Squarefree k ∧ Even k.primeFactors.card) ∧
      (c % 512 = 465 → Squarefree k ∧ ¬ Even k.primeFactors.card) ∧
      (c % 512 = 225 → ¬ Squarefree k))
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (c : ℤ))
    (hc_dvd_pow : (c : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1)
    (hsurv : isSurvivor c = true) : False := by
  unfold isSurvivor at hsurv
  simp only [Bool.or_eq_true, beq_iff_eq] at hsurv
  rcases hsurv with (((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · exact kill_58081 hm hp hk_odd hk143 hc hc_dvd_pow
  · exact kill_631249 hm hp hk_odd hk143 hc hc_dvd_pow
  · exact kill_116689 hk_odd (hbr_spec.2.1 (by decide)).1 (hbr_spec.2.1 (by decide)).2 hk_dvd hc hc_dvd_pow
  · exact kill_147409 hk_odd (hbr_spec.2.1 (by decide)).1 (hbr_spec.2.1 (by decide)).2 hk_dvd hc hc_dvd_pow
  · exact kill_150769 hk_odd (hbr_spec.1 (by decide)).1 (hbr_spec.1 (by decide)).2 hk_dvd hc hc_dvd_pow
  · exact kill_216289 hk_odd hk_dvd hc hc_dvd_pow
  · exact kill_234721 hk_odd hk_dvd hc hc_dvd_pow
  · exact kill_304081 hk_odd (hbr_spec.2.1 (by decide)).1 (hbr_spec.2.1 (by decide)).2 hk_dvd hc hc_dvd_pow
  · exact kill_334561 hk_odd (hbr_spec.2.2 (by decide)) hk_dvd hc hc_dvd_pow
  · exact kill_368881 hk_odd (hbr_spec.1 (by decide)).1 (hbr_spec.1 (by decide)).2 hk_dvd hc hc_dvd_pow
  · exact kill_377809 hk_odd (hbr_spec.2.1 (by decide)).1 (hbr_spec.2.1 (by decide)).2 hk_dvd hc hc_dvd_pow
  · exact kill_439009 hk_odd (hbr_spec.2.2 (by decide)) hk_dvd hc hc_dvd_pow
  · exact kill_539089 hk_odd (hbr_spec.2.1 (by decide)).1 (hbr_spec.2.1 (by decide)).2 hk_dvd hc hc_dvd_pow
  · exact kill_572881 hk_odd (hbr_spec.2.1 (by decide)).1 (hbr_spec.2.1 (by decide)).2 hk_dvd hc hc_dvd_pow
  · exact kill_596209 hk_odd (hbr_spec.1 (by decide)).1 (hbr_spec.1 (by decide)).2 hk_dvd hc hc_dvd_pow

private lemma run_cert_list {m k c r7680 qMin br len : ℕ} {ls : List Cert}
    (hm : 100000 < m) (hp : ((2 * m) ^ 4 + 1).Prime) (hk_odd : Odd k) (hk143 : 143 ≤ k)
    (hk_dvd : k ∣ m ^ 4) (hc_ge : 35569 ≤ c) (hc_lt : c < 1000000)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (c : ℤ))
    (hc_dvd_pow : (c : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1)
    (hok : checkCertList r7680 qMin br ls = true) (hlen : ls.length = len)
    (hb0 : br = 0 → Squarefree k ∧ Even k.primeFactors.card)
    (hb1 : br = 1 → Squarefree k ∧ ¬ Even k.primeFactors.card)
    (hs0 : c % 512 = 241 → Squarefree k ∧ Even k.primeFactors.card)
    (hs1 : c % 512 = 465 → Squarefree k ∧ ¬ Even k.primeFactors.card)
    (hs2 : c % 512 = 225 → ¬ Squarefree k)
    (hmodZ : (c : ℤ) % 7680 = (r7680 : ℤ))
    (hlo : r7680 + 7680 * (qMin - 1) < 35569) (hq1 : 1 ≤ qMin)
    (hhi : 1000000 ≤ r7680 + 7680 * (qMin + len)) : False := by
  have hmod : c % 7680 = r7680 := by exact_mod_cast hmodZ
  have hqge : qMin ≤ c / 7680 := by omega
  have hqlt : c / 7680 - qMin < ls.length := by rw [hlen]; omega
  have hcert := checkCertListAux_spec r7680 br ls qMin (c / 7680 - qMin) hok hqlt
  have hceq : r7680 + 7680 * (qMin + (c / 7680 - qMin)) = c := by omega
  rw [hceq] at hcert
  have hsurv := elim_of_checkCert hm hp hk_odd (by omega) ⟨hb0, hb1⟩ hc hc_dvd_pow _ hcert
  exact elim_survivors hm hp hk_odd hk143 hk_dvd ⟨hs0, hs1, hs2⟩ hc hc_dvd_pow hsurv

theorem h2_main : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro m k hm hodd hp hk_odd htot80 hk143 hk_dvd hord2 hphi_ge hphi_lt hphi_dvd
  clear htot80 hord2
  set p : ℕ := (2 * m) ^ 4 + 1 with hp_def
  set Φ : ℤ := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) with hΦ_def
  have hp2_pos : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by positivity
  obtain ⟨cZ, hcZ⟩ := hphi_dvd
  have hcZ_ge : 35569 ≤ cZ := by nlinarith
  have hcZ_lt : cZ < 1000000 := by nlinarith
  set c : ℕ := cZ.toNat
  have hc_eq : (c : ℤ) = cZ := Int.toNat_of_nonneg (by omega)
  have hc_ge : 35569 ≤ c := by omega
  have hc_lt : c < 1000000 := by omega
  have hc : Φ = ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) * (c : ℤ) := by
    rw [hc_eq]; exact hcZ
  have hc_dvd_pow : (c : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
    dvd_trans ⟨((p ^ 2 : ℕ) : ℤ), by linarith [hc]⟩ (eval_cyclotomic_eight_dvd_pow_add_one k hk_odd)
  have hp2_mod512 : ((p ^ 2 : ℕ) : ℤ) % 512 = 289 := sq_mod_512_of_odd m hodd
  have hp2_mod15 : ((p ^ 2 : ℕ) : ℤ) % 15 = 1 ∨ ((p ^ 2 : ℕ) : ℤ) % 15 = 4 := sq_mod_15 m
  have hΦ_mod4096 := eval_two_cyclotomic_eight_mul_mod_4096 k hk_odd
  have hΦ_mod15 : Φ % 15 = 1 := eval_cyclotomic_eight_mul_mod_15 k hk_odd (by omega)
  have hc_mod15 : (c : ℤ) % 15 = 1 ∨ (c : ℤ) % 15 = 4 := by
    have hmul15 : ((((p ^ 2 : ℕ) : ℤ) % 15) * ((c : ℤ) % 15)) % 15 = 1 := by
      rw [← Int.mul_emod, ← hc, hΦ_mod15]
    rcases hp2_mod15 with h1 | h4
    · left; rw [h1, one_mul, Int.emod_emod] at hmul15; exact hmul15
    · right; rw [h4] at hmul15; omega
  have hc_mod512_eq : (c : ℤ) % 512 = (225 * (Φ % 512)) % 512 := by
    have hmul512 : (289 * ((c : ℤ) % 512)) % 512 = Φ % 512 := by
      calc (289 * ((c : ℤ) % 512)) % 512
          = ((((p ^ 2 : ℕ) : ℤ) % 512) * ((c : ℤ) % 512)) % 512 := by rw [hp2_mod512]
        _ = (((p ^ 2 : ℕ) : ℤ) * (c : ℤ)) % 512 := (Int.mul_emod _ _ _).symm
        _ = Φ % 512 := by rw [← hc]
    have hsimp : (225 * (289 * ((c : ℤ) % 512))) % 512 = (c : ℤ) % 512 := by
      have : 225 * (289 * ((c : ℤ) % 512)) = (c : ℤ) % 512 + 512 * (127 * ((c : ℤ) % 512)) := by ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_emod]
    calc (c : ℤ) % 512
        = (225 * (289 * ((c : ℤ) % 512))) % 512 := hsimp.symm
      _ = (225 % 512 * ((289 * ((c : ℤ) % 512)) % 512)) % 512 := Int.mul_emod _ _ _
      _ = (225 % 512 * (Φ % 512)) % 512 := by rw [hmul512]
      _ = (225 % 512 * ((Φ % 512) % 512)) % 512 := by rw [Int.emod_emod]
      _ = (225 * (Φ % 512)) % 512 := (Int.mul_emod _ _ _).symm
  have hΦ_mod512_spec :
      (Φ % 512 = 17 ∧ Squarefree k ∧ Even k.primeFactors.card) ∨
      (Φ % 512 = 241 ∧ Squarefree k ∧ ¬ Even k.primeFactors.card) ∨
      (Φ % 512 = 1 ∧ ¬ Squarefree k) := by
    by_cases hsq : Squarefree k
    · by_cases hevc : Even k.primeFactors.card
      · left; rw [if_pos hsq, if_pos hevc] at hΦ_mod4096; exact ⟨by omega, hsq, hevc⟩
      · right; left; rw [if_pos hsq, if_neg hevc] at hΦ_mod4096; exact ⟨by omega, hsq, hevc⟩
    · right; right; rw [if_neg hsq] at hΦ_mod4096; exact ⟨by omega, hsq⟩
  rcases hΦ_mod512_spec with ⟨hΦ17, hsq, hevc⟩ | ⟨hΦ241, hsq, hoddc⟩ | ⟨hΦ1, hnsq⟩
  · have hc512 : (c : ℤ) % 512 = 241 := by rw [hc_mod512_eq, hΦ17]; norm_num
    have hc512N : c % 512 = 241 := by exact_mod_cast hc512
    rcases hc_mod15 with h1 | h4
    · have h7680 : (c : ℤ) % 7680 = 241 :=
        crt_7680 hc512 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact run_cert_list hm hp hk_odd hk143 hk_dvd hc_ge hc_lt hc hc_dvd_pow
        certs_241_ok certs_241_len (fun _ => ⟨hsq, hevc⟩) (fun h => by norm_num at h)
        (fun _ => ⟨hsq, hevc⟩) (fun h => by rw [hc512N] at h; norm_num at h)
        (fun h => by rw [hc512N] at h; norm_num at h) h7680 (by decide) (by decide) (by decide)
    · have h7680 : (c : ℤ) % 7680 = 4849 :=
        crt_7680 hc512 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact run_cert_list hm hp hk_odd hk143 hk_dvd hc_ge hc_lt hc hc_dvd_pow
        certs_4849_ok certs_4849_len (fun _ => ⟨hsq, hevc⟩) (fun h => by norm_num at h)
        (fun _ => ⟨hsq, hevc⟩) (fun h => by rw [hc512N] at h; norm_num at h)
        (fun h => by rw [hc512N] at h; norm_num at h) h7680 (by decide) (by decide) (by decide)
  · have hc512 : (c : ℤ) % 512 = 465 := by rw [hc_mod512_eq, hΦ241]; norm_num
    have hc512N : c % 512 = 465 := by exact_mod_cast hc512
    rcases hc_mod15 with h1 | h4
    · have h7680 : (c : ℤ) % 7680 = 4561 :=
        crt_7680 hc512 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact run_cert_list hm hp hk_odd hk143 hk_dvd hc_ge hc_lt hc hc_dvd_pow
        certs_4561_ok certs_4561_len (fun h => by norm_num at h) (fun _ => ⟨hsq, hoddc⟩)
        (fun h => by rw [hc512N] at h; norm_num at h) (fun _ => ⟨hsq, hoddc⟩)
        (fun h => by rw [hc512N] at h; norm_num at h) h7680 (by decide) (by decide) (by decide)
    · have h7680 : (c : ℤ) % 7680 = 1489 :=
        crt_7680 hc512 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact run_cert_list hm hp hk_odd hk143 hk_dvd hc_ge hc_lt hc hc_dvd_pow
        certs_1489_ok certs_1489_len (fun h => by norm_num at h) (fun _ => ⟨hsq, hoddc⟩)
        (fun h => by rw [hc512N] at h; norm_num at h) (fun _ => ⟨hsq, hoddc⟩)
        (fun h => by rw [hc512N] at h; norm_num at h) h7680 (by decide) (by decide) (by decide)
  · have hc512 : (c : ℤ) % 512 = 225 := by rw [hc_mod512_eq, hΦ1]; norm_num
    have hc512N : c % 512 = 225 := by exact_mod_cast hc512
    rcases hc_mod15 with h1 | h4
    · have h7680 : (c : ℤ) % 7680 = 4321 :=
        crt_7680 hc512 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact run_cert_list hm hp hk_odd hk143 hk_dvd hc_ge hc_lt hc hc_dvd_pow
        certs_4321_ok certs_4321_len (fun h => by norm_num at h) (fun h => by norm_num at h)
        (fun h => by rw [hc512N] at h; norm_num at h) (fun h => by rw [hc512N] at h; norm_num at h)
        (fun _ => hnsq) h7680 (by decide) (by decide) (by decide)
    · have h7680 : (c : ℤ) % 7680 = 1249 :=
        crt_7680 hc512 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact run_cert_list hm hp hk_odd hk143 hk_dvd hc_ge hc_lt hc hc_dvd_pow
        certs_1249_ok certs_1249_len (fun h => by norm_num at h) (fun h => by norm_num at h)
        (fun h => by rw [hc512N] at h; norm_num at h) (fun h => by rw [hc512N] at h; norm_num at h)
        (fun _ => hnsq) h7680 (by decide) (by decide) (by decide)

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2.h2_main
