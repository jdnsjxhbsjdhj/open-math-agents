import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H2:
-- Sharp 7680-adic and cyclotomic cofactor obstruction for odd m > 30000 with p = (2*m)^4 + 1 prime,
-- odd k > 1, and 241 * p^2 <= Phi_{8k}(2) < 35569 * p^2.
-- Exact mod 4096 and mod 15 characterizations of Phi_{8k}(2) and p^2 restrict the cofactor c = Phi_{8k}(2) / p^2
-- to 6 residue classes mod 7680 (29 integers in [241, 35568]).
-- 23 values are eliminated by 2-adic order obstructions on prime divisors of 2^(4k) + 1;
-- 2 values (15601, 35281) force a prime square to divide k, contradicting squarefreeness of k;
-- 1 value (16609 = 17 * 977) forces k = 17^a and 61 | k;
-- 3 values (241, 1489, 4561) pin down k in {723, 138477, 285} and fail quadratic reciprocity mod 7 or 13.

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2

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

private def noDvdLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, d =>
    match Nat.beq (n % d) 0 with
    | true => false
    | false => noDvdLoop n steps (d + 1)

private lemma noDvdLoop_spec (n : ℕ) :
    ∀ steps d : ℕ, noDvdLoop n steps d = true → ∀ x : ℕ, d ≤ x → x < d + steps → ¬ (x ∣ n)
  | 0, d, _, x, hdx, hxl => by omega
  | steps + 1, d, htrue, x, hdx, hxl => by
    simp only [noDvdLoop] at htrue
    cases hdiv : Nat.beq (n % d) 0
    · rw [hdiv] at htrue
      by_cases hxd : x = d
      · subst hxd
        intro hd
        have h0 : n % x = 0 := Nat.mod_eq_zero_of_dvd hd
        rw [h0] at hdiv
        exact Bool.noConfusion hdiv
      · exact noDvdLoop_spec n steps (d + 1) htrue x (by omega) (by omega)
    · rw [hdiv] at htrue
      exact Bool.noConfusion htrue

private lemma prime_of_noDvdLoop (n limit : ℕ) (hn : 2 ≤ n) (hlim1 : 1 ≤ limit)
    (hlim : n < (limit + 1) * (limit + 1)) (hcheck : noDvdLoop n (limit - 1) 2 = true) :
    n.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hn, ?_⟩
  intro m hm2 hmlt hmdvd
  obtain ⟨k, hk⟩ := hmdvd
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 0 ∨ k = 1 := by omega
    rcases hk1 with rfl | rfl <;> omega
  have hmin : m ≤ limit ∨ k ≤ limit := by
    by_contra hboth
    have h1 : limit + 1 ≤ m := by omega
    have h2 : limit + 1 ≤ k := by omega
    have hmul : (limit + 1) * (limit + 1) ≤ m * k := Nat.mul_le_mul h1 h2
    omega
  rcases hmin with hm_le | hk_le
  · exact noDvdLoop_spec n (limit - 1) 2 hcheck m hm2 (by omega) ⟨k, hk⟩
  · exact noDvdLoop_spec n (limit - 1) 2 hcheck k hk2 (by omega) ⟨m, by rw [hk, mul_comm]⟩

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
  have hk_pos : 0 < k := by
    obtain ⟨j, hj⟩ := hk
    omega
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
    have hk_pos : 0 < k := by
      obtain ⟨j, hj⟩ := hk
      omega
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
      have hr_odd : Odd r := odd_of_dvd_odd hk hrk
      exact ih r hr_lt hr_odd
    have h4096_dvd : (4096 : ℤ) ∣ a ^ (4 * k) := by
      obtain ⟨t, rfl⟩ := h8
      have h1 : (8 * t) ^ (4 * k) = ((8 * t) ^ 4) ^ k := by rw [← pow_mul]
      rw [h1]
      have h2 : (4096 : ℤ) ∣ (8 * t) ^ 4 := ⟨t ^ 4, by ring⟩
      have h3 : (8 * t) ^ 4 ∣ ((8 * t) ^ 4) ^ k := dvd_pow_self _ (by omega)
      exact dvd_trans h2 h3
    have hrhs : (a ^ (4 * k) + 1) % 4096 = 1 := by
      obtain ⟨u, hu⟩ := h4096_dvd
      rw [hu]
      omega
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
    have hk_pos : 0 < k := by
      obtain ⟨j, hj⟩ := hk
      omega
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
        intro hq2
        rw [hq2] at hq_dvd
        obtain ⟨j, hj⟩ := hk
        obtain ⟨t, ht⟩ := hq_dvd
        omega
      have hq_ge3 : 3 ≤ q := by
        have := hq_prime.two_le
        omega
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
      have h8k_eq : 8 * k' * q = 8 * k := by
        rw [mul_assoc, hk_eq]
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
          intro _ h
          exact False.elim (hq_ndvdk' h)
        have hcard : k.primeFactors.card = k'.primeFactors.card + 1 := by
          rw [hpf_eq, Finset.card_insert_of_notMem hq_not_mem]
        have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq_prime hq_dvd8 ℤ
        have hev := congrArg (Polynomial.eval (2 : ℤ)) hexp
        rw [Polynomial.expand_eval, Polynomial.eval_mul, h8k_eq] at hev
        have hih := ih k' hk'_lt hk'_odd
        set A : ℤ := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ)
        set B : ℤ := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k') ℤ)
        have hAB : (A * B) % 4096 = 1 := by
          rw [← hev]
          exact hexp_mod
        rw [Int.mul_emod] at hAB
        by_cases hsq' : Squarefree k'
        · have hsq : Squarefree k := hsq_iff.mpr hsq'
          rw [if_pos hsq]
          rw [if_pos hsq'] at hih
          by_cases hev' : Even k'.primeFactors.card
          · have hodd_card : ¬ Even k.primeFactors.card := by
              obtain ⟨r, hr⟩ := hev'
              intro ⟨s, hs⟩
              omega
            rw [if_neg hodd_card]
            rw [if_pos hev'] at hih
            rw [hih] at hAB
            have hinv : ((A % 4096) * 17 * 241) % 4096 = 241 := by
              rw [Int.mul_emod, hAB]
              norm_num
            have hsimp : ((A % 4096) * 17 * 241) % 4096 = A % 4096 := by
              have : (A % 4096) * 17 * 241 = A % 4096 + 4096 * (A % 4096) := by ring
              rw [this, Int.add_mul_emod_self_left, Int.emod_emod]
            rw [← hsimp]
            exact hinv
          · have hev_card : Even k.primeFactors.card := by
              have hodd' : Odd k'.primeFactors.card := Nat.not_even_iff_odd.mp hev'
              obtain ⟨r, hr⟩ := hodd'
              exact ⟨r + 1, by omega⟩
            rw [if_pos hev_card]
            rw [if_neg hev'] at hih
            rw [hih] at hAB
            have hinv : ((A % 4096) * 241 * 17) % 4096 = 17 := by
              rw [Int.mul_emod, hAB]
              norm_num
            have hsimp : ((A % 4096) * 241 * 17) % 4096 = A % 4096 := by
              have : (A % 4096) * 241 * 17 = A % 4096 + 4096 * (A % 4096) := by ring
              rw [this, Int.add_mul_emod_self_left, Int.emod_emod]
            rw [← hsimp]
            exact hinv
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
    obtain ⟨j, rfl⟩ := hk
    obtain ⟨t, ht⟩ := h2k
    omega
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
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcast, sub_self]
  obtain ⟨t, ht⟩ := hdvd15
  omega

private lemma sq_mod_512_of_odd (m : ℕ) (hodd : Odd m) :
    ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) % 512 = 289 := by
  obtain ⟨j, rfl⟩ := hodd
  rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hrew : ((((2 * (2 * (r + r) + 1)) ^ 4 + 1) ^ 2 : ℕ) : ℤ) =
        289 + 512 * (17 * (r : ℤ) + 230 * r ^ 2 + 1808 * r ^ 3 + 8976 * r ^ 4 +
          28672 * r ^ 5 + 57344 * r ^ 6 + 65536 * r ^ 7 + 32768 * r ^ 8) := by
      push_cast
      ring
    rw [hrew, Int.add_mul_emod_self_left]
    norm_num
  · have hrew : ((((2 * (2 * (2 * r + 1) + 1)) ^ 4 + 1) ^ 2 : ℕ) : ℤ) =
        289 + 512 * (3285 + 35019 * (r : ℤ) + 163350 * r ^ 2 + 435504 * r ^ 3 + 725776 * r ^ 4 +
          774144 * r ^ 5 + 516096 * r ^ 6 + 196608 * r ^ 7 + 32768 * r ^ 8) := by
      push_cast
      ring
    rw [hrew, Int.add_mul_emod_self_left]
    norm_num

private lemma sq_mod_15 (m : ℕ) :
    ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) % 15 = 1 ∨
    ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) % 15 = 4 := by
  have hz : ∀ x : ZMod 15, ((2 * x) ^ 4 + 1) ^ 2 = 1 ∨ ((2 * x) ^ 4 + 1) ^ 2 = 4 := by
    decide
  rcases hz (m : ZMod 15) with h1 | h4
  · left
    have hd : ((15 : ℕ) : ℤ) ∣ ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h1, sub_self]
    obtain ⟨t, ht⟩ := hd
    omega
  · right
    have hd : ((15 : ℕ) : ℤ) ∣ ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) - 4 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h4, sub_self]
    obtain ⟨t, ht⟩ := hd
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
      intro h2
      obtain ⟨j, hj⟩ := hr_odd
      obtain ⟨t, ht⟩ := h2
      omega
    exact h2r.pow_right e
  have hru : r ∣ u := hcop.dvd_of_dvd_mul_left hr_dvd_prod
  obtain ⟨w, hw⟩ := hru
  have hw_odd : Odd w := odd_of_dvd_odd hu ⟨r, by rw [hw, mul_comm]⟩
  have h4u_neg : (2 : ZMod q) ^ (4 * u) = -1 := by
    rw [hw, show 4 * (r * w) = 4 * r * w by ring, pow_mul, h4r_neg, hw_odd.neg_one_pow]
  have hpm : (2 : ZMod q) ^ (4 * u) = ((powMod 2 (4 * u) q : ℕ) : ZMod q) :=
    zmod_pow_of_powMod (by omega) h4u rfl
  have hneg1 : (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
    have hq1_pos : 1 ≤ q := by omega
    rw [Nat.cast_sub hq1_pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have heqZ : ((powMod 2 (4 * u) q : ℕ) : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
    rw [← hpm, h4u_neg, hneg1]
  have hval := congrArg ZMod.val heqZ
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  have hlt1 : powMod 2 (4 * u) q < q := by
    rw [powMod_eq (by omega) h4u]
    exact Nat.mod_lt _ (by omega)
  have hlt2 : q - 1 < q := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  exact hpow hval

private lemma prime_pow_dvd_k_of_powMod_ne_one
    (k q ℓ e t : ℕ) (hk : Odd k) (hq : q.Prime) (hq2 : 2 < q)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (he : 1 ≤ e) (hexp : ℓ ^ (e - 1) * t < 2 ^ 20)
    (hq1 : q - 1 = ℓ ^ e * t)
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
  have hd_dvd_q1 : d ∣ ℓ ^ e * t := by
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
      have h1 : ℓ ^ e ∣ ℓ ^ a := Nat.pow_dvd_pow ℓ hale
      have h2 : ℓ ^ a ∣ d := ⟨s, hds.symm⟩
      exact hnd (dvd_trans h1 h2)
    have hnd_s : ¬ (ℓ ∣ s) := Nat.not_dvd_ordCompl hℓ (by omega)
    have hcop_s : Nat.Coprime s (ℓ ^ e) := ((hℓ.coprime_iff_not_dvd.mpr hnd_s).symm).pow_right e
    have hs_dvd : s ∣ t := hcop_s.dvd_of_dvd_mul_left (dvd_trans ⟨ℓ ^ a, by rw [← hds, mul_comm]⟩ hd_dvd_q1)
    have ha_dvd : ℓ ^ a ∣ ℓ ^ (e - 1) := Nat.pow_dvd_pow ℓ (by omega)
    have hd_dvd_exp : d ∣ ℓ ^ (e - 1) * t := by
      rw [← hds]
      exact Nat.mul_dvd_mul ha_dvd hs_dvd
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
      have hv_lt : v < u := by
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      obtain ⟨a, ha⟩ := ih v hv_lt hv_pos (fun s hs hsv => hall s hs (dvd_trans hsv ⟨q, by rw [hv, mul_comm]⟩))
      exact ⟨a + 1, by rw [hv, ha, pow_succ, mul_comm]⟩

private lemma prime_dvd_cyclotomic_imp_eq_mul_pow
    (k q r : ℕ) (hk : Odd k) (hq : q.Prime) (hq2 : 2 < q)
    (h4r : 4 * r < 2 ^ 20)
    (hrk : r ∣ k) (hpow : powMod 2 (4 * r) q = q - 1)
    (hdvd : (q : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ)) :
    ∃ a : ℕ, k = r * q ^ a := by
  have : Fact q.Prime := ⟨hq⟩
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
    have hk'_lt : k' < k := by
      have ht2 : 2 ≤ t := ht.two_le
      rw [hk_eq]
      nlinarith
    have hsub : k'.divisors ⊆ k.divisors := by
      intro s hs
      rw [Nat.mem_divisors] at hs ⊢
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
      have hle : k ≤ k' := Nat.le_of_dvd hk'_pos hkk'
      omega
    have hphi_dvd_alt :
        Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) ∣ altSum ((2 : ℤ) ^ (4 * k')) j := by
      rw [← heq_alt]
      exact Finset.dvd_prod_of_mem _ hmem
    have hq_dvd_alt : (q : ℤ) ∣ altSum ((2 : ℤ) ^ (4 * k')) j := dvd_trans hdvd hphi_dvd_alt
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

private lemma divisors_mul_prime {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) (hnd : ¬ (p ∣ a)) :
    (a * p).divisors = a.divisors ∪ a.divisors.image (· * p) ∧
      Disjoint a.divisors (a.divisors.image (· * p)) := by
  have hp_pos : 0 < p := hp.pos
  refine ⟨?_, ?_⟩
  · ext s
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hs, _⟩
      by_cases hps : p ∣ s
      · right
        obtain ⟨d, rfl⟩ := hps
        have hda : d ∣ a := by
          have : p * d ∣ p * a := by simpa [mul_comm] using hs
          exact (Nat.mul_dvd_mul_iff_left hp_pos).mp this
        exact ⟨d, ⟨hda, ha⟩, mul_comm d p⟩
      · left
        have hcop : Nat.Coprime s p := (hp.coprime_iff_not_dvd.mpr hps).symm
        exact ⟨hcop.dvd_of_dvd_mul_right hs, ha⟩
    · rintro (⟨hsa, _⟩ | ⟨d, ⟨hda, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_left hsa p, Nat.mul_ne_zero ha hp.ne_zero⟩
      · exact ⟨Nat.mul_dvd_mul_right hda p, Nat.mul_ne_zero ha hp.ne_zero⟩
  · rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Nat.mem_divisors] at hs1
    rw [Finset.mem_image] at hs2
    obtain ⟨d, _, rfl⟩ := hs2
    exact hnd (dvd_trans (dvd_mul_left p d) hs1.1)

private lemma divisors_prime {q : ℕ} (hq : q.Prime) : q.divisors = {1, q} := by
  ext s
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, _⟩
    exact (Nat.dvd_prime hq).mp hs
  · rintro (h | h)
    · subst h; exact ⟨one_dvd _, hq.ne_zero⟩
    · subst h; exact ⟨dvd_refl _, hq.ne_zero⟩

private lemma eval_cyclotomic_two_primes (p1 p2 : ℕ)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2) (hne : p1 ≠ p2) :
    Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * (p1 * p2)) ℤ) *
        ((2 : ℤ) ^ (4 * p1) + 1) * ((2 : ℤ) ^ (4 * p2) + 1) =
      ((2 : ℤ) ^ (4 * (p1 * p2)) + 1) * ((2 : ℤ) ^ 4 + 1) := by
  let F : ℕ → ℤ := fun r => Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * r) ℤ)
  have h1 : F 1 = (2 : ℤ) ^ 4 + 1 := by
    have h := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) 1 (by decide)
    have hd : (1 : ℕ).divisors = {1} := by decide
    rw [hd, Finset.prod_singleton] at h
    simpa [F] using h
  have hp1_prod : F 1 * F p1 = (2 : ℤ) ^ (4 * p1) + 1 := by
    have h := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) p1 hodd1
    rw [divisors_prime hp1, Finset.prod_pair (Ne.symm hp1.ne_one)] at h
    simpa [F] using h
  have hp2_prod : F 1 * F p2 = (2 : ℤ) ^ (4 * p2) + 1 := by
    have h := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) p2 hodd2
    rw [divisors_prime hp2, Finset.prod_pair (Ne.symm hp2.ne_one)] at h
    simpa [F] using h
  have hnd : ¬ (p2 ∣ p1) := fun h => hne ((Nat.dvd_prime hp1).mp h |>.resolve_left hp2.ne_one).symm
  obtain ⟨hdiv12, hdisj12⟩ := divisors_mul_prime hp1.ne_zero hp2 hnd
  have hp12_prod : F 1 * F p1 * F p2 * F (p1 * p2) = (2 : ℤ) ^ (4 * (p1 * p2)) + 1 := by
    have h := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) (p1 * p2) (hodd1.mul hodd2)
    rw [hdiv12, Finset.prod_union hdisj12,
      Finset.prod_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp2.pos hab),
      divisors_prime hp1, Finset.prod_pair (Ne.symm hp1.ne_one),
      Finset.prod_pair (Ne.symm hp1.ne_one)] at h
    simpa [F, mul_assoc] using h
  change F (p1 * p2) * ((2 : ℤ) ^ (4 * p1) + 1) * ((2 : ℤ) ^ (4 * p2) + 1) =
    ((2 : ℤ) ^ (4 * (p1 * p2)) + 1) * ((2 : ℤ) ^ 4 + 1)
  rw [← h1, ← hp1_prod, ← hp2_prod, ← hp12_prod]
  ring

private lemma eval_cyclotomic_three_primes (p1 p2 p3 : ℕ)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * (p1 * p2 * p3)) ℤ) *
        ((2 : ℤ) ^ (4 * (p1 * p2)) + 1) * ((2 : ℤ) ^ (4 * (p1 * p3)) + 1) *
        ((2 : ℤ) ^ (4 * (p2 * p3)) + 1) * ((2 : ℤ) ^ 4 + 1) =
      ((2 : ℤ) ^ (4 * (p1 * p2 * p3)) + 1) * ((2 : ℤ) ^ (4 * p1) + 1) *
        ((2 : ℤ) ^ (4 * p2) + 1) * ((2 : ℤ) ^ (4 * p3) + 1) := by
  let F : ℕ → ℤ := fun r => Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * r) ℤ)
  have h1 : F 1 = (2 : ℤ) ^ 4 + 1 := by
    have h := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) 1 (by decide)
    have hd : (1 : ℕ).divisors = {1} := by decide
    rw [hd, Finset.prod_singleton] at h
    simpa [F] using h
  have hpair : ∀ a b : ℕ, a.Prime → b.Prime → Odd a → Odd b → a ≠ b →
      F 1 * F a * F b * F (a * b) = (2 : ℤ) ^ (4 * (a * b)) + 1 := by
    intro a b ha hb hoa hob hab
    have hnd : ¬ (b ∣ a) := fun h => hab ((Nat.dvd_prime ha).mp h |>.resolve_left hb.ne_one).symm
    obtain ⟨hd, hdj⟩ := divisors_mul_prime ha.ne_zero hb hnd
    have h := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) (a * b) (hoa.mul hob)
    rw [hd, Finset.prod_union hdj,
      Finset.prod_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hb.pos hxy),
      divisors_prime ha, Finset.prod_pair (Ne.symm ha.ne_one),
      Finset.prod_pair (Ne.symm ha.ne_one)] at h
    simpa [F, mul_assoc] using h
  have hp1_prod : F 1 * F p1 = (2 : ℤ) ^ (4 * p1) + 1 := by
    have h := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) p1 hodd1
    rw [divisors_prime hp1, Finset.prod_pair (Ne.symm hp1.ne_one)] at h
    simpa [F] using h
  have hp2_prod : F 1 * F p2 = (2 : ℤ) ^ (4 * p2) + 1 := by
    have h := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) p2 hodd2
    rw [divisors_prime hp2, Finset.prod_pair (Ne.symm hp2.ne_one)] at h
    simpa [F] using h
  have hp3_prod : F 1 * F p3 = (2 : ℤ) ^ (4 * p3) + 1 := by
    have h := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) p3 hodd3
    rw [divisors_prime hp3, Finset.prod_pair (Ne.symm hp3.ne_one)] at h
    simpa [F] using h
  have hp12_prod := hpair p1 p2 hp1 hp2 hodd1 hodd2 h12
  have hp13_prod := hpair p1 p3 hp1 hp3 hodd1 hodd3 h13
  have hp23_prod := hpair p2 p3 hp2 hp3 hodd2 hodd3 h23
  have hnd12 : ¬ (p2 ∣ p1) := fun h => h12 ((Nat.dvd_prime hp1).mp h |>.resolve_left hp2.ne_one).symm
  have hnd123 : ¬ (p3 ∣ p1 * p2) := by
    intro h
    rcases hp3.dvd_mul.mp h with h1' | h2'
    · exact h13 ((Nat.dvd_prime hp1).mp h1' |>.resolve_left hp3.ne_one).symm
    · exact h23 ((Nat.dvd_prime hp2).mp h2' |>.resolve_left hp3.ne_one).symm
  obtain ⟨hdiv12, hdisj12⟩ := divisors_mul_prime hp1.ne_zero hp2 hnd12
  obtain ⟨hdiv123, hdisj123⟩ :=
    divisors_mul_prime (Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero) hp3 hnd123
  have hp123_prod :
      (F 1 * F p1 * F p2 * F (p1 * p2)) * (F p3 * F (p1 * p3) * F (p2 * p3) * F (p1 * p2 * p3)) =
        (2 : ℤ) ^ (4 * (p1 * p2 * p3)) + 1 := by
    have h := prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) (p1 * p2 * p3)
      ((hodd1.mul hodd2).mul hodd3)
    rw [hdiv123, Finset.prod_union hdisj123,
      Finset.prod_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hp3.pos hxy),
      hdiv12, Finset.prod_union hdisj12, Finset.prod_union hdisj12,
      Finset.prod_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hp2.pos hxy),
      Finset.prod_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hp2.pos hxy),
      divisors_prime hp1, Finset.prod_pair (Ne.symm hp1.ne_one),
      Finset.prod_pair (Ne.symm hp1.ne_one), Finset.prod_pair (Ne.symm hp1.ne_one),
      Finset.prod_pair (Ne.symm hp1.ne_one)] at h
    have heq : (F 1 * F p1 * (F p2 * F (p1 * p2))) *
        (F (1 * p3) * F (p1 * p3) * (F (1 * p2 * p3) * F (p1 * p2 * p3))) =
        (2 : ℤ) ^ (4 * (p1 * p2 * p3)) + 1 := by
      simpa [F] using h
    simpa [one_mul, mul_assoc] using heq
  change F (p1 * p2 * p3) * ((2 : ℤ) ^ (4 * (p1 * p2)) + 1) *
      ((2 : ℤ) ^ (4 * (p1 * p3)) + 1) * ((2 : ℤ) ^ (4 * (p2 * p3)) + 1) * ((2 : ℤ) ^ 4 + 1) =
    ((2 : ℤ) ^ (4 * (p1 * p2 * p3)) + 1) * ((2 : ℤ) ^ (4 * p1) + 1) *
      ((2 : ℤ) ^ (4 * p2) + 1) * ((2 : ℤ) ^ (4 * p3) + 1)
  rw [← h1, ← hp1_prod, ← hp2_prod, ← hp3_prod, ← hp12_prod, ← hp13_prod, ← hp23_prod, ← hp123_prod]
  ring

private lemma kill_mod8 {k : ℕ} (hk : Odd k) {c : ℤ}
    (hc_dvd : c ∣ (2 : ℤ) ^ (4 * k) + 1)
    (q : ℕ) (hq : q.Prime) (hq2 : 2 < q) (h8 : q % 8 ≠ 1) (hqc : (q : ℤ) ∣ c) : False :=
  not_dvd_pow_add_one_of_mod_eight_ne_one k q hk hq hq2 h8 (dvd_trans hqc hc_dvd)

private lemma kill_powMod {k : ℕ} (hk : Odd k) {c : ℤ}
    (hc_dvd : c ∣ (2 : ℤ) ^ (4 * k) + 1)
    (q e u : ℕ) (hq : q.Prime) (hq2 : 2 < q) (hu : Odd u) (h4u : 4 * u < 2 ^ 20)
    (hq1 : q - 1 = 2 ^ e * u) (hpow : powMod 2 (4 * u) q ≠ q - 1) (hqc : (q : ℤ) ∣ c) : False :=
  not_dvd_pow_add_one_of_powMod_ne k q e u hk hq hq2 hu h4u hq1 hpow (dvd_trans hqc hc_dvd)

private lemma case_241 {p k : ℕ} (hk : Odd k)
    (hsq : Squarefree k) (hevc : Even k.primeFactors.card)
    (hEq : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) = ((p ^ 2 : ℕ) : ℤ) * 241) :
    False := by
  have h241_prime : Nat.Prime 241 :=
    prime_of_noDvdLoop 241 16 (by decide) (by decide) (by decide) (by decide +kernel)
  have h241_dvd_phi : (241 : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) :=
    ⟨((p ^ 2 : ℕ) : ℤ), by linarith⟩
  have h241_dvd_pow : (241 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
    dvd_trans h241_dvd_phi (eval_cyclotomic_eight_dvd_pow_add_one k hk)
  have h3_dvd_k : 3 ∣ k := by
    have := prime_pow_dvd_k_of_powMod_ne_one k 241 3 1 80 hk h241_prime (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) h241_dvd_pow
    simpa using this
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 241 3 hk h241_prime (by decide)
    (by decide) h3_dvd_k (by decide +kernel) h241_dvd_phi
  rcases a with _ | _ | a
  · have hk3 : k = 3 := by simpa using ha
    subst hk3
    have hpf3 : (3 : ℕ).primeFactors = {3} := by
      ext s
      simp only [Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hs3, _⟩
        exact (Nat.dvd_prime (by norm_num)).mp hs3 |>.resolve_left hs.ne_one
      · rintro rfl
        exact ⟨by norm_num, dvd_refl 3, by decide⟩
    rw [hpf3, Finset.card_singleton] at hevc
    obtain ⟨r, hr⟩ := hevc
    omega
  · have hk723 : k = 3 * 241 := by simpa using ha
    rw [hk723] at hEq
    have hid := eval_cyclotomic_two_primes 3 241 (by norm_num) h241_prime (by decide) (by decide) (by decide)
    rw [hEq] at hid
    have hcast := congrArg (fun x : ℤ => (x : ZMod 7)) hid
    simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
      Int.cast_natCast, Nat.cast_pow] at hcast
    have hp1 : (2 : ZMod 7) ^ (4 * 3) = 1 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * 3) 7 = 1)
    have hp2 : (2 : ZMod 7) ^ (4 * 241) = 2 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * 241) 7 = 2)
    have hp3 : (2 : ZMod 7) ^ (4 * (3 * 241)) = 1 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * (3 * 241)) 7 = 1)
    rw [hp1, hp2, hp3] at hcast
    have hno : ∀ x : ZMod 7, x ^ 2 * 241 * (1 + 1) * (2 + 1) ≠ (1 + 1) * (2 ^ 4 + 1) := by decide
    exact hno (p : ZMod 7) hcast
  · exact not_squarefree_of_prime_sq_dvd h241_prime ⟨3 * 241 ^ a, by rw [ha]; ring⟩ hsq

private lemma case_1489 {p k : ℕ} (hk : Odd k)
    (hsq : Squarefree k) (hoddc : ¬ Even k.primeFactors.card)
    (hEq : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) = ((p ^ 2 : ℕ) : ℤ) * 1489) :
    False := by
  have h1489_prime : Nat.Prime 1489 :=
    prime_of_noDvdLoop 1489 39 (by decide) (by decide) (by decide) (by decide +kernel)
  have h1489_dvd_phi : (1489 : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) :=
    ⟨((p ^ 2 : ℕ) : ℤ), by linarith⟩
  have h1489_dvd_pow : (1489 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
    dvd_trans h1489_dvd_phi (eval_cyclotomic_eight_dvd_pow_add_one k hk)
  have h3_dvd_k : 3 ∣ k := by
    have := prime_pow_dvd_k_of_powMod_ne_one k 1489 3 1 496 hk h1489_prime (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) h1489_dvd_pow
    simpa using this
  have h31_dvd_k : 31 ∣ k := by
    have := prime_pow_dvd_k_of_powMod_ne_one k 1489 31 1 48 hk h1489_prime (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) h1489_dvd_pow
    simpa using this
  have h93_dvd_k : 93 ∣ k := by
    have hcop : Nat.Coprime 3 31 := by decide
    simpa using hcop.mul_dvd_of_dvd_of_dvd h3_dvd_k h31_dvd_k
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 1489 93 hk h1489_prime (by decide)
    (by decide) h93_dvd_k (by decide +kernel) h1489_dvd_phi
  rcases a with _ | _ | a
  · have hk93 : k = 93 := by simpa using ha
    subst hk93
    have hpf93 : (93 : ℕ).primeFactors = {3, 31} := by
      ext s
      simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hs93, _⟩
        rw [show (93 : ℕ) = 3 * 31 by norm_num] at hs93
        rcases hs.dvd_mul.mp hs93 with h1 | h2
        · exact Or.inl ((Nat.dvd_prime (by norm_num)).mp h1 |>.resolve_left hs.ne_one)
        · exact Or.inr ((Nat.dvd_prime (by norm_num)).mp h2 |>.resolve_left hs.ne_one)
      · rintro (rfl | rfl)
        · exact ⟨by norm_num, ⟨31, by norm_num⟩, by decide⟩
        · exact ⟨by norm_num, ⟨3, by norm_num⟩, by decide⟩
    apply hoddc
    rw [hpf93, show ({3, 31} : Finset ℕ).card = 2 by decide]
    exact ⟨1, by omega⟩
  · have hk_eq : k = 3 * 31 * 1489 := by
      have : k = 93 * 1489 := by simpa using ha
      omega
    rw [hk_eq] at hEq
    have hid := eval_cyclotomic_three_primes 3 31 1489
      (by norm_num) (by norm_num) h1489_prime
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hEq] at hid
    have hcast := congrArg (fun x : ℤ => (x : ZMod 7)) hid
    simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
      Int.cast_natCast, Nat.cast_pow] at hcast
    have hp1 : (2 : ZMod 7) ^ (4 * 3) = 1 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * 3) 7 = 1)
    have hp2 : (2 : ZMod 7) ^ (4 * 31) = 2 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * 31) 7 = 2)
    have hp3 : (2 : ZMod 7) ^ (4 * 1489) = 2 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * 1489) 7 = 2)
    have hp12 : (2 : ZMod 7) ^ (4 * (3 * 31)) = 1 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * (3 * 31)) 7 = 1)
    have hp13 : (2 : ZMod 7) ^ (4 * (3 * 1489)) = 1 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * (3 * 1489)) 7 = 1)
    have hp23 : (2 : ZMod 7) ^ (4 * (31 * 1489)) = 2 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * (31 * 1489)) 7 = 2)
    have hp123 : (2 : ZMod 7) ^ (4 * (3 * 31 * 1489)) = 1 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * (3 * 31 * 1489)) 7 = 1)
    rw [hp1, hp2, hp3, hp12, hp13, hp23, hp123] at hcast
    have hno : ∀ x : ZMod 7,
        x ^ 2 * 1489 * (1 + 1) * (1 + 1) * (2 + 1) * (2 ^ 4 + 1) ≠
          (1 + 1) * (1 + 1) * (2 + 1) * (2 + 1) := by decide
    exact hno (p : ZMod 7) hcast
  · exact not_squarefree_of_prime_sq_dvd h1489_prime ⟨93 * 1489 ^ a, by rw [ha]; ring⟩ hsq

private lemma case_4561 {p k : ℕ} (hk : Odd k)
    (hsq : Squarefree k) (hoddc : ¬ Even k.primeFactors.card)
    (hEq : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) = ((p ^ 2 : ℕ) : ℤ) * 4561) :
    False := by
  have h4561_prime : Nat.Prime 4561 :=
    prime_of_noDvdLoop 4561 68 (by decide) (by decide) (by decide) (by decide +kernel)
  have h4561_dvd_phi : (4561 : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) :=
    ⟨((p ^ 2 : ℕ) : ℤ), by linarith⟩
  have h4561_dvd_pow : (4561 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
    dvd_trans h4561_dvd_phi (eval_cyclotomic_eight_dvd_pow_add_one k hk)
  have h3_dvd_k : 3 ∣ k := by
    have := prime_pow_dvd_k_of_powMod_ne_one k 4561 3 1 1520 hk h4561_prime (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) h4561_dvd_pow
    simpa using this
  have h5_dvd_k : 5 ∣ k := by
    have := prime_pow_dvd_k_of_powMod_ne_one k 4561 5 1 912 hk h4561_prime (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) h4561_dvd_pow
    simpa using this
  have h19_dvd_k : 19 ∣ k := by
    have := prime_pow_dvd_k_of_powMod_ne_one k 4561 19 1 240 hk h4561_prime (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) h4561_dvd_pow
    simpa using this
  have h285_dvd_k : 285 ∣ k := by
    have h15 : 15 ∣ k := by
      have hcop : Nat.Coprime 3 5 := by decide
      simpa using hcop.mul_dvd_of_dvd_of_dvd h3_dvd_k h5_dvd_k
    have hcop2 : Nat.Coprime 15 19 := by decide
    simpa using hcop2.mul_dvd_of_dvd_of_dvd h15 h19_dvd_k
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 4561 285 hk h4561_prime (by decide)
    (by decide) h285_dvd_k (by decide +kernel) h4561_dvd_phi
  rcases a with _ | _ | a
  · have hk285 : k = 3 * 5 * 19 := by
      have : k = 285 := by simpa using ha
      omega
    rw [hk285] at hEq
    have hid := eval_cyclotomic_three_primes 3 5 19
      (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hEq] at hid
    have hcast := congrArg (fun x : ℤ => (x : ZMod 13)) hid
    simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
      Int.cast_natCast, Nat.cast_pow] at hcast
    have hp1 : (2 : ZMod 13) ^ (4 * 3) = 1 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * 3) 13 = 1)
    have hp2 : (2 : ZMod 13) ^ (4 * 5) = 9 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * 5) 13 = 9)
    have hp3 : (2 : ZMod 13) ^ (4 * 19) = 3 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * 19) 13 = 3)
    have hp12 : (2 : ZMod 13) ^ (4 * (3 * 5)) = 1 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * (3 * 5)) 13 = 1)
    have hp13 : (2 : ZMod 13) ^ (4 * (3 * 19)) = 1 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * (3 * 19)) 13 = 1)
    have hp23 : (2 : ZMod 13) ^ (4 * (5 * 19)) = 9 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * (5 * 19)) 13 = 9)
    have hp123 : (2 : ZMod 13) ^ (4 * (3 * 5 * 19)) = 1 :=
      zmod_pow_of_powMod (by decide) (by decide) (by decide +kernel : powMod 2 (4 * (3 * 5 * 19)) 13 = 1)
    rw [hp1, hp2, hp3, hp12, hp13, hp23, hp123] at hcast
    have hno : ∀ x : ZMod 13,
        x ^ 2 * 4561 * (1 + 1) * (1 + 1) * (9 + 1) * (2 ^ 4 + 1) ≠
          (1 + 1) * (1 + 1) * (9 + 1) * (3 + 1) := by decide
    exact hno (p : ZMod 13) hcast
  · have hk_eq : k = 285 * 4561 := by simpa using ha
    have hpf : k.primeFactors = {3, 5, 19, 4561} := by
      ext s
      simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hsk, _⟩
        rw [hk_eq, show 285 * 4561 = 3 * (5 * (19 * 4561)) by norm_num] at hsk
        rcases hs.dvd_mul.mp hsk with h1 | h1
        · exact Or.inl ((Nat.dvd_prime (by norm_num)).mp h1 |>.resolve_left hs.ne_one)
        · rcases hs.dvd_mul.mp h1 with h2 | h2
          · exact Or.inr (Or.inl ((Nat.dvd_prime (by norm_num)).mp h2 |>.resolve_left hs.ne_one))
          · rcases hs.dvd_mul.mp h2 with h3 | h3
            · exact Or.inr (Or.inr (Or.inl ((Nat.dvd_prime (by norm_num)).mp h3 |>.resolve_left hs.ne_one)))
            · exact Or.inr (Or.inr (Or.inr ((Nat.dvd_prime h4561_prime).mp h3 |>.resolve_left hs.ne_one)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨by norm_num, ⟨95 * 4561, by omega⟩, by omega⟩
        · exact ⟨by norm_num, ⟨57 * 4561, by omega⟩, by omega⟩
        · exact ⟨by norm_num, ⟨15 * 4561, by omega⟩, by omega⟩
        · exact ⟨h4561_prime, ⟨285, by rw [hk_eq, mul_comm]⟩, by omega⟩
    have hcard : k.primeFactors.card = 4 := by
      rw [hpf]
      decide
    apply hoddc
    rw [hcard]
    exact ⟨2, by omega⟩
  · exact not_squarefree_of_prime_sq_dvd h4561_prime ⟨285 * 4561 ^ a, by rw [ha]; ring⟩ hsq

private lemma case_16609 {p k : ℕ} (hk : Odd k)
    (hEq : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) = ((p ^ 2 : ℕ) : ℤ) * 16609) :
    False := by
  have h17_prime : Nat.Prime 17 := by norm_num
  have h977_prime : Nat.Prime 977 :=
    prime_of_noDvdLoop 977 32 (by decide) (by decide) (by decide) (by decide +kernel)
  have h17_dvd_phi : (17 : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) :=
    ⟨((p ^ 2 : ℕ) : ℤ) * 977, by linarith⟩
  have h977_dvd_phi : (977 : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) :=
    ⟨((p ^ 2 : ℕ) : ℤ) * 17, by linarith⟩
  have h977_dvd_pow : (977 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
    dvd_trans h977_dvd_phi (eval_cyclotomic_eight_dvd_pow_add_one k hk)
  obtain ⟨a, ha⟩ := prime_dvd_cyclotomic_imp_eq_mul_pow k 17 1 hk h17_prime (by decide)
    (by decide) (one_dvd k) (by decide +kernel) h17_dvd_phi
  have h61_dvd_k : 61 ∣ k := by
    have := prime_pow_dvd_k_of_powMod_ne_one k 977 61 1 16 hk h977_prime (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) h977_dvd_pow
    simpa using this
  rw [ha, one_mul] at h61_dvd_k
  have h61_dvd_17 : 61 ∣ 17 := (by norm_num : Nat.Prime 61).dvd_of_dvd_pow h61_dvd_k
  omega

private lemma elim_branch_241 {p k : ℕ} {c : ℤ} (hk_odd : Odd k)
    (hsq : Squarefree k) (hevc : Even k.primeFactors.card)
    (hc_ge : 241 ≤ c) (hc_lt : c < 35569)
    (hc512 : c % 512 = 241) (hc15 : c % 15 = 1 ∨ c % 15 = 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) = ((p ^ 2 : ℕ) : ℤ) * c)
    (hc_dvd_pow : c ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hc7680 : c % 7680 = 241 ∨ c % 7680 = 4849 := by
    rcases hc15 with h1 | h4
    · exact Or.inl (crt_7680 hc512 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact Or.inr (crt_7680 hc512 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hq_cases : c / 7680 = 0 ∨ c / 7680 = 1 ∨ c / 7680 = 2 ∨ c / 7680 = 3 ∨ c / 7680 = 4 := by
    omega
  have hcases : c = 241 ∨ c = 7921 ∨ c = 15601 ∨ c = 23281 ∨ c = 30961 ∨
      c = 4849 ∨ c = 12529 ∨ c = 20209 ∨ c = 27889 := by
    rcases hc7680 with hr | hr <;> rcases hq_cases with hq | hq | hq | hq | hq <;> omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_241 hk_odd hsq hevc hc
  · exact kill_powMod hk_odd hc_dvd_pow 89 3 11 (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) ⟨89, by norm_num⟩
  · have h15601_prime : Nat.Prime 15601 :=
      prime_of_noDvdLoop 15601 125 (by decide) (by decide) (by decide) (by decide +kernel)
    have h25 : 5 ^ 2 ∣ k := prime_pow_dvd_k_of_powMod_ne_one k 15601 5 2 624 hk_odd
      h15601_prime (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) hc_dvd_pow
    exact not_squarefree_of_prime_sq_dvd (by norm_num : Nat.Prime 5) (by simpa [sq] using h25) hsq
  · exact kill_mod8 hk_odd hc_dvd_pow 31 (by norm_num) (by decide) (by decide) ⟨751, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 7 (by norm_num) (by decide) (by decide) ⟨4423, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 13 (by norm_num) (by decide) (by decide) ⟨373, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 11 (by norm_num) (by decide) (by decide) ⟨1139, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 7 (by norm_num) (by decide) (by decide) ⟨2887, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 167 (by norm_num) (by decide) (by decide) ⟨167, by norm_num⟩

private lemma elim_branch_465 {p k : ℕ} {c : ℤ} (hk_odd : Odd k)
    (hsq : Squarefree k) (hoddc : ¬ Even k.primeFactors.card)
    (hc_ge : 241 ≤ c) (hc_lt : c < 35569)
    (hc512 : c % 512 = 465) (hc15 : c % 15 = 1 ∨ c % 15 = 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) = ((p ^ 2 : ℕ) : ℤ) * c)
    (hc_dvd_pow : c ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hc7680 : c % 7680 = 4561 ∨ c % 7680 = 1489 := by
    rcases hc15 with h1 | h4
    · exact Or.inl (crt_7680 hc512 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact Or.inr (crt_7680 hc512 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hq_cases : c / 7680 = 0 ∨ c / 7680 = 1 ∨ c / 7680 = 2 ∨ c / 7680 = 3 ∨ c / 7680 = 4 := by
    omega
  have hcases : c = 1489 ∨ c = 9169 ∨ c = 16849 ∨ c = 24529 ∨ c = 32209 ∨
      c = 4561 ∨ c = 12241 ∨ c = 19921 ∨ c = 27601 ∨ c = 35281 := by
    rcases hc7680 with hr | hr <;> rcases hq_cases with hq | hq | hq | hq | hq <;> omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_1489 hk_odd hsq hoddc hc
  · exact kill_mod8 hk_odd hc_dvd_pow 53 (by norm_num) (by decide) (by decide) ⟨173, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 7 (by norm_num) (by decide) (by decide) ⟨2407, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 19 (by norm_num) (by decide) (by decide) ⟨1291, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 31 (by norm_num) (by decide) (by decide) ⟨1039, by norm_num⟩
  · exact case_4561 hk_odd hsq hoddc hc
  · have h12241_prime : Nat.Prime 12241 :=
      prime_of_noDvdLoop 12241 111 (by decide) (by decide) (by decide) (by decide +kernel)
    exact kill_powMod hk_odd hc_dvd_pow 12241 4 765 h12241_prime (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) ⟨1, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 11 (by norm_num) (by decide) (by decide) ⟨1811, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 7 (by norm_num) (by decide) (by decide) ⟨3943, by norm_num⟩
  · have h35281_prime : Nat.Prime 35281 :=
      prime_of_noDvdLoop 35281 188 (by decide) (by decide) (by decide) (by decide +kernel)
    have h49 : 7 ^ 2 ∣ k := prime_pow_dvd_k_of_powMod_ne_one k 35281 7 2 720 hk_odd
      h35281_prime (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) hc_dvd_pow
    exact not_squarefree_of_prime_sq_dvd (by norm_num : Nat.Prime 7) (by simpa [sq] using h49) hsq

private lemma elim_branch_225 {p k : ℕ} {c : ℤ} (hk_odd : Odd k)
    (hc_ge : 241 ≤ c) (hc_lt : c < 35569)
    (hc512 : c % 512 = 225) (hc15 : c % 15 = 1 ∨ c % 15 = 4)
    (hc : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) = ((p ^ 2 : ℕ) : ℤ) * c)
    (hc_dvd_pow : c ∣ (2 : ℤ) ^ (4 * k) + 1) : False := by
  have hc7680 : c % 7680 = 4321 ∨ c % 7680 = 1249 := by
    rcases hc15 with h1 | h4
    · exact Or.inl (crt_7680 hc512 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact Or.inr (crt_7680 hc512 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hq_cases : c / 7680 = 0 ∨ c / 7680 = 1 ∨ c / 7680 = 2 ∨ c / 7680 = 3 ∨ c / 7680 = 4 := by
    omega
  have hcases : c = 1249 ∨ c = 8929 ∨ c = 16609 ∨ c = 24289 ∨ c = 31969 ∨
      c = 4321 ∨ c = 12001 ∨ c = 19681 ∨ c = 27361 ∨ c = 35041 := by
    rcases hc7680 with hr | hr <;> rcases hq_cases with hq | hq | hq | hq | hq <;> omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1249_prime : Nat.Prime 1249 :=
      prime_of_noDvdLoop 1249 36 (by decide) (by decide) (by decide) (by decide +kernel)
    exact kill_powMod hk_odd hc_dvd_pow 1249 5 39 h1249_prime (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) ⟨1, by norm_num⟩
  · have h8929_prime : Nat.Prime 8929 :=
      prime_of_noDvdLoop 8929 95 (by decide) (by decide) (by decide) (by decide +kernel)
    exact kill_powMod hk_odd hc_dvd_pow 8929 5 279 h8929_prime (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) ⟨1, by norm_num⟩
  · exact case_16609 hk_odd hc
  · exact kill_mod8 hk_odd hc_dvd_pow 107 (by norm_num) (by decide) (by decide) ⟨227, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 7 (by norm_num) (by decide) (by decide) ⟨4567, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 29 (by norm_num) (by decide) (by decide) ⟨149, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 11 (by norm_num) (by decide) (by decide) ⟨1091, by norm_num⟩
  · have h19681_prime : Nat.Prime 19681 :=
      prime_of_noDvdLoop 19681 141 (by decide) (by decide) (by decide) (by decide +kernel)
    exact kill_powMod hk_odd hc_dvd_pow 19681 5 615 h19681_prime (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) ⟨1, by norm_num⟩
  · have h27361_prime : Nat.Prime 27361 :=
      prime_of_noDvdLoop 27361 166 (by decide) (by decide) (by decide) (by decide +kernel)
    exact kill_powMod hk_odd hc_dvd_pow 27361 5 855 h27361_prime (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) ⟨1, by norm_num⟩
  · exact kill_mod8 hk_odd hc_dvd_pow 67 (by norm_num) (by decide) (by decide) ⟨523, by norm_num⟩

theorem h2_main : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro m k _hm hodd _hp hk_odd hk_gt1 _hord2 hphi_ge hphi_lt hphi_dvd
  set p : ℕ := (2 * m) ^ 4 + 1 with hp_def
  set Φ : ℤ := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) with hΦ_def
  have hp2_pos : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by positivity
  obtain ⟨c, hc⟩ := hphi_dvd
  have hc_ge : 241 ≤ c := by nlinarith
  have hc_lt : c < 35569 := by nlinarith
  have hc_dvd_pow : c ∣ (2 : ℤ) ^ (4 * k) + 1 :=
    dvd_trans ⟨((p ^ 2 : ℕ) : ℤ), by linarith⟩ (eval_cyclotomic_eight_dvd_pow_add_one k hk_odd)
  have hp2_mod512 : ((p ^ 2 : ℕ) : ℤ) % 512 = 289 := sq_mod_512_of_odd m hodd
  have hp2_mod15 : ((p ^ 2 : ℕ) : ℤ) % 15 = 1 ∨ ((p ^ 2 : ℕ) : ℤ) % 15 = 4 := sq_mod_15 m
  have hΦ_mod4096 := eval_two_cyclotomic_eight_mul_mod_4096 k hk_odd
  have hΦ_mod15 : Φ % 15 = 1 := eval_cyclotomic_eight_mul_mod_15 k hk_odd hk_gt1
  have hc_mod15 : c % 15 = 1 ∨ c % 15 = 4 := by
    have hmul15 : ((((p ^ 2 : ℕ) : ℤ) % 15) * (c % 15)) % 15 = 1 := by
      rw [← Int.mul_emod, ← hc, hΦ_mod15]
    rcases hp2_mod15 with h1 | h4
    · left
      rw [h1, one_mul, Int.emod_emod] at hmul15
      exact hmul15
    · right
      rw [h4] at hmul15
      omega
  have hc_mod512_eq : c % 512 = (225 * (Φ % 512)) % 512 := by
    have hmul512 : (289 * (c % 512)) % 512 = Φ % 512 := by
      calc (289 * (c % 512)) % 512
          = ((((p ^ 2 : ℕ) : ℤ) % 512) * (c % 512)) % 512 := by rw [hp2_mod512]
        _ = (((p ^ 2 : ℕ) : ℤ) * c) % 512 := (Int.mul_emod _ _ _).symm
        _ = Φ % 512 := by rw [← hc]
    have hsimp : (225 * (289 * (c % 512))) % 512 = c % 512 := by
      have : 225 * (289 * (c % 512)) = c % 512 + 512 * (127 * (c % 512)) := by ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_emod]
    calc c % 512
        = (225 * (289 * (c % 512))) % 512 := hsimp.symm
      _ = (225 % 512 * ((289 * (c % 512)) % 512)) % 512 := Int.mul_emod _ _ _
      _ = (225 % 512 * (Φ % 512)) % 512 := by rw [hmul512]
      _ = (225 % 512 * ((Φ % 512) % 512)) % 512 := by rw [Int.emod_emod]
      _ = (225 * (Φ % 512)) % 512 := (Int.mul_emod _ _ _).symm
  have hΦ_mod512_spec :
      (Φ % 512 = 17 ∧ Squarefree k ∧ Even k.primeFactors.card) ∨
      (Φ % 512 = 241 ∧ Squarefree k ∧ ¬ Even k.primeFactors.card) ∨
      (Φ % 512 = 1 ∧ ¬ Squarefree k) := by
    by_cases hsq : Squarefree k
    · by_cases hevc : Even k.primeFactors.card
      · left
        rw [if_pos hsq, if_pos hevc] at hΦ_mod4096
        exact ⟨by omega, hsq, hevc⟩
      · right; left
        rw [if_pos hsq, if_neg hevc] at hΦ_mod4096
        exact ⟨by omega, hsq, hevc⟩
    · right; right
      rw [if_neg hsq] at hΦ_mod4096
      exact ⟨by omega, hsq⟩
  rcases hΦ_mod512_spec with ⟨hΦ17, hsq, hevc⟩ | ⟨hΦ241, hsq, hoddc⟩ | ⟨hΦ1, _hnsq⟩
  · have hc512 : c % 512 = 241 := by rw [hc_mod512_eq, hΦ17]; norm_num
    exact elim_branch_241 hk_odd hsq hevc hc_ge hc_lt hc512 hc_mod15 hc hc_dvd_pow
  · have hc512 : c % 512 = 465 := by rw [hc_mod512_eq, hΦ241]; norm_num
    exact elim_branch_465 hk_odd hsq hoddc hc_ge hc_lt hc512 hc_mod15 hc hc_dvd_pow
  · have hc512 : c % 512 = 225 := by rw [hc_mod512_eq, hΦ1]; norm_num
    exact elim_branch_225 hk_odd hc_ge hc_lt hc512 hc_mod15 hc hc_dvd_pow

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2.h2_main
