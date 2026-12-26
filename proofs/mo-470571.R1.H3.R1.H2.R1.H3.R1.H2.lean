import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of mo-470571.R1.H3.R1.H2.R1.H3.R1.H2:
-- Cyclotomic and 512-adic/3-adic cofactor obstruction for odd m > 1 with p = (2*m)^4 + 1 prime:
-- p^2 | 2^((2*m)^4 / 4) + 1 implies p^2 | Phi_{8k}(2) where ord_p(2) = 8*k (k > 1 odd),
-- p^2 = 289 (mod 512), Phi_{8k}(2) in {1, 17, 241} (mod 4096), and 3 does not divide Phi_{8k}(2),
-- forcing Phi_{8k}(2) >= 241 * p^2.

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H2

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

private lemma int_sq_dvd_of_mul {p : ℕ} (hp : p.Prime) {A B : ℤ}
    (hnd : ¬ ((p : ℤ) ∣ B)) (hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ A * B) :
    ((p ^ 2 : ℕ) : ℤ) ∣ A := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hsq : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) := by push_cast; ring
  rw [hsq] at hdvd ⊢
  have h1 : (p : ℤ) ∣ A * B := dvd_trans (dvd_mul_right (p : ℤ) (p : ℤ)) hdvd
  have hpA : (p : ℤ) ∣ A := (hpZ.dvd_or_dvd h1).resolve_right hnd
  obtain ⟨A', rfl⟩ := hpA
  have h2 : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) * (A' * B) := by
    simpa [mul_assoc] using hdvd
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h3 : (p : ℤ) ∣ A' * B := (mul_dvd_mul_iff_left hp_ne).mp h2
  have hpA' : (p : ℤ) ∣ A' := (hpZ.dvd_or_dvd h3).resolve_right hnd
  obtain ⟨A'', rfl⟩ := hpA'
  refine ⟨A'', ?_⟩
  ring

private lemma not_dvd_prod_of_forall {p : ℕ} (hp : p.Prime) {α : Type*} (s : Finset α)
    (f : α → ℤ) (h : ∀ x ∈ s, ¬ ((p : ℤ) ∣ f x)) :
    ¬ ((p : ℤ) ∣ ∏ x ∈ s, f x) := by
  classical
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro hd
    exact hpZ.not_isUnit (isUnit_of_dvd_one hd)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hd
    rcases hpZ.dvd_or_dvd hd with h1 | h2
    · exact h a (Finset.mem_insert_self a s) h1
    · exact ih (fun x hx => h x (Finset.mem_insert_of_mem hx)) h2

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
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) % 4096 = 1 ∨
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) % 4096 = 17 ∨
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) % 4096 = 241 := by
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
      omega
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
        rw [← hev]
        exact Or.inl hexp_mod
      · have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq_prime hq_dvd8 ℤ
        have hev := congrArg (Polynomial.eval (2 : ℤ)) hexp
        rw [Polynomial.expand_eval, Polynomial.eval_mul, h8k_eq] at hev
        have hih := ih k' hk'_lt hk'_odd
        set A : ℤ := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ)
        set B : ℤ := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k') ℤ)
        have hAB : (A * B) % 4096 = 1 := by
          rw [← hev]
          exact hexp_mod
        rw [Int.mul_emod] at hAB
        rcases hih with hB1 | hB17 | hB241
        · rw [hB1, mul_one, Int.emod_emod] at hAB
          exact Or.inl hAB
        · rw [hB17] at hAB
          have hinv : ((A % 4096) * 17 * 241) % 4096 = 241 := by
            rw [Int.mul_emod, hAB]
            norm_num
          have hsimp : ((A % 4096) * 17 * 241) % 4096 = A % 4096 := by
            have : (A % 4096) * 17 * 241 = A % 4096 + 4096 * (A % 4096) := by ring
            rw [this, Int.add_mul_emod_self_left, Int.emod_emod]
          rw [hsimp] at hinv
          exact Or.inr (Or.inr hinv)
        · rw [hB241] at hAB
          have hinv : ((A % 4096) * 241 * 17) % 4096 = 17 := by
            rw [Int.mul_emod, hAB]
            norm_num
          have hsimp : ((A % 4096) * 241 * 17) % 4096 = A % 4096 := by
            have : (A % 4096) * 241 * 17 = A % 4096 + 4096 * (A % 4096) := by ring
            rw [this, Int.add_mul_emod_self_left, Int.emod_emod]
          rw [hsimp] at hinv
          exact Or.inr (Or.inl hinv)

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

private lemma not_three_dvd_two_pow_four_mul_add_one (k : ℕ) :
    ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) := by
  have h16 : ((2 : ℤ) ^ (4 * k)) % 3 = 1 := by
    rw [pow_mul]
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Int.mul_emod, ih]
      norm_num
  intro h3
  have h0 : ((2 : ℤ) ^ (4 * k) + 1) % 3 = 0 := Int.emod_eq_zero_of_dvd h3
  omega

private lemma struct_of_dvd (m : ℕ) (hm1 : 1 < m) (hodd : Odd m)
    (hp : ((2 * m) ^ 4 + 1).Prime)
    (hdvd : ((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ ((2 * m) ^ 4 / 4) + 1) :
    let p : ℕ := (2 * m) ^ 4 + 1
    let k : ℕ := orderOf (2 : ZMod p) / 8
    Odd k ∧ 1 < k ∧ (((p ^ 2 : ℕ) : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ)) := by
  intro p k
  have : Fact p.Prime := ⟨hp⟩
  have hdiv4 : (2 * m) ^ 4 / 4 = 4 * m ^ 4 := by
    have : (2 * m) ^ 4 = 4 * (4 * m ^ 4) := by ring
    omega
  rw [hdiv4] at hdvd
  have hm3 : 3 ≤ m := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have hp_gt : 256 < p := by
    have h1 : 3 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm3 4
    have h2 : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hp_dvd : p ∣ 2 ^ (4 * m ^ 4) + 1 :=
    dvd_trans (dvd_pow_self p (by decide)) hdvd
  have hpow_neg : (2 : ZMod p) ^ (4 * m ^ 4) = -1 := by
    have h0 : ((2 ^ (4 * m ^ 4) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd
    push_cast at h0
    linear_combination h0
  set d : ℕ := orderOf (2 : ZMod p) with hd_def
  have hd_dvd8 : d ∣ 8 * m ^ 4 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 8 * m ^ 4 = 4 * m ^ 4 * 2 by ring, pow_mul, hpow_neg]
    norm_num
  have hd_ndvd4 : ¬ (d ∣ 4 * m ^ 4) := by
    intro hd4
    have h1 : (2 : ZMod p) ^ (4 * m ^ 4) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd4
    rw [hpow_neg] at h1
    have h2z : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -h1
      simpa [one_add_one_eq_two] using this
    exact h2ne h2z
  obtain ⟨k', hd_eq', hk'_dvd⟩ := eight_dvd_of_dvd_eight_mul_not_dvd_four_mul hd_dvd8 hd_ndvd4
  have hk_eq : k = k' := by
    change d / 8 = k'
    omega
  have hd_eq : d = 8 * k := by omega
  have hk_dvd : k ∣ m ^ 4 := by rwa [hk_eq]
  have hm4_odd : Odd (m ^ 4) := hodd.pow
  have hk_odd : Odd k := odd_of_dvd_odd hm4_odd hk_dvd
  have hk_pos : 0 < k := by
    obtain ⟨j, hj⟩ := hk_odd
    omega
  have hk_gt1 : 1 < k := by
    by_contra hle
    have hk1 : k = 1 := by omega
    have hpow8 : (2 : ZMod p) ^ 8 = 1 := by
      have hord1 : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
      rwa [hd_eq, hk1] at hord1
    have hcast : ((2 ^ 8 - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by decide : 1 ≤ 2 ^ 8), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        hpow8, sub_self]
    have hd255 : p ∣ 2 ^ 8 - 1 := (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have hle255 : p ≤ 255 := Nat.le_of_dvd (by decide) hd255
    omega
  have h2_4k_neg : (2 : ZMod p) ^ (4 * k) = -1 := by
    have hsq : ((2 : ZMod p) ^ (4 * k)) ^ 2 = 1 := by
      rw [← pow_mul, show 4 * k * 2 = 8 * k by ring, ← hd_eq]
      exact pow_orderOf_eq_one (2 : ZMod p)
    have hfac : ((2 : ZMod p) ^ (4 * k) - 1) * ((2 : ZMod p) ^ (4 * k) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exfalso
      have hpow1 : (2 : ZMod p) ^ (4 * k) = 1 := sub_eq_zero.mp h1
      have hd4k : d ∣ 4 * k := orderOf_dvd_of_pow_eq_one hpow1
      have hle : d ≤ 4 * k := Nat.le_of_dvd (by omega) hd4k
      omega
    · linear_combination h2
  have ⟨u, hu⟩ := hk_dvd
  have hu_dvd : u ∣ m ^ 4 := ⟨k, by rw [hu, mul_comm]⟩
  have hu_odd : Odd u := odd_of_dvd_odd hm4_odd hu_dvd
  obtain ⟨t, ht⟩ := hu_odd
  have hu_pos : 0 < u := by omega
  have hu_lt_p : u < p := by
    have h1 : u ≤ m ^ 4 := by
      rw [hu]
      exact Nat.le_mul_of_pos_left u hk_pos
    have h2 : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
    omega
  have hpow_fac :
      ((2 : ℤ) ^ (4 * k) + 1) * altSum ((2 : ℤ) ^ (4 * k)) t = (2 : ℤ) ^ (4 * m ^ 4) + 1 := by
    rw [mul_altSum, ← pow_mul, ← ht, show 4 * k * u = 4 * (k * u) by ring, ← hu]
  have hdvdZ_full : ((p ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (4 * m ^ 4) + 1 := by
    exact_mod_cast hdvd
  have hnd_alt : ¬ ((p : ℤ) ∣ altSum ((2 : ℤ) ^ (4 * k)) t) := by
    intro hd_alt
    have h0 : (altSum ((2 : ℤ) ^ (4 * k)) t : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd_alt
    have ha : (((2 : ℤ) ^ (4 * k) : ℤ) : ZMod p) = -1 := by
      push_cast
      exact h2_4k_neg
    rw [altSum_cast_zmod _ ha t, ← ht] at h0
    have hpu : p ∣ u := (ZMod.natCast_eq_zero_iff u p).mp h0
    have hle : p ≤ u := Nat.le_of_dvd hu_pos hpu
    omega
  have hdvdZ_4k : ((p ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 := by
    rw [← hpow_fac] at hdvdZ_full
    exact int_sq_dvd_of_mul hp hnd_alt hdvdZ_full
  have hdvdZ_8k : ((p ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (8 * k) - 1 := by
    have hmul : (2 : ℤ) ^ (8 * k) - 1 = ((2 : ℤ) ^ (4 * k) + 1) * ((2 : ℤ) ^ (4 * k) - 1) := by
      have : (2 : ℤ) ^ (8 * k) = ((2 : ℤ) ^ (4 * k)) ^ 2 := by
        rw [← pow_mul, show 4 * k * 2 = 8 * k by ring]
      rw [this]
      ring
    rw [hmul]
    exact dvd_mul_of_dvd_left hdvdZ_4k _
  have hprod :
      ∏ s ∈ (8 * k).divisors, Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic s ℤ) =
        (2 : ℤ) ^ (8 * k) - 1 := by
    have hpoly := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 8 * k) ℤ
    have hev := congrArg (Polynomial.eval (2 : ℤ)) hpoly
    simpa [Polynomial.eval_prod] using hev
  have hmem : 8 * k ∈ (8 * k).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hsplit :
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) *
        ∏ s ∈ (8 * k).divisors.erase (8 * k),
          Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic s ℤ) = (2 : ℤ) ^ (8 * k) - 1 := by
    rw [Finset.mul_prod_erase (8 * k).divisors
      (fun s => Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic s ℤ)) hmem, hprod]
  have hnd_rest :
      ¬ ((p : ℤ) ∣ ∏ s ∈ (8 * k).divisors.erase (8 * k),
        Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic s ℤ)) := by
    apply not_dvd_prod_of_forall hp
    intro s hs
    rw [Finset.mem_erase, Nat.mem_divisors] at hs
    obtain ⟨hne, hsdvd, _⟩ := hs
    have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hsdvd (by omega)
    have hs_lt : s < 8 * k := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hsdvd) hne
    intro hps
    have hpoly_s := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hs_pos ℤ
    have hmem_s : s ∈ s.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
    have hdvd_poly : Polynomial.cyclotomic s ℤ ∣ Polynomial.X ^ s - 1 := by
      rw [← hpoly_s]
      exact Finset.dvd_prod_of_mem _ hmem_s
    have hdvd_eval : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic s ℤ) ∣ (2 : ℤ) ^ s - 1 := by
      have := map_dvd (Polynomial.evalRingHom (2 : ℤ)) hdvd_poly
      simpa using this
    have hp_sub : (p : ℤ) ∣ (2 : ℤ) ^ s - 1 := dvd_trans hps hdvd_eval
    have h0 : (((2 : ℤ) ^ s - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_sub
    push_cast at h0
    have hpow1 : (2 : ZMod p) ^ s = 1 := sub_eq_zero.mp h0
    have hds : d ∣ s := orderOf_dvd_of_pow_eq_one hpow1
    have hle : d ≤ s := Nat.le_of_dvd hs_pos hds
    omega
  have hphi_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) := by
    rw [← hsplit] at hdvdZ_8k
    exact int_sq_dvd_of_mul hp hnd_rest hdvdZ_8k
  exact ⟨hk_odd, hk_gt1, hphi_dvd⟩

theorem h2_main : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro m hm1 hodd hp hphi_lt hdvd
  set p : ℕ := (2 * m) ^ 4 + 1 with hp_def
  set k : ℕ := orderOf (2 : ZMod p) / 8 with hk_def
  obtain ⟨hk_odd, hk_gt1, hphi_dvd⟩ := struct_of_dvd m hm1 hodd hp hdvd
  set Φ : ℤ := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) with hΦ_def
  have hΦ_pos : 0 < Φ := Polynomial.cyclotomic_pos' (8 * k) (by decide : (1 : ℤ) < 2)
  have hp2_pos : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by positivity
  obtain ⟨c, hc⟩ := hphi_dvd
  have hc' : Φ = ((p ^ 2 : ℕ) : ℤ) * c := hc
  have hc_pos : 0 < c := by nlinarith
  have hp2_mod : ((p ^ 2 : ℕ) : ℤ) % 512 = 289 := sq_mod_512_of_odd m hodd
  have hΦ_mod4096 := eval_two_cyclotomic_eight_mul_mod_4096 k hk_odd
  have hΦ_mod512 : Φ % 512 = 1 ∨ Φ % 512 = 17 ∨ Φ % 512 = 241 := by
    rcases hΦ_mod4096 with h1 | h17 | h241
    · left; omega
    · right; left; omega
    · right; right; omega
  have hmul_mod : (289 * (c % 512)) % 512 = Φ % 512 := by
    calc (289 * (c % 512)) % 512
        = ((((p ^ 2 : ℕ) : ℤ) % 512) * (c % 512)) % 512 := by rw [hp2_mod]
      _ = (((p ^ 2 : ℕ) : ℤ) * c) % 512 := (Int.mul_emod _ _ _).symm
      _ = Φ % 512 := by rw [← hc']
  have hc_mod : c % 512 = 225 ∨ c % 512 = 241 ∨ c % 512 = 465 := by
    have hsimp : (225 * (289 * (c % 512))) % 512 = c % 512 := by
      have : 225 * (289 * (c % 512)) = c % 512 + 512 * (127 * (c % 512)) := by ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_emod]
    have hkey : c % 512 = (225 * (Φ % 512)) % 512 := by
      calc c % 512
          = (225 * (289 * (c % 512))) % 512 := hsimp.symm
        _ = (225 % 512 * ((289 * (c % 512)) % 512)) % 512 := Int.mul_emod _ _ _
        _ = (225 % 512 * (Φ % 512)) % 512 := by rw [hmul_mod]
        _ = (225 % 512 * ((Φ % 512) % 512)) % 512 := by rw [Int.emod_emod]
        _ = (225 * (Φ % 512)) % 512 := (Int.mul_emod _ _ _).symm
    rcases hΦ_mod512 with h1 | h17 | h241
    · left; rw [hkey, h1]; norm_num
    · right; left; rw [hkey, h17]; norm_num
    · right; right; rw [hkey, h241]; norm_num
  have hΦ_dvd_pow : Φ ∣ (2 : ℤ) ^ (4 * k) + 1 := by
    rw [← prod_eval_cyclotomic_eight_mul (2 : ℤ) (by decide) k hk_odd]
    have hmem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩
    exact Finset.dvd_prod_of_mem _ hmem
  have hnd3_Φ : ¬ ((3 : ℤ) ∣ Φ) := fun h3 =>
    not_three_dvd_two_pow_four_mul_add_one k (dvd_trans h3 hΦ_dvd_pow)
  have hnd3_c : ¬ ((3 : ℤ) ∣ c) := fun h3 =>
    hnd3_Φ (by rw [hc']; exact dvd_mul_of_dvd_right h3 _)
  have hc_ne225 : c ≠ 225 := by
    intro h225
    apply hnd3_c
    rw [h225]
    exact ⟨75, by norm_num⟩
  have hc_ge : 241 ≤ c := by omega
  have hle : 241 * ((p ^ 2 : ℕ) : ℤ) ≤ Φ := by
    rw [hc']
    nlinarith
  omega

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H2.h2_main
