import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step
-- mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @bigdegenenergy
-- Proved here.
-- (1) Mod 3: 7 divides u, so 6 = phi(7) divides phi(u), and 3 does not divide u.
--     So 3 does not divide u + phi(u) = sigma(u).
-- (2) For p = 1 mod 3, sigma(p^e) = e + 1 mod 3, and sigma(p^e) divides sigma(u).
--     So e_p is not 2 mod 3. For p = 7 with e_7 even this gives e_7 = 4 or e_7 >= 6.
-- (3) Strong window with e_7 >= 4: sigma(7^e)/7^e >= 2801/2401. With 5, 7, 11, q
--     the lower window bound fails for every q in [97, 114), and 114 to 126 are not prime.
--     So every other prime factor is at least 127.
-- Left: H1 (e_7 = 4, so 2801 = sigma(7^4) divides u + phi(u)) and H2 (e_7 >= 6).

namespace OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

/-- e_7 = 4, so the prime 2801 = sigma(7^4) divides u + phi(u). -/
def H1 : Prop :=
  ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → 5 ∣ u →
  (∃ q ∈ u.primeFactors, q % 5 = 1 ∧ u.factorization q % 5 = 4) → 7 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 7 = 1 ∧ u.factorization q % 7 = 6) ∨
    ((q % 7 = 2 ∨ q % 7 = 4) ∧ u.factorization q % 3 = 2)) → 11 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 11 = 1 ∧ u.factorization q % 11 = 10) ∨
    ((q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 9) ∧ u.factorization q % 5 = 4)) →
  ¬ 13 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 61 ≤ p) →
  u.factorization 11 % 5 = 4 →
  16105 ∣ u + u.totient → (¬ 3221 ∣ u ∧ 3221 ∣ ((∏ p ∈ u.primeFactors, p) + ∏ p ∈ u.primeFactors, (p - 1)) ∧ 1331 ∣ u + u.totient) →
  (u.factorization 5 % 5 = 4 ∧ 781 ∣ u + u.totient) →
  (∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 97 ≤ p) →
  71 ∣ (∏ p ∈ u.primeFactors, p) + ∏ p ∈ u.primeFactors, (p - 1) →
  6 ≤ u.primeFactors.card →
  ¬ 3 ∣ u + u.totient →
  (∀ p ∈ u.primeFactors, p % 3 = 1 → u.factorization p % 3 ≠ 2) →
  (∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 127 ≤ p) →
  u.factorization 7 = 4 → 2801 ∣ u + u.totient →
  sigma 1 u ≠ u + u.totient

/-- e_7 is at least 6. -/
def H2 : Prop :=
  ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → 5 ∣ u →
  (∃ q ∈ u.primeFactors, q % 5 = 1 ∧ u.factorization q % 5 = 4) → 7 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 7 = 1 ∧ u.factorization q % 7 = 6) ∨
    ((q % 7 = 2 ∨ q % 7 = 4) ∧ u.factorization q % 3 = 2)) → 11 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 11 = 1 ∧ u.factorization q % 11 = 10) ∨
    ((q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 9) ∧ u.factorization q % 5 = 4)) →
  ¬ 13 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 61 ≤ p) →
  u.factorization 11 % 5 = 4 →
  16105 ∣ u + u.totient → (¬ 3221 ∣ u ∧ 3221 ∣ ((∏ p ∈ u.primeFactors, p) + ∏ p ∈ u.primeFactors, (p - 1)) ∧ 1331 ∣ u + u.totient) →
  (u.factorization 5 % 5 = 4 ∧ 781 ∣ u + u.totient) →
  (∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 97 ≤ p) →
  71 ∣ (∏ p ∈ u.primeFactors, p) + ∏ p ∈ u.primeFactors, (p - 1) →
  6 ≤ u.primeFactors.card →
  ¬ 3 ∣ u + u.totient →
  (∀ p ∈ u.primeFactors, p % 3 = 1 → u.factorization p % 3 ≠ 2) →
  (∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 127 ≤ p) →
  6 ≤ u.factorization 7 →
  sigma 1 u ≠ u + u.totient

lemma geom_mod3 (p : ℕ) (hp : p % 3 = 1) : ∀ n : ℕ, (∑ j ∈ range n, p ^ j) % 3 = n % 3
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, Nat.add_mod, geom_mod3 p hp n, Nat.pow_mod, hp, one_pow]
    omega

lemma three_not {u : ℕ} (h3 : ¬ 3 ∣ u) (h7 : 7 ∣ u) : ¬ 3 ∣ u + u.totient := by
  have ht : Nat.totient 7 ∣ u.totient := Nat.totient_dvd_of_dvd h7
  rw [Nat.totient_prime (by norm_num)] at ht
  obtain ⟨c, hc⟩ := ht
  omega

lemma mod3_exp {u p : ℕ} (hu : u ≠ 0) (hp : p.Prime) (hp3 : p % 3 = 1)
    (hn : ¬ 3 ∣ sigma 1 u) : u.factorization p % 3 ≠ 2 := by
  intro he
  have hd := OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.pp_dvd hp hu
  rw [sigma_one_apply_prime_pow hp] at hd
  have hm := geom_mod3 p hp3 (u.factorization p + 1)
  have h3 : 3 ∣ ∑ j ∈ range (u.factorization p + 1), p ^ j := by omega
  exact hn (dvd_trans h3 hd)

lemma even_fact {u : ℕ} (hs : IsSquare u) (hu : u ≠ 0) (p : ℕ) : Even (u.factorization p) := by
  obtain ⟨k, rfl⟩ := hs
  have hk : k ≠ 0 := by rintro rfl; simp at hu
  rw [Nat.factorization_mul hk hk, Finsupp.add_apply]
  exact ⟨_, rfl⟩

lemma pp_lower3 {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) (h5 : p = 5 → 4 ≤ k)
    (h7 : p = 7 → 4 ≤ k) (h11 : p = 11 → 4 ≤ k) :
    p ^ k * (if p = 7 then 2801 else if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1) ≤
      sigma 1 (p ^ k) * (if p = 7 then 2401 else if p = 5 then 625 else if p = 11 then 14641 else p * p) := by
  by_cases e7 : p = 7
  · rw [if_pos e7, if_pos e7]
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 + 1 + 1 + 1 := ⟨k - 4, by have := h7 e7; omega⟩
    have hs := OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.sig_ge4 hp c
    subst e7
    calc 7 ^ (c + 1 + 1 + 1 + 1) * 2801 = (7 ^ c * (7 * 7 * 7 * 7 + 7 * 7 * 7 + 7 * 7 + 7 + 1)) * 2401 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  · rw [if_neg e7, if_neg e7]
    exact OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.pp_lower2 hp hk h5 h11

lemma strong_lower3 {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h5 : 4 ≤ u.factorization 5)
    (h7 : 4 ≤ u.factorization 7) (h11 : 4 ≤ u.factorization 11) :
    u * ∏ p ∈ u.primeFactors, (if p = 7 then 2801 else if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1) ≤
      sigma 1 u * ∏ p ∈ u.primeFactors, (if p = 7 then 2401 else if p = 5 then 625 else if p = 11 then 14641 else p * p) := by
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  have hu' := Nat.prod_primeFactors_pow_factorization hu
  calc u * ∏ p ∈ u.primeFactors, (if p = 7 then 2801 else if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1)
      = (∏ p ∈ u.primeFactors, p ^ u.factorization p) * ∏ p ∈ u.primeFactors, (if p = 7 then 2801 else if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1) := by
        rw [← hu']
    _ = ∏ p ∈ u.primeFactors, (p ^ u.factorization p * (if p = 7 then 2801 else if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1)) :=
        Finset.prod_mul_distrib.symm
    _ ≤ ∏ p ∈ u.primeFactors, (sigma 1 (p ^ u.factorization p) * (if p = 7 then 2401 else if p = 5 then 625 else if p = 11 then 14641 else p * p)) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have h2 : p * p ∣ u :=
          OMA.R_mo_342609_R1_H1_R1.sq_dvd hpr hsq (Nat.dvd_of_mem_primeFactors hp)
        have hk : 2 ≤ u.factorization p := by
          rw [← pow_two] at h2
          exact (hpr.pow_dvd_iff_le_factorization hu).mp h2
        exact pp_lower3 hpr hk (fun e => by subst e; exact h5) (fun e => by subst e; exact h7)
          (fun e => by subst e; exact h11)
    _ = sigma 1 u * ∏ p ∈ u.primeFactors, (if p = 7 then 2401 else if p = 5 then 625 else if p = 11 then 14641 else p * p) := by
        rw [Finset.prod_mul_distrib, hs]

lemma g3_pos (p : ℕ) : 0 < (if p = 7 then 2801 else if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1) := by
  split_ifs <;> omega

lemma h3_le_g3 (p : ℕ) : (if p = 7 then 2401 else if p = 5 then 625 else if p = 11 then 14641 else p * p) ≤ (if p = 7 then 2801 else if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1) := by
  split_ifs <;> omega

/-- Every q in [97, 114) makes the subset 5, 7, 11, q break the e_7 >= 4 strong window. -/
lemma tab3 : ∀ q, q < 114 → 97 ≤ q →
    (∏ x ∈ ({5, 7, 11, q} : Finset ℕ), x + ∏ x ∈ ({5, 7, 11, q} : Finset ℕ), (x - 1)) *
        ∏ x ∈ ({5, 7, 11, q} : Finset ℕ), (if x = 7 then 2401 else if x = 5 then 625 else if x = 11 then 14641 else x * x) <
      (∏ x ∈ ({5, 7, 11, q} : Finset ℕ), (if x = 7 then 2801 else if x = 5 then 781 else if x = 11 then 16105 else x * x + x + 1)) * ∏ x ∈ ({5, 7, 11, q} : Finset ℕ), x := by
  decide +kernel

lemma big127 {u : ℕ} (hu : u ≠ 0) (h5 : 5 ∣ u) (h7 : 7 ∣ u) (h11 : 11 ∣ u)
    (hb : ∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 97 ≤ p)
    (hS : (∏ p ∈ u.primeFactors, (if p = 7 then 2801 else if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1)) * ∏ p ∈ u.primeFactors, p ≤
      (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) * ∏ p ∈ u.primeFactors, (if p = 7 then 2401 else if p = 5 then 625 else if p = 11 then 14641 else p * p)) :
    ∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 127 ≤ p := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  rcases hb p hp with r | r | r | r
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr (Or.inl r))
  right; right; right
  by_contra hlt
  by_cases h114 : p < 114
  · refine OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.window2
      (g := fun x => (if x = 7 then 2801 else if x = 5 then 781 else if x = 11 then 16105 else x * x + x + 1))
      (h := fun x => (if x = 7 then 2401 else if x = 5 then 625 else if x = 11 then 14641 else x * x))
      (fun x => g3_pos x) (fun x => h3_le_g3 x) u.primeFactors {5, 7, 11, p}
      (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos) ?_ (tab3 p h114 r) hS
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hu⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hu⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h11, hu⟩
    · exact hp
  · have a : 114 ≤ p := by omega
    have b : p < 127 := by omega
    interval_cases p <;> norm_num at hpr

lemma sig74 : sigma 1 (7 ^ 4) = 2801 := by
  rw [sigma_one_apply_prime_pow (by norm_num)]
  decide +kernel

lemma seven_cases {e : ℕ} (h : Even e) (h2 : 2 ≤ e) (h3 : e % 3 ≠ 2) : e = 4 ∨ 6 ≤ e := by
  obtain ⟨m, hm⟩ := h
  omega

lemma ge4_of_mod5 {e : ℕ} (h : e % 5 = 4) : 4 ≤ e := by omega

lemma ge4_of_cases {e : ℕ} (h : e = 4 ∨ 6 ≤ e) : 4 ≤ e := by omega

theorem main : H1 → H2 →
    OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 hw11 h13 hup hlo hb he hd hpre h5w hb97 h71 hc6 heq
  have hu : u ≠ 0 := by rintro rfl; exact absurd ho (by decide)
  have hn3 : ¬ 3 ∣ u + u.totient := three_not hpr h7
  have hsig : ¬ 3 ∣ sigma 1 u := by rw [heq]; exact hn3
  have hm3 : ∀ p ∈ u.primeFactors, p % 3 = 1 → u.factorization p % 3 ≠ 2 :=
    fun p hp hp3 => mod3_exp hu (Nat.prime_of_mem_primeFactors hp) hp3 hsig
  have h7m : u.factorization 7 % 3 ≠ 2 :=
    hm3 7 (Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hu⟩) (by norm_num)
  have h7e := even_fact hs hu 7
  have h77 : 7 * 7 ∣ u := OMA.R_mo_342609_R1_H1_R1.sq_dvd (by norm_num) hs h7
  have h7k : 2 ≤ u.factorization 7 := by
    rw [← pow_two] at h77
    exact ((show Nat.Prime 7 by norm_num).pow_dvd_iff_le_factorization hu).mp h77
  have h7c : u.factorization 7 = 4 ∨ 6 ≤ u.factorization 7 := seven_cases h7e h7k h7m
  have he5 : 4 ≤ u.factorization 5 := ge4_of_mod5 h5w.1
  have he11 : 4 ≤ u.factorization 11 := ge4_of_mod5 he
  have he7 : 4 ≤ u.factorization 7 := ge4_of_cases h7c
  have hsl := strong_lower3 hu hs he5 he7 he11
  rw [heq] at hsl
  have hS := OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.cancel
    (Nat.pos_of_ne_zero hu) (Nat.totient_mul_prod_primeFactors u) hsl
  have hb127 := big127 hu h5 h7 h11 hb97 hS
  rcases h7c with e4 | e6
  · have h2801 : 2801 ∣ u + u.totient := by
      have hd7 := OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.pp_dvd
        (show Nat.Prime 7 by norm_num) hu
      rw [e4, sig74, heq] at hd7
      exact hd7
    exact h1 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 hw11 h13 hup hlo hb he hd hpre h5w hb97 h71 hc6
      hn3 hm3 hb127 e4 h2801 heq
  · exact h2 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 hw11 h13 hup hlo hb he hd hpre h5w hb97 h71 hc6
      hn3 hm3 hb127 e6 heq

end OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
