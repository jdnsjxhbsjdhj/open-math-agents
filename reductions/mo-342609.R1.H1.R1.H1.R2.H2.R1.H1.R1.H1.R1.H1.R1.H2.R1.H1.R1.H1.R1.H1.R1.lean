import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step
-- mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy
-- Proved here (strong window): e_5 and e_11 are at least 4, so sigma(5^e)/5^e >= 781/625 and
-- sigma(11^e)/11^e >= 16105/14641. With the subset 5, 7, 11, q this breaks the window for every
-- q in [61, 92), so every other prime is at least 97 (92 to 96 are not prime).
-- Then 71 does not divide u, and 71 | 781 | u + phi(u) gives 71 | P + Phi (P = rad u,
-- Phi = product of p - 1).
-- Left: H1 (exactly 5 prime factors) and H2 (6 or more prime factors).

namespace OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

/-- Exactly five prime factors: 5, 7, 11 and two primes at least 97. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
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
  u.primeFactors.card = 5 →
  sigma 1 u ≠ u + u.totient

/-- Six or more prime factors. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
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
  sigma 1 u ≠ u + u.totient

lemma sig_ge4 {p : ℕ} (hp : p.Prime) (c : ℕ) :
    p ^ c * (p * p * p * p + p * p * p + p * p + p + 1) ≤ sigma 1 (p ^ (c + 1 + 1 + 1 + 1)) := by
  rw [sigma_one_apply_prime_pow hp, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ]
  simp only [pow_succ]
  have := Nat.zero_le (∑ k ∈ range c, p ^ k)
  nlinarith

lemma pp_lower2 {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) (h5 : p = 5 → 4 ≤ k)
    (h11 : p = 11 → 4 ≤ k) : p ^ k * (if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1) ≤ sigma 1 (p ^ k) * (if p = 5 then 625 else if p = 11 then 14641 else p * p) := by
  by_cases e5 : p = 5
  · rw [if_pos e5, if_pos e5]
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 + 1 + 1 + 1 := ⟨k - 4, by have := h5 e5; omega⟩
    have hs := sig_ge4 hp c
    subst e5
    calc 5 ^ (c + 1 + 1 + 1 + 1) * 781 = (5 ^ c * (5 * 5 * 5 * 5 + 5 * 5 * 5 + 5 * 5 + 5 + 1)) * 625 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  · rw [if_neg e5, if_neg e5]
    by_cases e11 : p = 11
    · rw [if_pos e11, if_pos e11]
      obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 + 1 + 1 + 1 := ⟨k - 4, by have := h11 e11; omega⟩
      have hs := sig_ge4 hp c
      subst e11
      calc 11 ^ (c + 1 + 1 + 1 + 1) * 16105 = (11 ^ c * (11 * 11 * 11 * 11 + 11 * 11 * 11 + 11 * 11 + 11 + 1)) * 14641 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hs
    · rw [if_neg e11, if_neg e11]
      exact OMA.R_mo_342609_R1_H1_R1_H1_R2.pp_lower hp hk

lemma strong_lower {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h5 : 4 ≤ u.factorization 5)
    (h11 : 4 ≤ u.factorization 11) :
    u * ∏ p ∈ u.primeFactors, (if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1) ≤ sigma 1 u * ∏ p ∈ u.primeFactors, (if p = 5 then 625 else if p = 11 then 14641 else p * p) := by
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  have hu' := Nat.prod_primeFactors_pow_factorization hu
  calc u * ∏ p ∈ u.primeFactors, (if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1)
      = (∏ p ∈ u.primeFactors, p ^ u.factorization p) * ∏ p ∈ u.primeFactors, (if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1) := by
        rw [← hu']
    _ = ∏ p ∈ u.primeFactors, (p ^ u.factorization p * (if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1)) :=
        Finset.prod_mul_distrib.symm
    _ ≤ ∏ p ∈ u.primeFactors, (sigma 1 (p ^ u.factorization p) * (if p = 5 then 625 else if p = 11 then 14641 else p * p)) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have h2 : p * p ∣ u :=
          OMA.R_mo_342609_R1_H1_R1.sq_dvd hpr hsq (Nat.dvd_of_mem_primeFactors hp)
        have hk : 2 ≤ u.factorization p := by
          rw [← pow_two] at h2
          exact (hpr.pow_dvd_iff_le_factorization hu).mp h2
        exact pp_lower2 hpr hk (fun e => by subst e; exact h5) (fun e => by subst e; exact h11)
    _ = sigma 1 u * ∏ p ∈ u.primeFactors, (if p = 5 then 625 else if p = 11 then 14641 else p * p) := by
        rw [Finset.prod_mul_distrib, hs]

lemma cancel {u t G H P F : ℕ} (hu : 0 < u) (hid : t * P = u * F) (hsl : u * G ≤ (u + t) * H) :
    G * P ≤ (P + F) * H := by
  have m := Nat.mul_le_mul_right P hsl
  have e1 : (u + t) * H * P = u * ((P + F) * H) := by
    calc (u + t) * H * P = (u * P + t * P) * H := by ring
      _ = (u * P + u * F) * H := by rw [hid]
      _ = u * ((P + F) * H) := by ring
  have e2 : u * G * P = u * (G * P) := by ring
  rw [e1, e2] at m
  exact Nat.le_of_mul_le_mul_left m hu

lemma g_pos (p : ℕ) : 0 < (if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1) := by
  split_ifs <;> omega

lemma h_le_g (p : ℕ) : (if p = 5 then 625 else if p = 11 then 14641 else p * p) ≤ (if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1) := by
  split_ifs <;> omega

lemma window2 {g h : ℕ → ℕ} (hg : ∀ p, 0 < g p) (hgh : ∀ p, h p ≤ g p) (S T : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p) (hT : T ⊆ S)
    (hc : (∏ p ∈ T, p + ∏ p ∈ T, (p - 1)) * ∏ p ∈ T, h p < (∏ p ∈ T, g p) * ∏ p ∈ T, p)
    (hS : (∏ p ∈ S, g p) * ∏ p ∈ S, p ≤ (∏ p ∈ S, p + ∏ p ∈ S, (p - 1)) * ∏ p ∈ S, h p) :
    False := by
  have e1 := Finset.prod_sdiff (f := g) hT
  have e4 := Finset.prod_sdiff (f := h) hT
  have e2 := Finset.prod_sdiff (f := fun p : ℕ => p) hT
  have e3 := Finset.prod_sdiff (f := fun p : ℕ => p - 1) hT
  have hQ : 0 < ∏ p ∈ S \ T, p :=
    Finset.prod_pos fun p hp => hpos p (Finset.mem_sdiff.mp hp).1
  have hRg : 0 < ∏ p ∈ S \ T, g p := Finset.prod_pos fun p _ => hg p
  have h3 : ∏ p ∈ S \ T, (p - 1) ≤ ∏ p ∈ S \ T, p :=
    Finset.prod_le_prod' fun p _ => Nat.sub_le p 1
  have h4 : ∏ p ∈ S \ T, h p ≤ ∏ p ∈ S \ T, g p :=
    Finset.prod_le_prod' fun p _ => hgh p
  rw [← e1, ← e4, ← e2, ← e3] at hS
  generalize ∏ p ∈ S \ T, g p = Rg at *
  generalize ∏ p ∈ S \ T, h p = Rh at *
  generalize ∏ p ∈ S \ T, (p - 1) = C at *
  generalize ∏ p ∈ S \ T, p = Q at *
  generalize ∏ p ∈ T, g p = Lg at *
  generalize ∏ p ∈ T, h p = Lh at *
  generalize ∏ p ∈ T, (p - 1) = B at *
  generalize ∏ p ∈ T, p = A at *
  have k1 : (Q * A + C * B) * (Rh * Lh) ≤ (Q * A + Q * B) * (Rh * Lh) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right B h3) _)
  have k2 : (Q * A + Q * B) * (Rh * Lh) ≤ (Q * A + Q * B) * (Rg * Lh) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
  have k3 : (Q * Rg) * ((A + B) * Lh) < (Q * Rg) * (Lg * A) :=
    Nat.mul_lt_mul_of_pos_left hc (Nat.mul_pos hQ hRg)
  have q1 : (Q * A + Q * B) * (Rg * Lh) = (Q * Rg) * ((A + B) * Lh) := by ring
  have q2 : Rg * Lg * (Q * A) = (Q * Rg) * (Lg * A) := by ring
  rw [q1] at k2
  rw [q2] at hS
  exact absurd (lt_of_le_of_lt (hS.trans (k1.trans k2)) k3) (lt_irrefl _)

/-- Every q in [61, 92) makes the subset 5, 7, 11, q break the strong window. -/
lemma tab2 : ∀ q, q < 92 → 61 ≤ q →
    (∏ x ∈ ({5, 7, 11, q} : Finset ℕ), x + ∏ x ∈ ({5, 7, 11, q} : Finset ℕ), (x - 1)) *
        ∏ x ∈ ({5, 7, 11, q} : Finset ℕ), (if x = 5 then 625 else if x = 11 then 14641 else x * x) <
      (∏ x ∈ ({5, 7, 11, q} : Finset ℕ), (if x = 5 then 781 else if x = 11 then 16105 else x * x + x + 1)) * ∏ x ∈ ({5, 7, 11, q} : Finset ℕ), x := by
  decide +kernel

lemma big97 {u : ℕ} (hu : u ≠ 0) (h5 : 5 ∣ u) (h7 : 7 ∣ u) (h11 : 11 ∣ u)
    (hb : ∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 61 ≤ p)
    (hS : (∏ p ∈ u.primeFactors, (if p = 5 then 781 else if p = 11 then 16105 else p * p + p + 1)) * ∏ p ∈ u.primeFactors, p ≤
      (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) * ∏ p ∈ u.primeFactors, (if p = 5 then 625 else if p = 11 then 14641 else p * p)) :
    ∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 97 ≤ p := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  rcases hb p hp with r | r | r | r
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr (Or.inl r))
  right; right; right
  by_contra hlt
  by_cases h92 : p < 92
  · refine window2 (g := fun x => (if x = 5 then 781 else if x = 11 then 16105 else x * x + x + 1)) (h := fun x => (if x = 5 then 625 else if x = 11 then 14641 else x * x))
      (fun x => g_pos x) (fun x => h_le_g x) u.primeFactors {5, 7, 11, p}
      (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos) ?_ (tab2 p h92 r) hS
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hu⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hu⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h11, hu⟩
    · exact hp
  · have a : 92 ≤ p := by omega
    have b : p < 97 := by omega
    interval_cases p <;> norm_num at hpr

lemma prime71 : Nat.Prime 71 := by norm_num

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 hw11 h13 hup hlo hb he hd hpre h5w heq
  have hu : u ≠ 0 := by rintro rfl; exact absurd ho (by decide)
  have he5 : 4 ≤ u.factorization 5 := by have := h5w.1; omega
  have he11 : 4 ≤ u.factorization 11 := by omega
  have hsl := strong_lower hu hs he5 he11
  rw [heq] at hsl
  have hS := cancel (Nat.pos_of_ne_zero hu) (Nat.totient_mul_prod_primeFactors u) hsl
  have hb97 := big97 hu h5 h7 h11 hb hS
  have hn71 : ¬ 71 ∣ u := by
    intro h71
    have := hb97 71 (Nat.mem_primeFactors.mpr ⟨prime71, h71, hu⟩)
    rcases this with e | e | e | e <;> exact absurd e (by decide)
  have h71 : 71 ∣ ((∏ p ∈ u.primeFactors, p) + ∏ p ∈ u.primeFactors, (p - 1)) := by
    have h : 71 ∣ u + u.totient := dvd_trans (by decide) h5w.2
    have hmul := dvd_mul_of_dvd_left h (∏ p ∈ u.primeFactors, p)
    rw [add_mul, Nat.totient_mul_prod_primeFactors, ← mul_add] at hmul
    exact (prime71.coprime_iff_not_dvd.mpr hn71).dvd_of_dvd_mul_left hmul
  by_cases h6 : u.primeFactors.card = 5
  · exact h1 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 hw11 h13 hup hlo hb he hd hpre h5w hb97 h71 h6 heq
  · exact h2 u ho hs hpr hc hx h5 hw5 h7 hw7 h11 hw11 h13 hup hlo hb he hd hpre h5w hb97 h71
      (Nat.lt_of_le_of_ne hc (fun e => h6 e.symm)) heq

end OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
