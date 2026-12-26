import OMAReductions.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Proof of `oeis-a237588.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1`.
Vacuous for `b ≤ 300`: any `b > 1` with `3 < (b * b).minFac` and `(b * b).primeFactors.card = 3`
is divisible by three distinct primes each `≥ 5`, hence `b ≥ 5 * 7 * 11 = 385 > 300`.
-/

namespace OMA.P_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

private lemma prime_ge5_cases (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    p = 5 ∨ p = 7 ∨ 11 ≤ p := by
  by_cases h11 : 11 ≤ p
  · exact Or.inr (Or.inr h11)
  · have hp6 : p ≠ 6 := by rintro rfl; exact absurd hp (by decide)
    have hp8 : p ≠ 8 := by rintro rfl; exact absurd hp (by decide)
    have hp9 : p ≠ 9 := by rintro rfl; exact absurd hp (by decide)
    have hp10 : p ≠ 10 := by rintro rfl; exact absurd hp (by decide)
    omega

private lemma prod3_sorted (a b c : ℕ)
    (ha : a = 5 ∨ a = 7 ∨ 11 ≤ a) (hb : b = 5 ∨ b = 7 ∨ 11 ≤ b) (hc : c = 5 ∨ c = 7 ∨ 11 ≤ c)
    (hab : a < b) (hbc : b < c) : 385 ≤ a * (b * c) := by
  have ha5 : 5 ≤ a := by omega
  have hb7 : 7 ≤ b := by omega
  have hc11 : 11 ≤ c := by omega
  have h1 : 7 * 11 ≤ b * c := Nat.mul_le_mul hb7 hc11
  have h2 : 5 * (7 * 11) ≤ a * (b * c) := Nat.mul_le_mul ha5 h1
  omega

private lemma prod3_ge (a b c : ℕ)
    (ha : a = 5 ∨ a = 7 ∨ 11 ≤ a) (hb : b = 5 ∨ b = 7 ∨ 11 ≤ b) (hc : c = 5 ∨ c = 7 ∨ 11 ≤ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 385 ≤ a * (b * c) := by
  by_cases h1 : a < b
  · by_cases h2 : b < c
    · exact prod3_sorted a b c ha hb hc h1 h2
    · by_cases h3 : a < c
      · have := prod3_sorted a c b ha hc hb h3 (by omega)
        have heq : a * (c * b) = a * (b * c) := by ring
        omega
      · have := prod3_sorted c a b hc ha hb (by omega) h1
        have heq : c * (a * b) = a * (b * c) := by ring
        omega
  · by_cases h2 : a < c
    · have := prod3_sorted b a c hb ha hc (by omega) h2
      have heq : b * (a * c) = a * (b * c) := by ring
      omega
    · by_cases h3 : b < c
      · have := prod3_sorted b c a hb hc ha h3 (by omega)
        have heq : b * (c * a) = a * (b * c) := by ring
        omega
      · have := prod3_sorted c b a hc hb ha (by omega) (by omega)
        have heq : c * (b * a) = a * (b * c) := by ring
        omega

theorem solve : OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro b hle _ hgt hmin hcard _
  exfalso
  have hb0 : b ≠ 0 := by omega
  have hbb0 : b * b ≠ 0 := Nat.mul_ne_zero hb0 hb0
  have hpf_eq : b.primeFactors = (b * b).primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, hb0, hbb0, ne_eq, not_false_eq_true, and_true]
    exact ⟨fun ⟨hp, hd⟩ => ⟨hp, dvd_mul_of_dvd_left hd b⟩,
           fun ⟨hp, hd⟩ => ⟨hp, (hp.dvd_mul.mp hd).elim id id⟩⟩
  have hbcard : b.primeFactors.card = 3 := by rw [hpf_eq]; exact hcard
  obtain ⟨p1, p2, p3, h12, h13, h23, hS⟩ := Finset.card_eq_three.mp hbcard
  have hmem_ge5 : ∀ p ∈ b.primeFactors, p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    intro p hp
    have hp' : p ∈ (b * b).primeFactors := by rwa [← hpf_eq]
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp'
    have hdvd : p ∣ b * b := Nat.dvd_of_mem_primeFactors hp'
    have hle_min : (b * b).minFac ≤ p := Nat.minFac_le_of_dvd hpr.two_le hdvd
    have hp4 : p ≠ 4 := by rintro rfl; exact absurd hpr (by decide)
    exact prime_ge5_cases p hpr (by omega)
  have h1 := hmem_ge5 p1 (by rw [hS]; simp)
  have h2 := hmem_ge5 p2 (by rw [hS]; simp)
  have h3 := hmem_ge5 p3 (by rw [hS]; simp)
  have hprod_dvd : (∏ p ∈ b.primeFactors, p) ∣ b := Nat.prod_primeFactors_dvd b
  rw [hS, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
    Finset.prod_singleton] at hprod_dvd
  have hprod_le : p1 * (p2 * p3) ≤ b := Nat.le_of_dvd (by omega) hprod_dvd
  have hge385 := prod3_ge p1 p2 p3 h1 h2 h3 h12 h13 h23
  omega

end OMA.P_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.P_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.solve
