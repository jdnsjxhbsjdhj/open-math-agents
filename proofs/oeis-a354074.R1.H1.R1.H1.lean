import OMAReductions.R_oeis_a354074_R1_H1_R1
import Mathlib

private lemma mem_good_filter {d p b : ℕ} (hd : 2 ≤ d) (hp : p.Prime)
    (hdvd : p ∣ d - 1) (hpow : (p - 1) * d + 1 = p ^ b) (hb : b ≠ 0) :
    p ∈ (d - 1).primeFactors.filter (fun q => ((q - 1) * d + 1).primeFactors = {q}) := by
  rw [Finset.mem_filter, Nat.mem_primeFactors]
  refine ⟨⟨hp, hdvd, by omega⟩, ?_⟩
  rw [hpow]
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hqd, _⟩
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)
  · rintro rfl
    exact ⟨hp, dvd_pow_self q hb, pow_ne_zero b hp.ne_zero⟩

private lemma hall_of_injective_primes {r k : ℕ} (d p b : Fin r → ℕ)
    (hd : ∀ i, 2 ≤ d i) (hprod : (∏ i, d i) = k.factorial)
    (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hdvd : ∀ i, p i ∣ d i - 1)
    (hpow : ∀ i, (p i - 1) * d i + 1 = (p i) ^ (b i)) (hb : ∀ i, b i ≠ 0) :
    ∃ (r' : ℕ) (d' : Fin r' → ℕ),
      (∀ i, 2 ≤ d' i) ∧ (∏ i, d' i) = k.factorial ∧
      ∀ s : Finset (Fin r'), s.card ≤ (s.biUnion fun i =>
        ((d' i - 1).primeFactors.filter fun q =>
          ((q - 1) * d' i + 1).primeFactors = {q})).card := by
  refine ⟨r, d, hd, hprod, fun s => ?_⟩
  calc
    s.card = (s.image p).card := (Finset.card_image_of_injective s hinj).symm
    _ ≤ _ := Finset.card_le_card fun q hq => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_biUnion.mpr ⟨i, hi, mem_good_filter (hd i) (hp i) (hdvd i) (hpow i) (hb i)⟩

theorem OMA.solution : OMA.R_oeis_a354074_R1_H1_R1.H1 := by
  intro k hk3 hk8
  interval_cases k
  · exact hall_of_injective_primes ![6] ![5] ![2]
      (by decide) (by decide) (by decide) (by intro i; fin_cases i; norm_num)
      (by decide) (by decide) (by decide)
  · exact hall_of_injective_primes ![3, 8] ![2, 7] ![2, 2]
      (by decide) (by decide) (by decide) (by intro i; fin_cases i <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact hall_of_injective_primes ![3, 40] ![2, 3] ![2, 4]
      (by decide) (by decide) (by decide) (by intro i; fin_cases i <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact hall_of_injective_primes ![3, 4, 60] ![2, 3, 59] ![2, 2, 2]
      (by decide) (by decide) (by decide) (by intro i; fin_cases i <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact hall_of_injective_primes ![3, 4, 14, 30] ![2, 3, 13, 29] ![2, 2, 2, 2]
      (by decide) (by decide) (by decide) (by intro i; fin_cases i <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact hall_of_injective_primes ![3, 4, 8, 14, 30] ![2, 3, 7, 13, 29] ![2, 2, 2, 2, 2]
      (by decide) (by decide) (by decide) (by intro i; fin_cases i <;> norm_num)
      (by decide) (by decide) (by decide)
