import OMAReductions.R_Erdos366_erdos_366_R2

namespace OMA.R_Erdos366_erdos_366_R2_H1_R1

/-- Search a family of Mordell equations in x and a. The upper exponents
3, 4 and 5 represent the three residue classes modulo 3, with the odd
part of the exponent recorded by the squarefree product a*c. -/
def H1 : Prop :=
  ∃ e x a b c : ℕ, Squarefree e ∧ Squarefree (a * c) ∧ x ≠ 0 ∧
    e ^ 3 * x ^ 2 + 1 = a ^ 3 * b ^ 4 * c ^ 5

/-- Multiplying a root by a square and a marked factor can introduce
simple primes only among the marked primes. -/
def H2 : Prop :=
  ∀ x b c p : ℕ, x * b ^ 2 * c ≠ 0 → p.Prime →
    (x * b ^ 2 * c).factorization p = 1 → p ∣ c ∨ p ∣ x

theorem simple_primes : H2 := by
  intro x b c p ht hp h
  have hpt := (hp.dvd_iff_one_le_factorization ht).mpr (by omega)
  rcases hp.dvd_mul.mp hpt with hxb | hc
  · rcases hp.dvd_mul.mp hxb with hx | hb
    · exact Or.inr hx
    · have hpb := hp.dvd_of_dvd_pow hb
      have hd : p ^ 2 ∣ x * b ^ 2 * c :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpb 2) x) c
      have := (hp.pow_dvd_iff_le_factorization ht).mp hd
      omega
  · exact Or.inl hc

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_R2.H1 := by
  rintro ⟨e, x, a, b, c, he, hac, hx, eq⟩ filter
  have he0 := he.ne_zero
  have hn : 0 < e ^ 3 * x ^ 2 := by positivity
  have habc : a ^ 3 * b ^ 4 * c ^ 5 ≠ 0 := by omega
  have hb : b ≠ 0 := by intro h; simp [h] at habc
  have hc : c ≠ 0 := by intro h; simp [h] at habc
  have ht : x * b ^ 2 * c ≠ 0 := by positivity
  have cop : (e ^ 3 * x ^ 2).Coprime (e ^ 3 * x ^ 2 + 1) := by
    rw [Nat.add_comm _ 1, Nat.coprime_add_self_right]
    exact Nat.coprime_one_right _
  have co : e.Coprime (a * c) := by
    apply Nat.Coprime.of_dvd (show e ∣ e ^ 3 * x ^ 2 from
      dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _) _ cop
    rw [eq]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _)
      (dvd_pow_self _ (by decide : 5 ≠ 0))
  have sf := Nat.squarefree_mul_iff.mpr ⟨co, he, hac⟩
  refine ⟨_, _, _, hn, sf.ne_zero, ht, sf, ?_, ?_⟩
  · calc
      _ = 1 + 4 * (e ^ 3 * x ^ 2) * (e ^ 3 * x ^ 2 + 1) := by ring
      _ = _ := by rw [eq]; ring
  · intro p hp h
    rcases filter x b c p ht hp h with hpc | hpx
    · exact Or.inl (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpc a) e)
    · exact Or.inr (dvd_mul_of_dvd_right (dvd_pow hpx (by decide : 2 ≠ 0)) _)

end OMA.R_Erdos366_erdos_366_R2_H1_R1
