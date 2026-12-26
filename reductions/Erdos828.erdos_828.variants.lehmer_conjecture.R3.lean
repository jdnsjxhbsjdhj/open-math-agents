import FormalConjectures.ErdosProblems.«828»

/-! The semiprime reduction of Lehmer's totient conjecture. -/

-- Credit: @bigdegenenergy
namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R3

/-- Products of two primes, including prime squares, cannot be counterexamples. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → ¬ Nat.totient (p * q) ∣ p * q - 1

/-- The remaining composite numbers are the open case of this reduction. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q) → ¬ Nat.totient n ∣ n - 1

lemma pred_dvd_other_pred {p q : ℕ} (hp : p.Prime)
    (hd : p - 1 ∣ p * q - 1) : p - 1 ∣ q - 1 := by
  have hm : (p - 1) * q + q = p * q := by
    calc
      (p - 1) * q + q = (p - 1) * q + 1 * q := by rw [Nat.one_mul]
      _ = p * q := by rw [← Nat.add_mul, Nat.sub_add_cancel hp.one_le]
  have he : p * q - 1 - (p - 1) * q = q - 1 := by omega
  rw [← he]
  exact Nat.dvd_sub hd ⟨q, rfl⟩

/-- The semiprime case is unconditional. -/
theorem semiprime_case : H1 := by
  intro p q hp hq hd
  have hpd : p ∣ p * q := ⟨q, rfl⟩
  have hqd : q ∣ p * q := ⟨p, Nat.mul_comm p q⟩
  have hp' := (Nat.totient_dvd_of_dvd hpd).trans hd
  have hq' := (Nat.totient_dvd_of_dvd hqd).trans hd
  rw [Nat.totient_prime hp] at hp'
  rw [Nat.totient_prime hq, Nat.mul_comm p q] at hq'
  have he := Nat.dvd_antisymm (pred_dvd_other_pred hp hp') (pred_dvd_other_pred hq hq')
  have hpq : p = q := by
    have := hp.two_le
    have := hq.two_le
    omega
  subst q
  rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_refl p)] at hd
  have hc : p ∣ p * p - 1 := (show p ∣ p * Nat.totient p from ⟨_, rfl⟩).trans hd
  have hpos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have h1 : p ∣ 1 := by
    have hs := Nat.dvd_sub hpd hc
    rwa [show p * p - (p * p - 1) = 1 by omega] at hs
  exact hp.not_dvd_one h1

theorem main : H1 → H2 → type_of% @Erdos828.erdos_828.variants.lehmer_conjecture := by
  intro h1 h2 n hn
  constructor
  · intro hd
    by_contra hp
    by_cases hs : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q
    · obtain ⟨p, q, hp', hq', rfl⟩ := hs
      exact h1 p q hp' hq' hd
    · exact h2 n hn (fun hp' => hp hp'.prime) hs hd
  · intro hp
    rw [Nat.totient_prime hp.nat_prime]

end OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R3
