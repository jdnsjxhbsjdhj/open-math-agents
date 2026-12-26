import OMAReductions.R_Erdos699_erdos_699_R2

namespace OMA.R_Erdos699_erdos_699_R2_H3_R1

private theorem borrow {n k p a : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (h : n % p ^ a < k % p ^ a) : p ∣ n.choose k := by
  have ha : 1 ≤ a := by
    by_contra! he
    rw [show a = 0 by omega, pow_zero, Nat.mod_one, Nat.mod_one] at h
    exact Nat.lt_irrefl _ h
  apply emultiplicity_ne_zero.mp
  rw [Nat.Prime.emultiplicity_choose hp hk
    (show Nat.log p n < Nat.log p n + a + 1 by omega)]
  apply Nat.cast_ne_zero.mpr
  apply Finset.card_ne_zero.mpr
  refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha, by omega⟩, ?_⟩⟩
  by_contra! he
  have e := Nat.add_mod k (n - k) (p ^ a)
  rw [Nat.add_sub_of_le hk, Nat.mod_eq_of_lt he] at e
  exact (Nat.not_lt_of_ge (e.symm ▸ Nat.le_add_right _ _ : k % p ^ a ≤ n % p ^ a)) h

/-- Each prime contributes at most n to a binomial coefficient by Kummer.
Multiplying these bounds gives this smooth divisor estimate. -/
def H1 : Prop :=
  ∀ n i d : ℕ, 4 ≤ i → i ≤ n → d ∣ n.choose i →
    (∀ p : ℕ, p.Prime → p ∣ d → p < i) →
    d ≤ n ^ ((Finset.range i).filter Nat.Prime).card

/-- The residual digit problem. Only the range where the small primes can
cover the binomial ratio remains. Every power of a prime at least i that
hits the last i integers is now at most j. -/
def H2 : Prop :=
  ∀ n i j : ℕ, 4 ≤ i → i < j → j ≤ n / 2 →
    n.choose i ≤ n ^ ((Finset.range i).filter Nat.Prime).card * j.choose i →
    (∀ p a : ℕ, p.Prime → i ≤ p → n % p ^ a < i → p ^ a ≤ j) →
    ∃ p a b : ℕ, p.Prime ∧ i ≤ p ∧
      n % p ^ a < i % p ^ a ∧ n % p ^ b < j % p ^ b

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R2.H3 := by
  intro small digits n i j hi hij hj
  have hjn : j ≤ n := by omega
  have hin := hij.le.trans hjn
  by_contra bad
  have bound := small n i _ hi hin (Nat.gcd_dvd_left (n.choose i) (n.choose j))
    (fun p hp hd => lt_of_not_ge fun h => bad ⟨p, hp, h, hd⟩)
  have div : n.choose i ∣ Nat.gcd (n.choose i) (n.choose j) * j.choose i := by
    rw [← Nat.gcd_mul_right]
    apply Nat.dvd_gcd (dvd_mul_right _ _)
    rw [Nat.choose_mul hij.le]
    exact dvd_mul_right _ _
  have size := (Nat.le_of_dvd (Nat.mul_pos
    (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hin)) (Nat.choose_pos hij.le)) div).trans
      (Nat.mul_le_mul_right _ bound)
  have powers : ∀ p a : ℕ, p.Prime → i ≤ p → n % p ^ a < i → p ^ a ≤ j := by
    intro p a hp hip h
    by_contra! hlarge
    apply bad
    refine ⟨p, hp, hip, Nat.dvd_gcd (borrow (a := a) hp hin ?_) (borrow (a := a) hp hjn ?_)⟩
    · rwa [Nat.mod_eq_of_lt (hij.trans hlarge)]
    · rw [Nat.mod_eq_of_lt hlarge]
      exact h.trans hij
  obtain ⟨p, a, b, hp, hip, ha, hb⟩ := digits n i j hi hij hj size powers
  exact bad ⟨p, hp, hip, Nat.dvd_gcd (borrow hp hin ha) (borrow hp hjn hb)⟩

end OMA.R_Erdos699_erdos_699_R2_H3_R1
