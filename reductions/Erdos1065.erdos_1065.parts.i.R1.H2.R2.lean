import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R1

namespace OMA.R_Erdos1065_erdos_1065_parts_i_R1_H2_R2

-- Lower-bound sieve, allowing semiprimes.
def H1 : Prop :=
  let oddPart (p : ℕ) : ℕ :=
    (p - 1) / 2 ^ (p - 1).factorization 2
  -- Sieve at z on the interval (z³/2, z³]. Keep multiplicities for the parity test.
  let sifted (z : ℕ) : Finset ℕ :=
    (Finset.Ioc (z ^ 3 / 2) (z ^ 3)).filter fun p =>
      p.Prime ∧ 0 < oddPart p ∧ oddPart p ≤ z ^ 3 ∧
        ∀ q ∈ (oddPart p).primeFactorsList, z < q
  ∀ B : ℕ, ∃ z : ℕ, B ≤ z ∧ (sifted z).Nonempty

-- One-sided cancellation for the Liouville sum on the sifted sequence.
def H2 : Prop :=
  let oddPart (p : ℕ) : ℕ :=
    (p - 1) / 2 ^ (p - 1).factorization 2
  -- Sieve at z on the interval (z³/2, z³]. Keep multiplicities for the parity test.
  let sifted (z : ℕ) : Finset ℕ :=
    (Finset.Ioc (z ^ 3 / 2) (z ^ 3)).filter fun p =>
      p.Prime ∧ 0 < oddPart p ∧ oddPart p ≤ z ^ 3 ∧
        ∀ q ∈ (oddPart p).primeFactorsList, z < q
  ∃ Z : ℕ, ∀ z : ℕ, Z ≤ z →
    2 * (∑ p ∈ sifted z, (-1 : ℤ) ^ (oddPart p).primeFactorsList.length) ≤
      ((sifted z).card : ℤ)

-- Elementary cutoff lemma, independent of the distribution of primes.
def H3 : Prop :=
  ∀ n z : ℕ, 0 < n → n ≤ z ^ 3 → (∀ q ∈ n.primeFactorsList, z < q) →
    n.primeFactorsList.length ≤ 2

theorem cutoff : H3 := by
  intro n z hn hle hrough
  have hprod := Nat.prod_primeFactorsList hn.ne'
  generalize n.primeFactorsList = l at *
  have aux : ∀ s : List ℕ, (∀ q ∈ s, z < q) → (z + 1) ^ s.length ≤ s.prod := by
    intro s
    induction s with
    | nil => simp
    | cons a s ih =>
      intro hs
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hs a (by simp)) (ih fun q hq => hs q (by simp [hq]))
  by_contra! h
  have bad := calc
    z ^ 3 < (z + 1) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_succ_self z) (by decide)
    _ ≤ (z + 1) ^ l.length := Nat.pow_le_pow_right (by omega) h
    _ ≤ l.prod := aux l hrough
    _ = n := hprod
    _ ≤ z ^ 3 := hle
  exact (lt_irrefl _ bad)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1065_erdos_1065_parts_i_R1.H2 := by
  intro hs hp hc N
  let oddPart (p : ℕ) : ℕ :=
    (p - 1) / 2 ^ (p - 1).factorization 2
  -- Sieve at z on the interval (z³/2, z³]. Keep multiplicities for the parity test.
  let sifted (z : ℕ) : Finset ℕ :=
    (Finset.Ioc (z ^ 3 / 2) (z ^ 3)).filter fun p =>
      p.Prime ∧ 0 < oddPart p ∧ oddPart p ≤ z ^ 3 ∧
        ∀ q ∈ (oddPart p).primeFactorsList, z < q
  obtain ⟨Z, hZ⟩ := hp
  obtain ⟨z, hz, hne⟩ := hs (Z + 2 * N + 10)
  have hsum := hZ z (by omega)
  have hex : ∃ p ∈ sifted z, (oddPart p).primeFactorsList.length = 1 := by
    by_contra! h
    have heq : (∑ p ∈ sifted z, (-1 : ℤ) ^ (oddPart p).primeFactorsList.length) =
        ((sifted z).card : ℤ) := by
      calc
        _ = ∑ _p ∈ sifted z, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro p hm
          obtain ⟨_, _, hn, hu, hr⟩ := Finset.mem_filter.mp hm
          have hl := hc (oddPart p) z hn hu hr
          have hnot := h p hm
          have hd : (oddPart p).primeFactorsList.length = 0 ∨
              (oddPart p).primeFactorsList.length = 2 := by omega
          rcases hd with hd | hd <;> rw [hd] <;> norm_num
        _ = _ := by simp
    change 2 * (∑ p ∈ sifted z, (-1 : ℤ) ^ (oddPart p).primeFactorsList.length) ≤ ((sifted z).card : ℤ) at hsum
    rw [heq] at hsum
    have hpos : 0 < (sifted z).card := Finset.card_pos.mpr hne
    omega
  obtain ⟨p, hm, hl⟩ := hex
  obtain ⟨hi, hprime, hn, _, _⟩ := Finset.mem_filter.mp hm
  have hlo := (Finset.mem_Ioc.mp hi).1
  have hz3 : z ≤ z ^ 3 := Nat.le_self_pow (by decide) z
  refine ⟨p, by omega, by omega, hprime, Or.inr ?_⟩
  change (oddPart p).Prime
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hl
  have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList (n := oddPart p) (by simp [hq])
  have he := Nat.prod_primeFactorsList hn.ne'
  simp [hq] at he
  exact he ▸ hqp

end OMA.R_Erdos1065_erdos_1065_parts_i_R1_H2_R2
