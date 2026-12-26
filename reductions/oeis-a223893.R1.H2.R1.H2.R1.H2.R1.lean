import OMAReductions.R_oeis_a223893_R1_H2_R1_H2_R1

/-!
OEIS A223893, partitions into at most three distinct primes.
Source: https://oeis.org/A223893

For even m, look for a pair of distinct odd primes summing to m
or to m - 2. For odd n, try the same alternative at m = n - a,
where a and a + 2 are twin primes. Adding a in the first case
or a + 2 in the second gives three distinct primes unless the new
summand occurs in the pair. Thus any odd counterexample would have
to allow such a repetition for *every* admissible twin pair.
No distribution assumption on twin primes is used.
-/

namespace OMA.R_oeis_a223893_R1_H2_R1_H2_R1_H2_R1

private theorem pair {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hs : p + q = n) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ r ∈ s, r.Prime) ∧ ∑ r ∈ s, r = n := by
  refine ⟨{p, q}, ?_, ?_, ?_⟩
  · have := Finset.card_insert_le p ({q} : Finset ℕ)
    simp only [Finset.card_singleton] at this
    omega
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  · simp [Finset.sum_insert, hpq.ne, hs]

private theorem triple {a p q n : ℕ} (ha : a.Prime) (hp : p.Prime) (hq : q.Prime)
    (hap : a ≠ p) (haq : a ≠ q) (hpq : p < q) (hs : a + (p + q) = n) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ r ∈ s, r.Prime) ∧ ∑ r ∈ s, r = n := by
  have ha' : a ∉ ({p, q} : Finset ℕ) := by simp [hap, haq]
  have hp' : p ∉ ({q} : Finset ℕ) := by simp [hpq.ne]
  refine ⟨{a, p, q}, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hp',
      Finset.card_singleton]
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  · rw [Finset.sum_insert ha', Finset.sum_insert hp', Finset.sum_singleton, hs]

private theorem collision {a p q n : ℕ}
    (h : ¬ ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ r ∈ s, r.Prime) ∧ ∑ r ∈ s, r = n)
    (ha : a.Prime) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hs : a + (p + q) = n) :
    ∃ r : ℕ, r.Prime ∧ n = 2 * a + r := by
  by_cases hap : a = p
  · exact ⟨q, hq, by omega⟩
  by_cases haq : a = q
  · exact ⟨p, hp, by omega⟩
  exact (h (triple ha hp hq hap haq hpq hs)).elim

def H1 : Prop :=
  ∀ m : ℕ, 550 < m → m % 2 = 0 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ (p + q = m ∨ p + q + 2 = m)

def H2 : Prop :=
  ∀ n : ℕ, 553 < n → n % 2 = 1 → ¬ n.Prime → ¬ (n - 2).Prime →
    (∀ a : ℕ, a % 2 = 1 → 550 + a < n → a.Prime → (a + 2).Prime →
      ∃ r : ℕ, r.Prime ∧ (n = 2 * a + r ∨ n = 2 * (a + 2) + r)) →
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ r ∈ s, r.Prime) ∧ ∑ r ∈ s, r = n

theorem main : H1 → H2 → OMA.R_oeis_a223893_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn _
  by_cases even : n % 2 = 0
  · obtain ⟨p, q, hp, hq, h2p, hpq, h | h⟩ := h1 n hn even
    · exact pair hp hq hpq h
    · exact triple Nat.prime_two hp hq h2p.ne (h2p.trans hpq).ne hpq (by omega)
  by_cases small : n ≤ 553
  · have hcases : n = 551 ∨ n = 553 := by omega
    rcases hcases with rfl | rfl
    · exact triple (a := 3) (p := 7) (q := 541) (by norm_num) (by norm_num)
        (by norm_num) (by decide) (by decide) (by decide) (by decide)
    · exact triple (a := 5) (p := 7) (q := 541) (by norm_num) (by norm_num)
        (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases prime : n.Prime
  · exact ⟨{n}, by simp, by simpa using prime, by simp⟩
  by_cases prev : (n - 2).Prime
  · exact pair Nat.prime_two prev (by omega) (by omega)
  by_contra h
  apply h
  refine h2 n (by omega) (by omega) prime prev ?_
  intro a haodd hbound ha ha2
  obtain ⟨p, q, hp, hq, _, hpq, hs | hs⟩ := h1 (n - a) (by omega) (by omega)
  · obtain ⟨r, hr, he⟩ := collision h ha hp hq hpq (by omega)
    exact ⟨r, hr, Or.inl he⟩
  · obtain ⟨r, hr, he⟩ := collision h ha2 hp hq hpq (by omega)
    exact ⟨r, hr, Or.inr he⟩

end OMA.R_oeis_a223893_R1_H2_R1_H2_R1_H2_R1
