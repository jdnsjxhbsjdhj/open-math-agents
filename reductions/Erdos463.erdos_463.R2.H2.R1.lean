import OMAReductions.R_Erdos463_erdos_463_R2

/-!
For each prime p not dividing n, the next multiple of p is strictly
between n and n+p. Count the p for which its cofactor is prime and
at least p. The least factor recovers p, so the products are distinct.
This sufficient counting conjecture restricts the search to semiprimes.
-/

namespace OMA.R_Erdos463_erdos_463_R2_H2_R1

/-- The number of prime indices with prime successor quotient tends to infinity. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset ℕ, K < S.card ∧
    ∀ p ∈ S, p.Prime ∧ ¬ p ∣ n ∧ p ≤ n / p + 1 ∧ (n / p + 1).Prime

/-- The smaller prime in a semiprime can be recovered from the product. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → (p * q).minFac = p

theorem main : H1 → H2 → OMA.R_Erdos463_erdos_463_R2.H2 := by
  intro count recover M
  obtain ⟨N, hN⟩ := count M
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨S, hcard, hS⟩ := hN n hn
  let f : ℕ → ℕ := fun p => p * (n / p + 1)
  have hf (p : ℕ) (hp : p ∈ S) :
      (f p).Composite ∧ (f p).minFac = p ∧ n < f p ∧ f p < n + p := by
    obtain ⟨a, b, c, d⟩ := hS p hp
    have he : f p = p * (n / p) + p := by simp [f, Nat.mul_add]
    have hr := Nat.mod_lt n a.pos
    have hz : n % p ≠ 0 := fun h => b (Nat.dvd_of_mod_eq_zero h)
    have hd := Nat.mod_add_div n p
    have ha := a.two_le
    exact ⟨⟨by omega, Nat.not_prime_mul a.ne_one d.ne_one⟩,
      recover _ _ a d c, by omega, by omega⟩
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro p hp q hq e
    exact (hf p hp).2.1.symm.trans ((congrArg Nat.minFac e).trans (hf q hq).2.1)
  by_contra h
  have sub : S.image f ⊆ Finset.Ioc n (n + M) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hc, he, hl, hu⟩ := hf p hp
    refine Finset.mem_Ioc.mpr ⟨hl, le_of_not_gt fun hg => ?_⟩
    exact h ⟨f p, hc, hg, he.symm ▸ hu⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj, Nat.card_Ioc] at bound
  omega

end OMA.R_Erdos463_erdos_463_R2_H2_R1
