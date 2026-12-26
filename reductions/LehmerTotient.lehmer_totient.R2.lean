import FormalConjectures.Wikipedia.LehmerTotient

/-!
# Odd Squarefree Prime-Product Reduction for Lehmer's Totient Problem (`R2`)

Unconditionally proves that for any finite set `S : Finset ℕ` of at least `2` distinct primes,
its product `n = ∏ p ∈ S, p` satisfies `1 < n`, `¬ Prime n`, `Squarefree n`, and
`n.primeFactors = S`. Reduces `LehmerTotient.lehmer_totient` to:
- `H1`: squarefree totient divisibility (`Squarefree n → (∏ p ∈ n.primeFactors, (p - 1)) ∣ n - 1 →
  Nat.totient n ∣ n - 1`),
- `H2`: existence of a finite set `S` of at least `2` distinct odd primes satisfying
  `(∏ p ∈ S, (p - 1)) ∣ (∏ p ∈ S, p) - 1`.
-/

namespace OMA.R_LehmerTotient_lehmer_totient_R2

private lemma prod_primes_squarefree_and_factors (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    obtain ⟨hsq, hpf⟩ := ih hsP
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP : p.Prime := hsP p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP hpP).mpr hne
    have hsq' : Squarefree (a * ∏ p ∈ s, p) :=
      (Nat.squarefree_mul hcop).mpr ⟨haP.squarefree, hsq⟩
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact (hsP p hp).ne_zero
    have hpf' : (a * ∏ p ∈ s, p).primeFactors = insert a s := by
      rw [Nat.primeFactors_mul haP.ne_zero hprod_ne, haP.primeFactors, hpf]
      ext x
      simp
    rw [Finset.prod_insert ha]
    exact ⟨hsq', hpf'⟩

private lemma prod_primes_gt_one_and_not_prime (S : Finset ℕ) (hcard : 2 ≤ S.card)
    (hS : ∀ p ∈ S, p.Prime) :
    1 < (∏ p ∈ S, p) ∧ ¬ Prime (∏ p ∈ S, p) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have haP : a.Prime := hS a ha
  have hbP : b.Prime := hS b hb
  have hsub : ({a, b} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdvd : (∏ p ∈ ({a, b} : Finset ℕ), p) ∣ (∏ p ∈ S, p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hab_prod : ∏ p ∈ ({a, b} : Finset ℕ), p = a * b := Finset.prod_pair hab
  rw [hab_prod] at hdvd
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS p hp).pos
  have hle : a * b ≤ ∏ p ∈ S, p := Nat.le_of_dvd hpos hdvd
  have hgt1 : 1 < ∏ p ∈ S, p := by
    have : 4 ≤ a * b := Nat.mul_le_mul haP.two_le hbP.two_le
    omega
  refine ⟨hgt1, ?_⟩
  intro hprime
  have hnp : (∏ p ∈ S, p).Prime := Nat.prime_iff.mpr hprime
  have hadvd : a ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ ha
  have hbdvd : b ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hb
  have haeq : a = ∏ p ∈ S, p := (hnp.eq_one_or_self_of_dvd a hadvd).resolve_left haP.ne_one
  have hbeq : b = ∏ p ∈ S, p := (hnp.eq_one_or_self_of_dvd b hbdvd).resolve_left hbP.ne_one
  exact hab (haeq.trans hbeq.symm)

/-- Squarefree totient divisibility criterion. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → (∏ p ∈ n.primeFactors, (p - 1)) ∣ n - 1 →
    Nat.totient n ∣ n - 1

/-- Existence of a finite set of at least two distinct odd primes satisfying the Lehmer product divisibility. -/
def H2 : Prop :=
  ∃ S : Finset ℕ, 2 ≤ S.card ∧ (∀ p ∈ S, p.Prime ∧ Odd p) ∧
    (∏ p ∈ S, (p - 1)) ∣ (∏ p ∈ S, p) - 1

theorem main : H1 → H2 → type_of% @LehmerTotient.lehmer_totient := by
  intro h1 h2
  rcases h2 with ⟨S, hcard, hS, hdvd⟩
  have hP : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  obtain ⟨hsq, hpf⟩ := prod_primes_squarefree_and_factors S hP
  obtain ⟨hgt1, hnotp⟩ := prod_primes_gt_one_and_not_prime S hcard hP
  refine ⟨∏ p ∈ S, p, hgt1, hnotp, ?_⟩
  apply h1 (∏ p ∈ S, p) hgt1 hsq
  rw [hpf]
  exact hdvd

end OMA.R_LehmerTotient_lehmer_totient_R2
