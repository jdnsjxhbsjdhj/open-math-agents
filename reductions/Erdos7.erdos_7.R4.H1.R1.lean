import OMAReductions.R_Erdos7_erdos_7_R4

/-! Reduce the covering problem to forbidden patterns on sets of distinct primes. -/

namespace OMA.R_Erdos7_erdos_7_R4_H1_R1

/-- A finite forbidden-pattern problem. Each vertex p has p-2 colors.
Each edge of size at least two gets two forbidden words. -/
def H1 : Prop :=
  ∃ (P : Finset ℕ) (w : Bool → Finset ℕ → ℕ → ℤ),
    (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) ∧
    ∀ x : ℕ → ℤ, (∀ p ∈ P, 2 ≤ x p ∧ x p < p) →
      ∃ E : Finset ℕ, E ⊆ P ∧ 2 ≤ E.card ∧ ∃ i : Bool, ∀ p ∈ E, x p = w i E p

/-- All integers realizing a word on prime coordinates lie in one product class. -/
def H2 : Prop :=
  ∀ (E : Finset ℕ) (v : ℕ → ℤ), {r : ℤ |
    (∀ p ∈ E, Nat.Prime p) →
    ∀ z : ℤ, (∀ p ∈ E, z % (p : ℤ) = v p) → ((∏ p ∈ E, p : ℕ) : ℤ) ∣ z - r}.Nonempty

theorem word_class : H2 := by
  intro E v
  by_cases h : ∃ r : ℤ, ∀ p ∈ E, r % (p : ℤ) = v p
  · obtain ⟨r, hr⟩ := h
    refine ⟨r, fun hp z hz => Int.natCast_dvd.mpr ?_⟩
    apply Finset.prod_primes_dvd _ (fun p hmem => (hp p hmem).prime)
    intro p hmem
    exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp ((hr p hmem).trans (hz p hmem).symm))
  · exact ⟨0, fun _ z hz => (h ⟨z, hz⟩).elim⟩

theorem main : H1 → H2 → OMA.R_Erdos7_erdos_7_R4.H1 := by
  classical
  rintro ⟨P, w, hp, hw⟩ liftWord
  let r := fun E v => Classical.choose (liftWord E v)
  have hr (E : Finset ℕ) (v : ℕ → ℤ) : (∀ p ∈ E, Nat.Prime p) →
      ∀ z : ℤ, (∀ p ∈ E, z % (p : ℤ) = v p) → ((∏ p ∈ E, p : ℕ) : ℤ) ∣ z - r E v :=
    Classical.choose_spec (liftWord E v)
  let S := (P.powerset.filter fun E => E.Nonempty).image (fun E => ∏ p ∈ E, p)
  let a : Bool → ℕ → ℤ := fun i d =>
    if d.Prime then (if i then 1 else 0) else r d.primeFactors (w i d.primeFactors)
  refine ⟨S, a false, a true, ?_, ?_⟩
  · intro d hd
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hs, q, hq⟩ := Finset.mem_filter.mp hE
    have sub := Finset.mem_powerset.mp hs
    have primes := fun p h => (hp p (sub h)).1
    have pos : 0 < ∏ p ∈ E, p := Finset.prod_pos fun p h => (primes p h).pos
    have bound (p : ℕ) (h : p.Prime) (hdv : p ∣ ∏ t ∈ E, t) : 5 ≤ p := by
      have hm := (Nat.mem_primeFactors.mpr ⟨h, hdv, pos.ne'⟩)
      rw [Nat.primeFactors_prod primes] at hm
      exact (hp p (sub hm)).2
    refine ⟨lt_of_lt_of_le (primes q hq).one_lt
      (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem (fun p => p) hq)), ?_, ?_⟩
    · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h
      exact (by decide : ¬ 5 ≤ 2) (bound 2 Nat.prime_two h)
    · intro h
      exact (by decide : ¬ 5 ≤ 3) (bound 3 Nat.prime_three h)
  · intro z
    by_cases h : ∃ p ∈ P, z % (p : ℤ) < 2
    · obtain ⟨p, hm, hl⟩ := h
      obtain ⟨pr, ge⟩ := hp p hm
      have mem : p ∈ S := by
        refine Finset.mem_image.mpr ⟨{p}, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hm), by simp⟩, by simp⟩
      refine ⟨p, mem, ?_⟩
      simp only [a, if_pos pr, Bool.false_eq_true, ↓reduceIte]
      have hn := Int.emod_nonneg z (by omega : (p : ℤ) ≠ 0)
      have one := Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by decide) (show (1 : ℤ) < p by omega)
      rcases (show z % (p : ℤ) = 0 ∨ z % (p : ℤ) = 1 by omega) with hz | hz
      · exact Or.inl (Int.modEq_iff_dvd.mp (by show (0 : ℤ) % p = z % p; simp [hz]))
      · exact Or.inr (Int.modEq_iff_dvd.mp (one.trans hz.symm))
    · obtain ⟨E, sub, size, i, hi⟩ := hw (fun p => z % (p : ℤ)) (fun p hm =>
        ⟨le_of_not_gt fun hl => h ⟨p, hm, hl⟩, Int.emod_lt_of_pos _ (by
          have := (hp p hm).2
          omega)⟩)
      have primes := fun p hmem => (hp p (sub hmem)).1
      have dec := Nat.primeFactors_prod primes
      have composite : ¬ Nat.Prime (∏ p ∈ E, p) := by
        intro pr
        rw [← dec, pr.primeFactors, Finset.card_singleton] at size
        omega
      refine ⟨∏ p ∈ E, p, Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr sub, Finset.card_pos.mp (by omega)⟩, rfl⟩, ?_⟩
      have hit : ((∏ p ∈ E, p : ℕ) : ℤ) ∣ z - a i (∏ p ∈ E, p) := by
        simpa only [a, if_neg composite, dec] using hr E (w i E) primes z hi
      cases i
      · exact Or.inl hit
      · exact Or.inr hit

end OMA.R_Erdos7_erdos_7_R4_H1_R1
