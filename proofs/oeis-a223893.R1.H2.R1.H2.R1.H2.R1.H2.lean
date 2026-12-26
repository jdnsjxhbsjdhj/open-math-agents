import OMAReductions.R_oeis_a223893_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a223893.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a223893.R1.H2.R1.H2.R1.H2.R1
-- Credit: @sturdy4days
-- H2 := ∀ n : ℕ, 553 < n → n % 2 = 1 → ¬ n.Prime → ¬ (n - 2).Prime →     (∀ a : ℕ, a % 2 = 1 → 550 + a < n → a.Prime → (a + 2).Prime →       ∃ r : ℕ, r.Prime ∧ (n = 2 * a + r ∨ n = 2 * (a + 2) + r)) →     ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ r ∈ s, r.Prime) ∧ ∑ r ∈ s, r = n

/-
https://oeis.org/A223893, odd collision step of @ckpxgfnksd-max's
reduction https://github.com/lefttosolve2/open-math-agents/pull/350500.
The example 567 = 3 + 7 + 557 there suggests splitting the doubled 5.
The same move works for the doubled 7. In either case the third prime
is larger than both replacement primes. Only the twin pair (5,7)
is needed, and the strict cutoff leaves just 555 to check separately.

See also @para1lel's board note 1039382 at
https://lefttosolve.com/p/oeis-a223893.R1.H2 for a broader informal
argument about odd inputs and Lean constructions of prime sets.
This proof uses the collision hypothesis of H2 alone for the tail.
-/

private lemma smallPair (q r : ℕ) (hq : q = 7 ∨ q = 11)
    (hr : r.Prime) (large : 11 < r) :
    ∃ s : Finset ℕ, s.card = 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 3 + q + r := by
  have hq' : q.Prime := by rcases hq with rfl | rfl <;> norm_num
  have a : 3 ≠ q := by omega
  have b : 3 ≠ r := by omega
  have c : q ≠ r := by omega
  refine ⟨{3, q, r}, ?_, ?_, ?_⟩
  · simp [a, b, c]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num
    · exact hq'
    · exact hr
  · simp [a, b, c, Nat.add_assoc]

theorem OMA.solution : OMA.R_oeis_a223893_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn odd _ _ collisions
  have repr : ∃ q r : ℕ, (q = 7 ∨ q = 11) ∧ r.Prime ∧ 11 < r ∧ 3 + q + r = n := by
    by_cases h : 555 < n
    · obtain ⟨r, hr, e | e⟩ := collisions 5 (by decide) h (by norm_num) (by norm_num)
      · exact ⟨7, r, Or.inl rfl, hr, by omega, by omega⟩
      · exact ⟨11, r, Or.inr rfl, hr, by omega, by omega⟩
    · exact ⟨11, 541, Or.inr rfl, by norm_num, by decide, by omega⟩
  obtain ⟨q, r, hq, hr, hl, e⟩ := repr
  obtain ⟨s, hs, hp, hsum⟩ := smallPair q r hq hr hl
  exact ⟨s, hs.le, hp, hsum.trans e⟩
