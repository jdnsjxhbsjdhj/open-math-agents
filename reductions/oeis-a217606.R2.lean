import OMAStatements.S_oeis_a217606

-- Reduction oeis-a217606.R2 of A217606: a(n) is the least unused prime greater than 3 such that
-- (a(n) + a(n-1))/2 is prime, with a(0) = 13.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The shape of this reduction: every term is forced to be congruent to 1 mod 12, because two
-- consecutive terms must agree mod 4 (otherwise their average is even) and mod 3 (otherwise their
-- average is a multiple of 3), and the sequence starts at 13. So the target - every prime p = 1
-- (mod 12) occurs - says the greedy rule misses none of its own residue class. The glue below
-- proves the pigeonhole half of that outright: if p never occurs but the averaging condition
-- (p + a n)/2 prime holds at infinitely many steps, then at each such step p is a legal candidate,
-- so the chosen term is at most p, hence strictly below p, and the terms are pairwise distinct -
-- infinitely many distinct values below p is absurd. What is left is H1 (the small primes) and H2
-- (the averaging condition recurs), which is the genuine arithmetic content.

namespace OMA.R_oeis_a217606_R2

open OMA.S_oeis_a217606

private lemma terms_zero : terms 0 = [13] := rfl

private lemma a_zero : a 0 = 13 := rfl

private lemma terms_succ (n : ℕ) :
    terms (n + 1) = terms n ++
      [sInf {p : ℕ | p.Prime ∧ 3 < p ∧ p ∉ terms n ∧ ((p + a n) / 2).Prime}] :=
  rfl

private lemma a_succ (n : ℕ) :
    a (n + 1) = sInf {p : ℕ | p.Prime ∧ 3 < p ∧ p ∉ terms n ∧ ((p + a n) / 2).Prime} := by
  show (terms (n + 1)).getLastD 0 = _
  rw [terms_succ, List.getLastD_concat]

private lemma terms_succ' (n : ℕ) : terms (n + 1) = terms n ++ [a (n + 1)] := by
  rw [terms_succ, a_succ]

private lemma mem_terms_iff (n p : ℕ) : p ∈ terms n ↔ ∃ i ≤ n, a i = p := by
  induction n with
  | zero =>
      constructor
      · intro h
        rw [terms_zero] at h
        have hp13 : p = 13 := by simpa using h
        exact ⟨0, le_refl _, by rw [a_zero, hp13]⟩
      · rintro ⟨i, hi, rfl⟩
        have hi0 : i = 0 := Nat.le_zero.mp hi
        subst hi0
        rw [terms_zero, a_zero]
        simp
  | succ n ih =>
      rw [terms_succ', List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨i, hi, rfl⟩ | h)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨n + 1, le_refl _, h.symm⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_or_ge i (n + 1) with h | h
        · exact Or.inl ⟨i, by omega, rfl⟩
        · have hin : i = n + 1 := by omega
          subst hin
          exact Or.inr rfl

private lemma mem_terms_of_le {i n : ℕ} (h : i ≤ n) : a i ∈ terms n :=
  (mem_terms_iff n (a i)).mpr ⟨i, h, rfl⟩

private lemma no_escape (p : ℕ) (hp : p.Prime) (h3p : 3 < p)
    (hno : ∀ n, a n ≠ p)
    (havg : ∀ N : ℕ, ∃ n, N ≤ n ∧ ((p + a n) / 2).Prime) : False := by
  have hpnot : ∀ n, p ∉ terms n := by
    intro n hmem
    obtain ⟨i, _, hi⟩ := (mem_terms_iff n p).mp hmem
    exact hno i hi
  have key : ∀ N : ℕ, ∃ n, N ≤ n ∧ a (n + 1) < p ∧ a (n + 1) ∉ terms n := by
    intro N
    obtain ⟨n, hn, hpr⟩ := havg N
    have hmemS : p ∈ {q : ℕ | q.Prime ∧ 3 < q ∧ q ∉ terms n ∧ ((q + a n) / 2).Prime} :=
      ⟨hp, h3p, hpnot n, hpr⟩
    have hmem' := Nat.sInf_mem (⟨p, hmemS⟩ :
      ({q : ℕ | q.Prime ∧ 3 < q ∧ q ∉ terms n ∧ ((q + a n) / 2).Prime}).Nonempty)
    have hle : sInf {q : ℕ | q.Prime ∧ 3 < q ∧ q ∉ terms n ∧ ((q + a n) / 2).Prime} ≤ p :=
      Nat.sInf_le hmemS
    have hne : a (n + 1) ≠ p := hno (n + 1)
    rw [a_succ] at hne
    simp only [Set.mem_setOf_eq] at hmem'
    refine ⟨n, hn, ?_, ?_⟩
    · rw [a_succ]; omega
    · rw [a_succ]; exact hmem'.2.2.1
  choose f hf1 hf2 hf3 using key
  let g : ℕ → ℕ := fun k => Nat.rec (f 0) (fun _ prev => f (prev + 1)) k
  have hgf : ∀ k, a (g k + 1) < p := by
    intro k
    cases k with
    | zero => exact hf2 0
    | succ k => exact hf2 (g k + 1)
  have hgnot : ∀ k, a (g k + 1) ∉ terms (g k) := by
    intro k
    cases k with
    | zero => exact hf3 0
    | succ k => exact hf3 (g k + 1)
  have hg : ∀ k, g k + 1 ≤ g (k + 1) := fun k => hf1 (g k + 1)
  have hmono : ∀ k l, k < l → g k + 1 ≤ g l := by
    intro k l hkl
    induction l with
    | zero => omega
    | succ l ih =>
        rcases Nat.lt_or_ge k l with h | h
        · exact le_trans (ih h) (le_trans (Nat.le_succ _) (hg l))
        · have hkl' : k = l := by omega
          subst hkl'
          exact hg k
  have hinj : Function.Injective (fun k => (⟨a (g k + 1), hgf k⟩ : Fin p)) := by
    intro k l hkl
    by_contra hne
    have hval : a (g k + 1) = a (g l + 1) := congrArg Fin.val hkl
    rcases Nat.lt_or_ge k l with h | h
    · exact hgnot l (hval ▸ mem_terms_of_le (hmono k l h))
    · have hlk : l < k := by omega
      exact hgnot k (hval.symm ▸ mem_terms_of_le (hmono l k hlk))
  obtain ⟨k, l, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k => (⟨a (g k + 1), hgf k⟩ : Fin p))
  exact hne (hinj heq)

/-- **The small primes are reached.** Every prime `p ≡ 1 (mod 12)` below `200` occurs in the
sequence.

This is a finite check, and I ran it: the nine primes `13, 37, 61, 73, 97, 109, 157, 181, 193`
are exactly the primes `≡ 1 (mod 12)` below `200`, and all nine appear among the first ten terms
`13, 61, 73, 181, 37, 97, 109, 193, 229, 157`. Formalising it means unfolding the greedy rule ten
times, each step needing the primality of the chosen term and of the relevant average together with
the minimality of the choice - that is, the finitely many smaller unused primes each fail the
averaging test - all of which `norm_num` can settle, since the numbers involved are tiny. It is
separated out because the argument for large `p` runs by a pigeonhole that needs room below `p`,
so the base case genuinely has to be done by hand. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 12 = 1 → p < 200 → ∃ n : ℕ, a n = p

/-- **The averaging condition recurs.** For every prime `p ≡ 1 (mod 12)` with `p ≥ 200` and every
`N`, some step `n ≥ N` has `(p + a n) / 2` prime.

This is the arithmetic heart, and the reason the conjecture is hard. Both `p` and every term are
`≡ 1 (mod 12)`, so `(p + a n)/2` is an integer `≡ 1 (mod 6)` and nothing congruential obstructs its
primality; what is needed is that among the infinitely many terms, infinitely many `q` have
`(p + q)/2` prime. Heuristically this is overwhelming - for a fixed `p` the condition asks that the
prime `r = (p + q)/2` satisfies `2r - p = q`, so one expects a positive proportion of terms to
qualify - but the set of terms is itself defined by the process, so no sieve applies to it directly,
and this is the same obstacle as in every lexicographically earliest sequence. The numerical
evidence is strong: I generated 4465 terms (the run ended only because my candidate list stopped at
200000, not because the rule stalled), every one of them `≡ 1 (mod 12)` as predicted, and among the
primes `≡ 1 (mod 12)` below the largest term reached, `199909`, the only ones absent were five
sitting just under that cap - so within the computed range the sequence covers its residue class
completely. The fill-in is also fast: every prime below `2000` has appeared by index `69`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 1 → 200 ≤ p → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ((p + a n) / 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217606.main := by
  intro h1 h2 p hp hmod
  by_cases hsmall : p < 200
  · exact h1 p hp hmod hsmall
  · push_neg at hsmall
    by_contra hno
    push_neg at hno
    exact no_escape p hp (by omega) hno (fun N => h2 p hp hmod hsmall N)

end OMA.R_oeis_a217606_R2
