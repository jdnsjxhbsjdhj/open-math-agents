import OMAReductions.R_oeis_a352976_R1

/-!
# A352976. A criterion using the order of three values and one adjacent pair

-- Credit: @AvPrince26

In the sequence of Scott R. Shannon (https://oeis.org/A352976) consider
occurrences of 2q, with q an odd prime. Suppose neither q nor 2q+2
has appeared. The next terms then begin with one of

* q, 2q+2
* 2q+2
* 2q+1.

The first two words give a rise to 2q+2. The last can occur only
after a drop to 2q. This is the unconditional lemma local_rule below.
The test on q alone suffices even if other multiples of q occurred.

For a fixed odd prime p restrict to p dividing q+1. The two remaining
estimates concern different statistics on this same sample. H1 counts
orderings and H2 counts adjacent values. The fraction 1/4 is a convenient
separator. No estimate for primes in progressions or for the size of
the running record is needed for the implication.

The use of 2q and 2q+2 builds on the checkpoint idea in PR 295778.
The parent reduction is by 7fff-zip.
-/

namespace OMA.R_oeis_a352976_R1_H2_R2
open OMA.S_oeis_a352976 Finset

/-- In arbitrarily long prefixes the excess of four times the number of
first arrivals among q, 2q, 2q+2 (with 2q first) over the sample size
is unbounded above. Indices in the sample are shifted by three. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ B : ℕ, ∃ N : ℕ,
    let S := (range N).filter fun n =>
      let q := a (n+3) / 2
      a (n+3) = 2*q ∧ q.Prime ∧ 2 < q ∧ p ∣ q+1
    S.card + B < 4 * (S.filter fun n =>
      a (n+3) / 2 ∉ terms n ∧ a (n+3) + 2 ∉ terms n).card

/-- Four times the count of adjacent pairs 2q, 2q+1 exceeds the sample
size by at most a constant depending on p. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∃ B : ℕ, ∀ N : ℕ,
    let S := (range N).filter fun n =>
      let q := a (n+3) / 2
      a (n+3) = 2*q ∧ q.Prime ∧ 2 < q ∧ p ∣ q+1
    4 * (S.filter fun n => a (n+4) = a (n+3) + 1).card ≤ S.card + B

open OMA.R_oeis_a352976_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L36-L38 (via LTS Wiki)
lemma selected (n : ℕ) :
    0 < a (n+3) ∧ a (n+3) ∉ terms n ∧ 1 < (a (n+3)).gcd ((max (a (n+2)) (a (n+1)))) :=
  ⟨(spec_aux n (two_le_max n)).1,(spec_aux n (two_le_max n)).2.1,(spec_aux n (two_le_max n)).2.2.1⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L40-L43 (via LTS Wiki)
lemma candidate {n p x : ℕ} (hp : p.Prime) (hx : 0 < x) (free : x ∉ terms n)
    (hc : p ∣ (max (a (n+2)) (a (n+1)))) (hd : p ∣ x) : a (n+3) ≤ x := by
  apply (spec_aux n (two_le_max n)).2.2.2 x hx free
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hd hc))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L45-L55 (via LTS Wiki)
lemma shared (n : ℕ) :
    ∃ p, p.Prime ∧ p ∣ (max (a (n+2)) (a (n+1))) ∧ p ∣ a (n+3) ∧ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i=p := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (selected n).2.2.ne'
  have hc := hd.trans (Nat.gcd_dvd_right _ _)
  have hv := hd.trans (Nat.gcd_dvd_left _ _)
  refine ⟨p,hp,hc,hv,?_⟩
  by_cases used : p ∈ terms n
  · obtain ⟨i,hi,hb,he⟩ := (mem_terms n p).mp used
    exact ⟨i,hi,by omega,he⟩
  · exact ⟨n+3,by omega,le_rfl,le_antisymm (candidate hp hp.pos used hc dvd_rfl)
       (Nat.le_of_dvd (selected n).1 hv)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L655-L665 (via LTS Wiki)
/-- Two greedy choices from the same reference are in strictly increasing order. -/
lemma rising_same {n : ℕ} (he : (max (a (n+2)) (a (n+1))) = (max (a (n+3)) (a (n+2)))) : a (n+3) < a (n+4) := by
  have h : a (n+4) ∉ terms n := by
    intro hx
    obtain ⟨i,hi,hb,hi'⟩ := (mem_terms _ _).mp hx
    exact a_ne i (n+4) hi (by omega) hi'
  have hg := (selected (n+1)).2.2
  change 1 < (a (n+4)).gcd ((max (a (n+3)) (a (n+2)))) at hg
  rw [← he] at hg
  exact lt_of_le_of_ne ((spec_aux n (two_le_max n)).2.2.2 _ (a_pos _ (by omega)) h hg)
    (a_ne (n+3) (n+4) (by omega) (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L667-L679 (via LTS Wiki)
/-- The max rule never makes two consecutive descents. This argument was
suggested in the A352976 project note by 7fff-zip. -/
lemma rebound (n : ℕ) : a (n+2) < a (n+1) → a (n+2) < a (n+3) := by
  induction n with
  | zero => simp [a_two,a_one]
  | succ n ih =>
    intro h
    change a (n+3) < a (n+2) at h
    have before : a (n+1) ≤ a (n+2) := by
      by_contra! ht
      exact h.not_gt (ih ht)
    apply rising_same
    rw [max_eq_left before,max_eq_right h.le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L681-L684 (via LTS Wiki)
lemma later_fresh {i n : ℕ} (hi : n+2 < i) : a i ∉ terms n := by
  intro hx
  obtain ⟨j,hj,hb,he⟩ := (mem_terms _ _).mp hx
  exact a_ne j i hj (by omega) he


/-- If q has not occurred yet, 2q must be generated by an even reference,
since a reference divisible by q would have offered q itself. -/
lemma via_two {n q : ℕ} (hq : q.Prime) (hit : a (n+3) = 2*q)
    (fresh : q ∉ terms n) : 2 ∣ max (a (n+2)) (a (n+1)) := by
  obtain ⟨r, hr, hpar, hout, _⟩ := shared n
  rw [hit] at hout
  rcases hr.dvd_mul.mp hout with h | h
  · rwa [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h] at hpar
  · have eq := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
    subst r
    have := candidate hq hq.pos fresh hpar (dvd_refl q)
    have := hq.pos
    omega

/-- For later choices controlled by 2q, all smaller evens have already
been used. Below 2q+2 only q itself can still qualify. -/
lemma small_choice {n m q : ℕ} (hq : q.Prime) (big : 2 < q)
    (hit : a (n+3) = 2*q) (via : 2 ∣ max (a (n+2)) (a (n+1)))
    (later : n < m) (par : max (a (m+2)) (a (m+1)) = 2*q)
    (bound : a (m+3) ≤ 2*q+2) :
    a (m+3) = q ∨ a (m+3) = 2*q+2 := by
  have pos := (selected m).1
  have ne := a_ne (n+3) (m+3) (by omega) (by omega)
  obtain ⟨r, hr, d, out, _⟩ := shared m
  rw [par] at d
  rcases hr.dvd_mul.mp d with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h] at out
    have := candidate Nat.prime_two pos (later_fresh (by omega)) via out
    omega
  · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h] at out
    obtain ⟨k, hk⟩ := out
    by_cases h : k ≤ 2
    · rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl <;>
        simp only [mul_zero, mul_one, mul_two] at hk <;> omega
    · have := Nat.mul_le_mul_left q (show 3 ≤ k by omega)
      omega

/-- Local alternatives at a prime double. The orientation of the incoming
edge determines whether the next term is q or greater than 2q. -/
theorem local_rule {n q : ℕ} (hq : q.Prime) (big : 2 < q)
    (hit : a (n+3) = 2*q) (fresh : q ∉ terms n) (free : 2*q+2 ∉ terms n) :
    (a (n+2) < 2*q ∧ a (n+4) = q ∧ a (n+5) = 2*q+2) ∨
    (2*q < a (n+2) ∧ (a (n+4) = 2*q+2 ∨ a (n+4) = 2*q+1)) := by
  have via := via_two hq hit fresh
  have next_free : 2*q+2 ∉ terms (n+1) := by
    rw [terms_succ, ← a_add_three, List.mem_cons]
    exact fun h => h.elim (fun bad => by omega) free
  have ne := a_ne (n+2) (n+3) (by omega) (by omega)
  rcases lt_or_ge (a (n+2)) (2*q) with up | down
  · have par : max (a (n+3)) (a (n+2)) = 2*q := by omega
    have qfree : q ∉ terms (n+1) := by
      rw [terms_succ, ← a_add_three, List.mem_cons]
      exact fun h => h.elim (fun bad => by omega) fresh
    have ub : a (n+4) ≤ q :=
      candidate (n:=n+1) hq hq.pos qfree (by rw [par]; exact dvd_mul_left _ _) (dvd_refl q)
    have low := small_choice (m:=n+1) hq big hit via (by omega) par
      (ub.trans (by omega : q ≤ 2*q+2))
    change a (n+4) = q ∨ a (n+4) = 2*q+2 at low
    have eq : a (n+4) = q := by omega
    refine Or.inl ⟨up,eq,?_⟩
    have par' : max (a (n+4)) (a (n+3)) = 2*q := by omega
    have ff : 2*q+2 ∉ terms (n+2) := by
      rw [terms_succ (n+1), ← a_add_three, List.mem_cons]
      change ¬ (2*q+2 = a (n+4) ∨ 2*q+2 ∈ terms (n+1))
      exact fun h => h.elim (fun bad => by omega) next_free
    have ub' : a (n+5) ≤ 2*q+2 :=
      candidate (n:=n+2) Nat.prime_two (by omega) ff (by rw [par']; omega) (by omega)
    have last := small_choice (m:=n+2) hq big hit via (by omega) par' ub'
    have diff := a_ne (n+4) (n+5) (by omega) (by omega)
    change a (n+5) = q ∨ a (n+5) = 2*q+2 at last
    omega
  · have back : a (n+1) ≤ a (n+2) := by
      by_contra! h
      have := rebound n h
      omega
    have up' : a (n+3) < a (n+4) :=
      rebound (n+1) (by omega : a (n+3) < a (n+2))
    rw [max_eq_left back] at via
    have ub : a (n+4) ≤ 2*q+2 :=
      candidate (n:=n+1) Nat.prime_two (by omega) next_free
        (by rw [max_eq_right (by omega : a (n+3) ≤ a (n+2))]; exact via) (by omega)
    omega

theorem main : H1 → H2 → OMA.R_oeis_a352976_R1.H2 := by
  intro orderCount pairCount evenRefs p hp _ K
  rcases hp.two_le.eq_or_lt with h | h
  · subst p
    exact evenRefs K
  obtain ⟨B,hB⟩ := pairCount p hp h
  obtain ⟨N,hN⟩ := orderCount p hp h (B+4*K)
  let S := (range N).filter fun n =>
    let q := a (n+3) / 2
    a (n+3) = 2*q ∧ q.Prime ∧ 2 < q ∧ p ∣ q+1
  let F := S.filter fun n => a (n+3) / 2 ∉ terms n ∧ a (n+3) + 2 ∉ terms n
  let E := S.filter fun n => a (n+4) = a (n+3) + 1
  have lt : S.card + (B+4*K) < 4 * F.card := hN
  have le : 4 * E.card ≤ S.card + B := hB N
  obtain ⟨n,hn,skip⟩ : ∃ n ∈ F, n ∉ E ∪ range K := by
    by_contra! hh
    have sub : F ⊆ E ∪ range K := fun i hi => hh i hi
    have bound := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at bound
    omega
  obtain ⟨hs,fresh,free⟩ := mem_filter.mp hn
  have late : K ≤ n := by
    by_contra! he
    exact skip (mem_union.mpr (.inr (mem_range.mpr he)))
  have diff : a (n+4) ≠ a (n+3)+1 :=
    fun eq => skip (mem_union.mpr (.inl (mem_filter.mpr ⟨hs,eq⟩)))
  let q := a (n+3) / 2
  obtain ⟨hit,hq,big,d⟩ : a (n+3) = 2*q ∧ q.Prime ∧ 2 < q ∧ p ∣ q+1 :=
    (mem_filter.mp hs).2
  rw [hit] at free
  have dv : p ∣ 2*q+2 := by
    rw [show 2*q+2 = 2*(q+1) by omega]
    exact dvd_mul_of_dvd_right d _
  rcases local_rule hq big hit fresh free with c | c
  · refine ⟨n+4,by omega,?_⟩
    change p ∣ max (a (n+4)) (a (n+5))
    rwa [show max (a (n+4)) (a (n+5)) = 2*q+2 by omega]
  · refine ⟨n+3,by omega,?_⟩
    change p ∣ max (a (n+3)) (a (n+4))
    rwa [show max (a (n+3)) (a (n+4)) = 2*q+2 by omega]

end OMA.R_oeis_a352976_R1_H2_R2
