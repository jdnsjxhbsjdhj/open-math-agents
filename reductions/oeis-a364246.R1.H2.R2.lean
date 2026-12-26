import OMAReductions.R_oeis_a364246_R1

-- Credit: @vavo
-- Uses: @mariebks, desk notes 2521916 and 2521980 on first collisions
/-!
Fix a prime p before the first term covering all primes below it.
Call a prescribed divisor low if all its prime factors are below p.

Only two bounds on outputs q*u of low prescriptions are needed, for q prime
strictly above p. The first keeps u below p. The second permits a repeated
factor of 3 on odd u, so different entries such as 3*q and 9*q can prescribe
the same base. These are hypotheses, not assertions about a finite prefix.

A high prescription from q*u is determined by the complementary support
below q. Its bare value cannot have come from a low prescription: replacing
p by u would give a smaller eligible multiple covering every prime below p.
Equal high bases determine q and the support of u. There can therefore be
at most two requests for that base, and in the two-request case the base
is even. Its double has the same support, so the next prescription is low.
-/

namespace OMA.R_oeis_a364246_R1_H2_R2

open OMA.S_oeis_a364246 Finset

/-- Below the first cover, a low prescription introducing q > p has cofactor below p. -/
def H1 : Prop := ∀ p q j u : ℕ, p.Prime → 3 < p → q.Prime → p < q →
  (∀ a' : ℕ, 0 < a' → a' ≤ j+2 → ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ a a')) →
  gpf (kOf (a (j+1))) < p → a (j+2) = q*u → u < p

/-- At these entries a repeated factor can only be one extra 3 on an odd cofactor. -/
def H2 : Prop := ∀ p q j u : ℕ, p.Prime → 3 < p → q.Prime → p < q →
  (∀ a' : ℕ, 0 < a' → a' ≤ j+2 → ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ a a')) →
  gpf (kOf (a (j+1))) < p → a (j+2) = q*u →
  u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id)

-- Adapted from @mariebks: recurrence lemmas, marking argument and jump factor.
-- Source: https://github.com/mariebks/open-math-agents/blob/683924752659c32a37be988e9434861dd540e45f/research/oeis-a364246/Marks.lean
lemma exists_missing {x : ℕ} (hx : 0 < x) :
    {p : ℕ | p.Prime ∧ ¬ p ∣ x}.Nonempty := by
  obtain ⟨p,h,hp⟩ := Nat.exists_infinite_primes (x+1)
  exact ⟨p,hp,fun hd => (not_lt_of_ge (Nat.le_of_dvd hx hd)) h⟩

lemma base_gt {x : ℕ} (hx : 0 < x) : 1 < kOf x := by
  unfold kOf
  split_ifs with h
  · exact (Nat.sInf_mem (exists_missing hx)).1.one_lt
  · push Not at h
    obtain ⟨p,hp,hq,hn⟩ := h
    let S := (range (gpf x)).filter (fun r => r.Prime ∧ ¬ r ∣ x)
    have hp' : p ∈ S := mem_filter.mpr ⟨hp,hq,hn⟩
    have hpos : 0 < S.prod id :=
      prod_pos fun i hi => (mem_filter.mp hi).2.1.pos
    exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hp'))

@[simp] lemma len (i : ℕ) : (tab i).length = i+1 := by
  induction i with
  | zero => simp [tab]
  | succ i ih => simp [tab,ih]

@[simp] lemma first : (tab 0).getD 0 0 = 1 := by simp [tab]

lemma succ_eq (i : ℕ) : (tab (i+1)).getD (i+1) 0 = OMA.S_oeis_a364246.next (tab i) := by
  rw [tab,List.getD_append_right _ _ _ _ (by simp)]
  simp

lemma at_succ (i : ℕ) : a (i+1) = (tab i).getD i 0 := by
  unfold a
  rw [Nat.add_sub_cancel,tab,List.getD_append _ _ _ _ (by simp)]

lemma mem {y i : ℕ} : y ∈ tab i ↔ ∃ j ≤ i, (tab j).getD j 0 = y := by
  induction i with
  | zero => simp [tab,eq_comm]
  | succ i ih =>
    rw [tab,List.mem_append,ih,List.mem_singleton,← succ_eq]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,hj.trans i.le_succ,h⟩
      · exact ⟨_,le_rfl,h.symm⟩
    · rintro ⟨j,hj,h⟩
      rcases hj.eq_or_lt with rfl|hj
      · exact Or.inr h.symm
      · exact Or.inl ⟨j,Nat.le_of_lt_succ hj,h⟩

lemma rule (i : ℕ) :
    (tab (i+1)).getD (i+1) 0 = sInf {m : ℕ | 0 < m ∧ m ∉ tab i ∧ kOf ((tab i).getD i 0) ∣ m} := by
  rw [succ_eq,OMA.S_oeis_a364246.next,len,Nat.add_sub_cancel]

lemma step_of_pos {i : ℕ} (hi : 0 < (tab i).getD i 0) :
    0 < (tab (i+1)).getD (i+1) 0 ∧ (tab (i+1)).getD (i+1) 0 ∉ tab i ∧ kOf ((tab i).getD i 0) ∣ (tab (i+1)).getD (i+1) 0 := by
  let B := kOf ((tab i).getD i 0)
  let N := (tab i).toFinset.sup id
  have hlt : N < B * (N+1) :=
    lt_of_lt_of_le N.lt_succ_self (Nat.le_mul_of_pos_left _ (by
      have := base_gt hi
      exact lt_trans Nat.zero_lt_one this))
  rw [rule]
  refine Nat.sInf_mem (s:={m : ℕ | 0 < m ∧ m ∉ tab i ∧ kOf ((tab i).getD i 0) ∣ m}) ?_
  refine ⟨B * (N+1),by omega,?_,dvd_mul_right B _⟩
  intro ha
  exact (not_le_of_gt hlt) (le_sup (f:=id) (List.mem_toFinset.mpr ha))

lemma pos (i : ℕ) : 0 < (tab i).getD i 0 := by
  induction i with
  | zero => rw [first]; decide
  | succ i ih => exact (step_of_pos ih).1

lemma fresh (i : ℕ) : (tab (i+1)).getD (i+1) 0 ∉ tab i := (step_of_pos (pos i)).2.1

lemma base_dvd (i : ℕ) : kOf ((tab i).getD i 0) ∣ (tab (i+1)).getD (i+1) 0 := (step_of_pos (pos i)).2.2

lemma inj : Function.Injective (fun n : ℕ => (tab n).getD n 0) := by
  have ne (i j : ℕ) (hij : i < j) : (tab i).getD i 0 ≠ (tab j).getD j 0 := by
    cases j with
    | zero => omega
    | succ j => exact fun h => fresh j (mem.mpr ⟨i,by omega,h⟩)
  intro i j h
  exact le_antisymm (le_of_not_gt (fun g => ne j i g h.symm))
    (le_of_not_gt (fun g => ne i j g h))

lemma greedy {i m : ℕ} (hm : 0 < m) (hd : kOf ((tab i).getD i 0) ∣ m) (hl : m < (tab (i+1)).getD (i+1) 0) :
    ∃ j ≤ i, (tab j).getD j 0 = m := by
  rw [← mem]
  by_contra h
  rw [rule] at hl
  exact (not_le_of_gt hl) (Nat.sInf_le ⟨hm,h,hd⟩)

lemma used {i m : ℕ} (hm : 0 < m) (hd : kOf ((tab i).getD i 0) ∣ m) (hl : m ≤ (tab (i+1)).getD (i+1) 0) :
    ∃ j ≤ i+1, (tab j).getD j 0 = m := by
  rcases hl.eq_or_lt with h|h
  · exact ⟨_,le_rfl,h.symm⟩
  · obtain ⟨j,hj,hj'⟩ := greedy hm hd h
    exact ⟨j,hj.trans i.le_succ,hj'⟩

lemma le_gpf {q t : ℕ} (hq : q.Prime) (ht : 0 < t) (hd : q ∣ t) : q ≤ gpf t :=
  le_sup (f:=id) (hq.mem_primeFactors hd ht.ne')

lemma gpf_le {t r : ℕ} (h : ∀ q : ℕ, q.Prime → q ∣ t → q ≤ r) : gpf t ≤ r := by
  refine Finset.sup_le fun q hq => h q (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq)

lemma base_coprime {t : ℕ} (ht : 0 < t) : Nat.Coprime (kOf t) t := by
  unfold kOf
  split_ifs
  · have hs := Nat.sInf_mem (exists_missing ht)
    exact hs.1.coprime_iff_not_dvd.mpr hs.2
  · apply Nat.coprime_of_dvd
    intro r hr hd hrt
    obtain ⟨s,hs,hrs⟩ := (hr.prime.dvd_finsetProd_iff id).mp hd
    have h : r = s := (Nat.prime_dvd_prime_iff_eq hr (mem_filter.mp hs).2.1).mp hrs
    exact (mem_filter.mp hs).2.2 (h ▸ hrt)

lemma prescribed_seen (i : ℕ) : ∃ j ≤ i+1, (tab j).getD j 0 = kOf ((tab i).getD i 0) :=
  used (lt_trans Nat.zero_lt_one (base_gt (pos i))) (dvd_refl _)
    (Nat.le_of_dvd (pos (i+1)) (base_dvd i))

lemma base_avoids {t p : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hd : p ∣ t) : ¬ p ∣ kOf t := by
  intro h
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h,hd⟩) (base_coprime ht)

lemma base_has {t p : ℕ} (hp : p.Prime) (h : p < gpf t) (hd : ¬ p ∣ t) :
    p ∣ kOf t := by
  have hfalse : ¬ ∀ q ∈ range (gpf t), Nat.Prime q → q ∣ t :=
    fun H => hd (H p (mem_range.mpr h) hp)
  rw [kOf,if_neg hfalse]
  exact dvd_prod_of_mem id (mem_filter.mpr ⟨mem_range.mpr h,hp,hd⟩)

lemma base_decrease {t p : ℕ} (hp : p.Prime) (h : p < gpf t) (hd : ¬ p ∣ t) :
    gpf (kOf t) < gpf t := by
  have hfalse : ¬ ∀ q ∈ range (gpf t), Nat.Prime q → q ∣ t :=
    fun H => hd (H p (mem_range.mpr h) hp)
  rw [kOf,if_neg hfalse]
  have hpos : 0 < gpf t := hp.pos.trans h
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hpos Nat.one_pos)
  apply gpf_le
  intro q hq hh
  obtain ⟨s,hs,hqs⟩ := (hq.prime.dvd_finsetProd_iff id).mp hh
  have h₁ : q = s := (Nat.prime_dvd_prime_iff_eq hq (mem_filter.mp hs).2.1).mp hqs
  have h₂ := mem_range.mp (mem_filter.mp hs).1
  omega

/-- A prescribed divisor contains no repeated prime factor. -/
lemma base_transport {t u v : ℕ} (ht : 0 < t) (hd : kOf t ∣ u)
    (h : ∀ r : ℕ, r.Prime → r ∣ u → r ∣ v) : kOf t ∣ v := by
  unfold kOf at hd ⊢
  split_ifs at hd ⊢
  · exact h _ (Nat.sInf_mem (exists_missing ht)).1 hd
  · apply Finset.prod_primes_dvd
    · exact fun r hr => (mem_filter.mp hr).2.1.prime
    · intro r hr
      exact h r (mem_filter.mp hr).2.1 ((Finset.dvd_prod_of_mem id hr).trans hd)

lemma after_primorial {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (hg : gpf t < p)
    (hd : ∀ r : ℕ, r.Prime → r < p → r ∣ t) : kOf t = p := by
  have he : ∀ r ∈ range (gpf t), Nat.Prime r → r ∣ t :=
    fun r hr hr' => hd r hr' ((mem_range.mp hr).trans hg)
  rw [kOf,if_pos he]
  have hu := Nat.sInf_mem (exists_missing ht)
  refine le_antisymm (Nat.sInf_le ⟨hp,fun h => hg.not_ge (le_gpf hp ht h)⟩) ?_
  exact le_of_not_gt fun h => hu.2 (hd _ hu.1 h)

lemma mark_step {t p : ℕ} (ht : 0 < t) (hp : p.Prime) (h2 : 2 < p) (h : (((∀ r : ℕ, r.Prime → r < p → r ∣ t) ∧ ¬ p ∣ t) ∨
    (p ∣ t ∧ ∀ r : ℕ, r.Prime → r < p → ¬ r ∣ t))) :
    kOf t = p ∨ ((((∀ r : ℕ, r.Prime → r < p → r ∣ (kOf t)) ∧ ¬ p ∣ (kOf t)) ∨
    (p ∣ (kOf t) ∧ ∀ r : ℕ, r.Prime → r < p → ¬ r ∣ (kOf t))) ∧ gpf (kOf t) < gpf t) := by
  rcases h with ⟨hl,hd⟩|⟨hd,hl⟩
  · by_cases hg : p < gpf t
    · right
      refine ⟨Or.inr ⟨base_has hp hg hd,?_⟩,base_decrease hp hg hd⟩
      exact fun q hq hqp => base_avoids ht hq (hl q hq hqp)
    · left
      have hlt : gpf t < p := by
        suffices gpf t ≤ p-1 by omega
        refine gpf_le fun q hq hqt => ?_
        have := le_gpf hq ht hqt
        have hne : q ≠ p := fun he => hd (he ▸ hqt)
        omega
      exact after_primorial hp ht hlt hl
  · have hg := le_gpf hp ht hd
    right
    refine ⟨Or.inl ⟨?_,base_avoids ht hp hd⟩,
      base_decrease Nat.prime_two (h2.trans_le hg) (hl 2 Nat.prime_two h2)⟩
    exact fun q hq hqp => base_has hq (hqp.trans_le hg) (hl q hq hqp)

/-- A mark cannot disappear from the end of a prefix while the designated
prime is still absent. Minimize the greatest prime factor inside the prefix. -/
theorem mark_before_end {p j : ℕ} (hp : p.Prime) (h2 : 2 < p) (hn : ¬ (((∀ r : ℕ, r.Prime → r < p → r ∣ ((tab j).getD j 0)) ∧ ¬ p ∣ ((tab j).getD j 0)) ∨
    (p ∣ ((tab j).getD j 0) ∧ ∀ r : ℕ, r.Prime → r < p → ¬ r ∣ ((tab j).getD j 0))))
    (h : ∃ i ≤ j, (((∀ r : ℕ, r.Prime → r < p → r ∣ ((tab i).getD i 0)) ∧ ¬ p ∣ ((tab i).getD i 0)) ∨
    (p ∣ ((tab i).getD i 0) ∧ ∀ r : ℕ, r.Prime → r < p → ¬ r ∣ ((tab i).getD i 0)))) : ∃ i ≤ j, (tab i).getD i 0 = p := by
  classical
  have hh : ∃ g, ∃ i ≤ j, (((∀ r : ℕ, r.Prime → r < p → r ∣ ((tab i).getD i 0)) ∧ ¬ p ∣ ((tab i).getD i 0)) ∨
    (p ∣ ((tab i).getD i 0) ∧ ∀ r : ℕ, r.Prime → r < p → ¬ r ∣ ((tab i).getD i 0))) ∧ gpf ((tab i).getD i 0) = g := by
    obtain ⟨i,hi,he⟩ := h
    exact ⟨_,i,hi,he,rfl⟩
  obtain ⟨i,hi,he,hg⟩ := Nat.find_spec hh
  have hij : i < j := lt_of_le_of_ne hi (fun h => hn (h ▸ he))
  obtain ⟨u,hu,hu'⟩ := prescribed_seen i
  have huj : u ≤ j := by omega
  rcases mark_step (pos i) hp h2 he with h|⟨hm,hl⟩
  · exact ⟨u,huj,hu'.trans h⟩
  · have hb : Nat.find hh ≤ gpf (kOf ((tab i).getD i 0)) :=
      Nat.find_min' hh ⟨u,huj,hu'.symm ▸ hm,by rw [hu']⟩
    exact (hl.not_ge (hg.le.trans hb)).elim

lemma other_prime_not_marked {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : 2 < p) (hq' : 2 < q) (hne : p ≠ q) : ¬ (((∀ r : ℕ, r.Prime → r < p → r ∣ q) ∧ ¬ p ∣ q) ∨
    (p ∣ q ∧ ∀ r : ℕ, r.Prime → r < p → ¬ r ∣ q)) := by
  rintro (⟨h,_⟩|⟨h,_⟩)
  · exact hq'.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (h 2 Nat.prime_two hp'))
  · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

lemma first_missing {t : ℕ} (ht : 0 < t) :
    ∃ p : ℕ, p.Prime ∧ (∀ r : ℕ, r.Prime → r < p → r ∣ t) ∧ ¬ p ∣ t ∧ p ∣ kOf t := by
  let p := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ t}
  have hp : p.Prime ∧ ¬ p ∣ t := Nat.sInf_mem (exists_missing ht)
  have hmin {q : ℕ} (hq : q.Prime) (h : ¬ q ∣ t) : p ≤ q :=
    Nat.sInf_le (s:={p : ℕ | p.Prime ∧ ¬ p ∣ t}) ⟨hq,h⟩
  have hl : (∀ r : ℕ, r.Prime → r < p → r ∣ t) := fun q hq hqp => Classical.byContradiction fun hd => hqp.not_ge (hmin hq hd)
  refine ⟨p,hp.1,hl,hp.2,?_⟩
  by_cases he : ∀ r ∈ range (gpf t), Nat.Prime r → r ∣ t
  · rw [kOf,if_pos he]
  · push Not at he
    obtain ⟨r,hr,hr',hd⟩ := he
    exact base_has hp.1 (lt_of_le_of_lt (hmin hr' hd) (mem_range.mp hr)) hp.2

lemma before_prime {i p : ℕ} (hp : p.Prime) (hi : (tab i).getD i 0 = p) :
    ∃ u < i, (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab u).getD u 0)) ∧ ¬ p ∣ (tab u).getD u 0 := by
  cases i with
  | zero => rw [first] at hi; exact (hp.ne_one hi.symm).elim
  | succ i =>
    obtain ⟨q,hq,hl,hn,hd⟩ := first_missing (pos i)
    have he := hd.trans (base_dvd i)
    rw [hi] at he
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp he
    exact ⟨i,i.lt_succ_self,hl,hn⟩

lemma at_one : (tab 1).getD 1 0 = 2 := by
  have h : kOf ((tab 0).getD 0 0) = 2 := by
    apply after_primorial Nat.prime_two (pos _)
    · rw [first]; simp [gpf]
    · intro r hr hl
      exact (hl.not_ge hr.two_le).elim
  obtain ⟨i,hi,he⟩ := prescribed_seen 0
  rw [h] at he
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [first] at he; omega
  · exact he

lemma ordered_of_noSkip
    (H : ∀ p : ℕ, p.Prime → 2 < p → ∀ j : ℕ, (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab j).getD j 0)) → p ∣ (tab j).getD j 0 →
      ∃ i < j, (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab i).getD i 0))) :
    ∀ i j : ℕ, ((tab i).getD i 0).Prime → ((tab j).getD j 0).Prime → (tab i).getD i 0 < (tab j).getD j 0 → i < j := by
  classical
  intro i j hp hq hlt
  rcases hp.two_le.eq_or_lt with h2|h2
  · have hi : i = 1 := inj (h2.symm.trans at_one.symm)
    have hj₀ : j ≠ 0 := by rintro rfl; rw [first] at hq; exact Nat.not_prime_one hq
    have hj₁ : j ≠ 1 := by rintro rfl; rw [at_one] at hlt; omega
    omega
  obtain ⟨v,hvj,hv,_⟩ := before_prime hq (rfl : (tab j).getD j 0 = (tab j).getD j 0)
  have hx : ∃ t, (∀ r : ℕ, r.Prime → r < ((tab i).getD i 0) → r ∣ ((tab t).getD t 0)) :=
    ⟨v,fun r hr hl => hv r hr (hl.trans hlt)⟩
  have hmin := Nat.find_spec hx
  have hn : ¬ (tab i).getD i 0 ∣ (tab (Nat.find hx)).getD (Nat.find hx) 0 := by
    intro hd
    obtain ⟨u,hu,he⟩ := H _ hp h2 _ hmin hd
    exact hu.not_ge (Nat.find_min' hx he)
  have hle : Nat.find hx ≤ v := Nat.find_min' hx (fun r hr hl => hv r hr (hl.trans hlt))
  obtain ⟨u,hu,he⟩ := mark_before_end hp h2
    (other_prime_not_marked hp hq h2 (h2.trans hlt) hlt.ne)
    ⟨Nat.find hx,hle.trans hvj.le,Or.inl ⟨hmin,hn⟩⟩
  have hui := inj he
  exact lt_of_le_of_ne (hui ▸ hu) fun h => hlt.ne (congrArg (fun n : ℕ => (tab n).getD n 0) h)

lemma jump_not_small {p j : ℕ} (_hp : p.Prime) (h2 : 2 < p) (hj : ((∀ r : ℕ, r.Prime → r < p → r ∣ ((tab j).getD j 0)) ∧ p ∣ (tab j).getD j 0 ∧
      ∀ b' < j, ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab b').getD b' 0)))) :
    3 < p := by
  have hn : 1 < j := by
    by_contra! h
    have hd := Nat.le_of_dvd (pos j) hj.2.1
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rw [first] at hd
      omega
    · rw [at_one] at hd
      omega
  by_contra! he
  apply hj.2.2 1 hn
  intro q hq hq'
  have h : q = 2 := by have := hq.two_le; omega
  rw [at_one,h]

lemma jump_factor {p i : ℕ} (hp : p.Prime) (hj : ((∀ r : ℕ, r.Prime → r < p → r ∣ ((tab (i+1)).getD (i+1) 0)) ∧ p ∣ (tab (i+1)).getD (i+1) 0 ∧
      ∀ b' < (i+1), ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab b').getD b' 0)))) :
    p ∣ kOf ((tab i).getD i 0) := by
  obtain ⟨m,hm⟩ := base_dvd i
  by_contra hn
  have hdm := hj.2.1
  rw [hm] at hdm
  obtain ⟨d,hd⟩ := (hp.dvd_mul.mp hdm).resolve_left hn
  let y := kOf ((tab i).getD i 0)*d
  have he : (tab (i+1)).getD (i+1) 0 = p*y := by rw [hm,hd]; unfold y; ring
  have hy : 0 < y := Nat.pos_of_ne_zero fun h => (pos (i+1)).ne' (by rw [he,h,mul_zero])
  have hlt : y < (tab (i+1)).getD (i+1) 0 := by
    rw [he]
    exact lt_of_eq_of_lt (one_mul y).symm (Nat.mul_lt_mul_of_pos_right hp.one_lt hy)
  obtain ⟨k,hk,hk'⟩ := greedy hy (dvd_mul_right _ d) hlt
  apply hj.2.2 k (Nat.lt_succ_of_le hk)
  intro r hr hl
  rw [hk']
  have hrx := hj.1 r hr hl
  rw [he] at hrx
  exact (hr.dvd_mul.mp hrx).resolve_left fun h => hl.ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)

-- Low outputs with a prime above the cutoff and their high successors.
lemma high_source {p i j : ℕ} (hj : ((∀ r : ℕ, r.Prime → r < p → r ∣ ((tab (i+1)).getD (i+1) 0)) ∧ p ∣ (tab (i+1)).getD (i+1) 0 ∧
      ∀ b' < (i+1), ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab b').getD b' 0)))) (hji : j ≤ i)
    (hg : p ≤ gpf (kOf ((tab j).getD j 0))) : p < gpf ((tab j).getD j 0) := by
  by_contra! hle
  obtain ⟨r, hr, hf, hn, hd⟩ := first_missing (pos j)
  have hl : r < p := by
    by_contra! h
    exact hj.2.2 j (by omega) (fun u hu hu' => hf u hu (hu'.trans_le h))
  have he : kOf ((tab j).getD j 0) = r := by
    unfold kOf
    split_ifs with hc
    · exact ((Nat.prime_dvd_prime_iff_eq hr (Nat.sInf_mem (exists_missing (pos j))).1).mp
        (by simpa only [kOf, if_pos hc] using hd)).symm
    · push Not at hc
      obtain ⟨s,hs,hs',hs''⟩ := hc
      have hg' := base_decrease hs' (mem_range.mp hs) hs''
      exact False.elim (hg.not_gt (hg'.trans_le hle))
  have hg' : gpf (kOf ((tab j).getD j 0)) ≤ r := gpf_le fun _ _ hd' =>
    Nat.le_of_dvd hr.pos (he ▸ hd' : _ ∣ r)
  exact hl.not_ge (hg.trans hg')

lemma seed_spec {p q u r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hu : 0 < u) (hup : u < p) (hr : r.Prime) :
    r ∣ kOf (q*u) ↔ r < q ∧ ¬ r ∣ u := by
  have ht := Nat.mul_pos hq.pos hu
  have hg : gpf (q*u) = q := by
    refine le_antisymm (gpf_le ?_) (le_gpf hq ht (dvd_mul_right q u))
    intro a ha hd
    rcases ha.dvd_mul.mp hd with h|h
    · exact Nat.le_of_dvd hq.pos h
    · exact (Nat.le_of_dvd hu h).trans (by omega)
  have hn : ¬ p ∣ q*u := by
    rw [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp hq]
    exact not_or.mpr ⟨hpq.ne,fun hd => hup.not_ge (Nat.le_of_dvd hu hd)⟩
  constructor
  · intro hd
    have hl := le_gpf hr (Nat.zero_lt_one.trans (base_gt ht)) hd
    have h := base_decrease hp (show p < gpf (q*u) by omega) hn
    exact ⟨by omega,fun he => base_avoids ht hr (dvd_mul_of_dvd_right he q) hd⟩
  · rintro ⟨hlt,hd⟩
    exact base_has hr (by omega) (by
      rw [hr.dvd_mul,Nat.prime_dvd_prime_iff_eq hr hq]
      exact not_or.mpr ⟨hlt.ne,hd⟩)

lemma seed_match {p q r u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hu : 0 < u) (hup : u < p) (hr : r.Prime) (hpr : p < r)
    (hv : 0 < v) (hvp : v < p) (he : kOf (q*u) = kOf (r*v)) :
    q = r ∧ u.primeFactors = v.primeFactors := by
  have h (s : ℕ) (hs : s.Prime) : (s < q ∧ ¬ s ∣ u) ↔ (s < r ∧ ¬ s ∣ v) := by
    rw [← seed_spec hp hq hpq hu hup hs, ← seed_spec hp hr hpr hv hvp hs,he]
  have he' : q = r := by
    rcases lt_trichotomy q r with hqr|hqr|hqr
    · exact False.elim (lt_irrefl _ ((h q hq).mpr ⟨hqr, fun hd =>
        hvp.not_ge (hpq.le.trans (Nat.le_of_dvd hv hd))⟩).1)
    · exact hqr
    · exact False.elim (lt_irrefl _ ((h r hr).mp ⟨hqr, fun hd =>
        hup.not_ge (hpr.le.trans (Nat.le_of_dvd hu hd))⟩).1)
  subst r
  refine ⟨rfl, ?_⟩
  ext s
  simp only [Nat.mem_primeFactors, hu.ne', hv.ne', ne_eq, not_false_eq_true,and_true]
  apply and_congr_right
  intro hs
  by_cases hl : s < q
  · simpa only [hl,true_and,not_iff_not] using h s hs
  · exact iff_of_false (fun hd => hl ((Nat.le_of_dvd hu hd).trans_lt (by omega)))
      (fun hd => hl ((Nat.le_of_dvd hv hd).trans_lt (by omega)))

lemma seed_fiber {p j k : ℕ} (hp : p.Prime) (hj : (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab j).getD j 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id)))) (hk : (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab k).getD k 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id))))
    (hne : j ≠ k) (he : kOf ((tab j).getD j 0) = kOf ((tab k).getD k 0)) :
    2 ∣ kOf ((tab j).getD j 0) ∧ ((tab j).getD j 0 = 3 * (tab k).getD k 0 ∨ (tab k).getD k 0 = 3 * (tab j).getD j 0) := by
  obtain ⟨q,u,hq,hpq,hu,hup,ej,hu'⟩ := hj
  obtain ⟨r,v,hr,hpr,hv,hvp,ek,hv'⟩ := hk
  rw [ej,ek] at he
  obtain ⟨rfl,hfac⟩ := seed_match hp hq hpq hu hup hr hpr hv hvp he
  have hne' : u ≠ v := by
    intro huv
    exact hne (inj (ej.trans ((congrArg (fun w : ℕ => q*w) huv).trans ek.symm)))
  rw [hfac] at hu'
  rw [ej,ek]
  rcases hu' with hu' | ⟨hnu,hu'⟩ <;> rcases hv' with hv' | ⟨hnv,hv'⟩
  · omega
  · rw [he]
    exact ⟨(seed_spec hp hq hpq hv hvp Nat.prime_two).mpr ⟨hp.two_le.trans_lt hpq,hnv⟩,
      Or.inr (by rw [show v = 3*u by omega]; ring)⟩
  · exact ⟨(seed_spec hp hq hpq hu hup Nat.prime_two).mpr ⟨hp.two_le.trans_lt hpq,hnu⟩,
      Or.inl (by rw [show u = 3*v by omega]; ring)⟩
  · omega

lemma seed_incoming {p i a j t : ℕ} (hp : p.Prime) (hj : ((∀ r : ℕ, r.Prime → r < p → r ∣ ((tab (i+1)).getD (i+1) 0)) ∧ p ∣ (tab (i+1)).getD (i+1) 0 ∧
      ∀ b' < (i+1), ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab b').getD b' 0))))
    (hai : a < i) (hs : (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab j).getD j 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id))))
    (he : (tab (a+1)).getD (a+1) 0 = kOf ((tab j).getD j 0)*t) :
    p ≤ gpf (kOf ((tab a).getD a 0)) := by
  obtain ⟨q,u,hq,hpq,hu,hup,ej,_⟩ := hs
  have hpk : p ∣ kOf ((tab j).getD j 0) := by
    rw [ej]
    exact (seed_spec hp hq hpq hu hup hp).mpr ⟨hpq, fun hd => hup.not_ge (Nat.le_of_dvd hu hd)⟩
  have hpt : p ∣ (tab (a+1)).getD (a+1) 0 := he.symm ▸ dvd_mul_of_dvd_left hpk t
  by_contra! hlt
  have hn : ¬ p ∣ kOf ((tab a).getD a 0) := fun hd =>
    hlt.not_ge (le_gpf hp (Nat.zero_lt_one.trans (base_gt (pos a))) hd)
  obtain ⟨m,hm⟩ := base_dvd a
  rw [hm] at hpt
  obtain ⟨v,hv⟩ := (hp.dvd_mul.mp hpt).resolve_left hn
  let d := kOf ((tab a).getD a 0)*v
  have hx : (tab (a+1)).getD (a+1) 0 = d*p := by rw [hm,hv]; unfold d; ring
  have hd : 0 < d := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,zero_mul] at hx
    exact (pos (a+1)).ne' hx)
  have hl : d*u < (tab (a+1)).getD (a+1) 0 := by rw [hx]; exact Nat.mul_lt_mul_of_pos_left hup hd
  obtain ⟨b,hb,hb'⟩ := greedy (Nat.mul_pos hd hu)
    (dvd_mul_of_dvd_left (dvd_mul_right (kOf ((tab a).getD a 0)) v) u) hl
  apply hj.2.2 b (by omega)
  intro r hr hrp
  rw [hb']
  by_cases hru : r ∣ u
  · exact dvd_mul_of_dvd_right hru d
  have hr' : r ∣ (tab (a+1)).getD (a+1) 0 := by
    rw [he,ej]
    exact dvd_mul_of_dvd_left ((seed_spec hp hq hpq hu hup hr).mpr ⟨hrp.trans hpq,hru⟩) t
  rw [hx] at hr'
  exact dvd_mul_of_dvd_left ((hr.dvd_mul.mp hr').resolve_right fun hu' =>
    hrp.ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hu')) _

lemma no_seed_triple {p a b j : ℕ} (hp : p.Prime)
    (ha : (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab a).getD a 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id)))) (hb : (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab b).getD b 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id)))) (hj : (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab j).getD j 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id))))
    (hab : a ≠ b) (haj : a ≠ j) (hbj : b ≠ j)
    (hea : kOf ((tab a).getD a 0) = kOf ((tab j).getD j 0)) (heb : kOf ((tab b).getD b 0) = kOf ((tab j).getD j 0)) : False := by
  have := pos j
  have h := (seed_fiber hp ha hb hab (hea.trans heb.symm)).2
  have h' := (seed_fiber hp ha hj haj hea).2
  have h'' := (seed_fiber hp hb hj hbj heb).2
  omega

lemma seed_next {p i j : ℕ} (hp : p.Prime) (hj : ((∀ r : ℕ, r.Prime → r < p → r ∣ ((tab (i+1)).getD (i+1) 0)) ∧ p ∣ (tab (i+1)).getD (i+1) 0 ∧
      ∀ b' < (i+1), ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab b').getD b' 0)))) (hji : j ≤ i)
    (hs : (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab j).getD j 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id))))
    (he : (tab (j+1)).getD (j+1) 0 = kOf ((tab j).getD j 0) ∨ (2 ∣ kOf ((tab j).getD j 0) ∧ (tab (j+1)).getD (j+1) 0 = 2*kOf ((tab j).getD j 0))) :
    ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab (j+1)).getD (j+1) 0)) ∧ gpf (kOf ((tab (j+1)).getD (j+1) 0)) < p := by
  obtain ⟨q,u,hq,hpq,hu,hup,ej,_⟩ := hs
  have hspec (r : ℕ) (hr : r.Prime) : r ∣ (tab (j+1)).getD (j+1) 0 ↔ r < q ∧ ¬ r ∣ u := by
    rw [← seed_spec hp hq hpq hu hup hr, ← ej]
    refine ⟨?_,fun hd => hd.trans (base_dvd j)⟩
    intro hd
    rcases he with h|⟨h,h'⟩
    · rwa [← h]
    rw [h'] at hd
    exact (hr.dvd_mul.mp hd).elim (fun h2 => h2.trans h) id
  obtain ⟨r,hr,hrp,hrd⟩ : ∃ r : ℕ, r.Prime ∧ r < p ∧ r ∣ (tab j).getD j 0 := by
    cases j with
    | zero => rw [first] at ej; have := Nat.le_mul_of_pos_right q hu; have := hq.one_lt; omega
    | succ k =>
      obtain ⟨r,hr,hf,_,hd⟩ := first_missing (pos k)
      refine ⟨r,hr,?_,hd.trans (base_dvd k)⟩
      by_contra! h
      exact hj.2.2 k (by omega) (fun s hs hs' => hf s hs (hs'.trans_le h))
  rw [ej] at hrd
  have hru := (hr.dvd_mul.mp hrd).resolve_left fun h =>
    (hrp.trans hpq).ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)
  have hn : ¬ r ∣ (tab (j+1)).getD (j+1) 0 := fun hd => ((hspec r hr).mp hd).2 hru
  refine ⟨fun h => hn (h r hr hrp), ?_⟩
  have hpg : p ≤ gpf ((tab (j+1)).getD (j+1) 0) := le_gpf hp (pos _) ((hspec p hp).mpr
    ⟨hpq, fun hd => hup.not_ge (Nat.le_of_dvd hu hd)⟩)
  have hgq : gpf ((tab (j+1)).getD (j+1) 0) ≤ q := gpf_le fun s hs hd => ((hspec s hs).mp hd).1.le
  have hdec := base_decrease hr (hrp.trans_le hpg) hn
  suffices gpf (kOf ((tab (j+1)).getD (j+1) 0)) ≤ p-1 by have := hp.pos; omega
  refine gpf_le fun s hs hd => ?_
  have hsq := (le_gpf hs (Nat.zero_lt_one.trans (base_gt (pos _))) hd).trans_lt (hdec.trans_le hgq)
  by_contra! hle
  exact base_avoids (pos _) hs ((hspec s hs).mpr
    ⟨hsq,fun h => hup.not_ge (le_trans (by omega) (Nat.le_of_dvd hu h))⟩) hd

lemma delivery {p i j : ℕ} (hp : p.Prime) (hj : ((∀ r : ℕ, r.Prime → r < p → r ∣ ((tab (i+1)).getD (i+1) 0)) ∧ p ∣ (tab (i+1)).getD (i+1) 0 ∧
      ∀ b' < (i+1), ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab b').getD b' 0)))) (hji : j ≤ i)
    (hs : (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab j).getD j 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id))))
    (ih : ∀ a < j, p ≤ gpf (kOf ((tab a).getD a 0)) →
       (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab a).getD a 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id))) ∧ ((tab (a+1)).getD (a+1) 0 = kOf ((tab a).getD a 0) ∨ (2 ∣ kOf ((tab a).getD a 0) ∧ (tab (a+1)).getD (a+1) 0 = 2*kOf ((tab a).getD a 0)))) :
    (tab (j+1)).getD (j+1) 0 = kOf ((tab j).getD j 0) ∨ (2 ∣ kOf ((tab j).getD j 0) ∧ (tab (j+1)).getD (j+1) 0 = 2*kOf ((tab j).getD j 0)) := by
  have hb := base_gt (pos j)
  have old (t : ℕ) (ht : 0 < t) (ht' : t = 1 ∨ (t = 2 ∧ 2 ∣ kOf ((tab j).getD j 0)))
      (hl : kOf ((tab j).getD j 0)*t < (tab (j+1)).getD (j+1) 0) :
      ∃ a < j, (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab a).getD a 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id))) ∧ kOf ((tab a).getD a 0) = kOf ((tab j).getD j 0) ∧ (tab (a+1)).getD (a+1) 0 = kOf ((tab j).getD j 0)*t := by
    obtain ⟨b,hb',he⟩ := greedy (Nat.mul_pos (Nat.zero_lt_one.trans hb) ht) (dvd_mul_right _ t) hl
    cases b with
    | zero => rw [first] at he; have := Nat.le_mul_of_pos_right (kOf ((tab j).getD j 0)) ht; omega
    | succ a =>
      have hg := seed_incoming hp hj (by omega : a < i) hs he
      obtain ⟨ha,ho⟩ := ih a (by omega) hg
      refine ⟨a,by omega,ha,?_,he⟩
      apply Nat.dvd_antisymm
      · apply base_transport (pos a) (base_dvd a)
        intro r hr hd
        rw [he] at hd
        rcases hr.dvd_mul.mp hd with h|h
        · exact h
        rcases ht' with rfl|⟨rfl,ht'⟩
        · exact False.elim (hr.not_dvd_one h)
        · exact h.trans ht'
      · apply base_transport (pos j) (dvd_refl _)
        intro r hr hd
        have hdx : r ∣ (tab (a+1)).getD (a+1) 0 := he.symm ▸ dvd_mul_of_dvd_left hd t
        rcases ho with h|⟨h,h'⟩
        · rwa [← h]
        rw [h'] at hdx
        exact (hr.dvd_mul.mp hdx).elim (fun hd' => hd'.trans h) id
  obtain ⟨m,hm⟩ := base_dvd j
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => (pos (j+1)).ne' (by rw [hm,h,mul_zero]))
  by_cases hm1 : m = 1
  · left; simpa [hm1] using hm
  obtain ⟨a,ha,sa,ka,xa⟩ := old 1 (by decide) (Or.inl rfl) (by
    rw [hm]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have hd := (seed_fiber hp hs sa (by omega) ka.symm).1
  refine Or.inr ⟨hd, ?_⟩
  by_cases hm2 : m = 2
  · rw [hm,hm2,mul_comm]
  obtain ⟨b,hb',sb,kb,xb⟩ := old 2 (by decide) (Or.inr ⟨rfl,hd⟩) (by
    rw [hm]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have hne : a ≠ b := by rintro rfl; omega
  exact False.elim (no_seed_triple hp sa sb hs hne ha.ne hb'.ne ka kb)

lemma exclude_jump (h1 : H1) (h2 : H2) {p i : ℕ}
    (hp : p.Prime) (h3 : 3 < p) (hj : ((∀ r : ℕ, r.Prime → r < p → r ∣ ((tab (i+1)).getD (i+1) 0)) ∧ p ∣ (tab (i+1)).getD (i+1) 0 ∧
      ∀ b' < (i+1), ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab b').getD b' 0)))) : False := by
  have work : ∀ j ≤ i, p ≤ gpf (kOf ((tab j).getD j 0)) →
      (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab j).getD j 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id))) ∧ ((tab (j+1)).getD (j+1) 0 = kOf ((tab j).getD j 0) ∨ (2 ∣ kOf ((tab j).getD j 0) ∧ (tab (j+1)).getD (j+1) 0 = 2*kOf ((tab j).getD j 0))) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hji hg
      have hgt := high_source hj hji hg
      have hs : (∃ q u : ℕ, q.Prime ∧ p < q ∧ 0 < u ∧ u < p ∧ (tab j).getD j 0 = q*u ∧
       (u = u.primeFactors.prod id ∨ (¬ 2 ∣ u ∧ u = 3 * u.primeFactors.prod id))) := by
        cases j with
        | zero => rw [first] at hgt; simp [gpf] at hgt
        | succ b =>
          have hl : gpf (kOf ((tab b).getD b 0)) < p := by
            by_contra! h
            obtain ⟨sb,hb⟩ := ih b (by omega) (by omega) h
            exact hg.not_gt (seed_next hp hj (by omega : b ≤ i) sb hb).2
          obtain ⟨q,hq,hpq,hqd⟩ : ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ (tab (b+1)).getD (b+1) 0 := by
            by_contra! hn
            exact hgt.not_ge (gpf_le fun r hr hd => le_of_not_gt fun h => hn r hr h hd)
          obtain ⟨u,hu⟩ := hqd
          have hu' : 0 < u := Nat.pos_of_ne_zero (fun h => (pos (b+1)).ne' (by rw [hu,h,mul_zero]))
          have hpre : ∀ a' : ℕ, 0 < a' → a' ≤ b+2 → ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ a a') := by
            rintro (_|c) hpos hc
            · omega
            rw [at_succ]
            exact hj.2.2 c (by omega)
          have hh : gpf (kOf (a (b+1))) < p := by rwa [at_succ]
          have he : a (b+2) = q*u := by rw [at_succ,hu]
          exact ⟨q,u,hq,hpq,hu',h1 p q b u hp h3 hq hpq hpre hh he,hu,
            h2 p q b u hp h3 hq hpq hpre hh he⟩
      exact ⟨hs,delivery hp hj hji hs (fun a ha => ih a ha (by omega))⟩
  obtain ⟨hs,ho⟩ := work i le_rfl (le_gpf hp (Nat.zero_lt_one.trans (base_gt (pos i))) (jump_factor hp hj))
  exact (seed_next hp hj le_rfl hs ho).1 hj.1

theorem main : H1 → H2 → OMA.R_oeis_a364246_R1.H2 := by
  intro h1 h2 i j hi hj hp hq he
  obtain _ | i := i
  · omega
  obtain _ | j := j
  · omega
  rw [at_succ] at hp hq
  rw [at_succ,at_succ] at he
  refine Nat.succ_lt_succ (ordered_of_noSkip ?_ i j hp hq he)
  intro p hprime hlt n hfill hd
  by_contra hn
  have hjump : ((∀ r : ℕ, r.Prime → r < p → r ∣ ((tab n).getD n 0)) ∧ p ∣ (tab n).getD n 0 ∧
      ∀ b' < n, ¬ (∀ r : ℕ, r.Prime → r < p → r ∣ ((tab b').getD b' 0))) := ⟨hfill,hd,fun b hb hf => hn ⟨b,hb,hf⟩⟩

  have h3 := jump_not_small hprime hlt hjump
  cases n with
  | zero => rw [first] at hd; exact hprime.not_dvd_one hd
  | succ n => exact exclude_jump h1 h2 hprime h3 hjump

end OMA.R_oeis_a364246_R1_H2_R2
