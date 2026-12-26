import OMAReductions.R_oeis_a360209_R1_H1_R1

-- Reduction oeis-a360209.R1.H1.R1.H2.R1 of step oeis-a360209.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

/-!
# Visits of adjacent pairs in the greedy sequence A360209

For a finite set P of primes call x,y active if x avoids P and some p in P
divides x+y. Write z for the next term. Suppose a number m with prime
support P never occurs. At active pairs with z ≥ m the continuation test
must fail for m. Thus every prime of y+m lies in P, and p itself is absent.

This has three consequences for s = |P|.
* Arbitrarily late active pairs leave at most s-1 missing values with this
  support (deficit), and are equivalent to the occurrence of arbitrarily
  high powers of any one base with this support (powers_iff).
* If m is missing, at most m + s*(L+1)^(s-1) active pairs have y < 2^L
  for 2^L ≥ m (sparse).
* A cluster of s visits sharing p and with second values in [Y,Y+B),
  B^(s-1) ≤ Y, forces a hit of m provided all successors are at least m
  (window). Each blocked sum needs a prime power larger than the width.
  Those powers must use distinct primes, but only s-1 primes are available.

H1 asks for recurrence modulo individual odd primes. H2 asks for clusters
arbitrarily late for supports of size at least two. These suffice, since
injectivity forces successors to escape every finite interval. No exponent
of a target occurs in either question. Neither recurrence is asserted here.

The parity idea in A360209 desk note 2392188 is made quantitative in dyadic.
Every positive power of two appears by index four times its value plus two.
-/

namespace OMA.R_oeis_a360209_R1_H1_R1_H2_R1

open OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1



-- Prime-power witnesses and induction adapted from @Oceanswave, with the candidate inlined.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bda8f89b2c43fe9b21b225586f472b171956f1d7/proofs/oeis-a360209.R1.H2.lean#L17-L41
lemma chooseStep (L : List ℕ) {p : ℕ} (hp : p.Prime)
    (hs : p ∣ L.getD 0 0 + L.getD 1 0) (hx : ¬p ∣ L.getD 1 0) :
    0 < next L ∧ next L ∉ L ∧ 1 < (next L).gcd (L.getD 1 0 + L.getD 0 0) ∧
    (next L).gcd (L.getD 1 0) = 1 ∧ ∃ q : ℕ, q.Prime ∧ q ∣ next L + L.getD 0 0 ∧
      ¬q ∣ L.getD 0 0 := by
  have := Nat.lt_pow_self (n := L.sum + 1) hp.one_lt
  have hy := (hp.coprime_iff_not_dvd.2 fun h => hx ((Nat.dvd_add_right h).1 hs)).pow_left (L.sum + 1)
  obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd (show p ^ (L.sum + 1) + L.getD 0 0 ≠ 1 by omega)
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < m.gcd (L.getD 1 0 + L.getD 0 0) ∧
      m.gcd (L.getD 1 0) = 1 ∧ ∃ q : ℕ, q.Prime ∧ q ∣ m + L.getD 0 0 ∧ ¬q ∣ L.getD 0 0})
    ⟨_, by omega, fun h => by have := L.le_sum_of_mem h; omega,
      hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
        (Nat.dvd_gcd (dvd_pow_self p (by omega)) (by rwa [add_comm]))),
      (hp.coprime_iff_not_dvd.2 hx).pow_left _, q, hq, hqs,
      fun d => hq.not_dvd_one (Nat.coprime_add_self_left.2 hy ▸ Nat.dvd_gcd hqs d)⟩

lemma validStep (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
    1 < (next (terms k)).gcd ((terms k).getD 1 0 + (terms k).getD 0 0) ∧
    (next (terms k)).gcd ((terms k).getD 1 0) = 1 ∧
    ∃ q : ℕ, q.Prime ∧ q ∣ next (terms k) + (terms k).getD 0 0 ∧ ¬q ∣ (terms k).getD 0 0 := by
  induction k with
  | zero => exact chooseStep _ Nat.prime_three (by decide) (by decide)
  | succ k ih =>
    obtain ⟨_, hq, hs, hn⟩ := ih.2.2.2.2
    exact chooseStep _ hq hs hn

lemma fresh : OMA.R_oeis_a360209_R1.H2 := by
  exact fun k => ⟨(validStep k).1, (validStep k).2.1⟩

lemma pos (n : ℕ) : 0 < a n := by
  rcases lt_or_ge n 3 with h | h
  · interval_cases n <;> simp [a, terms]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [a_add_three]
    exact (fresh k).1

lemma newest (n : ℕ) : (terms n).getD 0 0 = a (n+2) := by
  cases n with
  | zero => exact a_two.symm
  | succ n => exact (a_add_three n).symm

lemma previous (n : ℕ) : (terms n).getD 1 0 = a (n+1) := by
  cases n with
  | zero => exact a_one.symm
  | succ n => exact newest n

lemma skip (n : ℕ) : (a (n+1)).Coprime (a (n+3)) := by
  rw [a_add_three, ← previous, Nat.coprime_comm]
  exact (validStep n).2.2.2.1

lemma force (m n : ℕ) (hm : 0 < m) (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (hs : 1 < Nat.gcd m (a (n+1) + a (n+2))) (hx : m.Coprime (a (n+1)))
    (hw : ∃ p : ℕ, p.Prime ∧ p ∣ m + a (n+2) ∧ ¬ p ∣ a (n+2)) : a (n+3) < m := by
  have hmem : m ∉ terms n := by
    clear hs hx hw
    induction n with
    | zero =>
      have h1 := hmiss 1 (by decide)
      have h2 := hmiss 2 (by decide)
      rw [a_one] at h1
      rw [a_two] at h2
      simp [terms, h1.symm, h2.symm]
    | succ n ih =>
      rw [terms, ← a_add_three]
      intro h
      exact (List.mem_cons.mp h).elim (hmiss (n+3) (by omega)).symm ih
  refine lt_of_le_of_ne ?_ (hmiss _ (by omega))
  rw [a_add_three, next]
  apply Nat.sInf_le
  rw [← previous n] at hs hx
  rw [← newest n] at hs hw
  exact ⟨hm, hmem, hs, hx, hw⟩

lemma oddPair (n : ℕ) :
    ∃ i : ℕ, n ≤ i ∧ i < n+4 ∧ Odd (a (i+1)) ∧ Odd (a (i+2)) := by
  have alt (k : ℕ) : Odd (a (k+1)) ∨ Odd (a (k+3)) := by
    by_contra! bad
    obtain ⟨h₁, h₂⟩ := bad
    have he₁ : 2 ∣ a (k+1) := even_iff_two_dvd.mp (by simpa using h₁)
    have he₂ : 2 ∣ a (k+3) := even_iff_two_dvd.mp (by simpa using h₂)
    have h := Nat.dvd_gcd he₁ he₂
    rw [(skip k)] at h
    exact Nat.prime_two.not_dvd_one h
  rcases alt (n+1) with left | right
  · rcases alt n with lo | mid
    · exact ⟨n, le_rfl, by omega, lo, left⟩
    · exact ⟨n+1, by omega, by omega, left, mid⟩
  · rcases alt (n+2) with mid | hi
    · exact ⟨n+2, by omega, by omega, mid, right⟩
    · exact ⟨n+3, by omega, by omega, right, hi⟩

lemma dyadicStep (d n : ℕ) (hd : 0 < d) (hx : Odd (a (n+1))) (hy : Odd (a (n+2)))
    (hmiss : ∀ i : ℕ, 1 ≤ i → i ≤ n+2 → a i ≠ 2^d) : a (n+3) ≤ 2^d := by
  have hm : 2^d ∉ terms n := by
    clear hx hy
    induction n with
    | zero =>
      have h₁ := hmiss 1 (by decide) (by decide)
      have h₂ := hmiss 2 (by decide) (by decide)
      rw [a_one] at h₁
      rw [a_two] at h₂
      simp only [terms, List.mem_cons, List.not_mem_nil, h₁.symm, h₂.symm, or_self, not_false_eq_true]
    | succ n ih =>
      rw [terms, ← a_add_three]
      intro h
      exact (List.mem_cons.mp h).elim (hmiss (n+3) (by omega) (by omega)).symm
        (ih (fun i hi hu => hmiss i hi (by omega)))
  have hs : 1 < Nat.gcd (2^d) (a (n+1) + a (n+2)) :=
    Nat.prime_two.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity))
      (Nat.dvd_gcd (dvd_pow_self 2 hd.ne') (even_iff_two_dvd.mp (hx.add_odd hy))))
  have hcp := hy.coprime_two_left.pow_left d
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd
    (show 2^d + a (n+2) ≠ 1 by
      have hp := pos (n+2)
      have hpow : 0 < (2:ℕ)^d := by positivity
      omega)
  have hn : ¬p ∣ a (n+2) := fun dvd => hp.not_dvd_one
    (Nat.coprime_add_self_left.2 hcp ▸ Nat.dvd_gcd hpdiv dvd)
  have hg := hx.coprime_two_left.pow_left d
  rw [a_add_three, next]
  apply Nat.sInf_le
  rw [← previous n] at hs hg
  rw [← newest n] at hs hpdiv hn
  exact ⟨by positivity, hm, hs, hg, p, hp, hpdiv, hn⟩

lemma dyadic (d : ℕ) (hd : 0 < d) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4 * 2^d + 2 ∧ a n = 2^d := by
  by_contra! missed
  choose f flo fhi fx fy using fun q : ℕ => oddPair (4*q)
  have small (q : ℕ) (hq : q < 2^d) : a (f q+3) < 2^d := by
    have hb := fhi q
    have hs := dyadicStep d (f q) hd (fx q) (fy q)
      (fun t ht hu => missed t ht (by omega))
    exact lt_of_le_of_ne hs (missed _ (by omega) (by omega))
  have card : (Finset.range (2^d)).card ≤ (Finset.Ico 1 (2^d)).card := by
    apply Finset.card_le_card_of_injOn (fun q => a (f q+3))
    · intro q hq
      exact Finset.mem_Ico.mpr ⟨pos _, small q (Finset.mem_range.mp hq)⟩
    · intro q _ t _ eq
      have lq := flo q
      have hq := fhi q
      have lt' := flo t
      have ht := fhi t
      rcases lt_trichotomy q t with h | h | h
      · exact (ne_of_lt fresh (f q+3) (f t+3) (by omega) (by omega) eq).elim
      · exact h
      · exact (ne_of_lt fresh (f t+3) (f q+3) (by omega) (by omega) eq.symm).elim
  rw [Finset.card_range, Nat.card_Ico] at card
  have : 0 < (2:ℕ)^d := by positivity
  omega


open Finset

lemma smooth_bound (S : Finset ℕ) (m L : ℕ) (hm : 1 < m)
    (hs : ∀ y ∈ S, y + m < 2^L ∧ (y+m).primeFactors ⊂ m.primeFactors) :
    S.card ≤ m.primeFactors.card * L^(m.primeFactors.card-1) := by
  classical
  let T (p : ℕ) := S.filter (fun y => p ∉ (y+m).primeFactors)
  have cover : S ⊆ m.primeFactors.biUnion T := by
    intro y hy
    have h := (hs y hy).2
    obtain ⟨p, hp, hp'⟩ := (ssubset_iff_of_subset h.1).mp h
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hy, hp'⟩⟩
  have bound (p : ℕ) (hp : p ∈ m.primeFactors) :
      (T p).card ≤ L^(m.primeFactors.card-1) := by
    let P := m.primeFactors.erase p
    have digits (y : ↥(T p)) (q : ↥P) : (y.val+m).factorization q.val < L := by
      have hq := Nat.prime_of_mem_primeFactors (mem_erase.mp q.property).2
      have hlt := (hs y.val (mem_filter.mp y.property).1).1
      by_contra! h
      have hd : q.val ^ L ∣ y.val + m :=
        (hq.pow_dvd_iff_le_factorization (by omega)).mpr h
      exact (not_le_of_gt hlt) ((Nat.pow_le_pow_left hq.two_le L).trans
        (Nat.le_of_dvd (by omega) hd))
    let f : ↥(T p) → ↥P → Fin L := fun y q =>
      ⟨(y.val+m).factorization q.val, digits y q⟩
    have zero_out (y : ↥(T p)) (q : ℕ) (hq : q ∉ P) :
        (y.val+m).factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      intro h
      have hy := mem_filter.mp y.property
      apply hq
      exact mem_erase.mpr ⟨fun he => hy.2 (he ▸ h), (hs y.val hy.1).2.1 h⟩
    have inj : Function.Injective f := by
      intro y z he
      apply Subtype.ext
      apply Nat.add_right_cancel (m := m)
      apply Nat.eq_of_factorization_eq (by omega) (by omega)
      intro q
      by_cases hq : q ∈ P
      · exact congrArg Fin.val (congrFun he ⟨q,hq⟩)
      · rw [zero_out y q hq, zero_out z q hq]
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, P,
      card_erase_of_mem hp] using Fintype.card_le_of_injective f inj
  calc
    S.card ≤ (m.primeFactors.biUnion T).card := card_le_card cover
    _ ≤ ∑ p ∈ m.primeFactors, (T p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ m.primeFactors, L^(m.primeFactors.card-1) := sum_le_sum bound
    _ = _ := by simp




/-- Each offset needs a prime power larger than the window. Distinct
offsets cannot use powers of the same prime. -/
lemma simultaneous (M P : Finset ℕ) (B y : ℕ)
    (hM : ∀ m ∈ M, 0 < m ∧ m ≤ B ∧ (y+m).primeFactors ⊆ P)
    (hy : B^P.card < y) : M.card ≤ P.card := by
  have witness : ∀ m ∈ M, ∃ p k : ℕ, p ∈ P ∧ B < p^k ∧ p^k ∣ y+m := by
    intro m hm
    obtain ⟨hpos, hb, hsub⟩ := hM m hm
    have hn : y+m ≠ 0 := by omega
    by_contra! h
    have small : ∀ p ∈ (y+m).primeFactors, p ^ (y+m).factorization p ≤ B := by
      intro p hp
      have hd := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn).2
        (le_refl ((y+m).factorization p))
      by_contra! hbig
      exact h p _ (hsub hp) hbig hd
    have bound : y+m ≤ B^P.card := calc
      _ = ∏ p ∈ (y+m).primeFactors, p ^ (y+m).factorization p :=
        Nat.prod_primeFactors_pow_factorization hn
      _ ≤ B ^ (y+m).primeFactors.card := Finset.prod_le_pow_card _ _ _ small
      _ ≤ B ^ P.card :=
        Nat.pow_le_pow_right (hpos.trans_le hb) (Finset.card_le_card hsub)
    omega
  choose! p k hp hlarge hd using witness
  refine Finset.card_le_card_of_injOn p (fun m hm => hp m hm) ?_
  intro i hi j hj he
  have hi' := (hM i hi).2.1
  have hj' := (hM j hj).2.1
  let d := p i ^ min (k i) (k j)
  have hdi : d ∣ y+i := dvd_trans (pow_dvd_pow _ (min_le_left _ _)) (hd i hi)
  have hdj : d ∣ y+j := by
    unfold d
    rw [he]
    exact dvd_trans (pow_dvd_pow _ (min_le_right _ _)) (hd j hj)
  have hbig : B < d := by
    unfold d
    rcases le_total (k i) (k j) with h | h
    · rw [min_eq_left h]
      exact hlarge i hi
    · rw [min_eq_right h, he]
      exact hlarge j hj
  rcases lt_trichotomy i j with h | h | h
  · have := Nat.le_of_dvd (show 0 < y+j-(y+i) by omega) (Nat.dvd_sub hdj hdi)
    omega
  · exact h
  · have := Nat.le_of_dvd (show 0 < y+i-(y+j) by omega) (Nat.dvd_sub hdi hdj)
    omega

/-- At an eligible pair, a missed value with a large successor can be
    blocked only by the final condition. Its sum with y then loses
    every active prime, and has no prime factors outside the support. -/
lemma blocked (m n p : ℕ) (hm : 1 < m) (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (hx : ∀ q ∈ m.primeFactors, ¬ q ∣ a (n+1))
    (hp : p ∈ m.primeFactors) (hs : p ∣ a (n+1) + a (n+2))
    (hz : m ≤ a (n+3)) :
    (a (n+2)+m).primeFactors ⊆ m.primeFactors.erase p := by
  obtain ⟨hpr,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have co : m.Coprime (a (n+1)) :=
    Nat.coprime_of_dvd (fun q hq hqm => hx q (Nat.mem_primeFactors.mpr ⟨hq,hqm,hn⟩))
  have hg : 1 < Nat.gcd m (a (n+1)+a (n+2)) :=
    hpr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd hd hs))
  intro q hq
  obtain ⟨hprime,hsum,_⟩ := Nat.mem_primeFactors.mp hq
  have hy : q ∣ a (n+2) := by
    by_contra h
    exact hz.not_gt (force m n (by omega) hmiss hg co
      ⟨q,hprime,by rwa [Nat.add_comm],h⟩)
  have hqm := (Nat.dvd_add_right hy).mp hsum
  have hne : q ≠ p := by
    rintro rfl
    exact hx _ hp ((Nat.dvd_add_left hy).mp hs)
  exact Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨hprime,hqm,hn⟩⟩

lemma inject_shift (d : ℕ) (hd : 0 < d) : Function.Injective (fun n => a (n+d)) := by
  intro i j heq
  change a (i+d) = a (j+d) at heq
  rcases lt_trichotomy i j with h | h | h
  · exact (ne_of_lt fresh (i+d) (j+d) (by omega) (by omega) heq).elim
  · exact h
  · exact (ne_of_lt fresh (j+d) (i+d) (by omega) (by omega) heq.symm).elim

/-- If m is omitted, the number of relevant pairs with second term
    below 2^L is bounded by a polynomial in L. -/
lemma sparse (m L : ℕ) (hm : 1 < m) (hl : m ≤ 2^L)
    (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (S : Finset ℕ) (hs : ∀ n ∈ S, a (n+2) < 2^L ∧
      (∀ q ∈ m.primeFactors, ¬ q ∣ a (n+1)) ∧
      ∃ p ∈ m.primeFactors, p ∣ a (n+1) + a (n+2)) :
    S.card ≤ m + m.primeFactors.card * (L+1)^(m.primeFactors.card-1) := by
  let T := S.filter (fun n => a (n+3) < m)
  let U := S.filter (fun n => ¬ a (n+3) < m)
  have ht : T.card ≤ m := by
    have sub : T.image (fun n => a (n+3)) ⊆ Finset.range m := by
      intro z hz
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    simpa only [Finset.card_image_of_injective T (inject_shift 3 (by decide)),
      Finset.card_range] using Finset.card_le_card sub
  have hu := smooth_bound (U.image (fun n => a (n+2))) m (L+1) hm (by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hh,hz⟩ := Finset.mem_filter.mp hn
    obtain ⟨hy,hx,p,hp,hps⟩ := hs n hh
    have sub := blocked m n p hm hmiss hx hp hps (by omega)
    refine ⟨by rw [pow_succ]; omega, sub.trans (Finset.erase_subset _ _), ?_⟩
    intro rev
    exact Finset.notMem_erase p _ (sub (rev hp)))
  rw [Finset.card_image_of_injective U (inject_shift 2 (by decide))] at hu
  have he : T.card + U.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun n => a (n+3) < m)
  exact he ▸ Nat.add_le_add ht hu

lemma escape (d B : ℕ) (hd : 0 < d) : ∃ N : ℕ, ∀ n ≥ N, B ≤ a (n+d) :=
  Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp (inject_shift d hd).nat_tendsto_atTop B)

/-- Repeated eligibility with the same prime support leaves at most
    one fewer permanent omissions than there are primes in that support.
    The common active prime may vary from one visit to the next. -/
lemma deficit (P M : Finset ℕ)
    (hr : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (∀ q ∈ P, ¬ q ∣ a (n+1)) ∧
      ∃ p ∈ P, p ∣ a (n+1) + a (n+2))
    (hM : ∀ m ∈ M, 1 < m ∧ m.primeFactors = P ∧ ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    M.card < P.card := by
  let B := M.sum id
  obtain ⟨N,hN⟩ := escape 2 (B^(P.card-1)+1) (by decide)
  obtain ⟨K,hK⟩ := escape 3 B (by decide)
  obtain ⟨n,hn,hx,p,hp,hs⟩ := hr (N+K)
  have he := Finset.card_erase_of_mem hp
  have bound : M.card ≤ (P.erase p).card := by
    apply simultaneous M (P.erase p) B (a (n+2))
    · intro m hm
      obtain ⟨hpos,heq,hmiss⟩ := hM m hm
      have hb : m ≤ B := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm
      refine ⟨by omega,hb,?_⟩
      rw [← heq]
      exact blocked m n p hpos hmiss (by rwa [heq]) (by rwa [heq]) hs
        (hb.trans (hK n (by omega)))
    · rw [he]
      exact hN n (by omega)
  have := Finset.card_pos.mpr ⟨p,hp⟩
  omega

/-- A narrow window of second terms forces a hit. Width is measured
    in values, and the indices need not be close together. -/
lemma window (m p Y B : ℕ) (S : Finset ℕ) (hm : 1 < m)
    (hp : p ∈ m.primeFactors) (hy : B^(m.primeFactors.card-1) ≤ Y)
    (hc : m.primeFactors.card ≤ S.card)
    (hs : ∀ n ∈ S, Y ≤ a (n+2) ∧ a (n+2) < Y+B ∧
      (∀ q ∈ m.primeFactors, ¬ q ∣ a (n+1)) ∧
      p ∣ a (n+1) + a (n+2) ∧ m ≤ a (n+3)) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  by_contra! hmiss
  let f := fun n : ℕ => a (n+2) + 1 - Y
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj he
    have hi' := (hs i hi).1
    have hj' := (hs j hj).1
    apply inject_shift 2 (by decide)
    change a (i+2) = a (j+2)
    dsimp [f] at he
    omega
  have he := Finset.card_erase_of_mem hp
  have ht := simultaneous (S.image f) (m.primeFactors.erase p) B (Y+m-1) (by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hlo,hhi,hx,hdiv,hz⟩ := hs n hn
    dsimp [f]
    refine ⟨by omega, by omega, ?_⟩
    rw [show Y+m-1+(a (n+2)+1-Y) = a (n+2)+m by omega]
    exact blocked m n p hm hmiss hx hp hdiv hz) (by rw [he]; omega)
  rw [Finset.card_image_of_injOn inj, he] at ht
  have := Finset.card_pos.mpr ⟨p,hp⟩
  omega

/-- The qualitative recurrence in deficit is equivalent to the occurrence
    of arbitrarily high powers of any one base with this support. -/
lemma powers_iff (m : ℕ) (hm : 1 < m) :
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (∀ q ∈ m.primeFactors, ¬ q ∣ a (n+1)) ∧
      ∃ p ∈ m.primeFactors, p ∣ a (n+1) + a (n+2)) ↔
    ∀ D : ℕ, ∃ d : ℕ, D < d ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = m^d := by
  constructor
  · intro hr D
    by_contra! bad
    let f := fun j : ℕ => m^(D+j+1)
    have hi : Function.Injective f := by
      intro i j he
      have heq : D+i+1 = D+j+1 := (pow_right_strictMono₀ hm).injective he
      omega
    have h := deficit m.primeFactors ((Finset.range m.primeFactors.card).image f) hr (by
      intro u hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨one_lt_pow₀ hm (by omega : D+j+1 ≠ 0), Nat.primeFactors_pow m (by omega),
        bad _ (by omega)⟩)
    rw [Finset.card_image_of_injective _ hi, Finset.card_range] at h
    exact lt_irrefl _ h
  · intro hit N
    obtain ⟨d,hd,i,_,he⟩ := hit ((Finset.range (N+3)).sup a)
    have hi : N+3 ≤ i := by
      by_contra! hl
      have hle := Finset.le_sup (f := a) (Finset.mem_range.mpr hl)
      have hh := Nat.lt_pow_self (n := d) hm
      omega
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n+3 := ⟨i-3,by omega⟩
    have hv := validStep n
    rw [← a_add_three, previous, newest, he] at hv
    refine ⟨n,by omega,?_,?_⟩
    · intro q hq hqx
      obtain ⟨hpr,hqm,_⟩ := Nat.mem_primeFactors.mp hq
      have dvd : q ∣ m^d := hqm.trans (dvd_pow_self m (by omega))
      exact hpr.not_dvd_one (hv.2.2.2.1 ▸ Nat.dvd_gcd dvd hqx)
    · obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hv.2.2.1.ne'
      have hpm := hp.dvd_of_dvd_pow (hg.trans (Nat.gcd_dvd_left _ _))
      exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpm,by omega⟩,
        hg.trans (Nat.gcd_dvd_right _ _)⟩

/-- Opposite nonzero residues recur at adjacent positions modulo each odd prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 →
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ¬ p ∣ a (n+1) ∧ p ∣ a (n+1) + a (n+2)

/-- For a support of size s ≥ 2, find s pairs with one common active prime
    and second values lying in an interval of width B beginning at Y ≥ B^(s-1).
    There is no condition on the value chosen after any pair. -/
def H2 : Prop := ∀ P : Finset ℕ, (∀ q ∈ P, Nat.Prime q) → 2 ≤ P.card →
  ∀ N : ℕ, ∃ (p Y B : ℕ) (S : Finset ℕ), p ∈ P ∧ B^(P.card-1) ≤ Y ∧ P.card ≤ S.card ∧
    ∀ n ∈ S, N ≤ n ∧ Y ≤ a (n+2) ∧ a (n+2) < Y+B ∧
      (∀ q ∈ P, ¬ q ∣ a (n+1)) ∧ p ∣ a (n+1) + a (n+2)

theorem main : H1 → H2 → OMA.R_oeis_a360209_R1_H1_R1.H2 := by
  intro h1 h2 m hm hne
  have hm' : 1 < m := by omega
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hne
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpm,show m ≠ 0 by omega⟩
  have hc := Finset.card_pos.mpr ⟨p,hmem⟩
  by_cases h : m.primeFactors.card = 1
  · obtain ⟨q,hq⟩ := Finset.card_eq_one.mp h
    have hqp : q = p := by simpa [hq,eq_comm] using hmem
    subst q
    by_cases he : p = 2
    · subst p
      have hpow := Nat.prod_primeFactors_pow_factorization (show m ≠ 0 by omega)
      rw [hq, Finset.prod_singleton] at hpow
      have hd : 0 < m.factorization 2 := by
        by_contra! hh
        rw [show m.factorization 2 = 0 by omega, pow_zero] at hpow
        exact hne hpow
      obtain ⟨n,hn,_,ht⟩ := dyadic _ hd
      exact ⟨n,hn,ht.trans hpow.symm⟩
    · by_contra! hmiss
      have hr : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (∀ q ∈ m.primeFactors, ¬ q ∣ a (n+1)) ∧
          ∃ q ∈ m.primeFactors, q ∣ a (n+1) + a (n+2) := by
        intro N
        obtain ⟨n,hn,hx,hs⟩ := h1 p hp he N
        exact ⟨n,hn,by simpa [hq] using hx,p,hmem,hs⟩
      have hh := deficit m.primeFactors {m} hr (by
        intro t ht
        obtain rfl := Finset.mem_singleton.mp ht
        exact ⟨hm',rfl,hmiss⟩)
      rw [Finset.card_singleton,h] at hh
      exact (lt_irrefl _ hh)
  · obtain ⟨N,hN⟩ := escape 3 m (by decide)
    obtain ⟨q,Y,B,S,hq,hy,hs,hw⟩ := h2 m.primeFactors
      (fun _ hv => (Nat.mem_primeFactors.mp hv).1) (by omega) N
    apply window m q Y B S hm' hq hy hs
    intro n hn
    obtain ⟨ht,hlo,hhi,hx,hd⟩ := hw n hn
    exact ⟨hlo,hhi,hx,hd,hN n ht⟩

end OMA.R_oeis_a360209_R1_H1_R1_H2_R1
