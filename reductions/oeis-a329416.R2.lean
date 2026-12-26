import OMAStatements.S_oeis_a329416

/-!
# A329416 via disjoint windows and a prime-counting bound

Eric Angelini and Jean-Marc Falcoz defined the sequence. M. F. Hasler
conjectured it is a permutation (https://oeis.org/A329416). The Lean
statement is due to Sudharsan Rajendiran.

A nine-term window with two prime pairs can accept any fresh m unless
some entry x gives a prime m+x. For disjoint windows these blocking primes
are distinct. Otherwise the greedy choice is at most m. This proves a
finite certificate for coverage of [1,B], without any equidistribution
assumption on the sums. The two remaining questions concern windows
with zero and two prime pairs respectively.

For the intermediate case we use the progression idea from the desk
note by @perturbedmuffin. At the least shift we need only primes congruent
to one modulo a factorial.
-/

-- Credit: @moussan
namespace OMA.R_oeis_a329416_R2

open OMA.S_oeis_a329416 Finset

/-- Only a nine-term window without prime pairs needs two new prime sums. -/
def H1 : Prop :=
  ∀ L : List ℕ, L.length = 9 → L.Nodup → primePairs L = 0 →
    ∀ B : ℕ, ∃ t > B, ((range L.length).filter fun i => (t + L.getD i 0).Prime).card = 2

/-- Pack disjoint windows of bounded values already containing both prime pairs.
The required surplus above the prime count is arbitrarily large. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ (X : ℕ) (S : Finset ℕ),
    B + ((range (X+B+1)).filter Nat.Prime).card < S.card ∧
    (∀ k ∈ S, primePairs ((terms k).take 9) = 2 ∧ ∀ x ∈ (terms k).take 9, x ≤ X) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → List.Disjoint ((terms i).take 9) ((terms j).take 9)

theorem one_hit (L : List ℕ) (hn : 0 < L.length) (nd : L.Nodup) (B : ℕ) :
    ∃ t > B, ((range L.length).filter fun i => (t + L.getD i 0).Prime).card = 1 := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range L.length) (fun j => L.getD j 0)
    ⟨0,mem_range.mpr hn⟩
  let b := L.getD i 0
  obtain ⟨p,hp,large,hp1⟩ := Nat.exists_prime_gt_modEq_one (B+b+2)
    (Nat.factorial_ne_zero (L.sum+1))
  refine ⟨p-b, by omega, ?_⟩
  suffices (range L.length).filter (fun j => (p-b + L.getD j 0).Prime) = {i} by
    rw [this, card_singleton]
  ext j
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hj,hprime⟩
    by_contra ne
    have v := mem_range.mp hj
    have u := mem_range.mp hi
    have hlt : b < L.getD j 0 := by
      refine lt_of_le_of_ne (hmin j hj) ?_
      unfold b
      rw [List.getD_eq_getElem _ 0 u, List.getD_eq_getElem _ 0 v]
      exact fun h => ne (nd.getElem_inj_iff.mp h).symm
    have bound : L.getD j 0 ≤ L.sum := by
      rw [List.getD_eq_getElem _ 0 v]
      exact List.le_sum_of_mem (List.getElem_mem v)
    let d := L.getD j 0 - b
    have hd : 0 < d := by unfold d; omega
    have hdv : d+1 ∣ (L.sum+1).factorial :=
      Nat.dvd_factorial (by omega) (by unfold d; omega)
    have hcon : p+d ≡ d+1 [MOD d+1] := by
      simpa only [add_comm 1 d] using (hp1.of_dvd hdv).add_right d
    have hdv' : d+1 ∣ p+d :=
      Nat.modEq_zero_iff_dvd.mp (hcon.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    rw [show p-b + L.getD j 0 = p+d by unfold d; omega] at hprime
    exact Nat.not_prime_of_dvd_of_lt hdv' (by omega) (by omega) hprime
  · rintro rfl
    exact ⟨hi, by change (p-b+b).Prime; rwa [Nat.sub_add_cancel (by omega)]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/330823
-- Adapted from @Zihanbubu's count_new, count_take and zero_case for A329416.
lemma count_new (L : List ℕ) (t : ℕ) :
    primePairs (t::L) = primePairs L +
      ((range L.length).filter fun i => (t + L.getD i 0).Prime).card := by
  have count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
    simp
  simp only [primePairs, count, sum_product, List.length_cons, sum_range_succ',
    Nat.not_lt_zero, false_and, if_false, add_zero, Nat.succ_lt_succ_iff,
    Nat.zero_lt_succ, true_and, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some]

lemma count_take (L : List ℕ) : primePairs (L.take 9) ≤ primePairs L := by
  apply card_le_card
  intro p hp
  simp only [mem_filter, mem_product, mem_range, List.length_take, lt_min_iff] at hp
  obtain ⟨⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩,lt,pr⟩ := hp
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi',mem_range.mpr hj'⟩,lt,?_⟩
  simpa [List.getD_eq_getElem?_getD,List.getElem?_take,hi,hj] using pr

lemma below_bound (L : List ℕ) {x : ℕ} (hx : x ∈ L) : x ≤ L.toFinset.sup id :=
  le_sup (f := id) (List.mem_toFinset.mpr hx)

lemma zero_case (L : List ℕ) (B : ℕ) :
    ∃ t : ℕ, B < t ∧ ((range L.length).filter fun i => (t + L.getD i 0).Prime).card = 0 := by
  let n := B + L.toFinset.sup id + 3
  have big := Nat.lt_factorial_self (n := n) (by unfold n; omega)
  refine ⟨n.factorial + 2, by unfold n at *; omega, ?_⟩
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨hr,pr⟩ := mem_filter.mp hi
  have h := mem_range.mp hr
  rw [List.getD_eq_getElem _ 0 h, add_assoc] at pr
  have hx := below_bound L (List.getElem_mem h)
  have hd := Nat.dvd_factorial (show 0 < 2 + L[i] by omega)
    (show 2 + L[i] ≤ n by unfold n; omega)
  exact Nat.not_prime_of_dvd_of_lt (dvd_add hd (dvd_refl _)) (by omega) (by omega) pr

-- The history induction and indexing adapt @Zihanbubu's argument in #330823.
-- We also need positivity and agreement on all nine initial positions.
lemma maintain (u : H1) (n : ℕ) :
    (terms n).length = 9 + n ∧ (terms n).Nodup ∧ primePairs ((terms n).take 9) ≤ 2 ∧
      ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    obtain ⟨hl,hnd,hc,hpos⟩ := ih
    let L := (terms n).take 9
    have len : L.length = 9 := by simp [L,hl]
    have nd : L.Nodup := hnd.take
    let B := (terms n).toFinset.sup id
    have ok : ∃ t : ℕ, B < t ∧
        ((range L.length).filter fun i => (t + L.getD i 0).Prime).card = 2 - primePairs L := by
      change primePairs L ≤ 2 at hc
      interval_cases e : primePairs L
      · exact u L len nd e B
      · exact one_hit L (by omega) nd B
      · exact zero_case L B
    obtain ⟨t,ht,hd⟩ := ok
    have ne : {x : ℕ | 0 < x ∧ x ∉ terms n ∧ primePairs (x :: L) = 2}.Nonempty := by
      refine ⟨t,by omega,fun h => ht.not_ge (below_bound _ h),?_⟩
      change primePairs L ≤ 2 at hc
      rw [count_new,hd,Nat.add_sub_of_le hc]
    have sel : 0 < OMA.S_oeis_a329416.next (terms n) ∧
        OMA.S_oeis_a329416.next (terms n) ∉ terms n ∧
        primePairs (OMA.S_oeis_a329416.next (terms n) :: L) = 2 := Nat.sInf_mem ne
    rw [terms]
    refine ⟨by simp [hl,add_assoc],List.nodup_cons.mpr ⟨sel.2.1,hnd⟩,?_,?_⟩
    · have h := count_take (OMA.S_oeis_a329416.next (terms n) :: L)
      rw [sel.2.2] at h
      simpa [L,List.take_take] using h
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact sel.1
      · exact hpos _ h

lemma fixed (u : H1) (i n k : ℕ) (hi : i < 9+n) (h : n ≤ k) :
    (terms k).reverse.getD i 0 = (terms n).reverse.getD i 0 := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have lt : i < (terms k).reverse.length := by
      rw [List.length_reverse,(maintain u k).1]
      omega
    rw [terms,List.reverse_cons]
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left lt] using ih

lemma stable (u : H1) (i n : ℕ) (h : i ≤ 9+n) :
    a i = (terms n).reverse.getD (i-1) 0 := by
  unfold a
  rcases le_total i n with hi|hi
  · exact (fixed u _ _ _ (by omega) hi).symm
  · exact fixed u _ _ _ (by omega) hi

lemma distinct (u : H1) : Set.InjOn a {n | 1 ≤ n} := by
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  obtain ⟨hl,hnd,_⟩ := maintain u (i+j)
  have ht : i - 1 < (terms (i+j)).reverse.length := by rw [List.length_reverse,hl]; omega
  have hs : j - 1 < (terms (i+j)).reverse.length := by rw [List.length_reverse,hl]; omega
  rw [stable u i (i+j) (by omega),stable u j (i+j) (by omega),
    List.getD_eq_getElem _ 0 ht,List.getD_eq_getElem _ 0 hs] at eq
  have hr : (terms (i+j)).reverse.Nodup := by simpa using hnd
  have := hr.getElem_inj_iff.mp eq
  omega

lemma value (u : H1) (k : ℕ) : a (k+10) = OMA.S_oeis_a329416.next (terms k) := by
  rw [stable u _ (k+1) (by omega),List.getD_reverse _ (by rw [(maintain u _).1]; omega)]
  rw [(maintain u _).1,show 9+(k+1)-1-(k+10-1)=0 by omega,terms]
  rfl

lemma maps (u : H1) : Set.MapsTo a {n | 1 ≤ n} {m | 1 ≤ m} := by
  intro i hi
  have lt : i-1 < (terms i).reverse.length := by
    rw [List.length_reverse,(maintain u i).1]
    omega
  unfold a
  rw [List.getD_eq_getElem _ _ lt]
  exact (maintain u i).2.2.2 _ (List.mem_reverse.mp (List.getElem_mem lt))

lemma seen (u : H1) {k m : ℕ} (h : m ∈ terms k) : ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h)
  have lt := hj
  rw [List.length_reverse,(maintain u k).1] at lt
  refine ⟨j+1,by omega,?_⟩
  rw [stable u _ k (by omega),Nat.add_sub_cancel,List.getD_eq_getElem _ _ hj,eq]

lemma blocked (u : H1) {k m : ℕ} (hm : 0 < m) (fresh : m ∉ terms k)
    (sat : primePairs ((terms k).take 9) = 2) (large : m < a (k+10)) :
    ∃ x ∈ (terms k).take 9, (m+x).Prime := by
  by_contra! h
  let L := (terms k).take 9
  have c : ((range L.length).filter fun i => (m+L.getD i 0).Prime).card = 0 := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨hr,pr⟩ := mem_filter.mp hi
    have lt := mem_range.mp hr
    rw [List.getD_eq_getElem _ _ lt] at pr
    exact h _ (List.getElem_mem lt) pr
  apply large.not_ge
  rw [value u]
  exact Nat.sInf_le (show m ∈ {x : ℕ | 0 < x ∧ x ∉ terms k ∧ primePairs (x :: L) = 2}
    from ⟨hm,fresh,by rw [count_new,c]; exact sat⟩)

/-- A finite certificate that every positive integer up to B occurs. -/
theorem coverage (u : H1) (B X : ℕ) (S : Finset ℕ)
    (packed : B + ((range (X+B+1)).filter Nat.Prime).card < S.card)
    (info : ∀ k ∈ S, primePairs ((terms k).take 9) = 2 ∧ ∀ x ∈ (terms k).take 9, x ≤ X)
    (disj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → List.Disjoint ((terms i).take 9) ((terms j).take 9))
    (m : ℕ) (hm : 0 < m) (mb : m ≤ B) : ∃ i, 1 ≤ i ∧ a i = m := by
  by_contra missing
  let A := S.filter fun k => a (k+10) ≤ B
  let C := S.filter fun k => ¬ a (k+10) ≤ B
  have part : A.card+C.card = S.card := card_filter_add_card_filter_not (fun k => a (k+10) ≤ B)
  have pos (k : ℕ) : 1 ≤ a (k+10) := maps u (show 1 ≤ k+10 by omega)
  have low : A.card ≤ (range B).card := by
    apply card_le_card_of_injOn (fun k => a (k+10)-1)
    · intro k hk
      have hle : a (k+10) ≤ B := (mem_filter.mp hk).2
      have := pos k
      exact mem_range.mpr (by dsimp only; omega)
    · intro i hi j hj eq
      change a (i+10)-1 = a (j+10)-1 at eq
      have := pos i
      have := pos j
      have e := distinct u (show 1 ≤ i+10 by omega) (show 1 ≤ j+10 by omega) (by omega)
      omega
  rw [card_range] at low
  have hit : ∀ k ∈ C, ∃ x ∈ (terms k).take 9, (m+x).Prime := by
    intro k hk
    obtain ⟨s,h⟩ := mem_filter.mp hk
    exact blocked u hm (fun he => missing (seen u he)) (info k s).1 (by omega)
  choose! x hx hp using hit
  have high : C.card ≤ ((range (X+B+1)).filter Nat.Prime).card := by
    apply card_le_card_of_injOn (fun k => m+x k)
    · intro k hk
      have le := (info k (mem_filter.mp hk).1).2 _ (hx k hk)
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp only; omega),hp k hk⟩
    · intro i hi j hj eq
      by_contra ne
      have dij := disj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
      have hv : x i = x j := Nat.add_left_cancel eq
      exact (List.disjoint_left.mp dij) (hx i hi) (hv.symm ▸ hx j hj)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329416.main := by
  intro u v
  refine ⟨maps u,distinct u,?_⟩
  intro m hm
  obtain ⟨X,S,pack,info,disj⟩ := v m
  exact coverage u m X S pack info disj m hm le_rfl

end OMA.R_oeis_a329416_R2
