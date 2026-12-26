import OMAReductions.R_oeis_a362889_R1

-- Reduction oeis-a362889.R1.H3.R1 of step oeis-a362889.R1.H3
-- Credit: @JuanARoig

namespace OMA.R_oeis_a362889_R1_H3_R1


open OMA.S_oeis_a362889 Finset

/- Consider a term p*r with p and r prime and p < r. In the next two
terms, every prime below r except possibly p is forced to occur. If
their largest prime stays below r and p is absent, the next base must
be p. The two exceptional events can be counted independently. The
constants below are sufficient bounds, with room for finite exceptions.
-/

-- Each fixed p occurs as the smaller factor of arbitrarily many semiprime terms.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    let S := fun N : ℕ => (range N).filter (fun n =>
      p ∣ a (n+3) ∧ p < a (n+3) / p ∧ Nat.Prime (a (n+3) / p))
    ∀ L : ℕ, ∃ N : ℕ, L ≤ (S N).card

-- Bound the frequency of a large prime in the following pair.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    let S := fun N : ℕ => (range N).filter (fun n =>
      p ∣ a (n+3) ∧ p < a (n+3) / p ∧ Nat.Prime (a (n+3) / p))
    ∃ C : ℕ, ∀ N : ℕ, 8 * ((S N).filter (fun n =>
      a (n+3) / p ≤ gpf (a (n+4) * a (n+5)))).card ≤ (S N).card + C

-- Separately bound repetitions of the smaller prime in the following pair.
def H3 : Prop :=
  ∀ p : ℕ, p.Prime →
    let S := fun N : ℕ => (range N).filter (fun n =>
      p ∣ a (n+3) ∧ p < a (n+3) / p ∧ Nat.Prime (a (n+3) / p))
    ∃ D : ℕ, ∀ N : ℕ, 4 * ((S N).filter (fun n =>
      p ∣ a (n+4) * a (n+5))).card ≤ 3 * (S N).card + D

-- Greedy choice argument adapted from @vadimloginov.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/proofs/oeis-a362889.R1.H2.lean (via LTS Wiki)
lemma fallback (x : ℕ) (h : missingProd x = 1) :
    (base x).Prime ∧ gpf x < base x ∧
    ∀ p : ℕ, p.Prime → gpf x < p → base x ≤ p := by
  unfold base
  rw [if_pos h]
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (gpf x + 1)
  have hn : {p : ℕ | p.Prime ∧ gpf x < p}.Nonempty := ⟨p, hprime, hp⟩
  exact ⟨(Nat.sInf_mem hn).1, (Nat.sInf_mem hn).2, fun _ ha hb => Nat.sInf_le ⟨ha, hb⟩⟩

lemma base_pos (x : ℕ) : 0 < base x := by
  by_cases h : missingProd x = 1
  · exact (fallback x h).1.pos
  rw [base, if_neg h]
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos

lemma chosen (l : List ℕ) :
    0 < OMA.S_oeis_a362889.next l ∧ OMA.S_oeis_a362889.next l ∉ l ∧ base (l.getD 1 0 * l.getD 0 0) ∣ OMA.S_oeis_a362889.next l := by
  have h : l.sum < base (l.getD 1 0 * l.getD 0 0) * (l.sum + 1) :=
    Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (base_pos _))
  have hs : Set.Nonempty {m : ℕ | 0 < m ∧ m ∉ l ∧ base (l.getD 1 0 * l.getD 0 0) ∣ m} :=
    ⟨base (l.getD 1 0 * l.getD 0 0) * (l.sum + 1), Nat.zero_lt_of_lt h,
      fun hm => h.not_ge (List.le_sum_of_mem hm), dvd_mul_right _ _⟩
  exact Nat.sInf_mem hs

lemma greedy (l : List ℕ) (m : ℕ) (hm : 0 < m) (hd : base (l.getD 1 0 * l.getD 0 0) ∣ m)
    (hlt : m < OMA.S_oeis_a362889.next l) : m ∈ l := by
  by_contra h
  exact hlt.not_ge (Nat.sInf_le (s := {n : ℕ | 0 < n ∧ n ∉ l ∧ base (l.getD 1 0 * l.getD 0 0) ∣ n}) ⟨hm,h,hd⟩)

lemma supply {x p : ℕ} (hp : p.Prime) (hlt : p < gpf x) (hn : ¬ p ∣ x) :
    p ∣ base x := by
  have hd : p ∣ missingProd x := dvd_prod_of_mem (fun n : ℕ => n)
    (mem_filter.mpr ⟨mem_range.mpr hlt,hp,hn⟩)
  have h : missingProd x ≠ 1 := fun e => hp.not_dvd_one (e ▸ hd)
  rwa [base, if_neg h]

lemma prime_bound {x p : ℕ} (hx : 0 < x) (hp : p.Prime) (hd : p ∣ x) :
    p ≤ gpf x :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp,hd,hx.ne'⟩)

lemma older {i j : ℕ} (h : i < j) : OMA.S_oeis_a362889.next (terms i) ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => rw [terms]; exact List.mem_cons_self
  | succ j _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih

lemma injective_picks : Function.Injective (fun n => OMA.S_oeis_a362889.next (terms n)) := by
  intro i j h
  change OMA.S_oeis_a362889.next (terms i) = OMA.S_oeis_a362889.next (terms j) at h
  rcases lt_trichotomy i j with e | e | e
  · exact ((chosen _).2.1 (h ▸ older e : OMA.S_oeis_a362889.next (terms j) ∈ terms j)).elim
  · exact e
  · exact ((chosen _).2.1 (h.symm ▸ older e : OMA.S_oeis_a362889.next (terms i) ∈ terms i)).elim

-- The reverse-index argument follows the H2 proof by @vadimloginov.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/proofs/oeis-a362889.R1.H2.lean (via LTS Wiki)
lemma size (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma same_index {i k j : ℕ} (hi : i < (terms k).length) (h : k ≤ j) :
    (terms j).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [terms, List.reverse_cons, List.getD_append, ih]
    rw [List.length_reverse, size]
    rw [size] at hi
    omega

lemma occurs {k m : ℕ} (hm : m ∈ terms k) : ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hm)
  have hi' : i < (terms k).length := by simpa only [List.length_reverse] using hi
  refine ⟨i+1, by omega, ?_⟩
  change (terms (i+1)).reverse.getD i 0 = m
  rw [← same_index (i := i) (k := i+1) (j := k+i+1) (by rw [size]; omega) (by omega),
    same_index hi' (by omega : k ≤ k+i+1), List.getD_eq_getElem _ _ hi, he]

lemma next_index (n : ℕ) : a (n+3) = OMA.S_oeis_a362889.next (terms n) := by
  change (terms (n+3)).reverse.getD (n+2) 0 = OMA.S_oeis_a362889.next (terms n)
  rw [same_index (k := n+1) (by rw [size]; omega) (by omega), terms,
    List.reverse_cons, List.getD_append_right]
  · rw [List.length_reverse, size, Nat.sub_self]
    rfl
  · rw [List.length_reverse, size]

/-- Every smaller prime apart from p is covered, and the larger ones up to the
maximum leave no other hole. This includes the next-prime fallback. -/
lemma unique_gap {x p : ℕ} (hp : p.Prime) (hn : ¬ p ∣ x)
    (hc : ∀ q : ℕ, q.Prime → q < max p (gpf x) → q ≠ p → q ∣ x) :
    base x = p := by
  have bound : ∀ q : ℕ, q.Prime → q < gpf x → ¬ q ∣ x → q = p := by
    intro q hq hlt hnd
    by_contra h
    exact hnd (hc q hq (hlt.trans_le (le_max_right _ _)) h)
  by_cases he : missingProd x = 1
  · obtain ⟨hb,hgt,hleast⟩ := fallback x he
    have hlow : gpf x < p := by
      by_contra! h
      rcases h.eq_or_lt with h1 | h1
      · have hne : x.primeFactors.Nonempty := by
          by_contra he'
          have hz : gpf x = 0 := by rw [gpf, not_nonempty_iff_eq_empty.mp he']; rfl
          exact hp.ne_zero (h1.trans hz)
        obtain ⟨q,hq,heq⟩ := Finset.exists_mem_eq_sup _ hne id
        have eq : p = q := h1.trans heq
        exact hn (eq.symm ▸ (Nat.mem_primeFactors.mp hq).2.1)
      · have hd : p ∣ missingProd x := dvd_prod_of_mem (fun n : ℕ => n)
          (mem_filter.mpr ⟨mem_range.mpr h1,hp,hn⟩)
        exact hp.not_dvd_one (he ▸ hd)
    by_contra hne
    have hlt := lt_of_le_of_ne (hleast p hp hlow) hne
    have hd := hc (base x) hb (hlt.trans_le (le_max_left _ _)) hne
    have hx : x ≠ 0 := fun h => hn (h.symm ▸ dvd_zero p)
    exact hgt.not_ge (prime_bound (Nat.pos_of_ne_zero hx) hb hd)
  · have hf : ((range (gpf x)).filter (fun q => q.Prime ∧ ¬ q ∣ x)).Nonempty := by
      by_contra h
      apply he
      rw [missingProd, not_nonempty_iff_eq_empty.mp h, Finset.prod_empty]
    obtain ⟨q,hq⟩ := hf
    obtain ⟨hlt, hprime, hnd⟩ := mem_filter.mp hq
    have eq := bound q hprime (mem_range.mp hlt) hnd
    subst q
    rw [base, if_neg he, missingProd]
    apply Finset.prod_eq_single_of_mem p hq
    intro q hq' hne
    obtain ⟨hlt', hp', hn'⟩ := mem_filter.mp hq'
    exact (hne (bound q hp' (mem_range.mp hlt') hn')).elim


lemma supplies_next (n : ℕ) : base (a (n+3) * a (n+4)) ∣ a (n+5) := by
  rw [next_index n, next_index (n+1), next_index (n+2)]
  exact (chosen (terms (n+2))).2.2

lemma positive (n : ℕ) : 0 < a (n+3) := by
  rw [next_index]
  exact (chosen _).1

lemma force (n p : ℕ) (hp : p.Prime) (hd : p ∣ a (n+3))
    (hlt : p < a (n+3) / p) (hr : Nat.Prime (a (n+3) / p))
    (hsmall : gpf (a (n+4) * a (n+5)) < a (n+3) / p)
    (hmiss : ¬p ∣ a (n+4) * a (n+5)) :
    base (a (n+4) * a (n+5)) = p := by
  have he : a (n+3) = p * (a (n+3) / p) := (Nat.mul_div_cancel' hd).symm
  have hb := supplies_next n
  have hrx : a (n+3) / p ∣ a (n+3) :=
    dvd_of_mul_left_eq _ he.symm
  have hbig := prime_bound (Nat.mul_pos (positive n) (positive (n+1))) hr
    (dvd_mul_of_dvd_left hrx (a (n+4)))
  apply unique_gap hp hmiss
  intro q hq hlow hne
  have hqr : q < a (n+3) / p := hlow.trans (max_lt hlt hsmall)
  by_cases hy : q ∣ a (n+4)
  · exact dvd_mul_of_dvd_left hy _
  have hx : ¬ q ∣ a (n+3) := by
    intro h
    rw [he] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact hne (((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one)
    · exact hqr.ne (((Nat.dvd_prime hr).mp h).resolve_left hq.ne_one)
  have hxy := mt hq.dvd_mul.mp (not_or.mpr ⟨hx,hy⟩)
  exact dvd_mul_of_dvd_right ((supply hq (hqr.trans_le hbig) hxy).trans hb) _

lemma select_index (h₁ : H1) (h₂ : H2) (h₃ : H3) (p : ℕ) (hp : p.Prime) (L : ℕ) :
    ∃ n : ℕ, L < n ∧ base (a (n+4) * a (n+5)) = p := by
  let S := fun N : ℕ => (range N).filter (fun n =>
    p ∣ a (n+3) ∧ p < a (n+3) / p ∧ Nat.Prime (a (n+3) / p))
  obtain ⟨C,hC⟩ := h₂ p hp
  obtain ⟨D,hD⟩ := h₃ p hp
  obtain ⟨N,hN⟩ := h₁ p hp (8*(L+1) + C + 2*D + 1)
  let B := (S N).filter (fun n => a (n+3) / p ≤ gpf (a (n+4) * a (n+5)))
  let E := (S N).filter (fun n => p ∣ a (n+4) * a (n+5))
  have hb : 8*B.card ≤ (S N).card + C := hC N
  have he : 4*E.card ≤ 3*(S N).card + D := hD N
  change 8*(L+1) + C + 2*D + 1 ≤ (S N).card at hN
  by_contra! h
  have sub : S N ⊆ range (L+1) ∪ (B ∪ E) := by
    intro n hn
    by_cases hL : n ≤ L
    · exact mem_union_left _ (mem_range.mpr (by omega))
    apply mem_union_right
    by_cases hB : a (n+3) / p ≤ gpf (a (n+4) * a (n+5))
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hB⟩)
    by_cases hE : p ∣ a (n+4) * a (n+5)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,hE⟩)
    obtain ⟨_,hd,hl,hr⟩ := mem_filter.mp hn
    exact (h n (by omega) (force n p hp hd hl hr (lt_of_not_ge hB) hE)).elim
  have hbound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hbound
  have hu := card_union_le B E
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a362889_R1.H3 := by
  intro h₁ h₂ h₃ m hm
  change 1 ≤ m at hm
  change ∃ i : ℕ, 1 ≤ i ∧ a i = m
  by_cases he : m = 1
  · exact occurs (k := 0) (by simp [terms, he])
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  obtain ⟨L,hL⟩ := ((Set.finite_Iic m).preimage injective_picks.injOn).bddAbove
  obtain ⟨n,hn,hb⟩ := select_index h₁ h₂ h₃ p hp L
  have hlt : m < OMA.S_oeis_a362889.next (terms (n+3)) := by
    by_contra! hle
    have hsmall : n+3 ≤ L := hL (show n+3 ∈
      (fun j => OMA.S_oeis_a362889.next (terms j)) ⁻¹' Set.Iic m from hle)
    omega
  rw [next_index (n+1), next_index (n+2)] at hb
  apply occurs (k := n+3)
  apply greedy _ _ hm _ hlt
  rw [← hb] at hd
  exact hd

end OMA.R_oeis_a362889_R1_H3_R1
