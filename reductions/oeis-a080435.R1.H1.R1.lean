import OMAReductions.R_oeis_a080435_R1

-- Reduction oeis-a080435.R1.H1.R1 of step oeis-a080435.R1.H1
-- Credit: @MonMothma1ABY

/-!
For a greedy prefix of A080435, the positive holes before the next term
are exactly the distinct prime-sum differences in that range. Each hole
of one parity costs two distinct indices of the other parity. This gives
necessary growth rates for both parity counts and both difference sets. The two remaining
questions are whether that rate holds and whether, subject to it, the
differences cover enough distinct values. Together they are equivalent
to the growth step, which is itself only sufficient for the OEIS problem.
-/

namespace OMA.R_oeis_a080435_R1_H1_R1
open OMA.S_oeis_a080435 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA080435 a → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ b : ℕ, b < 2 →
      let S := (Icc 1 n).filter fun i => a i % 2 = b
      let P := (S ×ˢ S).filter fun p => p.1 < p.2
      let D := P.image fun p => a p.2 - a p.1
      (n+1)^3 ≤ (2 * D.card + 2)^2

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA080435 a → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∀ b : ℕ, b < 2 →
      let S := (Icc 1 n).filter fun i => a i % 2 = b
      let P := (S ×ˢ S).filter fun p => p.1 < p.2
      let D := P.image fun p => a p.2 - a p.1
      (n+1)^3 ≤ (2 * D.card + 2)^2) →
    ∀ x : ℕ, x^2 < (n+1)^5 →
      x ≤ n + ((Icc 1 x).filter fun k =>
        ∃ t ∈ Icc 1 n, ∃ i ∈ Icc 1 n, ∃ j ∈ Icc 1 n,
          t < i ∧ i < j ∧ (a i + a j).Prime ∧ k + a t = a i + a j).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a080435.R1.lean (via LTS Wiki)
-- Credit: @vmancier
lemma strict_a {a : ℕ → ℕ} (ha : IsA080435 a) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) : a i < a j := by
  induction j with
  | zero => omega
  | succ m ih =>
    have hstep : a m < a (m + 1) := by
      have h := (ha.2 (m + 1) (by omega)).1
      simpa using h
    by_cases h : i = m
    · subst h
      exact hstep
    · exact lt_trans (ih (by omega)) hstep

/-- A skipped candidate collides with an old prime sum, with all three
old indices distinct and in the indicated order. -/
lemma gap_triple {a : ℕ → ℕ} (ha : IsA080435 a) {m k : ℕ} (hm : 2 ≤ m)
    (hlo : a (m-1) < k) (hhi : k < a m) :
    ∃ t i j : ℕ, 1 ≤ t ∧ t < i ∧ i < j ∧ j < m ∧
      (a i + a j).Prime ∧ k + a t = a i + a j := by
  let b := Function.update a m k
  have hold {i : ℕ} (hi : i < m) : b i = a i := Function.update_of_ne hi.ne _ _
  have hend : b m = k := Function.update_self _ _ _
  have hlt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) : b i < b j := by
    rw [hold (hij.trans_le hj)]
    rcases hj.lt_or_eq with hj | heq
    · rw [hold hj]
      exact strict_a ha hi hij
    · rw [heq, hend]
      rcases (show i ≤ m - 1 by omega).lt_or_eq with h | h
      · exact (strict_a ha hi h).trans hlo
      · rwa [h]
  by_contra hnone
  have cross {t i j : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) (hi : 1 ≤ i) (hij : i ≤ j)
      (hj : j < m) (hp : (a i + a j).Prime) (he : b t + k = a i + a j) : False := by
    have hjk := hlt (hi.trans hij) hj le_rfl
    rw [hold hj, hend] at hjk
    have hti : t < i := by
      have hbi : b t < b i := by rw [hold (hij.trans_lt hj)]; omega
      rcases lt_trichotomy t i with h | rfl | h
      · exact h
      · exact (lt_irrefl _ hbi).elim
      · exact ((hlt hi h htm).not_ge hbi.le).elim
    have hij' : i < j := by
      rcases hij.lt_or_eq with h | rfl
      · exact h
      · have hai := strict_a ha (i := 1) (j := i) (by decide) (by omega)
        rw [ha.1] at hai
        have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
          ⟨a i, (two_mul _).symm⟩
        omega
    rw [hold (by omega : t < m), add_comm] at he
    exact hnone ⟨t, i, j, ht, hti, hij', hj, hp, he⟩
  apply (ha.2 m hm).2.2 k hlo hhi
  change IsValidPrefix b m
  intro i j u v hi hij hj hu huv hv hp he
  rcases hj.lt_or_eq with hj | rfl
  · rw [hold (hij.trans_lt hj), hold hj] at hp he
    rcases hv.lt_or_eq with hv | rfl
    · rw [hold (huv.trans_lt hv), hold hv] at he
      exact (ha.2 m hm).2.1 i j u v hi hij hj.le hu huv hv.le hp he
    · rw [hend] at he
      exact (cross hu huv hi hij hj hp he.symm).elim
  · rw [hend] at hp he
    rcases hv.lt_or_eq with hv | rfl
    · rw [hold (huv.trans_lt hv), hold hv] at he
      exact (cross hi hij hu huv hv (he ▸ hp) he).elim
    · refine ⟨?_, rfl⟩
      rcases lt_trichotomy i u with h | h | h
      · have := hlt hi h huv
        omega
      · exact h
      · have := hlt hu h hij
        omega

/-- A collision with an earlier prime sum excludes a value at every index. -/
lemma forbidden {a : ℕ → ℕ} (ha : IsA080435 a) {t i j l : ℕ}
    (ht : 1 ≤ t) (hti : t < i) (hij : i < j) (hp : (a i + a j).Prime)
    (hl : 1 ≤ l) : a i + a j - a t ≠ a l := by
  intro he
  have hlt := strict_a ha ht hti
  have heq : a i + a j = a t + a l := by omega
  have hjl : j < l := by
    rcases lt_trichotomy l j with h | rfl | h
    · have := strict_a ha hl h
      omega
    · omega
    · exact h
  have hv := (ha.2 l (by omega)).2.1 i j t l (by omega) hij.le hjl.le
    ht (by omega) le_rfl hp heq
  exact hti.ne hv.1.symm

/-- Find the first term reaching k and apply the gap lemma there. -/
lemma triple_of_skip {a : ℕ → ℕ} (ha : IsA080435 a) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ a n) (hn : 1 ≤ n)
    (hmiss : ∀ l, 1 ≤ l → l ≤ n → a l ≠ k) :
    ∃ t i j : ℕ, 1 ≤ t ∧ t < i ∧ i < j ∧ j < n ∧
      (a i + a j).Prime ∧ k + a t = a i + a j := by
  have hx : ∃ m : ℕ, 1 ≤ m ∧ k ≤ a m := ⟨n, hn, hkn⟩
  let m := Nat.find hx
  have hmn : m ≤ n := Nat.find_min' hx ⟨hn, hkn⟩
  obtain ⟨hm1, hkm⟩ : 1 ≤ m ∧ k ≤ a m := Nat.find_spec hx
  have hhi : k < a m := hkm.lt_of_ne (hmiss m hm1 hmn).symm
  have hm : 2 ≤ m := by
    by_contra! h
    rw [show m = 1 by omega, ha.1] at hhi
    omega
  have hlo : a (m - 1) < k := by
    by_contra! h
    exact Nat.find_min hx (show m - 1 < m by omega) ⟨by omega, h⟩
  obtain ⟨t, i, j, ht, hti, hij, hj, hp, he⟩ := gap_triple ha hm hlo hhi
  exact ⟨t, i, j, ht, hti, hij, hj.trans_le hmn, hp, he⟩


lemma ordered_pairs_bound (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter (fun p => p.1 < p.2)).card + S.card = S.card ^ 2 := by
  rw [Finset.card_product_filter_lt]
  cases S.card with
  | zero => decide
  | succ n =>
    rw [Nat.mul_comm 2, ← Nat.add_one_mul_choose_eq n 1, Nat.choose_one_right]
    ring


/-- Each skipped number of parity opposite to b needs two distinct
indices of parity b and one of the other parity. -/
lemma parity_capacity {a : ℕ → ℕ} (ha : IsA080435 a) (n b x : ℕ)
    (hb : b < 2) (hx : x < a (n+1)) :
    let I := Icc 1 n
    let S := I.filter fun i => a i % 2 = b
    let T := I.filter fun i => a i % 2 ≠ b
    let P := (S ×ˢ S).filter fun p => p.1 < p.2
    let D := P.image fun p => a p.2 - a p.1
    2 * (x/2) ≤ T.card * (2 * D.card + 2) := by
  intro I S T P D
  let G := (Icc 1 x).filter fun k => k % 2 ≠ b
  let f := fun i : ℕ => 2*i + b - 1
  have small : (Icc 1 (x/2)).image f ⊆ G := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    simp only [G, f, mem_filter, mem_Icc]
    rcases show b = 0 ∨ b = 1 by omega with rfl | rfl <;> omega
  have half : x/2 ≤ G.card := by
    have count := card_le_card small
    rw [card_image_of_injOn, Nat.card_Icc] at count
    · omega
    · intro i hi j hj h
      obtain ⟨hi,_⟩ := mem_Icc.mp hi
      obtain ⟨hj,_⟩ := mem_Icc.mp hj
      dsimp only [f] at h
      omega
  let F := fun w : ℕ × ℕ => w.1 + a w.2
  have sub : G ⊆ T.image a ∪ (D ×ˢ T).image F := by
    intro k hk
    obtain ⟨hk, hkpar⟩ := mem_filter.mp hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    by_cases hm : ∃ l ∈ I, a l = k
    · obtain ⟨l, hl, rfl⟩ := hm
      exact mem_union_left _ (mem_image.mpr ⟨l, mem_filter.mpr ⟨hl,hkpar⟩, rfl⟩)
    have miss : ∀ l, 1 ≤ l → l ≤ n+1 → a l ≠ k := by
      intro l hl hn he
      by_cases h : l = n+1
      · subst l; omega
      exact hm ⟨l, mem_Icc.mpr ⟨hl, by omega⟩, he⟩
    obtain ⟨t,i,j,ht,hti,hij,hj,hp,he⟩ :=
      triple_of_skip ha h1 (h2.trans hx.le) (by omega) miss
    have hai := strict_a ha (show 1 ≤ 1 by decide) (show 1 < i by omega)
    rw [ha.1] at hai
    have haj := strict_a ha (show 1 ≤ i by omega) hij
    have hodd : (a i + a j) % 2 = 1 := by
      exact hp.eq_two_or_odd.resolve_left (by omega)
    have htS : t ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨ht, by omega⟩, by omega⟩
    have hiI : i ∈ I := mem_Icc.mpr ⟨by omega, by omega⟩
    have hjI : j ∈ I := mem_Icc.mpr ⟨by omega, by omega⟩
    apply mem_union_right
    apply mem_image.mpr
    have hat := strict_a ha ht hti
    by_cases hi : a i % 2 = b
    · have hjT : j ∈ T := mem_filter.mpr ⟨hjI, by omega⟩
      have hiD : a i - a t ∈ D := mem_image.mpr ⟨(t,i),
        mem_filter.mpr ⟨mem_product.mpr ⟨htS, mem_filter.mpr ⟨hiI,hi⟩⟩, hti⟩, rfl⟩
      refine ⟨(a i - a t,j), mem_product.mpr ⟨hiD,hjT⟩, ?_⟩
      dsimp only [F]
      omega
    · have hjS : j ∈ S := mem_filter.mpr ⟨hjI, by omega⟩
      have hjD : a j - a t ∈ D := mem_image.mpr ⟨(t,j),
        mem_filter.mpr ⟨mem_product.mpr ⟨htS,hjS⟩, hti.trans hij⟩, rfl⟩
      have hiT : i ∈ T := mem_filter.mpr ⟨hiI,hi⟩
      refine ⟨(a j - a t,i), mem_product.mpr ⟨hjD,hiT⟩, ?_⟩
      dsimp only [F]
      omega
  have bd : x/2 ≤ T.card + D.card * T.card := by
    refine half.trans ((card_le_card sub).trans ((card_union_le _ _).trans ?_))
    rw [← card_product]
    exact Nat.add_le_add card_image_le card_image_le
  calc
    2 * (x/2) ≤ 2 * (T.card + D.card * T.card) := Nat.mul_le_mul_left _ bd
    _ = T.card * (2 * D.card + 2) := by ring

/-- Repeated differences in either class restrict the next term. -/
lemma next_diff_bound {a : ℕ → ℕ} (ha : IsA080435 a) (n b : ℕ) (hb : b < 2) :
    let S := (Icc 1 n).filter fun i => a i % 2 = b
    let P := (S ×ˢ S).filter fun p => p.1 < p.2
    let D := P.image fun p => a p.2 - a p.1
    a (n+1) ≤ (n+1) * (2 * D.card + 2) := by
  intro S P D
  let t := ((Icc 1 n).filter fun i => a i % 2 ≠ b).card
  have ht : t ≤ n := by
    have h := card_le_card (filter_subset (fun i => a i % 2 ≠ b) (Icc 1 n))
    rw [Nat.card_Icc] at h
    change t ≤ n+1-1 at h
    omega
  by_cases hz : a (n+1) = 0
  · rw [hz]; exact Nat.zero_le _
  have bd : 2 * ((a (n+1) - 1)/2) ≤ t * (2 * D.card + 2) :=
    parity_capacity ha n b _ hb (by omega)
  have h := bd.trans (Nat.mul_le_mul_right _ ht)
  rw [Nat.succ_mul]
  omega

/-- Even one sparse parity class limits the size of the next term. -/
lemma next_bound {a : ℕ → ℕ} (ha : IsA080435 a) (n b : ℕ) (hb : b < 2) :
    a (n+1) ≤ (n+1) * (((Icc 1 n).filter fun i => a i % 2 = b).card ^ 2 + 2) := by
  let S := (Icc 1 n).filter fun i => a i % 2 = b
  let P := (S ×ˢ S).filter fun p => p.1 < p.2
  let D := P.image fun p => a p.2 - a p.1
  have hd : D.card ≤ P.card := card_image_le
  have eq : 2 * P.card + S.card = S.card^2 := ordered_pairs_bound S
  apply (next_diff_bound ha n b hb).trans
  apply Nat.mul_le_mul_left
  change 2 * D.card + 2 ≤ S.card^2 + 2
  omega


/-- An exact test on a finite prefix. Distinct excluded values count once,
even when several triples exclude them. -/
lemma cutoff_iff {a : ℕ → ℕ} (ha : IsA080435 a) (n x : ℕ) :
    x < a (n+1) ↔
      x ≤ n + ((Icc 1 x).filter fun k =>
        ∃ t ∈ Icc 1 n, ∃ i ∈ Icc 1 n, ∃ j ∈ Icc 1 n,
          t < i ∧ i < j ∧ (a i + a j).Prime ∧ k + a t = a i + a j).card := by
  let D := (Icc 1 x).filter fun k =>
    ∃ t ∈ Icc 1 n, ∃ i ∈ Icc 1 n, ∃ j ∈ Icc 1 n,
      t < i ∧ i < j ∧ (a i + a j).Prime ∧ k + a t = a i + a j
  change x < a (n+1) ↔ x ≤ n + D.card
  constructor
  · intro hx
    have sub : Icc 1 x ⊆ (Icc 1 n).image a ∪ D := by
      intro k hk
      by_cases hm : k ∈ (Icc 1 n).image a
      · exact mem_union_left _ hm
      obtain ⟨h1,h2⟩ := mem_Icc.mp hk
      have miss : ∀ l, 1 ≤ l → l ≤ n+1 → a l ≠ k := by
        intro l hl hn he
        by_cases h : l = n+1
        · subst l; omega
        exact hm (mem_image.mpr ⟨l, mem_Icc.mpr ⟨hl, by omega⟩, he⟩)
      obtain ⟨t,i,j,ht,hti,hij,hj,hp,he⟩ :=
        triple_of_skip ha h1 (h2.trans hx.le) (by omega) miss
      exact mem_union_right _ (mem_filter.mpr ⟨hk, t, mem_Icc.mpr ⟨ht, by omega⟩,
        i, mem_Icc.mpr ⟨by omega, by omega⟩, j, mem_Icc.mpr ⟨by omega, by omega⟩,
        hti, hij, hp, he⟩)
    have h : (Icc 1 x).card ≤ (Icc 1 n).card + D.card :=
      (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl))
    rw [Nat.card_Icc, Nat.card_Icc] at h
    omega
  · intro h
    by_contra! hx
    let A := (Icc 1 (n+1)).image a
    have size : A.card = n+1 := by
      unfold A
      rw [card_image_of_injOn, Nat.card_Icc]
      · omega
      · intro i hi j hj he
        have hi := (mem_Icc.mp hi).1
        have hj := (mem_Icc.mp hj).1
        rcases lt_trichotomy i j with hij | hij | hij
        · exact ((strict_a ha hi hij).ne he).elim
        · exact hij
        · exact ((strict_a ha hj hij).ne he.symm).elim
    have dis : Disjoint A D := by
      apply disjoint_left.mpr
      intro k hk hd
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
      obtain ⟨_,t,ht,i,_,j,_,hti,hij,hp,he⟩ := mem_filter.mp hd
      exact forbidden ha (mem_Icc.mp ht).1 hti hij hp (mem_Icc.mp hl).1 (by omega)
    have sub : A ∪ D ⊆ Icc 1 x := by
      intro k hk
      rcases mem_union.mp hk with hk | hk
      · obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
        obtain ⟨hl,hn⟩ := mem_Icc.mp hl
        apply mem_Icc.mpr
        constructor
        · rcases hl.eq_or_lt with h1 | h1
          · rw [← h1, ha.1]
          · have := strict_a ha le_rfl h1
            rw [ha.1] at this
            omega
        · rcases hn.eq_or_lt with hn | hn
          · rw [hn]; exact hx
          · exact (strict_a ha hl hn).le.trans hx
      · exact (mem_filter.mp hk).1
    have union := card_le_card sub
    rw [card_union_of_disjoint dis, size, Nat.card_Icc] at union
    omega


lemma cancel_square {m d z : ℕ} (hm : 0 < m) (hg : m^5 ≤ z^2)
    (hz : z ≤ m*d) : m^3 ≤ d^2 := by
  have h := hg.trans (Nat.pow_le_pow_left hz 2)
  rw [mul_pow, show m^5 = m^2 * m^3 by ring] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

/-- The growth step forces at least order n^(3/4) terms of each parity. -/
theorem parity_necessary (hg : OMA.R_oeis_a080435_R1.H1) {a : ℕ → ℕ}
    (ha : IsA080435 a) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ b : ℕ, b < 2 →
      (n+1)^3 ≤ (((Icc 1 n).filter fun i => a i % 2 = b).card ^ 2 + 2)^2 := by
  obtain ⟨N,hN⟩ := hg a ha
  refine ⟨N, ?_⟩
  intro n hn b hb
  exact cancel_square (by omega) (hN (n+1) (by omega)) (next_bound ha n b hb)

/-- The reduction loses no information, including in the constants. -/
theorem converse (hg : OMA.R_oeis_a080435_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro a ha
    obtain ⟨N,hN⟩ := hg a ha
    refine ⟨N, ?_⟩
    intro n hn b hb
    exact cancel_square (by omega) (hN (n+1) (by omega)) (next_diff_bound ha n b hb)
  · intro a ha
    obtain ⟨N,hN⟩ := hg a ha
    refine ⟨N, ?_⟩
    intro n hn _ x hx
    apply (cutoff_iff ha n x).mp
    by_contra! h
    exact hx.not_ge ((hN (n+1) (by omega)).trans (Nat.pow_le_pow_left h 2))

theorem main : H1 → H2 → OMA.R_oeis_a080435_R1.H1 := by
  intro h1 h2 a ha
  obtain ⟨N,hN⟩ := h1 a ha
  obtain ⟨M,hM⟩ := h2 a ha
  refine ⟨max N M + 1, ?_⟩
  rintro (_ | n) hn
  · omega
  by_contra! h
  have bound := hM n (by omega) (hN n (by omega)) (a (n+1)) h
  exact (lt_irrefl _) ((cutoff_iff ha n (a (n+1))).mpr bound)

end OMA.R_oeis_a080435_R1_H1_R1
