import OMAReductions.R_Erdos28_erdos_28_R2_H1_R1_H2_R1

open AdditiveCombinatorics Finset
open scoped Classical


private lemma count_sums (S T : Finset ℕ) :
    ∑ n ∈ T, sumRep (S : Set ℕ) n =
      ((S ×ˢ S).filter fun p => p.1 + p.2 ∈ T).card := by
  rw [← sum_card_fiberwise_eq_card_filter (S ×ˢ S) T (fun p => p.1 + p.2)]
  apply sum_congr rfl
  intro n _
  rw [sumRep_def]
  congr 1
  ext p
  simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, mem_coe, mem_product]
  tauto

private lemma estimates (m a b h d e N D : ℕ)
    (large : 100000000 ≤ N) (small : 100000000 * D < N)
    (mass : m^2 ≤ 4*(N+1)+D) (lower : 4*(N+1) ≤ m^2+D)
    (spill : e^2 ≤ D) (lo : N ≤ a^2+D) (mid : 3*N ≤ 2*b^2+2*D)
    (top : N + d^2 ≤ h^2 + 2*(e*m) + D)
    (part : a+h=m) (diff : b ≤ a+d) : False := by
  have ha : 499*m ≤ 1000*a := by
    by_contra! bad
    have q := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
    simp only [mul_pow] at q
    omega
  have hb : 600*m ≤ 1000*b := by
    by_contra! bad
    have q := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
    simp only [mul_pow] at q
    omega
  have he : 1000*e ≤ m := by
    by_contra! bad
    have q := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
    simp only [mul_pow] at q
    omega
  have hem := Nat.mul_le_mul_right m he
  rw [mul_assoc, ← sq] at hem
  have hh : 490*m ≤ 1000*h := by
    by_contra! bad
    have q := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
    simp only [mul_pow] at q
    omega
  have q := Nat.pow_le_pow_left (show 1000*h ≤ 501*m by omega) 2
  have r := Nat.pow_le_pow_left (show 90*m ≤ 1000*d by omega) 2
  simp only [mul_pow] at q r
  omega

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R2_H1_R1_H2_R1.H2 := by
  refine ⟨100000000, 100000000, ?_⟩
  intro N large S _
  let U := range (N+1)
  let P := S ×ˢ S
  let f := fun n => min 4 (sumRep (S : Set ℕ) n)
  let D := S.card^2 + 4*(N+1) - 2 * ∑ n ∈ U, f n
  change N ≤ 100000000 * D
  by_contra! small
  have cap (T : Finset ℕ) : ∑ n ∈ T, f n ≤ 4*T.card := by
    simpa [mul_comm] using sum_le_sum (s := T)
      (fun n _ => show f n ≤ 4 from min_le_left _ _)
  have counts (T : Finset ℕ) : ∑ n ∈ T, f n ≤
      (P.filter fun p => p.1+p.2 ∈ T).card := by
    rw [← count_sums]
    exact sum_le_sum fun _ _ => min_le_right _ _
  have total : P.card = S.card^2 := by simp [P, sq]
  have cu := cap U
  have size : U.card = N+1 := card_range _
  have all := counts U
  have le := card_filter_le P (fun p => p.1+p.2 ∈ U)
  have deficit : 4*(N+1) ≤ (∑ n ∈ U, f n) + D := by unfold D; omega
  have localBound (T : Finset ℕ) (sub : T ⊆ U) :
      4*T.card ≤ (P.filter fun p => p.1+p.2 ∈ T).card + D := by
    have c := cap (U \ T)
    rw [card_sdiff_of_subset sub] at c
    have := card_le_card sub
    have eq := sum_sdiff sub (f := f)
    have := counts T
    omega
  let A := S.filter (· ≤ N/4)
  let B := S.filter (· ≤ 3*N/8)
  let H := S.filter (fun x => ¬ x ≤ N/4)
  let J := H.filter (· ≤ 3*N/8)
  let E := S.filter (fun x => N/2 < x)
  have initialBound (k : ℕ) (hk : k ≤ N) :
      4*(k+1) ≤ (S.filter (· ≤ k)).card^2 + D := by
    have c := localBound (range (k+1)) (range_mono (by omega : k+1 ≤ N+1))
    rw [card_range] at c
    let V := S.filter (· ≤ k)
    have sub : (P.filter fun p => p.1+p.2 ∈ range (k+1)) ⊆ V ×ˢ V := by
      intro p hp
      simp only [P, V, mem_product, mem_filter, mem_range] at hp ⊢
      exact ⟨⟨hp.1.1, by omega⟩, hp.1.2, by omega⟩
    exact c.trans (Nat.add_le_add_right (by rw [sq, ← card_product]; exact card_le_card sub) _)
  have spill : E.card^2 ≤ D := by
    have sub : E ×ˢ E ⊆ P \ (P.filter fun p => p.1+p.2 ∈ U) := by
      intro p hp
      simp only [E, P, U, mem_sdiff, mem_product, mem_filter, mem_range] at hp ⊢
      exact ⟨⟨hp.1.1,hp.2.1⟩, fun h => by omega⟩
    have c := card_le_card sub
    rw [card_product, ← sq, card_sdiff_of_subset (filter_subset _ _)] at c
    unfold D
    omega
  have top : N + J.card^2 ≤ H.card^2 + 2*(E.card*S.card) + D := by
    let T := Ioc (3*N/4) N
    let Q := P.filter fun p => p.1+p.2 ∈ T
    have c : 4*T.card ≤ Q.card + D :=
      localBound T (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2))
    have sz : T.card = N - 3*N/4 := Nat.card_Ioc _ _
    have dis : Disjoint Q (J ×ˢ J) := by
      apply disjoint_left.mpr
      intro p hp hj
      simp only [Q, T, J, mem_filter, mem_product, mem_Ioc] at hp hj
      omega
    have sub : Q ∪ (J ×ˢ J) ⊆ (H ×ˢ H) ∪ ((E ×ˢ S) ∪ (S ×ˢ E)) := by
      intro p hp
      rcases mem_union.mp hp with h | h
      · simp only [Q, T, P, mem_filter, mem_product, mem_Ioc] at h
        simp only [H, E, mem_union, mem_product, mem_filter]
        by_cases x : N/2 < p.1
        · exact Or.inr (Or.inl ⟨⟨h.1.1,x⟩,h.1.2⟩)
        by_cases y : N/2 < p.2
        · exact Or.inr (Or.inr ⟨h.1.1,h.1.2,y⟩)
        exact Or.inl ⟨⟨h.1.1,by omega⟩,h.1.2,by omega⟩
      · simp only [J, mem_product, mem_filter] at h
        exact mem_union_left _ (mem_product.mpr ⟨h.1.1,h.2.1⟩)
    have u := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [card_union_of_disjoint dis] at u
    simp only [card_product, mul_comm S.card E.card] at u
    rw [sq, sq]
    omega
  have part : A.card + H.card = S.card := card_filter_add_card_filter_not ..
  have diff : B.card ≤ A.card + J.card := by
    apply le_trans _ (card_union_le A J)
    apply card_le_card
    intro x hx
    obtain ⟨xs,xk⟩ := mem_filter.mp hx
    by_cases xa : x ≤ N/4
    · exact mem_union_left _ (mem_filter.mpr ⟨xs,xa⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨xs,xa⟩,xk⟩)
  apply estimates S.card A.card B.card H.card J.card E.card N D large small
    _ _ spill _ _ top part diff
  · unfold D; omega
  · omega
  · have := initialBound (N/4) (by omega)
    unfold A
    omega
  · have := initialBound (3*N/8) (by omega)
    unfold B
    omega
