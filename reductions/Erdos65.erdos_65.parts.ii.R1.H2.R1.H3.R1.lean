import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1

namespace OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H3_R1

open SimpleGraph Finset
open scoped Classical

private theorem lengths_finite {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.cycleLengths.Finite := by
  classical
  refine (Set.finite_le_nat G.edgeFinset.card).subset ?_
  rintro m ⟨_, w, hw, rfl⟩
  exact hw.isTrail.length_le_card_edgeFinset


/-- The radius-two Moore bound. The second neighbourhoods through
distinct neighbours of a vertex are disjoint outside the centre. -/
def H1 : Prop :=
  ∀ (a : ℕ) (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (∀ x, a < (G.neighborSet x).ncard) →
    (∀ c ∈ G.cycleLengths, 4 < c) → (a+1)^2 + 1 ≤ Fintype.card V

/-- The sparse case with neither triangles nor quadrilaterals. -/
def H2 : Prop :=
  ∀ (n a : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → 2 ≤ a → 2*a ≤ n → a*(n-a) ≤ G.edgeSet.ncard →
    2*n ≤ (n-2*a)^2+5 → (∀ x, a < (G.neighborSet x).ncard) →
    (∀ S : Set V, 2*a ≤ S.ncard → S.ncard < n →
      (G.induce S).edgeSet.ncard < a*(S.ncard-a)) →
    (a+1)^2 + 1 ≤ n → (∀ c ∈ G.cycleLengths, 4 < c) →
    (∑ j ∈ Finset.Icc 2 a, (1 : ℝ)/(2*(j : ℝ))) ≤ ∑ᶠ c ∈ G.cycleLengths, (1 : ℝ)/c

/-- After a nonempty maximal prefix, every unused length exceeds
the next deadline. Its spectrum must cover the remaining cost,
allowing credit for the savings on the prefix. -/
def H3 : Prop :=
  ∀ (n a : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → 2 ≤ a → 2*a ≤ n → a*(n-a) ≤ G.edgeSet.ncard →
    2*n ≤ (n-2*a)^2+5 → (∀ x, a < (G.neighborSet x).ncard) →
    (∀ S : Set V, 2*a ≤ S.ncard → S.ncard < n →
      (G.induce S).edgeSet.ncard < a*(S.ncard-a)) →
    ∀ (k : ℕ) (f : ℕ → ℕ), 2 ≤ k → k < a →
    Set.InjOn f (↑(Finset.Icc 2 k) : Set ℕ) →
    (∀ j ∈ Finset.Icc 2 k, f j ∈ G.cycleLengths ∧ f j ≤ 2*j) →
    (∀ c ∈ G.cycleLengths, c ≤ 2*(k+1) → c ∈ (Finset.Icc 2 k).image f) →
    (∑ j ∈ Finset.Ioc k a, (1 : ℝ)/(2*(j : ℝ))) ≤
      (∑ j ∈ Finset.Icc 2 k, ((1 : ℝ)/f j - 1/(2*(j : ℝ)))) +
      ∑ᶠ c ∈ G.cycleLengths \ (↑((Finset.Icc 2 k).image f) : Set ℕ), (1 : ℝ)/c

theorem main : H1 → H2 → H3 → OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1.H3 := by
  classical
  intro moore sparse tail n a V inst G hn ha hbig he hb hd hs hno
  by_cases hg : ∀ c ∈ G.cycleLengths, 4 < c
  · haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact sparse n a V G hn ha hbig he hb hd hs (hn ▸ moore a V G hd hg) hg
  push_neg at hg
  obtain ⟨c, hc, hc4⟩ := hg
  let P := fun k : ℕ => ∃ f : ℕ → ℕ, Set.InjOn f (↑(Finset.Icc 2 k) : Set ℕ) ∧
    ∀ j ∈ Finset.Icc 2 k, f j ∈ G.cycleLengths ∧ f j ≤ 2*j
  let T := (Finset.Icc 2 a).filter P
  have ht : T.Nonempty := by
    refine ⟨2, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, ha⟩, fun _ => c, ?_, ?_⟩⟩
    · intro i hi j hj _
      simp at hi hj
      omega
    · intro j hj
      have := mem_Icc.mp hj
      exact ⟨hc, by change c ≤ 2*j; omega⟩
  let k := T.max' ht
  obtain ⟨hk, f, hi, hf⟩ := mem_filter.mp (show k ∈ T from T.max'_mem ht)
  obtain ⟨hk2, hka⟩ := mem_Icc.mp hk
  have hlt : k < a := lt_of_le_of_ne hka (by
    intro eq
    apply hno
    rw [← eq]
    exact ⟨f, hi, hf⟩)
  let I := Finset.Icc 2 k
  have sat : ∀ d ∈ G.cycleLengths, d ≤ 2*(k+1) → d ∈ I.image f := by
    intro d hd' bound
    by_contra miss
    have fresh : ∀ i ∈ I, f i ≠ d := fun i h e => miss (mem_image.mpr ⟨i,h,e⟩)
    suffices k+1 ∈ T from (Nat.not_succ_le_self k) (Finset.le_max' T _ this)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hlt⟩,
      (fun i => if i = k+1 then d else f i), ?_, ?_⟩
    · intro i h i' h' eq
      have := mem_Icc.mp h
      have hh := mem_Icc.mp h'
      dsimp at eq
      split_ifs at eq with e e'
      · omega
      · exact (fresh i' (mem_Icc.mpr (by omega)) eq.symm).elim
      · exact (fresh i (mem_Icc.mpr (by omega)) eq).elim
      · exact hi (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) eq
    · intro i h
      have := mem_Icc.mp h
      by_cases e : i = k+1
      · simpa [e] using And.intro hd' bound
      · simpa [e] using hf i (mem_Icc.mpr (by omega))
  have rem := tail n a V G hn ha hbig he hb hd hs k f hk2 hlt hi hf sat
  have sub : (↑(I.image f) : Set ℕ) ⊆ G.cycleLengths := by
    intro d h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (hf j hj).1
  have splitSum : (∑ᶠ d ∈ G.cycleLengths, (1 : ℝ)/d) =
      (∑ j ∈ I, (1 : ℝ)/f j) +
      ∑ᶠ d ∈ G.cycleLengths \ (↑(I.image f) : Set ℕ), (1 : ℝ)/d := by
    conv_lhs => rw [← Set.union_sdiff_cancel sub]
    rw [finsum_mem_union (Set.disjoint_sdiff_right)
      (I.image f).finite_toSet ((lengths_finite G).sdiff),
      finsum_mem_coe_finset, sum_image hi]
  have union : Finset.Icc 2 a = I ∪ Finset.Ioc k a := by
    ext i
    simp only [I, mem_union, mem_Icc, mem_Ioc]
    omega
  have dis : Disjoint I (Finset.Ioc k a) := by
    simp only [Finset.disjoint_left, I, mem_Icc, mem_Ioc]
    omega
  rw [union, sum_union dis, splitSum]
  rw [sum_sub_distrib] at rem
  unfold I
  linarith

end OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H3_R1
