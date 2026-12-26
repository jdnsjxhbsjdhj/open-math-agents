import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count outside edge incidences and apply the density assumption to the complement. -/

open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard two_mul_edgeSet_ncard not_adj_of_cliqueFree_three)

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G a b N d U C m n u k e E hTF hab hna hu hbudget hlarge
  classical
  let F := (Set.toFinite U).toFinset
  let J := (Set.toFinite C).toFinset
  let B := ({a, b} : Finset V)
  let O := univ \ F
  let T := O \ B
  let X := fun x => (N x ∩ U).ncard
  let Y := fun x => (N x ∩ C).ncard
  let edge := fun (x y : V) => if G.Adj x y then (1 : ℕ) else 0
  have hCount (x : V) (s : Finset V) :
      (N x ∩ (s : Set V)).ncard = ∑ y ∈ s, edge x y := by
    have he : N x ∩ (s : Set V) = (s.filter (G.Adj x) : Set V) := by
      ext y
      simp [N, SimpleGraph.mem_neighborSet, and_comm]
    rw [he, Set.ncard_coe_finset]
    simp [edge]
  have hd (x : V) : d x = ∑ y, edge x y := by
    simpa [d] using hCount x univ
  have hX (x : V) : X x = ∑ y ∈ F, edge x y := by
    simpa [X, F] using hCount x F
  have hY (x : V) : Y x = ∑ y ∈ J, edge x y := by
    simpa [Y, J] using hCount x J
  have hUF : F ∪ O = univ := by ext x; simp [O, or_comm]
  have hFO : Disjoint F O := Finset.disjoint_sdiff
  have hdSplit (x : V) : d x = X x + ∑ y ∈ O, edge x y := by
    rw [hd, hX, ← Finset.sum_union hFO, hUF]
  have hSymm (x y : V) : edge x y = edge y x := by simp [edge, G.adj_comm]
  have hSwap (s t : Finset V) :
      (∑ x ∈ s, ∑ y ∈ t, edge x y) = ∑ y ∈ t, ∑ x ∈ s, edge y x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hSymm x y
  have hInduced (s : Finset V) :
      2*E (s : Set V) = ∑ x ∈ s, ∑ y ∈ s, edge x y := by
    change 2*(G.induce (s : Set V)).edgeSet.ncard = _
    rw [two_mul_induce_edgeSet_ncard]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hCount]
    have he : N x ∩ (s : Set V) = (s.filter (G.Adj x) : Set V) := by
      ext y
      simp [N, SimpleGraph.mem_neighborSet, and_comm]
    rw [he, Set.ncard_coe_finset]
  have hInside : 2*E U = ∑ x ∈ F, X x := by
    simpa only [hX, F, Set.Finite.coe_toFinset] using hInduced F
  have hAll : 2*e = (∑ x ∈ F, d x) + ∑ x ∈ O, d x := by
    rw [← Finset.sum_union hFO, hUF]
    exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.two_mul_edgeSet_ncard G
  have hDegF : (∑ x ∈ F, d x) = 2*E U + ∑ x ∈ O, X x := by
    simp_rw [hdSplit, Finset.sum_add_distrib]
    rw [← hInside, hSwap F O]
    simp_rw [← hX]
  have hNo (x : V) (hx : x ∈ J) (y : V) (hy : y ∈ F) : ¬ G.Adj x y := by
    have hxC : x ∈ C := by simpa [J] using hx
    have hyU : y ∈ U := by simpa [F] using hy
    intro hxy
    rcases hyU with ha | hb
    · exact not_adj_of_cliqueFree_three hTF hxC.1 hxy ha
    · exact not_adj_of_cliqueFree_three hTF hxC.2 hxy hb
  have hDegJ : (∑ x ∈ J, d x) = ∑ x ∈ O, Y x := by
    have hZero : (∑ x ∈ J, ∑ y ∈ F, edge x y) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      exact Finset.sum_eq_zero fun y hy => if_neg (hNo x hx y hy)
    simp_rw [hdSplit, Finset.sum_add_distrib, hX]
    rw [hZero, zero_add, hSwap J O]
    simp_rw [← hY]
  have haU : a ∉ U := by
    change ¬ (G.Adj a a ∨ G.Adj b a)
    exact fun h => h.elim G.irrefl fun hba => hna hba.symm
  have hbU : b ∉ U := by
    change ¬ (G.Adj a b ∨ G.Adj b b)
    exact fun h => h.elim hna G.irrefl
  have hBO : B ⊆ O := by
    intro x hx
    simp only [B, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa [O, F] using haU
    · simpa [O, F] using hbU
  have hOsum (f : V → ℕ) : (∑ x ∈ O, f x) = (∑ x ∈ T, f x) + f a + f b := by
    have he := Finset.sum_sdiff (f := f) hBO
    simpa [T, B, hab, Nat.add_assoc] using he.symm
  have hFcard : F.card = U.ncard := (Set.ncard_eq_toFinset_card U).symm
  have hT : T.card = n-U.ncard-2 := by
    rw [Finset.card_sdiff_of_subset hBO, Finset.card_sdiff_of_subset (Finset.subset_univ F)]
    simp [hFcard, B, hab, n]
  have hRow (x : V) (hx : x ∈ T) : d x + Y x ≤ k+2*m := by
    have ht : x ∉ U ∧ (x ≠ a ∧ x ≠ b) := by
      simpa [T, O, F, B, not_or] using hx
    have hh := hbudget x ht.1 ht.2.1 ht.2.2
    rw [Set.inter_assoc] at hh
    change 2*(u + d x + Y x) < n+4*m at hh
    change 2*u ≤ n at hu
    change d x + Y x ≤ n/2-u+2*m
    omega
  have hRows : (∑ x ∈ T, (d x + Y x)) ≤ T.card*(k+2*m) :=
    Finset.sum_le_card_nsmul _ _ _ hRow
  rw [Finset.sum_add_distrib] at hRows
  have hYa : Y a = m := congrArg Set.ncard (Set.inter_eq_right.mpr Set.inter_subset_left)
  have hYb : Y b = m := congrArg Set.ncard (Set.inter_eq_right.mpr Set.inter_subset_right)
  have hUnion := Set.ncard_union_add_ncard_inter (N a) (N b)
  change u + m = d a + d b at hUnion
  have hOutside : (∑ x ∈ O, d x) = (∑ x ∈ O, X x) + 2*E (O : Set V) := by
    simp_rw [hdSplit, Finset.sum_add_distrib]
    rw [← hInduced]
  have hTotal : e + E (O : Set V) = E U + ∑ x ∈ O, d x := by
    rw [hDegF] at hAll
    omega
  have hSum : e + E (O : Set V) + (∑ x ∈ J, d x) ≤
      E U+(n-u-2)*(k+2*m)+u+3*m := by
    change T.card = n-u-2 at hT
    rw [hTotal, hDegJ, hOsum d, hOsum Y, hYa, hYb, ← hT]
    omega
  have hOcard : (O : Set V).ncard = n-u := by
    rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ F),
      Finset.card_univ, hFcard]
  have hDense := hlarge (O : Set V) (by rw [hOcard]; omega)
  rw [hOcard] at hDense
  change 25*(e+(∑ v ∈ J, d v))+2*(n-u)^2 < 25*(E U+(n-u-2)*(k+2*m)+u+3*m)
  omega
