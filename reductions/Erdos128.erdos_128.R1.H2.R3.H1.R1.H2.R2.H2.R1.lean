import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2
import Mathlib
-- Credit: @kumagi
/- Reduction by weighted completion of an arbitrary independent set.
The cost charges both incidences into the independent set and a single
incidence into its complement, so works even when the latter is not
independent. No claim that this solves the sparse half conjecture. -/
namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2_H2_R1
open SimpleGraph Finset
open scoped Classical BigOperators

/-- Finite selection of a fixed number of values with at most the overall
mean weight. -/
def H1 : Prop :=
  ∀ (V : Type) (B : Finset V) (w : V → ℕ) (s : ℕ), s ≤ B.card →
    ∃ T : Finset V, T ⊆ B ∧ T.card = s ∧
      B.card * (∑ v ∈ T, w v) ≤ s * (∑ v ∈ B, w v)

/-- The original residual after removing all cheap completions of
independent sets, not only vertex neighborhoods. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → ¬ G.Colorable 2 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ a ≠ c ∧ b ≠ d) →
    (∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      A.card < Fintype.card V / 2 ∧
      Fintype.card V ^ 2 * (Fintype.card V - A.card) <
        50 * G.edgeSet.ncard * (Fintype.card V / 2 - A.card)) →
    ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
      25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2


theorem crossSym {V:Type} [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj]
  (A B:Finset V):
  (∑ x∈A,(B.filter (G.Adj x)).card) =
  ∑ y∈B,(A.filter (G.Adj y)).card := by
  simp only [card_eq_sum_ones,Finset.sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro x hx
  by_cases h:G.Adj x y
  · simp [h,h.symm]
  · have hn:¬G.Adj y x:=fun hy=>h hy.symm
    simp [h,hn]

theorem sumIncidence {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
  (A:Finset V)(hA:∀ x∈A,∀ y∈A,¬G.Adj x y):
  (∑ x∈Aᶜ,((univ.filter (G.Adj x)).card+(A.filter (G.Adj x)).card))=2*G.edgeSet.ncard:=by
  have hAB:Disjoint A Aᶜ:=disjoint_compl_right
  have hU:A∪Aᶜ=univ:=Finset.union_compl A
  have H (x:V): (univ.filter (G.Adj x)).card =
      (if x∈A then (Aᶜ.filter (G.Adj x)).card else (univ.filter (G.Adj x)).card) := by
    split
    · have hs : univ.filter (G.Adj x) = Aᶜ.filter (G.Adj x) := by
        ext y
        simp only [mem_filter,mem_univ,true_and,mem_compl]
        constructor
        · intro h
          exact ⟨fun hy=>hA x (by assumption) y hy h,h⟩
        · exact fun h=>h.2
      rw [hs]
    · rfl
  have hcross:=crossSym G A Aᶜ
  have hsumA : (∑ x∈A,(univ.filter (G.Adj x)).card) =
      ∑ x∈A,(Aᶜ.filter (G.Adj x)).card := sum_congr rfl (fun x hx=>by simpa [hx] using H x)
  have htotal:(∑ x:V,(univ.filter (G.Adj x)).card)=2*G.edgeSet.ncard:=by
    have Hn : ∀ x:V,univ.filter (G.Adj x)=G.neighborFinset x := by
      intro x; ext y; simp
    simp_rw [Hn,card_neighborFinset_eq_degree]
    rw [sum_degrees_eq_twice_card_edges]
    rw [Set.ncard_eq_toFinset_card']
    rfl
  rw [sum_add_distrib]
  rw [←hcross,←hsumA,add_comm,←sum_union hAB,hU]
  exact htotal

theorem completionBound {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
  (A T:Finset V)(hAT:Disjoint A T)(hA:∀ x∈A,∀ y∈A,¬G.Adj x y):
  (∑ x∈A∪T,((A∪T).filter (G.Adj x)).card)≤
    ∑ x∈T,((univ.filter (G.Adj x)).card+(A.filter (G.Adj x)).card):=by
  rw [sum_union hAT]
  have hEq:(∑ x∈A,((A∪T).filter (G.Adj x)).card)=∑ x∈A,(T.filter (G.Adj x)).card:=by
    apply sum_congr rfl
    intro x hx
    congr 1
    ext y
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hy|hy,hxy⟩
      · exact (hA x hx y hy hxy).elim
      · exact ⟨hy,hxy⟩
    · exact fun h=>⟨Or.inr h.1,h.2⟩
  rw [hEq,crossSym G A T,sum_add_distrib,add_comm]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro x hx
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2.H2 := by
  classical
  intro chooseLow residual V inst G htri hnon hdeg hlo hhi hC4
  by_cases hbad : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      A.card < Fintype.card V / 2 ∧
      Fintype.card V ^ 2 * (Fintype.card V - A.card) <
        50 * G.edgeSet.ncard * (Fintype.card V / 2 - A.card)
  · exact residual V G htri hnon hdeg hlo hhi hC4 hbad
  push Not at hbad
  obtain ⟨A,hA,hbudget⟩:=hbad
  let n:=Fintype.card V
  let q:=n/2
  by_cases ha:q≤A.card
  · refine ⟨A,by dsimp [q,n] at ha;omega,?_⟩
    have hzero:= OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2.sum_zero_of_indep G hA
    rw [hzero]
    simp
  have had:A.card<q:=lt_of_not_ge ha
  have hcost:50*G.edgeSet.ncard*(q-A.card)≤n^2*(n-A.card):=by
    exact hbudget had
  let B:=Aᶜ
  have hb:B.card=n-A.card:=by simp [B,n,Finset.card_compl]
  let w (v:V):=(univ.filter (G.Adj v)).card+(A.filter (G.Adj v)).card
  obtain ⟨T,ht,htc,hweight⟩:=chooseLow V B w (q-A.card) (by rw [hb];omega)
  have hAT:Disjoint A T:=Finset.disjoint_left.mpr (fun x hx hy=> (mem_compl.mp (ht hy)) hx)
  have hsum:(∑ v∈B,w v)=2*G.edgeSet.ncard:=sumIncidence G A hA
  have hinc:=completionBound G A T hAT hA
  change (∑ v∈A∪T,((A∪T).filter (G.Adj v)).card) ≤ ∑ x∈T,w x at hinc
  rw [hsum] at hweight
  have hBpos:0<B.card:=by rw [hb];omega
  have hbound:B.card*(25*(∑ v∈A∪T,((A∪T).filter (G.Adj v)).card))≤B.card*n^2:=by
    calc
      _ = 25*(B.card*(∑ v∈A∪T,((A∪T).filter (G.Adj v)).card)) := by ring
      _ ≤ 25*(B.card*(∑ v∈T,w v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinc)
      _ ≤ 25*((q-A.card)*(2*G.edgeSet.ncard)) := Nat.mul_le_mul_left _ hweight
      _ = 50*G.edgeSet.ncard*(q-A.card) := by ring
      _ ≤ n^2*(n-A.card) := hcost
      _ = B.card*n^2 := by rw [hb];ring
  refine ⟨A∪T,?_,le_of_not_gt (fun h=>not_le.mpr (Nat.mul_lt_mul_of_pos_left h hBpos) hbound)⟩
  rw [card_union_of_disjoint hAT,htc]
  dsimp [q,n] at *
  omega

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2_H2_R1
