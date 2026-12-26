import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1

/-!
Consider a triangle-free graph on 25 vertices with maximum degree at most
eight and m = 97, 98 or 99 edges. A maximum-weight independent set has
weight at least m - 35. Bound the weight of each neighborhood by both this
optimum and eight times the vertex degree, then sum an affine bound.

The two remaining searches for T are over 17 and 16 vertices. When A has
nine vertices the required gain is at most 103 - m. The score charges
each internal edge of T twice and refunds the positive gain of each vertex
of A that changes side. An independent move of positive individual gains
is tested first, so only instances that pass this extra obstruction remain.
-/

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_variants_n5_R1

open scoped Classical in
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (A : Finset (Fin 25)),
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
    (∀ B : Finset (Fin 25), (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) → (∑ x ∈ B, G.degree x) ≤ (∑ x ∈ A, G.degree x)) →
    (∀ v, G.degree v ≤ 8) → A.card = 8 →
    (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card →
    G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 35 →
    (∀ I : Finset (Fin 25), Disjoint A I → I.card ≤ 8 →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
        (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card) →
    ∃ T : Finset (Fin 25), Disjoint A T ∧ T.card ≤ 8 ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a))

open scoped Classical in
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (A : Finset (Fin 25)),
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
    (∀ B : Finset (Fin 25), (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) → (∑ x ∈ B, G.degree x) ≤ (∑ x ∈ A, G.degree x)) →
    (∀ v, G.degree v ≤ 8) → A.card = 9 →
    (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card →
    2 * G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 128 →
    (∀ I : Finset (Fin 25), Disjoint A I → I.card ≤ 8 →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
        (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card) →
    ∃ T : Finset (Fin 25), Disjoint A T ∧ T.card ≤ 8 ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a))

lemma weight_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (A : Finset (Fin 25))
    (tf : G.CliqueFree 3)
    (best : ∀ B : Finset (Fin 25), (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
      (∑ x ∈ B, G.degree x) ≤ ∑ x ∈ A, G.degree x)
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (deg : ∀ v, G.degree v ≤ 8) :
    G.edgeFinset.card ≤ (∑ x ∈ A, G.degree x) + 35 := by
  by_contra fail
  have up : (∑ v, ((∑ x ∈ G.neighborFinset v, G.degree x) +
      (100 - G.edgeFinset.card))) ≤ ∑ v, (5 * G.degree v + 24) := by
    refine sum_le_sum fun v _ => ?_
    have h := deg v
    by_cases hv : G.degree v = 8
    · have hN := best (G.neighborFinset v) (by
        intro x hx y hy xy
        rw [mem_neighborFinset] at hx hy
        exact tf {v,x,y} (is3Clique_triple_iff.mpr ⟨hx,hy,xy⟩))
      omega
    · have hN : (∑ x ∈ G.neighborFinset v, G.degree x) ≤
          ∑ _x ∈ G.neighborFinset v, 8 := sum_le_sum fun x _ => deg x
      rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree] at hN
      omega
  have low : (∑ v, 15 * G.degree v) ≤ ∑ v, (G.degree v ^ 2 + 56) := by
    refine sum_le_sum fun v _ => ?_
    have h := deg v
    by_cases hv : G.degree v = 8
    · rw [hv]
      decide
    · have h7 : G.degree v ≤ 7 := by omega
      nlinarith
  simp only [sum_add_distrib, sum_nbhd_deg, ← mul_sum, sum_degrees_eq_twice_card_edges,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at up low
  omega

lemma cut_score (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A T : Finset (Fin 25)) (dis : Disjoint A T) :
    (G.edgeFinset.card + (∑ a ∈ A, min (G.neighborFinset a ∩ T).card
      (G.neighborFinset a \ T).card) ≤ 25 + (∑ a ∈ A, G.degree a) +
        (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card)) ↔
    G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) := by
  have swap : (∑ a ∈ A, (G.neighborFinset a ∩ T).card) =
      ∑ x ∈ T, (G.neighborFinset x ∩ A).card := by
    simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, card_filter,
      mem_neighborFinset]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by simp [adj_comm]
  have refund : (∑ a ∈ A, min (G.neighborFinset a ∩ T).card (G.neighborFinset a \ T).card) +
      (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) =
      ∑ x ∈ T, (G.neighborFinset x ∩ A).card := by
    rw [← swap, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    have h := card_sdiff_add_card_inter (G.neighborFinset a) T
    rw [card_neighborFinset_eq_degree] at h
    omega
  have parts : (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card) +
      ((∑ x ∈ T, (G.neighborFinset x ∩ A).card) + (∑ x ∈ T, (G.neighborFinset x ∩ T).card)) =
      ∑ x ∈ T, G.degree x := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have h := card_sdiff_add_card_inter (G.neighborFinset x) (A ∪ T)
    have split : G.neighborFinset x ∩ (A ∪ T) =
        G.neighborFinset x ∩ A ∪ G.neighborFinset x ∩ T := by
      ext y
      simp only [mem_inter, mem_union]
      tauto
    rw [split, card_union_of_disjoint
      (dis.mono (inter_subset_right) (inter_subset_right)), card_neighborFinset_eq_degree] at h
    exact h
  omega

lemma independent_gain (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A I : Finset (Fin 25)) (dis : Disjoint A I) (small : I.card ≤ 8)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (win : G.edgeFinset.card ≤ (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
      (∑ x ∈ A, G.degree x) + 25) :
    ∃ T : Finset (Fin 25), Disjoint A T ∧ T.card ≤ 8 ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) := by
  let T := I.filter fun x => 2 * (G.neighborFinset x ∩ A).card < G.degree x
  have sub : T ⊆ I := filter_subset _ _
  refine ⟨T, dis.mono_right sub, (card_le_card sub).trans small, ?_⟩
  have empty : (∑ x ∈ T, (G.neighborFinset x ∩ T).card) = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr ?_
    exact eq_empty_iff_forall_notMem.mpr fun y hy =>
      ind x (sub hx) y (sub (mem_inter.mp hy).2)
        (by simpa only [mem_neighborFinset] using (mem_inter.mp hy).1)
  have net : (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
      2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) = ∑ x ∈ T, G.degree x := by
    have same : (∑ x ∈ T, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) =
        ∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card) := by
      refine sum_subset sub fun x hx hn => Nat.sub_eq_zero_of_le (le_of_not_gt ?_)
      exact fun h => hn (mem_filter.mpr ⟨hx,h⟩)
    rw [← same, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
  omega

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1.H2 := by
  classical
  intro eight nine G _ A tf cn lo hi sparse ind best lower upper deg
  have bound (B : Finset (Fin 25)) : (∑ x ∈ B, G.degree x) ≤ B.card * 8 := by
    simpa only [sum_const, smul_eq_mul] using
      (show (∑ x ∈ B, G.degree x) ≤ ∑ _x ∈ B, 8 from sum_le_sum fun x _ => deg x)
  have whole := sum_add_sum_compl A (fun x => G.degree x)
  rw [sum_degrees_eq_twice_card_edges] at whole
  have left := bound A
  have right := bound Aᶜ
  rw [card_compl, Fintype.card_fin] at right
  have sizes : A.card = 8 ∨ A.card = 9 := by omega
  suffices score : ∃ T : Finset (Fin 25), Disjoint A T ∧ T.card ≤ 8 ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) by
    obtain ⟨T,hd,hs,h⟩ := score
    exact ⟨T,hd,by omega,(cut_score G A T hd).mpr h⟩
  by_contra fail
  have capped : ∀ I : Finset (Fin 25), Disjoint A I → I.card ≤ 8 →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
        (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card := by
    intro I hd hs hi'
    exact Nat.le_of_not_gt fun h => fail (independent_gain G A I hd hs hi' (by omega))
  apply fail
  rcases sizes with h | h
  · exact eight G A tf cn lo hi sparse ind best deg h upper (weight_bound G A tf best lo hi deg) capped
  · exact nine G A tf cn lo hi sparse ind best deg h upper (by omega) capped

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1
