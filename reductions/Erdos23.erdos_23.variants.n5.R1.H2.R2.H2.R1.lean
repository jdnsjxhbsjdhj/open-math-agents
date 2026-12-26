import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2

/-!
Eliminate an independent set A from the cut problem. Once the vertices outside A
are split, each a in A can be placed separately, losing the smaller of its two
neighbour counts. The starting weight of A is at least 61 by the second moment
of the degrees. Thus the required net gain on its complement is at most 13.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_variants_n5_R1

open scoped Classical in
/-- Count crossing edges after placing each eliminated vertex on a best side. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (A T : Finset (Fin 25)),
    (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) → Disjoint A T →
    ∃ S : Finset (Fin 25), S \ A = T ∧
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card +
        (∑ x ∈ A, G.degree x) + (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card) =
        G.edgeFinset.card + (∑ x ∈ A, min (G.neighborFinset x ∩ T).card (G.neighborFinset x \ T).card)

open scoped Classical in
/-- Almost regular case. The total deficit from degree eight is at most six. -/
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
    61 ≤ (∑ x ∈ A, G.degree x) → (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card →
    (∀ v, G.degree v ≤ 8) →
    ∃ T : Finset (Fin 25), Disjoint A T ∧ 2 * T.card ≤ 25 - A.card ∧
    G.edgeFinset.card + (∑ x ∈ A, min (G.neighborFinset x ∩ T).card (G.neighborFinset x \ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card)

/- An independent neighbourhood of size at least nine is available. -/
open scoped Classical in
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (A : Finset (Fin 25)),
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
    (∀ B : Finset (Fin 25), (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) → (∑ x ∈ B, G.degree x) ≤ (∑ x ∈ A, G.degree x)) →
    61 ≤ (∑ x ∈ A, G.degree x) → (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card →
    (∀ v, G.degree v ≤ 13) → (∃ v, 9 ≤ G.degree v) →
    ∃ T : Finset (Fin 25), Disjoint A T ∧ 2 * T.card ≤ 25 - A.card ∧
    G.edgeFinset.card + (∑ x ∈ A, min (G.neighborFinset x ∩ T).card (G.neighborFinset x \ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2.H2 := by
  classical
  intro liftCut regular irregular G _ tf _ cn lo hi deg _ ec
  let independent := fun (G : SimpleGraph (Fin 25)) (A : Finset (Fin 25)) => ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  let wt := fun (A : Finset (Fin 25)) => ∑ x ∈ A, G.degree x
  have hn : ∀ v, independent G (G.neighborFinset v) := by
    intro v x hx y hy hxy
    rw [mem_neighborFinset] at hx hy
    exact tf {v,x,y} (is3Clique_triple_iff.2 ⟨hx,hy,hxy⟩)
  obtain ⟨A, ha, best⟩ := exists_max_image (univ.filter (independent G)) wt
    ⟨_, mem_filter.mpr ⟨mem_univ _, hn 0⟩⟩
  have ia := (mem_filter.mp ha).2
  have opt : ∀ B : Finset (Fin 25), independent G B → wt B ≤ wt A :=
    fun B ib => best B (mem_filter.mpr ⟨mem_univ _, ib⟩)
  have lower : 61 ≤ wt A := by
    have h : (∑ v, ∑ u ∈ G.neighborFinset v, G.degree u) ≤ ∑ _ : (Fin 25), wt A :=
      sum_le_sum fun v _ => opt _ (hn v)
    rw [sum_nbhd_deg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 25))) (f := fun v => G.degree v)
    rw [sum_degrees_eq_twice_card_edges, card_univ, Fintype.card_fin] at cs
    have hh : 194 ≤ 2 * G.edgeFinset.card := by omega
    have lb : 194 ^ 2 ≤ 25 * ∑ u, G.degree u ^ 2 :=
      le_trans (Nat.pow_le_pow_left hh 2) cs
    omega
  by_cases high : G.edgeFinset.card ≤ 25 + wt A
  · obtain ⟨S, _, eq⟩ := liftCut G A ∅ ia (by simp)
    unfold wt at high
    simp at eq
    exact ⟨S, by omega⟩
  have upper : wt A + 26 ≤ G.edgeFinset.card := by omega
  have ex : ∃ T : Finset (Fin 25), Disjoint A T ∧ 2 * T.card ≤ 25 - A.card ∧
        G.edgeFinset.card + (∑ x ∈ A, min (G.neighborFinset x ∩ T).card (G.neighborFinset x \ T).card) ≤
      25 + wt A + (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card) := by
    by_cases h : ∀ v, G.degree v ≤ 8
    · exact regular G A tf cn lo hi ec ia opt lower upper h
    push Not at h
    exact irregular G A tf cn lo hi ec ia opt lower upper deg h
  obtain ⟨T, hd, _, gain⟩ := ex
  obtain ⟨S, _, eq⟩ := liftCut G A T ia hd
  unfold wt at gain
  exact ⟨S, by omega⟩

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1
