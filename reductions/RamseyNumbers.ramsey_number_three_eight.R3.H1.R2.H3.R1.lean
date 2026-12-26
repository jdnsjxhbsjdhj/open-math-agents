import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
import Mathlib

/-!
Step `RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H3.R1`:
degree-sum and edge-decomposition reduction of the degree-four 20-vertex branch `H3`.

This step proves unconditionally:
* Every vertex satisfies `4 ≤ D.degree x ∧ D.degree x ≤ 6`.
* `D.edgeFinset.card = K.edgeFinset.card + ∑ z ∈ D.neighborFinset y, D.degree z`,
  where `K = D.induce (Dᶜ.neighborFinset y : Set V)`, yielding `D.edgeFinset.card ≤ 31 + ∑ z ∈ N(y), D.degree z`.
* `17 ≤ ∑ z ∈ D.neighborFinset y, D.degree z` (if equal to `16`, then degree-4 vertices
  have no edges to higher-degree vertices; since `2 |E| ≥ 84 > 80`, some vertex `w` has degree `≥ 5`, and
  `N(y) ∪ N(w)` is an independent set of size `≥ 4 + 5 = 9 ≥ 7`, contradicting `Dᶜ.CliqueFree 7`).
* When `D.edgeFinset.card = 49`, every vertex `x` satisfies
  `(univ.filter fun i => x ∈ M i).card + D.degree x = 7`, and `18 ≤ ∑ z ∈ D.neighborFinset y, D.degree z`.

This splits `H3` cleanly into `H1` (`|E(D)| = 49`, exact degree-multiplicity balance `m(x) + deg(x) = 7`
and `∑_{N(y)} deg ≥ 18`) and `H2` (`42 ≤ |E(D)| ≤ 48`, with `∑_{N(y)} deg ≥ 17` and `|E(D)| ≤ 31 + ∑_{N(y)} deg`).
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1

open Finset

/-- Subcase 1: `|E(D)| = 49`, with exact balance `m(x) + deg(x) = 7` and `∑_{N(y)} deg ≥ 18`. -/
def H1 : Prop := ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → D.edgeFinset.card = 49 →
    D.degree y = 4 → (∀ u, 4 ≤ D.degree u ∧ D.degree u ≤ 6) →
    (∀ u, D.degree u = 4 →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    18 ≤ ∑ z ∈ D.neighborFinset y, D.degree z →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 15 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 31) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x = 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

/-- Subcase 2: `42 ≤ |E(D)| ≤ 48`, with `∑_{N(y)} deg ≥ 17` and `|E(D)| ≤ 31 + ∑_{N(y)} deg`. -/
def H2 : Prop := ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 48 →
    D.degree y = 4 → (∀ u, 4 ≤ D.degree u ∧ D.degree u ≤ 6) →
    (∀ u, D.degree u = 4 →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    17 ≤ ∑ z ∈ D.neighborFinset y, D.degree z →
    D.edgeFinset.card ≤ 31 + ∑ z ∈ D.neighborFinset y, D.degree z →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 15 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 31) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

section Helpers

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
variable (D : SimpleGraph V) [DecidableRel D.Adj]

private lemma isClique_compl_neighborFinset (htri : D.CliqueFree 3) (u : V) :
    Dᶜ.IsClique (D.neighborFinset u : Set V) := by
  intro a ha b hb hab
  have hua : D.Adj u a := (D.mem_neighborFinset u a).mp ha
  have hub : D.Adj u b := (D.mem_neighborFinset u b).mp hb
  exact ⟨hab, fun hna => htri {u, a, b} (by rw [SimpleGraph.is3Clique_triple_iff]; exact ⟨hua, hub, hna⟩)⟩

private lemma nbhd_deg_sum_ge_17 (y : V)
    (hV : Fintype.card V = 20)
    (htri : D.CliqueFree 3) (hfree : Dᶜ.CliqueFree 7)
    (he : 42 ≤ D.edgeFinset.card) (hdy : D.degree y = 4)
    (hmin : ∀ u, 4 ≤ D.degree u)
    (htop : ∀ u, D.degree u = 4 →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) :
    17 ≤ ∑ z ∈ D.neighborFinset y, D.degree z := by
  by_contra hlt
  have hle16 : ∑ z ∈ D.neighborFinset y, D.degree z ≤ 16 := by omega
  have hclosed : ∀ u z : V, D.degree u = 4 → D.Adj u z → D.degree z = 4 := by
    intro u z hu huz
    have hsum : ∑ v ∈ D.neighborFinset u, D.degree v ≤ 16 := (htop u hu).trans hle16
    have hcard : (D.neighborFinset u).card = 4 := by rw [D.card_neighborFinset_eq_degree, hu]
    have hsum4 : ∑ _v ∈ D.neighborFinset u, 4 = 16 := by simp [hcard]
    have hle : ∀ v ∈ D.neighborFinset u, 4 ≤ D.degree v := fun v _ => hmin v
    have heq : ∑ v ∈ D.neighborFinset u, 4 = ∑ v ∈ D.neighborFinset u, D.degree v :=
      le_antisymm (Finset.sum_le_sum hle) (by rw [hsum4]; exact hsum)
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp heq z ((D.mem_neighborFinset u z).mpr huz)).symm
  have hex : ∃ w : V, D.degree w ≠ 4 := by
    by_contra hall
    push Not at hall
    have hs := D.sum_degrees_eq_twice_card_edges
    have h80 : ∑ u : V, D.degree u = 80 := by simp [hall, hV]
    omega
  obtain ⟨w, hwne⟩ := hex
  have hw5 : 5 ≤ D.degree w := by have := hmin w; omega
  have hdisj : Disjoint (D.neighborFinset y) (D.neighborFinset w) := by
    rw [Finset.disjoint_left]
    intro z hzy hzw
    have hz4 : D.degree z = 4 := hclosed y z hdy ((D.mem_neighborFinset y z).mp hzy)
    have hw4 : D.degree w = 4 := hclosed z w hz4 ((D.mem_neighborFinset w z).mp hzw).symm
    exact hwne hw4
  let S : Finset V := D.neighborFinset y ∪ D.neighborFinset w
  have hS_ind : Dᶜ.IsClique (S : Set V) := by
    intro a ha b hb hab
    simp only [S, coe_union, Set.mem_union, mem_coe] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact isClique_compl_neighborFinset D htri y ha hb hab
    · refine ⟨hab, fun hadj => ?_⟩
      have ha4 := hclosed y a hdy ((D.mem_neighborFinset y a).mp ha)
      have hb4 := hclosed a b ha4 hadj
      exact hwne (hclosed b w hb4 ((D.mem_neighborFinset w b).mp hb).symm)
    · refine ⟨hab, fun hadj => ?_⟩
      have hb4 := hclosed y b hdy ((D.mem_neighborFinset y b).mp hb)
      have ha4 := hclosed b a hb4 hadj.symm
      exact hwne (hclosed a w ha4 ((D.mem_neighborFinset w a).mp ha).symm)
    · exact isClique_compl_neighborFinset D htri w ha hb hab
  have hScard : 7 ≤ S.card := by
    change 7 ≤ (D.neighborFinset y ∪ D.neighborFinset w).card
    rw [Finset.card_union_of_disjoint hdisj, D.card_neighborFinset_eq_degree, D.card_neighborFinset_eq_degree, hdy]
    omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
  exact hfree T ⟨hS_ind.subset (Finset.coe_subset.mpr hTS), hTcard⟩

private lemma edge_card_eq_induce_add_nbhd (y : V) (htri : D.CliqueFree 3) :
    D.edgeFinset.card =
      (D.induce (Dᶜ.neighborFinset y : Set V)).edgeFinset.card +
        ∑ z ∈ D.neighborFinset y, D.degree z := by
  classical
  set B := Dᶜ.neighborFinset y
  set N := D.neighborFinset y
  have hdisjNB : Disjoint N B := by
    rw [Finset.disjoint_left]
    intro w hwN hwB
    exact ((Dᶜ.mem_neighborFinset y w).mp hwB).2 ((D.mem_neighborFinset y w).mp hwN)
  have hsumB : ∑ x ∈ B, D.degree x =
      2 * (D.induce (B : Set V)).edgeFinset.card + ∑ z ∈ N, (D.degree z - 1) := by
    have hdeg_split : ∀ x ∈ B,
        D.degree x = (D.neighborFinset x ∩ B).card + (D.neighborFinset x ∩ N).card := by
      intro x hx
      have hpart : D.neighborFinset x = (D.neighborFinset x ∩ B) ∪ (D.neighborFinset x ∩ N) := by
        ext w
        simp only [mem_union, mem_inter, B, N, Dᶜ.mem_neighborFinset, D.mem_neighborFinset]
        constructor
        · intro hxw
          have hwy : w ≠ y := by
            intro h; rw [h] at hxw
            exact ((Dᶜ.mem_neighborFinset y x).mp hx).2 hxw.symm
          by_cases hyw : D.Adj y w
          · exact Or.inr ⟨hxw, hyw⟩
          · exact Or.inl ⟨hxw, Ne.symm hwy, hyw⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      rw [← D.card_neighborFinset_eq_degree,
          ← Finset.card_union_of_disjoint (hdisjNB.symm.mono inter_subset_right inter_subset_right),
          ← hpart]
    rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib]
    congr 1
    · have hKsum := (D.induce (B : Set V)).sum_degrees_eq_twice_card_edges
      rw [← hKsum]
      have hbij : ∀ x : ↥(B : Set V), (D.neighborFinset x.val ∩ B).card = (D.induce (B : Set V)).degree x := by
        intro x
        rw [← (D.induce (B : Set V)).card_neighborFinset_eq_degree]
        symm
        exact Finset.card_bij (fun (w : ↥(B : Set V)) _ => w.val)
          (fun w hw => Finset.mem_inter.mpr ⟨(D.mem_neighborFinset x.val w.val).mpr ((D.induce (B : Set V)).mem_neighborFinset x w |>.mp hw), w.property⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun w hw => ⟨⟨w, (Finset.mem_inter.mp hw).2⟩,
            ((D.induce (B : Set V)).mem_neighborFinset x ⟨w, (Finset.mem_inter.mp hw).2⟩).mpr
              ((D.mem_neighborFinset x.val w).mp (Finset.mem_inter.mp hw).1), rfl⟩)
      calc ∑ x ∈ B, (D.neighborFinset x ∩ B).card
          = ∑ x : ↥(B : Set V), (D.neighborFinset x.val ∩ B).card := by
              simpa using (Finset.sum_coe_sort B (fun x => (D.neighborFinset x ∩ B).card)).symm
        _ = ∑ x : ↥(B : Set V), (D.induce (B : Set V)).degree x :=
              Finset.sum_congr rfl (fun x _ => hbij x)
    · have hswap : ∑ x ∈ B, (D.neighborFinset x ∩ N).card =
          ∑ z ∈ N, (D.neighborFinset z ∩ B).card := by
        have h1 : ∀ x ∈ B, (D.neighborFinset x ∩ N).card = ∑ z ∈ N, if D.Adj x z then 1 else 0 := by
          intro x _
          rw [← Finset.card_filter]; congr 1; ext z; simp [D.mem_neighborFinset, and_comm]
        have h2 : ∀ z ∈ N, (D.neighborFinset z ∩ B).card = ∑ x ∈ B, if D.Adj x z then 1 else 0 := by
          intro z _
          rw [← Finset.card_filter]; congr 1; ext x; simp [D.mem_neighborFinset, SimpleGraph.adj_comm, and_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
      rw [hswap]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hzy : D.Adj z y := ((D.mem_neighborFinset y z).mp hz).symm
      have hmem : y ∈ D.neighborFinset z := (D.mem_neighborFinset z y).mpr hzy
      have hpart : D.neighborFinset z ∩ B = (D.neighborFinset z).erase y := by
        ext w
        simp only [mem_inter, mem_erase, B, Dᶜ.mem_neighborFinset, D.mem_neighborFinset]
        constructor
        · rintro ⟨hwz, hwy, _⟩; exact ⟨hwy.symm, hwz⟩
        · rintro ⟨hwy, hwz⟩
          refine ⟨hwz, hwy.symm, fun hyw => htri {y, z, w} ?_⟩
          rw [SimpleGraph.is3Clique_triple_iff]
          exact ⟨hzy.symm, hyw, hwz⟩
      rw [hpart, Finset.card_erase_of_mem hmem, D.card_neighborFinset_eq_degree]
  have hsum_all : ∑ x : V, D.degree x = D.degree y + ∑ z ∈ N, D.degree z + ∑ x ∈ B, D.degree x := by
    have hpart : (univ : Finset V) = insert y (N ∪ B) := by
      ext x
      simp only [mem_univ, mem_insert, mem_union, B, N, Dᶜ.mem_neighborFinset, D.mem_neighborFinset, true_iff]
      by_cases hxy : x = y
      · exact Or.inl hxy
      · by_cases ha : D.Adj y x
        · exact Or.inr (Or.inl ha)
        · exact Or.inr (Or.inr ⟨Ne.symm hxy, ha⟩)
    have hny : y ∉ N ∪ B := by simp [B, N, Dᶜ.mem_neighborFinset, D.mem_neighborFinset]
    rw [hpart, Finset.sum_insert hny, Finset.sum_union hdisjNB, add_assoc]
  have hminus1 : ∑ z ∈ N, (D.degree z - 1) + D.degree y = ∑ z ∈ N, D.degree z := by
    have hpos : ∀ z ∈ N, 1 ≤ D.degree z := by
      intro z hz
      have h1 := Finset.card_pos.mpr ⟨y, (D.mem_neighborFinset z y).mpr ((D.mem_neighborFinset y z).mp hz).symm⟩
      rwa [D.card_neighborFinset_eq_degree] at h1
    have hadd : ∑ z ∈ N, ((D.degree z - 1) + 1) = ∑ z ∈ N, D.degree z :=
      Finset.sum_congr rfl fun z hz => Nat.sub_add_cancel (hpos z hz)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, D.card_neighborFinset_eq_degree] at hadd
    exact hadd
  have htot := D.sum_degrees_eq_twice_card_edges
  linarith

private lemma mult_add_deg_eq_seven (M : I → Finset V)
    (hV : Fintype.card V = 20) (hI : Fintype.card I = 7)
    (he49 : D.edgeFinset.card = 49) (hM6 : ∀ i, (M i).card = 6)
    (hcol : ∀ x, (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) (x : V) :
    (univ.filter fun i => x ∈ M i).card + D.degree x = 7 := by
  have hsum_m : ∑ u : V, (univ.filter fun i => u ∈ M i).card = 42 := by
    have hswap : ∑ u : V, (univ.filter fun i => u ∈ M i).card = ∑ i : I, (M i).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hswap]
    simp [hM6, hI]
  have hsum_d : ∑ u : V, D.degree u = 98 := by
    rw [D.sum_degrees_eq_twice_card_edges, he49]
  have hsum : ∑ u : V, ((univ.filter fun i => u ∈ M i).card + D.degree u) = ∑ _u : V, 7 := by
    rw [Finset.sum_add_distrib, hsum_m, hsum_d]
    simp [hV]
  exact (Finset.sum_eq_sum_iff_of_le (fun u _ => hcol u)).mp hsum x (Finset.mem_univ x)

end Helpers

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2.H3 := by
  intro h1 h2 V I _ _ _ _ D _ y M hV hI htri hfree he42 he49 hdy hmin htop hB hmax hM49 hcol
  have hbounds : ∀ u, 4 ≤ D.degree u ∧ D.degree u ≤ 6 := by
    intro u; have := hmin u; have := hcol u; omega
  have hedge_eq := edge_card_eq_induce_add_nbhd D y htri
  have hle_sum : D.edgeFinset.card ≤ 31 + ∑ z ∈ D.neighborFinset y, D.degree z := by
    have hk : (D.induce (Dᶜ.neighborFinset y : Set V)).edgeFinset.card ≤ 31 := hB.2.2.2
    omega
  have hge17 : 17 ≤ ∑ z ∈ D.neighborFinset y, D.degree z :=
    nbhd_deg_sum_ge_17 D y hV htri hfree he42 hdy (by intro u; rw [← hdy]; exact hmin u)
      (by intro u hu; exact htop u (by rw [hu, hdy]))
  by_cases h49 : D.edgeFinset.card = 49
  · have hge18 : 18 ≤ ∑ z ∈ D.neighborFinset y, D.degree z := by omega
    have hM6 := hM49 h49
    have hcol7 : ∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
        (univ.filter fun i => x ∈ M i).card + D.degree x = 7 := fun x =>
      ⟨(hcol x).1, mult_add_deg_eq_seven D M hV hI h49 hM6 (fun u => (hcol u).2) x⟩
    exact h1 V I D y M hV hI htri hfree h49 hdy hbounds
      (fun u hu => htop u (by rw [hu, hdy])) hge18 hB hmax hM6 hcol7
  · have hle48 : D.edgeFinset.card ≤ 48 := by omega
    exact h2 V I D y M hV hI htri hfree he42 hle48 hdy hbounds
      (fun u hu => htop u (by rw [hu, hdy])) hge17 hle_sum hB hmax hcol

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1
