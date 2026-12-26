import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2` (`2B-SubA`)
-/


/-
# Edge Partition & Theorem C1 Sum Helpers (`OddEdgeSplit.lean`)

Clean, zero-dependency (`import Mathlib`) helpers for assembling `r_o = 1` and `r_o = 2`:
1. `card_edgeFinset_partition2`: for disjoint `A, B` covering `Finset.univ`:
     `e(G) = e(G[A]) + e(G[B]) + cross(A, B)`.
2. `card_edgeFinset_partition3`: for pairwise disjoint `A, B, C` covering `Finset.univ`:
     `e(G) = e(G[A]) + e(G[B]) + e(G[C]) + cross(A, B) + cross(A, C) + cross(B, C)`.
3. `cross_sum_of_c1_pair`: given `∀ u v ∈ W, u ≠ v → 8 * min(d(u), d(v)) ≤ 3 * L + 25`
   and `∀ u ∈ W, 2 * d(u) ≤ L - 1`, proves `8 * ∑ u ∈ W, d(u) ≤ W.card * (3 * L + 25) + L`.
4. `cross_sum_of_deg_cap`: given `∀ u ∈ W, c * d(u) ≤ B`, proves `c * ∑ u ∈ W, d(u) ≤ W.card * B`.
-/

namespace OddEdgeSplit

open SimpleGraph Finset

def crossEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ a ∈ A, (B.filter (G.Adj a)).card

lemma crossEdges_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  have h1 : crossEdges G A B = ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
    unfold crossEdges
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => by rw [Finset.card_filter])
  have h2 : crossEdges G B A = ((B ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card := by
    unfold crossEdges
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun b _ => by rw [Finset.card_filter])
  rw [h1, h2]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p1 _ p2 _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩, rfl⟩

lemma crossEdges_union_left {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A1 A2 B : Finset V} (hd : Disjoint A1 A2) :
    crossEdges G (A1 ∪ A2) B = crossEdges G A1 B + crossEdges G A2 B :=
  Finset.sum_union hd

lemma crossEdges_union_right {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B1 B2 : Finset V} (hd : Disjoint B1 B2) :
    crossEdges G A (B1 ∪ B2) = crossEdges G A B1 + crossEdges G A B2 := by
  rw [crossEdges_symm, crossEdges_union_left G hd, crossEdges_symm G B1 A, crossEdges_symm G B2 A]

lemma sum_induce_degrees_eq_twice_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ a ∈ A, (A.filter (G.Adj a)).card = 2 * (G.induce (A : Set V)).edgeFinset.card := by
  have hsum := (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges
  rw [← hsum]
  symm
  refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x _; exact x.2
  · intro x1 _ x2 _ h; exact Subtype.ext h
  · intro a ha; exact ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
  · intro x _
    rw [← (G.induce (A : Set V)).card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      have hadj : G.Adj x.val y.val := (SimpleGraph.mem_neighborFinset (G.induce (A : Set V)) x y).mp hy
      exact Finset.mem_filter.mpr ⟨y.2, hadj⟩
    · intro y1 _ y2 _ h; exact Subtype.ext h
    · intro b hb
      exact ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hb).2, rfl⟩

lemma card_edgeFinset_partition2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hd : Disjoint A B) (hcov : A ∪ B = Finset.univ) :
    G.edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card +
      crossEdges G A B := by
  have hdeg : ∀ v : V, G.degree v = (A.filter (G.Adj v)).card + (B.filter (G.Adj v)).card := by
    intro v
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd))]
    congr 1; ext u
    have hu : u ∈ A ∨ u ∈ B := Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ u)
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hadj; rcases hu with hA | hB; exact Or.inl ⟨hA, hadj⟩; exact Or.inr ⟨hB, hadj⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← hcov, Finset.sum_union hd] at hsum
  have hA : ∑ a ∈ A, G.degree a = 2 * (G.induce (A : Set V)).edgeFinset.card + crossEdges G A B := by
    rw [Finset.sum_congr rfl (fun a _ => hdeg a), Finset.sum_add_distrib,
        sum_induce_degrees_eq_twice_edges G A]
    rfl
  have hB : ∑ b ∈ B, G.degree b = crossEdges G B A + 2 * (G.induce (B : Set V)).edgeFinset.card := by
    rw [Finset.sum_congr rfl (fun b _ => hdeg b), Finset.sum_add_distrib,
        sum_induce_degrees_eq_twice_edges G B]
    rfl
  rw [hA, hB, crossEdges_symm G B A] at hsum
  omega

lemma card_edgeFinset_partition3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : A ∪ B ∪ C = Finset.univ) :
    G.edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card +
      (G.induce (C : Set V)).edgeFinset.card +
      crossEdges G A B + crossEdges G A C + crossEdges G B C := by
  have hAB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have h1 := card_edgeFinset_partition2 G hAB_C hcov
  have hAB_ind : (G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card +
      crossEdges G A B := by
    let A' : Finset ↑(A ∪ B : Finset V) := Finset.univ.filter (fun x => x.val ∈ A)
    let B' : Finset ↑(A ∪ B : Finset V) := Finset.univ.filter (fun x => x.val ∈ B)
    have hd' : Disjoint A' B' := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
    have hcov' : A' ∪ B' = Finset.univ := by
      ext x; simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.mem_union.mp x.2
    have h2 := card_edgeFinset_partition2 (G.induce ((A ∪ B : Finset V) : Set V)) hd' hcov'
    have hA_eq : ((G.induce ((A ∪ B : Finset V) : Set V)).induce (A' : Set ↑((A ∪ B : Finset V) : Set V))).edgeFinset.card =
        (G.induce (A : Set V)).edgeFinset.card := by
      let e : ↑(A' : Set ↑((A ∪ B : Finset V) : Set V)) ≃ ↑(A : Set V) :=
        { toFun := fun x => ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y => ⟨⟨y.val, Finset.mem_union_left B y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      refine Finset.card_bij (fun ed _ => Sym2.map e ed) ?_ ?_ ?_
      · intro ed hed; induction ed using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk]
          have hadj : G.Adj a.1.val b.1.val := SimpleGraph.mem_edgeFinset.mp hed
          exact SimpleGraph.mem_edgeFinset.mpr hadj
      · intro e1 _ e2 _ h; exact Sym2.map.injective e.injective h
      · intro ed hed; induction ed using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a.val b.val := SimpleGraph.mem_edgeFinset.mp hed
          refine ⟨s(e.symm a, e.symm b), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
          rw [Sym2.map_mk, e.apply_symm_apply, e.apply_symm_apply]
    have hB_eq : ((G.induce ((A ∪ B : Finset V) : Set V)).induce (B' : Set ↑((A ∪ B : Finset V) : Set V))).edgeFinset.card =
        (G.induce (B : Set V)).edgeFinset.card := by
      let e : ↑(B' : Set ↑((A ∪ B : Finset V) : Set V)) ≃ ↑(B : Set V) :=
        { toFun := fun x => ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y => ⟨⟨y.val, Finset.mem_union_right A y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      refine Finset.card_bij (fun ed _ => Sym2.map e ed) ?_ ?_ ?_
      · intro ed hed; induction ed using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk]
          have hadj : G.Adj a.1.val b.1.val := SimpleGraph.mem_edgeFinset.mp hed
          exact SimpleGraph.mem_edgeFinset.mpr hadj
      · intro e1 _ e2 _ h; exact Sym2.map.injective e.injective h
      · intro ed hed; induction ed using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a.val b.val := SimpleGraph.mem_edgeFinset.mp hed
          refine ⟨s(e.symm a, e.symm b), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
          rw [Sym2.map_mk, e.apply_symm_apply, e.apply_symm_apply]
    have hcr_eq : crossEdges (G.induce ((A ∪ B : Finset V) : Set V)) A' B' = crossEdges G A B := by
      unfold crossEdges
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x1 _ x2 _ h; exact Subtype.ext h
      · intro a ha; exact ⟨⟨a, Finset.mem_union_left B ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      · intro x _
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2,
            (Finset.mem_filter.mp hy).2⟩
        · intro y1 _ y2 _ h; exact Subtype.ext h
        · intro b hb
          exact ⟨⟨b, Finset.mem_union_right A (Finset.mem_filter.mp hb).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).1⟩,
              (Finset.mem_filter.mp hb).2⟩, rfl⟩
    omega
  rw [h1, hAB_ind, crossEdges_union_left G hAB]
  omega

/-- Theorem C1 sum bound: if at most one `u ∈ W` has `8 * d(u) > 3 * L + 25` and every `u ∈ W`
has `2 * d(u) ≤ L - 1`, then `8 * ∑ u ∈ W, d(u) ≤ W.card * (3 * L + 25) + L`. -/
lemma cross_sum_of_c1_pair {V : Type*} [DecidableEq V] (W : Finset V) (d : V → ℕ) (L : ℕ)
    (hcap : ∀ u ∈ W, 2 * d u ≤ L - 1)
    (hpair : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → 8 * min (d u) (d v) ≤ 3 * L + 25) :
    8 * (∑ u ∈ W, d u) ≤ W.card * (3 * L + 25) + L := by
  by_cases hall : ∀ u ∈ W, 8 * d u ≤ 3 * L + 25
  · have h1 : 8 * (∑ u ∈ W, d u) = ∑ u ∈ W, (8 * d u) := Finset.mul_sum _ _ _
    have h2 : ∑ u ∈ W, (8 * d u) ≤ ∑ _u ∈ W, (3 * L + 25) := Finset.sum_le_sum hall
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  · push Not at hall
    obtain ⟨u0, hu0, hbig⟩ := hall
    have hrest : ∀ v ∈ W.erase u0, 8 * d v ≤ 3 * L + 25 := by
      intro v hv
      have hne : u0 ≠ v := (Finset.mem_erase.mp hv).1.symm
      have hvW : v ∈ W := Finset.mem_of_mem_erase hv
      have hp := hpair u0 hu0 v hvW hne
      have : min (d u0) (d v) = d v := min_eq_right (by omega)
      rw [this] at hp; exact hp
    have hsplit : ∑ u ∈ W, d u = d u0 + ∑ v ∈ W.erase u0, d v :=
      (Finset.add_sum_erase W d hu0).symm
    have hsum_rest : 8 * (∑ v ∈ W.erase u0, d v) ≤ (W.erase u0).card * (3 * L + 25) := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ W.erase u0, (8 * d v)
          ≤ ∑ _v ∈ W.erase u0, (3 * L + 25) := Finset.sum_le_sum hrest
        _ = (W.erase u0).card * (3 * L + 25) := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_e : (W.erase u0).card + 1 = W.card := by
      rw [Finset.card_erase_of_mem hu0]; have := Finset.card_pos.mpr ⟨u0, hu0⟩; omega
    have hu0_cap := hcap u0 hu0
    rw [hsplit]
    have hmul : (W.erase u0).card * (3 * L + 25) + (3 * L + 25) = W.card * (3 * L + 25) := by
      rw [← hcard_e]; ring
    omega

/-- Uniform per-vertex cap sum bound. -/
lemma cross_sum_of_deg_cap {V : Type*} [DecidableEq V] (W : Finset V) (d : V → ℕ) (c B : ℕ)
    (hcap : ∀ u ∈ W, c * d u ≤ B) :
    c * (∑ u ∈ W, d u) ≤ W.card * B := by
  rw [Finset.mul_sum]
  calc ∑ u ∈ W, (c * d u) ≤ ∑ _u ∈ W, B := Finset.sum_le_sum hcap
    _ = W.card * B := by rw [Finset.sum_const, smul_eq_mul]

/-- Bridge: `2 * e(G[image f]) = |{(i, j) : G.Adj (f i) (f j)}|`. -/
lemma twice_induce_image_edges_eq_pairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (f : Fin L ↪ V) :
    2 * (G.induce ((Finset.univ.image f : Finset V) : Set V)).edgeFinset.card =
      ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card := by
  rw [← sum_induce_degrees_eq_twice_edges G (Finset.univ.image f), Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun v hv => (Finset.mem_image.mp (Finset.mem_filter.mp hv).1).choose) ?_ ?_ ?_
  · intro v hv
    have hspec := (Finset.mem_image.mp (Finset.mem_filter.mp hv).1).choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hspec.2]; exact (Finset.mem_filter.mp hv).2⟩
  · intro v1 hv1 v2 hv2 heq
    have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hv1).1).choose_spec.2
    have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hv2).1).choose_spec.2
    rw [← h1, ← h2, heq]
  · intro j hj
    refine ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩, ?_⟩
    apply f.injective
    exact (Finset.mem_image.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩)).1).choose_spec.2

/-- Bridge: `crossEdges G W (image f) = ∑ u ∈ W, |{x : G.Adj u (f x)}|`. -/
lemma crossEdges_image_eq_sum {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) {L : ℕ} (f : Fin L ↪ V) :
    crossEdges G W (Finset.univ.image f) =
      ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card := by
  unfold crossEdges
  refine Finset.sum_congr rfl (fun u _ => ?_)
  refine Finset.card_bij (fun v hv => (Finset.mem_image.mp (Finset.mem_filter.mp hv).1).choose) ?_ ?_ ?_
  · intro v hv
    have hspec := (Finset.mem_image.mp (Finset.mem_filter.mp hv).1).choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hspec.2]; exact (Finset.mem_filter.mp hv).2⟩
  · intro v1 hv1 v2 hv2 heq
    have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hv1).1).choose_spec.2
    have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hv2).1).choose_spec.2
    rw [← h1, ← h2, heq]
  · intro j hj
    refine ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩, ?_⟩
    apply f.injective
    exact (Finset.mem_image.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩)).1).choose_spec.2

/-- Bridge: `crossEdges G (image f1) (image f2) = |{(i, j) : G.Adj (f1 i) (f2 j)}|`. -/
lemma crossEdges_image_image_eq_pairs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L1 L2 : ℕ} (f1 : Fin L1 ↪ V) (f2 : Fin L2 ↪ V) :
    crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) =
      ((Finset.univ : Finset (Fin L1 × Fin L2)).filter (fun p => G.Adj (f1 p.1) (f2 p.2))).card := by
  rw [crossEdges_image_eq_sum, Finset.sum_image (fun _ _ _ _ h => f1.injective h),
      Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => (Finset.card_filter _ _))

end OddEdgeSplit


namespace OddCycleLibD1

open SimpleGraph Finset

private lemma fin_val_zero {L : ℕ} [NeZero L] : (0 : Fin L).val = 0 := Nat.zero_mod L

/- ### Section 1: Minimal Cycle-from-List Helpers -/

private theorem cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext
        rw [hxy]
        simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]
    exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private theorem cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V} {U : Set V}
    (vs : List V) (hlen : 3 ≤ vs.length) (hnodup : vs.Nodup)
    (hmem : ∀ x ∈ vs, x ∈ U)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < vs.length), G.Adj vs[i] vs[i + 1])
    (hwrap : G.Adj vs[vs.length - 1] vs[0]) :
    cycleGraph vs.length ⊑ G.induce U := by
  have hne : NeZero vs.length := ⟨by omega⟩
  let g : Fin vs.length → ↑U := fun i => ⟨vs[i.val], hmem vs[i.val] (List.getElem_mem _)⟩
  apply cycleGraph_of_fin_adj hlen g
  · intro a b hab
    have hval : vs[a.val] = vs[b.val] := congrArg Subtype.val hab
    have hidx : a.val = b.val := (List.Nodup.getElem_inj_iff hnodup).mp hval
    exact Fin.ext hidx
  · intro i
    show G.Adj vs[i.val] vs[(i + 1).val]
    have hi := i.isLt
    by_cases hlt : i.val + 1 < vs.length
    · have hadd : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        exact Nat.mod_eq_of_lt hlt
      simp only [hadd]
      exact hchain i.val hlt
    · have hadd : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        have : i.val + 1 = vs.length := by omega
        rw [this, Nat.mod_self]
      have heq : i.val = vs.length - 1 := by omega
      simp only [hadd, heq]
      exact hwrap

private lemma mod_eq_cancel_add {L a i j : ℕ} (hi : i < L) (hj : j < L)
    (h : (a + i) % L = (a + j) % L) : i = j := by
  have hme : i ≡ j [MOD L] := Nat.ModEq.add_left_cancel' a h
  have hmod : i % L = j % L := hme
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod

private def cycArc {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) : List V :=
  (List.range len).map (fun i => f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩)

private lemma cycArc_length {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) :
    (cycArc f a len).length = len := by simp [cycArc]

private lemma cycArc_getElem {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len i : ℕ)
    (hi : i < (cycArc f a len).length) :
    (cycArc f a len)[i] = f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simp [cycArc]

private lemma cycArc_nodup {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) (hlen : len ≤ L) :
    (cycArc f a len).Nodup := by
  rw [cycArc, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  exact mod_eq_cancel_add (by omega) (by omega) (congrArg Fin.val (f.injective heq))

private lemma cycArc_chain {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : Fin L ↪ V) (hadj : ∀ j : Fin L, G.Adj (f j) (f (j + 1))) (a len : ℕ) :
    (cycArc f a len).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [cycArc_length] at hi
  simp only [cycArc_getElem]
  have hnext : (⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) + 1 =
      ⟨(a + (i + 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [← hnext]
  exact hadj _

private lemma isChain_reverse_symm {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 := hl (l.length - 1 - (i + 1)) (by omega)
  have h2 := h1.symm
  have hidx : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
  convert h2 using 2; omega

private lemma isChain_append {V : Type*} {G : SimpleGraph V} (A B : List V)
    (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (hlink : ∀ (hneA : A ≠ []) (hneB : B ≠ []), G.Adj (A.getLast hneA) (B.head hneB)) :
    (A ++ B).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hA hB ⊢
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < A.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hA i h1
  · by_cases h2 : i < A.length
    · have hiA : i = A.length - 1 := by omega
      have hiB : i + 1 - A.length = 0 := by omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have hneA : A ≠ [] := by intro h; simp [h] at h2
      have hneB : B ≠ [] := by intro h; simp [h] at hi; omega
      have hL1 : A[i] = A.getLast hneA := by simp only [hiA]; exact (List.getLast_eq_getElem hneA).symm
      have hH2 : B[i + 1 - A.length] = B.head hneB := by simp only [hiB]; exact (List.head_eq_getElem_zero hneB).symm
      rw [hL1, hH2]
      exact hlink hneA hneB
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have : i + 1 - A.length = (i - A.length) + 1 := by omega
      simp only [this]
      exact hB (i - A.length) (by omega)

/-- Convert `Fin L ↪ V` to `ZMod L ↪ V` and back. -/
private def finToZModEmb {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) : ZMod L ↪ V :=
  ⟨fun z => f ⟨z.val, ZMod.val_lt z⟩, fun a b h => by
    have hv : a.val = b.val := congrArg Fin.val (f.injective h)
    exact (ZMod.val_injective L) hv⟩

private lemma finToZModEmb_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : Fin L ↪ V) (hadj : ∀ j : Fin L, G.Adj (f j) (f (j + 1))) (z : ZMod L) :
    G.Adj (finToZModEmb f z) (finToZModEmb f (z + 1)) := by
  show G.Adj (f ⟨z.val, ZMod.val_lt z⟩) (f ⟨(z + 1).val, ZMod.val_lt (z + 1)⟩)
  have hnext : (⟨z.val, ZMod.val_lt z⟩ : Fin L) + 1 = ⟨(z + 1).val, ZMod.val_lt (z + 1)⟩ := by
    apply Fin.ext
    dsimp only
    rw [Fin.val_add, Fin.val_one', ZMod.val_add, ZMod.val_one'' (by omega : L ≠ 1)]
    have h1 : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
    dsimp only; rw [h1]
  rw [← hnext]
  exact hadj _

private def zmodToFinEmb {V : Type*} {L : ℕ} [NeZero L] (fz : ZMod L ↪ V) : Fin L ↪ V :=
  ⟨fun i => fz (i.val : ZMod L), fun a b h => by
    have h1 : (a.val : ZMod L) = (b.val : ZMod L) := fz.injective h
    have h2 : (a.val : ZMod L).val = (b.val : ZMod L).val := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at h2
    exact Fin.ext h2⟩

private lemma zmodToFinEmb_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (fz : ZMod L ↪ V) (hadj : ∀ z : ZMod L, G.Adj (fz z) (fz (z + 1))) (j : Fin L) :
    G.Adj (zmodToFinEmb fz j) (zmodToFinEmb fz (j + 1)) := by
  show G.Adj (fz (j.val : ZMod L)) (fz ((j + 1).val : ZMod L))
  have hnext : ((j + 1).val : ZMod L) = (j.val : ZMod L) + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
  rw [hnext]
  exact hadj _

/- ### Section 2: Degree Bound `e(O) <= k * L` -/

private lemma odd_cycle_of_even_chord {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (x : Fin L) (d : ℕ) (hd_lo : 2 ≤ d) (hd_hi : d ≤ L - 3)
    (hch : G.Adj (f x) (f ⟨(x.val + d) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) :
    cycleGraph (d + 1) ⊑ G.induce U := by
  let vs := cycArc f x.val (d + 1)
  have hlen : vs.length = d + 1 := cycArc_length f x.val (d + 1)
  have hnodup : vs.Nodup := cycArc_nodup f x.val (d + 1) (by omega)
  have hvs_mem : ∀ v ∈ vs, v ∈ U := by
    intro v hv
    simp only [vs, cycArc, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv
    exact hmem _
  have hch_vs := List.isChain_iff_getElem.mp (cycArc_chain (by omega) f hadj x.val (d + 1))
  have hwrap : G.Adj vs[vs.length - 1] vs[0] := by
    simp only [vs, cycArc_length, cycArc_getElem, Nat.add_zero]
    have h0 : (⟨x.val % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = x := by
      apply Fin.ext; exact Nat.mod_eq_of_lt x.isLt
    have hd1 : d + 1 - 1 = d := by omega
    simp only [h0, hd1]
    exact hch.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem hch_vs hwrap
  rwa [hlen] at hcyc

/-- Degree bound: every vertex of a shortest odd cycle `O` of odd length `L >= 2*k + 3` has
`<= 2*k` neighbors on `O`, so `|{(x, y) : G.Adj (f x) (f y)}| <= 2 * k * L`. -/
theorem cycle_chord_deg_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {k L : ℕ} [NeZero L]
    (hk : 2 ≤ k) (hL_odd : Odd L) (hL_ge : 2 * k + 3 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U)) :
    ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤ 2 * k * L := by
  have hfib : ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card =
      ∑ x : Fin L, ((Finset.univ : Finset (Fin L)).filter (fun y => G.Adj (f x) (f y))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    congr 1; ext x; rw [Finset.card_filter]
  rw [hfib]
  calc ∑ x : Fin L, ((Finset.univ : Finset (Fin L)).filter (fun y => G.Adj (f x) (f y))).card
      ≤ ∑ _x : Fin L, 2 * k := by
        apply Finset.sum_le_sum
        intro x _
        let N := (Finset.univ : Finset (Fin L)).filter (fun y => G.Adj (f x) (f y))
        let Allowed := ({1, L - 1} : Finset ℕ) ∪
          ((Finset.range (k - 1)).image (fun i => 2 * i + 2)) ∪
          ((Finset.range (k - 1)).image (fun i => L - 2 * k + 2 * i + 2))
        have hmaps : Set.MapsTo (fun y : Fin L => (y - x).val) (N : Set (Fin L)) (Allowed : Set ℕ) := by
          intro y hy
          simp only [Finset.mem_coe, N, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hne : y ≠ x := fun h => by subst h; exact G.loopless.irrefl _ hy
          have hd_pos : 0 < (y - x).val := by
            by_contra h0
            have : y - x = 0 := Fin.ext (by rw [fin_val_zero]; omega)
            exact hne (sub_eq_zero.mp this)
          have hd_lt : (y - x).val < L := (y - x).isLt
          have hxy : y = ⟨(x.val + (y - x).val) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            apply Fin.ext
            have hadd : (x + (y - x)).val = (x.val + (y - x).val) % L := Fin.val_add _ _
            rwa [add_sub_cancel] at hadd
          have hch1 : G.Adj (f x) (f ⟨(x.val + (y - x).val) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
            rwa [← hxy]
          have hpos2 : 0 < (x - y).val := by
            by_contra h0
            have : x - y = 0 := Fin.ext (by rw [fin_val_zero]; omega)
            exact hne (sub_eq_zero.mp this).symm
          have hyx_val : (x - y).val = L - (y - x).val := by
            have hadd : ((y - x) + (x - y)).val = ((y - x).val + (x - y).val) % L := Fin.val_add _ _
            have h0 : (y - x) + (x - y) = 0 := by abel
            rw [h0, fin_val_zero] at hadd
            have hlt2 := (x - y).isLt
            have hdm := (Nat.div_add_mod ((y - x).val + (x - y).val) L).symm
            have hq1 : ((y - x).val + (x - y).val) / L = 1 := by nlinarith
            rw [hq1, mul_one, ← hadd, add_zero] at hdm
            omega
          have hyx_eq : x = ⟨(y.val + (L - (y - x).val)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            apply Fin.ext
            have hadd : (y + (x - y)).val = (y.val + (x - y).val) % L := Fin.val_add _ _
            rw [add_sub_cancel, hyx_val] at hadd
            exact hadd
          have hch2 : G.Adj (f y) (f ⟨(y.val + (L - (y - x).val)) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
            rw [← hyx_eq]; exact hy.symm
          rcases hL_odd with ⟨m, hmL⟩
          let d := (y - x).val
          simp only [Finset.mem_coe, Allowed, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_range]
          by_cases h1 : d = 1
          · left; left; left; exact h1
          · by_cases hL1 : d = L - 1
            · left; left; right; exact hL1
            · by_cases hev : d % 2 = 0
              · by_cases hbig : 2 * k ≤ d
                · exfalso
                  have hcyc := odd_cycle_of_even_chord (by omega) f hmem hadj x d (by omega) (by omega) hch1
                  exact hno (d + 1) ⟨d / 2, by omega⟩ (by omega) (by omega) hcyc
                · left; right; exact ⟨d / 2 - 1, by omega, by omega⟩
              · by_cases hsmall : d ≤ L - 2 * k
                · exfalso
                  have hcyc := odd_cycle_of_even_chord (by omega) f hmem hadj y (L - d) (by omega) (by omega) hch2
                  exact hno (L - d + 1) ⟨(L - d) / 2, by omega⟩ (by omega) (by omega) hcyc
                · right; exact ⟨(d - (L - 2 * k + 2)) / 2, by omega, by omega⟩
        have hinj : Set.InjOn (fun y : Fin L => (y - x).val) (N : Set (Fin L)) := by
          intro a _ b _ hab
          have : a - x = b - x := Fin.ext hab
          exact sub_left_inj.mp this
        have hcard_All : Allowed.card ≤ 2 * k := by
          have h1 : ({1, L - 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
          have h2 : ((Finset.range (k - 1)).image (fun i => 2 * i + 2)).card ≤ k - 1 :=
            le_trans Finset.card_image_le (by simp)
          have h3 : ((Finset.range (k - 1)).image (fun i => L - 2 * k + 2 * i + 2)).card ≤ k - 1 :=
            le_trans Finset.card_image_le (by simp)
          have hu1 := Finset.card_union_le ({1, L - 1} : Finset ℕ) ((Finset.range (k - 1)).image (fun i => 2 * i + 2))
          have hu2 := Finset.card_union_le
            (({1, L - 1} : Finset ℕ) ∪ (Finset.range (k - 1)).image (fun i => 2 * i + 2))
            ((Finset.range (k - 1)).image (fun i => L - 2 * k + 2 * i + 2))
          dsimp only [Allowed]
          omega
        exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj) hcard_All
    _ = 2 * k * L := by simp [Nat.mul_comm]

/- ### Section 3: Explicit `C_{L-2}` Obstructions (Gap-2, 2-Chord Crossing, 4-Chord Switch) -/

private lemma gap2_pair_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (x y : Fin L) (hd_lo : 2 ≤ (y - x).val) (hd_hi : (y - x).val ≤ L - 2)
    (hx : G.Adj (f x) (f (x + 2))) (hy : G.Adj (f y) (f (y + 2))) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let d := (y - x).val
  let g : Fin L ↪ V := ⟨fun i => f (x + i), fun a b h => add_left_cancel (f.injective h)⟩
  have hg_mem : ∀ j, g j ∈ U := fun j => hmem _
  have hg_adj : ∀ j, G.Adj (g j) (g (j + 1)) := by
    intro j; show G.Adj (f (x + j)) (f (x + (j + 1)))
    rw [← add_assoc]; exact hadj (x + j)
  have hg_02 : G.Adj (g ⟨0, by omega⟩) (g ⟨2, by omega⟩) := by
    show G.Adj (f (x + ⟨0, by omega⟩)) (f (x + ⟨2, by omega⟩))
    have h0 : x + (⟨0, by omega⟩ : Fin L) = x := by apply Fin.ext; simp
    have h2 : x + (⟨2, by omega⟩ : Fin L) = x + 2 := by
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 2 < L)]
    rw [h0, h2]; exact hx
  have hg_d2 : G.Adj (g ⟨d, by omega⟩) (g ⟨(d + 2) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    show G.Adj (f (x + ⟨d, by omega⟩)) (f (x + ⟨(d + 2) % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    have hd_eq : x + (⟨d, by omega⟩ : Fin L) = y := by
      have : (⟨d, by omega⟩ : Fin L) = y - x := Fin.ext rfl
      rw [this, add_sub_cancel]
    have hd2_eq : x + (⟨(d + 2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = y + 2 := by
      have h1 : (⟨(d + 2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = (y - x) + 2 := by
        apply Fin.ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < L), d]
      rw [h1]; abel
    rw [hd_eq, hd2_eq]; exact hy
  let A1 := cycArc g 2 (d - 1)
  let A2 := cycArc g (d + 2) (L - d - 1)
  let vs := A1 ++ A2
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, cycArc_length]; omega
  have hnodup : vs.Nodup := by
    rw [List.nodup_append]
    refine ⟨cycArc_nodup g 2 (d - 1) (by omega), cycArc_nodup g (d + 2) (L - d - 1) (by omega), ?_⟩
    intro u hu v hv huv
    subst huv
    simp only [A1, A2, cycArc, List.mem_map, List.mem_range] at hu hv
    obtain ⟨i, hi, rfl⟩ := hu
    obtain ⟨j, hj, heq⟩ := hv
    have hv_eq : (d + 2 + j) % L = (2 + i) % L := congrArg Fin.val (g.injective heq)
    rw [Nat.mod_eq_of_lt (by omega : 2 + i < L)] at hv_eq
    by_cases hlt : d + 2 + j < L
    · rw [Nat.mod_eq_of_lt hlt] at hv_eq; omega
    · have hmod : (d + 2 + j) % L = d + 2 + j - L := by
        have h3 : d + 2 + j = L + (d + 2 + j - L) := by omega
        conv_lhs => rw [h3]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv_eq; omega
  have hvs_mem : ∀ v ∈ vs, v ∈ U := by
    intro v hv
    simp only [vs, List.mem_append, A1, A2, cycArc, List.mem_map] at hv
    rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hg_mem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this; omega
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this; omega
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append A1 A2 (cycArc_chain (by omega) g hg_adj _ _) (cycArc_chain (by omega) g hg_adj _ _)
    intro _ _
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [A1, A2, cycArc_length, cycArc_getElem, Nat.add_zero]
    have h1eq : (⟨(2 + (d - 1 - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨d, by omega⟩ := by
      apply Fin.ext; simp only [show 2 + (d - 1 - 1) = d by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1eq]; exact hg_d2
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hA1_ne _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ hA2_ne, List.head_append_of_ne_nil hA1_ne]
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [A1, A2, cycArc_length, cycArc_getElem, Nat.add_zero]
    have h1eq : (⟨(d + 2 + (L - d - 1 - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨0, by omega⟩ := by
      apply Fin.ext; simp only [show d + 2 + (L - d - 1 - 1) = L by omega, Nat.mod_self]
    have h2eq : (⟨2 % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨2, by omega⟩ := by
      apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    rw [h1eq, h2eq]; exact hg_02
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma card_gap2_le_two {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U)) :
    ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj (f x) (f (x + 2)))).card ≤ 2 := by
  let S := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj (f x) (f (x + 2)))
  by_contra hgt
  push Not at hgt
  change 2 < S.card at hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h2 : 2 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    have h1 : 1 ≤ ((S.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb']; omega
    obtain ⟨c, hc'⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
    exact ⟨a, ha, b, (Finset.mem_erase.mp hb').2, c, (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2,
      (Finset.mem_erase.mp hb').1.symm, (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1.symm,
      (Finset.mem_erase.mp hc').1.symm⟩
  have hclose : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (y - x).val = 1 ∨ (y - x).val = L - 1 := by
    intro x hx y hy hne
    have hpos : 0 < (y - x).val := by
      by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega))).symm
    have hlt := (y - x).isLt
    by_contra hbad
    exact hno (gap2_pair_cycle hL f hmem hadj x y (by omega) (by omega)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have h1 := hclose a ha b hb hab
  have h2 := hclose a ha c hc hac
  have h3 := hclose b hb c hc hbc
  have hcb_eq : c - b = (c - a) - (b - a) := by abel
  have hval_cb : (c - b).val = ((c - a).val + L - (b - a).val) % L := by
    rw [hcb_eq, Fin.val_sub]
    have := (b - a).isLt
    have := (c - a).isLt
    congr 1; omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have : (c - b).val = 0 := by rw [hval_cb, h1, h2]; simp [show 1 + L - 1 = L by omega]
    omega
  · have : (c - b).val = L - 2 := by
      rw [hval_cb, h1, h2, show L - 1 + L - 1 = L + (L - 2) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · have : (c - b).val = 2 := by
      rw [hval_cb, h1, h2, show 1 + L - (L - 1) = 2 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  · have : (c - b).val = 0 := by rw [hval_cb, h1, h2]; simp [show L - 1 + L - (L - 1) = L by omega]
    omega

private lemma two_chord_crossing_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (g1 a b : ℕ) (hab : a + b = 4) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hg_lo : a < g1) (hg_hi : g1 + b < L)
    (he1 : G.Adj (f ⟨0, by omega⟩) (f ⟨g1, by omega⟩))
    (he2 : G.Adj (f ⟨a, by omega⟩) (f ⟨g1 + b, by omega⟩)) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let A1 := (cycArc f a (g1 - a + 1)).reverse
  let A2 := cycArc f (g1 + b) (L - g1 - b + 1)
  let vs := A1 ++ A2
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, cycArc_length]; omega
  have hnodup : vs.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (cycArc_nodup f a (g1 - a + 1) (by omega)),
            cycArc_nodup f (g1 + b) (L - g1 - b + 1) (by omega), ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [A1, A2, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, heq⟩ := hy
    have hv : (g1 + b + j) % L = (a + i) % L := congrArg Fin.val (f.injective heq)
    rw [Nat.mod_eq_of_lt (by omega : a + i < L)] at hv
    by_cases hlt : g1 + b + j < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hmod : (g1 + b + j) % L = g1 + b + j - L := by
        have h3 : g1 + b + j = L + (g1 + b + j - L) := by omega
        conv_lhs => rw [h3]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv; omega
  have hvs_mem : ∀ x ∈ vs, x ∈ U := by
    intro x hx
    simp only [vs, List.mem_append, A1, A2, List.mem_reverse, cycArc, List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hmem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this
  have hA1_head : A1.head hA1_ne = f ⟨g1, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A1, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show a + (g1 - a + 1 - 1 - 0) = g1 by omega, Nat.mod_eq_of_lt (by omega : g1 < L)]
  have hA1_last : A1.getLast hA1_ne = f ⟨a, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A1, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show g1 - a + 1 - 1 - (g1 - a + 1 - 1) = 0 by omega, Nat.add_zero, Nat.mod_eq_of_lt (by omega : a < L)]
  have hA2_head : A2.head hA2_ne = f ⟨g1 + b, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A2, cycArc_getElem, Nat.add_zero]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hA2_last : A2.getLast hA2_ne = f ⟨0, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A2, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show g1 + b + (L - g1 - b + 1 - 1) = L by omega, Nat.mod_self]
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append A1 A2
      (isChain_reverse_symm (cycArc_chain (by omega) f hadj _ _))
      (cycArc_chain (by omega) f hadj _ _)
    intro _ _; rw [hA1_last, hA2_head]; exact he2
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hA1_ne _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ hA2_ne, List.head_append_of_ne_nil hA1_ne, hA2_last, hA1_head]
    exact he1
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma four_chord_switch_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 11 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (a1 b1 a2 b2 u2 v1 v2 : ℕ)
    (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2) (hb2 : 1 ≤ b2)
    (hsum : a1 + b1 + a2 + b2 = 6)
    (hord1 : a1 ≤ u2) (hord2 : u2 + a2 + b1 ≤ v1) (hord3 : v1 + b2 ≤ v2) (hord4 : v2 ≤ L)
    (hc1_out : G.Adj (f ⟨0, by omega⟩) (f ⟨v1, by omega⟩))
    (hc1_in : G.Adj (f ⟨a1, by omega⟩) (f ⟨v1 - b1, by omega⟩))
    (hc2_out : G.Adj (f ⟨u2, by omega⟩) (f ⟨v2 % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    (hc2_in : G.Adj (f ⟨u2 + a2, by omega⟩) (f ⟨v2 - b2, by omega⟩)) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let A1 := (cycArc f (u2 + a2) ((v1 - b1) - (u2 + a2) + 1)).reverse
  let A2 := (cycArc f v1 ((v2 - b2) - v1 + 1)).reverse
  let A3 := (cycArc f v2 (L - v2 + 1)).reverse
  let A4 := (cycArc f a1 (u2 - a1 + 1)).reverse
  let vs := (A1 ++ A2) ++ (A3 ++ A4)
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, A3, A4, cycArc_length]; omega
  have hA1_mem : ∀ x ∈ A1, ∃ (t : ℕ) (ht : t < L), u2 + a2 ≤ t ∧ t ≤ v1 - b1 ∧ x = f ⟨t, ht⟩ := by
    intro x hx
    simp only [A1, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨u2 + a2 + i, by omega, by omega, by omega, ?_⟩
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hA2_mem : ∀ x ∈ A2, ∃ (t : ℕ) (ht : t < L), v1 ≤ t ∧ t ≤ v2 - b2 ∧ x = f ⟨t, ht⟩ := by
    intro x hx
    simp only [A2, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨v1 + i, by omega, by omega, by omega, ?_⟩
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hA3_mem : ∀ x ∈ A3, x = f ⟨0, by omega⟩ ∨ ∃ (t : ℕ) (ht : t < L), v2 ≤ t ∧ x = f ⟨t, ht⟩ := by
    intro x hx
    simp only [A3, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    by_cases hlast : v2 + i = L
    · left; congr 1; apply Fin.ext; simp only [hlast, Nat.mod_self]
    · right; refine ⟨v2 + i, by omega, by omega, ?_⟩
      congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hA4_mem : ∀ x ∈ A4, ∃ (t : ℕ) (ht : t < L), a1 ≤ t ∧ t ≤ u2 ∧ x = f ⟨t, ht⟩ := by
    intro x hx
    simp only [A4, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨a1 + i, by omega, by omega, by omega, ?_⟩
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hnodup : vs.Nodup := by
    simp only [vs]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨List.nodup_reverse.mpr (cycArc_nodup f _ _ (by omega)),
             List.nodup_reverse.mpr (cycArc_nodup f _ _ (by omega)), ?_⟩,
            ⟨List.nodup_reverse.mpr (cycArc_nodup f _ _ (by omega)),
             List.nodup_reverse.mpr (cycArc_nodup f _ _ (by omega)), ?_⟩, ?_⟩
    · intro x hx y hy hxy; subst hxy
      obtain ⟨t1, _, _, _, heq1⟩ := hA1_mem x hx
      obtain ⟨t2, _, _, _, heq2⟩ := hA2_mem x hy
      have := congrArg Fin.val (f.injective (heq1.symm.trans heq2)); dsimp only at this; omega
    · intro x hx y hy hxy; subst hxy
      obtain ⟨t4, _, _, _, heq4⟩ := hA4_mem x hy
      rcases hA3_mem x hx with heq3 | ⟨t3, _, _, heq3⟩
      · have := congrArg Fin.val (f.injective (heq3.symm.trans heq4)); dsimp only at this; omega
      · have := congrArg Fin.val (f.injective (heq3.symm.trans heq4)); dsimp only at this; omega
    · intro x hx y hy hxy; subst hxy
      rw [List.mem_append] at hx hy
      rcases hx with hx1 | hx2 <;> rcases hy with hy3 | hy4
      · obtain ⟨t1, _, _, _, heq1⟩ := hA1_mem x hx1
        rcases hA3_mem x hy3 with heq3 | ⟨t3, _, _, heq3⟩
        · have := congrArg Fin.val (f.injective (heq1.symm.trans heq3)); dsimp only at this; omega
        · have := congrArg Fin.val (f.injective (heq1.symm.trans heq3)); dsimp only at this; omega
      · obtain ⟨t1, _, _, _, heq1⟩ := hA1_mem x hx1
        obtain ⟨t4, _, _, _, heq4⟩ := hA4_mem x hy4
        have := congrArg Fin.val (f.injective (heq1.symm.trans heq4)); dsimp only at this; omega
      · obtain ⟨t2, _, _, _, heq2⟩ := hA2_mem x hx2
        rcases hA3_mem x hy3 with heq3 | ⟨t3, _, _, heq3⟩
        · have := congrArg Fin.val (f.injective (heq2.symm.trans heq3)); dsimp only at this; omega
        · have := congrArg Fin.val (f.injective (heq2.symm.trans heq3)); dsimp only at this; omega
      · obtain ⟨t2, _, _, _, heq2⟩ := hA2_mem x hx2
        obtain ⟨t4, _, _, _, heq4⟩ := hA4_mem x hy4
        have := congrArg Fin.val (f.injective (heq2.symm.trans heq4)); dsimp only at this; omega
  have hvs_mem : ∀ x ∈ vs, x ∈ U := by
    intro x hx
    simp only [vs, List.mem_append, A1, A2, A3, A4, List.mem_reverse, cycArc, List.mem_map] at hx
    rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> exact hmem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this
  have hA3_ne : A3 ≠ [] := by intro h; have := congrArg List.length h; simp [A3, cycArc_length] at this
  have hA4_ne : A4 ≠ [] := by intro h; have := congrArg List.length h; simp [A4, cycArc_length] at this
  have hA1_head : A1.head hA1_ne = f ⟨v1 - b1, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A1, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show u2 + a2 + (v1 - b1 - (u2 + a2) + 1 - 1 - 0) = v1 - b1 by omega,
      Nat.mod_eq_of_lt (by omega : v1 - b1 < L)]
  have hA1_last : A1.getLast hA1_ne = f ⟨u2 + a2, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A1, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show v1 - b1 - (u2 + a2) + 1 - 1 - (v1 - b1 - (u2 + a2) + 1 - 1) = 0 by omega,
      Nat.add_zero, Nat.mod_eq_of_lt (by omega : u2 + a2 < L)]
  have hA2_head : A2.head hA2_ne = f ⟨v2 - b2, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A2, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show v1 + (v2 - b2 - v1 + 1 - 1 - 0) = v2 - b2 by omega,
      Nat.mod_eq_of_lt (by omega : v2 - b2 < L)]
  have hA2_last : A2.getLast hA2_ne = f ⟨v1, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A2, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show v2 - b2 - v1 + 1 - 1 - (v2 - b2 - v1 + 1 - 1) = 0 by omega,
      Nat.add_zero, Nat.mod_eq_of_lt (by omega : v1 < L)]
  have hA3_head : A3.head hA3_ne = f ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A3, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show v2 + (L - v2 + 1 - 1 - 0) = L by omega, Nat.mod_self]
  have hA3_last : A3.getLast hA3_ne = f ⟨v2 % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A3, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show L - v2 + 1 - 1 - (L - v2 + 1 - 1) = 0 by omega, Nat.add_zero]
  have hA4_head : A4.head hA4_ne = f ⟨u2, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A4, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show a1 + (u2 - a1 + 1 - 1 - 0) = u2 by omega, Nat.mod_eq_of_lt (by omega : u2 < L)]
  have hA4_last : A4.getLast hA4_ne = f ⟨a1, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A4, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show u2 - a1 + 1 - 1 - (u2 - a1 + 1 - 1) = 0 by omega, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega : a1 < L)]
  have hch12 : (A1 ++ A2).IsChain G.Adj := by
    apply isChain_append A1 A2
      (isChain_reverse_symm (cycArc_chain (by omega) f hadj _ _))
      (isChain_reverse_symm (cycArc_chain (by omega) f hadj _ _))
    intro _ _; rw [hA1_last, hA2_head]; exact hc2_in
  have hch34 : (A3 ++ A4).IsChain G.Adj := by
    apply isChain_append A3 A4
      (isChain_reverse_symm (cycArc_chain (by omega) f hadj _ _))
      (isChain_reverse_symm (cycArc_chain (by omega) f hadj _ _))
    intro _ _; rw [hA3_last, hA4_head]; exact hc2_out.symm
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (A1 ++ A2) (A3 ++ A4) hch12 hch34
    intro _ _
    rw [List.getLast_append_of_ne_nil _ hA2_ne, List.head_append_of_ne_nil hA3_ne, hA2_last, hA3_head]
    exact hc1_out.symm
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have h12_ne : A1 ++ A2 ≠ [] := List.append_ne_nil_of_left_ne_nil hA1_ne _
    have h34_ne : A3 ++ A4 ≠ [] := List.append_ne_nil_of_left_ne_nil hA3_ne _
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil h12_ne _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ h34_ne, List.getLast_append_of_ne_nil _ hA4_ne,
        List.head_append_of_ne_nil h12_ne, List.head_append_of_ne_nil hA1_ne, hA4_last, hA1_head]
    exact hc1_in
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

/- ### Section 4: `ZMod L` Chord Algebra + 10-Line Local Discharging -/

private lemma zmod_two_mul_inv2 {L : ℕ} [NeZero L] (hL_odd : Odd L) :
    ∃ inv2 : ZMod L, (2 : ZMod L) * inv2 = 1 := by
  rcases hL_odd with ⟨m, hm⟩
  refine ⟨((m + 1 : ℕ) : ZMod L), ?_⟩
  have h1 : (2 : ZMod L) * ((m + 1 : ℕ) : ZMod L) = ((L + 1 : ℕ) : ZMod L) := by
    push_cast; norm_cast; congr 1; omega
  rw [h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- Predicate on `ZMod L`: chord of sum `s` and gap `g` exists using inverse `inv2` of `2`. -/
private abbrev hasChZ {V : Type*} (G : SimpleGraph V) {L : ℕ} (fz : ZMod L ↪ V)
    (inv2 s : ZMod L) (g : ℕ) : Prop :=
  G.Adj (fz (inv2 * (s - (g : ZMod L)))) (fz (inv2 * (s - (g : ZMod L)) + (g : ZMod L)))

private lemma d1_cross_zmod {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (fz : ZMod L ↪ V) (hmem : ∀ z, fz z ∈ U) (hadj : ∀ z, G.Adj (fz z) (fz (z + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (inv2 : ZMod L) (h2inv : (2 : ZMod L) * inv2 = 1)
    (s : ZMod L) (g1 g2 : ℕ)
    (hg1_lo : 4 ≤ g1) (hg1_hi : g1 ≤ L - 4) (hg2_lo : 4 ≤ g2) (hg2_hi : g2 ≤ L - 4)
    (hdiff : g2 = g1 ∨ g2 = g1 + 2 ∨ g1 = g2 + 2)
    (hc1 : hasChZ G fz inv2 s g1) (hc2 : hasChZ G fz inv2 (s + 4) g2) : False := by
  let x1 : ZMod L := inv2 * (s - (g1 : ZMod L))
  let fxz : ZMod L ↪ V := ⟨fun z => fz (x1 + z), fun a b h => add_left_cancel (fz.injective h)⟩
  let fx : Fin L ↪ V := zmodToFinEmb fxz
  have hfx_mem : ∀ j, fx j ∈ U := fun j => hmem _
  have hfx_adj : ∀ j, G.Adj (fx j) (fx (j + 1)) := by
    apply zmodToFinEmb_adj (by omega) fxz
    intro z; show G.Adj (fz (x1 + z)) (fz (x1 + (z + 1)))
    rw [← add_assoc]; exact hadj (x1 + z)
  have hx1_eq : (2 : ZMod L) * x1 + (g1 : ZMod L) = s := by
    dsimp only [x1]
    calc (2 : ZMod L) * (inv2 * (s - (g1 : ZMod L))) + (g1 : ZMod L)
        = ((2 : ZMod L) * inv2) * (s - (g1 : ZMod L)) + (g1 : ZMod L) := by ring
      _ = s := by rw [h2inv]; ring
  have hfg1 : G.Adj (fx ⟨0, by omega⟩) (fx ⟨g1, by omega⟩) := by
    show G.Adj (fz (x1 + ((0 : ℕ) : ZMod L))) (fz (x1 + (g1 : ZMod L)))
    simpa [x1] using hc1
  have hcheck : ∀ (a b : ℕ), a + b = 4 → 1 ≤ a → 1 ≤ b → g1 + b = a + g2 →
      a < g1 → g1 + b < L → False := by
    intro a b hab ha1 hb1 hgb hal hbl
    have hstart2 : inv2 * (s + 4 - (g2 : ZMod L)) = x1 + (a : ZMod L) := by
      have hcast : (2 : ZMod L) * (a : ZMod L) + (g2 : ZMod L) = (g1 : ZMod L) + 4 := by
        have hnat : 2 * a + g2 = g1 + 4 := by omega
        have := congrArg (Nat.cast (R := ZMod L)) hnat
        push_cast at this; exact this
      calc inv2 * (s + 4 - (g2 : ZMod L))
          = inv2 * (((2 : ZMod L) * x1 + (g1 : ZMod L)) + 4 - (g2 : ZMod L)) := by rw [hx1_eq]
        _ = inv2 * ((2 : ZMod L) * x1 + ((g1 : ZMod L) + 4) - (g2 : ZMod L)) := by ring
        _ = inv2 * ((2 : ZMod L) * x1 + ((2 : ZMod L) * (a : ZMod L) + (g2 : ZMod L)) - (g2 : ZMod L)) := by
            rw [← hcast]
        _ = ((2 : ZMod L) * inv2) * (x1 + (a : ZMod L)) := by ring
        _ = x1 + (a : ZMod L) := by rw [h2inv, one_mul]
    have hfg2 : G.Adj (fx ⟨a, by omega⟩) (fx ⟨g1 + b, by omega⟩) := by
      show G.Adj (fz (x1 + (a : ZMod L))) (fz (x1 + ((g1 + b : ℕ) : ZMod L)))
      have hcast2 : ((g1 + b : ℕ) : ZMod L) = (a : ZMod L) + (g2 : ZMod L) := by
        rw [hgb, Nat.cast_add]
      rw [hcast2, ← add_assoc, ← hstart2]
      exact hc2
    exact hno (two_chord_crossing_cycle (by omega) fx hfx_mem hfx_adj g1 a b hab ha1 hb1 hal hbl hfg1 hfg2)
  rcases hdiff with rfl | rfl | rfl
  · exact hcheck 2 2 rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hcheck 1 3 rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hcheck 3 1 rfl (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma d1_4ch_zmod {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (fz : ZMod L ↪ V) (hmem : ∀ z, fz z ∈ U) (hadj : ∀ z, G.Adj (fz z) (fz (z + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (inv2 : ZMod L) (h2inv : (2 : ZMod L) * inv2 = 1)
    (s1 : ZMod L) (g g1 : ℕ)
    (hg_lo : 4 ≤ g) (hg_hi : g ≤ L - 8)
    (hg1 : g1 = g ∨ g1 = g + 2)
    (hc_in1 : hasChZ G fz inv2 s1 g1) (hc_out1 : hasChZ G fz inv2 s1 (g1 + 2))
    (hc_in2 : hasChZ G fz inv2 (s1 + 8) g) (hc_out2 : hasChZ G fz inv2 (s1 + 8) (g + 4)) : False := by
  let u1 : ZMod L := inv2 * (s1 - ((g1 + 2 : ℕ) : ZMod L))
  let fxz : ZMod L ↪ V := ⟨fun z => fz (u1 + z), fun a b h => add_left_cancel (fz.injective h)⟩
  let fx : Fin L ↪ V := zmodToFinEmb fxz
  have hfx_mem : ∀ j, fx j ∈ U := fun j => hmem _
  have hfx_adj : ∀ j, G.Adj (fx j) (fx (j + 1)) := by
    apply zmodToFinEmb_adj (by omega) fxz
    intro z; show G.Adj (fz (u1 + z)) (fz (u1 + (z + 1)))
    rw [← add_assoc]; exact hadj (u1 + z)
  have hu1_eq : (2 : ZMod L) * u1 + ((g1 + 2 : ℕ) : ZMod L) = s1 := by
    dsimp only [u1]
    calc (2 : ZMod L) * (inv2 * (s1 - ((g1 + 2 : ℕ) : ZMod L))) + ((g1 + 2 : ℕ) : ZMod L)
        = ((2 : ZMod L) * inv2) * (s1 - ((g1 + 2 : ℕ) : ZMod L)) + ((g1 + 2 : ℕ) : ZMod L) := by ring
      _ = s1 := by rw [h2inv]; ring
  -- Helper: recover edge in fx from hasChZ
  have hmk : ∀ (s : ZMod L) (g' p q : ℕ) (hp : p < L) (hq : q ≤ L),
      q = p + g' → (2 : ZMod L) * (u1 + (p : ZMod L)) + (g' : ZMod L) = s →
      hasChZ G fz inv2 s g' →
      G.Adj (fx ⟨p, hp⟩) (fx ⟨q % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    intro s g' p q hp hq hqp h2eq hch
    have hst : inv2 * (s - (g' : ZMod L)) = u1 + (p : ZMod L) := by
      calc inv2 * (s - (g' : ZMod L))
          = inv2 * (((2 : ZMod L) * (u1 + (p : ZMod L)) + (g' : ZMod L)) - (g' : ZMod L)) := by rw [h2eq]
        _ = ((2 : ZMod L) * inv2) * (u1 + (p : ZMod L)) := by ring
        _ = u1 + (p : ZMod L) := by rw [h2inv, one_mul]
    show G.Adj (fz (u1 + (p : ZMod L))) (fz (u1 + ((q % L : ℕ) : ZMod L)))
    have hq_cast : ((q % L : ℕ) : ZMod L) = (p : ZMod L) + (g' : ZMod L) := by
      rw [ZMod.natCast_mod, hqp, Nat.cast_add]
    rw [hq_cast, ← add_assoc, ← hst]
    exact hch
  have h_fin : ∀ (p q : ℕ) (hp : p < L) (hq : q < L),
      G.Adj (fx ⟨p, hp⟩) (fx ⟨q % L, Nat.mod_lt _ (NeZero.pos L)⟩) →
      G.Adj (fx ⟨p, hp⟩) (fx ⟨q, hq⟩) := by
    intro p q hp hq h
    have : (⟨q % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨q, hq⟩ := Fin.ext (Nat.mod_eq_of_lt hq)
    rwa [← this]
  let d0 := (g1 - g) / 2
  have hd0 : g1 = g + 2 * d0 ∧ (d0 = 0 ∨ d0 = 1) := by
    rcases hg1 with rfl | rfl
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr (by omega)⟩
  have hc1_o : G.Adj (fx ⟨0, by omega⟩) (fx ⟨g1 + 2, by omega⟩) := by
    apply h_fin 0 (g1 + 2) (by omega) (by omega)
    apply hmk s1 (g1 + 2) 0 (g1 + 2) (by omega) (by omega) (by omega) _ hc_out1
    rw [← hu1_eq]; push_cast; ring
  have hc1_i : G.Adj (fx ⟨1, by omega⟩) (fx ⟨g1 + 2 - 1, by omega⟩) := by
    apply h_fin 1 (g1 + 2 - 1) (by omega) (by omega)
    apply hmk s1 g1 1 (g1 + 2 - 1) (by omega) (by omega) (by omega) _ hc_in1
    rw [← hu1_eq]; push_cast; ring
  have hc2_o : G.Adj (fx ⟨d0 + 3, by omega⟩) (fx ⟨(g + d0 + 7) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    apply hmk (s1 + 8) (g + 4) (d0 + 3) (g + d0 + 7) (by omega) (by omega) (by omega) _ hc_out2
    rw [← hu1_eq]
    have hnat : 2 * (d0 + 3) + (g + 4) = (g1 + 2) + 8 := by omega
    have hcast := congrArg (Nat.cast (R := ZMod L)) hnat
    push_cast at hcast ⊢
    linear_combination hcast
  have hc2_i : G.Adj (fx ⟨d0 + 3 + 2, by omega⟩) (fx ⟨g + d0 + 7 - 2, by omega⟩) := by
    apply h_fin (d0 + 3 + 2) (g + d0 + 7 - 2) (by omega) (by omega)
    apply hmk (s1 + 8) g (d0 + 3 + 2) (g + d0 + 7 - 2) (by omega) (by omega) (by omega) _ hc_in2
    rw [← hu1_eq]
    have hnat : 2 * (d0 + 3 + 2) + g = (g1 + 2) + 8 := by omega
    have hcast := congrArg (Nat.cast (R := ZMod L)) hnat
    push_cast at hcast ⊢
    linear_combination hcast
  exact hno (four_chord_switch_cycle (by omega) fx hfx_mem hfx_adj
    1 1 2 2 (d0 + 3) (g1 + 2) (g + d0 + 7)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hc1_o hc1_i hc2_o hc2_i)

private lemma local_discharging_zmod {L : ℕ} [NeZero L] (u : ZMod L → ℕ)
    (hle3 : ∀ j, u j ≤ 3)
    (h1 : ∀ j, 2 ≤ u j → u (j + 1) = 0 ∧ u (j - 1) = 0)
    (h2 : ∀ j, u j = 3 → u (j + 2) ≤ 1 ∧ u (j - 2) ≤ 1) :
    ∑ j : ZMod L, u j ≤ L := by
  let c : ZMod L → ℤ := fun j =>
    (u j : ℤ) - (if 2 ≤ u j then 1 else 0) - (if u j = 3 then 1 else 0) +
    (if 2 ≤ u (j - 1) then 1 else 0) + (if u (j + 1) = 3 then 1 else 0)
  have hsum_eq : ∑ j : ZMod L, c j = ∑ j : ZMod L, (u j : ℤ) := by
    have hshift1 : ∑ j : ZMod L, (if 2 ≤ u (j - 1) then (1 : ℤ) else 0) =
        ∑ j : ZMod L, (if 2 ≤ u j then (1 : ℤ) else 0) :=
      Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ (fun _ => rfl)
    have hshift2 : ∑ j : ZMod L, (if u (j + 1) = 3 then (1 : ℤ) else 0) =
        ∑ j : ZMod L, (if u j = 3 then (1 : ℤ) else 0) :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)
    simp only [c, Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift1, hshift2]
    ring
  have hc_le : ∀ j : ZMod L, c j ≤ 1 := by
    intro j
    have hj3 := hle3 j
    by_cases h3 : u j = 3
    · have hnb := h1 j (by omega); simp only [c, h3, hnb.1, hnb.2]; norm_num
    · by_cases h2v : u j = 2
      · have hnb := h1 j (by omega); simp only [c, h2v, hnb.1, hnb.2]; norm_num
      · by_cases h1v : u j = 1
        · have hm : ¬ (2 ≤ u (j - 1)) := by
            intro hm2; have := (h1 (j - 1) hm2).1; rw [sub_add_cancel] at this; omega
          have hp : u (j + 1) ≠ 3 := by
            intro hp3; have := (h1 (j + 1) (by omega)).2; rw [add_sub_cancel_right] at this; omega
          simp only [c, h1v, hm, hp]; norm_num
        · have h0v : u j = 0 := by omega
          by_cases hp3 : u (j + 1) = 3
          · have hm1 : u (j - 1) ≤ 1 := by
              have := (h2 (j + 1) hp3).2
              have hr : j + 1 - 2 = j - 1 := by ring
              rwa [hr] at this
            have hm : ¬ (2 ≤ u (j - 1)) := by omega
            simp only [c, h0v, hp3, hm]; norm_num
          · simp only [c, h0v, hp3]; split_ifs <;> norm_num
  have hZ : (∑ j : ZMod L, (u j : ℤ)) ≤ (L : ℤ) := by
    rw [← hsum_eq]
    calc ∑ j : ZMod L, c j ≤ ∑ _j : ZMod L, (1 : ℤ) := Finset.sum_le_sum (fun j _ => hc_le j)
      _ = (L : ℤ) := by simp [ZMod.card]
  exact_mod_cast hZ

/-- Theorem D1 Part 1: for any even `g` with `4 <= g <= L - 8`, `∑_{s ∈ ZMod L} w_s <= L`. -/
private lemma d1_triple_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (fz : ZMod L ↪ V) (hmem : ∀ z, fz z ∈ U) (hadj : ∀ z, G.Adj (fz z) (fz (z + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (inv2 : ZMod L) (h2inv : (2 : ZMod L) * inv2 = 1)
    (g : ℕ) (hg_lo : 4 ≤ g) (hg_hi : g ≤ L - 8) :
    ∑ s : ZMod L, ((if hasChZ G fz inv2 s g then 1 else 0) +
                   (if hasChZ G fz inv2 s (g + 2) then 1 else 0) +
                   (if hasChZ G fz inv2 s (g + 4) then 1 else 0)) ≤ L := by
  let w : ZMod L → ℕ := fun s =>
    (if hasChZ G fz inv2 s g then 1 else 0) +
    (if hasChZ G fz inv2 s (g + 2) then 1 else 0) +
    (if hasChZ G fz inv2 s (g + 4) then 1 else 0)
  let u : ZMod L → ℕ := fun j => w (4 * j)
  have h4inv : (4 : ZMod L) * (inv2 * inv2) = 1 := by
    calc (4 : ZMod L) * (inv2 * inv2) = ((2 : ZMod L) * inv2) * ((2 : ZMod L) * inv2) := by ring
      _ = 1 := by rw [h2inv, one_mul]
  have hbij : Function.Bijective (fun j : ZMod L => (4 : ZMod L) * j) := by
    refine ⟨fun a b h => ?_, fun y => ⟨(inv2 * inv2) * y, ?_⟩⟩
    · calc a = 1 * a := (one_mul a).symm
        _ = (4 * (inv2 * inv2)) * a := by rw [h4inv]
        _ = (inv2 * inv2) * (4 * a) := by ring
        _ = (inv2 * inv2) * (4 * b) := by dsimp only at h; rw [h]
        _ = (4 * (inv2 * inv2)) * b := by ring
        _ = b := by rw [h4inv, one_mul]
    · calc (4 : ZMod L) * ((inv2 * inv2) * y) = (4 * (inv2 * inv2)) * y := by ring
        _ = y := by rw [h4inv, one_mul]
  have hsum_rew : ∑ s : ZMod L, w s = ∑ j : ZMod L, u j :=
    (Fintype.sum_equiv (Equiv.ofBijective _ hbij) u w (fun _ => rfl)).symm
  change ∑ s : ZMod L, w s ≤ L
  rw [hsum_rew]
  -- Reflection helper: reverse cycle fz' z = fz (-z) swaps hasChZ s g' with hasChZ (-s) g'
  let fz' : ZMod L ↪ V := ⟨fun z => fz (-z), fun a b h => neg_injective (fz.injective h)⟩
  have hfz'_mem : ∀ z, fz' z ∈ U := fun z => hmem (-z)
  have hfz'_adj : ∀ z, G.Adj (fz' z) (fz' (z + 1)) := by
    intro z; show G.Adj (fz (-z)) (fz (-(z + 1)))
    have hrew : -z = -(z + 1) + 1 := by ring
    rw [hrew]; exact (hadj (-(z + 1))).symm
  have hrev_ch : ∀ (s : ZMod L) (g' : ℕ), hasChZ G fz inv2 s g' → hasChZ G fz' inv2 (-s) g' := by
    intro s g' hch
    show G.Adj (fz (-(inv2 * (-s - (g' : ZMod L))))) (fz (-(inv2 * (-s - (g' : ZMod L)) + (g' : ZMod L))))
    have h1 : -(inv2 * (-s - (g' : ZMod L))) = inv2 * (s - (g' : ZMod L)) + (g' : ZMod L) := by
      calc -(inv2 * (-s - (g' : ZMod L)))
          = inv2 * (s - (g' : ZMod L)) + ((2 : ZMod L) * inv2) * (g' : ZMod L) := by ring
        _ = inv2 * (s - (g' : ZMod L)) + (g' : ZMod L) := by rw [h2inv, one_mul]
    have h2 : -(inv2 * (-s - (g' : ZMod L)) + (g' : ZMod L)) = inv2 * (s - (g' : ZMod L)) := by
      calc -(inv2 * (-s - (g' : ZMod L)) + (g' : ZMod L))
          = -(inv2 * (-s - (g' : ZMod L))) - (g' : ZMod L) := by ring
        _ = inv2 * (s - (g' : ZMod L)) := by rw [h1]; ring
    rw [h1, h2]; exact hch.symm
  -- Claim 1 helper: 2 <= w s -> w (s + 4) = 0, and 2 <= w (s + 4) -> w s = 0
  have hcross_pair : ∀ (s : ZMod L), (2 ≤ w s ∧ 1 ≤ w (s + 4)) ∨ (1 ≤ w s ∧ 2 ≤ w (s + 4)) → False := by
    intro s hpair
    have hc : ∀ g1 g2, (g1 = g ∨ g1 = g + 2 ∨ g1 = g + 4) → (g2 = g ∨ g2 = g + 2 ∨ g2 = g + 4) →
        (g2 = g1 ∨ g2 = g1 + 2 ∨ g1 = g2 + 2) → hasChZ G fz inv2 s g1 → hasChZ G fz inv2 (s + 4) g2 → False := by
      intro g1 g2 hg1 hg2 hdiff h1 h2
      have hb1 : 4 ≤ g1 ∧ g1 ≤ L - 4 := by rcases hg1 with rfl | rfl | rfl <;> omega
      have hb2 : 4 ≤ g2 ∧ g2 ≤ L - 4 := by rcases hg2 with rfl | rfl | rfl <;> omega
      exact d1_cross_zmod hL fz hmem hadj hno inv2 h2inv s g1 g2 hb1.1 hb1.2 hb2.1 hb2.2 hdiff h1 h2
    dsimp only [w] at hpair
    by_cases a0 : hasChZ G fz inv2 s g <;>
    by_cases a2 : hasChZ G fz inv2 s (g + 2) <;>
    by_cases a4 : hasChZ G fz inv2 s (g + 4) <;>
    by_cases b0 : hasChZ G fz inv2 (s + 4) g <;>
    by_cases b2 : hasChZ G fz inv2 (s + 4) (g + 2) <;>
    by_cases b4 : hasChZ G fz inv2 (s + 4) (g + 4)
    all_goals
      simp only [a0, a2, a4, b0, b2, b4, ↓reduceIte] at hpair
      first
      | omega
      | exact hc g g (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) a0 b0
      | exact hc g (g + 2) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) a0 b2
      | exact hc (g + 2) g (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) a2 b0
      | exact hc (g + 2) (g + 2) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) a2 b2
      | exact hc (g + 2) (g + 4) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) a2 b4
      | exact hc (g + 4) (g + 2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) a4 b2
      | exact hc (g + 4) (g + 4) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) a4 b4
  -- Claim 2 helper: (w s = 3 ∧ 2 <= w (s + 8)) ∨ (2 <= w s ∧ w (s + 8) = 3) -> False
  have h4ch_pair : ∀ (s : ZMod L), (w s = 3 ∧ 2 ≤ w (s + 8)) ∨ (2 ≤ w s ∧ w (s + 8) = 3) → False := by
    intro s hpair
    have hdir := fun g1 hg1 h1 h2 h3 h4 =>
      d1_4ch_zmod hL fz hmem hadj hno inv2 h2inv s g g1 hg_lo hg_hi hg1 h1 h2 h3 h4
    have hrev := fun g1 hg1 h1 h2 h3 h4 =>
      d1_4ch_zmod hL fz' hfz'_mem hfz'_adj hno inv2 h2inv (-(s + 8)) g g1 hg_lo hg_hi hg1
        (hrev_ch _ _ h3) (hrev_ch _ _ h4)
        (by rw [show -(s + 8) + 8 = -s by ring]; exact hrev_ch _ _ h1)
        (by rw [show -(s + 8) + 8 = -s by ring]; exact hrev_ch _ _ h2)
    dsimp only [w] at hpair
    by_cases a0 : hasChZ G fz inv2 s g <;>
    by_cases a2 : hasChZ G fz inv2 s (g + 2) <;>
    by_cases a4 : hasChZ G fz inv2 s (g + 4) <;>
    by_cases b0 : hasChZ G fz inv2 (s + 8) g <;>
    by_cases b2 : hasChZ G fz inv2 (s + 8) (g + 2) <;>
    by_cases b4 : hasChZ G fz inv2 (s + 8) (g + 4)
    all_goals
      simp only [a0, a2, a4, b0, b2, b4, ↓reduceIte] at hpair
      first
      | omega
      | exact hdir g (Or.inl rfl) a0 a2 b0 b4
      | exact hdir (g + 2) (Or.inr rfl) a2 a4 b0 b4
      | exact hrev g (Or.inl rfl) a0 a4 b0 b2
      | exact hrev (g + 2) (Or.inr rfl) a0 a4 b2 b4
  -- Apply local discharging!
  apply local_discharging_zmod u
  · intro j; dsimp only [u, w]; split_ifs <;> omega
  · intro j hj2
    refine ⟨?_, ?_⟩
    · by_contra hne
      have h1 : (4 : ZMod L) * (j + 1) = 4 * j + 4 := by ring
      exact hcross_pair (4 * j) (Or.inl ⟨hj2, by dsimp only [u] at hne; rw [h1] at hne; omega⟩)
    · by_contra hne
      have h1 : (4 : ZMod L) * (j - 1) + 4 = 4 * j := by ring
      exact hcross_pair (4 * (j - 1)) (Or.inr ⟨by dsimp only [u] at hne; omega, by rw [h1]; exact hj2⟩)
  · intro j hj3
    refine ⟨?_, ?_⟩
    · by_contra hgt
      have h1 : (4 : ZMod L) * (j + 2) = 4 * j + 8 := by ring
      exact h4ch_pair (4 * j) (Or.inl ⟨hj3, by dsimp only [u] at hgt; rw [h1] at hgt; omega⟩)
    · by_contra hgt
      have h1 : (4 : ZMod L) * (j - 2) + 8 = 4 * j := by ring
      exact h4ch_pair (4 * (j - 2)) (Or.inr ⟨by dsimp only [u] at hgt; omega, by rw [h1]; exact hj3⟩)

/- ### Section 5: Main Theorem D1 (`6 * e(O) <= L^2 + 6 * L`) -/

/-- Main Theorem D1: for any odd cycle `O` of odd length `L >= 13` in `G[U]`,
if `¬ (cycleGraph (L - 2) ⊑ G.induce U)`, then
`3 * |{(x, y) : G.Adj (f x) (f y)}| <= L^2 + 6 * L` (equivalently `6 * e(O) <= L^2 + 6 * L`). -/
theorem thm_d1_chord_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L]
    (hL_odd : Odd L) (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U)) :
    3 * ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤
      L * L + 6 * L := by
  obtain ⟨inv2, h2inv⟩ := zmod_two_mul_inv2 hL_odd
  let fz : ZMod L ↪ V := finToZModEmb f
  have hfz_mem : ∀ z, fz z ∈ U := fun z => hmem _
  have hfz_adj : ∀ z, G.Adj (fz z) (fz (z + 1)) := finToZModEmb_adj (by omega) f hadj
  -- Single even gap bound: for 4 <= g <= L - 4, 2 * |{s : hasChZ G fz inv2 s g}| <= L - 1
  have hsingle_gap : ∀ g : ℕ, 4 ≤ g → g ≤ L - 4 →
      2 * ((Finset.univ : Finset (ZMod L)).filter (fun s => hasChZ G fz inv2 s g)).card ≤ L - 1 := by
    intro g hg_lo hg_hi
    let S := (Finset.univ : Finset (ZMod L)).filter (fun s => hasChZ G fz inv2 s g)
    let S4 := S.image (fun s => s + 4)
    have hdisj : Disjoint S S4 := by
      rw [Finset.disjoint_left]
      intro y hyS hyS4
      simp only [S4, Finset.mem_image] at hyS4
      obtain ⟨s, hsS, rfl⟩ := hyS4
      exact d1_cross_zmod hL_ge fz hfz_mem hfz_adj hno inv2 h2inv s g g hg_lo hg_hi hg_lo hg_hi (Or.inl rfl)
        (Finset.mem_filter.mp hsS).2 (Finset.mem_filter.mp hyS).2
    have hcard4 : S4.card = S.card :=
      Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)
    have hleL : 2 * S.card ≤ L := by
      have hu := Finset.card_le_univ (S ∪ S4)
      rw [Finset.card_union_of_disjoint hdisj, hcard4, ZMod.card] at hu
      omega
    rcases hL_odd with ⟨m, hmL⟩
    change 2 * S.card ≤ L - 1
    omega
  -- Partition ordered edges of O: |Eord| = 2 * |Eeven|
  let Eord := (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))
  let Eeven := Eord.filter (fun p => (p.2 - p.1).val % 2 = 0)
  have hEord_eq : Eord.card = 2 * Eeven.card := by
    let Eodd := Eord.filter (fun p => ¬ (p.2 - p.1).val % 2 = 0)
    have hsplit : Eord.card = Eeven.card + Eodd.card :=
      (Finset.card_filter_add_card_filter_not (s := Eord) (p := fun p : Fin L × Fin L => (p.2 - p.1).val % 2 = 0)).symm
    have hbij_eo : Eodd.card = Eeven.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Eodd, Eeven, Eord, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hne : p.1 ≠ p.2 := fun h => G.loopless.irrefl (f p.2) (by have h' := hp.1; rwa [h] at h')
        have hpos1 : 0 < (p.2 - p.1).val := by
          by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega))).symm
        have hpos2 : 0 < (p.1 - p.2).val := by
          by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega)))
        have hadd : ((p.2 - p.1) + (p.1 - p.2)).val = ((p.2 - p.1).val + (p.1 - p.2).val) % L := Fin.val_add _ _
        have h0 : (p.2 - p.1) + (p.1 - p.2) = 0 := by abel
        rw [h0, fin_val_zero] at hadd
        have hlt1 := (p.2 - p.1).isLt; have hlt2 := (p.1 - p.2).isLt
        have hdm := (Nat.div_add_mod ((p.2 - p.1).val + (p.1 - p.2).val) L).symm
        have hq1 : ((p.2 - p.1).val + (p.1 - p.2).val) / L = 1 := by nlinarith
        rw [hq1, mul_one, ← hadd, add_zero] at hdm
        rcases hL_odd with ⟨m, hmL⟩
        exact ⟨hp.1.symm, by omega⟩
      · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        simp only [Eodd, Eeven, Eord, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨(p.2, p.1), ⟨hp.1.symm, ?_⟩, rfl⟩
        have hne : p.1 ≠ p.2 := fun h => G.loopless.irrefl (f p.2) (by have h' := hp.1; rwa [h] at h')
        have hpos1 : 0 < (p.2 - p.1).val := by
          by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega))).symm
        have hpos2 : 0 < (p.1 - p.2).val := by
          by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega)))
        have hadd : ((p.2 - p.1) + (p.1 - p.2)).val = ((p.2 - p.1).val + (p.1 - p.2).val) % L := Fin.val_add _ _
        have h0 : (p.2 - p.1) + (p.1 - p.2) = 0 := by abel
        rw [h0, fin_val_zero] at hadd
        have hlt1 := (p.2 - p.1).isLt; have hlt2 := (p.1 - p.2).isLt
        have hdm := (Nat.div_add_mod ((p.2 - p.1).val + (p.1 - p.2).val) L).symm
        have hq1 : ((p.2 - p.1).val + (p.1 - p.2).val) / L = 1 := by nlinarith
        rw [hq1, mul_one, ← hadd, add_zero] at hdm
        rcases hL_odd with ⟨m, hmL⟩
        dsimp only
        omega
    omega
  -- Bound Eeven by L (cycle edges) + 2 (gap 2) + sum over M = (L - 7)/2 even gaps in [4, L - 5]
  rcases hL_odd with ⟨m, hmL⟩
  let M := m - 3
  let F : ℕ → ℕ := fun t => ((Finset.univ : Finset (ZMod L)).filter (fun s => hasChZ G fz inv2 s (4 + 2 * t))).card
  have hEeven_le : Eeven.card ≤ L + 2 + ∑ t ∈ Finset.range M, F t := by
    let E_cyc := Eeven.filter (fun p => (p.2 - p.1).val = L - 1)
    let E_g2 := Eeven.filter (fun p => (p.2 - p.1).val = 2)
    let E_mid := Eeven.filter (fun p => 4 ≤ (p.2 - p.1).val ∧ (p.2 - p.1).val ≤ L - 5)
    have hcov : Eeven ⊆ E_cyc ∪ (E_g2 ∪ E_mid) := by
      intro p hp
      simp only [Finset.mem_union, E_cyc, E_g2, E_mid, Finset.mem_filter]
      have hord := (Finset.mem_filter.mp hp).1
      have hev := (Finset.mem_filter.mp hp).2
      have hadjp := (Finset.mem_filter.mp hord).2
      have hne : p.1 ≠ p.2 := fun h => G.loopless.irrefl (f p.2) (by rwa [h] at hadjp)
      have hpos : 0 < (p.2 - p.1).val := by
        by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega))).symm
      have hlt := (p.2 - p.1).isLt
      -- Gap L - 3 is impossible (single chord yields C_{L - 2}!)
      have hneL3 : (p.2 - p.1).val ≠ L - 3 := by
        intro hL3
        have hp2 : p.2 = ⟨(p.1.val + (L - 3)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          apply Fin.ext
          have hadd := Fin.val_add p.1 (p.2 - p.1)
          rw [add_sub_cancel, hL3] at hadd
          exact hadd
        have hch : G.Adj (f p.1) (f ⟨(p.1.val + (L - 3)) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
          rwa [← hp2]
        have hcyc := odd_cycle_of_even_chord (by omega) f hmem hadj p.1 (L - 3) (by omega) (le_refl _) hch
        rw [show L - 3 + 1 = L - 2 by omega] at hcyc; exact hno hcyc
      by_cases hL1 : (p.2 - p.1).val = L - 1
      · left; exact ⟨hp, hL1⟩
      · by_cases h2 : (p.2 - p.1).val = 2
        · right; left; exact ⟨hp, h2⟩
        · right; right; exact ⟨hp, by omega, by omega⟩
    have hcyc_le : E_cyc.card ≤ L := by
      have hinj : Set.InjOn (fun p : Fin L × Fin L => p.1) (E_cyc : Set (Fin L × Fin L)) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [Finset.mem_coe, E_cyc, Finset.mem_filter] at ha hb
        have hd : a.2 - a.1 = b.2 - b.1 := Fin.ext (ha.2.trans hb.2.symm)
        rw [hab] at hd; exact Prod.ext hab (sub_left_inj.mp hd)
      have hmaps : Set.MapsTo (fun p : Fin L × Fin L => p.1) (E_cyc : Set (Fin L × Fin L))
          ((Finset.univ : Finset (Fin L)) : Set (Fin L)) := fun _ _ => Finset.mem_univ _
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj
    have hg2_le : E_g2.card ≤ 2 := by
      let S2 := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj (f x) (f (x + 2)))
      have hinj : Set.InjOn (fun p : Fin L × Fin L => p.1) (E_g2 : Set (Fin L × Fin L)) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [Finset.mem_coe, E_g2, Finset.mem_filter] at ha hb
        have hd : a.2 - a.1 = b.2 - b.1 := Fin.ext (ha.2.trans hb.2.symm)
        rw [hab] at hd; exact Prod.ext hab (sub_left_inj.mp hd)
      have hmaps : Set.MapsTo (fun p : Fin L × Fin L => p.1) (E_g2 : Set (Fin L × Fin L)) (S2 : Set (Fin L)) := by
        intro p hp
        simp only [Finset.mem_coe, E_g2, Eeven, Eord, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hp2 : p.2 = p.1 + 2 := by
          have : p.2 - p.1 = 2 := by
            apply Fin.ext; rw [hp.2]; exact (Nat.mod_eq_of_lt (by omega : 2 < L)).symm
          exact eq_add_of_sub_eq' this
        rw [← hp2]; exact hp.1.1
      exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj) (card_gap2_le_two (by omega) f hmem hadj hno)
    have hmid_le : E_mid.card ≤ ∑ t ∈ Finset.range M, F t := by
      have hfib : E_mid.card =
          ∑ t ∈ Finset.range M, (E_mid.filter (fun p => (p.2 - p.1).val = 4 + 2 * t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hp
            have hev := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hr := (Finset.mem_filter.mp hp).2
            exact ⟨((p.2 - p.1).val - 4) / 2, by omega, hp, by omega⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro t1 _ t2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2; omega
      rw [hfib]
      apply Finset.sum_le_sum
      intro t ht
      rw [Finset.mem_range] at ht
      let g := 4 + 2 * t
      let toZ : Fin L × Fin L → ZMod L := fun p => (p.1.val : ZMod L) + (p.2.val : ZMod L)
      have hinj : Set.InjOn toZ ((E_mid.filter (fun p => (p.2 - p.1).val = g)) : Set (Fin L × Fin L)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        have hd_z : ∀ p : Fin L × Fin L, (p.2 - p.1).val = g →
            (p.2.val : ZMod L) - (p.1.val : ZMod L) = (g : ZMod L) := by
          intro p hp
          have h1 : p.2 = p.1 + (p.2 - p.1) := (add_sub_cancel p.1 p.2).symm
          have h2 : (p.2.val : ZMod L) = (p.1.val : ZMod L) + ((p.2 - p.1).val : ZMod L) := by
            have hv : p.2.val = (p.1.val + (p.2 - p.1).val) % L := by
              have := Fin.val_add p.1 (p.2 - p.1); rwa [add_sub_cancel] at this
            rw [hv, ZMod.natCast_mod, Nat.cast_add]
          rw [hp] at h2; linear_combination h2
        have hda := hd_z a ha.2
        have hdb := hd_z b hb.2
        have h2eq : (2 : ZMod L) * (a.1.val : ZMod L) = (2 : ZMod L) * (b.1.val : ZMod L) := by
          have : toZ a = toZ b := hab
          dsimp only [toZ] at this
          linear_combination this - hda + hdb
        have ha1z : (a.1.val : ZMod L) = (b.1.val : ZMod L) := by
          calc (a.1.val : ZMod L) = ((2 : ZMod L) * inv2) * (a.1.val : ZMod L) := by rw [h2inv, one_mul]
            _ = inv2 * ((2 : ZMod L) * (a.1.val : ZMod L)) := by ring
            _ = inv2 * ((2 : ZMod L) * (b.1.val : ZMod L)) := by rw [h2eq]
            _ = ((2 : ZMod L) * inv2) * (b.1.val : ZMod L) := by ring
            _ = (b.1.val : ZMod L) := by rw [h2inv, one_mul]
        have h1 : a.1 = b.1 := by
          have := congrArg ZMod.val ha1z
          rw [ZMod.val_natCast_of_lt a.1.isLt, ZMod.val_natCast_of_lt b.1.isLt] at this
          exact Fin.ext this
        have hd : a.2 - a.1 = b.2 - b.1 := Fin.ext (ha.2.trans hb.2.symm)
        rw [h1] at hd
        exact Prod.ext h1 (sub_left_inj.mp hd)
      have hmaps : Set.MapsTo toZ ((E_mid.filter (fun p => (p.2 - p.1).val = g)) : Set (Fin L × Fin L))
          (((Finset.univ : Finset (ZMod L)).filter (fun s => hasChZ G fz inv2 s g)) : Set (ZMod L)) := by
        intro p hp
        simp only [Finset.mem_coe, E_mid, Eeven, Eord, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h2 : (p.2.val : ZMod L) = (p.1.val : ZMod L) + (g : ZMod L) := by
          have hv : p.2.val = (p.1.val + (p.2 - p.1).val) % L := by
            have := Fin.val_add p.1 (p.2 - p.1); rwa [add_sub_cancel] at this
          rw [hv, hp.2, ZMod.natCast_mod, Nat.cast_add]
        have hst : inv2 * (toZ p - (g : ZMod L)) = (p.1.val : ZMod L) := by
          dsimp only [toZ]
          calc inv2 * ((p.1.val : ZMod L) + (p.2.val : ZMod L) - (g : ZMod L))
              = inv2 * ((p.1.val : ZMod L) + ((p.1.val : ZMod L) + (g : ZMod L)) - (g : ZMod L)) := by rw [h2]
            _ = ((2 : ZMod L) * inv2) * (p.1.val : ZMod L) := by ring
            _ = (p.1.val : ZMod L) := by rw [h2inv, one_mul]
        show G.Adj (fz (inv2 * (toZ p - (g : ZMod L)))) (fz (inv2 * (toZ p - (g : ZMod L)) + (g : ZMod L)))
        rw [hst, ← h2]
        show G.Adj (f ⟨(p.1.val : ZMod L).val, _⟩) (f ⟨(p.2.val : ZMod L).val, _⟩)
        have hp1 : (⟨(p.1.val : ZMod L).val, ZMod.val_lt _⟩ : Fin L) = p.1 :=
          Fin.ext (ZMod.val_natCast_of_lt p.1.isLt)
        have hp2 : (⟨(p.2.val : ZMod L).val, ZMod.val_lt _⟩ : Fin L) = p.2 :=
          Fin.ext (ZMod.val_natCast_of_lt p.2.isLt)
        rw [hp1, hp2]; exact hp.1.1.1
      exact Finset.card_le_card_of_injOn _ hmaps hinj
    calc Eeven.card ≤ (E_cyc ∪ (E_g2 ∪ E_mid)).card := Finset.card_le_card hcov
      _ ≤ E_cyc.card + (E_g2 ∪ E_mid).card := Finset.card_union_le _ _
      _ ≤ E_cyc.card + (E_g2.card + E_mid.card) := by have := Finset.card_union_le E_g2 E_mid; omega
      _ ≤ L + 2 + ∑ t ∈ Finset.range M, F t := by omega
  -- Group range M into q = M / 3 triples (each <= L) + r = M % 3 singletons (each <= (L - 1)/2)
  have htriple_F : ∀ i : ℕ, 3 * i + 2 < M → F (3 * i) + F (3 * i + 1) + F (3 * i + 2) ≤ L := by
    intro i hi
    let g := 4 + 2 * (3 * i)
    have h1 := d1_triple_bound hL_ge fz hfz_mem hfz_adj hno inv2 h2inv g (by omega) (by omega)
    have hsumF : F (3 * i) + F (3 * i + 1) + F (3 * i + 2) =
        ∑ s : ZMod L, ((if hasChZ G fz inv2 s g then 1 else 0) +
                       (if hasChZ G fz inv2 s (g + 2) then 1 else 0) +
                       (if hasChZ G fz inv2 s (g + 4) then 1 else 0)) := by
      simp only [F, Finset.card_filter, Finset.sum_add_distrib]
      have h1' : 4 + 2 * (3 * i + 1) = g + 2 := by omega
      have h2' : 4 + 2 * (3 * i + 2) = g + 4 := by omega
      simp only [h1', h2']; rfl
    rw [hsumF]; exact h1
  have hsingle_F : ∀ t : ℕ, t < M → 2 * F t ≤ L - 1 := by
    intro t ht; exact hsingle_gap (4 + 2 * t) (by omega) (by omega)
  let q := M / 3
  let r := M % 3
  have hsum_range : ∀ n : ℕ, 3 * n ≤ M → ∑ t ∈ Finset.range (3 * n), F t ≤ n * L := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hprev := ih (by omega)
      have htr := htriple_F n (by omega)
      rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega]
      nlinarith
  have hsum_M : 2 * (∑ t ∈ Finset.range M, F t) ≤ 2 * (q * L) + r * (L - 1) := by
    have hM_eq : M = 3 * q + r := (Nat.div_add_mod M 3).symm
    have hhr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hhr with hr0 | hr1 | hr2
    · rw [show M = 3 * q by omega, hr0]; have := hsum_range q (by omega); omega
    · rw [show M = 3 * q + 1 by omega, hr1, Finset.sum_range_succ]
      have := hsum_range q (by omega); have := hsingle_F (3 * q) (by omega); omega
    · rw [show M = (3 * q + 1) + 1 by omega, hr2, Finset.sum_range_succ, Finset.sum_range_succ]
      have := hsum_range q (by omega); have := hsingle_F (3 * q) (by omega)
      have := hsingle_F (3 * q + 1) (by omega); omega
  have hqr : 3 * q + r = M := Nat.div_add_mod M 3
  have hr_lt : r < 3 := Nat.mod_lt M (by omega)
  have h6M : 6 * q + 2 * r + 7 = L := by omega
  have hrL : r * (L - 1) + r = r * L := by
    calc r * (L - 1) + r = r * (L - 1 + 1) := by ring
      _ = r * L := by rw [show L - 1 + 1 = L by omega]
  change 3 * Eord.card ≤ L * L + 6 * L
  nlinarith

end OddCycleLibD1


namespace OddCycleLibC1

open SimpleGraph Finset

/- ### Section 1: Minimal Cycle-from-List Helpers -/

private theorem cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext
        rw [hxy]
        simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]
    exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private theorem cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V} {U : Set V}
    (vs : List V) (hlen : 3 ≤ vs.length) (hnodup : vs.Nodup)
    (hmem : ∀ x ∈ vs, x ∈ U)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < vs.length), G.Adj vs[i] vs[i + 1])
    (hwrap : G.Adj vs[vs.length - 1] vs[0]) :
    cycleGraph vs.length ⊑ G.induce U := by
  have hne : NeZero vs.length := ⟨by omega⟩
  let g : Fin vs.length → ↑U := fun i => ⟨vs[i.val], hmem vs[i.val] (List.getElem_mem _)⟩
  apply cycleGraph_of_fin_adj hlen g
  · intro a b hab
    have hval : vs[a.val] = vs[b.val] := congrArg Subtype.val hab
    have hidx : a.val = b.val := (List.Nodup.getElem_inj_iff hnodup).mp hval
    exact Fin.ext hidx
  · intro i
    show G.Adj vs[i.val] vs[(i + 1).val]
    have hi := i.isLt
    by_cases hlt : i.val + 1 < vs.length
    · have hadd : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        exact Nat.mod_eq_of_lt hlt
      simp only [hadd]
      exact hchain i.val hlt
    · have hadd : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        have : i.val + 1 = vs.length := by omega
        rw [this, Nat.mod_self]
      have heq : i.val = vs.length - 1 := by omega
      simp only [hadd, heq]
      exact hwrap

private lemma mod_eq_cancel_add {L a i j : ℕ} (hi : i < L) (hj : j < L)
    (h : (a + i) % L = (a + j) % L) : i = j := by
  have hme : i ≡ j [MOD L] := Nat.ModEq.add_left_cancel' a h
  have hmod : i % L = j % L := hme
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod

private def cycArc {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) : List V :=
  (List.range len).map (fun i => f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩)

private lemma cycArc_length {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) :
    (cycArc f a len).length = len := by simp [cycArc]

private lemma cycArc_getElem {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len i : ℕ)
    (hi : i < (cycArc f a len).length) :
    (cycArc f a len)[i] = f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simp [cycArc]

private lemma cycArc_nodup {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) (hlen : len ≤ L) :
    (cycArc f a len).Nodup := by
  rw [cycArc, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  exact mod_eq_cancel_add (by omega) (by omega) (congrArg Fin.val (f.injective heq))

private lemma cycArc_chain {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : Fin L ↪ V) (hadj : ∀ j : Fin L, G.Adj (f j) (f (j + 1))) (a len : ℕ) :
    (cycArc f a len).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [cycArc_length] at hi
  simp only [cycArc_getElem]
  have hnext : (⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) + 1 =
      ⟨(a + (i + 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [← hnext]
  exact hadj _

private lemma isChain_reverse_symm {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 := hl (l.length - 1 - (i + 1)) (by omega)
  have h2 := h1.symm
  convert h2 using 2; omega

private lemma isChain_append {V : Type*} {G : SimpleGraph V} (A B : List V)
    (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (hlink : ∀ (hneA : A ≠ []) (hneB : B ≠ []), G.Adj (A.getLast hneA) (B.head hneB)) :
    (A ++ B).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hA hB ⊢
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < A.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hA i h1
  · by_cases h2 : i < A.length
    · have hiA : i = A.length - 1 := by omega
      have hiB : i + 1 - A.length = 0 := by omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have hneA : A ≠ [] := by intro h; simp [h] at h2
      have hneB : B ≠ [] := by intro h; simp [h] at hi; omega
      have hL1 : A[i] = A.getLast hneA := by simp only [hiA]; exact (List.getLast_eq_getElem hneA).symm
      have hH2 : B[i + 1 - A.length] = B.head hneB := by simp only [hiB]; exact (List.head_eq_getElem_zero hneB).symm
      rw [hL1, hH2]
      exact hlink hneA hneB
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have : i + 1 - A.length = (i - A.length) + 1 := by omega
      simp only [this]
      exact hB (i - A.length) (by omega)

/- ### Section 2: Single-Vertex Detour & External Degree Bounds (`Lemma 1`) -/

private lemma single_vertex_detour_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (v : V) (hvU : v ∈ U) (hv_out : ∀ j, f j ≠ v)
    (x : Fin L) (s : ℕ) (hs_lo : 2 ≤ s) (hs_hi : s ≤ L - 1)
    (h1 : G.Adj v (f x))
    (h2 : G.Adj v (f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) :
    cycleGraph (L - s + 2) ⊑ G.induce U := by
  let A := cycArc f (x.val + s) (L - s + 1)
  let vs := v :: A
  have hlen : vs.length = L - s + 2 := by simp [vs, A, cycArc_length]
  have hnodup : vs.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, cycArc_nodup f _ _ (by omega)⟩
    intro hvA
    simp only [A, cycArc, List.mem_map] at hvA
    obtain ⟨_, _, heq⟩ := hvA
    exact hv_out _ heq
  have hvs_mem : ∀ w ∈ vs, w ∈ U := by
    intro w hw
    simp only [vs, List.mem_cons, A, cycArc, List.mem_map] at hw
    rcases hw with rfl | ⟨_, _, rfl⟩
    · exact hvU
    · exact hmem _
  have hA_ne : A ≠ [] := by intro h; have := congrArg List.length h; simp [A, cycArc_length] at this
  have hA_head : A.head hA_ne = f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A, cycArc_getElem, Nat.add_zero]
  have hA_last : A.getLast hA_ne = f x := by
    rw [List.getLast_eq_getElem]; simp only [A, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    have hsum : x.val + s + (L - s + 1 - 1) = L + x.val := by omega
    simp only [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]
  have hvs_ch : vs.IsChain G.Adj := by
    have : vs = [v] ++ A := rfl
    rw [this]
    apply isChain_append [v] A (List.isChain_singleton v) (cycArc_chain (by omega) f hadj _ _)
    intro _ _; simp only [List.getLast_singleton, hA_head]; exact h2
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne : vs ≠ [] := List.cons_ne_nil v A
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs, List.getLast_cons hA_ne, List.head_cons, hA_last]
    exact h1.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma card_parity_avoid_window_le_two (d : ℕ) (hd_even : d % 2 = 0) (hd_ge : 2 ≤ d)
    (S : Finset ℕ) (hsub : ∀ a ∈ S, a < d + 6)
    (hpar : ∀ a ∈ S, ∀ b ∈ S, a % 2 = b % 2)
    (havoid : ∀ a ∈ S, ∀ b ∈ S, a < b → ¬ (4 ≤ b - a ∧ b - a ≤ d + 2 ∧ (b - a) % 2 = 0)) :
    S.card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  let e := S.orderEmbOfFin rfl
  let a := e ⟨0, by omega⟩
  let b := e ⟨1, by omega⟩
  let c := e ⟨2, by omega⟩
  have ha : a ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, by omega⟩
  have hb : b ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨1, by omega⟩
  have hc : c ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨2, by omega⟩
  have hab : a < b := e.strictMono (by show 0 < 1; omega)
  have hbc : b < c := e.strictMono (by show 1 < 2; omega)
  have hac : a < c := lt_trans hab hbc
  have haW := hsub a ha; have hbW := hsub b hb; have hcW := hsub c hc
  have hpab := hpar a ha b hb; have hpbc := hpar b hb c hc
  have h1 := havoid a ha b hb hab
  have h2 := havoid b hb c hc hbc
  have h3 := havoid a ha c hc hac
  omega

/-- External degree bound (`Lemma 1`): `2 * d(v, O) <= L - 1` AND `(d + 6) * d(v, O) <= 4 * L`. -/
theorem external_deg_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {k d L : ℕ} [NeZero L]
    (hk : 5 ≤ k) (hd_even : d % 2 = 0) (hd_ge : 2 ≤ d) (hL_eq : L = 2 * k + 1 + d)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U))
    (v : V) (hvU : v ∈ U) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    2 * A.card ≤ L - 1 ∧ (d + 6) * A.card ≤ 4 * L := by
  intro A
  have havoid : ∀ x ∈ A, ∀ s : ℕ, 4 ≤ s → s ≤ d + 2 → s % 2 = 0 →
      ¬ (⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) ∈ A := by
    intro x hx s hs_lo hs_hi hs_ev hxs
    have hxA : G.Adj v (f x) := (Finset.mem_filter.mp hx).2
    have hxsA : G.Adj v (f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := (Finset.mem_filter.mp hxs).2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj v hvU hv_out x s (by omega) (by omega) hxA hxsA
    exact hno (L - s + 2) ⟨(L - s + 1) / 2, by omega⟩ (by omega) (by omega) hcyc
  have hpart1 : 2 * A.card ≤ L - 1 := by
    let A4 := A.image (fun x : Fin L => (⟨(x.val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L))
    have hdisj : Disjoint A A4 := by
      rw [Finset.disjoint_left]
      intro y hyA hyA4
      simp only [A4, Finset.mem_image] at hyA4
      obtain ⟨x, hxA, rfl⟩ := hyA4
      exact havoid x hxA 4 (by omega) (by omega) (by omega) hyA
    have hinj : Function.Injective (fun x : Fin L => (⟨(x.val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L)) := by
      intro a b hab
      have hv : (a.val + 4) % L = (b.val + 4) % L := congrArg Fin.val hab
      have hcomm : (4 + a.val) % L = (4 + b.val) % L := by rwa [Nat.add_comm 4 a.val, Nat.add_comm 4 b.val]
      exact Fin.ext (mod_eq_cancel_add a.isLt b.isLt hcomm)
    have hleL : 2 * A.card ≤ L := by
      have hu := Finset.card_le_univ (A ∪ A4)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
          Fintype.card_fin] at hu
      omega
    omega
  have hpart2 : (d + 6) * A.card ≤ 4 * L := by
    let inW : Fin L → Fin L → Prop := fun t x => (x - t).val < d + 6
    have hwin_le4 : ∀ t : Fin L, (A.filter (inW t)).card ≤ 4 := by
      intro t
      let Bt := A.filter (inW t)
      let Off := Bt.image (fun x => (x - t).val)
      have hOff_card : Off.card = Bt.card := by
        apply Finset.card_image_of_injOn
        intro a _ b _ hab
        exact sub_left_inj.mp (Fin.ext hab)
      have hpar_le2 : ∀ par : ℕ, (Off.filter (fun i => i % 2 = par)).card ≤ 2 := by
        intro par
        apply card_parity_avoid_window_le_two d hd_even hd_ge
        · intro a ha
          simp only [Off, Bt, Finset.mem_filter, Finset.mem_image] at ha
          obtain ⟨⟨x, hx, rfl⟩, _⟩ := ha
          exact hx.2
        · intro a ha b hb
          rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
        · intro a ha b hb hab ⟨hlo, hhi, hev⟩
          simp only [Off, Bt, Finset.mem_filter, Finset.mem_image] at ha hb
          obtain ⟨⟨x, hx, rfl⟩, _⟩ := ha
          obtain ⟨⟨y, hy, rfl⟩, _⟩ := hb
          have hxA := hx.1
          have hyA := hy.1
          have hy_eq : y = ⟨(x.val + ((y - t).val - (x - t).val)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            have h1 : y = x + (y - t - (x - t)) := by abel
            have h2 : (y - t - (x - t)).val = (y - t).val - (x - t).val := by
              rw [Fin.val_sub]
              have hlt1 := (y - t).isLt; have hlt2 := (x - t).isLt
              have : L - (x - t).val + (y - t).val = L + ((y - t).val - (x - t).val) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            apply Fin.ext
            have hadd := Fin.val_add x (y - t - (x - t))
            rw [← h1, h2] at hadd; exact hadd
          have hy_in : (⟨(x.val + ((y - t).val - (x - t).val)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) ∈ A := by
            rwa [← hy_eq]
          exact havoid x hxA ((y - t).val - (x - t).val) hlo hhi hev hy_in
      have hsplit : Off.card =
          (Off.filter (fun i => i % 2 = 0)).card + (Off.filter (fun i => i % 2 = 1)).card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Off) (p := fun i => i % 2 = 0)
        have h2 : Off.filter (fun i => ¬ i % 2 = 0) = Off.filter (fun i => i % 2 = 1) := by
          ext i; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩)
        rw [← h2]; exact h1.symm
      have h0 := hpar_le2 0
      have h1 := hpar_le2 1
      change Bt.card ≤ 4
      omega
    have hdouble : ∑ t : Fin L, (A.filter (inW t)).card =
        ∑ x ∈ A, ((Finset.univ : Finset (Fin L)).filter (fun t => inW t x)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    have hx_cnt : ∀ x ∈ A, ((Finset.univ : Finset (Fin L)).filter (fun t => inW t x)).card = d + 6 := by
      intro x _
      let g : ℕ → Fin L := fun i => x - ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩
      have heq : (Finset.univ : Finset (Fin L)).filter (fun t => inW t x) = (Finset.range (d + 6)).image g := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, g, inW]
        constructor
        · intro hlt
          refine ⟨(x - t).val, hlt, ?_⟩
          have hm : (⟨(x - t).val % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = x - t :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hm]; abel
        · rintro ⟨i, hi, rfl⟩
          have hs : x - (x - ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩) = ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by abel
          rw [hs]; simp only [Nat.mod_eq_of_lt (by omega : i < L)]; exact hi
      rw [heq, Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        have h1 : (⟨a % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨b % L, Nat.mod_lt _ (NeZero.pos L)⟩ :=
          sub_right_inj.mp hab
        have h2 := congrArg Fin.val h1
        simp only [Nat.mod_eq_of_lt (by omega : a < L), Nat.mod_eq_of_lt (by omega : b < L)] at h2
        exact h2
    have hlhs : (d + 6) * A.card = ∑ t : Fin L, (A.filter (inW t)).card := by
      rw [hdouble, Finset.sum_congr rfl hx_cnt, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hlhs]
    calc ∑ t : Fin L, (A.filter (inW t)).card
        ≤ ∑ _t : Fin L, 4 := Finset.sum_le_sum (fun t _ => hwin_le4 t)
      _ = 4 * L := by simp [Nat.mul_comm]
  exact ⟨hpart1, hpart2⟩

/- ### Section 3: 2-Vertex Non-Crossing (3,3) and Crossing (k1+k2=6) `C_{L-2}` Lemmas -/

private lemma non_crossing_33_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v)
    (x y : Fin L) (hd_lo : 3 ≤ (y - x).val) (hd_hi : (y - x).val ≤ L - 3)
    (hu1 : G.Adj u (f x)) (hu2 : G.Adj u (f (x + 3)))
    (hv1 : G.Adj v (f y)) (hv2 : G.Adj v (f (y + 3))) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let d := (y - x).val
  let g : Fin L ↪ V := ⟨fun i => f (x + i), fun a b h => add_left_cancel (f.injective h)⟩
  have hg_mem : ∀ j, g j ∈ U := fun j => hmem _
  have hg_adj : ∀ j, G.Adj (g j) (g (j + 1)) := by
    intro j; show G.Adj (f (x + j)) (f (x + (j + 1))); rw [← add_assoc]; exact hadj _
  have hgu_out : ∀ j, g j ≠ u := fun j => hu_out (x + j)
  have hgv_out : ∀ j, g j ≠ v := fun j => hv_out (x + j)
  have hgu0 : G.Adj u (g ⟨0, by omega⟩) := by
    show G.Adj u (f (x + ⟨0, by omega⟩))
    rwa [show x + (⟨0, by omega⟩ : Fin L) = x by apply Fin.ext; simp]
  have hgu3 : G.Adj u (g ⟨3, by omega⟩) := by
    show G.Adj u (f (x + ⟨3, by omega⟩))
    have : x + (⟨3, by omega⟩ : Fin L) = x + 3 := by
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 3 < L)]
    rwa [this]
  have hgv0 : G.Adj v (g ⟨d, by omega⟩) := by
    show G.Adj v (f (x + ⟨d, by omega⟩))
    have : x + (⟨d, by omega⟩ : Fin L) = y := by
      have : (⟨d, by omega⟩ : Fin L) = y - x := Fin.ext rfl
      rw [this, add_sub_cancel]
    rwa [this]
  have hgv3 : G.Adj v (g ⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    show G.Adj v (f (x + ⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    have h1 : (⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = (y - x) + 3 := by
      apply Fin.ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < L), d]
    have h2 : x + ((y - x) + 3) = y + 3 := by abel
    rwa [h1, h2]
  let A1 := cycArc g 3 (d - 2)
  let A2 := cycArc g (d + 3) (L - d - 2)
  let vs := (u :: A1) ++ (v :: A2)
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, cycArc_length]; omega
  have hnodup : vs.Nodup := by
    rw [List.nodup_append, List.nodup_cons, List.nodup_cons]
    refine ⟨⟨?_, cycArc_nodup g _ _ (by omega)⟩, ⟨?_, cycArc_nodup g _ _ (by omega)⟩, ?_⟩
    · intro h; simp only [A1, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgu_out _ heq
    · intro h; simp only [A2, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgv_out _ heq
    · intro a ha b hb hab; subst hab
      simp only [List.mem_cons, A1, A2, cycArc, List.mem_map, List.mem_range] at ha hb
      rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with heq | ⟨j, hj, heq⟩
      · exact huv heq
      · exact hgu_out _ heq
      · exact hgv_out _ heq
      · have hv_eq : (d + 3 + j) % L = (3 + i) % L := congrArg Fin.val (g.injective heq)
        rw [Nat.mod_eq_of_lt (by omega : 3 + i < L)] at hv_eq
        by_cases hlt : d + 3 + j < L
        · rw [Nat.mod_eq_of_lt hlt] at hv_eq; omega
        · have hmod : (d + 3 + j) % L = d + 3 + j - L := by
            have h3 : d + 3 + j = L + (d + 3 + j - L) := by omega
            conv_lhs => rw [h3]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hv_eq; omega
  have hvs_mem : ∀ w ∈ vs, w ∈ U := by
    intro w hw
    simp only [vs, List.mem_append, List.mem_cons, A1, A2, cycArc, List.mem_map] at hw
    rcases hw with (rfl | ⟨_, _, rfl⟩) | (rfl | ⟨_, _, rfl⟩)
    · exact huU
    · exact hg_mem _
    · exact hvU
    · exact hg_mem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this; omega
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this; omega
  have hA1_head : A1.head hA1_ne = g ⟨3, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A1, cycArc_getElem, Nat.add_zero]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hA1_last : A1.getLast hA1_ne = g ⟨d, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A1, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show 3 + (d - 2 - 1) = d by omega, Nat.mod_eq_of_lt (by omega : d < L)]
  have hA2_head : A2.head hA2_ne = g ⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A2, cycArc_getElem, Nat.add_zero]
  have hA2_last : A2.getLast hA2_ne = g ⟨0, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A2, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show d + 3 + (L - d - 2 - 1) = L by omega, Nat.mod_self]
  have hch1 : (u :: A1).IsChain G.Adj := by
    change ([u] ++ A1).IsChain G.Adj
    apply isChain_append [u] A1 (List.isChain_singleton u) (cycArc_chain (by omega) g hg_adj _ _)
    intro _ _; simp only [List.getLast_singleton, hA1_head]; exact hgu3
  have hch2 : (v :: A2).IsChain G.Adj := by
    change ([v] ++ A2).IsChain G.Adj
    apply isChain_append [v] A2 (List.isChain_singleton v) (cycArc_chain (by omega) g hg_adj _ _)
    intro _ _; simp only [List.getLast_singleton, hA2_head]; exact hgv3
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (u :: A1) (v :: A2) hch1 hch2
    intro _ _; simp only [List.getLast_cons hA1_ne, List.head_cons, hA1_last]; exact hgv0.symm
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne1 : u :: A1 ≠ [] := List.cons_ne_nil u A1
    have hne2 : v :: A2 ≠ [] := List.cons_ne_nil v A2
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1]
    simp only [List.getLast_cons hA2_ne, List.head_cons, hA2_last]
    exact hgu0.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma crossing_6_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v)
    (k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hk_sum : k1 + k2 = 6)
    (y1 y2 : Fin L) (hd_lo : k1 ≤ (y2 - y1).val) (hd_hi : (y2 - y1).val ≤ L - k2)
    (hv1 : G.Adj v (f y1)) (hu1 : G.Adj u (f ⟨(y1.val + k1) % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    (hv2 : G.Adj v (f y2)) (hu2 : G.Adj u (f ⟨(y2.val + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let d := (y2 - y1).val
  let g : Fin L ↪ V := ⟨fun i => f (y1 + i), fun a b h => add_left_cancel (f.injective h)⟩
  have hg_mem : ∀ j, g j ∈ U := fun j => hmem _
  have hg_adj : ∀ j, G.Adj (g j) (g (j + 1)) := by
    intro j; show G.Adj (f (y1 + j)) (f (y1 + (j + 1))); rw [← add_assoc]; exact hadj _
  have hgu_out : ∀ j, g j ≠ u := fun j => hu_out (y1 + j)
  have hgv_out : ∀ j, g j ≠ v := fun j => hv_out (y1 + j)
  have hgv0 : G.Adj v (g ⟨0, by omega⟩) := by
    show G.Adj v (f (y1 + ⟨0, by omega⟩))
    rwa [show y1 + (⟨0, by omega⟩ : Fin L) = y1 by apply Fin.ext; simp]
  have hgu1 : G.Adj u (g ⟨k1, by omega⟩) := by
    show G.Adj u (f (y1 + ⟨k1, by omega⟩))
    have : y1 + (⟨k1, by omega⟩ : Fin L) = ⟨(y1.val + k1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      apply Fin.ext; simp [Fin.val_add]
    rwa [this]
  have hgv2 : G.Adj v (g ⟨d, by omega⟩) := by
    show G.Adj v (f (y1 + ⟨d, by omega⟩))
    have : y1 + (⟨d, by omega⟩ : Fin L) = y2 := by
      have : (⟨d, by omega⟩ : Fin L) = y2 - y1 := Fin.ext rfl; rw [this, add_sub_cancel]
    rwa [this]
  have hgu2 : G.Adj u (g ⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    show G.Adj u (f (y1 + ⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    have h1 : y1 + (⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) =
        ⟨(y2.val + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      have hy2 : y2 = y1 + ⟨d, by omega⟩ := by
        have : (⟨d, by omega⟩ : Fin L) = y2 - y1 := Fin.ext rfl; rw [this, add_sub_cancel]
      have hy2v : y2.val = (y1.val + d) % L := by
        have := Fin.val_add y1 ⟨d, by omega⟩; rwa [← hy2] at this
      apply Fin.ext
      simp only [Fin.val_add, hy2v, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    rwa [h1]
  let A1 := cycArc g (d + k2) (L - d - k2 + 1)
  let A2 := (cycArc g k1 (d - k1 + 1)).reverse
  let vs := (u :: A1) ++ (v :: A2)
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, cycArc_length]; omega
  have hnodup : vs.Nodup := by
    rw [List.nodup_append, List.nodup_cons, List.nodup_cons]
    refine ⟨⟨?_, cycArc_nodup g _ _ (by omega)⟩,
            ⟨?_, List.nodup_reverse.mpr (cycArc_nodup g _ _ (by omega))⟩, ?_⟩
    · intro h; simp only [A1, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgu_out _ heq
    · intro h; simp only [A2, List.mem_reverse, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgv_out _ heq
    · intro a ha b hb hab; subst hab
      simp only [List.mem_cons, A1, A2, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at ha hb
      rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with heq | ⟨j, hj, heq⟩
      · exact huv heq
      · exact hgu_out _ heq
      · exact hgv_out _ heq
      · have hv_eq : (k1 + j) % L = (d + k2 + i) % L := congrArg Fin.val (g.injective heq)
        rw [Nat.mod_eq_of_lt (by omega : k1 + j < L)] at hv_eq
        by_cases hlt : d + k2 + i < L
        · rw [Nat.mod_eq_of_lt hlt] at hv_eq; omega
        · have hmod : (d + k2 + i) % L = 0 := by
            have : d + k2 + i = L := by omega
            rw [this, Nat.mod_self]
          rw [hmod] at hv_eq; omega
  have hvs_mem : ∀ w ∈ vs, w ∈ U := by
    intro w hw
    simp only [vs, List.mem_append, List.mem_cons, A1, A2, List.mem_reverse, cycArc, List.mem_map] at hw
    rcases hw with (rfl | ⟨_, _, rfl⟩) | (rfl | ⟨_, _, rfl⟩)
    · exact huU
    · exact hg_mem _
    · exact hvU
    · exact hg_mem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this
  have hA1_head : A1.head hA1_ne = g ⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A1, cycArc_getElem, Nat.add_zero]
  have hA1_last : A1.getLast hA1_ne = g ⟨0, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A1, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show d + k2 + (L - d - k2 + 1 - 1) = L by omega, Nat.mod_self]
  have hA2_head : A2.head hA2_ne = g ⟨d, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A2, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show k1 + (d - k1 + 1 - 1 - 0) = d by omega, Nat.mod_eq_of_lt (by omega : d < L)]
  have hA2_last : A2.getLast hA2_ne = g ⟨k1, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A2, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show d - k1 + 1 - 1 - (d - k1 + 1 - 1) = 0 by omega, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega : k1 < L)]
  have hch1 : (u :: A1).IsChain G.Adj := by
    change ([u] ++ A1).IsChain G.Adj
    apply isChain_append [u] A1 (List.isChain_singleton u) (cycArc_chain (by omega) g hg_adj _ _)
    intro _ _; simp only [List.getLast_singleton, hA1_head]; exact hgu2
  have hch2 : (v :: A2).IsChain G.Adj := by
    change ([v] ++ A2).IsChain G.Adj
    apply isChain_append [v] A2 (List.isChain_singleton v)
      (isChain_reverse_symm (cycArc_chain (by omega) g hg_adj _ _))
    intro _ _; simp only [List.getLast_singleton, hA2_head]; exact hgv2
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (u :: A1) (v :: A2) hch1 hch2
    intro _ _; simp only [List.getLast_cons hA1_ne, List.head_cons, hA1_last]; exact hgv0.symm
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne1 : u :: A1 ≠ [] := List.cons_ne_nil u A1
    have hne2 : v :: A2 ≠ [] := List.cons_ne_nil v A2
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1]
    simp only [List.getLast_cons hA2_ne, List.head_cons, hA2_last]
    exact hgu1.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

/- ### Section 4: Zero-Exhaustion Theorem C1 on `ZMod L` (`8 * min(|A|, |B|) <= 3 * L + 25`) -/

/-- Zero-exhaustion start-block charging on `ZMod L`: if `A' ⊆ ZMod L` (`L >= 13`) avoids `+3` and `+4`,
then for any `q1 ∈ {1, 2}, q2 ∈ {2, 3}` (`q1 ≠ q2`), `5 * |A'| <= 3 * |A' ∪ (A' + q1) ∪ (A' + q2)|`. -/
private lemma start_block_charging_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A' : Finset (ZMod L))
    (hno3 : ∀ x ∈ A', x + 3 ∉ A') (hno4 : ∀ x ∈ A', x + 4 ∉ A')
    (q1 q2 : ZMod L) (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 2 ∨ q2 = 3) (hq12 : q1 ≠ q2) :
    5 * A'.card ≤ 3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := by
  let S := A'.filter (fun x => x - 1 ∉ A' ∧ x - 2 ∉ A')
  let blk : ZMod L → Finset (ZMod L) := fun s => A'.filter (fun x => x = s ∨ x = s + 1 ∨ x = s + 2)
  let Qblk : ZMod L → Finset (ZMod L) := fun s => blk s ∪ (blk s).image (· + q1) ∪ (blk s).image (· + q2)
  have hcover : A' ⊆ S.biUnion blk := by
    intro x hx
    rw [Finset.mem_biUnion]
    by_cases h2 : x - 2 ∈ A'
    · refine ⟨x - 2, ?_, ?_⟩
      · simp only [S, Finset.mem_filter]
        refine ⟨h2, fun h3 => hno3 (x - 2 - 1) h3 (by convert hx using 1; ring),
                    fun h4 => hno4 (x - 2 - 2) h4 (by convert hx using 1; ring)⟩
      · exact Finset.mem_filter.mpr ⟨hx, Or.inr (Or.inr (by ring))⟩
    · by_cases h1 : x - 1 ∈ A'
      · refine ⟨x - 1, ?_, ?_⟩
        · simp only [S, Finset.mem_filter]
          refine ⟨h1, fun h11 => h2 (by convert h11 using 1; ring),
                      fun h12 => hno3 (x - 1 - 2) h12 (by convert hx using 1; ring)⟩
        · exact Finset.mem_filter.mpr ⟨hx, Or.inr (Or.inl (by ring))⟩
      · refine ⟨x, Finset.mem_filter.mpr ⟨hx, h1, h2⟩, Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
  have hQdisj : (S : Set (ZMod L)).PairwiseDisjoint Qblk := by
    intro s1 hs1 s2 hs2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hmem_Q : ∀ s ∈ S, z ∈ Qblk s → ∃ a ∈ blk s, ∃ q : ZMod L, (q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) ∧ z = a + q := by
      intro s _ hz
      simp only [Qblk, Finset.mem_union, Finset.mem_image] at hz
      rcases hz with (h0 | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
      · exact ⟨z, h0, 0, Or.inl rfl, (add_zero z).symm⟩
      · exact ⟨a, ha, q1, by rcases hq1 with rfl | rfl <;> simp, rfl⟩
      · exact ⟨a, ha, q2, by rcases hq2 with rfl | rfl <;> simp, rfl⟩
    obtain ⟨a1, ha1, r1, hr1, hz_eq1⟩ := hmem_Q s1 hs1 hz1
    obtain ⟨a2, ha2, r2, hr2, hz_eq2⟩ := hmem_Q s2 hs2 hz2
    have hno_close : ∀ (s u : ZMod L), s ∈ S → u ∈ S → s ≠ u →
        ∀ x ∈ blk s, ∀ y ∈ blk u, y ≠ x ∧ y ≠ x + 1 ∧ y ≠ x + 2 ∧ y ≠ x + 3 := by
      intro s u hs hu hsu x hx y hy
      have hxA := (Finset.mem_filter.mp hx).1; have hyA := (Finset.mem_filter.mp hy).1
      have hxo := (Finset.mem_filter.mp hx).2; have hyo := (Finset.mem_filter.mp hy).2
      have hsA := (Finset.mem_filter.mp hs).1; have huA := (Finset.mem_filter.mp hu).1
      have hsno := (Finset.mem_filter.mp hs).2; have huno := (Finset.mem_filter.mp hu).2
      have h3 : y ≠ x + 3 := fun h => hno3 x hxA (h ▸ hyA)
      have hdiff_cases : ∀ (d : ZMod L), (d = 0 ∨ d = 1 ∨ d = 2) → y = x + d → False := by
        intro d hd hyx
        have hus : u - s = 0 ∨ u - s = 1 ∨ u - s = 2 ∨ u - s = 3 ∨ u - s = 4 ∨
                   s - u = 1 ∨ s - u = 2 := by
          rcases hxo with rfl | rfl | rfl <;> rcases hyo with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
          all_goals
            first
            | (left; linear_combination hyx)
            | (right; left; linear_combination hyx)
            | (right; right; left; linear_combination hyx)
            | (right; right; right; left; linear_combination hyx)
            | (right; right; right; right; left; linear_combination hyx)
            | (right; right; right; right; right; left; linear_combination -hyx)
            | (right; right; right; right; right; right; linear_combination -hyx)
        rcases hus with h | h | h | h | h | h | h
        · exact hsu (sub_eq_zero.mp h).symm
        · exact huno.1 (by convert hsA using 1; linear_combination h)
        · exact huno.2 (by convert hsA using 1; linear_combination h)
        · exact hno3 s hsA (by convert huA using 1; linear_combination -h)
        · exact hno4 s hsA (by convert huA using 1; linear_combination -h)
        · exact hsno.1 (by convert huA using 1; linear_combination h)
        · exact hsno.2 (by convert huA using 1; linear_combination h)
      exact ⟨fun h => hdiff_cases 0 (Or.inl rfl) (by simpa using h),
             hdiff_cases 1 (Or.inr (Or.inl rfl)),
             hdiff_cases 2 (Or.inr (Or.inr rfl)), h3⟩
    have h12 := hno_close s1 s2 hs1 hs2 hne a1 ha1 a2 ha2
    have h21 := hno_close s2 s1 hs2 hs1 hne.symm a2 ha2 a1 ha1
    have heq : a1 + r1 = a2 + r2 := hz_eq1.symm.trans hz_eq2
    rcases hr1 with rfl | rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact h12.1 (by linear_combination -heq)
      | exact h12.2.1 (by linear_combination -heq)
      | exact h12.2.2.1 (by linear_combination -heq)
      | exact h12.2.2.2 (by linear_combination -heq)
      | exact h21.2.1 (by linear_combination heq)
      | exact h21.2.2.1 (by linear_combination heq)
      | exact h21.2.2.2 (by linear_combination heq)
  have hlocal : ∀ s ∈ S, 5 * (blk s).card ≤ 3 * (Qblk s).card := by
    intro s hs
    have hsA : s ∈ A' := (Finset.mem_filter.mp hs).1
    have hs_in : s ∈ blk s := Finset.mem_filter.mpr ⟨hsA, Or.inl rfl⟩
    have hinj6 : Set.InjOn (fun i : ℕ => s + (i : ZMod L)) ((Finset.range 6) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have h0 : (a : ZMod L) = (b : ZMod L) := add_left_cancel hab
      have hv := congrArg ZMod.val h0
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hcard_from : ∀ T : Finset ℕ, (∀ i ∈ T, i < 6) → (∀ i ∈ T, s + (i : ZMod L) ∈ Qblk s) →
        T.card ≤ (Qblk s).card := by
      intro T hT6 hTQ
      exact Finset.card_le_card_of_injOn _ (fun i hi => hTQ i hi)
        (hinj6.mono (fun i hi => Finset.mem_range.mpr (hT6 i hi)))
    have hmem_add : ∀ x ∈ blk s, x ∈ Qblk s ∧ x + q1 ∈ Qblk s ∧ x + q2 ∈ Qblk s := by
      intro x hx
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx),
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)),
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
    by_cases h1 : s + 1 ∈ A' <;> by_cases h2 : s + 2 ∈ A'
    · have hblk_le : (blk s).card ≤ 3 := by
        have hsub : blk s ⊆ {s, s + 1, s + 2} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]; exact (Finset.mem_filter.mp hx).2
        calc (blk s).card ≤ ({s, s + 1, s + 2} : Finset (ZMod L)).card := Finset.card_le_card hsub
          _ ≤ 3 := by
            have := Finset.card_insert_le s {s + 1, s + 2}
            have := Finset.card_le_two (a := s + 1) (b := s + 2); omega
      have hs1 : s + 1 ∈ blk s := Finset.mem_filter.mpr ⟨h1, Or.inr (Or.inl rfl)⟩
      have hs2 : s + 2 ∈ blk s := Finset.mem_filter.mpr ⟨h2, Or.inr (Or.inr rfl)⟩
      have hQ5 : 5 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring
            · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
          simpa using hT
        · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
      omega
    · have hblk_le : (blk s).card ≤ 2 := by
        have hsub : blk s ⊆ {s, s + 1} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (Finset.mem_filter.mp hx).1 h2
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hs1 : s + 1 ∈ blk s := Finset.mem_filter.mpr ⟨h1, Or.inr (Or.inl rfl)⟩
      have hQ4 : 4 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
        · have hT := hcard_from {0, 1, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
      omega
    · have hblk_le : (blk s).card ≤ 2 := by
        have hsub : blk s ⊆ {s, s + 2} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Finset.mem_filter.mp hx).1 h1
          · exact Or.inr rfl
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hs2 : s + 2 ∈ blk s := Finset.mem_filter.mpr ⟨h2, Or.inr (Or.inr rfl)⟩
      have hQ4 : 4 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring)
          simpa using hT
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring)
          simpa using hT
      omega
    · have hblk_le : (blk s).card ≤ 1 := by
        have hsub : blk s ⊆ {s} := by
          intro x hx; simp only [Finset.mem_singleton]
          rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl
          · rfl
          · exact absurd (Finset.mem_filter.mp hx).1 h1
          · exact absurd (Finset.mem_filter.mp hx).1 h2
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hQ3 : 3 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
        · have hT := hcard_from {0, 1, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
      omega
  have hQsub : S.biUnion Qblk ⊆ A' ∪ A'.image (· + q1) ∪ A'.image (· + q2) := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨s, _, hzs⟩ := hz
    simp only [Qblk, Finset.mem_union, Finset.mem_image] at hzs ⊢
    rcases hzs with (h0 | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact Or.inl (Or.inl (Finset.mem_filter.mp h0).1)
    · exact Or.inl (Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩)
    · exact Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩
  calc 5 * A'.card ≤ 5 * (S.biUnion blk).card := Nat.mul_le_mul_left 5 (Finset.card_le_card hcover)
    _ ≤ 5 * ∑ s ∈ S, (blk s).card := Nat.mul_le_mul_left 5 Finset.card_biUnion_le
    _ = ∑ s ∈ S, 5 * (blk s).card := Finset.mul_sum _ _ _
    _ ≤ ∑ s ∈ S, 3 * (Qblk s).card := Finset.sum_le_sum hlocal
    _ = 3 * ∑ s ∈ S, (Qblk s).card := (Finset.mul_sum _ _ _).symm
    _ = 3 * (S.biUnion Qblk).card := by rw [Finset.card_biUnion hQdisj]
    _ ≤ 3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := Nat.mul_le_mul_left 3 (Finset.card_le_card hQsub)

/-- Pure `ZMod L` asymmetric Theorem C1 core (`5 * |A| + 3 * |B| <= 3 * L + 25` when `|H3(A)| <= 2`). -/

private lemma zmod_val_small {L : ℕ} [NeZero L] (n : ℕ) (hn : n < L) :
    ((n : ℕ) : ZMod L).val = n := ZMod.val_natCast_of_lt hn

private lemma mod_eq_imp_sum {L a b c : ℕ} (ha : a < L) (hb : b < L) (_hc : c < L)
    (h : (a + b) % L = c) : a + b = c ∨ a + b = L + c := by
  rcases Nat.lt_or_ge (a + b) L with hlt | hge
  · left; rw [Nat.mod_eq_of_lt hlt] at h; omega
  · right
    have h1 : a + b = L + (a + b - L) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
    omega

private lemma thm_c1_asym_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hA_no4 : ∀ x ∈ A, x + 4 ∉ A) (hB_no4 : ∀ x ∈ B, x + 4 ∉ B)
    (hH3 : (A.filter (fun x => x + 3 ∈ A)).card ≤ 2)
    (hcr : ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A →
      ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    5 * A.card + 3 * B.card ≤ 3 * L + 25 := by
  let Sk : ℕ → Finset (ZMod L) := fun k => B.filter (fun y => y + (k : ZMod L) ∈ A)
  -- Helper: (z - w).val + (w - z).val = L when z ≠ w
  have hval_neg : ∀ z w : ZMod L, z ≠ w → (z - w).val + (w - z).val = L := by
    intro z w hne
    have hpos1 : 0 < (z - w).val := by
      by_contra h0; exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega)))
    have hpos2 : 0 < (w - z).val := by
      by_contra h0; exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega))).symm
    have hsum : ((z - w).val + (w - z).val) % L = 0 := by
      rw [← ZMod.val_add, show (z - w) + (w - z) = 0 by ring, ZMod.val_zero]
    have hlt1 := ZMod.val_lt (z - w); have hlt2 := ZMod.val_lt (w - z)
    have hcases := mod_eq_imp_sum hlt1 hlt2 (by omega) hsum
    omega
  -- Bound |S_3| <= 3
  have hS3 : (Sk 3).card ≤ 3 := by
    by_cases hemp : Sk 3 = ∅
    · simp [hemp]
    · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let T := (Sk 3).image (fun y : ZMod L => (y - y0 + 2).val)
      have hT_card : T.card = (Sk 3).card := by
        apply Finset.card_image_of_injOn
        intro a _ b _ hab
        have : a - y0 + 2 = b - y0 + 2 := (ZMod.val_injective L) hab
        linear_combination this
      have hT_sub : ∀ a ∈ T, a < 5 := by
        intro a ha
        simp only [T, Finset.mem_image] at ha
        obtain ⟨y, hy, rfl⟩ := ha
        have h1 := hcr 3 3 (by omega) (by omega) rfl y0 (Finset.mem_filter.mp hy0).1 (Finset.mem_filter.mp hy0).2
          y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
        have hlt := ZMod.val_lt (y - y0)
        rw [ZMod.val_add, show (2 : ZMod L).val = 2 from by simpa using zmod_val_small (L := L) 2 (by omega)]
        by_cases hsm : (y - y0).val < 3
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hbig : L - 2 ≤ (y - y0).val := by omega
          rw [show (y - y0).val + 2 = L + ((y - y0).val + 2 - L) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      have hT_diam : ∀ a ∈ T, ∀ b ∈ T, a < b → b - a ≤ 2 := by
        intro a ha b hb hab
        simp only [T, Finset.mem_image] at ha hb
        obtain ⟨y1, hy1, rfl⟩ := ha; obtain ⟨y2, hy2, rfl⟩ := hb
        have ha5 := hT_sub _ (Finset.mem_image.mpr ⟨y1, hy1, rfl⟩)
        have hb5 := hT_sub _ (Finset.mem_image.mpr ⟨y2, hy2, rfl⟩)
        have h1 := hcr 3 3 (by omega) (by omega) rfl y1 (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy1).2
          y2 (Finset.mem_filter.mp hy2).1 (Finset.mem_filter.mp hy2).2
        have hsub : (y2 - y1).val = (y2 - y0 + 2).val - (y1 - y0 + 2).val := by
          have heq : y2 - y1 = (y2 - y0 + 2) - (y1 - y0 + 2) := by ring
          have hadd : ((y1 - y0 + 2).val + (y2 - y1).val) % L = (y2 - y0 + 2).val := by
            rw [← ZMod.val_add]; congr 1; ring
          have hlt := ZMod.val_lt (y2 - y1)
          have hcases := mod_eq_imp_sum (by omega) hlt (by omega) hadd
          omega
        omega
      by_contra hgt3
      push Not at hgt3
      let e := T.orderEmbOfFin rfl
      have h0 : e ⟨0, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨0, by omega⟩
      have h3 : e ⟨3, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨3, by omega⟩
      have s01 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ := e.strictMono (by show 0 < 1; omega)
      have s12 : e ⟨1, by omega⟩ < e ⟨2, by omega⟩ := e.strictMono (by show 1 < 2; omega)
      have s23 : e ⟨2, by omega⟩ < e ⟨3, by omega⟩ := e.strictMono (by show 2 < 3; omega)
      have hd := hT_diam _ h0 _ h3 (by omega)
      omega
  -- Bounds on a1, a5 when both S1, S5 nonempty
  let a1 := (Sk 1 \ Sk 3).card
  let a5 := (Sk 5 \ Sk 3).card
  let a2 := (Sk 2 \ Sk 3).card
  let a4 := (Sk 4 \ Sk 3).card
  have ha15 : (Sk 1 = ∅ ∨ Sk 5 = ∅) ∨ (a1 ≤ 1 ∧ a5 ≤ 1) := by
    by_cases h1e : Sk 1 = ∅
    · exact Or.inl (Or.inl h1e)
    · by_cases h5e : Sk 5 = ∅
      · exact Or.inl (Or.inr h5e)
      · right
        obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr h1e
        obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr h5e
        refine ⟨?_, ?_⟩
        · let T1 := (Sk 1 \ Sk 3).image (fun x : ZMod L => (x - y0).val)
          have hT1_card : T1.card = a1 := by
            apply Finset.card_image_of_injOn
            intro a _ b _ hab; have := (ZMod.val_injective L) hab; linear_combination this
          have hT1_mem : ∀ t ∈ T1, t = 1 ∨ t = 3 := by
            intro t ht
            simp only [T1, Finset.mem_image, Finset.mem_sdiff] at ht
            obtain ⟨x, ⟨hx1, hx3⟩, rfl⟩ := ht
            have hno_cr := hcr 1 5 (by omega) (by omega) rfl x (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx1).2
              y0 (Finset.mem_filter.mp hy0).1 (Finset.mem_filter.mp hy0).2
            have hy0B := (Finset.mem_filter.mp hy0).1; have hy0A := (Finset.mem_filter.mp hy0).2
            have hxB := (Finset.mem_filter.mp hx1).1; have hxA := (Finset.mem_filter.mp hx1).2
            have hne0 : (x - y0).val ≠ 0 := by
              intro h0
              have hxy : x = y0 := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
              rw [hxy] at hxA
              exact hA_no4 (y0 + 1) (by simpa using hxA) (by convert hy0A using 1; norm_num; ring)
            have hle4 : (x - y0).val ≤ 4 := by
              have hne : x ≠ y0 := fun h => hne0 (by rw [h, sub_self, ZMod.val_zero])
              have hsum := hval_neg x y0 hne
              have hlt := ZMod.val_lt (x - y0)
              by_contra hgt4; exact hno_cr ⟨by omega, by omega⟩
            have hne2 : (x - y0).val ≠ 2 := by
              intro h2
              have hxy : x - y0 = 2 := (ZMod.val_injective L) (by rw [h2]; symm; simpa using zmod_val_small (L := L) 2 (by omega))
              have hx3' : x + (3 : ZMod L) ∈ A := by convert hy0A using 1; norm_num; linear_combination hxy
              exact hx3 (Finset.mem_filter.mpr ⟨hxB, hx3'⟩)
            have hne4 : (x - y0).val ≠ 4 := by
              intro h4
              have hxy : x - y0 = 4 := (ZMod.val_injective L) (by rw [h4]; symm; simpa using zmod_val_small (L := L) 4 (by omega))
              exact hB_no4 y0 hy0B (by convert hxB using 1; linear_combination -hxy)
            omega
          by_contra hgt1
          push Not at hgt1
          have h1in : 1 ∈ T1 := by
            by_contra hn1
            have hsub : T1 ⊆ {3} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT1_mem t ht with rfl | rfl
              · exact absurd ht hn1
              · rfl
            have := Finset.card_le_card hsub; simp at this; omega
          have h3in : 3 ∈ T1 := by
            by_contra hn3
            have hsub : T1 ⊆ {1} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT1_mem t ht with rfl | rfl
              · rfl
              · exact absurd ht hn3
            have := Finset.card_le_card hsub; simp at this; omega
          simp only [T1, Finset.mem_image, Finset.mem_sdiff] at h1in h3in
          obtain ⟨x1, ⟨hx1_1, hx1_n3⟩, h1eq⟩ := h1in
          obtain ⟨x3, ⟨hx3_1, _⟩, h3eq⟩ := h3in
          have hx1_eq : x1 - y0 = 1 := (ZMod.val_injective L) (by rw [h1eq]; symm; simpa using zmod_val_small (L := L) 1 (by omega))
          have hx3_eq : x3 - y0 = 3 := (ZMod.val_injective L) (by rw [h3eq]; symm; simpa using zmod_val_small (L := L) 3 (by omega))
          have hx1_3A : x1 + (3 : ZMod L) ∈ A := by
            convert (Finset.mem_filter.mp hx3_1).2 using 1; norm_num; linear_combination hx1_eq - hx3_eq
          exact hx1_n3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx1_1).1, hx1_3A⟩)
        · let T5 := (Sk 5 \ Sk 3).image (fun y : ZMod L => (x0 - y).val)
          have hT5_card : T5.card = a5 := by
            apply Finset.card_image_of_injOn
            intro a _ b _ hab; have := (ZMod.val_injective L) hab; linear_combination -this
          have hT5_mem : ∀ t ∈ T5, t = 1 ∨ t = 3 := by
            intro t ht
            simp only [T5, Finset.mem_image, Finset.mem_sdiff] at ht
            obtain ⟨y, ⟨hy5, hy3⟩, rfl⟩ := ht
            have hno_cr := hcr 1 5 (by omega) (by omega) rfl x0 (Finset.mem_filter.mp hx0).1 (Finset.mem_filter.mp hx0).2
              y (Finset.mem_filter.mp hy5).1 (Finset.mem_filter.mp hy5).2
            have hx0B := (Finset.mem_filter.mp hx0).1; have hx0A := (Finset.mem_filter.mp hx0).2
            have hyB := (Finset.mem_filter.mp hy5).1; have hyA := (Finset.mem_filter.mp hy5).2
            have hne0 : (x0 - y).val ≠ 0 := by
              intro h0
              have hxy : x0 = y := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
              rw [hxy] at hx0A
              exact hA_no4 (y + 1) (by simpa using hx0A) (by convert hyA using 1; norm_num; ring)
            have hle4 : (x0 - y).val ≤ 4 := by
              have hne : x0 ≠ y := fun h => hne0 (by rw [h, sub_self, ZMod.val_zero])
              have hsum := hval_neg x0 y hne
              have hlt := ZMod.val_lt (x0 - y)
              by_contra hgt4; exact hno_cr ⟨by omega, by omega⟩
            have hne2 : (x0 - y).val ≠ 2 := by
              intro h2
              have hxy : x0 - y = 2 := (ZMod.val_injective L) (by rw [h2]; symm; simpa using zmod_val_small (L := L) 2 (by omega))
              have hy3' : y + (3 : ZMod L) ∈ A := by convert hx0A using 1; norm_num; linear_combination -hxy
              exact hy3 (Finset.mem_filter.mpr ⟨hyB, hy3'⟩)
            have hne4 : (x0 - y).val ≠ 4 := by
              intro h4
              have hxy : x0 - y = 4 := (ZMod.val_injective L) (by rw [h4]; symm; simpa using zmod_val_small (L := L) 4 (by omega))
              exact hB_no4 y hyB (by convert hx0B using 1; linear_combination -hxy)
            omega
          by_contra hgt1
          push Not at hgt1
          have h1in : 1 ∈ T5 := by
            by_contra hn1
            have hsub : T5 ⊆ {3} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT5_mem t ht with rfl | rfl
              · exact absurd ht hn1
              · rfl
            have := Finset.card_le_card hsub; simp at this; omega
          have h3in : 3 ∈ T5 := by
            by_contra hn3
            have hsub : T5 ⊆ {1} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT5_mem t ht with rfl | rfl
              · rfl
              · exact absurd ht hn3
            have := Finset.card_le_card hsub; simp at this; omega
          simp only [T5, Finset.mem_image, Finset.mem_sdiff] at h1in h3in
          obtain ⟨y1, ⟨hy1_5, hy1_n3⟩, h1eq⟩ := h1in
          obtain ⟨y3, ⟨hy3_5, _⟩, h3eq⟩ := h3in
          have hy1_eq : x0 - y1 = 1 := (ZMod.val_injective L) (by rw [h1eq]; symm; simpa using zmod_val_small (L := L) 1 (by omega))
          have hy3_eq : x0 - y3 = 3 := (ZMod.val_injective L) (by rw [h3eq]; symm; simpa using zmod_val_small (L := L) 3 (by omega))
          have hy1_3A : y1 + (3 : ZMod L) ∈ A := by
            convert (Finset.mem_filter.mp hy3_5).2 using 1; norm_num; linear_combination -hy1_eq + hy3_eq
          exact hy1_n3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy1_5).1, hy1_3A⟩)
  -- Bound min(a2, a4) <= 1
  have ha24 : a2 ≤ 1 ∨ a4 ≤ 1 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨h2ge, h4ge⟩ := hboth
    obtain ⟨x1, hx1, x2, hx2, hxne⟩ : ∃ x1 ∈ Sk 2 \ Sk 3, ∃ x2 ∈ Sk 2 \ Sk 3, x1 ≠ x2 := by
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (Sk 2 \ Sk 3).card)
      obtain ⟨x2, hx2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx1]; omega : 0 < ((Sk 2 \ Sk 3).erase x1).card)
      exact ⟨x1, hx1, x2, (Finset.mem_erase.mp hx2').2, (Finset.mem_erase.mp hx2').1.symm⟩
    obtain ⟨y1, hy1, y2, hy2, hyne⟩ : ∃ y1 ∈ Sk 4 \ Sk 3, ∃ y2 ∈ Sk 4 \ Sk 3, y1 ≠ y2 := by
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (Sk 4 \ Sk 3).card)
      obtain ⟨y2, hy2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy1]; omega : 0 < ((Sk 4 \ Sk 3).erase y1).card)
      exact ⟨y1, hy1, y2, (Finset.mem_erase.mp hy2').2, (Finset.mem_erase.mp hy2').1.symm⟩
    have hpair_xy : ∀ x ∈ Sk 2 \ Sk 3, ∀ y ∈ Sk 4 \ Sk 3,
        (x - y + 1).val = 0 ∨ (x - y + 1).val = 1 ∨ (x - y + 1).val = 3 ∨ (x - y + 1).val = 4 := by
      intro x hx y hy
      have hx2 := (Finset.mem_sdiff.mp hx).1; have hxn3 := (Finset.mem_sdiff.mp hx).2
      have hy4 := (Finset.mem_sdiff.mp hy).1
      have hno_cr := hcr 2 4 (by omega) (by omega) rfl x (Finset.mem_filter.mp hx2).1 (Finset.mem_filter.mp hx2).2
        y (Finset.mem_filter.mp hy4).1 (Finset.mem_filter.mp hy4).2
      have hle4 : (x - y + 1).val ≤ 4 := by
        have hlt := ZMod.val_lt (y - x)
        have hsm : (y - x).val ≤ 1 ∨ L - 3 ≤ (y - x).val := by omega
        have hadd : ((x - y + 1).val + (y - x).val) % L = 1 := by
          rw [← ZMod.val_add, show (x - y + 1) + (y - x) = 1 by ring, ZMod.val_one'' (by omega : L ≠ 1)]
        have hlt1 := ZMod.val_lt (x - y + 1)
        have hcases := mod_eq_imp_sum hlt1 hlt (by omega) hadd
        omega
      have hne2 : (x - y + 1).val ≠ 2 := by
        intro h2
        have hxy : x - y + 1 = 2 := (ZMod.val_injective L) (by rw [h2]; symm; simpa using zmod_val_small (L := L) 2 (by omega))
        have hx3A : x + (3 : ZMod L) ∈ A := by
          convert (Finset.mem_filter.mp hy4).2 using 1; norm_num; linear_combination hxy
        exact hxn3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx2).1, hx3A⟩)
      omega
    have hgap_x : ∀ a ∈ Sk 2 \ Sk 3, ∀ b ∈ Sk 2 \ Sk 3, a ≠ b →
        b ≠ a + 1 ∧ a ≠ b + 1 ∧ b ≠ a + 4 ∧ a ≠ b + 4 := by
      intro a ha b hb _
      have ha2 := (Finset.mem_sdiff.mp ha).1; have han3 := (Finset.mem_sdiff.mp ha).2
      have hb2 := (Finset.mem_sdiff.mp hb).1; have hbn3 := (Finset.mem_sdiff.mp hb).2
      refine ⟨fun h => han3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha2).1, by
                convert (Finset.mem_filter.mp hb2).2 using 1; norm_num; linear_combination -h⟩),
              fun h => hbn3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb2).1, by
                convert (Finset.mem_filter.mp ha2).2 using 1; norm_num; linear_combination -h⟩),
              fun h => hB_no4 a (Finset.mem_filter.mp ha2).1 (h ▸ (Finset.mem_filter.mp hb2).1),
              fun h => hB_no4 b (Finset.mem_filter.mp hb2).1 (h ▸ (Finset.mem_filter.mp ha2).1)⟩
    have hgap_y : ∀ a ∈ Sk 4 \ Sk 3, ∀ b ∈ Sk 4 \ Sk 3, a ≠ b →
        b ≠ a + 1 ∧ a ≠ b + 1 ∧ b ≠ a + 4 ∧ a ≠ b + 4 := by
      intro a ha b hb _
      have ha4 := (Finset.mem_sdiff.mp ha).1; have han3 := (Finset.mem_sdiff.mp ha).2
      have hb4 := (Finset.mem_sdiff.mp hb).1; have hbn3 := (Finset.mem_sdiff.mp hb).2
      refine ⟨fun h => hbn3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb4).1, by
                convert (Finset.mem_filter.mp ha4).2 using 1; norm_num; linear_combination h⟩),
              fun h => han3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha4).1, by
                convert (Finset.mem_filter.mp hb4).2 using 1; norm_num; linear_combination h⟩),
              fun h => hB_no4 a (Finset.mem_filter.mp ha4).1 (h ▸ (Finset.mem_filter.mp hb4).1),
              fun h => hB_no4 b (Finset.mem_filter.mp hb4).1 (h ▸ (Finset.mem_filter.mp ha4).1)⟩
    have p11 := hpair_xy x1 hx1 y1 hy1
    have p21 := hpair_xy x2 hx2 y1 hy1
    have p12 := hpair_xy x1 hx1 y2 hy2
    have p22 := hpair_xy x2 hx2 y2 hy2
    have gx := hgap_x x1 hx1 x2 hx2 hxne
    have gy := hgap_y y1 hy1 y2 hy2 hyne
    have hsum4 : ((x1 - y1 + 1).val + (x2 - y2 + 1).val) % L =
                 ((x1 - y2 + 1).val + (x2 - y1 + 1).val) % L := by
      rw [← ZMod.val_add, ← ZMod.val_add]; congr 1; ring
    have hval_step : ∀ (u w : ZMod L) (c : ℕ), c < 5 → u.val < 5 → w.val = u.val + c → w = u + (c : ZMod L) := by
      intro u w c hc hu hw
      apply (ZMod.val_injective L)
      rw [hw, ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hdx_ne : (x2 - y1 + 1).val ≠ (x1 - y1 + 1).val ∧
                  (x2 - y1 + 1).val ≠ (x1 - y1 + 1).val + 1 ∧
                  (x1 - y1 + 1).val ≠ (x2 - y1 + 1).val + 1 ∧
                  (x2 - y1 + 1).val ≠ (x1 - y1 + 1).val + 4 ∧
                  (x1 - y1 + 1).val ≠ (x2 - y1 + 1).val + 4 := by
      refine ⟨fun h => hxne (by have := (ZMod.val_injective L) h; linear_combination -this),
              fun h => gx.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gx.2.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gx.2.2.1 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gx.2.2.2 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this)⟩
    have hdy_ne : (x1 - y2 + 1).val ≠ (x1 - y1 + 1).val ∧
                  (x1 - y2 + 1).val ≠ (x1 - y1 + 1).val + 1 ∧
                  (x1 - y1 + 1).val ≠ (x1 - y2 + 1).val + 1 ∧
                  (x1 - y2 + 1).val ≠ (x1 - y1 + 1).val + 4 ∧
                  (x1 - y1 + 1).val ≠ (x1 - y2 + 1).val + 4 := by
      refine ⟨fun h => hyne (by have := (ZMod.val_injective L) h; linear_combination this),
              fun h => gy.2.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gy.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gy.2.2.2 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gy.2.2.1 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this)⟩
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsum4
    omega
  -- Combine start_block_charging_zmod on A' = A \ H3(A) with (ka, kb)!
  let A' := A.filter (fun x => x + 3 ∉ A)
  have hA'_card : A.card ≤ A'.card + 2 := by
    have hsp := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x + 3 ∈ A)
    dsimp only [A']
    omega
  have hA'_no3 : ∀ x ∈ A', x + 3 ∉ A' := fun x hx hx3 =>
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx3).1
  have hA'_no4 : ∀ x ∈ A', x + 4 ∉ A' := fun x hx hx4 =>
    hA_no4 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx4).1
  have hfinish : ∀ (ka kb : ℕ), (ka = 1 ∨ ka = 5) → (kb = 2 ∨ kb = 4) →
      (Sk ka \ Sk 3).card ≤ 1 → (Sk kb \ Sk 3).card ≤ 1 →
      5 * A.card + 3 * B.card ≤ 3 * L + 25 := by
    intro ka kb hka hkb haka hakb
    let AP := A.image (fun x => x - (ka : ZMod L)) ∪
              A.image (fun x => x - (kb : ZMod L)) ∪
              A.image (fun x => x - (3 : ZMod L))
    have hB_AP : (B ∩ AP).card ≤ 5 := by
      have hsub : B ∩ AP ⊆ (Sk ka \ Sk 3) ∪ ((Sk kb \ Sk 3) ∪ Sk 3) := by
        intro y hy
        simp only [Finset.mem_inter, AP, Finset.mem_union, Finset.mem_image] at hy
        obtain ⟨hyB, hAP⟩ := hy
        by_cases hy3 : y ∈ Sk 3
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hy3)
        · rcases hAP with (⟨x, hxA, hxeq⟩ | ⟨x, hxA, hxeq⟩) | ⟨x, hxA, hxeq⟩
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyB, by convert hxA using 1; linear_combination -hxeq⟩, hy3⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyB, by convert hxA using 1; linear_combination -hxeq⟩, hy3⟩))
          · exact absurd (Finset.mem_filter.mpr ⟨hyB, by convert hxA using 1; norm_num; linear_combination -hxeq⟩) hy3
      calc (B ∩ AP).card ≤ ((Sk ka \ Sk 3) ∪ ((Sk kb \ Sk 3) ∪ Sk 3)).card := Finset.card_le_card hsub
        _ ≤ (Sk ka \ Sk 3).card + ((Sk kb \ Sk 3) ∪ Sk 3).card := Finset.card_union_le _ _
        _ ≤ (Sk ka \ Sk 3).card + ((Sk kb \ Sk 3).card + (Sk 3).card) := by
            have := Finset.card_union_le (Sk kb \ Sk 3) (Sk 3); omega
        _ ≤ 5 := by omega
    have hB_plus_AP : B.card + AP.card ≤ L + 5 := by
      have hu := Finset.card_union_add_card_inter B AP
      have hleL : (B ∪ AP).card ≤ L := by
        have := Finset.card_le_univ (B ∪ AP); simpa [ZMod.card] using this
      omega
    have h5A'_le : 5 * A'.card ≤ 3 * AP.card := by
      have hshift_card : ∀ (m0 q1 q2 : ZMod L),
          (q1 = 1 ∨ q1 = 2) → (q2 = 2 ∨ q2 = 3) → q1 ≠ q2 →
          (∀ x ∈ A', x - m0 ∈ AP ∧ x + q1 - m0 ∈ AP ∧ x + q2 - m0 ∈ AP) →
          5 * A'.card ≤ 3 * AP.card := by
        intro m0 q1 q2 hq1 hq2 hq12 hmem_sh
        let Qset := A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)
        have h1 : 5 * A'.card ≤ 3 * Qset.card := start_block_charging_zmod hL A' hA'_no3 hA'_no4 q1 q2 hq1 hq2 hq12
        have hmaps : Set.MapsTo (fun z : ZMod L => z - m0) (Qset : Set (ZMod L)) (AP : Set (ZMod L)) := by
          intro z hz
          simp only [Finset.mem_coe, Qset, Finset.mem_union, Finset.mem_image] at hz ⊢
          rcases hz with (hx | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
          · exact (hmem_sh z hx).1
          · exact (hmem_sh x hx).2.1
          · exact (hmem_sh x hx).2.2
        have hinj : Set.InjOn (fun z : ZMod L => z - m0) (Qset : Set (ZMod L)) :=
          fun a _ b _ h => sub_left_inj.mp h
        have hle := Finset.card_le_card_of_injOn _ hmaps hinj
        omega
      have hne_z : ∀ a b : ℕ, a < b → b < 5 → (a : ZMod L) ≠ (b : ZMod L) := by
        intro a b hab hb h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      have hA'_sub : ∀ x ∈ A', x ∈ A := fun x hx => (Finset.mem_filter.mp hx).1
      rcases hka with rfl | rfl <;> rcases hkb with rfl | rfl
      · apply hshift_card 3 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩),
                Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩
      · apply hshift_card 4 1 3 (Or.inl rfl) (Or.inr rfl) (by simpa using hne_z 1 3 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩
      · apply hshift_card 5 2 3 (Or.inr rfl) (Or.inr rfl) (by simpa using hne_z 2 3 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩
      · apply hshift_card 5 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)⟩
    omega
  rcases ha15 with (h1e | h5e) | ⟨ha1_le, _⟩ <;> rcases ha24 with ha2_le | ha4_le
  · exact hfinish 1 2 (Or.inl rfl) (Or.inl rfl) (by simp [h1e]) ha2_le
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) (by simp [h1e]) ha4_le
  · exact hfinish 5 2 (Or.inr rfl) (Or.inl rfl) (by simp [h5e]) ha2_le
  · exact hfinish 5 4 (Or.inr rfl) (Or.inr rfl) (by simp [h5e]) ha4_le
  · exact hfinish 1 2 (Or.inl rfl) (Or.inl rfl) ha1_le ha2_le
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) ha1_le ha4_le

/-- Main Theorem C1 (zero-exhaustion): `8 * min(d(u, O), d(v, O)) <= 3 * L + 25` for all `L >= 13`. -/
theorem thm_c1_pair_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    8 * min A.card B.card ≤ 3 * L + 25 := by
  intro Afin Bfin
  -- Lift neighborhoods to ZMod L via z ↦ ⟨z.val, ZMod.val_lt z⟩
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  let Az := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u (f (toFin z)))
  let Bz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v (f (toFin z)))
  have hcard_eq : ∀ (w : V), ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj w (f x))).card =
      ((Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj w (f (toFin z)))).card := by
    intro w
    refine Finset.card_bij (fun (x : Fin L) _ => (x.val : ZMod L)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : toFin (x.val : ZMod L) = x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
      rwa [heq]
    · intro a _ b _ h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv
      exact Fin.ext hv
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨toFin z, hz, by simp [toFin]⟩
  have hAcard : Afin.card = Az.card := hcard_eq u
  have hBcard : Bfin.card = Bz.card := hcard_eq v
  -- Bridge ZMod L arithmetic to Fin L for single-vertex, non-crossing, and crossing lemmas
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have htoFin_sub : ∀ (z w : ZMod L), (toFin z - toFin w).val = (z - w).val := by
    intro z w
    have h1 : toFin z = toFin w + ⟨(z - w).val, ZMod.val_lt _⟩ := by
      apply Fin.ext; dsimp only [toFin]; rw [Fin.val_add, ← ZMod.val_add]; congr 1; ring
    have h2 : toFin z - toFin w = ⟨(z - w).val, ZMod.val_lt _⟩ := by rw [h1]; abel
    rw [h2]
  have hno4 : ∀ (w : V), w ∈ U → (∀ j, f j ≠ w) →
      let Wz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj w (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro w hwU hw_out Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx4).2
    have h4 : toFin (x + 4) = ⟨((toFin x).val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      simpa using htoFin_add x 4
    rw [h4] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj w hwU hw_out (toFin x) 4 (by omega) (by omega) h1 h2
    rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno hcyc
  have hcr_gen : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) →
      let Au := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
    intro u0 v0 hu0 hv0 huv0 hu0_out hv0_out Au Bv k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A ⟨hlo, hhi⟩
    have hv1 := (Finset.mem_filter.mp hy1).2
    have hu1 := (Finset.mem_filter.mp hy1A).2
    have hv2 := (Finset.mem_filter.mp hy2).2
    have hu2 := (Finset.mem_filter.mp hy2A).2
    rw [htoFin_add] at hu1 hu2
    rw [← htoFin_sub] at hlo hhi
    exact hno (crossing_6_cycle (by omega) f hmem hadj u0 v0 hu0 hv0 huv0 hu0_out hv0_out
      k1 k2 hk1 hk2 hks (toFin y1) (toFin y2) hlo hhi hv1 hu1 hv2 hu2)
  -- Either |H3(Az)| <= 2 or |H3(Bz)| <= 2!
  let H3A := Az.filter (fun x => x + 3 ∈ Az)
  let H3B := Bz.filter (fun x => x + 3 ∈ Bz)
  by_cases hBemp : H3B = ∅
  · have hB0 : H3B.card ≤ 2 := by simp [hBemp]
    have h1 := thm_c1_asym_zmod hL_ge Bz Az (hno4 v hvU hv_out) (hno4 u huU hu_out) hB0
      (hcr_gen v u hvU huU huv.symm hv_out hu_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
    have hA2 : H3A.card ≤ 2 := by
      let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
      have hT_card : T.card = H3A.card := by
        apply Finset.card_image_of_injOn
        intro a _ b _ hab; have := (ZMod.val_injective L) hab; linear_combination this
      have hT_sub : ∀ a ∈ T, a < 5 := by
        intro a ha
        simp only [T, Finset.mem_image] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        have hnc : ¬ (3 ≤ (y0 - x).val ∧ (y0 - x).val ≤ L - 3) := by
          intro ⟨hlo, hhi⟩
          have hu1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          have hu2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
          have hv1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0).1).2
          have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0).2).2
          have h3eq : ∀ z : ZMod L, toFin (z + 3) = toFin z + 3 := by
            intro z; apply Fin.ext; dsimp only [toFin]
            have hz3 : (3 : ZMod L).val = 3 := by simpa using zmod_val_small (L := L) 3 (by omega)
            have hf3 : (3 : Fin L).val = 3 := by change 3 % L = 3; exact Nat.mod_eq_of_lt (by omega)
            rw [ZMod.val_add, Fin.val_add, hz3, hf3]
          rw [h3eq] at hu2 hv2
          rw [← htoFin_sub] at hlo hhi
          exact hno (non_crossing_33_cycle (by omega) f hmem hadj u v huU hvU huv hu_out hv_out
            (toFin x) (toFin y0) hlo hhi hu1 hu2 hv1 hv2)
        have hlt := ZMod.val_lt (y0 - x)
        have hadd : ((x - y0 + 2).val + (y0 - x).val) % L = 2 := by
          rw [← ZMod.val_add, show (x - y0 + 2) + (y0 - x) = 2 by ring]
          simpa using zmod_val_small (L := L) 2 (by omega)
        have hlt1 := ZMod.val_lt (x - y0 + 2)
        have hcases := mod_eq_imp_sum hlt1 hlt (by omega) hadd
        omega
      have hT_no_adj : ∀ a ∈ T, ∀ b ∈ T, a < b → b - a ≠ 1 ∧ b - a ≠ 4 := by
        intro a ha b hb hab
        simp only [T, Finset.mem_image] at ha hb
        obtain ⟨x1, hx1, rfl⟩ := ha; obtain ⟨x2, hx2, rfl⟩ := hb
        have hx1A := (Finset.mem_filter.mp hx1).1
        have hx2A := (Finset.mem_filter.mp hx2).1
        have hx2_3A := (Finset.mem_filter.mp hx2).2
        have h1lt := hT_sub _ (Finset.mem_image.mpr ⟨x1, hx1, rfl⟩)
        have h2lt := hT_sub _ (Finset.mem_image.mpr ⟨x2, hx2, rfl⟩)
        refine ⟨fun h1 => ?_, fun h4 => ?_⟩
        · have hstep : x2 = x1 + 1 := by
            have : x2 - y0 + 2 = (x1 - y0 + 2) + 1 := (ZMod.val_injective L) (by
              rw [ZMod.val_add (x1 - y0 + 2) 1, ZMod.val_one'' (by omega : L ≠ 1), Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
          exact hno4 u huU hu_out x1 hx1A (by convert hx2_3A using 1; rw [hstep]; ring)
        · have hstep : x2 = x1 + 4 := by
            have : x2 - y0 + 2 = (x1 - y0 + 2) + 4 := (ZMod.val_injective L) (by
              have hz4 : (4 : ZMod L).val = 4 := by simpa using zmod_val_small (L := L) 4 (by omega)
              rw [ZMod.val_add (x1 - y0 + 2) 4, hz4, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
          exact hno4 u huU hu_out x1 hx1A (hstep ▸ hx2A)
      by_contra hgt2
      push Not at hgt2
      let e := T.orderEmbOfFin rfl
      have m0 : e ⟨0, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨0, by omega⟩
      have m1 : e ⟨1, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨1, by omega⟩
      have m2 : e ⟨2, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨2, by omega⟩
      have s01 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ := e.strictMono (by show 0 < 1; omega)
      have s12 : e ⟨1, by omega⟩ < e ⟨2, by omega⟩ := e.strictMono (by show 1 < 2; omega)
      have h05 := hT_sub _ m0; have h15 := hT_sub _ m1; have h25 := hT_sub _ m2
      have n01 := hT_no_adj _ m0 _ m1 s01
      have n12 := hT_no_adj _ m1 _ m2 s12
      have n02 := hT_no_adj _ m0 _ m2 (lt_trans s01 s12)
      omega
    have h1 := thm_c1_asym_zmod hL_ge Az Bz (hno4 u huU hu_out) (hno4 v hvU hv_out) hA2
      (hcr_gen u v huU hvU huv hu_out hv_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega

end OddCycleLibC1


/-
# Lemma 3b: Unified 1-Pivot Global Diagonal O-O Bound (`OddGlobalDiagOO.lean`)

Proves that for two vertex-disjoint odd cycles `O1` (length `L1 >= 50`) and `O2`
(length `L2`, `L1 <= L2`, `Delta = L2 - L1 <= 10`) in a graph `G` with NO `C_{L1 - 2}`:
  `e(O1, O2) <= (4 * (L2 - L1) + 12) * L2`.
-/

namespace OddGlobalDiagOO

open SimpleGraph Finset

private lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

private lemma cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext; rw [hxy]; simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]; exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℕ) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  omega

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β] (P : Finset α)
    (g : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ P.biUnion g, f x ≤ ∑ p ∈ P, ∑ x ∈ g p, f x := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_nat (g a) (s.biUnion g) f
    omega

private lemma cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V}
    (vs : List V) (hlen : 3 ≤ vs.length) (hnd : vs.Nodup)
    (hch : vs.IsChain G.Adj)
    (hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega))) :
    cycleGraph vs.length ⊑ G := by
  have : NeZero vs.length := ⟨by omega⟩
  let fn : Fin vs.length → V := fun i => vs[i.val]'i.isLt
  have hinj : Function.Injective fn := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  refine cycleGraph_of_fin_adj hlen fn hinj ?_
  intro i
  have hi := i.isLt
  have hsucc := fin_val_add_one (by omega) i
  by_cases hlt : i.val + 1 < vs.length
  · have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos hlt]
    have hstep := (List.isChain_iff_getElem.mp hch) i.val hlt
    simp only [fn]; convert hstep using 2
  · have hy : i.val = vs.length - 1 := by omega
    have hx : (i + 1).val = 0 := by rw [hsucc, if_neg hlt]
    simp only [fn, hy, hx]; exact hwrap

private lemma isChain_append {V : Type*} {R : V → V → Prop} :
    ∀ (l1 l2 : List V), l1.IsChain R → l2.IsChain R →
      (∀ (h1 : l1 ≠ []) (h2 : l2 ≠ []), R (l1.getLast h1) (l2.head h2)) →
      (l1 ++ l2).IsChain R := by
  intro l1 l2 h1 h2 hmid
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l1.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact (List.isChain_iff_getElem.mp h1) i hlt
  · by_cases heq : i + 1 = l1.length
    · have hi1 : i < l1.length := by omega
      have hne1 : l1 ≠ [] := by intro h; simp [h] at hi1
      have hne2 : l2 ≠ [] := by intro h; simp [h] at hi; omega
      rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
      have hl1 : l1[i] = l1.getLast hne1 := by rw [List.getLast_eq_getElem]; congr 1; omega
      have hl2 : l2[i + 1 - l1.length]'(by omega) = l2.head hne2 := by
        rw [List.head_eq_getElem_zero]; congr 1; omega
      rw [hl1, hl2]; exact hmid hne1 hne2
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep := (List.isChain_iff_getElem.mp h2) (i - l1.length) (by omega)
      convert hstep using 2; omega

/-- Shared inductive `(+2)`-detour chain between `b 0 < b 1 < ... < b (2*q) < L1` on `(O1, O2)`. -/
private lemma exists_detour_list {V : Type*} {G : SimpleGraph V}
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL12 : L1 ≤ L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (t2 : Fin L2) :
    ∀ (q : ℕ) (b : Fin (2 * q + 1) → ℕ),
      StrictMono b → (hlt : ∀ i, b i < L1) →
      (∀ i, G.Adj (f1 ⟨b i, hlt i⟩) (f2 (t2 + ⟨b i, by have := hlt i; omega⟩))) →
      ∃ dl : List V,
        dl.length = b ⟨2 * q, by omega⟩ - b ⟨0, by omega⟩ + 2 * q ∧
        dl.Nodup ∧ dl.IsChain G.Adj ∧
        (∀ hne : dl ≠ [], dl.head hne = f1 ⟨b ⟨0, by omega⟩, hlt _⟩ ∧
          dl.getLast hne = f2 (t2 + ⟨b ⟨2 * q, by omega⟩, by have := hlt ⟨2 * q, by omega⟩; omega⟩)) ∧
        (∀ w ∈ dl,
          (∃ (u : ℕ) (hu : u < L1), b ⟨0, by omega⟩ ≤ u ∧ u < b ⟨2 * q, by omega⟩ ∧ w = f1 ⟨u, hu⟩) ∨
          (∃ (u : ℕ) (hu : u < L2), b ⟨0, by omega⟩ < u ∧ u ≤ b ⟨2 * q, by omega⟩ ∧ w = f2 (t2 + ⟨u, hu⟩))) := by
  intro q
  induction q with
  | zero =>
    intro b _ _ _
    exact ⟨[], by simp, List.nodup_nil, List.isChain_nil, fun h => absurd rfl h, fun _ h => by simp at h⟩
  | succ q ih =>
    intro b hmono hlt hadj
    let b' : Fin (2 * q + 1) → ℕ := fun i => b ⟨i.val, by omega⟩
    have hmono' : StrictMono b' := fun i j hij => hmono (show (⟨i.val, by omega⟩ : Fin (2 * (q + 1) + 1)) < ⟨j.val, by omega⟩ from hij)
    have hlt' : ∀ i, b' i < L1 := fun i => hlt ⟨i.val, by omega⟩
    have hadj' : ∀ i, G.Adj (f1 ⟨b' i, hlt' i⟩) (f2 (t2 + ⟨b' i, by have := hlt' i; omega⟩)) :=
      fun i => hadj ⟨i.val, by omega⟩
    obtain ⟨dl0, hlen0, hnd0, hch0, hend0, hmem0⟩ := ih b' hmono' hlt' hadj'
    let a0 := b ⟨2 * q, by omega⟩
    let a1 := b ⟨2 * q + 1, by omega⟩
    let a2 := b ⟨2 * q + 2, by omega⟩
    have h01 : a0 < a1 := hmono (show (⟨2 * q, by omega⟩ : Fin _) < ⟨2 * q + 1, by omega⟩ by simp)
    have h12 : a1 < a2 := hmono (show (⟨2 * q + 1, by omega⟩ : Fin _) < ⟨2 * q + 2, by omega⟩ by simp)
    have h0_ge : b ⟨0, by omega⟩ ≤ a0 := by
      by_cases hq0 : q = 0
      · subst hq0; exact le_refl _
      · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
    have ha2_lt : a2 < L1 := hlt ⟨2 * q + 2, by omega⟩
    let seg1 : List V := (List.range (a1 - a0 + 1)).map (fun s => f1 ⟨(a0 + s) % L1, Nat.mod_lt _ (by omega)⟩)
    let seg2 : List V := (List.range (a2 - a1 + 1)).map (fun s => f2 (t2 + ⟨(a1 + s) % L2, Nat.mod_lt _ (by omega)⟩))
    have hseg1_len : seg1.length = a1 - a0 + 1 := by simp [seg1]
    have hseg2_len : seg2.length = a2 - a1 + 1 := by simp [seg2]
    have hseg1_ne : seg1 ≠ [] := by intro h; have := congrArg List.length h; simp [hseg1_len] at this
    have hseg2_ne : seg2 ≠ [] := by intro h; have := congrArg List.length h; simp [hseg2_len] at this
    have hseg1_nd : seg1.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      simp only [seg1, List.getElem_map, List.getElem_range] at hij
      have hval := congrArg Fin.val (hf1 hij)
      have hi : i.val < a1 - a0 + 1 := by have := i.isLt; omega
      have hj : j.val < a1 - a0 + 1 := by have := j.isLt; omega
      simp only [Nat.mod_eq_of_lt (by omega : a0 + i.val < L1),
                 Nat.mod_eq_of_lt (by omega : a0 + j.val < L1)] at hval
      exact Fin.ext (by omega)
    have hseg2_nd : seg2.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      simp only [seg2, List.getElem_map, List.getElem_range] at hij
      have hval := congrArg Fin.val (add_left_cancel (hf2 hij))
      have hi : i.val < a2 - a1 + 1 := by have := i.isLt; omega
      have hj : j.val < a2 - a1 + 1 := by have := j.isLt; omega
      simp only [Nat.mod_eq_of_lt (by omega : a1 + i.val < L2),
                 Nat.mod_eq_of_lt (by omega : a1 + j.val < L2)] at hval
      exact Fin.ext (by omega)
    have hseg1_ch : seg1.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]; intro i hi
      simp only [seg1, List.length_map, List.length_range] at hi
      simp only [seg1, List.getElem_map, List.getElem_range]
      have hstep : (⟨(a0 + (i + 1)) % L1, Nat.mod_lt _ (by omega)⟩ : Fin L1) =
          ⟨(a0 + i) % L1, Nat.mod_lt _ (by omega)⟩ + 1 := by
        apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
        simp only [Nat.mod_eq_of_lt (by omega : a0 + i < L1),
                   Nat.mod_eq_of_lt (by omega : a0 + (i + 1) < L1)]
        split_ifs <;> omega
      rw [hstep]; exact hcyc1 _
    have hseg2_ch : seg2.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]; intro i hi
      simp only [seg2, List.length_map, List.length_range] at hi
      simp only [seg2, List.getElem_map, List.getElem_range]
      have hstep : t2 + (⟨(a1 + (i + 1)) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) =
          (t2 + ⟨(a1 + i) % L2, Nat.mod_lt _ (by omega)⟩) + 1 := by
        rw [add_assoc]; congr 1; apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
        simp only [Nat.mod_eq_of_lt (by omega : a1 + i < L2),
                   Nat.mod_eq_of_lt (by omega : a1 + (i + 1) < L2)]
        split_ifs <;> omega
      rw [hstep]; exact hcyc2 _
    have hseg1_head : seg1.head hseg1_ne = f1 ⟨a0, by omega⟩ := by
      rw [List.head_eq_getElem_zero]; simp only [seg1, List.getElem_map, List.getElem_range, add_zero]
      congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    have hseg1_last : seg1.getLast hseg1_ne = f1 ⟨a1, by omega⟩ := by
      rw [List.getLast_eq_getElem]; simp only [seg1, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 1; apply Fin.ext; change (a0 + (a1 - a0 + 1 - 1)) % L1 = a1
      rw [show a0 + (a1 - a0 + 1 - 1) = a1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hseg2_head : seg2.head hseg2_ne = f2 (t2 + ⟨a1, by omega⟩) := by
      rw [List.head_eq_getElem_zero]; simp only [seg2, List.getElem_map, List.getElem_range, add_zero]
      congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    have hseg2_last : seg2.getLast hseg2_ne = f2 (t2 + ⟨a2, by omega⟩) := by
      rw [List.getLast_eq_getElem]; simp only [seg2, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 2; apply Fin.ext; change (a1 + (a2 - a1 + 1 - 1)) % L2 = a2
      rw [show a1 + (a2 - a1 + 1 - 1) = a2 by omega, Nat.mod_eq_of_lt (by omega)]
    have hseg12_ch : (seg1 ++ seg2).IsChain G.Adj := by
      apply isChain_append seg1 seg2 hseg1_ch hseg2_ch
      intro _ _; rw [hseg1_last, hseg2_head]
      exact hadj ⟨2 * q + 1, by omega⟩
    have hseg1_mem : ∀ w ∈ seg1, ∃ (u : ℕ) (hu : u < L1), a0 ≤ u ∧ u ≤ a1 ∧ w = f1 ⟨u, hu⟩ := by
      intro w hw
      simp only [seg1, List.mem_map, List.mem_range] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      refine ⟨a0 + s, by omega, by omega, by omega, ?_⟩
      congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    have hseg2_mem : ∀ w ∈ seg2, ∃ (u : ℕ) (hu : u < L2), a1 ≤ u ∧ u ≤ a2 ∧ w = f2 (t2 + ⟨u, hu⟩) := by
      intro w hw
      simp only [seg2, List.mem_map, List.mem_range] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      refine ⟨a1 + s, by omega, by omega, by omega, ?_⟩
      congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    have hseg12_nd : (seg1 ++ seg2).Nodup := by
      rw [List.nodup_append]; refine ⟨hseg1_nd, hseg2_nd, ?_⟩
      intro x hx y hy heq; subst heq
      obtain ⟨u1, hu1, _, _, rfl⟩ := hseg1_mem x hx
      obtain ⟨u2, hu2, _, _, h2⟩ := hseg2_mem _ hy
      exact hdisj _ _ h2
    have ha2_eq : ∀ h : 2 * (q + 1) < 2 * (q + 1) + 1, b ⟨2 * (q + 1), h⟩ = a2 := fun h => by
      dsimp only [a2]; congr 1
    let dl := dl0 ++ (seg1 ++ seg2)
    refine ⟨dl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha2_eq]
      simp only [dl, List.length_append, hlen0, hseg1_len, hseg2_len, b', a0, a1, a2]
      dsimp only [a0, a1, a2] at h0_ge h01 h12
      omega
    · rw [List.nodup_append]; refine ⟨hnd0, hseg12_nd, ?_⟩
      intro x hx y hy heq; subst heq
      rcases hmem0 x hx with ⟨u0, hu0, _, hu0_lt, rfl⟩ | ⟨u0, hu0, _, hu0_le, rfl⟩
      · rcases List.mem_append.mp hy with hy1 | hy2
        · obtain ⟨u1, hu1, hu1_ge, _, h1⟩ := hseg1_mem _ hy1
          have hfv : u0 = u1 := congrArg Fin.val (hf1 h1)
          dsimp only [b', a0] at hu0_lt hu1_ge; omega
        · obtain ⟨u2, hu2, _, _, h2⟩ := hseg2_mem _ hy2
          exact hdisj _ _ h2
      · rcases List.mem_append.mp hy with hy1 | hy2
        · obtain ⟨u1, hu1, _, _, h1⟩ := hseg1_mem _ hy1
          exact (hdisj _ _ h1.symm).elim
        · obtain ⟨u2, hu2, hu2_ge, _, h2⟩ := hseg2_mem _ hy2
          have hfv : u0 = u2 := congrArg Fin.val (add_left_cancel (hf2 h2))
          dsimp only [b', a0, a1] at hu0_le hu2_ge h01; omega
    · apply isChain_append dl0 (seg1 ++ seg2) hch0 hseg12_ch
      intro hne0 _
      rw [(hend0 hne0).2, List.head_append_of_ne_nil hseg1_ne, hseg1_head]
      exact (hadj ⟨2 * q, by omega⟩).symm
    · intro hne
      constructor
      · by_cases h0 : dl0 = []
        · have hq0 : q = 0 := by
            have := congrArg List.length h0; simp only [List.length_nil, hlen0] at this; omega
          have ha0_eq : a0 = b ⟨0, by omega⟩ := by
            dsimp only [a0]; congr 1; exact Fin.ext (by simp [hq0])
          simp only [dl, h0, List.nil_append, List.head_append_of_ne_nil hseg1_ne, hseg1_head]
          congr 1; exact Fin.ext ha0_eq
        · simp only [dl, List.head_append_of_ne_nil h0, (hend0 h0).1]; rfl
      · have hne12 : seg1 ++ seg2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ hseg2_ne
        simp only [dl, List.getLast_append_of_ne_nil _ hne12, List.getLast_append_of_ne_nil _ hseg2_ne, hseg2_last, ha2_eq]
    · intro w hw
      simp only [ha2_eq]
      rcases List.mem_append.mp hw with hw0 | hw12
      · rcases hmem0 w hw0 with ⟨u, hu, h1, h2, rfl⟩ | ⟨u, hu, h1, h2, rfl⟩
        · left; exact ⟨u, hu, h1, by dsimp only [b', a0, a1, a2] at h2 h01 h12 ⊢; omega, rfl⟩
        · right; exact ⟨u, hu, h1, by dsimp only [b', a0, a1, a2] at h2 h01 h12 ⊢; omega, rfl⟩
      · rcases List.mem_append.mp hw12 with hw1 | hw2
        · obtain ⟨u, hu, h1, h2, rfl⟩ := hseg1_mem w hw1
          left; exact ⟨u, hu, by dsimp only [a0] at h0_ge h1; omega, by dsimp only [a1, a2] at h12 h2; omega, rfl⟩
        · obtain ⟨u, hu, h1, h2, rfl⟩ := hseg2_mem w hw2
          right; exact ⟨u, hu, by dsimp only [a0, a1] at h0_ge h01 h1; omega, by dsimp only [a2] at h2; omega, rfl⟩

/-- Lemma 1.1(1): Non-wrapping `O1`-detour (`4 <= 2*r <= L1 - 3`). -/
private lemma detour_nonwrap_O1 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1_lo : 10 ≤ L1) (hL12 : L1 ≤ L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin L2} {r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    {v1 : ℕ} (hv1 : v1 < L1) (hv1_adj : G.Adj (f1 ⟨v1, hv1⟩) (f2 (t1 + ⟨v1, by omega⟩))) :
    ((Finset.range L1).filter (fun v =>
      ∃ hv : v < L1, v1 + 2 * r + 1 ≤ v ∧ G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card ≤ 2 * r - 4 := by
  by_contra hgt
  push Not at hgt
  let S := (Finset.range L1).filter (fun v =>
    ∃ hv : v < L1, v1 + 2 * r + 1 ≤ v ∧ G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))
  let q := r - 2
  have hS_ge : 2 * q + 1 ≤ S.card := by change 2 * r - 4 < S.card at hgt; dsimp only [q]; omega
  let emb := S.orderEmbOfFin rfl
  let b : Fin (2 * q + 1) → ℕ := fun i => emb ⟨i.val, by omega⟩
  have hb_mono : StrictMono b := fun i j hij => emb.strictMono hij
  have hb_mem : ∀ i, b i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl ⟨i.val, by omega⟩
  have hb_lt : ∀ i, b i < L1 := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (hb_mem i)).1
  have hb_ge : ∀ i, v1 + 2 * r + 1 ≤ b i := fun i => (Finset.mem_filter.mp (hb_mem i)).2.2.1
  have hb_adj : ∀ i, G.Adj (f1 ⟨b i, hb_lt i⟩) (f2 (t2 + ⟨b i, by have := hb_lt i; omega⟩)) :=
    fun i => (Finset.mem_filter.mp (hb_mem i)).2.2.2
  obtain ⟨dl, hdl_len, hdl_nd, hdl_ch, hdl_end, hdl_mem⟩ :=
    exists_detour_list hL12 hf1 hf2 hdisj hcyc1 hcyc2 t2 q b hb_mono hb_lt hb_adj
  let b0 := b ⟨0, by omega⟩
  let b2q := b ⟨2 * q, by omega⟩
  have hb0_ge : v1 + 2 * r + 1 ≤ b0 := hb_ge ⟨0, by omega⟩
  have hb0_le_b2q : b0 ≤ b2q := by
    by_cases hq0 : q = 0
    · simp [b0, b2q, hq0]
    · exact le_of_lt (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
  have hb2q_lt : b2q < L1 := hb_lt ⟨2 * q, by omega⟩
  let o2arc : List V := (List.range (b0 - v1 - 2 * r + 1)).map
    (fun s => f2 (t2 + ⟨(v1 + 2 * r + s) % L2, Nat.mod_lt _ (by omega)⟩))
  let P0 : List V := f1 ⟨v1, hv1⟩ :: o2arc
  let Pend : List V := (List.range (L1 - (b2q - v1))).map
    (fun s => f1 (⟨b2q, hb2q_lt⟩ + ⟨s % L1, Nat.mod_lt _ (by omega)⟩))
  have ho2_ne : o2arc ≠ [] := by intro h; have := congrArg List.length h; simp [o2arc] at this
  have hPend_ne : Pend ≠ [] := by intro h; have := congrArg List.length h; simp [Pend] at this; omega
  have hP0_len : P0.length = b0 - v1 - 2 * r + 2 := by simp [P0, o2arc]
  have hPend_len : Pend.length = L1 - (b2q - v1) := by simp [Pend]
  have ho2_mem : ∀ w ∈ o2arc, ∃ (u : ℕ) (hu : u < L2), v1 + 2 * r ≤ u ∧ u ≤ b0 ∧ w = f2 (t2 + ⟨u, hu⟩) := by
    intro w hw; simp only [o2arc, List.mem_map, List.mem_range] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    refine ⟨v1 + 2 * r + s, by omega, by omega, by omega, ?_⟩
    congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hPend_mem : ∀ w ∈ Pend, ∃ (u : ℕ) (hu : u < L1), (b2q ≤ u ∨ u < v1) ∧ w = f1 ⟨u, hu⟩ := by
    intro w hw; simp only [Pend, List.mem_map, List.mem_range] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    let x : Fin L1 := ⟨b2q, hb2q_lt⟩ + ⟨s % L1, Nat.mod_lt _ (by omega)⟩
    refine ⟨x.val, x.isLt, ?_, by simp [x]⟩
    have hx : x.val = (b2q + s) % L1 := by
      simp only [x, Fin.val_add, Nat.mod_eq_of_lt (by omega : s < L1)]
    rw [hx]
    by_cases hlt : b2q + s < L1
    · left; rw [Nat.mod_eq_of_lt hlt]; omega
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · intro hmem; obtain ⟨u, hu, _, _, heq⟩ := ho2_mem _ hmem; exact hdisj _ _ heq
    · rw [List.nodup_iff_injective_getElem]; intro i j hij
      simp only [o2arc, List.getElem_map, List.getElem_range] at hij
      have hval := congrArg Fin.val (add_left_cancel (hf2 hij))
      have hi : i.val < b0 - v1 - 2 * r + 1 := by have := i.isLt; simp only [o2arc, List.length_map, List.length_range] at this; exact this
      have hj : j.val < b0 - v1 - 2 * r + 1 := by have := j.isLt; simp only [o2arc, List.length_map, List.length_range] at this; exact this
      simp only [Nat.mod_eq_of_lt (by omega : v1 + 2 * r + i.val < L2),
                 Nat.mod_eq_of_lt (by omega : v1 + 2 * r + j.val < L2)] at hval
      exact Fin.ext (by omega)
  have hPend_nd : Pend.Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro i j hij
    simp only [Pend, List.getElem_map, List.getElem_range] at hij
    have hval := congrArg Fin.val (add_left_cancel (hf1 hij))
    have hi : i.val < L1 - (b2q - v1) := by have := i.isLt; simp [Pend] at this; exact this
    have hj : j.val < L1 - (b2q - v1) := by have := j.isLt; simp [Pend] at this; exact this
    simp only [Nat.mod_eq_of_lt (by omega : i.val < L1),
               Nat.mod_eq_of_lt (by omega : j.val < L1)] at hval
    exact Fin.ext hval
  have ho2_ch : o2arc.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [o2arc, List.length_map, List.length_range] at hi
    simp only [o2arc, List.getElem_map, List.getElem_range]
    have hstep : t2 + (⟨(v1 + 2 * r + (i + 1)) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) =
        (t2 + ⟨(v1 + 2 * r + i) % L2, Nat.mod_lt _ (by omega)⟩) + 1 := by
      have h1 : (⟨(v1 + 2 * r + (i + 1)) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) =
          ⟨(v1 + 2 * r + i) % L2, Nat.mod_lt _ (by omega)⟩ + 1 := by
        apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
        simp only [Nat.mod_eq_of_lt (by omega : v1 + 2 * r + i < L2),
                   Nat.mod_eq_of_lt (by omega : v1 + 2 * r + (i + 1) < L2)]
        split_ifs <;> omega
      rw [h1, ← add_assoc]
    rw [hstep]; exact hcyc2 _
  have hP0_ch : P0.IsChain G.Adj := by
    change ([f1 ⟨v1, hv1⟩] ++ o2arc).IsChain G.Adj
    apply isChain_append [f1 ⟨v1, hv1⟩] o2arc (List.isChain_singleton _) ho2_ch
    intro _ _
    simp only [List.getLast_singleton]
    rw [List.head_eq_getElem_zero]; simp only [o2arc, List.getElem_map, List.getElem_range, add_zero]
    have ht1v : t1 + (⟨v1, by omega⟩ : Fin L2) = t2 + ⟨(v1 + 2 * r) % L2, Nat.mod_lt _ (by omega)⟩ := by
      have hsub : t1 = t2 + ⟨2 * r, by omega⟩ := ht_eq
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add, show t1.val = (t2.val + 2 * r) % L2 from by rw [hsub, Fin.val_add]]
      simp only [Nat.mod_add_mod, Nat.add_mod_mod]
      congr 1; omega
    rw [← ht1v]; exact hv1_adj
  have hPend_ch : Pend.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [Pend, List.length_map, List.length_range] at hi
    simp only [Pend, List.getElem_map, List.getElem_range]
    have hstep : (⟨b2q, hb2q_lt⟩ : Fin L1) + ⟨(i + 1) % L1, Nat.mod_lt _ (by omega)⟩ =
        (⟨b2q, hb2q_lt⟩ + ⟨i % L1, Nat.mod_lt _ (by omega)⟩) + 1 := by
      rw [add_assoc]; congr 1; apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
      simp only [Nat.mod_eq_of_lt (by omega : i < L1), Nat.mod_eq_of_lt (by omega : i + 1 < L1)]
      split_ifs <;> omega
    rw [hstep]; exact hcyc1 _
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 (t2 + ⟨b0, by omega⟩) := by
    simp only [P0, List.getLast_cons ho2_ne]
    rw [List.getLast_eq_getElem]; simp only [o2arc, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    congr 2; apply Fin.ext
    change (v1 + 2 * r + (b0 - v1 - 2 * r + 1 - 1)) % L2 = b0
    rw [show v1 + 2 * r + (b0 - v1 - 2 * r + 1 - 1) = b0 by omega, Nat.mod_eq_of_lt (by omega)]
  have hPend_head : Pend.head hPend_ne = f1 ⟨b2q, hb2q_lt⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [Pend, List.getElem_map, List.getElem_range, Nat.zero_mod]
    congr 1; apply Fin.ext; simp
  have hPend_last_adj : G.Adj (Pend.getLast hPend_ne) (f1 ⟨v1, hv1⟩) := by
    rw [List.getLast_eq_getElem]; simp only [Pend, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    have hnext : (⟨v1, hv1⟩ : Fin L1) = (⟨b2q, hb2q_lt⟩ + ⟨(L1 - (b2q - v1) - 1) % L1, Nat.mod_lt _ (by omega)⟩) + 1 := by
      apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_one']
      simp only [Nat.mod_eq_of_lt (by omega : L1 - (b2q - v1) - 1 < L1),
                 Nat.mod_eq_of_lt (by omega : 1 < L1), Nat.mod_add_mod]
      have hsum : b2q + (L1 - (b2q - v1) - 1) + 1 = L1 + v1 := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hv1]
    rw [hnext]; exact hcyc1 _
  let vs := P0 ++ dl ++ Pend
  have hvs_len : vs.length = L1 - 2 := by
    simp only [vs, List.length_append, hP0_len, hdl_len, hPend_len]
    dsimp only [b0, b2q, q] at hb0_ge hb0_le_b2q hb2q_lt ⊢; omega
  have hvs_nd : vs.Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hP0_nd, hdl_nd, ?_⟩, hPend_nd, ?_⟩
    · intro x hx y hy heq; subst heq
      rcases List.mem_cons.mp hx with rfl | hxo2
      · rcases hdl_mem _ hy with ⟨u, hu, hu1, _, h1⟩ | ⟨u, hu, _, _, h2⟩
        · have hfv : v1 = u := congrArg Fin.val (hf1 h1); dsimp only [b0] at hb0_ge; omega
        · exact hdisj _ _ h2
      · obtain ⟨u0, hu0, _, hu0_le, rfl⟩ := ho2_mem _ hxo2
        rcases hdl_mem _ hy with ⟨u, hu, _, _, h1⟩ | ⟨u, hu, hu1, _, h2⟩
        · exact (hdisj _ _ h1.symm).elim
        · have hfv : u0 = u := congrArg Fin.val (add_left_cancel (hf2 h2)); dsimp only [b0] at hu0_le; omega
    · intro x hx y hy heq; subst heq
      obtain ⟨up, hup, hup_rg, rfl⟩ := hPend_mem _ hy
      rcases List.mem_append.mp hx with hxP0 | hxdl
      · rcases List.mem_cons.mp hxP0 with h1 | hxo2
        · have hfv : up = v1 := congrArg Fin.val (hf1 h1); omega
        · obtain ⟨u0, hu0, _, _, h2⟩ := ho2_mem _ hxo2
          exact hdisj _ _ h2
      · rcases hdl_mem _ hxdl with ⟨u, hu, hu1, hu2, h1⟩ | ⟨u, hu, _, _, h2⟩
        · have hfv : up = u := congrArg Fin.val (hf1 h1); dsimp only [b0, b2q] at hb0_ge hu1 hu2; omega
        · exact hdisj _ _ h2
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (P0 ++ dl) Pend
    · apply isChain_append P0 dl hP0_ch hdl_ch
      intro _ hdl_ne; rw [hP0_last, (hdl_end hdl_ne).1]; exact (hb_adj ⟨0, by omega⟩).symm
    · exact hPend_ch
    · intro hne1 _
      rw [hPend_head]
      by_cases hdl0 : dl = []
      · have hq0 : q = 0 := by
          have := congrArg List.length hdl0; simp only [List.length_nil, hdl_len] at this; omega
        have hb2q_eq : b2q = b0 := by dsimp only [b0, b2q]; congr 1; exact Fin.ext (by simp [hq0])
        simp only [hdl0, List.append_nil, hP0_last]
        have hf1_eq : f1 ⟨b2q, hb2q_lt⟩ = f1 ⟨b0, hb_lt ⟨0, by omega⟩⟩ := by congr 1; exact Fin.ext hb2q_eq
        rw [hf1_eq]; exact (hb_adj ⟨0, by omega⟩).symm
      · rw [List.getLast_append_of_ne_nil _ hdl0, (hdl_end hdl0).2]
        exact (hb_adj ⟨2 * q, by omega⟩).symm
  have hvs_wrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne_vs : vs ≠ [] := by intro h; have hl := congrArg List.length h; rw [hvs_len] at hl; simp at hl; omega
    have hlast : vs[vs.length - 1]'(by omega) = Pend.getLast hPend_ne := by
      rw [← List.getLast_eq_getElem hne_vs]
      exact List.getLast_append_of_ne_nil _ hPend_ne
    have hfirst : vs[0]'(by omega) = f1 ⟨v1, hv1⟩ := by
      rw [← List.head_eq_getElem_zero hne_vs]
      simp [vs, P0]
    rw [hlast, hfirst]; exact hPend_last_adj
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hvs_nd hvs_ch hvs_wrap
  rw [hvs_len] at hcyc
  exact hno hcyc

/-- Lemma 1.1(2): Wrapping `O2`-detour (`Delta + 4 <= 2*r <= L2 - 3`). -/
private lemma detour_wrap_O2 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1_lo : 10 ≤ L1) (hL12 : L1 ≤ L2)
    (hDelta_ev : Even (L2 - L1))
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin L2} {r : ℕ} (hr_lo : L2 - L1 + 4 ≤ 2 * r) (hr_hi : 2 * r ≤ L2 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    {v1 : ℕ} (hv1 : v1 < L1) (hv1_adj : G.Adj (f1 ⟨v1, hv1⟩) (f2 (t1 + ⟨v1, by omega⟩))) :
    ((Finset.range L1).filter (fun v =>
      ∃ hv : v < L1, v1 + 2 * r + 1 - L2 ≤ v ∧ v < v1 ∧
        G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card ≤ 2 * r - (L2 - L1) - 4 := by
  by_contra hgt
  push Not at hgt
  rcases hDelta_ev with ⟨dh, hdh⟩
  let S := (Finset.range L1).filter (fun v =>
    ∃ hv : v < L1, v1 + 2 * r + 1 - L2 ≤ v ∧ v < v1 ∧
      G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))
  let q := r - 2 - dh
  have hS_ge : 2 * q + 1 ≤ S.card := by change 2 * r - (L2 - L1) - 4 < S.card at hgt; dsimp only [q]; omega
  let emb := S.orderEmbOfFin rfl
  let b : Fin (2 * q + 1) → ℕ := fun i => emb ⟨i.val, by omega⟩
  have hb_mono : StrictMono b := fun i j hij => emb.strictMono hij
  have hb_mem : ∀ i, b i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl ⟨i.val, by omega⟩
  have hb_lt : ∀ i, b i < L1 := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (hb_mem i)).1
  have hb_lo : ∀ i, v1 + 2 * r + 1 - L2 ≤ b i := fun i => (Finset.mem_filter.mp (hb_mem i)).2.2.1
  have hb_hi : ∀ i, b i < v1 := fun i => (Finset.mem_filter.mp (hb_mem i)).2.2.2.1
  have hb_adj : ∀ i, G.Adj (f1 ⟨b i, hb_lt i⟩) (f2 (t2 + ⟨b i, by have := hb_lt i; omega⟩)) :=
    fun i => (Finset.mem_filter.mp (hb_mem i)).2.2.2.2
  obtain ⟨dl, hdl_len, hdl_nd, hdl_ch, hdl_end, hdl_mem⟩ :=
    exists_detour_list hL12 hf1 hf2 hdisj hcyc1 hcyc2 t2 q b hb_mono hb_lt hb_adj
  let b0 := b ⟨0, by omega⟩
  let b2q := b ⟨2 * q, by omega⟩
  have hb0_lo : v1 + 2 * r + 1 - L2 ≤ b0 := hb_lo ⟨0, by omega⟩
  have hb0_le_b2q : b0 ≤ b2q := by
    by_cases hq0 : q = 0
    · simp [b0, b2q, hq0]
    · exact le_of_lt (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
  have hb2q_lt_v1 : b2q < v1 := hb_hi ⟨2 * q, by omega⟩
  let arcLen := L2 - (v1 - b0) - 2 * r
  have harc_pos : 1 ≤ arcLen := by omega
  have harc_lt : arcLen + 1 < L2 := by omega
  let o2arc : List V := (List.range (arcLen + 1)).map
    (fun s => f2 (t1 + ⟨v1, by omega⟩ + ⟨s % L2, Nat.mod_lt _ (by omega)⟩))
  let P0 : List V := f1 ⟨v1, hv1⟩ :: o2arc
  let Pend : List V := (List.range (v1 - b2q)).map
    (fun s => f1 ⟨(b2q + s) % L1, Nat.mod_lt _ (by omega)⟩)
  have ho2_ne : o2arc ≠ [] := by intro h; have := congrArg List.length h; simp [o2arc] at this
  have hPend_ne : Pend ≠ [] := by intro h; have := congrArg List.length h; simp [Pend] at this; omega
  have hP0_len : P0.length = arcLen + 2 := by simp [P0, o2arc]
  have hPend_len : Pend.length = v1 - b2q := by simp [Pend]
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · intro hmem
      simp only [o2arc, List.mem_map, List.mem_range] at hmem
      obtain ⟨_, _, heq⟩ := hmem; exact hdisj _ _ heq.symm
    · rw [List.nodup_iff_injective_getElem]; intro i j hij
      simp only [o2arc, List.getElem_map, List.getElem_range] at hij
      have hval := congrArg Fin.val (add_left_cancel (hf2 hij))
      have hi : i.val < arcLen + 1 := by have := i.isLt; simp only [o2arc, List.length_map, List.length_range] at this; exact this
      have hj : j.val < arcLen + 1 := by have := j.isLt; simp only [o2arc, List.length_map, List.length_range] at this; exact this
      simp only [Nat.mod_eq_of_lt (by omega : i.val < L2),
                 Nat.mod_eq_of_lt (by omega : j.val < L2)] at hval
      exact Fin.ext hval
  have hPend_nd : Pend.Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro i j hij
    simp only [Pend, List.getElem_map, List.getElem_range] at hij
    have hval := congrArg Fin.val (hf1 hij)
    have hi : i.val < v1 - b2q := by have := i.isLt; simp [Pend] at this; exact this
    have hj : j.val < v1 - b2q := by have := j.isLt; simp [Pend] at this; exact this
    simp only [Nat.mod_eq_of_lt (by omega : b2q + i.val < L1),
               Nat.mod_eq_of_lt (by omega : b2q + j.val < L1)] at hval
    exact Fin.ext (by omega)
  have hPend_mem : ∀ w ∈ Pend, ∃ (u : ℕ) (hu : u < L1), b2q ≤ u ∧ u < v1 ∧ w = f1 ⟨u, hu⟩ := by
    intro w hw; simp only [Pend, List.mem_map, List.mem_range] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    refine ⟨b2q + s, by omega, by omega, by omega, ?_⟩
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have ho2_ch : o2arc.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [o2arc, List.length_map, List.length_range] at hi
    simp only [o2arc, List.getElem_map, List.getElem_range]
    have hstep : t1 + ⟨v1, by omega⟩ + (⟨(i + 1) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) =
        (t1 + ⟨v1, by omega⟩ + ⟨i % L2, Nat.mod_lt _ (by omega)⟩) + 1 := by
      have h1 : (⟨(i + 1) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) =
          ⟨i % L2, Nat.mod_lt _ (by omega)⟩ + 1 := by
        apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
        simp only [Nat.mod_eq_of_lt (by omega : i < L2), Nat.mod_eq_of_lt (by omega : i + 1 < L2)]
        split_ifs <;> omega
      rw [h1, ← add_assoc]
    rw [hstep]; exact hcyc2 _
  have hP0_ch : P0.IsChain G.Adj := by
    change ([f1 ⟨v1, hv1⟩] ++ o2arc).IsChain G.Adj
    apply isChain_append [f1 ⟨v1, hv1⟩] o2arc (List.isChain_singleton _) ho2_ch
    intro _ _
    simp only [List.getLast_singleton]
    rw [List.head_eq_getElem_zero]; simp only [o2arc, List.getElem_map, List.getElem_range, Nat.zero_mod]
    have hz : (⟨0, Nat.mod_lt 0 (by omega)⟩ : Fin L2) = 0 := Fin.ext rfl
    rw [hz, add_zero]; exact hv1_adj
  have hPend_ch : Pend.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [Pend, List.length_map, List.length_range] at hi
    simp only [Pend, List.getElem_map, List.getElem_range]
    have hstep : (⟨(b2q + (i + 1)) % L1, Nat.mod_lt _ (by omega)⟩ : Fin L1) =
        ⟨(b2q + i) % L1, Nat.mod_lt _ (by omega)⟩ + 1 := by
      apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
      simp only [Nat.mod_eq_of_lt (by omega : b2q + i < L1),
                 Nat.mod_eq_of_lt (by omega : b2q + (i + 1) < L1)]
      split_ifs <;> omega
    rw [hstep]; exact hcyc1 _
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 (t2 + ⟨b0, by omega⟩) := by
    simp only [P0, List.getLast_cons ho2_ne]
    rw [List.getLast_eq_getElem]; simp only [o2arc, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    congr 1
    have harc_lt2 : arcLen + 1 - 1 < L2 := by omega
    apply Fin.ext
    rw [Fin.val_add, Fin.val_add, Fin.val_add, show t1.val = (t2.val + 2 * r) % L2 from by rw [ht_eq, Fin.val_add]]
    simp only [Nat.mod_add_mod, Nat.mod_eq_of_lt harc_lt2]
    have hsum : t2.val + 2 * r + v1 + (arcLen + 1 - 1) = L2 + (t2.val + b0) := by dsimp only [arcLen]; omega
    rw [hsum, Nat.add_mod_left]
  have hPend_head : Pend.head hPend_ne = f1 ⟨b2q, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [Pend, List.getElem_map, List.getElem_range, add_zero]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hPend_last_adj : G.Adj (Pend.getLast hPend_ne) (f1 ⟨v1, hv1⟩) := by
    rw [List.getLast_eq_getElem]; simp only [Pend, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    have hnext : (⟨v1, hv1⟩ : Fin L1) = ⟨(b2q + (v1 - b2q - 1)) % L1, Nat.mod_lt _ (by omega)⟩ + 1 := by
      apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
      simp only [Nat.mod_eq_of_lt (by omega : b2q + (v1 - b2q - 1) < L1)]
      split_ifs <;> omega
    rw [hnext]; exact hcyc1 _
  let vs := P0 ++ dl ++ Pend
  have hvs_len : vs.length = L1 - 2 := by
    simp only [vs, List.length_append, hP0_len, hdl_len, hPend_len]
    dsimp only [arcLen, b0, b2q, q] at hb0_lo hb0_le_b2q hb2q_lt_v1 harc_pos ⊢; omega
  have hvs_nd : vs.Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hP0_nd, hdl_nd, ?_⟩, hPend_nd, ?_⟩
    · intro x hx y hy heq; subst heq
      rcases List.mem_cons.mp hx with rfl | hxo2
      · rcases hdl_mem _ hy with ⟨u, hu, _, hu2, h1⟩ | ⟨u, hu, _, _, h2⟩
        · have hfv : v1 = u := congrArg Fin.val (hf1 h1); dsimp only [b2q] at hb2q_lt_v1 hu2; omega
        · exact hdisj _ _ h2
      · simp only [o2arc, List.mem_map, List.mem_range] at hxo2
        obtain ⟨s, hs, hxo2_eq⟩ := hxo2
        rcases hdl_mem _ hy with ⟨u, hu, _, _, h1⟩ | ⟨u, hu, hu1, hu2, h2⟩
        · exact (hdisj _ _ (h1.symm.trans hxo2_eq.symm)).elim
        · have hv1_lt2 : v1 < L2 := by omega
          have hs_lt2 : s < L2 := by omega
          have heq2 : t1 + ⟨v1, hv1_lt2⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩ = t2 + ⟨u, hu⟩ :=
            hf2 (hxo2_eq.trans h2)
          have h2r_lt2 : 2 * r < L2 := by omega
          have heq2' : t2 + (⟨2 * r, h2r_lt2⟩ + (⟨v1, hv1_lt2⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩)) = t2 + ⟨u, hu⟩ := by
            have h1 : t2 + (⟨2 * r, h2r_lt2⟩ + (⟨v1, hv1_lt2⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩)) =
                t1 + ⟨v1, hv1_lt2⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩ := by
              apply Fin.ext
              rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add,
                  show t1.val = (t2.val + 2 * r) % L2 from by rw [ht_eq, Fin.val_add]]
              simp only [Nat.mod_add_mod, Nat.add_mod_mod]
              congr 1; omega
            exact h1.trans heq2
          have hcanc := add_left_cancel heq2'
          have hval : (2 * r + (v1 + s % L2) % L2) % L2 = u := congrArg Fin.val hcanc
          simp only [Nat.mod_eq_of_lt hs_lt2, Nat.add_mod_mod] at hval
          have hsum_hi : 2 * r + (v1 + s) ≤ L2 + b0 := by dsimp only [arcLen] at hs; omega
          have hsum_lo : v1 + 2 * r ≤ 2 * r + (v1 + s) := by omega
          by_cases hwrap : 2 * r + (v1 + s) < L2
          · rw [Nat.mod_eq_of_lt hwrap] at hval; dsimp only [b0, b2q] at hu1 hu2 hb2q_lt_v1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
            dsimp only [b0, b2q] at hu1 hu2 hb2q_lt_v1; omega
    · intro x hx y hy heq; subst heq
      obtain ⟨up, hup, hup1, hup2, rfl⟩ := hPend_mem _ hy
      rcases List.mem_append.mp hx with hxP0 | hxdl
      · rcases List.mem_cons.mp hxP0 with h1 | hxo2
        · have hfv : up = v1 := congrArg Fin.val (hf1 h1); omega
        · simp only [o2arc, List.mem_map, List.mem_range] at hxo2
          obtain ⟨_, _, h2⟩ := hxo2; exact hdisj _ _ h2.symm
      · rcases hdl_mem _ hxdl with ⟨u, hu, _, hu2, h1⟩ | ⟨u, hu, _, _, h2⟩
        · have hfv : up = u := congrArg Fin.val (hf1 h1); dsimp only [b2q] at hup1 hu2; omega
        · exact hdisj _ _ h2
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (P0 ++ dl) Pend
    · apply isChain_append P0 dl hP0_ch hdl_ch
      intro _ hdl_ne; rw [hP0_last, (hdl_end hdl_ne).1]; exact (hb_adj ⟨0, by omega⟩).symm
    · exact hPend_ch
    · intro hne1 _
      rw [hPend_head]
      by_cases hdl0 : dl = []
      · have hq0 : q = 0 := by
          have := congrArg List.length hdl0; simp only [List.length_nil, hdl_len] at this; omega
        have hb2q_eq : b2q = b0 := by dsimp only [b0, b2q]; congr 1; exact Fin.ext (by simp [hq0])
        simp only [hdl0, List.append_nil, hP0_last]
        have hf1_eq : f1 ⟨b2q, by omega⟩ = f1 ⟨b0, hb_lt ⟨0, by omega⟩⟩ := by congr 1; exact Fin.ext hb2q_eq
        rw [hf1_eq]; exact (hb_adj ⟨0, by omega⟩).symm
      · rw [List.getLast_append_of_ne_nil _ hdl0, (hdl_end hdl0).2]
        exact (hb_adj ⟨2 * q, by omega⟩).symm
  have hvs_wrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne_vs : vs ≠ [] := by intro h; have hl := congrArg List.length h; rw [hvs_len] at hl; simp at hl; omega
    have hlast : vs[vs.length - 1]'(by omega) = Pend.getLast hPend_ne := by
      rw [← List.getLast_eq_getElem hne_vs]; exact List.getLast_append_of_ne_nil _ hPend_ne
    have hfirst : vs[0]'(by omega) = f1 ⟨v1, hv1⟩ := by
      rw [← List.head_eq_getElem_zero hne_vs]; simp [vs, P0]
    rw [hlast, hfirst]; exact hPend_last_adj
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hvs_nd hvs_ch hvs_wrap
  rw [hvs_len] at hcyc
  exact hno hcyc

/-- Simultaneous 1-Pivot exclusion (`x_j > 0 -> x_i <= 6*r - Delta - 7`) in the forward direction. -/
private lemma one_pivot_dir {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1_lo : 50 ≤ L1) (hL12 : L1 ≤ L2)
    (hDelta_ev : Even (L2 - L1)) (hDelta_hi : L2 - L1 ≤ 10)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin L2} {r : ℕ} (hr_lo : L2 - L1 + 4 ≤ 2 * r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    (h1ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card ≤
      6 * r - (L2 - L1) - 7 := by
  obtain ⟨v1, hv1_mem⟩ := h1ne
  have hv1 : v1 < L1 := Finset.mem_range.mp (Finset.mem_filter.mp hv1_mem).1
  have hv1_adj : G.Adj (f1 ⟨v1, hv1⟩) (f2 (t1 + ⟨v1, by omega⟩)) := (Finset.mem_filter.mp hv1_mem).2.2
  let D2 := (Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))
  let lo := v1 + 2 * r + 1 - L2
  let S_pre := Finset.range lo
  let S_wrap := (Finset.range L1).filter (fun v =>
    ∃ hv : v < L1, lo ≤ v ∧ v < v1 ∧ G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))
  let S_mid := Finset.Ico v1 (min L1 (v1 + 2 * r + 1))
  let S_post := (Finset.range L1).filter (fun v =>
    ∃ hv : v < L1, v1 + 2 * r + 1 ≤ v ∧ G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))
  have hsub : D2 ⊆ ((S_pre ∪ S_wrap) ∪ S_mid) ∪ S_post := by
    intro v hv
    have hvL1 : v < L1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    have hvadj := (Finset.mem_filter.mp hv).2.2
    by_cases h1 : v < lo
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr h1)))
    · by_cases h2 : v < v1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvL1, hvL1, by omega, h2, hvadj⟩)))
      · by_cases h3 : v < v1 + 2 * r + 1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvL1, hvL1, by omega, hvadj⟩)
  have hc_sub : D2.card ≤ S_pre.card + S_wrap.card + S_mid.card + S_post.card := by
    calc D2.card ≤ (((S_pre ∪ S_wrap) ∪ S_mid) ∪ S_post).card := Finset.card_le_card hsub
      _ ≤ ((S_pre ∪ S_wrap) ∪ S_mid).card + S_post.card := Finset.card_union_le _ _
      _ ≤ (S_pre ∪ S_wrap).card + S_mid.card + S_post.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ S_pre.card + S_wrap.card + S_mid.card + S_post.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have h_wrap := detour_wrap_O2 (by omega) hL12 hDelta_ev hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo (by omega) ht_eq hv1 hv1_adj
  have h_post := detour_nonwrap_O1 (by omega) hL12 hf1 hf2 hdisj hcyc1 hcyc2 hno (by omega) hr_hi ht_eq hv1 hv1_adj
  have h_pre : S_pre.card = lo := Finset.card_range lo
  have h_mid : S_mid.card = min L1 (v1 + 2 * r + 1) - v1 := Nat.card_Ico _ _
  change D2.card ≤ 6 * r - (L2 - L1) - 7
  change S_wrap.card ≤ 2 * r - (L2 - L1) - 4 at h_wrap
  change S_post.card ≤ 2 * r - 4 at h_post
  by_cases hbig : v1 + 2 * r < L2
  · have hlo0 : lo = 0 := by dsimp only [lo]; omega
    omega
  · have hpost0 : S_post.card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v hv => by
      have hvL1 := Finset.mem_range.mp hv; rintro ⟨_, hge, _⟩; omega))
    dsimp only [lo] at h_pre
    omega

/-- Cycle reversal flips `(t1 - t2)` to `(t2' - t1') = 2*r` and preserves diagonal sizes. -/
private lemma one_pivot_rev {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1_lo : 50 ≤ L1) (hL12 : L1 ≤ L2)
    (hDelta_ev : Even (L2 - L1)) (hDelta_hi : L2 - L1 ≤ 10)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin L2} {r : ℕ} (hr_lo : L2 - L1 + 4 ≤ 2 * r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    (h2ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).card ≤
      6 * r - (L2 - L1) - 7 := by
  let r1 : Fin L1 → V := fun i => f1 (⟨L1 - 1, by omega⟩ - i)
  let r2 : Fin L2 → V := fun j => f2 (⟨L2 - 1, by omega⟩ - j)
  have hr1_inj : Function.Injective r1 := fun a b h => sub_right_inj.mp (hf1 h)
  have hr2_inj : Function.Injective r2 := fun a b h => sub_right_inj.mp (hf2 h)
  have hr_disj : ∀ i j, r1 i ≠ r2 j := fun i j => hdisj _ _
  have hr1_cyc : ∀ i : Fin L1, G.Adj (r1 i) (r1 (i + 1)) := by
    intro i; simp only [r1]
    have : (⟨L1 - 1, by omega⟩ : Fin L1) - i = (⟨L1 - 1, by omega⟩ - (i + 1)) + 1 := by abel
    rw [this]; exact (hcyc1 _).symm
  have hr2_cyc : ∀ j : Fin L2, G.Adj (r2 j) (r2 (j + 1)) := by
    intro j; simp only [r2]
    have : (⟨L2 - 1, by omega⟩ : Fin L2) - j = (⟨L2 - 1, by omega⟩ - (j + 1)) + 1 := by abel
    rw [this]; exact (hcyc2 _).symm
  let deltaF : Fin L2 := ⟨L2 - L1, by omega⟩
  let t1' : Fin L2 := deltaF - t1
  let t2' : Fin L2 := deltaF - t2
  have ht'_eq : t2' = t1' + ⟨2 * r, by omega⟩ := by
    simp only [t1', t2', ht_eq]; abel
  have hrev_bij : ∀ (t : Fin L2),
      ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t + ⟨v, by omega⟩)))).card =
      ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (r1 ⟨v, hv⟩) (r2 ((deltaF - t) + ⟨v, by omega⟩)))).card := by
    intro t
    refine Finset.card_bij (fun v _ => L1 - 1 - v) ?_ ?_ ?_
    · intro v hv
      have hvL1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      have h1' : (⟨L1 - 1, by omega⟩ : Fin L1) - ⟨L1 - 1 - v, by omega⟩ = ⟨v, hvL1⟩ := by
        symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show (L1 - 1 - v) + v = L1 - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      have h2' : (⟨L2 - 1, by omega⟩ : Fin L2) - ((deltaF - t) + ⟨L1 - 1 - v, by omega⟩) = t + ⟨v, by omega⟩ := by
        have hsum1 : (L2 - L1) + (L1 - 1 - v) < L2 := by omega
        have hsum2 : ((L2 - L1) + (L1 - 1 - v)) + v < L2 := by omega
        have : (⟨L2 - 1, by omega⟩ : Fin L2) = deltaF + ⟨L1 - 1 - v, by omega⟩ + ⟨v, by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF]
          rw [Nat.mod_eq_of_lt hsum1, Nat.mod_eq_of_lt hsum2]; omega
        rw [this]; abel
      simp only [r1, r2, h1', h2']; exact hadj
    · intro a ha b hb hab
      have haL := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbL := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      omega
    · intro v' hv'
      have hv'L := Finset.mem_range.mp (Finset.mem_filter.mp hv').1
      have hadj := (Finset.mem_filter.mp hv').2.2
      refine ⟨L1 - 1 - v', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
      have h1' : (⟨L1 - 1, by omega⟩ : Fin L1) - ⟨v', hv'L⟩ = ⟨L1 - 1 - v', by omega⟩ := by
        symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show v' + (L1 - 1 - v') = L1 - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      have h2' : (⟨L2 - 1, by omega⟩ : Fin L2) - ((deltaF - t) + ⟨v', by omega⟩) = t + ⟨L1 - 1 - v', by omega⟩ := by
        have hsum1 : (L2 - L1) + v' < L2 := by omega
        have hsum2 : ((L2 - L1) + v') + (L1 - 1 - v') < L2 := by omega
        have : (⟨L2 - 1, by omega⟩ : Fin L2) = deltaF + ⟨v', by omega⟩ + ⟨L1 - 1 - v', by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF]
          rw [Nat.mod_eq_of_lt hsum1, Nat.mod_eq_of_lt hsum2]; omega
        rw [this]; abel
      simp only [r1, r2, h1', h2'] at hadj; exact hadj
  rw [hrev_bij t1]
  have h2ne' : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (r1 ⟨v, hv⟩) (r2 (t2' + ⟨v, by omega⟩)))).Nonempty := by
    rw [← Finset.card_pos, ← hrev_bij t2]; exact Finset.card_pos.mpr h2ne
  exact one_pivot_dir hL1_lo hL12 hDelta_ev hDelta_hi hr1_inj hr2_inj hr_disj hr1_cyc hr2_cyc hno hr_lo hr_hi ht'_eq h2ne'

/-- Discrete greedy peak extraction on `Fin L2`. -/
private lemma greedy_peak_sum_bound {L1 L2 : ℕ} [NeZero L2]
    (hL1_lo : 50 ≤ L1) (hL12 : L1 ≤ L2) (hDelta_ev : Even (L2 - L1)) (hDelta_hi : L2 - L1 ≤ 10)
    (x : Fin L2 → ℕ) (hx_le : ∀ i, x i ≤ L1)
    (hpivot : ∀ i j : Fin L2, ∀ r : ℕ,
      (L2 - L1) / 2 + 2 ≤ r → r ≤ (L2 - 1) / 2 →
      ((i - j).val = r ∨ (j - i).val = r) →
      6 * r - (L2 - L1) - 6 ≤ x i → x j = 0) :
    ∑ i : Fin L2, x i ≤ (4 * (L2 - L1) + 12) * L2 := by
  let Delta := L2 - L1
  let k0 := Delta / 2 + 1
  let T := 2 * Delta + 6
  let R : ℕ → ℕ := fun M => (M + Delta + 6) / 6
  have hceil_floor : ∀ A B : ℕ, (A + 1) / 2 + B / 2 ≤ max A B := by intro A B; omega
  have hgreedy : ∀ (m : ℕ) (S : Finset (Fin L2)), S.card ≤ m →
      ∃ (P : Finset (Fin L2)),
        (∀ p ∈ P, p ∈ S ∧ T ≤ x p) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
          max (R (x p)) (R (x q)) + 1 ≤ min (p - q).val (q - p).val) ∧
        (∀ v ∈ S, (∃ p ∈ P, min (p - v).val (v - p).val ≤ k0 ∧ x v ≤ x p) ∨
          (x v < T ∧ ∀ p ∈ P, R (x p) + 1 ≤ min (p - v).val (v - p).val ∨ x v = 0)) := by
    intro m
    induction m with
    | zero =>
      intro S hS
      have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h0; exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      intro S hS
      let heavy := S.filter (fun v => T ≤ x v)
      by_cases hne : heavy.Nonempty
      · obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image heavy x hne
        have hpS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
        have hpT : T ≤ x p := (Finset.mem_filter.mp hp_mem).2
        let Cl := S.filter (fun v => min (p - v).val (v - p).val ≤ k0)
        let S' := S \ Cl
        have hpCl : p ∈ Cl := Finset.mem_filter.mpr ⟨hpS, by simp⟩
        have hS'_lt : S'.card ≤ m := by
          have hsub : S' ⊆ S.erase p := fun v hv =>
            Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hv).2 (heq ▸ hpCl), (Finset.mem_sdiff.mp hv).1⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hpS] at this; omega
        obtain ⟨P', hP'_mem, hP'_sep, hP'_cov⟩ := ih S' hS'_lt
        have hR_le_half : ∀ M, M ≤ L1 → R M ≤ (L2 - 1) / 2 := fun M hM => by
          dsimp only [R, Delta]; omega
        have hp_sep_S' : ∀ v ∈ S', 0 < x v → R (x p) + 1 ≤ min (p - v).val (v - p).val := by
          intro v hvS' hxv_pos
          have hvNotCl : ¬ min (p - v).val (v - p).val ≤ k0 := fun h =>
            (Finset.mem_sdiff.mp hvS').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvS').1, h⟩)
          by_contra hlt
          push Not at hlt
          let r := min (p - v).val (v - p).val
          have hr_lo : k0 + 1 ≤ r := by omega
          have hr_hi : r ≤ (L2 - 1) / 2 := le_trans (by omega : r ≤ R (x p)) (hR_le_half (x p) (hx_le p))
          have hdir : (p - v).val = r ∨ (v - p).val = r := (min_choice _ _).imp Eq.symm Eq.symm
          have h6r : 6 * r - Delta - 6 ≤ x p := by dsimp only [R, Delta] at hlt ⊢; omega
          have hxz := hpivot p v r hr_lo hr_hi hdir h6r
          omega
        refine ⟨insert p P', ?_, ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact ⟨hpS, hpT⟩
          · exact ⟨(Finset.mem_sdiff.mp (hP'_mem q hq').1).1, (hP'_mem q hq').2⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with hap | ha' <;>
          rcases Finset.mem_insert.mp hb with hbp | hb'
          · exact absurd (hap.trans hbp.symm) hab
          · rw [hap]
            have hbS' := (hP'_mem b hb').1
            have hb_le : x b ≤ x p := hp_max b (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbS').1, (hP'_mem b hb').2⟩)
            have hR_mono : R (x b) ≤ R (x p) := by dsimp only [R]; omega
            have hsep := hp_sep_S' b hbS' (by have := (hP'_mem b hb').2; dsimp only [T] at this; omega)
            rw [max_eq_left hR_mono]; exact hsep
          · rw [hbp]
            have haS' := (hP'_mem a ha').1
            have ha_le : x a ≤ x p := hp_max a (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haS').1, (hP'_mem a ha').2⟩)
            have hR_mono : R (x a) ≤ R (x p) := by dsimp only [R]; omega
            have hsep := hp_sep_S' a haS' (by have := (hP'_mem a ha').2; dsimp only [T] at this; omega)
            rw [max_eq_right hR_mono, min_comm]; exact hsep
          · exact hP'_sep a ha' b hb' hab
        · intro v hvS
          by_cases hvCl : min (p - v).val (v - p).val ≤ k0
          · left
            have hxv_le : x v ≤ x p := by
              by_cases hvT : T ≤ x v
              · exact hp_max v (Finset.mem_filter.mpr ⟨hvS, hvT⟩)
              · omega
            exact ⟨p, Finset.mem_insert_self _ _, hvCl, hxv_le⟩
          · have hvS' : v ∈ S' := Finset.mem_sdiff.mpr ⟨hvS, fun h => hvCl (Finset.mem_filter.mp h).2⟩
            rcases hP'_cov v hvS' with ⟨q, hqP', hq_dist, hq_le⟩ | ⟨hxv_lt, hxv_far⟩
            · left; exact ⟨q, Finset.mem_insert_of_mem hqP', hq_dist, hq_le⟩
            · right; refine ⟨hxv_lt, fun q hq => ?_⟩
              rcases Finset.mem_insert.mp hq with rfl | hq'
              · by_cases h0 : x v = 0
                · exact Or.inr h0
                · exact Or.inl (hp_sep_S' v hvS' (by omega))
              · exact hxv_far q hq'
      · refine ⟨∅, by simp, by simp, ?_⟩
        intro v hvS; right
        have hlt : x v < T := by
          by_contra hge; push Not at hge
          exact hne ⟨v, Finset.mem_filter.mpr ⟨hvS, hge⟩⟩
        exact ⟨hlt, by simp⟩
  obtain ⟨P, hP_mem, hP_sep, hP_cov⟩ := hgreedy L2 Finset.univ (by simp)
  let I : Fin L2 → Finset (Fin L2) := fun p => Finset.univ.filter (fun v => min (p - v).val (v - p).val ≤ k0 ∧ x v ≤ x p)
  let J : Fin L2 → Finset (Fin L2) := fun p =>
    (Finset.range (R (x p) + 1)).image (fun s => p - ⟨R (x p) / 2, by dsimp only [R, Delta]; have := hx_le p; omega⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩)
  let U : Finset (Fin L2) := Finset.univ.filter (fun v => (∀ p ∈ P, v ∉ I p) ∧ 0 < x v)
  have hJ_card : ∀ p ∈ P, (J p).card = R (x p) + 1 := by
    intro p hp
    have hRlt : R (x p) + 1 ≤ L2 := by dsimp only [R, Delta]; have := hx_le p; omega
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have hv := congrArg Fin.val (add_left_cancel hab)
      simp only [Nat.mod_eq_of_lt (by omega : a < L2), Nat.mod_eq_of_lt (by omega : b < L2)] at hv
      exact hv
  have hJ_side : ∀ p ∈ P, ∀ z ∈ J p,
      (p - z).val ≤ R (x p) / 2 ∨ (z - p).val ≤ (R (x p) + 1) / 2 := by
    intro p hp z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    have hs' := Finset.mem_range.mp hs
    have hRlt : R (x p) < L2 := by dsimp only [R, Delta]; have := hx_le p; omega
    let f2 := R (x p) / 2
    have hsm : (⟨s % L2, Nat.mod_lt s (by omega)⟩ : Fin L2) = ⟨s, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hsm]
    by_cases hle : s ≤ f2
    · left
      have hsub : p - (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) = ⟨f2 - s, by omega⟩ := by
        have h1 : p - (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) = ⟨f2, by omega⟩ - ⟨s, by omega⟩ := by abel
        rw [h1]; symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show s + (f2 - s) = f2 by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]; simp only; omega
    · right
      have hsub : (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) - p = ⟨s - f2, by omega⟩ := by
        have h1 : (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) - p = ⟨s, by omega⟩ - ⟨f2, by omega⟩ := by abel
        rw [h1]; symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show f2 + (s - f2) = s by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]; simp only; omega
  have htri : ∀ a b c : Fin L2, (a - b).val ≤ (a - c).val + (c - b).val := by
    intro a b c; rw [show a - b = (a - c) + (c - b) by abel, Fin.val_add]; exact Nat.mod_le _ _
  have hJ_disj : (P : Set (Fin L2)).PairwiseDisjoint J := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzp hzq
    have hsep := hP_sep p hp q hq hpq
    rcases hJ_side p hp z hzp with hpL | hpR <;> rcases hJ_side q hq z hzq with hqL | hqR
    · by_cases hle : (p - z).val ≤ (q - z).val
      · have h1 : (q - p).val ≤ (q - z).val := by
          rw [show q - p = (q - z) - (p - z) by abel, Fin.val_sub]
          have := (p - z).isLt; have := (q - z).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ R (x q) / 2 := le_trans (min_le_right _ _) (le_trans h1 hqL)
        omega
      · have h1 : (p - q).val ≤ (p - z).val := by
          rw [show p - q = (p - z) - (q - z) by abel, Fin.val_sub]
          have := (p - z).isLt; have := (q - z).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ R (x p) / 2 := le_trans (min_le_left _ _) (le_trans h1 hpL)
        omega
    · have h1 := htri p q z; have h2 := hceil_floor (R (x q)) (R (x p))
      have : min (p - q).val (q - p).val ≤ max (R (x p)) (R (x q)) := by
        have := min_le_left (p - q).val (q - p).val; omega
      omega
    · have h1 := htri q p z; have h2 := hceil_floor (R (x p)) (R (x q))
      have : min (p - q).val (q - p).val ≤ max (R (x p)) (R (x q)) := by
        have := min_le_right (p - q).val (q - p).val; omega
      omega
    · by_cases hle : (z - p).val ≤ (z - q).val
      · have h1 : (p - q).val ≤ (z - q).val := by
          rw [show p - q = (z - q) - (z - p) by abel, Fin.val_sub]
          have := (z - p).isLt; have := (z - q).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ (R (x q) + 1) / 2 := le_trans (min_le_left _ _) (le_trans h1 hqR)
        omega
      · have h1 : (q - p).val ≤ (z - p).val := by
          rw [show q - p = (z - p) - (z - q) by abel, Fin.val_sub]
          have := (z - p).isLt; have := (z - q).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ (R (x p) + 1) / 2 := le_trans (min_le_right _ _) (le_trans h1 hpR)
        omega
  have hUJ_disj : Disjoint U (P.biUnion J) := by
    rw [Finset.disjoint_left]
    intro v hvU hvJ
    obtain ⟨p, hpP, hvJp⟩ := Finset.mem_biUnion.mp hvJ
    have hv_notI : ∀ q ∈ P, v ∉ I q := (Finset.mem_filter.mp hvU).2.1
    have hv_pos : 0 < x v := (Finset.mem_filter.mp hvU).2.2
    rcases hP_cov v (Finset.mem_univ v) with ⟨q, hqP, hq_dist, hq_le⟩ | ⟨_, hfar⟩
    · exact hv_notI q hqP (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hq_dist, hq_le⟩)
    · rcases hfar p hpP with hdist | h0
      · rcases hJ_side p hpP v hvJp with hL | hR
        · have : min (p - v).val (v - p).val ≤ R (x p) / 2 := le_trans (min_le_left _ _) hL; omega
        · have : min (p - v).val (v - p).val ≤ (R (x p) + 1) / 2 := le_trans (min_le_right _ _) hR; omega
      · omega
  have hpack : U.card + ∑ p ∈ P, (R (x p) + 1) ≤ L2 := by
    have h1 := Finset.card_le_univ (U ∪ P.biUnion J)
    rw [Finset.card_union_of_disjoint hUJ_disj, Finset.card_biUnion hJ_disj, Fintype.card_fin] at h1
    have h2 : ∑ p ∈ P, (J p).card = ∑ p ∈ P, (R (x p) + 1) := Finset.sum_congr rfl hJ_card
    omega
  -- Cluster weight bound via the k0 pairs {p - (k0 - j), p + (j + 1)} at distance k0 + 1!
  have hcl_bound : ∀ p ∈ P, ∑ v ∈ I p, x v ≤ (4 * Delta + 12) * (R (x p) + 1) := by
    intro p hpP
    have hpT : T ≤ x p := (hP_mem p hpP).2
    let M := x p
    let leftV : ℕ → Fin L2 := fun j => p - ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩
    let rightV : ℕ → Fin L2 := fun j => p + ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩
    have hI_sub : I p ⊆ insert p (((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)) := by
      intro v hv
      have hv_d := (Finset.mem_filter.mp hv).2.1
      by_cases hvp : v = p
      · exact hvp ▸ Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rcases le_total (p - v).val (v - p).val with hL | hR
        · rw [min_eq_left hL] at hv_d
          have hpos : 1 ≤ (p - v).val := by
            by_contra h0; exact hvp (sub_eq_zero.mp (Fin.ext (by change (p - v).val = 0; omega))).symm
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨k0 - (p - v).val, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [leftV]
          have h1 : (⟨(k0 - (k0 - (p - v).val)) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = p - v := by
            apply Fin.ext; change (k0 - (k0 - (p - v).val)) % L2 = (p - v).val
            rw [show k0 - (k0 - (p - v).val) = (p - v).val by omega, Nat.mod_eq_of_lt (p - v).isLt]
          rw [h1]; abel
        · rw [min_eq_right hR] at hv_d
          have hpos : 1 ≤ (v - p).val := by
            by_contra h0; exact hvp (sub_eq_zero.mp (Fin.ext (by change (v - p).val = 0; omega)))
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨(v - p).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [rightV]
          have h1 : (⟨((v - p).val - 1 + 1) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = v - p := by
            apply Fin.ext; change ((v - p).val - 1 + 1) % L2 = (v - p).val
            rw [show (v - p).val - 1 + 1 = (v - p).val by omega, Nat.mod_eq_of_lt (v - p).isLt]
          rw [h1]; abel
    let fcap : Fin L2 → ℕ := fun v => min (x v) M
    have hsum_I : ∑ v ∈ I p, x v ≤ M + ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j)) := by
      have h1 : ∑ v ∈ I p, x v = ∑ v ∈ I p, fcap v :=
        Finset.sum_congr rfl (fun v hv => by
          have hle : x v ≤ M := (Finset.mem_filter.mp hv).2.2
          simp [fcap, hle])
      rw [h1]
      have h2 := Finset.sum_le_sum_of_subset (f := fcap) hI_sub
      have h3 : ∑ v ∈ insert p (((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)), fcap v ≤
          fcap p + ∑ v ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV), fcap v := by
        by_cases hmem : p ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)
        · rw [Finset.insert_eq_of_mem hmem]; omega
        · rw [Finset.sum_insert hmem]
      have h4 : ∑ v ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV), fcap v ≤
          (∑ v ∈ (Finset.range k0).image leftV, fcap v) + (∑ v ∈ (Finset.range k0).image rightV, fcap v) :=
        sum_union_le_nat _ _ fcap
      have h5 : ∑ v ∈ (Finset.range k0).image leftV, fcap v ≤ ∑ j ∈ Finset.range k0, fcap (leftV j) :=
        Finset.sum_image_le_of_nonneg (f := fcap) (fun _ _ => Nat.zero_le _)
      have h6 : ∑ v ∈ (Finset.range k0).image rightV, fcap v ≤ ∑ j ∈ Finset.range k0, fcap (rightV j) :=
        Finset.sum_image_le_of_nonneg (f := fcap) (fun _ _ => Nat.zero_le _)
      rw [Finset.sum_add_distrib]
      have hfp : fcap p = M := by simp [fcap, M]
      omega
    have hpair_le : ∀ j ∈ Finset.range k0, fcap (leftV j) + fcap (rightV j) ≤ M + (2 * Delta + 5) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hdist : (rightV j - leftV j).val = k0 + 1 := by
        have hsub : rightV j - leftV j = ⟨k0 + 1, by dsimp only [k0, Delta]; omega⟩ := by
          simp only [rightV, leftV]
          have h1 : p + ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩ - (p - ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩) =
              ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩ + ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩ := by abel
          have hj1 : j + 1 < L2 := by dsimp only [k0, Delta] at hj' ⊢; omega
          have hj2 : k0 - j < L2 := by dsimp only [k0, Delta] at hj' ⊢; omega
          have hjk : k0 + 1 < L2 := by dsimp only [k0, Delta]; omega
          rw [h1]; apply Fin.ext; rw [Fin.val_add]; simp only
          rw [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2,
              show j + 1 + (k0 - j) = k0 + 1 by omega, Nat.mod_eq_of_lt hjk]
        rw [hsub]
      by_cases hL : T ≤ x (leftV j)
      · have hR0 : x (rightV j) = 0 :=
          hpivot (leftV j) (rightV j) (k0 + 1) (by dsimp only [k0, Delta]; omega) (by dsimp only [k0, Delta]; omega)
            (Or.inr hdist) (by rcases hDelta_ev with ⟨dh, hdh⟩; dsimp only [k0, Delta, T] at hL ⊢; omega)
        simp only [fcap, hR0, Nat.zero_min, add_zero]; omega
      · by_cases hR : T ≤ x (rightV j)
        · have hL0 : x (leftV j) = 0 :=
            hpivot (rightV j) (leftV j) (k0 + 1) (by dsimp only [k0, Delta]; omega) (by dsimp only [k0, Delta]; omega)
              (Or.inl hdist) (by rcases hDelta_ev with ⟨dh, hdh⟩; dsimp only [k0, Delta, T] at hR ⊢; omega)
          simp only [fcap, hL0, Nat.zero_min, zero_add]; omega
        · simp only [fcap]; dsimp only [T] at hL hR hpT; omega
    have hsum_pairs : ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j)) ≤ k0 * (M + (2 * Delta + 5)) := by
      calc ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j))
          ≤ ∑ _j ∈ Finset.range k0, (M + (2 * Delta + 5)) := Finset.sum_le_sum hpair_le
        _ = k0 * (M + (2 * Delta + 5)) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h6R : M + Delta + 7 ≤ 6 * (R M + 1) := by dsimp only [R]; omega
    rcases hDelta_ev with ⟨dh, hdh⟩
    have hk0_eq : k0 = dh + 1 := by dsimp only [k0, Delta]; omega
    have hD_eq : Delta = 2 * dh := by dsimp only [Delta]; omega
    have halg : 6 * (M + k0 * (M + (2 * Delta + 5))) ≤ 6 * ((4 * Delta + 12) * (R M + 1)) := by
      have hM_lo : 4 * dh + 6 ≤ M := by dsimp only [T, Delta] at hpT; omega
      nlinarith
    have hM_le : M + k0 * (M + (2 * Delta + 5)) ≤ (4 * Delta + 12) * (R M + 1) := by omega
    have hfin : ∑ v ∈ I p, x v ≤ (4 * Delta + 12) * (R M + 1) := by omega
    exact hfin
  -- Final sum over Fin L2: every nonzero v ∈ U ∪ P.biUnion I!
  have hU_le : ∑ v ∈ U, x v ≤ U.card * (4 * Delta + 12) := by
    calc ∑ v ∈ U, x v ≤ ∑ _v ∈ U, (4 * Delta + 12) := Finset.sum_le_sum (fun v hv => by
          have hv_notI := (Finset.mem_filter.mp hv).2.1
          rcases hP_cov v (Finset.mem_univ v) with ⟨q, hqP, hq_d, hq_le⟩ | ⟨hlt, _⟩
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hq_d, hq_le⟩) (hv_notI q hqP)
          · dsimp only [T] at hlt; omega)
      _ = U.card * (4 * Delta + 12) := by rw [Finset.sum_const, smul_eq_mul]
  have hcov_all : (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v) ⊆ U ∪ P.biUnion I := by
    intro v hv
    have hv_pos := (Finset.mem_filter.mp hv).2
    by_cases hI : ∃ p ∈ P, v ∈ I p
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr hI)
    · push Not at hI
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hI, hv_pos⟩)
  have htot : ∑ v : Fin L2, x v = ∑ v ∈ (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v), x v := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun v _ => ?_); split_ifs <;> omega
  have htot_le : ∑ v : Fin L2, x v ≤ (∑ v ∈ U, x v) + ∑ p ∈ P, ∑ v ∈ I p, x v := by
    rw [htot]
    calc ∑ v ∈ (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v), x v
        ≤ ∑ v ∈ U ∪ P.biUnion I, x v := Finset.sum_le_sum_of_subset hcov_all
      _ ≤ (∑ v ∈ U, x v) + ∑ v ∈ P.biUnion I, x v := sum_union_le_nat _ _ _
      _ ≤ (∑ v ∈ U, x v) + ∑ p ∈ P, ∑ v ∈ I p, x v := Nat.add_le_add_left (sum_biUnion_le_nat P I x) _
  have hP_sum : ∑ p ∈ P, ∑ v ∈ I p, x v ≤ (4 * Delta + 12) * ∑ p ∈ P, (R (x p) + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hcl_bound
  calc ∑ v : Fin L2, x v
      ≤ U.card * (4 * Delta + 12) + (4 * Delta + 12) * ∑ p ∈ P, (R (x p) + 1) := by omega
    _ = (4 * Delta + 12) * (U.card + ∑ p ∈ P, (R (x p) + 1)) := by ring
    _ ≤ (4 * Delta + 12) * L2 := Nat.mul_le_mul_left _ hpack

/-- Doubling bijection `j ↦ j + j` on `Fin L2` for odd `L2`. -/
private lemma doubling_bijective {L : ℕ} [NeZero L] (hodd : Odd L) :
    Function.Bijective (fun x : Fin L => x + x) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  rcases hodd with ⟨m, hL⟩
  intro a b hab
  have hv := congrArg Fin.val hab
  rw [Fin.val_add, Fin.val_add] at hv
  have ha := a.isLt; have hb := b.isLt
  have hcase : ∀ x : ℕ, x < L → (x + x) % L = if x + x < L then x + x else x + x - L := by
    intro x hx; split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hcase a.val ha, hcase b.val hb] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

/-- **Lemma 3b (Unified 1-Pivot Global Diagonal O-O Bound):**
For disjoint odd cycles `O1` (`L1 >= 50`) and `O2` (`L1 <= L2`, `L2 - L1 <= 10`) in a
`C_{L1 - 2}`-free graph `G`: `e(O1, O2) <= (4 * (L2 - L1) + 12) * L2`. -/
theorem global_diag_oo_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (hL1_lo : 50 ≤ L1) (hL12 : L1 ≤ L2) (hodd1 : Odd L1) (hodd2 : Odd L2)
    (hDelta_hi : L2 - L1 ≤ 10)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤
      (4 * (L2 - L1) + 12) * L2 := by
  have hDelta_ev : Even (L2 - L1) := by
    rcases hodd1 with ⟨m1, hm1⟩; rcases hodd2 with ⟨m2, hm2⟩
    exact ⟨m2 - m1, by omega⟩
  let D : Fin L2 → Finset ℕ := fun t =>
    (Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t + ⟨v, by omega⟩)))
  have hcard_eq : (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card =
      ∑ t : Fin L2, (D t).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2 - ⟨p.1.val, by have := p.1.isLt; omega⟩, p.1.val⟩) ?_ ?_ ?_
    · intro p hp
      have hadj := (Finset.mem_filter.mp hp).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p.1.isLt, p.1.isLt, ?_⟩⟩
      simpa using hadj
    · intro p1 _ p2 _ heq
      have h1 : p1.1.val = p2.1.val := congrArg Sigma.snd heq
      have hp1 : p1.1 = p2.1 := Fin.ext h1
      have h2 : p1.2 - ⟨p1.1.val, by have := p1.1.isLt; omega⟩ = p2.2 - ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        congrArg Sigma.fst heq
      have hidx_eq : (⟨p1.1.val, by have := p1.1.isLt; omega⟩ : Fin L2) = ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        Fin.ext h1
      rw [hidx_eq] at h2
      exact Prod.ext hp1 (sub_left_inj.mp h2)
    · intro s hs
      obtain ⟨_, hv⟩ := Finset.mem_sigma.mp hs
      have hvL1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      refine ⟨(⟨s.2, hvL1⟩, s.1 + ⟨s.2, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      ext
      · simp
      · rfl
  let x : Fin L2 → ℕ := fun i => (D (i + i)).card
  have hsum_bij : ∑ t : Fin L2, (D t).card = ∑ i : Fin L2, x i := by
    symm
    exact Fintype.sum_bijective (fun i : Fin L2 => i + i) (doubling_bijective hodd2) _ _ (fun _ => rfl)
  rw [hcard_eq, hsum_bij]
  refine greedy_peak_sum_bound hL1_lo hL12 hDelta_ev hDelta_hi x ?_ ?_
  · intro i
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  · intro i j r hr_lo hr_hi hdir hxi
    by_contra hxj
    have hxj_ne : (D (j + j)).Nonempty := Finset.card_pos.mp (by change 0 < x j; omega)
    have hxi_le : x i ≤ L1 := le_trans (Finset.card_filter_le _ _) (by simp)
    have hr_hi1 : 2 * r ≤ L1 - 3 := by omega
    have hr_lo2 : L2 - L1 + 4 ≤ 2 * r := by
      rcases hDelta_ev with ⟨dh, hdh⟩; omega
    have h2r_lt : 2 * r < L2 := by omega
    have hr_lt : r < L2 := by omega
    rcases hdir with hij | hji
    · have hij' : i = j + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hij)
      have ht_eq : i + i = (j + j) + ⟨2 * r, h2r_lt⟩ := by
        rw [hij']; apply Fin.ext
        rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_rev hL1_lo hL12 hDelta_ev hDelta_hi hf1 hf2 hdisj hcyc1 hcyc2 hno
        hr_lo2 hr_hi1 ht_eq hxj_ne
      change x i ≤ 6 * r - (L2 - L1) - 7 at hbd
      omega
    · have hji' : j = i + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hji)
      have ht_eq : j + j = (i + i) + ⟨2 * r, h2r_lt⟩ := by
        rw [hji']; apply Fin.ext
        rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_dir hL1_lo hL12 hDelta_ev hDelta_hi hf1 hf2 hdisj hcyc1 hcyc2 hno
        hr_lo2 hr_hi1 ht_eq hxj_ne
      change x i ≤ 6 * r - (L2 - L1) - 7 at hbd
      omega

end OddGlobalDiagOO


/-
# Shared Classical Extremal Cycle Backbone — Part 1: Ore, Dirac, Ore-HC, Bondy

Self-contained, lint.py-compliant Lean 4.33.1 formalization of:
1. Cycle and path bridges (`cycleGraph_of_fin_adj`, `exists_fin_adj_of_cycleGraph`,
   `hasPath_of_fin_adj`, `exists_fin_of_hasPath`)
2. Ore theorem (1960): `d(u) + d(v) >= n` for non-adjacent `u != v` implies `cycleGraph n <= G`
3. Dirac theorem (1952): `2 * d(v) >= n` implies `cycleGraph n <= G`
4. Ore Hamilton-connected theorem (1963): `d(u) + d(v) >= n + 1` for non-adjacent `u != v`
   implies every `u != v` has a Hamiltonian path
5. Bondy pancyclicity theorem (1971): Hamiltonian `G` on `n >= 3` vertices with `4 * e(G) > n^2`
   contains `cycleGraph L` for all `3 <= L <= n`
-/

namespace GraphLib

open SimpleGraph Finset

/- ### Section 1: Fin Arithmetic, Cycle and Path Bridges -/

theorem fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

theorem fin_mk_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a : ℕ} (ha : a + 1 < n) :
    (⟨a, by omega⟩ : Fin n) + 1 = ⟨a + 1, ha⟩ := by
  apply Fin.ext
  rw [fin_val_add_one hn]
  simp [ha]

/-- A simple path of length `L` between `u` and `v` in `G`. -/
def HasPath {V : Type*} (G : SimpleGraph V) (u v : V) (L : ℕ) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ p.length = L

/-- An injective map `f : Fin L -> V` with cyclic adjacency gives `cycleGraph L ⊑ G` for `L >= 3`. -/
theorem cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext
        rw [hxy]
        simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]
    exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

/-- Conversely, `cycleGraph L ⊑ G` for `L >= 3` yields an injective cyclic map `Fin L -> V`. -/
theorem exists_fin_adj_of_cycleGraph {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (hc : cycleGraph L ⊑ G) :
    ∃ f : Fin L → V, Function.Injective f ∧ ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨c⟩ := hc
  refine ⟨c.toHom, c.injective, ?_⟩
  intro i
  apply c.toHom.map_rel
  rw [SimpleGraph.cycleGraph_adj']
  right
  have hsub : i + 1 - i = (1 : Fin L) := add_sub_cancel_left i 1
  rw [hsub]
  simp [Nat.mod_eq_of_lt (by omega : 1 < L)]

/-- A walk built from a function `f : Fin (L + 1) -> V` with consecutive adjacency. -/
def walkOfFin {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V),
      (∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) →
      G.Walk (f 0) (f (Fin.last L))
  | 0, _, _ => Walk.nil
  | _ + 1, f, hadj =>
      Walk.cons (hadj 0)
        (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))

theorem walkOfFin_length {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFin f hadj).length = L
  | 0, _, _ => rfl
  | L + 1, f, hadj => by
      change (Walk.cons (hadj 0) (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))).length = L + 1
      rw [Walk.length_cons, walkOfFin_length]

theorem walkOfFin_support {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFin f hadj).support = List.ofFn f
  | 0, f, _ => by
      simp [walkOfFin, List.ofFn_succ]
  | _ + 1, f, hadj => by
      change (Walk.cons (hadj 0) (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))).support =
        List.ofFn f
      rw [Walk.support_cons, walkOfFin_support, Fin.castSucc_zero]; symm; exact List.ofFn_succ

theorem hasPath_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) :
    HasPath G (f 0) (f (Fin.last L)) L := by
  refine ⟨walkOfFin f hadj, ?_, walkOfFin_length f hadj⟩
  rw [Walk.isPath_def, walkOfFin_support]
  exact List.nodup_ofFn.mpr hinj

/-- Extract a `Fin (L + 1) -> V` representation from `HasPath G u v L`. -/
theorem exists_fin_of_hasPath {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (hp : HasPath G u v L) :
    ∃ f : Fin (L + 1) → V, Function.Injective f ∧ f 0 = u ∧ f (Fin.last L) = v ∧
      ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ) := by
  obtain ⟨p, hpath, hlen⟩ := hp
  let f : Fin (L + 1) → V := fun i => p.getVert i.val
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hsup_len : p.support.length = L + 1 := by rw [Walk.length_support, hlen]
    have hnd := hpath.support_nodup
    have hget : p.support[i.val]'(by omega) = p.support[j.val]'(by omega) := by
      rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
      exact hij
    have h1 := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i.val, by omega⟩)
      (a₂ := ⟨j.val, by omega⟩) hget
    exact Fin.ext (Fin.mk.inj h1)
  · simp [f]
  · simp [f, Fin.last, ← hlen]
  · intro i
    have hi_lt := i.isLt
    exact p.adj_getVert_succ (by simp [Fin.castSucc]; omega)

/-- Helper: adding a single edge `u ~ v` to `G`. -/
def addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

theorem le_addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v :=
  le_sup_left

theorem adj_addEdge {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y := by
  simp only [addEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]

theorem card_edgeFinset_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hnuv : ¬ G.Adj u v) :
    letI : DecidableRel (addEdge G u v).Adj := Classical.decRel _
    (addEdge G u v).edgeFinset.card = G.edgeFinset.card + 1 := by
  classical
  have hsub : (addEdge G u v).edgeFinset = insert s(u, v) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, adj_addEdge, Sym2.eq_iff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · right
          refine ⟨h, ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        · exact Or.inl h
  rw [hsub, Finset.card_insert_of_notMem]
  simpa [mem_edgeFinset, mem_edgeSet] using hnuv

theorem degree_le_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    letI : DecidableRel (addEdge G u v).Adj := Classical.decRel _
    G.degree x ≤ (addEdge G u v).degree x := by
  classical
  exact SimpleGraph.degree_le_of_le (le_addEdge G u v)

/- ### Section 2: Reversal Helpers -/

/-- Reverse a suffix `[k, n-1]` of `Fin n`: fixes `j < k` and maps `j >= k` to `n - 1 + k - j`. -/
def revSuffix (n k : ℕ) (_hk : k ≤ n) (j : Fin n) : Fin n :=
  if _h : j.val < k then j
  else ⟨n - 1 + k - j.val, by omega⟩

theorem revSuffix_involutive (n k : ℕ) (hk : k ≤ n) (j : Fin n) :
    revSuffix n k hk (revSuffix n k hk j) = j := by
  have hj := j.isLt
  unfold revSuffix
  by_cases h1 : j.val < k
  · rw [dif_pos h1, dif_pos h1]
  · rw [dif_neg h1]
    have h2 : ¬ (n - 1 + k - j.val < k) := by omega
    rw [dif_neg h2]
    apply Fin.ext; dsimp; omega

theorem revSuffix_injective (n k : ℕ) (hk : k ≤ n) :
    Function.Injective (revSuffix n k hk) :=
  Function.Involutive.injective (revSuffix_involutive n k hk)

/-- Reverse an interior segment `[a, b]` of `Fin n` (`a <= b < n`). -/
def revSeg (n a b : ℕ) (_hab : a ≤ b) (hb : b < n) (j : Fin n) : Fin n :=
  if _h : a ≤ j.val ∧ j.val ≤ b then ⟨a + b - j.val, by omega⟩
  else j

theorem revSeg_involutive (n a b : ℕ) (hab : a ≤ b) (hb : b < n) (j : Fin n) :
    revSeg n a b hab hb (revSeg n a b hab hb j) = j := by
  unfold revSeg
  by_cases h1 : a ≤ j.val ∧ j.val ≤ b
  · rw [dif_pos h1]
    have h2 : a ≤ a + b - j.val ∧ a + b - j.val ≤ b := by omega
    rw [dif_pos h2]
    apply Fin.ext; dsimp; omega
  · rw [dif_neg h1, dif_neg h1]

theorem revSeg_injective (n a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    Function.Injective (revSeg n a b hab hb) :=
  Function.Involutive.injective (revSeg_involutive n a b hab hb)

/- ### Section 3: Ore Theorem (1960) and Dirac Theorem (1952) -/

/-- Core Ore closure step: if `G` has a Hamiltonian path from `g 0` to `g (n-1)` with
`d(g 0) + d(g (n-1)) >= n`, then `cycleGraph n ⊑ G`. -/
theorem cycleGraph_of_hamPath_ore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} [NeZero n] (hcard : Fintype.card V = n) (hn : 3 ≤ n)
    (g : Fin n → V) (hginj : Function.Injective g)
    (hpath : ∀ i : Fin (n - 1), G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩))
    (hore : n ≤ G.degree (g ⟨0, by omega⟩) + G.degree (g ⟨n - 1, by omega⟩)) :
    cycleGraph n ⊑ G := by
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hcard]⟩
  let e : Fin n ≃ V := Equiv.ofBijective g hbij
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj (g ⟨0, by omega⟩) (g ⟨i.val + 1, by omega⟩))
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj (g ⟨n - 1, by omega⟩) (g ⟨i.val, by omega⟩))
  have hAcard : A.card = G.degree (g ⟨0, by omega⟩) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun i _ => g ⟨i.val + 1, by omega⟩)
    · intro i hi
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h
      have h1 := Fin.mk.inj (hginj h)
      exact Fin.ext (by omega)
    · intro x hx
      have hadj : G.Adj (g ⟨0, by omega⟩) x := (SimpleGraph.mem_neighborFinset G _ _).mp hx
      let j := e.symm x
      have hj_lt := j.isLt
      have hj : g j = x := e.apply_symm_apply x
      have hj0 : 0 < j.val := by
        by_contra h0
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (by (try dsimp); omega)
        rw [← hj, hj_eq] at hadj
        exact G.ne_of_adj hadj rfl
      refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
        rw [hjeq, hj]; exact hadj
      · have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
        rw [hjeq, hj]
  have hBcard : B.card = G.degree (g ⟨n - 1, by omega⟩) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun i _ => g ⟨i.val, by omega⟩)
    · intro i hi
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h
      exact Fin.ext (Fin.mk.inj (hginj h))
    · intro x hx
      have hadj : G.Adj (g ⟨n - 1, by omega⟩) x := (SimpleGraph.mem_neighborFinset G _ _).mp hx
      let j := e.symm x
      have hj_lt := j.isLt
      have hj : g j = x := e.apply_symm_apply x
      have hjn : j.val < n - 1 := by
        by_contra hge
        have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by (try dsimp); omega)
        rw [← hj, hj_eq] at hadj
        exact G.ne_of_adj hadj rfl
      refine ⟨⟨j.val, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hjeq : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
        rw [hjeq, hj]; exact hadj
      · have hjeq : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
        rw [hjeq, hj]
  have hinter : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hsum : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    have hle : (A ∪ B).card ≤ n - 1 := by
      calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_univ _
        _ = n - 1 := by simp
    omega
  obtain ⟨k, hk⟩ := hinter
  rw [Finset.mem_inter] at hk
  have hk_lt := k.isLt
  have hkA : G.Adj (g ⟨0, by omega⟩) (g ⟨k.val + 1, by omega⟩) := (Finset.mem_filter.mp hk.1).2
  have hkB : G.Adj (g ⟨n - 1, by omega⟩) (g ⟨k.val, by omega⟩) := (Finset.mem_filter.mp hk.2).2
  have hk1 : k.val + 1 ≤ n := by omega
  let f : Fin n → V := fun j => g (revSuffix n (k.val + 1) hk1 j)
  apply cycleGraph_of_fin_adj hn f (hginj.comp (revSuffix_injective n (k.val + 1) hk1))
  intro j
  have hj_lt := j.isLt
  have hmod := fin_val_add_one (by omega : 2 ≤ n) j
  dsimp only [f]
  by_cases hj1 : j.val < k.val
  · have h1 : revSuffix n (k.val + 1) hk1 j = ⟨j.val, by omega⟩ := by
      unfold revSuffix; rw [dif_pos (by omega)]
    have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨j.val + 1, by omega⟩ := by
      unfold revSuffix
      have hj1v : (j + 1).val = j.val + 1 := by rw [hmod, if_pos (by omega)]
      rw [dif_pos (by omega)]
      exact Fin.ext hj1v
    rw [h1, h2]
    exact hpath ⟨j.val, by omega⟩
  · by_cases hj2 : j.val = k.val
    · have h1 : revSuffix n (k.val + 1) hk1 j = ⟨k.val, by omega⟩ := by
        unfold revSuffix; rw [dif_pos (by omega)]; exact Fin.ext hj2
      have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨n - 1, by omega⟩ := by
        unfold revSuffix
        have hj1v : (j + 1).val = k.val + 1 := by rw [hmod, if_pos (by omega)]; omega
        rw [dif_neg (by omega)]
        apply Fin.ext; dsimp; omega
      rw [h1, h2]
      exact hkB.symm
    · by_cases hj3 : j.val + 1 < n
      · have h1 : revSuffix n (k.val + 1) hk1 j = ⟨n - 1 + (k.val + 1) - j.val, by omega⟩ := by
          unfold revSuffix; rw [dif_neg (by omega)]
        have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨n - 1 + (k.val + 1) - (j.val + 1), by omega⟩ := by
          unfold revSuffix
          have hj1v : (j + 1).val = j.val + 1 := by rw [hmod, if_pos hj3]
          rw [dif_neg (by omega)]
          apply Fin.ext; dsimp; omega
        rw [h1, h2]
        have hidx : n - 1 + (k.val + 1) - (j.val + 1) < n - 1 := by omega
        have heq1 : (⟨n - 1 + (k.val + 1) - j.val, by omega⟩ : Fin n) =
            ⟨(n - 1 + (k.val + 1) - (j.val + 1)) + 1, by omega⟩ := Fin.ext (by (try dsimp); omega)
        rw [heq1]
        exact (hpath ⟨n - 1 + (k.val + 1) - (j.val + 1), hidx⟩).symm
      · have hjn : j.val = n - 1 := by omega
        have h1 : revSuffix n (k.val + 1) hk1 j = ⟨k.val + 1, by omega⟩ := by
          unfold revSuffix; rw [dif_neg (by omega)]
          apply Fin.ext; dsimp; omega
        have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨0, by omega⟩ := by
          unfold revSuffix
          have hj1v : (j + 1).val = 0 := by rw [hmod, if_neg hj3]
          rw [dif_pos (by omega)]
          exact Fin.ext hj1v
        rw [h1, h2]
        exact hkA.symm

/-- Ore theorem (1960): if `n >= 3` and every non-adjacent pair has degree sum `>= n`,
then `G` contains a Hamiltonian cycle `cycleGraph n ⊑ G`. -/
theorem ore_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    cycleGraph (Fintype.card V) ⊑ G := by
  classical
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n := ⟨Fintype.card V, rfl⟩
  rw [hcard] at hn hore ⊢
  have : NeZero n := ⟨by omega⟩
  suffices h : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (⊤ : SimpleGraph V).edgeFinset.card - H.edgeFinset.card ≤ m →
      (∀ u v : V, u ≠ v → ¬ H.Adj u v → n ≤ H.degree u + H.degree v) →
      cycleGraph n ⊑ H by
    exact h ((⊤ : SimpleGraph V).edgeFinset.card - G.edgeFinset.card) G le_rfl hore
  intro m
  induction m with
  | zero =>
    intro H _ hmiss _
    have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he ⊢
        exact H.ne_of_adj he
    have heq : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have htop : H = ⊤ := by
      ext u v
      have := Finset.ext_iff.mp heq s(u, v)
      simpa [mem_edgeFinset, mem_edgeSet] using this
    rw [htop]
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    apply cycleGraph_of_fin_adj hn e e.injective
    intro i
    have hi := i.isLt
    simp only [top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    intro h1
    have hval := congrArg Fin.val h1
    rw [fin_val_add_one (by omega : 2 ≤ n)] at hval
    split_ifs at hval <;> omega
  | succ m ih =>
    intro H _ hmiss hHore
    by_cases hall : ∀ u v : V, u ≠ v → H.Adj u v
    · have hedg : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeFinset, mem_edgeSet, top_adj]
          exact ⟨fun h => H.ne_of_adj h, hall x y⟩
      exact ih H (by rw [hedg]; omega) hHore
    · push Not at hall
      obtain ⟨u, v, hne, hnuv⟩ := hall
      let H' := addEdge H u v
      have hcard' : H'.edgeFinset.card = H.edgeFinset.card + 1 :=
        card_edgeFinset_addEdge H hne hnuv
      have hle_top : H'.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card := by
        apply Finset.card_le_card
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeFinset, mem_edgeSet] at he ⊢
          exact H'.ne_of_adj he
      have hmiss' : (⊤ : SimpleGraph V).edgeFinset.card - H'.edgeFinset.card ≤ m := by omega
      have hHore' : ∀ x y : V, x ≠ y → ¬ H'.Adj x y → n ≤ H'.degree x + H'.degree y := by
        intro x y hxy hnxy
        have hnxyH : ¬ H.Adj x y := fun h => hnxy ((le_addEdge H u v) h)
        have h1 : H.degree x ≤ H'.degree x := degree_le_addEdge H u v x
        have h2 : H.degree y ≤ H'.degree y := degree_le_addEdge H u v y
        have := hHore x y hxy hnxyH
        omega
      have hc' : cycleGraph n ⊑ H' := ih H' hmiss' hHore'
      obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph hn hc'
      by_cases huses : ∀ i : Fin n, H.Adj (f i) (f (i + 1))
      · exact cycleGraph_of_fin_adj hn f hfinj huses
      · push Not at huses
        obtain ⟨i₀, hi₀⟩ := huses
        have hfi₀ := hfadj i₀
        rw [adj_addEdge] at hfi₀
        rcases hfi₀ with hH | ⟨huv, _⟩
        · exact absurd hH hi₀
        let g : Fin n → V := fun j => f (j + (i₀ + 1))
        have hginj : Function.Injective g := fun a b hab => add_right_cancel (hfinj hab)
        have hpath : ∀ j : Fin (n - 1),
            H.Adj (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩) := by
          intro j
          have hj_lt := j.isLt
          have hstep : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ + 1 :=
            (fin_mk_add_one (by omega : 2 ≤ n) (by omega)).symm
          have hne_i0 : (⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) ≠ i₀ := by
            intro heq
            have h1 : (⟨j.val, by omega⟩ : Fin n) + 1 = 0 := by
              have : (⟨j.val, by omega⟩ : Fin n) + 1 + i₀ = 0 + i₀ := by
                calc (⟨j.val, by omega⟩ : Fin n) + 1 + i₀
                    = (⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) := by abel
                  _ = i₀ := heq
                  _ = 0 + i₀ := by abel
              exact add_right_cancel this
            rw [← hstep] at h1
            have := congrArg Fin.val h1
            simp at this
          have hfi := hfadj ((⟨j.val, by omega⟩ : Fin n) + (i₀ + 1))
          have hshift : (⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) + 1 =
              (⟨j.val + 1, by omega⟩ : Fin n) + (i₀ + 1) := by
            rw [hstep]; abel
          rw [hshift] at hfi
          rw [adj_addEdge] at hfi
          rcases hfi with hH | ⟨huv2, _⟩
          · exact hH
          · exfalso
            have hne_swap : ¬ ((⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) = i₀ + 1 ∧
                (⟨j.val + 1, by omega⟩ : Fin n) + (i₀ + 1) = i₀) := by
              rintro ⟨h1, h2⟩
              have hj0 : (⟨j.val, by omega⟩ : Fin n) = 0 :=
                add_right_cancel (h1.trans (zero_add (i₀ + 1)).symm)
              have hjv : j.val = 0 := congrArg Fin.val hj0
              have h3 : (⟨j.val + 1, by omega⟩ : Fin n) + 1 = 0 := by
                have : (⟨j.val + 1, by omega⟩ : Fin n) + 1 + i₀ = 0 + i₀ := by
                  calc (⟨j.val + 1, by omega⟩ : Fin n) + 1 + i₀
                      = (⟨j.val + 1, by omega⟩ : Fin n) + (i₀ + 1) := by abel
                    _ = i₀ := h2
                    _ = 0 + i₀ := by abel
                exact add_right_cancel this
              have hval := congrArg Fin.val h3
              rw [fin_val_add_one (by omega : 2 ≤ n)] at hval
              dsimp at hval; rw [if_pos (by omega)] at hval; omega
            rcases huv with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases huv2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
            · exact hne_i0 (hfinj (hu2.trans hu1.symm))
            · exact hne_swap ⟨hfinj (hu2.trans hv1.symm), hfinj (hv2.trans hu1.symm)⟩
            · exact hne_swap ⟨hfinj (hu2.trans hv1.symm), hfinj (hv2.trans hu1.symm)⟩
            · exact hne_i0 (hfinj (hu2.trans hu1.symm))
        have hg0 : g ⟨0, by omega⟩ = f (i₀ + 1) := by simp [g]
        have hgn : g ⟨n - 1, by omega⟩ = f i₀ := by
          dsimp only [g]
          congr 1
          have h1 : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
            apply Fin.ext
            rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_neg (by omega)]
          calc (⟨n - 1, by omega⟩ : Fin n) + (i₀ + 1)
              = ((⟨n - 1, by omega⟩ : Fin n) + 1) + i₀ := by abel
            _ = 0 + i₀ := by rw [h1]
            _ = i₀ := zero_add i₀
        have hore_uv : n ≤ H.degree (g ⟨0, by omega⟩) + H.degree (g ⟨n - 1, by omega⟩) := by
          rw [hg0, hgn]
          rcases huv with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
          · rw [hu1, hv1, add_comm]; exact hHore u v hne hnuv
          · rw [hu1, hv1]; exact hHore u v hne hnuv
        exact cycleGraph_of_hamPath_ore hcard hn g hginj hpath hore_uv

/-- Dirac theorem (1952): if `n >= 3` and every vertex has degree `>= n / 2` (`n <= 2 * deg`),
then `G` contains a Hamiltonian cycle `cycleGraph n ⊑ G`. -/
theorem dirac_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    cycleGraph (Fintype.card V) ⊑ G := by
  apply ore_hamiltonian G hn
  intro u v _ _
  have hu := hdirac u
  have hv := hdirac v
  omega

/- ### Section 4: Ore Hamilton-Connected Theorem (1963) -/

/-- Core Bondy-Chvatal `n+1`-closure step for Hamilton-connectivity. -/
theorem hamPath_of_addEdge_ore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 3 ≤ n)
    {a b : V} (hore : n + 1 ≤ G.degree a + G.degree b)
    (g : Fin n → V) (hginj : Function.Injective g)
    (k : Fin (n - 1))
    (hga : g ⟨k.val, by omega⟩ = a) (hgb : g ⟨k.val + 1, by omega⟩ = b)
    (hpath : ∀ i : Fin (n - 1), i ≠ k →
      G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)) :
    HasPath G (g ⟨0, by omega⟩) (g ⟨n - 1, by omega⟩) (n - 1) := by
  have hk_lt := k.isLt
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hcard]⟩
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj a (g ⟨i.val, by omega⟩))
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj b (g ⟨i.val + 1, by omega⟩))
  have hknotA : k ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hga]
    exact fun h => G.ne_of_adj h rfl
  have hknotB : k ∉ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hgb]
    exact fun h => G.ne_of_adj h rfl
  have hAcard : G.degree a ≤ A.card + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G.neighborFinset a).erase (g ⟨n - 1, by omega⟩) ⊆
        A.image (fun i => g ⟨i.val, by omega⟩) := by
      intro x hx
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
      obtain ⟨j, rfl⟩ := hbij.2 x
      have hj_lt := j.isLt
      have hjn : j.val < n - 1 := by
        by_contra hge
        apply hx.1
        congr 1; exact Fin.ext (by (try dsimp); omega)
      refine Finset.mem_image.mpr ⟨⟨j.val, hjn⟩, ?_, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx.2
    have h1 := Finset.card_le_card hsub
    have h2 : (A.image (fun i : Fin (n - 1) => g ⟨i.val, by omega⟩)).card ≤ A.card :=
      Finset.card_image_le
    have h3 : (G.neighborFinset a).card - 1 ≤ ((G.neighborFinset a).erase (g ⟨n - 1, by omega⟩)).card :=
      Finset.pred_card_le_card_erase
    omega
  have hBcard : G.degree b ≤ B.card + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G.neighborFinset b).erase (g ⟨0, by omega⟩) ⊆
        B.image (fun i => g ⟨i.val + 1, by omega⟩) := by
      intro x hx
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
      obtain ⟨j, rfl⟩ := hbij.2 x
      have hj_lt := j.isLt
      have hj0 : 0 < j.val := by
        by_contra h0
        apply hx.1
        congr 1; exact Fin.ext (by (try dsimp); omega)
      refine Finset.mem_image.mpr ⟨⟨j.val - 1, by omega⟩, ?_, by congr 1; exact Fin.ext (by (try dsimp); omega)⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
      rw [heq]; exact hx.2
    have h1 := Finset.card_le_card hsub
    have h2 : (B.image (fun i : Fin (n - 1) => g ⟨i.val + 1, by omega⟩)).card ≤ B.card :=
      Finset.card_image_le
    have h3 : (G.neighborFinset b).card - 1 ≤ ((G.neighborFinset b).erase (g ⟨0, by omega⟩)).card :=
      Finset.pred_card_le_card_erase
    omega
  have hinter : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hsum : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    have hsub : A ∪ B ⊆ Finset.univ.erase k := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ x⟩
      rintro rfl
      rcases Finset.mem_union.mp hx with h | h
      · exact hknotA h
      · exact hknotB h
    have hle : (A ∪ B).card ≤ n - 2 := by
      calc (A ∪ B).card ≤ (Finset.univ.erase k).card := Finset.card_le_card hsub
        _ = n - 2 := by simp; omega
    omega
  obtain ⟨m, hm⟩ := hinter
  rw [Finset.mem_inter] at hm
  have hm_lt := m.isLt
  have hmA : G.Adj a (g ⟨m.val, by omega⟩) := (Finset.mem_filter.mp hm.1).2
  have hmB : G.Adj b (g ⟨m.val + 1, by omega⟩) := (Finset.mem_filter.mp hm.2).2
  have hmk : m ≠ k := fun h => hknotA (h ▸ hm.1)
  have hmk_val : m.val ≠ k.val := fun h => hmk (Fin.ext h)
  by_cases hlt : m.val < k.val
  · have hab : m.val + 1 ≤ k.val := by omega
    have hb : k.val < n := by omega
    let perm := revSeg n (m.val + 1) k.val hab hb
    let f : Fin (n - 1 + 1) → V := fun j => g (perm ⟨j.val, by omega⟩)
    have hfinj : Function.Injective f := fun x y hxy => by
      have h1 := revSeg_injective n (m.val + 1) k.val hab hb (hginj hxy)
      exact Fin.ext (Fin.mk.inj h1)
    have hf0 : f 0 = g ⟨0, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp)]; rfl
    have hflast : f (Fin.last (n - 1)) = g ⟨n - 1, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp [Fin.last]; omega)]; rfl
    rw [← hf0, ← hflast]
    apply hasPath_of_fin_adj f hfinj
    intro i
    have hi_lt := i.isLt
    dsimp only [f, perm]
    have hci : (⟨i.castSucc.val, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := rfl
    have hsi : (⟨i.succ.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := rfl
    rw [hci, hsi]
    by_cases hi1 : i.val < m.val
    · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      rw [h1, h2]
      exact hpath i (fun h => by have := congrArg Fin.val h; omega)
    · by_cases hi2 : i.val = m.val
      · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨m.val, by omega⟩ := by
          unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext hi2
        have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨k.val, by omega⟩ := by
          unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
        rw [h1, h2, hga]
        exact hmA.symm
      · by_cases hi3 : i.val < k.val
        · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ =
              ⟨m.val + 1 + k.val - i.val, by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ =
              ⟨m.val + 1 + k.val - (i.val + 1), by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          rw [h1, h2]
          set p := m.val + 1 + k.val - (i.val + 1)
          have hp_lt : p < n - 1 := by omega
          have hp_ne : (⟨p, hp_lt⟩ : Fin (n - 1)) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have heq1 : (⟨m.val + 1 + k.val - i.val, by omega⟩ : Fin n) = ⟨p + 1, by omega⟩ :=
            Fin.ext (by (try dsimp); omega)
          rw [heq1]
          exact (hpath ⟨p, hp_lt⟩ hp_ne).symm
        · by_cases hi4 : i.val = k.val
          · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨m.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
            have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext (by (try dsimp); omega)
            rw [h1, h2, hgb]
            exact hmB.symm
          · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            rw [h1, h2]
            exact hpath i (fun h => by have := congrArg Fin.val h; omega)
  · have hab : k.val + 1 ≤ m.val := by omega
    have hb : m.val < n := by omega
    let perm := revSeg n (k.val + 1) m.val hab hb
    let f : Fin (n - 1 + 1) → V := fun j => g (perm ⟨j.val, by omega⟩)
    have hfinj : Function.Injective f := fun x y hxy => by
      have h1 := revSeg_injective n (k.val + 1) m.val hab hb (hginj hxy)
      exact Fin.ext (Fin.mk.inj h1)
    have hf0 : f 0 = g ⟨0, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp)]; rfl
    have hflast : f (Fin.last (n - 1)) = g ⟨n - 1, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp [Fin.last]; omega)]; rfl
    rw [← hf0, ← hflast]
    apply hasPath_of_fin_adj f hfinj
    intro i
    have hi_lt := i.isLt
    dsimp only [f, perm]
    have hci : (⟨i.castSucc.val, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := rfl
    have hsi : (⟨i.succ.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := rfl
    rw [hci, hsi]
    by_cases hi1 : i.val < k.val
    · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      rw [h1, h2]
      exact hpath i (fun h => by have := congrArg Fin.val h; omega)
    · by_cases hi2 : i.val = k.val
      · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨k.val, by omega⟩ := by
          unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext hi2
        have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨m.val, by omega⟩ := by
          unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
        rw [h1, h2, hga]
        exact hmA
      · by_cases hi3 : i.val < m.val
        · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ =
              ⟨k.val + 1 + m.val - i.val, by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ =
              ⟨k.val + 1 + m.val - (i.val + 1), by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          rw [h1, h2]
          set p := k.val + 1 + m.val - (i.val + 1)
          have hp_lt : p < n - 1 := by omega
          have hp_ne : (⟨p, hp_lt⟩ : Fin (n - 1)) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have heq1 : (⟨k.val + 1 + m.val - i.val, by omega⟩ : Fin n) = ⟨p + 1, by omega⟩ :=
            Fin.ext (by (try dsimp); omega)
          rw [heq1]
          exact (hpath ⟨p, hp_lt⟩ hp_ne).symm
        · by_cases hi4 : i.val = m.val
          · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
            have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨m.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext (by (try dsimp); omega)
            rw [h1, h2, hgb]
            exact hmB
          · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            rw [h1, h2]
            exact hpath i (fun h => by have := congrArg Fin.val h; omega)

/-- Ore Hamilton-connected theorem (1963): if `n >= 3` and every non-adjacent pair has
degree sum `>= n + 1`, then every pair `u != v` is joined by a Hamiltonian path. -/
theorem ore_hamilton_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V + 1 ≤ G.degree u + G.degree v) :
    ∀ u v : V, u ≠ v → HasPath G u v (Fintype.card V - 1) := by
  classical
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n := ⟨Fintype.card V, rfl⟩
  rw [hcard] at hn hore ⊢
  suffices h : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (⊤ : SimpleGraph V).edgeFinset.card - H.edgeFinset.card ≤ m →
      (∀ x y : V, x ≠ y → ¬ H.Adj x y → n + 1 ≤ H.degree x + H.degree y) →
      ∀ u v : V, u ≠ v → HasPath H u v (n - 1) by
    exact h ((⊤ : SimpleGraph V).edgeFinset.card - G.edgeFinset.card) G le_rfl hore
  intro m
  induction m with
  | zero =>
    intro H _ hmiss _ u v huv
    have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he ⊢
        exact H.ne_of_adj he
    have heq : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have htop : H = ⊤ := by
      ext x y
      have := Finset.ext_iff.mp heq s(x, y)
      simpa [mem_edgeFinset, mem_edgeSet] using this
    rw [htop]
    let e0 : Fin (n - 1 + 1) ≃ V := (Fintype.equivFinOfCardEq (by omega : Fintype.card V = n - 1 + 1)).symm
    let e1 : Fin (n - 1 + 1) ≃ V := e0.trans (Equiv.swap (e0 0) u)
    have he10 : e1 0 = u := by simp [e1]
    have hne_swap : e1 (Fin.last (n - 1)) ≠ u := by
      rw [← he10]
      exact e1.injective.ne (by intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega)
    let e2 : Fin (n - 1 + 1) ≃ V := e1.trans (Equiv.swap (e1 (Fin.last (n - 1))) v)
    have he20 : e2 0 = u := by
      simp only [e2, Equiv.trans_apply, he10]
      exact Equiv.swap_apply_of_ne_of_ne hne_swap.symm huv
    have he2last : e2 (Fin.last (n - 1)) = v := by simp [e2]
    rw [← he20, ← he2last]
    apply hasPath_of_fin_adj e2 e2.injective
    intro i
    simp only [top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    intro h1
    have := congrArg Fin.val h1
    simp at this
  | succ m ih =>
    intro H _ hmiss hHore u v huv
    by_cases hall : ∀ x y : V, x ≠ y → H.Adj x y
    · have hedg : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeFinset, mem_edgeSet, top_adj]
          exact ⟨fun h => H.ne_of_adj h, hall x y⟩
      exact ih H (by rw [hedg]; omega) hHore u v huv
    · push Not at hall
      obtain ⟨a, b, hab_ne, hnab⟩ := hall
      let H' := addEdge H a b
      have hcard' : H'.edgeFinset.card = H.edgeFinset.card + 1 :=
        card_edgeFinset_addEdge H hab_ne hnab
      have hle_top : H'.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card := by
        apply Finset.card_le_card
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeFinset, mem_edgeSet] at he ⊢
          exact H'.ne_of_adj he
      have hmiss' : (⊤ : SimpleGraph V).edgeFinset.card - H'.edgeFinset.card ≤ m := by omega
      have hHore' : ∀ x y : V, x ≠ y → ¬ H'.Adj x y → n + 1 ≤ H'.degree x + H'.degree y := by
        intro x y hxy hnxy
        have hnxyH : ¬ H.Adj x y := fun h => hnxy ((le_addEdge H a b) h)
        have h1 : H.degree x ≤ H'.degree x := degree_le_addEdge H a b x
        have h2 : H.degree y ≤ H'.degree y := degree_le_addEdge H a b y
        have := hHore x y hxy hnxyH
        omega
      have hp' := ih H' hmiss' hHore' u v huv
      obtain ⟨g0, hg0inj, hg0u, hg0v, hg0adj⟩ := exists_fin_of_hasPath hp'
      by_cases huses : ∀ i : Fin (n - 1), H.Adj (g0 i.castSucc) (g0 i.succ)
      · rw [← hg0u, ← hg0v]
        exact hasPath_of_fin_adj g0 hg0inj huses
      · push Not at huses
        obtain ⟨k, hk⟩ := huses
        have hgk := hg0adj k
        rw [adj_addEdge] at hgk
        rcases hgk with hH | ⟨hab_eq, _⟩
        · exact absurd hH hk
        have hpath_other : ∀ i : Fin (n - 1), i ≠ k → H.Adj (g0 i.castSucc) (g0 i.succ) := by
          intro i hik
          have hi := hg0adj i
          rw [adj_addEdge] at hi
          rcases hi with hH | ⟨hab2, _⟩
          · exact hH
          · exfalso
            have hne1 : i.castSucc ≠ k.castSucc := fun h => hik (Fin.ext (by have := congrArg Fin.val h; simpa using this))
            have hne2 : i.succ ≠ k.succ := fun h => hik (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            have hne3 : i.castSucc ≠ k.succ ∨ i.succ ≠ k.castSucc := by
              by_contra hboth; push Not at hboth
              have h1 := congrArg Fin.val hboth.1
              have h2 := congrArg Fin.val hboth.2
              simp at h1 h2; omega
            rcases hab_eq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hab2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
            · exact hne1 (hg0inj (ha2.trans ha1.symm))
            · rcases hne3 with h | h
              · exact h (hg0inj (ha2.trans hb1.symm))
              · exact h (hg0inj (hb2.trans ha1.symm))
            · rcases hne3 with h | h
              · exact h (hg0inj (ha2.trans hb1.symm))
              · exact h (hg0inj (hb2.trans ha1.symm))
            · exact hne1 (hg0inj (ha2.trans ha1.symm))
        let g : Fin n → V := fun j => g0 ⟨j.val, by omega⟩
        have hginj : Function.Injective g := fun x y hxy =>
          Fin.ext (Fin.mk.inj (hg0inj hxy))
        have hgu : g ⟨0, by omega⟩ = u := hg0u
        have hgv : g ⟨n - 1, by omega⟩ = v := by
          dsimp only [g]
          have hlast : (⟨n - 1, by omega⟩ : Fin (n - 1 + 1)) = Fin.last (n - 1) :=
            Fin.ext (by simp [Fin.last])
          rw [hlast]; exact hg0v
        have hpath_g : ∀ i : Fin (n - 1), i ≠ k →
            H.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩) := fun i hik => hpath_other i hik
        rw [← hgu, ← hgv]
        rcases hab_eq with ⟨hga, hgb⟩ | ⟨hgb, hga⟩
        · exact hamPath_of_addEdge_ore hcard hn (hHore a b hab_ne hnab) g hginj k hga hgb hpath_g
        · exact hamPath_of_addEdge_ore hcard hn
            (by rw [add_comm (H.degree b) (H.degree a)]; exact hHore a b hab_ne hnab) g hginj k hgb hga hpath_g

/- ### Section 5: Bondy Pancyclicity Theorem (1971) -/

/-- Step 1 of Bondy (1971): If `G` on `n >= 4` vertices has a Hamiltonian cycle and no `(n-1)`-cycle,
then `4 * e(G) <= n^2`. -/
theorem bondy_no_pred_cycle_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 4 ≤ n)
    (hc : cycleGraph n ⊑ G)
    (hno : ¬ (cycleGraph (n - 1) ⊑ G)) :
    4 * G.edgeFinset.card ≤ n * n := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph (by omega : 3 ≤ n) hc
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩
  have hforb : ∀ i j : Fin n, ¬ (G.Adj (f i) (f j) ∧ G.Adj (f (i + 1)) (f (j + 2))) := by
    intro i j ⟨h1, h2⟩
    let g : Fin n → V := fun t => f (t + i)
    have hginj : Function.Injective g := fun a b hab => add_right_cancel (hfinj hab)
    have hgadj : ∀ t : Fin n, G.Adj (g t) (g (t + 1)) := fun t => by
      dsimp only [g]
      have : t + 1 + i = (t + i) + 1 := by abel
      rw [this]; exact hfadj (t + i)
    set d := (j - i).val
    have hd_lt : d < n := (j - i).isLt
    have hgd : g ⟨d, hd_lt⟩ = f j := by
      dsimp only [g, d]; congr 1; simp
    have hgd2 : g ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ = f (j + 2) := by
      dsimp only [g, d]; congr 1
      have hfin : (⟨((j - i).val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = (j - i) + 2 := by
        apply Fin.ext; simp [Fin.val_add, Nat.add_mod]
      rw [hfin]; abel
    have hg0 : g ⟨0, by omega⟩ = f i := by simp [g]
    have hg1 : g ⟨1, by omega⟩ = f (i + 1) := by
      dsimp only [g]; congr 1; rw [add_comm]
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have h1' : G.Adj (g ⟨0, by omega⟩) (g ⟨d, hd_lt⟩) := by rw [hg0, hgd]; exact h1
    have h2' : G.Adj (g ⟨1, by omega⟩) (g ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩) := by
      rw [hg1, hgd2]; exact h2
    have hskip : ∀ s : Fin n, G.Adj (g (s - 1)) (g (s + 1)) → False := by
      intro s hs
      apply hno
      let q : Fin (n - 1) → V := fun t => g (s + 1 + ⟨t.val, by omega⟩)
      apply cycleGraph_of_fin_adj (by omega : 3 ≤ n - 1) q
      · intro a b hab
        have h1 := add_left_cancel (hginj hab)
        exact Fin.ext (Fin.mk.inj h1)
      · intro t
        have ht_lt := t.isLt
        dsimp only [q]
        by_cases hlt : t.val + 1 < n - 1
        · have ht1 : (t + 1).val = t.val + 1 := by
            rw [fin_val_add_one (by omega : 2 ≤ n - 1), if_pos hlt]
          have hfin_eq : (⟨(t + 1).val, by omega⟩ : Fin n) = ⟨t.val, by omega⟩ + 1 := by
            apply Fin.ext; rw [ht1, fin_val_add_one (by omega : 2 ≤ n)]; simp [show t.val + 1 < n by omega]
          have heq : s + 1 + (⟨(t + 1).val, by omega⟩ : Fin n) =
              (s + 1 + ⟨t.val, by omega⟩) + 1 := by
            rw [hfin_eq]; abel
          rw [heq]; exact hgadj _
        · have ht_last : t.val = n - 2 := by omega
          have ht1 : (t + 1).val = 0 := by
            rw [fin_val_add_one (by omega : 2 ≤ n - 1), if_neg hlt]
          have heq1 : s + 1 + (⟨t.val, by omega⟩ : Fin n) = s - 1 := by
            have hsum : (1 : Fin n) + ⟨t.val, by omega⟩ = -1 := by
              apply Fin.ext
              rw [Fin.val_add, Fin.val_one', Fin.val_neg',
                Nat.mod_eq_of_lt (by omega : 1 < n)]
              dsimp; rw [ht_last, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + (n - 2) < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
            calc s + 1 + ⟨t.val, by omega⟩ = s + (1 + ⟨t.val, by omega⟩) := by abel
              _ = s + (-1) := by rw [hsum]
              _ = s - 1 := (sub_eq_add_neg s 1).symm
          have hzero : (⟨(t + 1).val, by omega⟩ : Fin n) = 0 := Fin.ext ht1
          have heq2 : s + 1 + (⟨(t + 1).val, by omega⟩ : Fin n) = s + 1 := by
            rw [hzero]; simp
          rw [heq1, heq2]; exact hs
    by_cases hd0 : d = 0
    · have h0eq : (⟨d, hd_lt⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hd0
      rw [h0eq] at h1'; exact G.ne_of_adj h1' rfl
    · by_cases hd1 : d = 1
      · apply hskip ⟨2, by omega⟩
        have hsub : (⟨2, by omega⟩ : Fin n) - 1 = ⟨1, by omega⟩ := by
          apply Fin.ext; simp [Fin.val_sub_one_of_ne_zero]
        have hadd : (⟨2, by omega⟩ : Fin n) + 1 = ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_pos (by omega), hd1, Nat.mod_eq_of_lt (by omega)]
        rw [hsub, hadd]; exact h2'
      · by_cases hdn1 : d = n - 1
        · have hmod1 : (⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ := by
            apply Fin.ext; dsimp
            rw [hdn1, show n - 1 + 2 = n + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1] at h2'
          exact G.ne_of_adj h2' rfl
        · by_cases hdn2 : d = n - 2
          · apply hskip ⟨n - 1, by omega⟩
            have hsub : (⟨n - 1, by omega⟩ : Fin n) - 1 = ⟨d, hd_lt⟩ := by
              apply Fin.ext
              have hne0 : (⟨n - 1, by omega⟩ : Fin n) ≠ 0 := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              rw [Fin.val_sub_one_of_ne_zero hne0]; dsimp; omega
            have hadd : (⟨n - 1, by omega⟩ : Fin n) + 1 = ⟨0, by omega⟩ := by
              apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_neg (by omega)]
            rw [hsub, hadd]; exact h1'.symm
          · apply hno
            let q : Fin (n - 1) → V := fun t =>
              if t.val = 0 then g ⟨0, by omega⟩
              else if _h : t.val ≤ d then g ⟨d + 1 - t.val, by omega⟩
              else g ⟨t.val + 1, by omega⟩
            apply cycleGraph_of_fin_adj (by omega : 3 ≤ n - 1) q
            · intro a b hab
              have ha_lt := a.isLt; have hb_lt := b.isLt
              dsimp only [q] at hab
              by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
              · exact Fin.ext (by omega)
              · simp only [ha0, hb0, ↓reduceIte] at hab
                split_ifs at hab with hb1
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); omega
              · simp only [ha0, hb0, ↓reduceIte] at hab
                split_ifs at hab with ha1
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); omega
              · simp only [ha0, hb0, ↓reduceIte] at hab
                split_ifs at hab with ha1 hb1 hb1
                · have := Fin.mk.inj (hginj hab); exact Fin.ext (by omega)
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); exact Fin.ext (by omega)
            · intro t
              have ht_lt := t.isLt
              dsimp only [q]
              have htmod := fin_val_add_one (by omega : 2 ≤ n - 1) t
              by_cases ht0 : t.val = 0
              · have ht1 : (t + 1).val = 1 := by rw [htmod, if_pos (by omega)]; omega
                simp only [ht0, ↓reduceIte, ↓reduceDIte, ht1, show ¬ (1 = 0) by omega, show 1 ≤ d by omega]
                simpa [show d + 1 - 1 = d by omega] using h1'
              · by_cases htd : t.val < d
                · have ht1 : (t + 1).val = t.val + 1 := by rw [htmod, if_pos (by omega)]
                  simp only [ht0, ↓reduceIte, ↓reduceDIte, show t.val ≤ d by omega, ht1,
                    show ¬ (t.val + 1 = 0) by omega, show t.val + 1 ≤ d by omega]
                  have heq : (⟨d + 1 - t.val, by omega⟩ : Fin n) =
                      ⟨d + 1 - (t.val + 1), by omega⟩ + 1 := by
                    apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_pos (by omega)]; omega
                  rw [heq]
                  exact (hgadj _).symm
                · by_cases hteq : t.val = d
                  · have ht1 : (t + 1).val = d + 1 := by rw [htmod, if_pos (by omega)]; omega
                    simp only [ht0, ↓reduceIte, ↓reduceDIte, show t.val ≤ d by omega, ht1,
                      show ¬ (d + 1 = 0) by omega, show ¬ (d + 1 ≤ d) by omega]
                    have heq1 : (⟨d + 1 - t.val, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
                      Fin.ext (by (try dsimp); omega)
                    have heq2 : (⟨d + 1 + 1, by omega⟩ : Fin n) = ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
                      apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
                    rw [heq1, heq2]; exact h2'
                  · by_cases htlast : t.val + 1 < n - 1
                    · have ht1 : (t + 1).val = t.val + 1 := by rw [htmod, if_pos htlast]
                      simp only [ht0, ↓reduceIte, ↓reduceDIte, show ¬ (t.val ≤ d) by omega, ht1,
                        show ¬ (t.val + 1 = 0) by omega, show ¬ (t.val + 1 ≤ d) by omega]
                      have heq : (⟨t.val + 1 + 1, by omega⟩ : Fin n) =
                          ⟨t.val + 1, by omega⟩ + 1 :=
                        (fin_mk_add_one (by omega : 2 ≤ n) (by omega)).symm
                      rw [heq]; exact hgadj _
                    · have htn : t.val = n - 2 := by omega
                      have ht1 : (t + 1).val = 0 := by rw [htmod, if_neg htlast]
                      simp only [ht0, ↓reduceIte, ↓reduceDIte, show ¬ (t.val ≤ d) by omega, ht1]
                      have heq1 : (⟨t.val + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
                        Fin.ext (by (try dsimp); omega)
                      have heq2 : (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ + 1 := by
                        apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_neg (by omega)]
                      rw [heq1, heq2]; exact hgadj _
  have hpair : ∀ i : Fin n, G.degree (f i) + G.degree (f (i + 1)) ≤ n := by
    intro i
    let A : Finset (Fin n) := Finset.univ.filter (fun j => G.Adj (f i) (f j))
    let B : Finset (Fin n) := Finset.univ.filter (fun j => G.Adj (f (i + 1)) (f (j + 2)))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      exact hforb i j ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2⟩
    have hA : A.card = G.degree (f i) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun j _ => f j)
      · intro j hj; exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hj).2
      · intro a _ b _ h; exact hfinj h
      · intro x hx
        obtain ⟨j, rfl⟩ := hbij.2 x
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hx⟩, rfl⟩
    have hB : B.card = G.degree (f (i + 1)) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun j _ => f (j + 2))
      · intro j hj; exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hj).2
      · intro a _ b _ h; exact add_right_cancel (hfinj h)
      · intro x hx
        obtain ⟨j, rfl⟩ := hbij.2 x
        refine ⟨j - 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [sub_add_cancel]; exact (SimpleGraph.mem_neighborFinset G _ _).mp hx
        · rw [sub_add_cancel]
    have hle : (A ∪ B).card ≤ n := by
      calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    rw [Finset.card_union_of_disjoint hdisj, hA, hB] at hle
    exact hle
  have hsum_le : ∑ i : Fin n, (G.degree (f i) + G.degree (f (i + 1))) ≤ n * n := by
    calc ∑ i : Fin n, (G.degree (f i) + G.degree (f (i + 1)))
        ≤ ∑ _ : Fin n, n := Finset.sum_le_sum (fun i _ => hpair i)
      _ = n * n := by simp
  have hsum1 : ∑ i : Fin n, G.degree (f i) = ∑ v : V, G.degree v :=
    Fintype.sum_bijective f hbij _ _ (fun _ => rfl)
  have hsum2 : ∑ i : Fin n, G.degree (f (i + 1)) = ∑ i : Fin n, G.degree (f i) :=
    Fintype.sum_bijective (fun i : Fin n => i + 1)
      ⟨fun a b h => add_right_cancel h, fun b => ⟨b - 1, sub_add_cancel b 1⟩⟩ _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, hsum2, hsum1, SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum_le
  omega

/-- Bondy pancyclicity theorem (1971): if `G` on `n >= 3` vertices is Hamiltonian and
`n^2 < 4 * e(G)`, then `G` contains a cycle of every length `L` with `3 <= L <= n`. -/
theorem bondy_pancyclic :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 3 ≤ n →
      cycleGraph n ⊑ G →
      n * n < 4 * G.edgeFinset.card →
      ∀ L : ℕ, 3 ≤ L → L ≤ n → cycleGraph L ⊑ G := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ hn; omega
  | succ n ih =>
    intro V _ _ G _ hcard hn hc hedges L hL3 hLn
    by_cases hLeq : L = n + 1
    · rw [hLeq]; exact hc
    have hLle : L ≤ n := by omega
    have hn4 : 4 ≤ n + 1 := by omega
    have : NeZero n := ⟨by omega⟩
    have : NeZero L := ⟨by omega⟩
    have hcn : cycleGraph n ⊑ G := by
      by_contra hno
      have hle := bondy_no_pred_cycle_edges G hcard hn4 hc (by simpa using hno)
      omega
    obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph (by omega : 3 ≤ n) hcn
    let S : Finset V := Finset.univ.image f
    have hScard : S.card = n := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hcompl : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hScard]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcompl
    have hxnotS : x ∉ S := by
      have : x ∈ Finset.univ \ S := by rw [hx]; simp
      exact (Finset.mem_sdiff.mp this).2
    have hS_eq : S = Finset.univ.erase x := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hv hvx; subst hvx; exact hxnotS hv
      · intro hvx
        by_contra hvnot
        have : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnot⟩
        rw [hx, Finset.mem_singleton] at this
        exact hvx this
    classical
    let G' : SimpleGraph {v : V // v ≠ x} := G.induce {v : V | v ≠ x}
    have hcard' : Fintype.card {v : V // v ≠ x} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      omega
    have hcn' : cycleGraph n ⊑ G' := by
      apply cycleGraph_of_fin_adj (by omega : 3 ≤ n)
        (fun i => ⟨f i, fun h => hxnotS (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))⟩)
      · intro a b hab
        exact hfinj (congrArg Subtype.val hab)
      · intro i; exact hfadj i
    have hedge_eq : G.edgeFinset.card = G'.edgeFinset.card + G.degree x := by
      have hpart : G.edgeFinset =
          (G.edgeFinset.filter (fun e => x ∉ e)) ∪ (G.edgeFinset.filter (fun e => x ∈ e)) := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint (G.edgeFinset.filter (fun e => x ∉ e))
          (G.edgeFinset.filter (fun e => x ∈ e)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      congr 1
      · symm
        apply Finset.card_bij (fun e _ => e.map Subtype.val)
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
              Sym2.mem_iff, not_or]
            refine ⟨?_, a.2.symm, b.2.symm⟩
            simpa [G', mem_edgeFinset, mem_edgeSet] using he
        · intro e₁ _ e₂ _ heq
          exact Sym2.map.injective Subtype.val_injective heq
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, not_or] at he
            have ha : a ≠ x := fun h => he.2.1 h.symm
            have hb : b ≠ x := fun h => he.2.2 h.symm
            refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
            simpa [G', mem_edgeFinset, mem_edgeSet] using he.1
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        symm
        apply Finset.card_bij (fun y _ => s(x, y))
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hy, Sym2.mem_mk_left x y⟩
        · intro y₁ _ y₂ hy₂ heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exfalso
            rw [SimpleGraph.mem_neighborFinset] at hy₂
            exact G.ne_of_adj hy₂ h1
        · intro e he
          have h1 := Finset.mem_filter.mp he
          have heq := Sym2.other_spec h1.2
          refine ⟨Sym2.Mem.other h1.2, ?_, heq⟩
          rw [SimpleGraph.mem_neighborFinset]
          have hmem : s(x, Sym2.Mem.other h1.2) ∈ G.edgeSet := by
            rw [heq]; exact SimpleGraph.mem_edgeFinset.mp h1.1
          exact hmem
    by_cases hG' : n * n < 4 * G'.edgeFinset.card
    · have hL' : cycleGraph L ⊑ G' := ih G' hcard' (by omega) hcn' hG' L hL3 hLle
      obtain ⟨c⟩ := hL'
      exact ⟨⟨⟨fun i => (c.toHom i).val, fun hab => c.toHom.map_rel hab⟩,
        Subtype.val_injective.comp c.injective⟩⟩
    · have hdegx : n < 2 * G.degree x := by nlinarith
      let r : Fin n := ⟨L - 2, by omega⟩
      let A : Finset (Fin n) := Finset.univ.filter (fun i => G.Adj x (f i))
      let B : Finset (Fin n) := Finset.univ.filter (fun i => G.Adj x (f (i + r)))
      have hA : A.card = G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        apply Finset.card_bij (fun i _ => f i)
        · intro i hi; exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2
        · intro a _ b _ h; exact hfinj h
        · intro y hy
          have hynex : y ≠ x := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hy)).symm
          have hyS : y ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨hynex, Finset.mem_univ _⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyS
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hy⟩, rfl⟩
      have hB : B.card = A.card := by
        apply Finset.card_bij (fun i _ => i + r)
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro a _ b _ h; exact add_right_cancel h
        · intro j hj
          refine ⟨j - r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel j r⟩
          rw [sub_add_cancel]; exact (Finset.mem_filter.mp hj).2
      have hinter : (A ∩ B).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
        have hsum := Finset.card_union_of_disjoint hdisj
        have hle : (A ∪ B).card ≤ n := by
          calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := by simp
        omega
      obtain ⟨i₀, hi₀⟩ := hinter
      rw [Finset.mem_inter] at hi₀
      have hx1 : G.Adj x (f i₀) := (Finset.mem_filter.mp hi₀.1).2
      have hx2 : G.Adj x (f (i₀ + r)) := (Finset.mem_filter.mp hi₀.2).2
      let q : Fin L → V := fun t =>
        if t.val = 0 then x
        else f (i₀ + ⟨t.val - 1, by omega⟩)
      apply cycleGraph_of_fin_adj hL3 q
      · intro a b hab
        have ha_lt := a.isLt; have hb_lt := b.isLt
        dsimp only [q] at hab
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · exact Fin.ext (by omega)
        · simp only [ha0, hb0, ↓reduceIte] at hab
          exfalso; exact hxnotS (hab ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
        · simp only [ha0, hb0, ↓reduceIte] at hab
          exfalso; exact hxnotS (hab.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
        · simp only [ha0, hb0, ↓reduceIte] at hab
          have h1 := Fin.mk.inj (add_left_cancel (hfinj hab))
          exact Fin.ext (by omega)
      · intro t
        have ht_lt := t.isLt
        dsimp only [q]
        have htmod := fin_val_add_one (by omega : 2 ≤ L) t
        by_cases ht0 : t.val = 0
        · have ht1 : (t + 1).val = 1 := by rw [htmod, if_pos (by omega)]; omega
          simp only [ht0, ↓reduceIte, ht1, show ¬ (1 = 0) by omega]
          have : i₀ + (⟨1 - 1, by omega⟩ : Fin n) = i₀ := by simp
          rw [this]; exact hx1
        · by_cases htlast : t.val + 1 < L
          · have ht1 : (t + 1).val = t.val + 1 := by rw [htmod, if_pos htlast]
            simp only [ht0, ↓reduceIte, ht1, show ¬ (t.val + 1 = 0) by omega]
            have heq : i₀ + (⟨t.val + 1 - 1, by omega⟩ : Fin n) =
                (i₀ + ⟨t.val - 1, by omega⟩) + 1 := by
              have hstep : (⟨t.val + 1 - 1, by omega⟩ : Fin n) = ⟨t.val - 1, by omega⟩ + 1 := by
                apply Fin.ext
                rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_pos (by omega)]; omega
              rw [hstep]; abel
            rw [heq]; exact hfadj _
          · have htn : t.val = L - 1 := by omega
            have ht1 : (t + 1).val = 0 := by rw [htmod, if_neg htlast]
            simp only [ht0, ↓reduceIte, ht1]
            have heq : i₀ + (⟨t.val - 1, by omega⟩ : Fin n) = i₀ + r := by
              congr 1; apply Fin.ext; dsimp [r]; omega
            rw [heq]; exact hx2.symm

end GraphLib


/-
# Shared Classical Extremal Cycle Backbone — Part 2: Williamson (1977) Panconnectivity

Self-contained, lint.py-compliant Lean 4.33.1 formalization of:
  Williamson (1977): If `G` is a simple graph on `n >= 4` vertices with
  `forall v, (n + 1) / 2 + 1 <= G.degree v`, then for every `u != v` and every `L`
  with `2 <= L <= n - 1`, `HasPath G u v L`.

Proof uses ONLY `ore_hamilton_connected` (from `DiracBondy`) and elementary Finset
combinatorics (`indep_interval_card_le`, `indep_odd_max_eq_evens`, `forbidden_shift_sum_le`).
-/

namespace GraphLib

open SimpleGraph Finset

/- ### Section 1: Elementary Independent-Set Lemmas on Intervals -/

/-- A subset `S ⊆ Ico a b` with no consecutive integers has `|S| <= (b - a + 1) / 2`. -/
theorem indep_interval_card_le :
    ∀ (d a b : ℕ) (S : Finset ℕ),
      b - a ≤ d → S ⊆ Finset.Ico a b →
      (∀ x ∈ S, x + 1 ∉ S) →
      S.card ≤ (b - a + 1) / 2 := by
  intro d
  induction d with
  | zero =>
    intro a b S hle hsub _
    have hempty : S = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have h1 := Finset.mem_Ico.mp (hsub hx)
      omega
    rw [hempty]; simp
  | succ d ih =>
    intro a b S hle hsub hind
    by_cases hab : b ≤ a
    · have hempty : S = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have h1 := Finset.mem_Ico.mp (hsub hx); omega
      rw [hempty]; simp
    by_cases hba1 : b = a + 1
    · have hcard : S.card ≤ (Finset.Ico a b).card := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      omega
    -- b >= a + 2: split off {a, a + 1}
    let S' : Finset ℕ := S.filter (fun x => a + 2 ≤ x)
    have hsub' : S' ⊆ Finset.Ico (a + 2) b := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := Finset.mem_Ico.mp (hsub hx.1)
      exact Finset.mem_Ico.mpr ⟨hx.2, h1.2⟩
    have hind' : ∀ x ∈ S', x + 1 ∉ S' := by
      intro x hx hx1
      exact hind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
    have hba2 : a + 2 ≤ b := by omega
    have hih : S'.card ≤ (b - (a + 2) + 1) / 2 := ih (a + 2) b S' (by omega) hsub' hind'
    have hsplit : S = S' ∪ S.filter (fun x => x < a + 2) := by
      ext x; simp only [S', Finset.mem_union, Finset.mem_filter]; by_cases h : a + 2 ≤ x <;> simp [h, show x < a + 2 ↔ ¬ (a + 2 ≤ x) by omega]
    have hsmall : (S.filter (fun x => x < a + 2)).card ≤ 1 := by
      by_contra hgt
      have h1 : 1 < (S.filter (fun x => x < a + 2)).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
      have hxS := (Finset.mem_filter.mp hx).1
      have hyS := (Finset.mem_filter.mp hy).1
      have hxI := Finset.mem_Ico.mp (hsub hxS)
      have hyI := Finset.mem_Ico.mp (hsub hyS)
      have hxlt := (Finset.mem_filter.mp hx).2
      have hylt := (Finset.mem_filter.mp hy).2
      by_cases hxa : x = a
      · have hya : y = a + 1 := by omega
        rw [hxa] at hxS; rw [hya] at hyS
        exact hind a hxS hyS
      · have hya : y = a := by omega
        have hxa1 : x = a + 1 := by omega
        rw [hya] at hyS; rw [hxa1] at hxS
        exact hind a hyS hxS
    have hle_sum : S.card ≤ S'.card + (S.filter (fun x => x < a + 2)).card := by
      calc S.card = (S' ∪ S.filter (fun x => x < a + 2)).card := congrArg Finset.card hsplit
        _ ≤ S'.card + (S.filter (fun x => x < a + 2)).card := Finset.card_union_le _ _
    omega

/-- If `S ⊆ range (2*a + 1)` has no consecutive elements and `|S| = a + 1`, then every
even integer `2*j` (`j <= a`) lies in `S`. -/
theorem indep_odd_max_evens :
    ∀ (a : ℕ) (S : Finset ℕ),
      S ⊆ Finset.range (2 * a + 1) →
      (∀ x ∈ S, x + 1 ∉ S) →
      S.card = a + 1 →
      ∀ j : ℕ, j ≤ a → 2 * j ∈ S := by
  intro a
  induction a with
  | zero =>
    intro S hsub _ hcard j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hsub1 : S ⊆ {0} := by
      intro x hx; have := Finset.mem_range.mp (hsub hx); simp; omega
    have heq : S = {0} := Finset.eq_of_subset_of_card_le hsub1 (by simp [hcard])
    rw [heq]; simp
  | succ a ih =>
    intro S hsub hind hcard j hj
    -- First show 2*(a+1) ∈ S (otherwise S ⊆ range (2*a+2) has size <= a+1, contradiction!)
    have htop : 2 * (a + 1) ∈ S := by
      by_contra hnot
      have hsub1 : S ⊆ Finset.Ico 0 (2 * a + 2) := by
        intro x hx
        have h1 := Finset.mem_range.mp (hsub hx)
        have hne : x ≠ 2 * (a + 1) := fun h => hnot (h ▸ hx)
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
      have hle := indep_interval_card_le (2 * a + 2) 0 (2 * a + 2) S le_rfl hsub1 hind
      omega
    by_cases hjeq : j = a + 1
    · rw [hjeq]; exact htop
    have hnot_prev : 2 * a + 1 ∉ S := by
      intro hmem
      exact hind (2 * a + 1) hmem (by simpa [show 2 * a + 1 + 1 = 2 * (a + 1) by omega] using htop)
    let S' := S.erase (2 * (a + 1))
    have hsub' : S' ⊆ Finset.range (2 * a + 1) := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have h1 := Finset.mem_range.mp (hsub hx.2)
      have h2 : x ≠ 2 * a + 1 := fun h => hnot_prev (h ▸ hx.2)
      exact Finset.mem_range.mpr (by omega)
    have hind' : ∀ x ∈ S', x + 1 ∉ S' := by
      intro x hx hx1
      exact hind x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hx1)
    have hcard' : S'.card = a + 1 := by
      rw [Finset.card_erase_of_mem htop, hcard]; omega
    exact Finset.mem_of_mem_erase (ih S' hsub' hind' hcard' j (by omega))

/-- Forbidden-Shift Sum Lemma: If `A, B ⊆ range L` are nonempty, have no consecutive elements,
and forbid every `|x - y| ∈ [2, r]` (`3 <= r`, `r + 1 <= L`), then `|A| + |B| <= L - r + 2`. -/
theorem forbidden_shift_sum_le {L r : ℕ} (hr : 3 ≤ r) (hrL : r + 1 ≤ L)
    (A B : Finset ℕ) (hAsub : A ⊆ Finset.range L) (hBsub : B ⊆ Finset.range L)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAind : ∀ x ∈ A, x + 1 ∉ A) (hBind : ∀ y ∈ B, y + 1 ∉ B)
    (hforb : ∀ x ∈ A, ∀ y ∈ B, ¬ (2 ≤ Int.natAbs ((x : ℤ) - y) ∧ Int.natAbs ((x : ℤ) - y) ≤ r)) :
    A.card + B.card ≤ L - r + 2 := by
  -- Helper: symmetric bound when min A <= min B
  suffices hsym : ∀ (P Q : Finset ℕ),
      P ⊆ Finset.range L → Q ⊆ Finset.range L →
      (hPne : P.Nonempty) → (hQne : Q.Nonempty) →
      (∀ x ∈ P, x + 1 ∉ P) → (∀ y ∈ Q, y + 1 ∉ Q) →
      (∀ x ∈ P, ∀ y ∈ Q, ¬ (2 ≤ Int.natAbs ((x : ℤ) - y) ∧ Int.natAbs ((x : ℤ) - y) ≤ r)) →
      P.min' hPne ≤ Q.min' hQne →
      P.card + Q.card ≤ L - r + 2 by
    by_cases hle : A.min' hAne ≤ B.min' hBne
    · exact hsym A B hAsub hBsub hAne hBne hAind hBind hforb hle
    · rw [add_comm]
      apply hsym B A hBsub hAsub hBne hAne hBind hAind _ (by omega)
      intro y hy x hx
      have h1 := hforb x hx y hy
      rwa [show Int.natAbs ((y : ℤ) - x) = Int.natAbs ((x : ℤ) - y) by
        rw [← Int.natAbs_neg]; congr 1; ring]
  intro P Q hPsub hQsub hPne hQne hPind hQind hPQ hmin_le
  set p0 := P.min' hPne
  set q0 := Q.min' hQne
  have hp0P : p0 ∈ P := Finset.min'_mem P hPne
  have hq0Q : q0 ∈ Q := Finset.min'_mem Q hQne
  have hp0L : p0 < L := Finset.mem_range.mp (hPsub hp0P)
  have hq0L : q0 < L := Finset.mem_range.mp (hQsub hq0Q)
  have hPQ_forb : ∀ x ∈ P, ∀ y ∈ Q,
      (x ≤ y → y - x < 2 ∨ r < y - x) ∧ (y ≤ x → x - y < 2 ∨ r < x - y) := by
    intro x hx y hy
    have h := hPQ x hx y hy
    constructor
    · intro hxy
      have habs : Int.natAbs ((x : ℤ) - y) = y - x := by omega
      rw [habs] at h; omega
    · intro hyx
      have habs : Int.natAbs ((x : ℤ) - y) = x - y := by omega
      rw [habs] at h; omega
  -- Case 1: q0 = p0
  by_cases hc1 : q0 = p0
  · -- On [0, p0 + r], P ∩ [0, p0 + r] = {p0} and Q ∩ [0, p0 + r] = {p0}
    let Ptail := P.filter (fun x => p0 + r + 1 ≤ x)
    let Qtail := Q.filter (fun y => p0 + r + 1 ≤ y)
    have hPsplit : P ⊆ insert p0 Ptail := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_filter]
      have hge : p0 ≤ x := Finset.min'_le P x hx
      by_cases hx0 : x = p0
      · exact Or.inl hx0
      · right; refine ⟨hx, ?_⟩
        have hne1 : x ≠ p0 + 1 := fun h => hPind p0 hp0P (h ▸ hx)
        have h2 := (hPQ_forb x hx q0 hq0Q).2 (by omega)
        omega
    have hQsplit : Q ⊆ insert p0 Qtail := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_filter]
      have hge : q0 ≤ y := Finset.min'_le Q y hy
      by_cases hy0 : y = p0
      · exact Or.inl hy0
      · right; refine ⟨hy, ?_⟩
        have hne1 : y ≠ p0 + 1 := fun h => hQind q0 hq0Q (by rw [hc1, ← h]; exact hy)
        have h2 := (hPQ_forb p0 hp0P y hy).1 (by omega)
        omega
    have hPt : Ptail.card ≤ (L - (p0 + r + 1) + 1) / 2 := by
      apply indep_interval_card_le L (p0 + r + 1) L Ptail (by omega)
      · intro x hx; rw [Finset.mem_filter] at hx
        exact Finset.mem_Ico.mpr ⟨hx.2, Finset.mem_range.mp (hPsub hx.1)⟩
      · intro x hx hx1; exact hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
    have hQt : Qtail.card ≤ (L - (p0 + r + 1) + 1) / 2 := by
      apply indep_interval_card_le L (p0 + r + 1) L Qtail (by omega)
      · intro y hy; rw [Finset.mem_filter] at hy
        exact Finset.mem_Ico.mpr ⟨hy.2, Finset.mem_range.mp (hQsub hy.1)⟩
      · intro y hy hy1; exact hQind y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy1).1
    have hPcard : P.card ≤ 1 + Ptail.card :=
      (Finset.card_le_card hPsplit).trans (Finset.card_insert_le _ _) |> fun h => by omega
    have hQcard : Q.card ≤ 1 + Qtail.card :=
      (Finset.card_le_card hQsplit).trans (Finset.card_insert_le _ _) |> fun h => by omega
    omega
  -- Case 2: p0 < q0; let a* = max (P ∩ [0, q0 - 1])
  have hp0_lt_q0 : p0 < q0 := by omega
  let Ppre := P.filter (fun x => x < q0)
  have hPpre_ne : Ppre.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0P, hp0_lt_q0⟩⟩
  set a := Ppre.max' hPpre_ne
  have ha_mem : a ∈ Ppre := Finset.max'_mem Ppre hPpre_ne
  have haP : a ∈ P := (Finset.mem_filter.mp ha_mem).1
  have ha_lt : a < q0 := (Finset.mem_filter.mp ha_mem).2
  -- Subcase 2a: q0 = a + 1
  by_cases hc2 : q0 = a + 1
  · -- Check whether a + r + 1 <= L or L <= a + r
    by_cases htail_ok : a + r + 1 ≤ L
    · -- Q ∩ [0, a + r] = {a + 1}; P ∩ [a, a + r + 1] ⊆ {a, a + 2};
      -- P ∩ [0, a - 2] has <= a / 2; tails Q on [a+r+1, L) and P on [a+r+2, L) sum to <= L - a - r - 1!
      let Pleft := P.filter (fun x => x < a)
      let Pright := P.filter (fun x => a + r + 2 ≤ x)
      let Qright := Q.filter (fun y => a + r + 1 ≤ y)
      have hPsub_all : P ⊆ Pleft ∪ ({a, a + 2} : Finset ℕ) ∪ Pright := by
        intro x hx
        simp only [Pleft, Pright, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases h1 : x < a
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        · by_cases h2 : x = a
          · exact Or.inl (Or.inr (Or.inl h2))
          · by_cases h3 : x = a + 2
            · exact Or.inl (Or.inr (Or.inr h3))
            · right; refine ⟨hx, ?_⟩
              have hne1 : x ≠ a + 1 := fun h => hPind a haP (h ▸ hx)
              have h4 := (hPQ_forb x hx q0 hq0Q).1
              have h5 := (hPQ_forb x hx q0 hq0Q).2 (by omega)
              omega
      have hQsub_all : Q ⊆ insert q0 Qright := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_filter]
        have hge : q0 ≤ y := Finset.min'_le Q y hy
        by_cases hy0 : y = q0
        · exact Or.inl hy0
        · right; refine ⟨hy, ?_⟩
          have h2 := (hPQ_forb a haP y hy).1 (by omega)
          omega
      -- Note a - 1 ∉ Pleft since a ∈ P and hPind! So Pleft ⊆ Ico 0 (a - 1)
      have hPl : Pleft.card ≤ a / 2 := by
        by_cases ha0 : a = 0
        · have hempty : Pleft = ∅ := by
            ext x; simp only [Pleft, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
          rw [hempty]; simp
        · have hsub : Pleft ⊆ Finset.Ico 0 (a - 1) := by
            intro x hx
            rw [Finset.mem_filter] at hx
            have hne : x ≠ a - 1 := by
              intro h; apply hPind x hx.1; convert haP using 1; omega
            exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
          have h1 := indep_interval_card_le (a - 1) 0 (a - 1) Pleft le_rfl hsub
            (fun x hx hx1 => hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1)
          omega
      have hPr : Pright.card ≤ (L - (a + r + 2) + 1) / 2 := by
        apply indep_interval_card_le L (a + r + 2) L Pright (by omega)
        · intro x hx; rw [Finset.mem_filter] at hx
          exact Finset.mem_Ico.mpr ⟨hx.2, Finset.mem_range.mp (hPsub hx.1)⟩
        · intro x hx hx1; exact hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
      have hQr : Qright.card ≤ (L - (a + r + 1) + 1) / 2 := by
        apply indep_interval_card_le L (a + r + 1) L Qright (by omega)
        · intro y hy; rw [Finset.mem_filter] at hy
          exact Finset.mem_Ico.mpr ⟨hy.2, Finset.mem_range.mp (hQsub hy.1)⟩
        · intro y hy hy1; exact hQind y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy1).1
      have hPcard : P.card ≤ Pleft.card + 2 + Pright.card := by
        have h1 := Finset.card_le_card hPsub_all
        have h2 := Finset.card_union_le (Pleft ∪ ({a, a + 2} : Finset ℕ)) Pright
        have h3 := Finset.card_union_le Pleft ({a, a + 2} : Finset ℕ)
        have h4 : ({a, a + 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega
      have hQcard : Q.card ≤ 1 + Qright.card := by
        have h1 := (Finset.card_le_card hQsub_all).trans (Finset.card_insert_le _ _)
        omega
      omega
    · -- L <= a + r: Q = {q0} (card 1), and P avoids [a + 1 - r, a - 1] and [a + 3, L - 1]!
      have hQeq : Q ⊆ {q0} := by
        intro y hy
        rw [Finset.mem_singleton]
        have hge : q0 ≤ y := Finset.min'_le Q y hy
        have hyL : y < L := Finset.mem_range.mp (hQsub hy)
        by_contra hne
        have h2 := (hPQ_forb a haP y hy).1 (by omega)
        omega
      have hQcard : Q.card ≤ 1 := (Finset.card_le_card hQeq).trans (by simp)
      let Pfar := P.filter (fun x => x + r ≤ a)
      have hPsub_all : P ⊆ Pfar ∪ ({a, a + 2} : Finset ℕ) := by
        intro x hx
        simp only [Pfar, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        have hxL : x < L := Finset.mem_range.mp (hPsub hx)
        by_cases h1 : x + r ≤ a
        · exact Or.inl ⟨hx, h1⟩
        · by_cases h2 : x = a
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : x = a + 2
            · exact Or.inr (Or.inr h3)
            · exfalso
              have hne1 : x ≠ a + 1 := fun h => hPind a haP (h ▸ hx)
              by_cases hlt : x < q0
              · have h4 := (hPQ_forb x hx q0 hq0Q).1 (by omega)
                omega
              · have h4 := (hPQ_forb x hx q0 hq0Q).2 (by omega)
                omega
      have hPfar_card : Pfar.card ≤ a + 1 - r := by
        by_cases har : a < r
        · have hempty : Pfar = ∅ := by
            ext x; simp only [Pfar, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
          rw [hempty]; simp
        · have hsub : Pfar ⊆ Finset.range (a + 1 - r) := by
            intro x hx; rw [Finset.mem_filter] at hx
            exact Finset.mem_range.mpr (by omega)
          exact (Finset.card_le_card hsub).trans (by simp)
      have hPcard : P.card ≤ Pfar.card + 2 := by
        have h1 := (Finset.card_le_card hPsub_all).trans (Finset.card_union_le _ _)
        have h2 : ({a, a + 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega
      omega
  · -- Subcase 2b: q0 >= a + 2, hence q0 >= a + r + 1!
    have hgap : a + r + 1 ≤ q0 := by
      have h1 := (hPQ_forb a haP q0 hq0Q).1 (by omega)
      omega
    -- P ∩ [0, q0 - 1] ⊆ [0, a] (size <= a + 1); Q ∩ [0, q0 - 1] = ∅;
    -- on [q0, L - 1], P and Q each have <= (L - q0 + 1) / 2!
    let Pleft := P.filter (fun x => x < q0)
    let Pright := P.filter (fun x => q0 ≤ x)
    have hPsplit : P = Pleft ∪ Pright := by
      ext x; simp only [Pleft, Pright, Finset.mem_union, Finset.mem_filter]; by_cases h : x < q0 <;> simp [h, show q0 ≤ x ↔ ¬ (x < q0) by omega]
    have hPl : Pleft.card ≤ a + 1 := by
      have hsub : Pleft ⊆ Finset.range (a + 1) := by
        intro x hx
        have hle : x ≤ a := Finset.le_max' Ppre x hx
        exact Finset.mem_range.mpr (by omega)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hPr : Pright.card ≤ (L - q0 + 1) / 2 := by
      apply indep_interval_card_le L q0 L Pright (Nat.sub_le L q0)
      · intro x hx; rw [Finset.mem_filter] at hx
        exact Finset.mem_Ico.mpr ⟨hx.2, Finset.mem_range.mp (hPsub hx.1)⟩
      · intro x hx hx1; exact hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
    have hQr : Q.card ≤ (L - q0 + 1) / 2 := by
      apply indep_interval_card_le L q0 L Q (Nat.sub_le L q0)
      · intro y hy
        exact Finset.mem_Ico.mpr ⟨Finset.min'_le Q y hy, Finset.mem_range.mp (hQsub hy)⟩
      · exact hQind
    have hPcard : P.card ≤ Pleft.card + Pright.card := by
      calc P.card = (Pleft ∪ Pright).card := by rw [hPsplit]
        _ ≤ Pleft.card + Pright.card := Finset.card_union_le _ _
    have hq_le : q0 ≤ L := by omega
    omega

/- ### Section 2: Path Surgery Helpers -/

/-- Replace the subpath `f i .. f (i + s + 1)` of a `u`-`v` path `f : Fin L -> V` by a disjoint
path `q : Fin (s + 1) -> V` (length `s`), producing a `u`-`v` path of length `L`. -/
theorem hasPath_replace_subpath {V : Type*} {G : SimpleGraph V} {u v : V} {L s : ℕ}
    (hL : 2 ≤ L)
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hf0 : f ⟨0, by omega⟩ = u) (hflast : f ⟨L - 1, by omega⟩ = v)
    (hfadj : ∀ j : Fin (L - 1), G.Adj (f ⟨j.val, by omega⟩) (f ⟨j.val + 1, by omega⟩))
    (q : Fin (s + 1) → V) (hqinj : Function.Injective q)
    (hdisj : ∀ a : Fin (s + 1), ∀ b : Fin L, q a ≠ f b)
    (i : ℕ) (hi : i + s + 1 < L)
    (hleft : G.Adj (f ⟨i, by omega⟩) (q ⟨0, by omega⟩))
    (hright : G.Adj (q ⟨s, by omega⟩) (f ⟨i + s + 1, hi⟩))
    (hqadj : ∀ j : Fin s, G.Adj (q ⟨j.val, by omega⟩) (q ⟨j.val + 1, by omega⟩)) :
    HasPath G u v L := by
  let g : Fin (L + 1) → V := fun t =>
    if h1 : t.val ≤ i then f ⟨t.val, by omega⟩
    else if h2 : t.val ≤ i + s + 1 then q ⟨t.val - (i + 1), by omega⟩
    else f ⟨t.val - 1, by omega⟩
  have hg0 : g 0 = u := by
    dsimp only [g]; rw [dif_pos (by simp)]; exact hf0
  have hglast : g (Fin.last L) = v := by
    dsimp only [g]
    have h1 : ¬ ((Fin.last L).val ≤ i) := by simp [Fin.last]; omega
    have h2 : ¬ ((Fin.last L).val ≤ i + s + 1) := by simp [Fin.last]; omega
    rw [dif_neg h1, dif_neg h2]
    simpa [Fin.last] using hflast
  rw [← hg0, ← hglast]
  apply hasPath_of_fin_adj g
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [g] at hab
    split_ifs at hab with ha1 hb1 hb2 ha2 hb1' hb2' hb1'' hb2''
    · exact Fin.ext (Fin.mk.inj (hfinj hab))
    · exact absurd hab.symm (hdisj _ _)
    · have := Fin.mk.inj (hfinj hab); omega
    · exact absurd hab (hdisj _ _)
    · have := Fin.mk.inj (hqinj hab); exact Fin.ext (by omega)
    · exact absurd hab (hdisj _ _)
    · have := Fin.mk.inj (hfinj hab); omega
    · exact absurd hab.symm (hdisj _ _)
    · have := Fin.mk.inj (hfinj hab); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    dsimp only [g]
    have htc : t.castSucc.val = t.val := rfl
    have hts : t.succ.val = t.val + 1 := rfl
    by_cases h1 : t.val < i
    · rw [dif_pos (by omega), dif_pos (by omega)]
      exact hfadj ⟨t.val, by omega⟩
    · by_cases h2 : t.val = i
      · rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        have heq1 : (⟨t.castSucc.val, by omega⟩ : Fin L) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
        have heq2 : (⟨t.succ.val - (i + 1), by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, heq2]; exact hleft
      · by_cases h3 : t.val < i + s + 1
        · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          have heq1 : (⟨t.castSucc.val - (i + 1), by omega⟩ : Fin (s + 1)) =
              ⟨t.val - (i + 1), by omega⟩ := rfl
          have heq2 : (⟨t.succ.val - (i + 1), by omega⟩ : Fin (s + 1)) =
              ⟨(t.val - (i + 1)) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq1, heq2]
          exact hqadj ⟨t.val - (i + 1), by omega⟩
        · by_cases h4 : t.val = i + s + 1
          · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
            have heq1 : (⟨t.castSucc.val - (i + 1), by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have heq2 : (⟨t.succ.val - 1, by omega⟩ : Fin L) = ⟨i + s + 1, hi⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq1, heq2]; exact hright
          · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have heq1 : (⟨t.castSucc.val - 1, by omega⟩ : Fin L) = ⟨t.val - 1, by omega⟩ := rfl
            have heq2 : (⟨t.succ.val - 1, by omega⟩ : Fin L) = ⟨(t.val - 1) + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq1, heq2]
            exact hfadj ⟨t.val - 1, by omega⟩

/-- Extend a path inside a subset disjoint from `{u, v}` by attaching `u` at the start and `v` at the end. -/
theorem hasPath_extend_ends {V : Type*} {G : SimpleGraph V} {u v a b : V} {s : ℕ}
    (huv : u ≠ v) (q : Fin (s + 1) → V) (hqinj : Function.Injective q)
    (hq0 : q 0 = a) (hqlast : q (Fin.last s) = b)
    (hqadj : ∀ j : Fin s, G.Adj (q j.castSucc) (q j.succ))
    (hnotu : ∀ j, q j ≠ u) (hnotv : ∀ j, q j ≠ v)
    (hua : G.Adj u a) (hbv : G.Adj b v) :
    HasPath G u v (s + 2) := by
  let g : Fin (s + 2 + 1) → V := fun t =>
    if h0 : t.val = 0 then u
    else if hlast : t.val = s + 2 then v
    else q ⟨t.val - 1, by omega⟩
  have hg0 : g 0 = u := by dsimp only [g]; rw [dif_pos (by simp)]
  have hglast : g (Fin.last (s + 2)) = v := by
    dsimp only [g]; rw [dif_neg (by simp [Fin.last]), dif_pos (by simp [Fin.last])]
  rw [← hg0, ← hglast]
  apply hasPath_of_fin_adj g
  · intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    dsimp only [g] at hxy
    split_ifs at hxy with hx0 hy0 hyl hy0' hyl' hxlast hy0'' hyl''
    · exact Fin.ext (by omega)
    · exact absurd hxy huv
    · exact absurd hxy.symm (hnotu _)
    · exact absurd hxy.symm huv
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hnotv _)
    · exact absurd hxy (hnotu _)
    · exact absurd hxy (hnotv _)
    · have := Fin.mk.inj (hqinj hxy); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    dsimp only [g]
    by_cases ht0 : t.val = 0
    · rw [dif_pos (by simp [ht0]), dif_neg (by simp [Fin.succ]),
        dif_neg (by simp [Fin.succ]; omega)]
      have heq : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (s + 1)) = 0 := Fin.ext (by simp [Fin.succ, ht0])
      rw [heq, hq0]; exact hua
    · by_cases htlast : t.val = s + 1
      · rw [dif_neg (by simp [ht0]), dif_neg (by simp; omega),
          dif_neg (by simp [Fin.succ]), dif_pos (by simp [Fin.succ, htlast])]
        have heq : (⟨t.castSucc.val - 1, by simp; omega⟩ : Fin (s + 1)) = Fin.last s :=
          Fin.ext (by simp [Fin.last, htlast])
        rw [heq, hqlast]; exact hbv
      · rw [dif_neg (by simp [ht0]), dif_neg (by simp; omega),
          dif_neg (by simp [Fin.succ]), dif_neg (by simp [Fin.succ]; omega)]
        have heq1 : (⟨t.castSucc.val - 1, by simp; omega⟩ : Fin (s + 1)) =
            (⟨t.val - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
        have heq2 : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (s + 1)) =
            (⟨t.val - 1, by omega⟩ : Fin s).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]; exact hqadj ⟨t.val - 1, by omega⟩

/-- Lift a `HasPath` from an induced subgraph `G.induce S` to `G`. -/
theorem hasPath_of_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} {L : ℕ} (hp : HasPath (G.induce S) u v L) :
    HasPath G u.val v.val L := by
  obtain ⟨f, hfinj, hf0, hflast, hfadj⟩ := exists_fin_of_hasPath hp
  rw [← hf0, ← hflast]
  exact hasPath_of_fin_adj (fun i => (f i).val) (Subtype.val_injective.comp hfinj) hfadj

/-- Prepend a single vertex `u` to a path `a -> v` avoiding `u`. -/
theorem hasPath_cons_left {V : Type*} {G : SimpleGraph V} {u a v : V} {L : ℕ}
    (hua : G.Adj u a) (hp : HasPath G a v L)
    (q : Fin (L + 1) → V) (hqinj : Function.Injective q)
    (hq0 : q 0 = a) (hqlast : q (Fin.last L) = v)
    (hqadj : ∀ j : Fin L, G.Adj (q j.castSucc) (q j.succ))
    (hnotu : ∀ j, q j ≠ u) :
    HasPath G u v (L + 1) := by
  let _ := hp
  let g : Fin (L + 1 + 1) → V := fun t =>
    if h0 : t.val = 0 then u else q ⟨t.val - 1, by omega⟩
  have hg0 : g 0 = u := by dsimp only [g]; rw [dif_pos (by simp)]
  have hglast : g (Fin.last (L + 1)) = v := by
    dsimp only [g]; rw [dif_neg (by simp [Fin.last])]
    have heq : (⟨(Fin.last (L + 1)).val - 1, by omega⟩ : Fin (L + 1)) = Fin.last L :=
      Fin.ext (by simp [Fin.last])
    rw [heq]; exact hqlast
  rw [← hg0, ← hglast]
  apply hasPath_of_fin_adj g
  · intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    dsimp only [g] at hxy
    split_ifs at hxy with hx0 hy0 hy0'
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hnotu _)
    · exact absurd hxy (hnotu _)
    · have := Fin.mk.inj (hqinj hxy); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    dsimp only [g]
    by_cases ht0 : t.val = 0
    · rw [dif_pos (by simp [ht0]), dif_neg (by simp [Fin.succ])]
      have heq : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (L + 1)) = 0 := Fin.ext (by simp [Fin.succ, ht0])
      rw [heq, hq0]; exact hua
    · rw [dif_neg (by simp [ht0]), dif_neg (by simp [Fin.succ])]
      have heq1 : (⟨t.castSucc.val - 1, by simp⟩ : Fin (L + 1)) =
          (⟨t.val - 1, by omega⟩ : Fin L).castSucc := Fin.ext (by simp)
      have heq2 : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (L + 1)) =
          (⟨t.val - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp [Fin.succ]; omega)
      rw [heq1, heq2]; exact hqadj ⟨t.val - 1, by omega⟩

/-- Helper: degree of `x ∈ S` in `G.induce S` equals `(G.neighborFinset x ∩ S).card`. -/
theorem card_subtype_mem_finset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card {x : V // x ∈ (S : Set V)} = S.card := by
  simp [Fintype.card_coe]

theorem degree_induce_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] (x : {v : V // v ∈ (S : Set V)}) :
    (G.induce (S : Set V)).degree x = (G.neighborFinset x.val ∩ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hy, y.2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro y hy
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
    refine ⟨⟨y, hy.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hy.1, rfl⟩

/- ### Section 3: Williamson (1977) Panconnectivity Theorem -/

/-- Williamson theorem (1977): Every finite simple graph `G` of order `n >= 4` with
minimum degree `delta(G) >= (n + 1) / 2 + 1` (i.e. `>= (n + 2) / 2`) is panconnected:
for every `u != v` and every `L` with `2 <= L <= n - 1`, `HasPath G u v L`. -/
theorem williamson_panconnected :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 4 ≤ n →
      (∀ v : V, (n + 1) / 2 + 1 ≤ G.degree v) →
      ∀ u v : V, u ≠ v → ∀ L : ℕ, 2 ≤ L → L ≤ n - 1 → HasPath G u v L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hn hdeg u v huv
    -- Helper: length 2
    have hL2 : HasPath G u v 2 := by
      have hu := hdeg u
      have hv := hdeg v
      have hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisj := Finset.disjoint_iff_inter_eq_empty.mpr hempty
        have hsum := Finset.card_union_of_disjoint hdisj
        have hle : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ n := by
          calc (G.neighborFinset u ∪ G.neighborFinset v).card ≤ (Finset.univ : Finset V).card :=
              Finset.card_le_univ _
            _ = n := by simp [hcard]
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hsum
        omega
      obtain ⟨w, hw⟩ := hinter
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      have hwu : w ≠ u := (G.ne_of_adj hw.1).symm
      have hwv : w ≠ v := (G.ne_of_adj hw.2).symm
      let f : Fin 3 → V := ![u, w, v]
      have hf0 : f 0 = u := rfl
      have hf2 : f (Fin.last 2) = v := rfl
      rw [← hf0, ← hf2]
      apply hasPath_of_fin_adj f
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
        · exact absurd hab hwu.symm
        · exact absurd hab huv
        · exact absurd hab hwu
        · exact absurd hab hwv
        · exact absurd hab huv.symm
        · exact absurd hab hwv.symm
      · intro i; fin_cases i
        · exact hw.1
        · exact hw.2.symm
    -- Helper: length 3
    have hL3 : HasPath G u v 3 := by
      have hu := hdeg u
      have hne_x : ((G.neighborFinset u).erase v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have h1 : (G.neighborFinset u).card - 1 ≤ ((G.neighborFinset u).erase v).card :=
          Finset.pred_card_le_card_erase
        rw [hempty, Finset.card_empty, SimpleGraph.card_neighborFinset_eq_degree] at h1
        omega
      obtain ⟨x, hx⟩ := hne_x
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
      have hxu : x ≠ u := (G.ne_of_adj hx.2).symm
      have hxv : x ≠ v := hx.1
      have hxdeg := hdeg x
      have hvdeg := hdeg v
      have hinter : ((G.neighborFinset x ∩ G.neighborFinset v).erase u).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hcard_inter : (G.neighborFinset x ∩ G.neighborFinset v).card ≤ 1 := by
          have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset x ∩ G.neighborFinset v) (a := u)
          rw [hempty, Finset.card_empty] at h1; omega
        have hiu := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset v)
        have hle : (G.neighborFinset x ∪ G.neighborFinset v).card ≤ n := by
          calc (G.neighborFinset x ∪ G.neighborFinset v).card ≤ (Finset.univ : Finset V).card :=
              Finset.card_le_univ _
            _ = n := by simp [hcard]
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hiu
        omega
      obtain ⟨y, hy⟩ := hinter
      rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_neighborFinset] at hy
      have hyu : y ≠ u := hy.1
      have hyx : y ≠ x := (G.ne_of_adj hy.2.1).symm
      have hyv : y ≠ v := (G.ne_of_adj hy.2.2).symm
      let f : Fin 4 → V := ![u, x, y, v]
      have hf0 : f 0 = u := rfl
      have hf3 : f (Fin.last 3) = v := rfl
      rw [← hf0, ← hf3]
      apply hasPath_of_fin_adj f
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
        · exact absurd hab hxu.symm
        · exact absurd hab hyu.symm
        · exact absurd hab huv
        · exact absurd hab hxu
        · exact absurd hab hyx.symm
        · exact absurd hab hxv
        · exact absurd hab hyu
        · exact absurd hab hyx
        · exact absurd hab hyv
        · exact absurd hab huv.symm
        · exact absurd hab hxv.symm
        · exact absurd hab hyv.symm
      · intro i; fin_cases i
        · exact hx.2
        · exact hy.2.1
        · exact hy.2.2.symm
    -- Helper: length n - 1 by Ore Hamilton-connected
    have hLmax : HasPath G u v (n - 1) := by
      have := ore_hamilton_connected G (by omega) (fun x y _ _ => by
        have hx := hdeg x; have hy := hdeg y; omega) u v huv
      rwa [hcard] at this
    -- Base n = 4
    by_cases hn4 : n = 4
    · intro L hL2_le hL_le
      have hcases : L = 2 ∨ L = 3 := by omega
      rcases hcases with rfl | rfl
      · exact hL2
      · exact hL3
    -- Odd n >= 5: delete any w ∉ {u, v} and apply IH!
    by_cases hodd : Odd n
    · intro L hL2_le hL_le
      by_cases hLeq : L = n - 1
      · rw [hLeq]; exact hLmax
      have hex_w : ((Finset.univ.erase u).erase v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase u) (a := v)
        have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset V)) (a := u)
        rw [hempty, Finset.card_empty] at h1
        rw [Finset.card_univ, hcard] at h2
        omega
      obtain ⟨w, hw⟩ := hex_w
      rw [Finset.mem_erase, Finset.mem_erase] at hw
      classical
      let S : Finset V := Finset.univ.erase w
      have hScard : Fintype.card {x : V // x ∈ (S : Set V)} = n - 1 := by
        rw [card_subtype_mem_finset S]; simp [S, hcard]
      have hSdeg : ∀ x : {x : V // x ∈ (S : Set V)},
          ((n - 1) + 1) / 2 + 1 ≤ (G.induce (S : Set V)).degree x := by
        intro x
        rw [degree_induce_eq G S x]
        have hsub : (G.neighborFinset x.val).erase w ⊆ G.neighborFinset x.val ∩ S := by
          intro y hy
          rw [Finset.mem_erase] at hy
          exact Finset.mem_inter.mpr ⟨hy.2, Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ _⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset x.val) (a := w)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
        have hxdeg := hdeg x.val
        obtain ⟨k, hk⟩ := hodd
        omega
      have huS : u ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.2.1.symm, Finset.mem_univ _⟩
      have hvS : v ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.1.symm, Finset.mem_univ _⟩
      have hpS := ih (n - 1) (by omega) (G.induce (S : Set V)) hScard (by omega) hSdeg
        ⟨u, huS⟩ ⟨v, hvS⟩ (fun h => huv (congrArg Subtype.val h)) L hL2_le (by omega)
      exact hasPath_of_induce hpS
    -- Even n = 2*k >= 6
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨k, hk⟩ := heven
    have hk3 : 3 ≤ k := by omega
    -- Also length n - 2 by deleting any w ∉ {u, v} and applying Ore-HC!
    have hLn2 : HasPath G u v (n - 2) := by
      have hex_w : ((Finset.univ.erase u).erase v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase u) (a := v)
        have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset V)) (a := u)
        rw [hempty, Finset.card_empty] at h1
        rw [Finset.card_univ, hcard] at h2
        omega
      obtain ⟨w, hw⟩ := hex_w
      rw [Finset.mem_erase, Finset.mem_erase] at hw
      classical
      let S : Finset V := Finset.univ.erase w
      have hScard : Fintype.card {x : V // x ∈ (S : Set V)} = n - 1 := by
        rw [card_subtype_mem_finset S]; simp [S, hcard]
      have hSore : ∀ x y : {x : V // x ∈ (S : Set V)}, x ≠ y →
          ¬ (G.induce (S : Set V)).Adj x y →
          Fintype.card {x : V // x ∈ (S : Set V)} + 1 ≤
            (G.induce (S : Set V)).degree x + (G.induce (S : Set V)).degree y := by
        intro x y _ _
        rw [hScard, degree_induce_eq G S x, degree_induce_eq G S y]
        have hsub1 : (G.neighborFinset x.val).erase w ⊆ G.neighborFinset x.val ∩ S := by
          intro z hz; rw [Finset.mem_erase] at hz
          exact Finset.mem_inter.mpr ⟨hz.2, Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩⟩
        have hsub2 : (G.neighborFinset y.val).erase w ⊆ G.neighborFinset y.val ∩ S := by
          intro z hz; rw [Finset.mem_erase] at hz
          exact Finset.mem_inter.mpr ⟨hz.2, Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩⟩
        have h1 := (Finset.pred_card_le_card_erase (s := G.neighborFinset x.val) (a := w)).trans
          (Finset.card_le_card hsub1)
        have h2 := (Finset.pred_card_le_card_erase (s := G.neighborFinset y.val) (a := w)).trans
          (Finset.card_le_card hsub2)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2
        have hxdeg := hdeg x.val; have hydeg := hdeg y.val
        omega
      have huS : u ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.2.1.symm, Finset.mem_univ _⟩
      have hvS : v ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.1.symm, Finset.mem_univ _⟩
      have hpS := ore_hamilton_connected (G.induce (S : Set V)) (by rw [hScard]; omega) hSore
        ⟨u, huS⟩ ⟨v, hvS⟩ (fun h => huv (congrArg Subtype.val h))
      rw [hScard, show n - 1 - 1 = n - 2 by omega] at hpS
      exact hasPath_of_induce hpS
    -- Upward induction on L from 2 to n - 1!
    intro L hL2_le hL_le
    induction L with
    | zero => omega
    | succ L' ihL =>
      set L := L' + 1
      by_cases hL_small : L = 2
      · rw [hL_small]; exact hL2
      by_cases hL_3 : L = 3
      · rw [hL_3]; exact hL3
      by_cases hL_top : L = n - 1
      · rw [hL_top]; exact hLmax
      by_cases hL_n2 : L = n - 2
      · rw [hL_n2]; exact hLn2
      -- Now 4 <= L <= n - 3 (so k >= 4, n >= 8)
      have hL4 : 4 ≤ L := by omega
      have hL_hi : L ≤ n - 3 := by omega
      have hprev : HasPath G u v (L - 1) := ihL (by omega) (by omega)
      obtain ⟨f0, hf0inj, hf0u, hf0v, hf0adj⟩ := exists_fin_of_hasPath hprev
      let f : Fin L → V := fun i => f0 ⟨i.val, by omega⟩
      have hfinj : Function.Injective f := fun a b hab => Fin.ext (Fin.mk.inj (hf0inj hab))
      have hfu : f ⟨0, by omega⟩ = u := hf0u
      have hfv : f ⟨L - 1, by omega⟩ = v := by
        dsimp only [f]
        have heq : (⟨L - 1, by omega⟩ : Fin (L - 1 + 1)) = Fin.last (L - 1) :=
          Fin.ext (by simp [Fin.last])
        rw [heq]; exact hf0v
      have hfadj : ∀ j : Fin (L - 1), G.Adj (f ⟨j.val, by omega⟩) (f ⟨j.val + 1, by omega⟩) :=
        fun j => hf0adj j
      -- Suppose for contradiction ¬ HasPath G u v L
      by_contra hnoL
      let Pset : Finset V := Finset.univ.image f
      let R : Finset V := Finset.univ \ Pset
      have hPcard : Pset.card = L := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      have hRcard : R.card = n - L := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hPcard]
      set r := n - L
      have hr3 : 3 ≤ r := by omega
      have hPR_disj : ∀ z ∈ R, ∀ i : Fin L, z ≠ f i := by
        intro z hz i heq
        have hznot : z ∉ Pset := (Finset.mem_sdiff.mp hz).2
        exact hznot (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
      -- Helper: indices on P adjacent to z
      let NP : V → Finset ℕ := fun z =>
        (Finset.range L).filter (fun i => ∃ hi : i < L, G.Adj z (f ⟨i, hi⟩))
      have hNP_card : ∀ z : V, (NP z).card = (G.neighborFinset z ∩ Pset).card := by
        intro z
        apply Finset.card_bij (fun i hi =>
          let hlt : i < L := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          f ⟨i, hlt⟩)
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          obtain ⟨hlt, hadj⟩ := hi.2
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj,
            Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
        · intro a _ b _ h; exact Fin.mk.inj (hfinj h)
        · intro y hy
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy.2
          refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ⟨i.isLt, hy.1⟩⟩, by simp⟩
      have hdeg_split : ∀ z : V, G.degree z = (NP z).card + (G.neighborFinset z ∩ R).card := by
        intro z
        rw [hNP_card z, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hpart : G.neighborFinset z = (G.neighborFinset z ∩ Pset) ∪ (G.neighborFinset z ∩ R) := by
          ext y; simp only [R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
            true_and]; tauto
        have hdisj : Disjoint (G.neighborFinset z ∩ Pset) (G.neighborFinset z ∩ R) := by
          rw [Finset.disjoint_left]; intro y h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
        exact (congrArg Finset.card hpart).trans (Finset.card_union_of_disjoint hdisj)
      -- Step 1: No z ∈ R has two consecutive neighbors on P!
      have hNP_ind : ∀ z ∈ R, ∀ i ∈ NP z, i + 1 ∉ NP z := by
        intro z hz i hi hi1
        rw [Finset.mem_filter, Finset.mem_range] at hi hi1
        obtain ⟨hi_lt, hadj1⟩ := hi.2
        obtain ⟨hi1_lt, hadj2⟩ := hi1.2
        apply hnoL
        exact hasPath_replace_subpath (by omega) f hfinj hfu hfv hfadj
          (fun _ : Fin 1 => z) (fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega))
          (fun _ b => hPR_disj z hz b) i hi1_lt hadj1.symm hadj2 (fun j => Fin.elim0 j)
      have hNP_le : ∀ z ∈ R, (NP z).card ≤ (L + 1) / 2 := by
        intro z hz
        have hsub : NP z ⊆ Finset.Ico 0 L := by
          intro i hi; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩
        have h1 := indep_interval_card_le L 0 L (NP z) (by omega) hsub (hNP_ind z hz)
        simpa using h1
      -- Helper: if a, b ∈ R have a path of length s inside R, then NP a and NP b forbid |x - y| = s + 1!
      have hforb_path : ∀ {s : ℕ} {a b : V} (ha : a ∈ R) (hb : b ∈ R),
          HasPath (G.induce (R : Set V)) ⟨a, ha⟩ ⟨b, hb⟩ s →
          ∀ x ∈ NP a, ∀ y ∈ NP b, Int.natAbs ((x : ℤ) - y) ≠ s + 1 := by
        intro s a b ha hb hp x hx y hy habs
        rw [Finset.mem_filter, Finset.mem_range] at hx hy
        obtain ⟨hx_lt, hax⟩ := hx.2
        obtain ⟨hy_lt, hby⟩ := hy.2
        obtain ⟨q0, hq0inj, hq0a, hq0b, hq0adj⟩ := exists_fin_of_hasPath hp
        apply hnoL
        by_cases hxy : x ≤ y
        · have hyx : y = x + s + 1 := by omega
          exact hasPath_replace_subpath (by omega) f hfinj hfu hfv hfadj
            (fun j => (q0 j).val) (Subtype.val_injective.comp hq0inj)
            (fun j t => hPR_disj (q0 j).val (q0 j).2 t)
            x (by omega) (by have h0 : (⟨0, by omega⟩ : Fin (s + 1)) = 0 := rfl; rw [h0, hq0a]; exact hax.symm)
            (by
              have hql : (q0 ⟨s, by omega⟩).val = b := by
                have : (⟨s, by omega⟩ : Fin (s + 1)) = Fin.last s := Fin.ext (by simp [Fin.last])
                rw [this, hq0b]
              rw [hql]
              have : (⟨x + s + 1, by omega⟩ : Fin L) = ⟨y, hy_lt⟩ := Fin.ext (by dsimp; omega)
              rw [this]; exact hby)
            (fun j => hq0adj j)
        · have hxy' : x = y + s + 1 := by omega
          -- Reverse q0 to go from b to a!
          let qrev : Fin (s + 1) → V := fun j => (q0 ⟨s - j.val, by omega⟩).val
          have hqrev_inj : Function.Injective qrev := fun i1 i2 heq => by
            have h1 := Fin.mk.inj (hq0inj (Subtype.ext heq))
            have hi1 := i1.isLt; have hi2 := i2.isLt
            exact Fin.ext (by omega)
          exact hasPath_replace_subpath (by omega) f hfinj hfu hfv hfadj
            qrev hqrev_inj (fun j t => hPR_disj (q0 _).val (q0 _).2 t)
            y (by omega)
            (by
              dsimp only [qrev]
              have : (⟨s - 0, by omega⟩ : Fin (s + 1)) = Fin.last s := Fin.ext (by simp [Fin.last])
              rw [this, hq0b]; exact hby.symm)
            (by
              dsimp only [qrev]
              have h0 : (⟨s - s, by omega⟩ : Fin (s + 1)) = 0 := Fin.ext (by simp)
              rw [h0, hq0a]
              have : (⟨y + s + 1, by omega⟩ : Fin L) = ⟨x, hx_lt⟩ := Fin.ext (by dsimp; omega)
              rw [this]; exact hax)
            (fun j => by
              have hj := j.isLt
              dsimp only [qrev]
              have h1 : (⟨s - j.val, by omega⟩ : Fin (s + 1)) =
                  (⟨s - (j.val + 1), by omega⟩ : Fin s).succ := Fin.ext (by simp; omega)
              have h2 : (⟨s - (j.val + 1), by omega⟩ : Fin (s + 1)) =
                  (⟨s - (j.val + 1), by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
              rw [h1, h2]
              exact (hq0adj ⟨s - (j.val + 1), by omega⟩).symm)
      -- Helper: given a subset T ⊆ R of size t >= 4 satisfying Williamson hypothesis,
      -- if L <= k + 1? Better: split on (1) L <= k vs (2) k + 1 <= L, and Even L vs Odd L!
      -- Helper: panconnected subset T ⊆ R (card t >= 4, min deg >= (t+1)/2 + 1) + forbidden-shift kill when r_T >= 3 and L >= t + 1
      -- Clean reusable killer for Subcase 2: given T ⊆ R with 3 <= t <= L - 1,
      -- if G[T] has an edge a ~ b AND all paths of lengths 2..t-1 between a, b,
      -- then (NP a).card + (NP b).card <= L - t + 2!
      have hshift_bound : ∀ (T : Finset V) (hTR : T ⊆ R) (hT3 : 3 ≤ T.card) (hTL : T.card + 1 ≤ L)
          (a b : V) (ha : a ∈ T) (hb : b ∈ T) (hab : G.Adj a b)
          (hpan : ∀ s : ℕ, 2 ≤ s → s ≤ T.card - 1 →
            HasPath (G.induce (T : Set V)) ⟨a, ha⟩ ⟨b, hb⟩ s)
          (ha_ne : (NP a).Nonempty) (hb_ne : (NP b).Nonempty),
          (NP a).card + (NP b).card ≤ L - T.card + 2 := by
        intro T hTR hT3 hTL a b ha hb hab hpan ha_ne hb_ne
        apply forbidden_shift_sum_le hT3 hTL (NP a) (NP b)
          (Finset.filter_subset _ _) (Finset.filter_subset _ _) ha_ne hb_ne
          (hNP_ind a (hTR ha)) (hNP_ind b (hTR hb))
        intro x hx y hy ⟨hge2, hleT⟩
        set s := Int.natAbs ((x : ℤ) - y) - 1
        have hs1 : 1 ≤ s := by omega
        have hsT : s ≤ T.card - 1 := by omega
        have hpathR : HasPath (G.induce (R : Set V)) ⟨a, hTR ha⟩ ⟨b, hTR hb⟩ s := by
          by_cases hs_eq1 : s = 1
          · rw [hs_eq1]
            let g : Fin 2 → {v : V // v ∈ (R : Set V)} := ![⟨a, hTR ha⟩, ⟨b, hTR hb⟩]
            have hg0 : g 0 = ⟨a, hTR ha⟩ := rfl
            have hg1 : g (Fin.last 1) = ⟨b, hTR hb⟩ := rfl
            rw [← hg0, ← hg1]
            apply hasPath_of_fin_adj g
            · intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
              · exact absurd hij (G.ne_of_adj hab)
              · exact absurd hij (G.ne_of_adj hab).symm
            · intro i; fin_cases i; exact hab
          · have hpT := hpan s (by omega) hsT
            obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpT
            let qR : Fin (s + 1) → {v : V // v ∈ (R : Set V)} := fun j => ⟨(q j).val, hTR (q j).2⟩
            have hqR0 : qR 0 = ⟨a, hTR ha⟩ := Subtype.ext (congrArg (Subtype.val : {v : V // v ∈ (T : Set V)} → V) hq0)
            have hqRlast : qR (Fin.last s) = ⟨b, hTR hb⟩ := Subtype.ext (congrArg (Subtype.val : {v : V // v ∈ (T : Set V)} → V) hqlast)
            rw [← hqR0, ← hqRlast]
            exact hasPath_of_fin_adj qR (fun i j hij => hqinj (Subtype.ext (congrArg (Subtype.val : {v : V // v ∈ (R : Set V)} → V) hij))) hqadj
        exact hforb_path (hTR ha) (hTR hb) hpathR x hx y hy (by omega)
      -- Helper: lower bound on (NP z).card for z ∈ R: (NP z).card >= (k + 1) - (r - 1) = L - k + 2
      have hNP_lb : ∀ z ∈ R, L + 2 ≤ k + (NP z).card := by
        intro z hz
        have h1 := hdeg_split z
        have h2 := hdeg z
        have h3 : (G.neighborFinset z ∩ R).card ≤ r - 1 := by
          have hsub : G.neighborFinset z ∩ R ⊆ R.erase z := by
            intro w hw
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, hw.2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hz, hRcard] at hc
          exact hc
        omega
      -- Helper: any subset T ⊆ R with 4 <= t < n and min deg >= (t+1)/2 + 1 gives contradiction
      -- if L <= k and u, v have distinct neighbors in T (wait: handle both Even L and Odd L cleanly!)
      classical
      by_cases hLeven : Even L
      · -- Case Even L = 2*a: EVERY z ∈ R has (NP z).card <= a, so G[R] satisfies Williamson IH!
        obtain ⟨a, haL⟩ := hLeven
        have hr4 : 4 ≤ r := by omega
        have hRdeg : ∀ x : {v : V // v ∈ (R : Set V)},
            (r + 1) / 2 + 1 ≤ (G.induce (R : Set V)).degree x := by
          intro x
          rw [degree_induce_eq G R x]
          have h1 := hdeg_split x.val
          have h2 := hdeg x.val
          have h3 := hNP_le x.val x.2
          omega
        have hRpan := ih r (by omega) (G.induce (R : Set V)) (by rw [card_subtype_mem_finset R, hRcard]) hr4 hRdeg
        by_cases hL_le_k : L ≤ k
        · -- Subcase 1 (Even L <= k): |N(u) ∩ R| >= 2 and |N(v) ∩ R| >= 2
          have huR : 2 ≤ (G.neighborFinset u ∩ R).card := by
            have h1 := hdeg_split u; have h2 := hdeg u
            have h3 : (NP u).card ≤ L - 1 := by
              have hsub : NP u ⊆ (Finset.range L).erase 0 := by
                intro i hi
                rw [Finset.mem_filter] at hi
                refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                have : (⟨i, hlt⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext h0
                rw [this, hfu] at hadj; exact G.ne_of_adj hadj rfl
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
              exact hc
            omega
          have hvR : 2 ≤ (G.neighborFinset v ∩ R).card := by
            have h1 := hdeg_split v; have h2 := hdeg v
            have h3 : (NP v).card ≤ L - 1 := by
              have hsub : NP v ⊆ (Finset.range L).erase (L - 1) := by
                intro i hi
                rw [Finset.mem_filter] at hi
                refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                have : (⟨i, hlt⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext h0
                rw [this, hfv] at hadj; exact G.ne_of_adj hadj rfl
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
              exact hc
            omega
          obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ R).card)
          have hvb_pos : 0 < ((G.neighborFinset v ∩ R).erase a').card := by
            have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset v ∩ R) (a := a')
            omega
          obtain ⟨b', hb'⟩ := Finset.card_pos.mp hvb_pos
          rw [Finset.mem_erase] at hb'
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha'
          have hb'2 := Finset.mem_inter.mp hb'.2
          rw [SimpleGraph.mem_neighborFinset] at hb'2
          have hpR := hRpan ⟨a', ha'.2⟩ ⟨b', hb'2.2⟩ (fun h => hb'.1 (congrArg Subtype.val h).symm)
            (L - 2) (by omega) (by omega)
          obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpR
          apply hnoL
          have hres := hasPath_extend_ends huv (fun j => (q j).val)
            (Subtype.val_injective.comp hqinj) (congrArg Subtype.val hq0) (congrArg Subtype.val hqlast)
            hqadj (fun j => hfu ▸ hPR_disj (q j).val (q j).2 ⟨0, by omega⟩)
            (fun j => hfv ▸ hPR_disj (q j).val (q j).2 ⟨L - 1, by omega⟩)
            ha'.1 hb'2.1.symm
          rwa [show L - 2 + 2 = L by omega] at hres
        · -- Subcase 2 (Even L >= k + 1): pick any edge a' ~ b' in R and apply hshift_bound!
          obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
          have hda' := hRdeg ⟨a', ha'⟩
          rw [degree_induce_eq G R ⟨a', ha'⟩] at hda'; dsimp at hda'
          obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R).card)
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
          have ha_lb := hNP_lb a' ha'
          have hb_lb := hNP_lb b' hb'.2
          have hbd := hshift_bound R (Finset.Subset.refl R) (by omega) (by omega) a' b' ha' hb'.2 hb'.1
            (fun s hs1 hs2 => hRpan ⟨a', ha'⟩ ⟨b', hb'.2⟩
              (fun h => G.ne_of_adj hb'.1 (congrArg Subtype.val h)) s hs1 (by rw [hRcard] at hs2; exact hs2))
            (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
          rw [hRcard] at hbd
          omega
      · -- Case Odd L = 2*a + 1 (L >= 5)
        have hLodd : Odd L := Nat.not_even_iff_odd.mp hLeven
        obtain ⟨a, haL⟩ := hLodd
        have ha2 : 2 ≤ a := by omega
        let S : Finset V := R.filter (fun z => (NP z).card = a + 1)
        by_cases hSempty : S = ∅
        · -- S = ∅: every z ∈ R has (NP z).card <= a!
          have hNP_le_a : ∀ z ∈ R, (NP z).card ≤ a := by
            intro z hz
            have h1 := hNP_le z hz
            have hne : (NP z).card ≠ a + 1 := by
              intro heq
              have : z ∈ S := Finset.mem_filter.mpr ⟨hz, heq⟩
              rw [hSempty] at this; exact Finset.notMem_empty z this
            omega
          have hRdeg : ∀ x : {v : V // v ∈ (R : Set V)},
              (r + 1) / 2 + 1 ≤ (G.induce (R : Set V)).degree x := by
            intro x
            rw [degree_induce_eq G R x]
            have h1 := hdeg_split x.val; have h2 := hdeg x.val; have h3 := hNP_le_a x.val x.2
            omega
          by_cases hr_eq3 : r = 3
          · -- r = 3: G[R] is K_3! Pick any edge a' ~ b' in R, third vertex c' gives length 2!
            obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
            have hda' := hRdeg ⟨a', ha'⟩
            rw [degree_induce_eq G R ⟨a', ha'⟩] at hda'; dsimp at hda'
            obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R).card)
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
            have hne_ab : a' ≠ b' := G.ne_of_adj hb'.1
            have hc_pos : 0 < ((R.erase a').erase b').card := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab.symm, hb'.2⟩),
                Finset.card_erase_of_mem ha', hRcard]; omega
            obtain ⟨c', hc'⟩ := Finset.card_pos.mp hc_pos
            rw [Finset.mem_erase, Finset.mem_erase] at hc'
            -- c' has deg >= 3 in R? Wait: (3+1)/2 + 1 = 3 > 2, IMPOSSIBLE!
            have hle2 : (G.neighborFinset a' ∩ R).card ≤ 2 := by
              have hsub : G.neighborFinset a' ∩ R ⊆ R.erase a' := by
                intro w hw; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
                exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, hw.2⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem ha', hRcard] at hc; omega
            omega
          · -- r >= 5: apply IH to G[R]!
            have hr4 : 4 ≤ r := by omega
            have hRpan := ih r (by omega) (G.induce (R : Set V)) (by rw [card_subtype_mem_finset R, hRcard]) hr4 hRdeg
            by_cases hL_le_k : L ≤ k
            · have huR : 2 ≤ (G.neighborFinset u ∩ R).card := by
                have h1 := hdeg_split u; have h2 := hdeg u
                have h3 : (NP u).card ≤ L - 1 := by
                  have hsub : NP u ⊆ (Finset.range L).erase 0 := by
                    intro i hi; rw [Finset.mem_filter] at hi
                    refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                    intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                    have : (⟨i, hlt⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext h0
                    rw [this, hfu] at hadj; exact G.ne_of_adj hadj rfl
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
                  exact hc
                omega
              have hvR : 2 ≤ (G.neighborFinset v ∩ R).card := by
                have h1 := hdeg_split v; have h2 := hdeg v
                have h3 : (NP v).card ≤ L - 1 := by
                  have hsub : NP v ⊆ (Finset.range L).erase (L - 1) := by
                    intro i hi; rw [Finset.mem_filter] at hi
                    refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                    intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                    have : (⟨i, hlt⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext h0
                    rw [this, hfv] at hadj; exact G.ne_of_adj hadj rfl
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
                  exact hc
                omega
              obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ R).card)
              have hvb_pos : 0 < ((G.neighborFinset v ∩ R).erase a').card := by
                have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset v ∩ R) (a := a')
                omega
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp hvb_pos
              rw [Finset.mem_erase] at hb'
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha'
              have hb'2 := Finset.mem_inter.mp hb'.2
              rw [SimpleGraph.mem_neighborFinset] at hb'2
              have hpR := hRpan ⟨a', ha'.2⟩ ⟨b', hb'2.2⟩ (fun h => hb'.1 (congrArg Subtype.val h).symm)
                (L - 2) (by omega) (by omega)
              obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpR
              apply hnoL
              have hres := hasPath_extend_ends huv (fun j => (q j).val)
                (Subtype.val_injective.comp hqinj) (congrArg Subtype.val hq0) (congrArg Subtype.val hqlast)
                hqadj (fun j => hfu ▸ hPR_disj (q j).val (q j).2 ⟨0, by omega⟩)
                (fun j => hfv ▸ hPR_disj (q j).val (q j).2 ⟨L - 1, by omega⟩)
                ha'.1 hb'2.1.symm
              rwa [show L - 2 + 2 = L by omega] at hres
            · obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
              have hda' := hRdeg ⟨a', ha'⟩
              rw [degree_induce_eq G R ⟨a', ha'⟩] at hda'; dsimp at hda'
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R).card)
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
              have ha_lb := hNP_lb a' ha'
              have hb_lb := hNP_lb b' hb'.2
              have hbd := hshift_bound R (Finset.Subset.refl R) (by omega) (by omega) a' b' ha' hb'.2 hb'.1
                (fun s hs1 hs2 => hRpan ⟨a', ha'⟩ ⟨b', hb'.2⟩
                  (fun h => G.ne_of_adj hb'.1 (congrArg Subtype.val h)) s hs1 (by rw [hRcard] at hs2; exact hs2))
                (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
              rw [hRcard] at hbd
              omega
        · -- S nonempty: every z ∈ S hits ALL even vertices {0, 2, ..., 2*a}, and S is independent!
          obtain ⟨z0, hz0S⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
          have hz0R : z0 ∈ R := (Finset.mem_filter.mp hz0S).1
          have hS_evens : ∀ z ∈ S, ∀ j : ℕ, j ≤ a → 2 * j ∈ NP z := by
            intro z hz
            have hzR := (Finset.mem_filter.mp hz).1
            have hzc := (Finset.mem_filter.mp hz).2
            apply indep_odd_max_evens a (NP z)
            · rw [← haL]; exact Finset.filter_subset _ _
            · exact hNP_ind z hzR
            · exact hzc
          have hS_indep : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ¬ G.Adj z₁ z₂ := by
            intro z₁ hz₁ z₂ hz₂ hadj
            have h0 := hS_evens z₁ hz₁ 0 (by omega)
            have h2 := hS_evens z₂ hz₂ 1 (by omega)
            have h1R : z₁ ∈ R := (Finset.mem_filter.mp hz₁).1
            have h2R : z₂ ∈ R := (Finset.mem_filter.mp hz₂).1
            have hpath1 : HasPath (G.induce (R : Set V)) ⟨z₁, h1R⟩ ⟨z₂, h2R⟩ 1 := by
              let g : Fin 2 → {v : V // v ∈ (R : Set V)} := ![⟨z₁, h1R⟩, ⟨z₂, h2R⟩]
              have hg0 : g 0 = ⟨z₁, h1R⟩ := rfl
              have hg1 : g (Fin.last 1) = ⟨z₂, h2R⟩ := rfl
              rw [← hg0, ← hg1]
              apply hasPath_of_fin_adj g
              · intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
                · exact absurd hij (G.ne_of_adj hadj)
                · exact absurd hij (G.ne_of_adj hadj).symm
              · intro i; fin_cases i; exact hadj
            exact hforb_path h1R h2R hpath1 0 h0 2 h2 (by decide)
          let R' : Finset V := R.erase z0
          have hR'card : R'.card = r - 1 := by
            rw [Finset.card_erase_of_mem hz0R, hRcard]
          have hR'sub : R' ⊆ R := Finset.erase_subset z0 R
          -- If r = 3: z0 has deg_R(z0) >= 2, so z0 hits some w ∈ R', and w has deg_P(w) >= k - 1 = a + 1 => w ∈ S, contradicting hS_indep!
          by_cases hr_eq3 : r = 3
          · have hdz0 : 2 ≤ (G.neighborFinset z0 ∩ R).card := by
              have h1 := hdeg_split z0; have h2 := hdeg z0; have h3 := (Finset.mem_filter.mp hz0S).2
              omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset z0 ∩ R).card)
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
            have hw_lb := hNP_lb w hw.2
            have hw_ub := hNP_le w hw.2
            have hwS : w ∈ S := Finset.mem_filter.mpr ⟨hw.2, by omega⟩
            exact hS_indep z0 hz0S w hwS hw.1
          · -- r >= 5 (odd), so r' = r - 1 >= 4 (even), and G[R'] satisfies Williamson IH!
            have hr'4 : 4 ≤ r - 1 := by omega
            have hR'deg : ∀ x : {v : V // v ∈ (R' : Set V)},
                ((r - 1) + 1) / 2 + 1 ≤ (G.induce (R' : Set V)).degree x := by
              intro x
              rw [degree_induce_eq G R' x]
              have hxR : x.val ∈ R := hR'sub x.2
              have h1 := hdeg_split x.val; have h2 := hdeg x.val
              by_cases hxS : x.val ∈ S
              · have hnxz : ¬ G.Adj x.val z0 := hS_indep x.val hxS z0 hz0S
                have heq : G.neighborFinset x.val ∩ R' = G.neighborFinset x.val ∩ R := by
                  ext y; simp only [R', Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
                  constructor
                  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
                  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_, h2⟩
                    intro hyz; subst hyz; exact hnxz h1
                rw [heq]
                have h3 := (Finset.mem_filter.mp hxS).2
                omega
              · have hNP_lt : (NP x.val).card ≤ a := by
                  have h3 := hNP_le x.val hxR
                  have hne : (NP x.val).card ≠ a + 1 := fun h => hxS (Finset.mem_filter.mpr ⟨hxR, h⟩)
                  omega
                have hsub : (G.neighborFinset x.val ∩ R).erase z0 ⊆ G.neighborFinset x.val ∩ R' := by
                  intro y hy; rw [Finset.mem_erase, Finset.mem_inter] at hy
                  exact Finset.mem_inter.mpr ⟨hy.2.1, Finset.mem_erase.mpr ⟨hy.1, hy.2.2⟩⟩
                have hc := (Finset.pred_card_le_card_erase (s := G.neighborFinset x.val ∩ R) (a := z0)).trans
                  (Finset.card_le_card hsub)
                omega
            have hR'pan := ih (r - 1) (by omega) (G.induce (R' : Set V))
              (by rw [card_subtype_mem_finset R', hR'card]) hr'4 hR'deg
            by_cases hL_le_k : L ≤ k
            · -- Subcase 1 (Odd L <= k, S ≠ ∅): u - z0 - a' - (len L-3 in R') - b' - v!
              have hz0u : G.Adj u z0 := by
                have h0 := hS_evens z0 hz0S 0 (by omega)
                rw [Finset.mem_filter] at h0
                obtain ⟨hlt, hadj⟩ := h0.2
                have : (⟨0, hlt⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext rfl
                rw [this, hfu] at hadj; exact hadj.symm
              have hvR' : 1 ≤ (G.neighborFinset v ∩ R').card := by
                have h1 := hdeg_split v; have h2 := hdeg v
                have h3 : (NP v).card ≤ L - 1 := by
                  have hsub : NP v ⊆ (Finset.range L).erase (L - 1) := by
                    intro i hi; rw [Finset.mem_filter] at hi
                    refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                    intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                    have : (⟨i, hlt⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext h0
                    rw [this, hfv] at hadj; exact G.ne_of_adj hadj rfl
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
                  exact hc
                have hsub : (G.neighborFinset v ∩ R).erase z0 ⊆ G.neighborFinset v ∩ R' := by
                  intro y hy; rw [Finset.mem_erase, Finset.mem_inter] at hy
                  exact Finset.mem_inter.mpr ⟨hy.2.1, Finset.mem_erase.mpr ⟨hy.1, hy.2.2⟩⟩
                have hc := (Finset.pred_card_le_card_erase (s := G.neighborFinset v ∩ R) (a := z0)).trans
                  (Finset.card_le_card hsub)
                omega
              have hz0R' : 2 ≤ (G.neighborFinset z0 ∩ R').card := by
                have h1 := hdeg_split z0; have h2 := hdeg z0; have h3 := (Finset.mem_filter.mp hz0S).2
                have heq : G.neighborFinset z0 ∩ R' = G.neighborFinset z0 ∩ R := by
                  ext y; simp only [R', Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
                  constructor
                  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
                  · rintro ⟨h1, h2⟩; exact ⟨h1, (G.ne_of_adj h1).symm, h2⟩
                rw [heq]; omega
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ R').card)
              have ha_pos : 0 < ((G.neighborFinset z0 ∩ R').erase b').card := by
                have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset z0 ∩ R') (a := b')
                omega
              obtain ⟨a', ha'⟩ := Finset.card_pos.mp ha_pos
              rw [Finset.mem_erase] at ha'
              have ha'2 := Finset.mem_inter.mp ha'.2
              rw [SimpleGraph.mem_neighborFinset] at ha'2
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
              have hpR' := hR'pan ⟨a', ha'2.2⟩ ⟨b', hb'.2⟩ (fun h => ha'.1 (congrArg Subtype.val h))
                (L - 3) (by omega) (by omega)
              obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpR'
              -- Directly check all vertices of z0 :: q are in R (hence ≠ u and ≠ v)!
              let qz : Fin (L - 2 + 1) → V := fun t =>
                if h0 : t.val = 0 then z0 else (q ⟨t.val - 1, by omega⟩).val
              have hqz_inR : ∀ t, qz t ∈ R := by
                intro t; dsimp only [qz]; split_ifs
                · exact hz0R
                · exact hR'sub (q _).2
              have hqz_inj : Function.Injective qz := by
                intro x y hxy
                have hx := x.isLt; have hy := y.isLt
                dsimp only [qz] at hxy
                split_ifs at hxy with hx0 hy0 hy0'
                · exact Fin.ext (by omega)
                · exact absurd hxy.symm (Finset.mem_erase.mp (q _).2).1
                · exact absurd hxy (Finset.mem_erase.mp (q _).2).1
                · have := Fin.mk.inj (hqinj (Subtype.ext hxy)); exact Fin.ext (by omega)
              have hqz_adj : ∀ t : Fin (L - 2), G.Adj (qz t.castSucc) (qz t.succ) := by
                intro t; have ht := t.isLt; dsimp only [qz]
                by_cases ht0 : t.val = 0
                · rw [dif_pos (by simp [ht0]), dif_neg (by simp [Fin.succ])]
                  have heq : (⟨t.succ.val - 1, by omega⟩ : Fin (L - 3 + 1)) = 0 :=
                    Fin.ext (by simp [Fin.succ, ht0])
                  rw [heq, congrArg Subtype.val hq0]; exact ha'2.1
                · rw [dif_neg (by simp [ht0]), dif_neg (by simp [Fin.succ])]
                  have heq1 : (⟨t.castSucc.val - 1, by omega⟩ : Fin (L - 3 + 1)) =
                      (⟨t.val - 1, by omega⟩ : Fin (L - 3)).castSucc := Fin.ext (by simp)
                  have heq2 : (⟨t.succ.val - 1, by omega⟩ : Fin (L - 3 + 1)) =
                      (⟨t.val - 1, by omega⟩ : Fin (L - 3)).succ := Fin.ext (by simp; omega)
                  rw [heq1, heq2]; exact hqadj ⟨t.val - 1, by omega⟩
              apply hnoL
              have hres := hasPath_extend_ends huv qz hqz_inj
                (by dsimp only [qz]; rw [dif_pos (by simp)])
                (by
                  dsimp only [qz]; rw [dif_neg (by simp [Fin.last]; omega)]
                  have heq : (⟨(Fin.last (L - 2)).val - 1, by omega⟩ : Fin (L - 3 + 1)) =
                      Fin.last (L - 3) := Fin.ext (by simp [Fin.last]; omega)
                  rw [heq, congrArg Subtype.val hqlast])
                hqz_adj
                (fun j => hfu ▸ hPR_disj (qz j) (hqz_inR j) ⟨0, by omega⟩)
                (fun j => hfv ▸ hPR_disj (qz j) (hqz_inR j) ⟨L - 1, by omega⟩)
                hz0u hb'.1.symm
              rwa [show L - 2 + 2 = L by omega] at hres
            · -- Subcase 2 (Odd L >= k + 1, S ≠ ∅, r >= 5): pick edge a' ~ b' in R' and apply hshift_bound with T = R'!
              obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R'.card)
              have hda' := hR'deg ⟨a', ha'⟩
              rw [degree_induce_eq G R' ⟨a', ha'⟩] at hda'; dsimp at hda'
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R').card)
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
              have ha_lb := hNP_lb a' (hR'sub ha')
              have hb_lb := hNP_lb b' (hR'sub hb'.2)
              have hbd := hshift_bound R' hR'sub (by omega) (by omega) a' b' ha' hb'.2 hb'.1
                (fun s hs1 hs2 => hR'pan ⟨a', ha'⟩ ⟨b', hb'.2⟩
                  (fun h => G.ne_of_adj hb'.1 (congrArg Subtype.val h)) s hs1 (by rw [hR'card] at hs2; exact hs2))
                (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
              rw [hR'card] at hbd
              omega

end GraphLib

namespace GraphLib

open SimpleGraph Finset

/- ### Section 1: Cyclic Shift Helpers on `Fin L` -/

/-- For any nonempty subset `B ⊆ Fin L` and `t >= 1`, the union of `t` consecutive shifts
`{x + s | x ∈ B, 0 <= s < t}` has cardinality at least `min L (B.card + t - 1)`. -/
theorem card_shift_union_ge {L : ℕ} [NeZero L] (hL : 2 ≤ L) (B : Finset (Fin L)) (hBne : B.Nonempty) :
    ∀ t : ℕ, 1 ≤ t →
      min L (B.card + t - 1) ≤
        ((Finset.univ : Finset (Fin L)).filter (fun y => ∃ s : ℕ, s < t ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)).card := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _
    by_cases ht0 : t = 0
    · subst ht0
      have hsub : B ⊆ (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < 0 + 1 ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B) := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, 0, Nat.zero_lt_one, ?_⟩
        have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
        rw [h0, sub_zero]; exact hy
      have hcard_le := Finset.card_le_card hsub
      omega
    · set S := (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < t ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
      set S' := (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < t + 1 ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
      have hSS' : S ⊆ S' := by
        intro y hy; rw [Finset.mem_filter] at hy ⊢
        obtain ⟨_, s, hs, hB⟩ := hy
        exact ⟨Finset.mem_univ y, s, by omega, hB⟩
      have hih := ih (by omega)
      by_cases hfull : S.card = L
      · have hle := Finset.card_le_card hSS'; omega
      · -- Since S is nonempty and S != univ, there exists x ∈ S with x + 1 ∉ S!
        have hSne : S.Nonempty := by
          obtain ⟨b, hb⟩ := hBne
          refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, 0, by omega, ?_⟩⟩
          have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
          rw [h0, sub_zero]; exact hb
        have hex_step : ∃ x ∈ S, x + 1 ∉ S := by
          by_contra hall; push Not at hall
          obtain ⟨x0, hx0⟩ := hSne
          have hreach : ∀ k : ℕ, x0 + ⟨k % L, Nat.mod_lt k (by omega)⟩ ∈ S := by
            intro k
            induction k with
            | zero =>
              have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
              rw [h0, add_zero]; exact hx0
            | succ k ihk =>
              have hstep : x0 + ⟨(k + 1) % L, Nat.mod_lt (k + 1) (by omega)⟩ =
                  (x0 + ⟨k % L, Nat.mod_lt k (by omega)⟩) + 1 := by
                rw [add_assoc]; congr 1
                have hmod := fin_val_add_one hL ⟨k % L, Nat.mod_lt k (by omega)⟩
                apply Fin.ext
                by_cases hlt : k % L + 1 < L
                · rw [hmod, if_pos hlt]; dsimp
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
                  exact Nat.mod_eq_of_lt hlt
                · rw [hmod, if_neg hlt]; dsimp
                  have heq : k % L + 1 = L := by have := Nat.mod_lt k (by omega : 0 < L); omega
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), heq, Nat.mod_self]
              rw [hstep]; exact hall _ ihk
          have hall_in : (Finset.univ : Finset (Fin L)) ⊆ S := by
            intro y _
            have hmk : (⟨(y - x0).val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = y - x0 :=
              Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (y - x0).isLt)
            have hy : y = x0 + ⟨(y - x0).val % L, Nat.mod_lt _ (by omega)⟩ := by
              rw [hmk, add_sub_cancel]
            rw [hy]; exact hreach (y - x0).val
          have hcard := Finset.card_le_card hall_in
          have hle_L := Finset.card_le_card (Finset.subset_univ S)
          rw [Finset.card_univ, Fintype.card_fin] at hcard hle_L; omega
        obtain ⟨x, hxS, hx1nS⟩ := hex_step
        -- Show x + 1 ∈ S'!
        have hx1S' : x + 1 ∈ S' := by
          rw [Finset.mem_filter] at hxS
          obtain ⟨_, s, hs, hB⟩ := hxS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s + 1, by omega, ?_⟩
          have heq : (x + 1) - ⟨(s + 1) % L, Nat.mod_lt (s + 1) (by omega)⟩ =
              x - ⟨s % L, Nat.mod_lt s (by omega)⟩ := by
            have hstep : (⟨(s + 1) % L, Nat.mod_lt (s + 1) (by omega)⟩ : Fin L) =
                ⟨s % L, Nat.mod_lt s (by omega)⟩ + 1 := by
              have hmod := fin_val_add_one hL ⟨s % L, Nat.mod_lt s (by omega)⟩
              apply Fin.ext
              by_cases hlt : s % L + 1 < L
              · rw [hmod, if_pos hlt]; dsimp
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
                exact Nat.mod_eq_of_lt hlt
              · rw [hmod, if_neg hlt]; dsimp
                have heq' : s % L + 1 = L := by have := Nat.mod_lt s (by omega : 0 < L); omega
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), heq', Nat.mod_self]
            rw [hstep]; abel
          rw [heq]; exact hB
        have hlt : S.card < S'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hSS', fun h => hx1nS (h ▸ hx1S')⟩)
        omega

end GraphLib


/-
# Lemma 5: Williamson Panconnected Cross-Edge Bound (`OddWillCross.lean`)

Proves that for any Williamson panconnected subset `H0` of order `t` (`d + 6 <= t <= 2*k`)
disjoint from an odd cycle `O` of length `L = 2*k + 1 + d` (`2 <= d <= 12`) in a `C_{2k+1}`-free
graph `G`:
  `3 * e(H0, O) <= t * (L - t + d + 7) + 3 * L`.
-/

namespace OddWillCross

open SimpleGraph Finset

private lemma cycle_of_path_and_arc {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L n l r : ℕ} [NeZero L] [NeZero n]
    (hL3 : 3 ≤ L) (hn3 : 3 ≤ n) (hr_lo : 2 ≤ r) (hr_hi : r ≤ L - 2)
    (hn_eq : l + 2 + (L - r) = n)
    {f : Fin L → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    {H0 : Finset V} (hdisj : ∀ u ∈ H0, ∀ i : Fin L, u ≠ f i)
    {u v : ↑H0} (hp : GraphLib.HasPath (G.induce (H0 : Set V)) u v l)
    {x y : Fin L} (hy_eq : y = x + ⟨r, by omega⟩)
    (hux : G.Adj u.val (f x)) (hvy : G.Adj v.val (f y)) :
    cycleGraph n ⊑ G := by
  obtain ⟨p, hpath, hplen⟩ := hp
  have hsup_len : p.support.length = l + 1 := by rw [SimpleGraph.Walk.length_support, hplen]
  let g : Fin n → V := fun i =>
    if h : i.val < l + 1 then
      (p.support[i.val]'(by omega)).val
    else
      f (y + ⟨i.val - (l + 1), by omega⟩)
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < l + 1 <;> by_cases hb : b.val < l + 1
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have hsub : p.support[a.val]'(by omega) = p.support[b.val]'(by omega) := Subtype.ext hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hpath.support_nodup).mp hsub)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab (hdisj _ (p.support[a.val]'(by omega)).2 _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab.symm (hdisj _ (p.support[b.val]'(by omega)).2 _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have heq := add_left_cancel (hfinj hab)
      have hv := congrArg Fin.val heq
      simp only at hv
      exact Fin.ext (by omega)
  have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := by
    intro i
    have hi := i.isLt
    have hsucc : (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 :=
      GraphLib.fin_val_add_one (by omega) i
    by_cases h1 : i.val < l
    · have h1' : i.val < l + 1 := by omega
      have h2' : (i + 1).val < l + 1 := by rw [hsucc]; split_ifs <;> omega
      have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc]; split_ifs <;> omega
      simp only [g, h1', h2', ↓reduceDIte]
      have hstep := (List.isChain_iff_getElem.mp p.isChain_adj_support) i.val (by omega)
      have heq2 : p.support[(i + 1).val]'(by omega) = p.support[i.val + 1]'(by omega) := by
        simp only [hval2]
      rw [heq2]; exact hstep
    · by_cases h2 : i.val = l
      · have h1' : i.val < l + 1 := by omega
        have h2' : ¬ (i + 1).val < l + 1 := by rw [hsucc]; split_ifs <;> omega
        have hval2 : (i + 1).val = l + 1 := by rw [hsucc]; split_ifs <;> omega
        simp only [g, h1', h2', ↓reduceDIte]
        have hlast : p.support[i.val]'(by omega) = v := by
          have := SimpleGraph.Walk.getLast_support p
          rw [List.getLast_eq_getElem] at this
          convert this using 2; omega
        have hzero : (⟨(i + 1).val - (l + 1), by omega⟩ : Fin L) = 0 := Fin.ext (by simp [hval2])
        rw [hlast, hzero, add_zero]
        exact hvy
      · by_cases h3 : i.val + 1 < n
        · have h1' : ¬ i.val < l + 1 := by omega
          have h2' : ¬ (i + 1).val < l + 1 := by rw [hsucc, if_pos h3]; omega
          have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos h3]
          simp only [g, h1', h2', ↓reduceDIte]
          have hstep : y + ⟨(i + 1).val - (l + 1), by omega⟩ =
              (y + ⟨i.val - (l + 1), by omega⟩) + 1 := by
            rw [add_assoc]; congr 1
            apply Fin.ext; symm
            rw [GraphLib.fin_val_add_one (by omega)]
            change (if i.val - (l + 1) + 1 < L then i.val - (l + 1) + 1 else 0) = (i + 1).val - (l + 1)
            split_ifs <;> omega
          rw [hstep]
          exact hcyc _
        · have hi_last : i.val = n - 1 := by omega
          have h1' : ¬ i.val < l + 1 := by omega
          have hval2 : (i + 1).val = 0 := by rw [hsucc, if_neg h3]
          have h2' : (i + 1).val < l + 1 := by omega
          simp only [g, h1', h2', ↓reduceDIte]
          have hhead : p.support[(i + 1).val]'(by omega) = u := by
            have := SimpleGraph.Walk.head_support p
            rw [List.head_eq_getElem_zero] at this
            convert this using 2
          have hil : i.val - (l + 1) < L := by omega
          have hwrap : y + ⟨i.val - (l + 1), hil⟩ = x := by
            rw [hy_eq, add_assoc]
            have hz : (⟨r, by omega⟩ : Fin L) + ⟨i.val - (l + 1), hil⟩ = 0 := by
              apply Fin.ext
              rw [Fin.val_add]
              simp only [Fin.val_zero]
              have hsum : r + (i.val - (l + 1)) = L := by omega
              rw [hsum, Nat.mod_self]
            rw [hz, add_zero]
          rw [hhead, hwrap]
          exact hux.symm
  exact GraphLib.cycleGraph_of_fin_adj hn3 g hg_inj hg_adj

private lemma single_no_gap_d2 {V : Type*} {G : SimpleGraph V}
    {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    {u : V} (hdisj : ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    {x : Fin (2 * k + 1 + d)}
    (h1 : G.Adj u (f x)) (h2 : G.Adj u (f (x + ⟨d + 2, by omega⟩))) :
    False := by
  let n := 2 * k + 1
  let L := 2 * k + 1 + d
  have : NeZero n := ⟨by omega⟩
  have : NeZero L := ⟨by omega⟩
  let y : Fin L := x + ⟨d + 2, by omega⟩
  let g : Fin n → V := fun i =>
    if h : i.val = 0 then u
    else f (y + ⟨i.val - 1, by omega⟩)
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd hab (hdisj _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd hab.symm (hdisj _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have heq := add_left_cancel (hfinj hab)
      have hv := congrArg Fin.val heq
      simp only at hv; exact Fin.ext (by omega)
  have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := by
    intro i
    have hi := i.isLt
    have hsucc : (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 :=
      GraphLib.fin_val_add_one (by omega) i
    by_cases h0 : i.val = 0
    · have hval2 : (i + 1).val = 1 := by rw [hsucc]; split_ifs <;> omega
      have h2' : ¬ (i + 1).val = 0 := by omega
      simp only [g, h0, h2', ↓reduceDIte]
      have hz : (⟨(i + 1).val - 1, by omega⟩ : Fin L) = 0 := Fin.ext (by simp [hval2])
      rw [hz, add_zero]; exact h2
    · by_cases hlt : i.val + 1 < n
      · have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos hlt]
        have h2' : ¬ (i + 1).val = 0 := by omega
        simp only [g, h0, h2', ↓reduceDIte]
        have hstep : y + ⟨(i + 1).val - 1, by omega⟩ = (y + ⟨i.val - 1, by omega⟩) + 1 := by
          have ha : (⟨(i + 1).val - 1, by omega⟩ : Fin L) = ⟨i.val - 1, by omega⟩ + 1 := by
            apply Fin.ext; symm
            rw [GraphLib.fin_val_add_one (by omega)]
            change (if i.val - 1 + 1 < L then i.val - 1 + 1 else 0) = (i + 1).val - 1
            split_ifs <;> omega
          rw [ha, ← add_assoc]
        rw [hstep]; exact hcyc _
      · have hval2 : (i + 1).val = 0 := by rw [hsucc, if_neg hlt]
        have hi1 : i.val - 1 < 2 * k + 1 + d := by omega
        simp only [g, h0, hval2, ↓reduceDIte]
        have hwrap : y + ⟨i.val - 1, hi1⟩ = x := by
          apply Fin.ext
          change (y.val + (i.val - 1)) % L = x.val
          have hyval : y.val = (x.val + (d + 2)) % L := Fin.val_add _ _
          rw [hyval, Nat.mod_add_mod, add_assoc]
          have hsum : (d + 2) + (i.val - 1) = L := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        rw [hwrap]; exact h1.symm
  exact hno (GraphLib.cycleGraph_of_fin_adj (by omega) g hg_inj hg_adj)

/-- Core asymmetric shift-union pair bound for Williamson panconnected `H0`:
for distinct `u, v ∈ H0` with nonempty neighborhoods `X, Y` on `O`:
  `2 * |X| + |Y| <= L - |H0| + d + 7`. -/
private lemma will_pair_asym_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 250 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 12)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    {H0 : Finset V} (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (ht_lo : d + 6 ≤ H0.card) (ht_hi : H0.card ≤ 2 * k)
    (hpan : ∀ u v : ↑H0, u ≠ v → ∀ l, 2 ≤ l → l ≤ H0.card - 1 →
      GraphLib.HasPath (G.induce (H0 : Set V)) u v l)
    {u v : ↑H0} (huv : u ≠ v)
    (hXne : (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u.val (f x))).Nonempty)
    (hYne : (Finset.univ.filter (fun y : Fin (2 * k + 1 + d) => G.Adj v.val (f y))).Nonempty) :
    2 * (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u.val (f x))).card +
      (Finset.univ.filter (fun y : Fin (2 * k + 1 + d) => G.Adj v.val (f y))).card ≤
      (2 * k + 1 + d) - H0.card + d + 7 := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  let X := Finset.univ.filter (fun x : Fin L => G.Adj u.val (f x))
  let Y := Finset.univ.filter (fun y : Fin L => G.Adj v.val (f y))
  let g : Fin L := ⟨d + 2, by omega⟩
  let s0 : Fin L := ⟨d + 4, by omega⟩
  have hdisj_Xg : Disjoint X (X.image (· + g)) := by
    rw [Finset.disjoint_left]
    intro z hzX hzXg
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hzXg
    exact single_no_gap_d2 (by omega) hd_lo hno hfinj hcyc (hdisj u.val u.2)
      (Finset.mem_filter.mp hxX).2 (Finset.mem_filter.mp hzX).2
  let Au := X ∪ X.image (· + g)
  have hAu_card : Au.card = 2 * X.card := by
    rw [Finset.card_union_of_disjoint hdisj_Xg, Finset.card_image_of_injective _ (add_left_injective g)]
    omega
  let B := Au.image (· + s0)
  have hB_card : B.card = 2 * X.card := by
    rw [Finset.card_image_of_injective _ (add_left_injective s0), hAu_card]
  have hBne : B.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    exact ⟨x + s0, Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, rfl⟩⟩
  let s_hi := min (H0.card - 1) (2 * k - 3)
  let T := s_hi - (d + 4) + 1
  have hT_pos : 1 ≤ T := by omega
  have hT_lo : H0.card - d - 6 ≤ T := by omega
  let U := (Finset.univ : Finset (Fin L)).filter
    (fun z => ∃ s : ℕ, s < T ∧ z - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
  have hU_ge : min L (B.card + T - 1) ≤ U.card :=
    GraphLib.card_shift_union_ge (by omega : 2 ≤ L) B hBne T hT_pos
  have hUY_disj : Disjoint U Y := by
    rw [Finset.disjoint_left]
    intro z hzU hzY
    have hvz : G.Adj v.val (f z) := (Finset.mem_filter.mp hzY).2
    obtain ⟨s, hsT, hzsB⟩ := (Finset.mem_filter.mp hzU).2
    obtain ⟨w, hwAu, hw_eq⟩ := Finset.mem_image.mp hzsB
    have hs_lt : s < L := by omega
    have hzs : z = w + s0 + ⟨s, hs_lt⟩ := by
      have hmod : (⟨s % L, Nat.mod_lt s (by omega)⟩ : Fin L) = ⟨s, hs_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hs_lt)
      rw [hmod] at hw_eq
      exact eq_add_of_sub_eq hw_eq.symm
    rcases Finset.mem_union.mp hwAu with hxX | hxXg
    · have hux : G.Adj u.val (f w) := (Finset.mem_filter.mp hxX).2
      have hr_eq : z = w + ⟨d + 4 + s, by omega⟩ := by
        rw [hzs, add_assoc]; congr 1
        apply Fin.ext; rw [Fin.val_add]; simp only [s0]; exact Nat.mod_eq_of_lt (by omega)
      have hpath := hpan u v huv (s + 2) (by omega) (by omega)
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
        hfinj hcyc hdisj hpath hr_eq hux hvz)
    · obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hxXg
      have hux : G.Adj u.val (f x) := (Finset.mem_filter.mp hxX).2
      have hs_hi1 : s + d + 4 ≤ H0.card - 1 := by dsimp only [T, s_hi] at hsT; omega
      have hs_hi2 : 2 * d + 6 + s ≤ L - 2 := by dsimp only [T, s_hi, L] at hsT ⊢; omega
      have hr_eq : z = x + ⟨2 * d + 6 + s, by omega⟩ := by
        have hlt1 : d + 4 + s < L := by omega
        have hlt2 : (d + 2) + (d + 4 + s) < L := by omega
        rw [hzs, add_assoc, add_assoc]; congr 1
        apply Fin.ext
        change (g.val + (s0.val + s) % L) % L = 2 * d + 6 + s
        simp only [g, s0]
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
      have hpath := hpan u v huv (s + d + 4) (by omega) hs_hi1
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
        hfinj hcyc hdisj hpath hr_eq hux hvz)
  have hsum_le : U.card + Y.card ≤ L := by
    have := Finset.card_le_univ (U ∪ Y)
    rw [Finset.card_union_of_disjoint hUY_disj, Fintype.card_fin] at this
    exact this
  have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr hYne
  have hU_lt : U.card < L := by omega
  have hmin_eq : min L (B.card + T - 1) = B.card + T - 1 := by
    by_cases h : L ≤ B.card + T - 1
    · rw [min_eq_left h] at hU_ge; omega
    · exact min_eq_right (by omega)
  rw [hmin_eq, hB_card] at hU_ge
  change 2 * X.card + Y.card ≤ L - H0.card + d + 7
  omega

/-- **Lemma 5 (Williamson Panconnected Cross-Edge Bound):**
For any Williamson panconnected `H0` (`d + 6 <= |H0| <= 2*k`) disjoint from odd cycle `O`
of length `L = 2*k + 1 + d` (`2 <= d <= 12`, `k >= 250`) in a `C_{2k+1}`-free graph `G`:
  `3 * e(H0, O) <= |H0| * (L - |H0| + d + 7) + 3 * L`. -/
theorem williamson_cross_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 250 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 12)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (ht_lo : d + 6 ≤ H0.card) (ht_hi : H0.card ≤ 2 * k)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card) :
    3 * ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤
      H0.card * ((2 * k + 1 + d) - H0.card + d + 7) + 3 * (2 * k + 1 + d) := by
  let L := 2 * k + 1 + d
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
  have hdegO_le : ∀ u, degO u ≤ L := fun u => by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun x => G.Adj u (f x))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hH0_ne : H0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0H, hu0_max⟩ := Finset.exists_max_image H0 degO hH0_ne
  let H1 := H0.erase u0
  have hH1_card : H1.card = H0.card - 1 := Finset.card_erase_of_mem hu0H
  have hH1_ne : H1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0H1, hv0_max⟩ := Finset.exists_max_image H1 degO hH1_ne
  have hv0H : v0 ∈ H0 := (Finset.mem_erase.mp hv0H1).2
  have hv0_ne : v0 ≠ u0 := (Finset.mem_erase.mp hv0H1).1
  have hsum_split : ∑ u ∈ H0, degO u = degO u0 + ∑ u ∈ H1, degO u := by
    rw [← Finset.add_sum_erase H0 degO hu0H]
  by_cases hv0_zero : degO v0 = 0
  · have hrest : ∑ u ∈ H1, degO u = 0 :=
      Finset.sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hv0_zero ▸ hv0_max u hu))
    rw [hsum_split, hrest, add_zero]
    have := hdegO_le u0
    omega
  · -- Both u0 and v0 have >= 1 neighbor on O! Apply Williamson panconnectedness!
    have hpan : ∀ a b : ↑H0, a ≠ b → ∀ l, 2 ≤ l → l ≤ H0.card - 1 →
        GraphLib.HasPath (G.induce (H0 : Set V)) a b l := by
      have hcardH : Fintype.card (↑H0) = H0.card := Fintype.card_coe H0
      have hdegH : ∀ a : ↑H0, (H0.card + 1) / 2 + 1 ≤ (G.induce (H0 : Set V)).degree a := by
        intro a
        rw [← (G.induce (H0 : Set V)).card_neighborFinset_eq_degree]
        have hbij : (H0.filter (G.Adj a.val)).card ≤
            ((G.induce (H0 : Set V)).neighborFinset a).card := by
          refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ H0 then ⟨w, hw⟩ else a) ?_ ?_
          · intro w hw
            simp only [Finset.mem_coe, Finset.mem_filter] at hw
            simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hw.1, ↓reduceDIte]
            exact hw.2
          · intro w1 hw1 w2 hw2 heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
            simp only [hw1.1, hw2.1, ↓reduceDIte] at heq
            exact congrArg Subtype.val heq
        exact le_trans (hdeg a.val a.2) hbij
      exact GraphLib.williamson_panconnected H0.card (G.induce (H0 : Set V)) hcardH (by omega) hdegH
    have hv0_le_u0 : degO v0 ≤ degO u0 := hu0_max v0 hv0H
    have hXne : (Finset.univ.filter (fun x : Fin L => G.Adj u0 (f x))).Nonempty :=
      Finset.card_pos.mp (by change 0 < degO u0; omega)
    have hYne : (Finset.univ.filter (fun y : Fin L => G.Adj v0 (f y))).Nonempty :=
      Finset.card_pos.mp (by change 0 < degO v0; omega)
    have h1 := will_pair_asym_bound hk hd_lo hd_hi hno hfinj hcyc hdisj ht_lo ht_hi hpan
      (u := ⟨u0, hu0H⟩) (v := ⟨v0, hv0H⟩) (fun h => hv0_ne (congrArg Subtype.val h).symm) hXne hYne
    have h2 := will_pair_asym_bound hk hd_lo hd_hi hno hfinj hcyc hdisj ht_lo ht_hi hpan
      (u := ⟨v0, hv0H⟩) (v := ⟨u0, hu0H⟩) (fun h => hv0_ne (congrArg Subtype.val h)) hYne hXne
    have h3v0 : 3 * degO v0 ≤ L - H0.card + d + 7 := by
      change 2 * degO u0 + degO v0 ≤ L - H0.card + d + 7 at h1
      change 2 * degO v0 + degO u0 ≤ L - H0.card + d + 7 at h2
      omega
    have hrest_le : 3 * ∑ u ∈ H1, degO u ≤ H1.card * (L - H0.card + d + 7) := by
      calc 3 * ∑ u ∈ H1, degO u = ∑ u ∈ H1, 3 * degO u := by rw [Finset.mul_sum]
        _ ≤ ∑ _u ∈ H1, (L - H0.card + d + 7) := Finset.sum_le_sum (fun u hu => by
            have := hv0_max u hu; omega)
        _ = H1.card * (L - H0.card + d + 7) := by rw [Finset.sum_const, smul_eq_mul]
    have hu0_le := hdegO_le u0
    change 3 * ∑ u ∈ H0, degO u ≤ H0.card * (L - H0.card + d + 7) + 3 * L
    rw [hsum_split, mul_add]
    have hmul : H1.card * (L - H0.card + d + 7) ≤ H0.card * (L - H0.card + d + 7) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

end OddWillCross

namespace OddProof2BSubA

open SimpleGraph Finset


private lemma copy_univ_iff_local {V : Type*} {G : SimpleGraph V} {L : ℕ} :
    SimpleGraph.cycleGraph L ⊑ G.induce (Set.univ : Set V) ↔ SimpleGraph.cycleGraph L ⊑ G := by
  constructor
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => (c x).val, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (Subtype.ext h)⟩⟩
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => ⟨c x, Set.mem_univ _⟩, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (congrArg Subtype.val h)⟩⟩

private def fin_emb_cast {V : Type*} {L L' : ℕ} (h : L = L') (f : Fin L ↪ V) : Fin L' ↪ V :=
  ⟨fun i => f ⟨i.val, h ▸ i.isLt⟩, fun a b hab => Fin.ext (congrArg (Fin.val : Fin L → ℕ) (f.injective hab))⟩


private lemma poly_2B_smallV (k d1 d2 V : ℤ) (hk : 250 ≤ k)
    (hd1_lo : 2 ≤ d1) (hd12 : d1 ≤ d2) (hd2_hi : d2 ≤ 12)
    (_hV0 : 0 ≤ V) (hV_hi : V ≤ 2 * k) :
    let L1 := 2 * k + 1 + d1
    let L2 := 2 * k + 1 + d2
    4 * (L1 * L1 + 6 * L1 + L2 * L2 + 6 * L2 + 312 * L2)
      + 9 * V * (L1 + L2) + 150 * V + 3 * (L1 + L2) <
    4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2)) := by
  dsimp only; nlinarith

private lemma poly_2B_tiny_will_small_t (k d1 d2 V t : ℤ) (hk : 250 ≤ k)
    (hd1_lo : 2 ≤ d1) (hd12 : d1 ≤ d2) (_hd2_hi : d2 ≤ 4)
    (ht_lo : 3 ≤ t) (ht_hi : 6 * t ≤ 2 * k)
    (hsum : (2 * k + 1 + d1) + (2 * k + 1 + d2) + V ≤ 8 * k + 1) :
    let L1 := 2 * k + 1 + d1
    let L2 := 2 * k + 1 + d2
    4 * (L1 * L1 + 6 * L1 + L2 * L2 + 6 * L2 + 120 * L2) - 24 * k * k + 6 * t * t + 60 * k
      + 9 * V * (L1 + L2) + 150 * V + 3 * (L1 + L2) <
    4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2)) := by
  dsimp only
  have ht2 : 36 * t * t ≤ (2 * k) * (2 * k) := by nlinarith
  nlinarith

private lemma poly_2B_tiny_will_big_t (k d1 d2 V t : ℤ) (hk : 250 ≤ k)
    (hd1_lo : 2 ≤ d1) (hd12 : d1 ≤ d2) (_hd2_hi : d2 ≤ 4)
    (ht_lo : 2 * k + 1 ≤ 6 * t) (ht_hi : t ≤ 2 * k)
    (hsum : (2 * k + 1 + d1) + (2 * k + 1 + d2) + V ≤ 8 * k + 1) :
    let L1 := 2 * k + 1 + d1
    let L2 := 2 * k + 1 + d2
    4 * (L1 * L1 + 6 * L1 + L2 * L2 + 6 * L2 + 120 * L2) - 24 * k * k + 6 * t * t + 60 * k
      + 8 * t * (L1 + L2 - 2 * t + d1 + d2 + 14) + 24 * (L1 + L2)
      + 9 * (V - t) * (L1 + L2) + 150 * (V - t) + 3 * (L1 + L2) <
    4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2)) := by
  dsimp only
  nlinarith [sq_nonneg (t - 2 * k)]

private lemma poly_2B_mid1_will_small_t (k d1 d2 V t : ℤ) (hk : 250 ≤ k)
    (hd1_lo : 2 ≤ d1) (hd12 : d1 ≤ d2) (_hd2_lo : 6 ≤ d2) (_hd2_hi : d2 ≤ 8)
    (ht_lo : 3 ≤ t) (ht_hi : 6 * t ≤ 2 * k)
    (hsum : (2 * k + 1 + d1) + (2 * k + 1 + d2) + V ≤ 8 * k + 1) :
    let L1 := 2 * k + 1 + d1
    let L2 := 2 * k + 1 + d2
    4 * (L1 * L1 + 6 * L1 + L2 * L2 + 6 * L2 + 216 * L2) - 24 * k * k + 6 * t * t + 60 * k
      + 9 * V * L1 + 75 * V + 8 * V * L2 + 3 * L1 <
    4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2)) := by
  dsimp only
  have ht2 : 36 * t * t ≤ (2 * k) * (2 * k) := by nlinarith
  nlinarith

private lemma poly_2B_mid1_will_big_t (k d1 d2 V t : ℤ) (hk : 250 ≤ k)
    (hd1_lo : 2 ≤ d1) (hd12 : d1 ≤ d2) (_hd2_lo : 6 ≤ d2) (_hd2_hi : d2 ≤ 8)
    (ht_lo : 2 * k + 1 ≤ 6 * t) (ht_hi : t ≤ 2 * k)
    (hsum : (2 * k + 1 + d1) + (2 * k + 1 + d2) + V ≤ 8 * k + 1) :
    let L1 := 2 * k + 1 + d1
    let L2 := 2 * k + 1 + d2
    4 * (L1 * L1 + 6 * L1 + L2 * L2 + 6 * L2 + 216 * L2) - 24 * k * k + 6 * t * t + 60 * k
      + 8 * t * (L1 + L2 - 2 * t + d1 + d2 + 14) + 24 * (L1 + L2)
      + 9 * (V - t) * L1 + 75 * (V - t) + 8 * (V - t) * L2 + 3 * L1 <
    4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2)) := by
  dsimp only
  nlinarith [sq_nonneg (t - 2 * k)]

private lemma poly_2B_mid2_will_small_t (k d1 d2 V t : ℤ) (hk : 250 ≤ k)
    (hd1_lo : 2 ≤ d1) (hd12 : d1 ≤ d2) (_hd2_lo : 10 ≤ d2) (_hd2_hi : d2 ≤ 12)
    (ht_lo : 3 ≤ t) (ht_hi : 6 * t ≤ 2 * k)
    (hsum : (2 * k + 1 + d1) + (2 * k + 1 + d2) + V ≤ 8 * k + 1) :
    let L1 := 2 * k + 1 + d1
    let L2 := 2 * k + 1 + d2
    4 * (L1 * L1 + 6 * L1 + L2 * L2 + 6 * L2 + 312 * L2) - 24 * k * k + 6 * t * t + 60 * k
      + 9 * V * L1 + 75 * V + 6 * V * L2 + 3 * L1 <
    4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2)) := by
  dsimp only
  have ht2 : 36 * t * t ≤ (2 * k) * (2 * k) := by nlinarith
  nlinarith

private lemma poly_2B_mid2_will_big_t (k d1 d2 V t : ℤ) (hk : 250 ≤ k)
    (hd1_lo : 2 ≤ d1) (hd12 : d1 ≤ d2) (_hd2_lo : 10 ≤ d2) (_hd2_hi : d2 ≤ 12)
    (ht_lo : 2 * k + 1 ≤ 6 * t) (ht_hi : t ≤ 2 * k)
    (hsum : (2 * k + 1 + d1) + (2 * k + 1 + d2) + V ≤ 8 * k + 1) :
    let L1 := 2 * k + 1 + d1
    let L2 := 2 * k + 1 + d2
    4 * (L1 * L1 + 6 * L1 + L2 * L2 + 6 * L2 + 312 * L2) - 24 * k * k + 6 * t * t + 60 * k
      + 8 * t * (L1 + L2 - 2 * t + d1 + d2 + 14) + 24 * (L1 + L2)
      + 9 * (V - t) * L1 + 75 * (V - t) + 6 * (V - t) * L2 + 3 * L1 <
    4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2)) := by
  dsimp only
  nlinarith [sq_nonneg (t - 2 * k)]

private lemma close_2B_subA_will_big (k d1 d2 V t eC1 eC2 eS cr12 cr1H cr2H cr1W cr2W : ℕ)
    (hk : 250 ≤ k) (hd1 : 2 ≤ d1) (hd12 : d1 ≤ d2) (hd2 : d2 ≤ 12) (hd2_ev : d2 % 2 = 0)
    (ht_lo : 2 * k + 1 ≤ 6 * t) (ht_hi : t ≤ 2 * k) (htV : t ≤ V)
    (hsum : (2 * k + 1 + d1) + (2 * k + 1 + d2) + V ≤ 8 * k + 1)
    (heC1 : 6 * eC1 ≤ (2 * k + 1 + d1) * (2 * k + 1 + d1) + 6 * (2 * k + 1 + d1))
    (heC2 : 6 * eC2 ≤ (2 * k + 1 + d2) * (2 * k + 1 + d2) + 6 * (2 * k + 1 + d2))
    (heS : 4 * eS + 4 * k * k ≤ 4 * k * V + t * t + 10 * k)
    (hcr12 : cr12 ≤ (4 * (d2 - d1) + 12) * (2 * k + 1 + d2))
    (hcr1H : 3 * cr1H ≤ t * (2 * k + 1 + d1 - t + d1 + 7) + 3 * (2 * k + 1 + d1))
    (hcr2H : 3 * cr2H ≤ t * (2 * k + 1 + d2 - t + d2 + 7) + 3 * (2 * k + 1 + d2))
    (hcr1W : 8 * cr1W ≤ (V - t) * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1))
    (hcr2W_c1 : 8 * cr2W ≤ (V - t) * (3 * (2 * k + 1 + d2) + 25) + (2 * k + 1 + d2))
    (hcr2W_cap : (d2 + 6) * cr2W ≤ (V - t) * (4 * (2 * k + 1 + d2))) :
    6 * (eC1 + eC2 + eS + cr12 + (cr1H + cr1W) + (cr2H + cr2W)) <
      16 * k * k + 2 * k + 6 * k * ((2 * k + 1 + d1) + (2 * k + 1 + d2) + V) := by
  by_cases hd2_tiny : d2 ≤ 4
  · have hcr12_bd : cr12 ≤ 20 * (2 * k + 1 + d2) := hcr12.trans (Nat.mul_le_mul_right _ (by omega))
    have hp := poly_2B_tiny_will_big_t (k : ℤ) (d1 : ℤ) (d2 : ℤ) (V : ℤ) (t : ℤ)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hp
    zify [htV, show t ≤ 2 * k + 1 + d1 by omega, show t ≤ 2 * k + 1 + d2 by omega] at heC1 heC2 heS hcr12_bd hcr1H hcr2H hcr1W hcr2W_c1 ⊢
    linarith
  · by_cases hd2_mid1 : d2 ≤ 8
    · have hcr12_bd : cr12 ≤ 36 * (2 * k + 1 + d2) := hcr12.trans (Nat.mul_le_mul_right _ (by omega))
      have hcr2W : 3 * cr2W ≤ (V - t) * (2 * k + 1 + d2) := by
        have h12 : 12 * cr2W ≤ (V - t) * (4 * (2 * k + 1 + d2)) := le_trans (Nat.mul_le_mul_right _ (by omega)) hcr2W_cap
        have h4 : (V - t) * (4 * (2 * k + 1 + d2)) = 4 * ((V - t) * (2 * k + 1 + d2)) := by ring
        omega
      have hp := poly_2B_mid1_will_big_t (k : ℤ) (d1 : ℤ) (d2 : ℤ) (V : ℤ) (t : ℤ)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp only at hp
      zify [htV, show t ≤ 2 * k + 1 + d1 by omega, show t ≤ 2 * k + 1 + d2 by omega] at heC1 heC2 heS hcr12_bd hcr1H hcr2H hcr1W hcr2W ⊢
      linarith
    · have hcr12_bd : cr12 ≤ 52 * (2 * k + 1 + d2) := hcr12.trans (Nat.mul_le_mul_right _ (by omega))
      have hcr2W : 4 * cr2W ≤ (V - t) * (2 * k + 1 + d2) := by
        have h16 : 16 * cr2W ≤ (V - t) * (4 * (2 * k + 1 + d2)) := le_trans (Nat.mul_le_mul_right _ (by omega)) hcr2W_cap
        have h4 : (V - t) * (4 * (2 * k + 1 + d2)) = 4 * ((V - t) * (2 * k + 1 + d2)) := by ring
        omega
      have hp := poly_2B_mid2_will_big_t (k : ℤ) (d1 : ℤ) (d2 : ℤ) (V : ℤ) (t : ℤ)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp only at hp
      zify [htV, show t ≤ 2 * k + 1 + d1 by omega, show t ≤ 2 * k + 1 + d2 by omega] at heC1 heC2 heS hcr12_bd hcr1H hcr2H hcr1W hcr2W ⊢
      linarith

private lemma close_2B_subA_will_small (k d1 d2 V t eC1 eC2 eS cr12 cr1 cr2 : ℕ)
    (hk : 250 ≤ k) (hd1 : 2 ≤ d1) (hd12 : d1 ≤ d2) (hd2 : d2 ≤ 12) (hd2_ev : d2 % 2 = 0)
    (ht_lo : 3 ≤ t) (ht_hi : 6 * t ≤ 2 * k)
    (hsum : (2 * k + 1 + d1) + (2 * k + 1 + d2) + V ≤ 8 * k + 1)
    (heC1 : 6 * eC1 ≤ (2 * k + 1 + d1) * (2 * k + 1 + d1) + 6 * (2 * k + 1 + d1))
    (heC2 : 6 * eC2 ≤ (2 * k + 1 + d2) * (2 * k + 1 + d2) + 6 * (2 * k + 1 + d2))
    (heS : 4 * eS + 4 * k * k ≤ 4 * k * V + t * t + 10 * k)
    (hcr12 : cr12 ≤ (4 * (d2 - d1) + 12) * (2 * k + 1 + d2))
    (hcr1 : 8 * cr1 ≤ V * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1))
    (hcr2_c1 : 8 * cr2 ≤ V * (3 * (2 * k + 1 + d2) + 25) + (2 * k + 1 + d2))
    (hcr2_cap : (d2 + 6) * cr2 ≤ V * (4 * (2 * k + 1 + d2))) :
    6 * (eC1 + eC2 + eS + cr12 + cr1 + cr2) <
      16 * k * k + 2 * k + 6 * k * ((2 * k + 1 + d1) + (2 * k + 1 + d2) + V) := by
  by_cases hd2_tiny : d2 ≤ 4
  · have hcr12_bd : cr12 ≤ 20 * (2 * k + 1 + d2) := hcr12.trans (Nat.mul_le_mul_right _ (by omega))
    have hp := poly_2B_tiny_will_small_t (k : ℤ) (d1 : ℤ) (d2 : ℤ) (V : ℤ) (t : ℤ)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hp
    zify at heC1 heC2 heS hcr12_bd hcr1 hcr2_c1 ⊢
    linarith
  · by_cases hd2_mid1 : d2 ≤ 8
    · have hcr12_bd : cr12 ≤ 36 * (2 * k + 1 + d2) := hcr12.trans (Nat.mul_le_mul_right _ (by omega))
      have hcr2 : 3 * cr2 ≤ V * (2 * k + 1 + d2) := by
        have h12 : 12 * cr2 ≤ V * (4 * (2 * k + 1 + d2)) := le_trans (Nat.mul_le_mul_right _ (by omega)) hcr2_cap
        have h4 : V * (4 * (2 * k + 1 + d2)) = 4 * (V * (2 * k + 1 + d2)) := by ring
        omega
      have hp := poly_2B_mid1_will_small_t (k : ℤ) (d1 : ℤ) (d2 : ℤ) (V : ℤ) (t : ℤ)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp only at hp
      zify at heC1 heC2 heS hcr12_bd hcr1 hcr2 ⊢
      linarith
    · have hcr12_bd : cr12 ≤ 52 * (2 * k + 1 + d2) := hcr12.trans (Nat.mul_le_mul_right _ (by omega))
      have hcr2 : 4 * cr2 ≤ V * (2 * k + 1 + d2) := by
        have h16 : 16 * cr2 ≤ V * (4 * (2 * k + 1 + d2)) := le_trans (Nat.mul_le_mul_right _ (by omega)) hcr2_cap
        have h4 : V * (4 * (2 * k + 1 + d2)) = 4 * (V * (2 * k + 1 + d2)) := by ring
        omega
      have hp := poly_2B_mid2_will_small_t (k : ℤ) (d1 : ℤ) (d2 : ℤ) (V : ℤ) (t : ℤ)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp only at hp
      zify at heC1 heC2 heS hcr12_bd hcr1 hcr2 ⊢
      linarith

lemma solve_2B_subA : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro n m hn hodd hm_lo hm_hi G _ hno L1 L2 hne1 hne2 f1 f2 hL1_lo hL12 hL2_hi ho1 ho2 hd hf1 hf2 hm1 hm2
  dsimp only
  intro hsubA
  classical
  rcases hodd with ⟨k, rfl⟩
  have hk : 250 ≤ k := by omega
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv] at hsubA ⊢
  let d1 := L1 - (2 * k + 1)
  let d2 := L2 - (2 * k + 1)
  have hd1_lo : 2 ≤ d1 := by dsimp only [d1]; omega
  have hd12 : d1 ≤ d2 := by dsimp only [d1, d2]; omega
  have hd2_hi : d2 ≤ 12 := by dsimp only [d2]; omega
  have hL1_eq : L1 = 2 * k + 1 + d1 := by dsimp only [d1]; omega
  have hL2_eq : L2 = 2 * k + 1 + d2 := by dsimp only [d2]; omega
  have hd1_mod : d1 % 2 = 0 := by rcases ho1 with ⟨j, hj⟩; dsimp only [d1]; omega
  have hd2_mod : d2 % 2 = 0 := by rcases ho2 with ⟨j, hj⟩; dsimp only [d2]; omega
  let C1 : Finset (Fin m) := Finset.univ.image f1
  let C2 : Finset (Fin m) := Finset.univ.image f2
  let S : Finset (Fin m) := Finset.univ.filter (fun v => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
  have hdisj12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j, _, hji⟩ := Finset.mem_image.mp hv2
    exact hd i j hji.symm
  have hdisj1S : Disjoint C1 S := by
    rw [Finset.disjoint_left]; intro v hv1 hvS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
    exact (Finset.mem_filter.mp hvS).2.1 ⟨i, rfl⟩
  have hdisj2S : Disjoint C2 S := by
    rw [Finset.disjoint_left]; intro v hv2 hvS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv2
    exact (Finset.mem_filter.mp hvS).2.2 ⟨j, rfl⟩
  have hcov : C1 ∪ C2 ∪ S = Finset.univ := by
    ext v; simp only [C1, C2, S, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_range, iff_true]
    rcases Classical.em (∃ i, f1 i = v) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases Classical.em (∃ j, f2 j = v) with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hC1c : C1.card = L1 := by
    rw [Finset.card_image_of_injective _ f1.injective, Finset.card_univ, Fintype.card_fin]
  have hC2c : C2.card = L2 := by
    rw [Finset.card_image_of_injective _ f2.injective, Finset.card_univ, Fintype.card_fin]
  have hL12_le_m : L1 + L2 ≤ m := by
    have := Finset.card_le_univ (C1 ∪ C2)
    rw [Finset.card_union_of_disjoint hdisj12, hC1c, hC2c, Fintype.card_fin] at this; exact this
  have hSc : S.card = m - (L1 + L2) := by
    have h12_S : Disjoint (C1 ∪ C2) S := Finset.disjoint_union_left.mpr ⟨hdisj1S, hdisj2S⟩
    have hu := Finset.card_union_of_disjoint h12_S
    rw [hcov, Finset.card_union_of_disjoint hdisj12, Finset.card_univ, Fintype.card_fin, hC1c, hC2c] at hu
    omega
  have hpart := OddEdgeSplit.card_edgeFinset_partition3 G hdisj12 hdisj1S hdisj2S hcov
  rw [OddEdgeSplit.crossEdges_symm G C1 S, OddEdgeSplit.crossEdges_symm G C2 S] at hpart
  set V := S.card
  set eC1 := (G.induce (C1 : Set (Fin m))).edgeFinset.card
  set eC2 := (G.induce (C2 : Set (Fin m))).edgeFinset.card
  set eS := (G.induce (S : Set (Fin m))).edgeFinset.card
  set cr12 := OddEdgeSplit.crossEdges G C1 C2
  set cr1 := OddEdgeSplit.crossEdges G S C1
  set cr2 := OddEdgeSplit.crossEdges G S C2
  suffices hgoal : 6 * (eC1 + eC2 + eS + cr12 + cr1 + cr2) < 16 * k * k + 2 * k + 6 * k * (L1 + L2 + V) by
    clear hsubA
    have h1 : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by omega
    have h2 : 4 * (2 * k + 1) - 4 = 8 * k := by omega
    have h3 : L1 + L2 + V = m := by omega
    rw [h1, h2, hpart]
    zify [show m ≤ 8 * k + 1 by omega] at hgoal ⊢
    have h3z : (L1 : ℤ) + (L2 : ℤ) + (V : ℤ) = (m : ℤ) := by exact_mod_cast h3
    nlinarith
  have hno_univ : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L1 → ¬ (cycleGraph L' ⊑ G.induce (Set.univ : Set (Fin m))) :=
    fun L' ho hlo hlt hc => hm1 L' hlo hlt ho (copy_univ_iff_local.mp hc)
  have hno_pred1_G : ¬ (cycleGraph (L1 - 2) ⊑ G) := by
    refine hm1 (L1 - 2) (by omega) (by omega) ?_
    rcases ho1 with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩
  have hno_pred1 : ¬ (cycleGraph (L1 - 2) ⊑ G.induce (Set.univ : Set (Fin m))) :=
    fun hc => hno_pred1_G (copy_univ_iff_local.mp hc)
  let U1 : Set (Fin m) := {v | v ∉ Set.range f1}
  have hf2_mem : ∀ j : Fin L2, f2 j ∈ U1 := fun j ⟨i, hi⟩ => hd i j hi
  have hno_U1 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L2 → ¬ (cycleGraph L' ⊑ G.induce U1) :=
    fun L' ho hlo hlt hc => hm2 L' hlo hlt ho hc
  have hno_pred2 : ¬ (cycleGraph (L2 - 2) ⊑ G.induce U1) := by
    refine hno_U1 (L2 - 2) ?_ (by omega) (by omega)
    rcases ho2 with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩
  -- 1. Cycle internal edges & GlobalDiagOO cross edges
  have heC1 : 6 * eC1 ≤ L1 * L1 + 6 * L1 := by
    have h1 := @OddCycleLibD1.thm_d1_chord_bound _ G _ Set.univ L1 hne1 ho1 (by omega) f1
      (fun _ => Set.mem_univ _) hf1 hno_pred1
    have h2 := OddEdgeSplit.twice_induce_image_edges_eq_pairs G f1
    change 2 * eC1 = _ at h2; omega
  have heC2 : 6 * eC2 ≤ L2 * L2 + 6 * L2 := by
    have h1 := @OddCycleLibD1.thm_d1_chord_bound _ G _ U1 L2 hne2 ho2 (by omega) f2
      hf2_mem hf2 hno_pred2
    have h2 := OddEdgeSplit.twice_induce_image_edges_eq_pairs G f2
    change 2 * eC2 = _ at h2; omega
  have hcr12_raw : cr12 ≤ (4 * (L2 - L1) + 12) * L2 := by
    change OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) ≤ (4 * (L2 - L1) + 12) * L2
    rw [OddEdgeSplit.crossEdges_image_image_eq_pairs G f1 f2]
    exact @OddGlobalDiagOO.global_diag_oo_bound _ _ _ G _ L1 L2 hne1 hne2
      (by omega) hL12 ho1 ho2 (by omega) f1 f2 f1.injective f2.injective hd hf1 hf2 hno_pred1_G
  -- 2. Cross-edge helpers for any W ⊆ S
  have hc1_any : ∀ W : Finset (Fin m), W ⊆ S → 8 * OddEdgeSplit.crossEdges G W C1 ≤ W.card * (3 * L1 + 25) + L1 := by
    intro W hWS
    rw [OddEdgeSplit.crossEdges_image_eq_sum G W f1]
    refine OddEdgeSplit.cross_sum_of_c1_pair W _ L1 ?_ ?_
    · intro u hu
      have hout : ∀ j : Fin L1, f1 j ≠ u := fun j hj => (Finset.mem_filter.mp (hWS hu)).2.1 ⟨j, hj⟩
      exact (@OddCycleLibC1.external_deg_bound _ G _ Set.univ k d1 L1 hne1
        (by omega) hd1_mod (by omega) hL1_eq f1 (fun _ => Set.mem_univ _) hf1 hno_univ u (Set.mem_univ _) hout).1
    · intro u hu v hv huv
      have huo : ∀ j : Fin L1, f1 j ≠ u := fun j hj => (Finset.mem_filter.mp (hWS hu)).2.1 ⟨j, hj⟩
      have hvo : ∀ j : Fin L1, f1 j ≠ v := fun j hj => (Finset.mem_filter.mp (hWS hv)).2.1 ⟨j, hj⟩
      exact @OddCycleLibC1.thm_c1_pair_bound _ G _ Set.univ L1 hne1 (by omega) f1
        (fun _ => Set.mem_univ _) hf1 hno_pred1 u v (Set.mem_univ _) (Set.mem_univ _) huv huo hvo
  have hc2_any : ∀ W : Finset (Fin m), W ⊆ S → 8 * OddEdgeSplit.crossEdges G W C2 ≤ W.card * (3 * L2 + 25) + L2 := by
    intro W hWS
    rw [OddEdgeSplit.crossEdges_image_eq_sum G W f2]
    refine OddEdgeSplit.cross_sum_of_c1_pair W _ L2 ?_ ?_
    · intro u hu
      have huU1 : u ∈ U1 := (Finset.mem_filter.mp (hWS hu)).2.1
      have hout : ∀ j : Fin L2, f2 j ≠ u := fun j hj => (Finset.mem_filter.mp (hWS hu)).2.2 ⟨j, hj⟩
      exact (@OddCycleLibC1.external_deg_bound _ G _ U1 k d2 L2 hne2
        (by omega) hd2_mod (by omega) hL2_eq f2 hf2_mem hf2 hno_U1 u huU1 hout).1
    · intro u hu v hv huv
      have huU1 : u ∈ U1 := (Finset.mem_filter.mp (hWS hu)).2.1
      have hvU1 : v ∈ U1 := (Finset.mem_filter.mp (hWS hv)).2.1
      have huo : ∀ j : Fin L2, f2 j ≠ u := fun j hj => (Finset.mem_filter.mp (hWS hu)).2.2 ⟨j, hj⟩
      have hvo : ∀ j : Fin L2, f2 j ≠ v := fun j hj => (Finset.mem_filter.mp (hWS hv)).2.2 ⟨j, hj⟩
      exact @OddCycleLibC1.thm_c1_pair_bound _ G _ U1 L2 hne2 (by omega) f2
        hf2_mem hf2 hno_pred2 u v huU1 hvU1 huv huo hvo
  have hc2_cap : ∀ (W : Finset (Fin m)), W ⊆ S → (d2 + 6) * OddEdgeSplit.crossEdges G W C2 ≤ W.card * (4 * L2) := by
    intro W hWS
    rw [OddEdgeSplit.crossEdges_image_eq_sum G W f2]
    refine OddEdgeSplit.cross_sum_of_deg_cap W _ (d2 + 6) (4 * L2) (fun u hu => ?_)
    have huU1 : u ∈ U1 := (Finset.mem_filter.mp (hWS hu)).2.1
    have hout : ∀ j : Fin L2, f2 j ≠ u := fun j hj => (Finset.mem_filter.mp (hWS hu)).2.2 ⟨j, hj⟩
    exact (@OddCycleLibC1.external_deg_bound _ G _ U1 k d2 L2 hne2
      (by omega) hd2_mod (by omega) hL2_eq f2 hf2_mem hf2 hno_U1 u huU1 hout).2
  have hL1z : (L1 : ℤ) = 2 * (k : ℤ) + 1 + (d1 : ℤ) := by exact_mod_cast hL1_eq
  have hL2z : (L2 : ℤ) = 2 * (k : ℤ) + 1 + (d2 : ℤ) := by exact_mod_cast hL2_eq
  rcases hsubA with ⟨hV_le, heS_le⟩ | ⟨hV_ge, t, ht3, hthi, heS_w, hwill⟩
  · have hcr12_bd : cr12 ≤ 52 * L2 := hcr12_raw.trans (Nat.mul_le_mul_right L2 (by omega))
    have hcr1_bd : 8 * cr1 ≤ V * (3 * L1 + 25) + L1 := hc1_any S Subset.rfl
    have hcr2_bd : 8 * cr2 ≤ V * (3 * L2 + 25) + L2 := hc2_any S Subset.rfl
    have hp := poly_2B_smallV (k : ℤ) (d1 : ℤ) (d2 : ℤ) (V : ℤ)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hp
    zify at heC1 heC2 heS_le hcr12_bd hcr1_bd hcr2_bd ⊢
    rw [hL1z] at heC1 hcr1_bd ⊢
    rw [hL2z] at heC2 hcr12_bd hcr2_bd ⊢
    linarith
  · have heS_w' : 4 * eS + 4 * k * k ≤ 4 * k * V + t * t + 10 * k := by
      have h1 : 2 * k + 1 - 1 = 2 * k := by omega
      rw [h1] at heS_w
      have h2 : (2 * k) ^ 2 = 4 * k * k := by ring
      have h3 : 2 * (2 * k) * V = 4 * k * V := by ring
      have h4 : t ^ 2 = t * t := by ring
      have h5 : 5 * (2 * k) = 10 * k := by ring
      change 4 * eS + (2 * k) ^ 2 ≤ 2 * (2 * k) * V + t ^ 2 + 5 * (2 * k) at heS_w
      omega
    by_cases ht_big : 2 * k + 1 ≤ 6 * t
    · obtain ⟨H0, hH0S, hH0c, hH0deg⟩ := hwill ht_big
      let W := S \ H0
      have hdisj_W : Disjoint H0 W := disjoint_sdiff_self_right
      have hunion_W : H0 ∪ W = S := Finset.union_sdiff_of_subset hH0S
      have hWc : W.card = V - t := by
        have := Finset.card_union_of_disjoint hdisj_W; rw [hunion_W, hH0c] at this; omega
      have ht_le_V : t ≤ V := by have := Finset.card_le_card hH0S; omega
      have hcr1_split : cr1 = OddEdgeSplit.crossEdges G H0 C1 + OddEdgeSplit.crossEdges G W C1 := by
        change OddEdgeSplit.crossEdges G S C1 = _
        rw [← hunion_W, OddEdgeSplit.crossEdges_union_left G hdisj_W]
      have hcr2_split : cr2 = OddEdgeSplit.crossEdges G H0 C2 + OddEdgeSplit.crossEdges G W C2 := by
        change OddEdgeSplit.crossEdges G S C2 = _
        rw [← hunion_W, OddEdgeSplit.crossEdges_union_left G hdisj_W]
      -- Williamson cross bounds on O1 and O2
      have hwill_bound : ∀ (d L : ℕ) [NeZero L] (f : Fin L ↪ Fin m),
          2 ≤ d → d ≤ 12 → L = 2 * k + 1 + d → (∀ j, G.Adj (f j) (f (j + 1))) →
          (∀ u ∈ H0, ∀ j : Fin L, u ≠ f j) →
          3 * OddEdgeSplit.crossEdges G H0 (Finset.univ.image f) ≤
            t * (2 * k + 1 + d - t + d + 7) + 3 * (2 * k + 1 + d) := by
        intro d L _ f hdlo hdhi hLeq hfcyc hdisjH
        let f' : Fin (2 * k + 1 + d) ↪ Fin m := fin_emb_cast hLeq f
        have hf'_cyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f' i) (f' (i + 1)) := by
          intro i
          have h1 := hfcyc ⟨i.val, hLeq.symm ▸ i.isLt⟩
          have hsucc : (⟨(i + 1).val, hLeq.symm ▸ (i + 1).isLt⟩ : Fin L) = ⟨i.val, hLeq.symm ▸ i.isLt⟩ + 1 := by
            apply Fin.ext
            rw [GraphLib.fin_val_add_one (by omega : 2 ≤ 2 * k + 1 + d), GraphLib.fin_val_add_one (by omega : 2 ≤ L)]
            simp [hLeq]
          change G.Adj (f ⟨i.val, _⟩) (f ⟨(i + 1).val, _⟩)
          rw [hsucc]; exact h1
        have hdisj' : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f' i :=
          fun u hu i => hdisjH u hu ⟨i.val, hLeq.symm ▸ i.isLt⟩
        have hwc := OddWillCross.williamson_cross_edge_bound hk hdlo hdhi hno f'.injective hf'_cyc
          H0 hdisj' (by omega) (by omega) (by simpa [hH0c] using hH0deg)
        have hsum_eq : OddEdgeSplit.crossEdges G H0 (Finset.univ.image f) =
            ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f' x))).card := by
          rw [OddEdgeSplit.crossEdges_image_eq_sum G H0 f]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          refine Finset.card_bij (fun x _ => ⟨x.val, hLeq ▸ x.isLt⟩) ?_ ?_ ?_
          · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
          · intro x1 _ x2 _ h; exact Fin.ext (congrArg (Fin.val : Fin (2 * k + 1 + d) → ℕ) h)
          · intro y hy; exact ⟨⟨y.val, hLeq.symm ▸ y.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, Fin.ext rfl⟩
        rw [hsum_eq]; rw [hH0c] at hwc; exact hwc
      have hcr1_H0 := hwill_bound d1 L1 f1 hd1_lo (by omega) hL1_eq hf1
        (fun u hu j heq => (Finset.mem_filter.mp (hH0S hu)).2.1 ⟨j, heq.symm⟩)
      have hcr2_H0 := hwill_bound d2 L2 f2 (by omega) hd2_hi hL2_eq hf2
        (fun u hu j heq => (Finset.mem_filter.mp (hH0S hu)).2.2 ⟨j, heq.symm⟩)
      have hcr1_W := hc1_any W Finset.sdiff_subset
      have hcr2_W_c1 := hc2_any W Finset.sdiff_subset
      have hcr2_W_cap := hc2_cap W Finset.sdiff_subset
      rw [hWc] at hcr1_W hcr2_W_c1 hcr2_W_cap
      rw [hcr1_split, hcr2_split, hL1_eq, hL2_eq]
      rw [hL1_eq] at heC1 hcr1_W
      rw [hL2_eq] at heC2 hcr2_W_c1 hcr2_W_cap
      have hcr12' : cr12 ≤ (4 * (d2 - d1) + 12) * (2 * k + 1 + d2) := by
        have : L2 - L1 = d2 - d1 := by omega
        rw [this, hL2_eq] at hcr12_raw; exact hcr12_raw
      exact close_2B_subA_will_big k d1 d2 V t eC1 eC2 eS cr12 _ _ _ _
        hk hd1_lo hd12 hd2_hi hd2_mod ht_big (by omega) ht_le_V (by omega)
        heC1 heC2 heS_w' hcr12' hcr1_H0 hcr2_H0 hcr1_W hcr2_W_c1 hcr2_W_cap
    · have hcr1_bd : 8 * cr1 ≤ V * (3 * L1 + 25) + L1 := hc1_any S Subset.rfl
      have hcr2_c1 : 8 * cr2 ≤ V * (3 * L2 + 25) + L2 := hc2_any S Subset.rfl
      have hcr2_cap : (d2 + 6) * cr2 ≤ V * (4 * L2) := hc2_cap S Subset.rfl
      rw [hL1_eq, hL2_eq]
      rw [hL1_eq] at heC1 hcr1_bd
      rw [hL2_eq] at heC2 hcr2_c1 hcr2_cap
      have hcr12' : cr12 ≤ (4 * (d2 - d1) + 12) * (2 * k + 1 + d2) := by
        have : L2 - L1 = d2 - d1 := by omega
        rw [this, hL2_eq] at hcr12_raw; exact hcr12_raw
      exact close_2B_subA_will_small k d1 d2 V t eC1 eC2 eS cr12 cr1 cr2
        hk hd1_lo hd12 hd2_hi hd2_mod ht3 (by omega) (by omega)
        heC1 heC2 heS_w' hcr12' hcr1_bd hcr2_c1 hcr2_cap

end OddProof2BSubA

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 :=
  OddProof2BSubA.solve_2B_subA
