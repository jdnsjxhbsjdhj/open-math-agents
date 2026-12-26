import OMAReductions.R_wp_overfull_conjecture_R2

/-!
# The overfull criterion at maximum degree two

Credit: @Cameron-Lyons
The order bound leaves at most five vertices. Five edges force the
whole graph to be overfull. Otherwise the line graph has at most four
vertices, so a failure of two-colourability forces a triangle. The
degree bound rules out three edges through one vertex, hence this
triangle comes from an overfull triangle in the original graph.
-/

namespace SmallOverfull

open Finset SimpleGraph OMA.S_wp_overfull_conjecture

variable {V : Type} [Fintype V]

theorem greedy (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} [NeZero k]
    (small : ∀ v, #(univ.filter (H.Adj v)) < k) : H.Colorable k := by
  classical
  have aux (S : Finset V) : ∃ c : V → Fin k, ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → c x ≠ c y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨t, -, ht⟩ := exists_mem_notMem_of_card_lt_card
        (((card_image_le (f := c)).trans_lt (small a)).trans_eq (Finset.card_fin k).symm)
      have avoid (x) (h : H.Adj a x) : t ≠ c x := fun e => ht (mem_image.2 ⟨x, by simpa using h, e.symm⟩)
      refine ⟨fun x => if x ∈ S then c x else t, ?_⟩
      simp only [mem_insert]
      rintro x (rfl | hx) y (rfl | hy) h
      · exact (h.ne rfl).elim
      · simpa [ha, hy] using avoid _ h
      · simpa [ha, hx] using (avoid _ h.symm).symm
      · simpa [hx, hy] using hc x hx y hy h
  obtain ⟨c, hc⟩ := aux univ
  exact ⟨Coloring.mk c fun h => hc _ (mem_univ _) _ (mem_univ _) h⟩

lemma triangle (H : SimpleGraph V) [DecidableRel H.Adj] (hv : Fintype.card V ≤ 4)
    (bad : ¬ H.Colorable 2) : ∃ x y z, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x := by
  classical
  by_contra none
  obtain ⟨v, deg⟩ : ∃ v, 2 ≤ #(univ.filter (H.Adj v)) := by
    by_contra! low
    exact bad (greedy H low)
  refine bad ⟨Coloring.mk (fun a => if H.Adj v a then (1 : Fin 2) else 0) fun {a b} hab => ?_⟩
  by_cases h : H.Adj v a <;> by_cases g : H.Adj v b <;> simp [h, g]
  · exact none ⟨v, a, b, h, hab, g.symm⟩
  have := card_le_univ ({v, a, b} ∪ univ.filter (H.Adj v))
  rw [card_union_of_disjoint, card_eq_three.2 ⟨v, a, b, fun e => g (e ▸ hab),
    fun e => h (e ▸ hab.symm), hab.ne, rfl⟩] at this
  · omega
  simp [h, g]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma one_other (hg : G.maxDegree = 2) {v : V} {e f g : G.edgeSet}
    (he : v ∈ e.val) (hf : v ∈ f.val) (hh : v ∈ g.val) (h1 : e ≠ f) (h2 : e ≠ g) :
    f = g := by
  classical
  by_contra h3
  have : 2 < #(G.incidenceFinset v) := two_lt_card.2 ⟨_, (mem_incidenceFinset ..).2 ⟨e.2, he⟩, _,
    (mem_incidenceFinset ..).2 ⟨f.2, hf⟩, _, (mem_incidenceFinset ..).2 ⟨g.2, hh⟩,
    mt Subtype.ext h1, mt Subtype.ext h2, mt Subtype.ext h3⟩
  rw [card_incidenceFinset_eq_degree] at this
  have := G.degree_le_maxDegree v
  omega

lemma three_colors (hg : G.maxDegree = 2) : G.lineGraph.Colorable 3 := by
  classical
  refine greedy _ fun e => ?_
  obtain ⟨⟨a, b⟩, he⟩ := Sym2.mk_surjective e.val
  let A (v : V) := univ.filter fun f : G.edgeSet => e ≠ f ∧ v ∈ f.val
  have atMost (v) (hv : v ∈ e.val) : #(A v) ≤ 1 := card_le_one.2 fun f hf g hg' =>
    one_other hg hv (mem_filter.1 hf).2.2 (mem_filter.1 hg').2.2 (mem_filter.1 hf).2.1
      (mem_filter.1 hg').2.1
  have := atMost a (by simp [← he])
  have := atMost b (by simp [← he])
  refine ((card_le_card fun f hf => ?_).trans (card_union_le (A a) (A b))).trans_lt (by omega)
  obtain ⟨ne, v, ev, fv⟩ := lineGraph_adj_iff_exists.1 (mem_filter.1 hf).2
  simp [← he] at ev
  rcases ev with rfl | rfl <;> simp [A, ne, fv]

lemma twice_count (H : SimpleGraph V) [DecidableRel H.Adj] :
    2 * H.edgeSet.ncard ≤ Fintype.card V * H.maxDegree := by
  classical
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  exact (sum_le_sum (s := univ) (fun v _ => H.degree_le_maxDegree v)).trans (by simp)

lemma filled (hg : G.maxDegree = 2) (S : G.Subgraph)
    (hn : S.verts.ncard = 3 ∨ S.verts.ncard = 5) (he : S.verts.ncard ≤ S.edgeSet.ncard) :
    IsOverfull S ∧ subMaxDegree S = 2 := by
  classical
  have top : S.coe.maxDegree ≤ G.maxDegree := S.coe_isContained.maxDegree_mono
  have proj : S.edgeSet.ncard ≤ S.coe.edgeSet.ncard := S.image_coe_edgeSet_coe ▸ Set.ncard_image_le
  have count := twice_count S.coe
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at count
  have h2 : subMaxDegree S = 2 := by
    change S.coe.maxDegree = 2
    rcases hn with h | h <;> rw [h] at count <;> omega
  exact ⟨by rw [IsOverfull, h2]; omega, h2⟩

/-- Count endpoints in each matching of a colouring. This is the
matching bound also used in the merged proof of R1.H2. -/
lemma edge_budget {k : ℕ} (c : G.lineGraph.Coloring (Fin k)) (S : G.Subgraph) :
    S.edgeSet.ncard ≤ k * (S.verts.ncard / 2) := by
  classical
  let col (e : S.edgeSet) := c ⟨e, S.edgeSet_subset e.2⟩
  have limit (i : Fin k) : #(univ.filter (col · = i)) ≤ S.verts.ncard / 2 := by
    have := card_le_card (s := (univ.filter (col · = i)).biUnion fun e => e.val.toFinset)
      (t := S.verts.toFinset) fun v hv => by
        obtain ⟨e, -, h⟩ := mem_biUnion.1 hv
        exact Set.mem_toFinset.2 (Subgraph.mem_verts_of_mem_edge e.2 (Sym2.mem_toFinset.1 h))
    rw [card_biUnion, sum_const_nat fun (e : S.edgeSet) _ => Sym2.card_toFinset_of_not_isDiag _
      (G.not_isDiag_of_mem_edgeSet (S.edgeSet_subset e.2)), ← Set.ncard_eq_toFinset_card'] at this
    · omega
    intro e he f hf ne
    exact disjoint_left.2 fun v ev fv =>
      (c.valid · ((mem_filter.1 he).2.trans (mem_filter.1 hf).2.symm)) (lineGraph_adj_iff_exists.2
        ⟨fun h => ne (Subtype.ext (Subtype.mk.inj h)), v, Sym2.mem_toFinset.1 ev, Sym2.mem_toFinset.1 fv⟩)
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← card_univ]
  exact (card_le_mul_card_image_of_maps_to (fun e _ => mem_univ (col e)) _ fun i _ => limit i).trans
    (by rw [card_fin, mul_comm])

end SmallOverfull

open SimpleGraph SmallOverfull OMA.S_wp_overfull_conjecture in
theorem OMA.solution : OMA.R_wp_overfull_conjecture_R2.H1 := by
  intro V _ G _ lower alt strict
  classical
  have hg : G.maxDegree = 2 := by omega
  rw [IsClassTwo, Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable, hg]
  refine ⟨fun ⟨_, bad⟩ => ?_, fun ⟨S, hS, hmax⟩ => ⟨three_colors hg, fun ⟨c⟩ => ?_⟩⟩
  · by_cases few : Fintype.card G.edgeSet ≤ 4
    · obtain ⟨e, f, g, ef, fg, ge⟩ := triangle G.lineGraph few bad
      obtain ⟨h₁, x, ex, fx⟩ := lineGraph_adj_iff_exists.1 ef
      obtain ⟨h₂, y, fy, gy⟩ := lineGraph_adj_iff_exists.1 fg
      obtain ⟨h₃, z, gz, ez⟩ := lineGraph_adj_iff_exists.1 ge
      have xy : x ≠ y := by rintro rfl; exact h₃ (one_other hg fx gy ex h₂ h₁.symm)
      have yz : y ≠ z := by rintro rfl; exact h₁ (one_other hg gy ez fy h₃ h₂.symm)
      have zx : z ≠ x := by rintro rfl; exact h₂ (one_other hg ez fx gz h₁ h₃.symm)
      have hv : ((⊤ : G.Subgraph).induce {x, y, z}).verts.ncard = 3 :=
        Set.ncard_eq_three.2 ⟨x, y, z, xy, zx.symm, yz, rfl⟩
      refine ⟨_, filled hg _ (.inl hv) (hv.trans_le ((Set.ncard_eq_three.2 ⟨e.val, f.val, g.val,
        mt Subtype.ext h₁, mt Subtype.ext h₃.symm, mt Subtype.ext h₂, rfl⟩).symm.le.trans
        (Set.ncard_le_ncard ?_)))⟩
      rintro _ (rfl | rfl | rfl)
      · simpa [(Sym2.mem_and_mem_iff zx).1 ⟨ez, ex⟩] using e.2
      · simpa [(Sym2.mem_and_mem_iff xy).1 ⟨fx, fy⟩] using f.2
      · simpa [(Sym2.mem_and_mem_iff yz).1 ⟨gy, gz⟩] using g.2
    have many : 5 ≤ G.edgeSet.ncard := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]; omega
    have := hg ▸ twice_count G
    exact ⟨⊤, filled hg ⊤ (.inr (by simp; omega)) (by simp; omega)⟩
  · have := edge_budget c S
    rw [IsOverfull, hmax] at hS
    omega
