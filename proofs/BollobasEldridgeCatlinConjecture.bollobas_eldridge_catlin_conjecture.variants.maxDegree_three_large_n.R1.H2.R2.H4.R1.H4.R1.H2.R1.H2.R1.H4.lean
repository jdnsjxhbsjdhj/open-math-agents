import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Extend the guest without creating triangles and count the low-degree vertices. -/

open scoped BigOperators

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H4

private def closed {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (x : Fin n) :
    Finset (Fin n) :=
  insert x (F.neighborFinset x)

private def InCliqueComponent {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (x : Fin n) : Prop :=
  (closed F x).card = 4 ∧
  ∀ u ∈ closed F x, ∀ v ∈ closed F x, u ≠ v → F.Adj u v

private noncomputable def outside {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => ¬ InCliqueComponent F x

private def lowDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter fun v => G.degree v < 3

private theorem classical_degree_bound {n k : ℕ} (F : SimpleGraph (Fin n))
    [inst : DecidableRel F.Adj] (h : F.maxDegree ≤ k) :
    letI : DecidableRel F.Adj := Classical.decRel F.Adj
    F.maxDegree ≤ k := by
  have hinst : inst = Classical.decRel F.Adj := Subsingleton.elim _ _
  subst inst
  exact h

private theorem bound_after_edge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.maxDegree ≤ 3) {u v : Fin n} (hne : u ≠ v)
    (hu : G.degree u < 3) (hv : G.degree v < 3) :
    letI : DecidableRel (G ⊔ SimpleGraph.edge u v).Adj := Classical.decRel _
    (G ⊔ SimpleGraph.edge u v).maxDegree ≤ 3 := by
  classical
  let E := SimpleGraph.edge u v
  let G' := G ⊔ E
  apply classical_degree_bound G'
  apply G'.maxDegree_le_of_forall_degree_le
  intro w
  have hNbr := SimpleGraph.neighborFinset_sup (G₁ := G) (G₂ := E) w
  have hEC : (E.neighborFinset w).card ≤ 1 := by
    have hsub : E.neighborFinset w ⊆ {if w = u then v else u} := by
      intro z hz
      have he := (SimpleGraph.edge_adj u v w z).mp ((E.mem_neighborFinset w z).mp hz)
      rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp [hne.symm]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  by_cases hw : w = u ∨ w = v
  · have hwdeg : G.degree w < 3 := by
      rcases hw with rfl | rfl
      · exact hu
      · exact hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNbr]
    have hbound := Finset.card_union_le (G.neighborFinset w) (E.neighborFinset w)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hbound
    omega
  · have hzero : E.neighborFinset w = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have he := (SimpleGraph.edge_adj u v w z).mp ((E.mem_neighborFinset w z).mp hz)
      exact hw (he.1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNbr, hzero, Finset.union_empty,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree w).trans hG

private theorem triangle_edge_old {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hno : ¬ ∃ z, G.Adj u z ∧ G.Adj v z) :
    let J := G ⊔ SimpleGraph.edge u v
    ∀ x y z, J.Adj x y → J.Adj y z → J.Adj z x → G.Adj x y := by
  dsimp only
  intro x y z hxy hyz hzx
  let J := G ⊔ SimpleGraph.edge u v
  have other {a b : Fin n} (hbU : b ≠ u) (hbV : b ≠ v) (hab : J.Adj a b) : G.Adj a b := by
    rcases hab with h | h
    · exact h
    · rcases ((SimpleGraph.edge_adj u v a b).mp h).1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (hbV rfl).elim
      · exact (hbU rfl).elim
  rcases hxy with hxy | hxy
  · exact hxy
  · rcases ((SimpleGraph.edge_adj u v x y).mp hxy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hu := J.ne_of_adj hzx
      have hv := J.ne_of_adj (hyz.symm)
      exact (hno ⟨z, other hu hv (hzx.symm), other hu hv hyz⟩).elim
    · have hv := J.ne_of_adj hzx
      have hu := J.ne_of_adj (hyz.symm)
      exact (hno ⟨z, other hu hv hyz, other hu hv (hzx.symm)⟩).elim

private theorem outside_mono_of_triangles {n : ℕ} {F G : SimpleGraph (Fin n)}
    [DecidableRel F.Adj] [DecidableRel G.Adj] (hFG : F ≤ G)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → F.Adj x y) :
    outside F ⊆ outside G := by
  classical
  intro x hx
  rw [outside, Finset.mem_filter] at hx ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hcl
  have hxG : x ∈ closed G x := by simp [closed]
  have hOld (a b : Fin n) (ha : a ∈ closed G x) (hb : b ∈ closed G x) (hab : a ≠ b) :
      F.Adj a b := by
    have hsub : (closed G x).erase a |>.erase b |>.Nonempty := by
      have h1 := Finset.card_erase_of_mem ha
      have hb' : b ∈ (closed G x).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have h2 := Finset.card_erase_of_mem hb'
      have h4 := hcl.1
      apply Finset.card_pos.mp
      omega
    obtain ⟨z, hz⟩ := hsub
    obtain ⟨hzb, hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨hza, hz⟩ := Finset.mem_erase.mp hz
    exact htri a b z (hcl.2 a ha b hb hab)
      (hcl.2 b hb z hz hzb.symm) (hcl.2 z hz a ha hza)
  have hc : closed F x = closed G x := by
    ext z
    simp only [closed, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun h => h.imp id (fun h => hFG h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · have hz : z ∈ closed G x := by simp [closed, h]
        exact Or.inr (hOld x z hxG hz (G.ne_of_adj h))
  apply hx.2
  change (closed F x).card = 4 ∧ _
  rw [hc]
  exact ⟨hcl.1, fun a ha b hb hn => hOld a b ha hb hn⟩

private theorem low_degree_ball {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.maxDegree ≤ 3)
    (hnear : ∀ u v, G.degree u < 3 → G.degree v < 3 → u ≠ v → ¬ G.Adj u v →
      ∃ z, G.Adj u z ∧ G.Adj v z) :
    (lowDegree G).card ≤ 12 := by
  classical
  by_cases h : (lowDegree G).Nonempty
  · obtain ⟨u, hu⟩ := h
    have hud : G.degree u < 3 := (Finset.mem_filter.mp hu).2
    have hc (x : Fin n) : (closed G x).card ≤ G.degree x + 1 := by
      have hcard := Finset.card_insert_le (s := G.neighborFinset x) (a := x)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
      exact hcard
    have hsub : lowDegree G ⊆ (closed G u).biUnion (closed G) := by
      intro v hv
      have hvd : G.degree v < 3 := (Finset.mem_filter.mp hv).2
      apply Finset.mem_biUnion.mpr
      by_cases hne : u = v
      · exact ⟨u, by simp [closed], by simp [closed, hne]⟩
      by_cases hav : G.Adj u v
      · exact ⟨u, by simp [closed], by simp [closed, hav]⟩
      obtain ⟨z, huz, hvz⟩ := hnear u v hud hvd hne hav
      exact ⟨z, by simp [closed, huz], by simp [closed, hvz.symm]⟩
    calc
      (lowDegree G).card ≤ ((closed G u).biUnion (closed G)).card := Finset.card_le_card hsub
      _ ≤ ∑ w ∈ closed G u, (closed G w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ closed G u, 4 := by
        refine Finset.sum_le_sum fun w _ => ?_
        exact (hc w).trans (by have hw := (G.degree_le_maxDegree w).trans hG; omega)
      _ ≤ 12 := by
        have hcu : (closed G u).card ≤ 3 := (hc u).trans (by omega)
        simpa using Nat.mul_le_mul_right 4 hcu
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem solve : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro n F instF hF
  classical
  let S : Set (SimpleGraph (Fin n)) :=
    {G | F ≤ G ∧ G.maxDegree ≤ 3 ∧
      ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → F.Adj x y}
  have hFmem : F ∈ S :=
    ⟨le_rfl, classical_degree_bound F hF.le, fun _ _ _ hxy _ _ => hxy⟩
  obtain ⟨G, hG, hmax⟩ := S.toFinite.exists_maximal ⟨F, hFmem⟩
  obtain ⟨hFG, hGdeg, htri⟩ :
      F ≤ G ∧ G.maxDegree ≤ 3 ∧
        ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → F.Adj x y := hG
  have hGmax : G.maxDegree = 3 := by
    have hh : F.maxDegree ≤ G.maxDegree := F.maxDegree_le_of_forall_degree_le _ fun x =>
      (F.degree_le_of_le (v := x) hFG).trans (G.degree_le_maxDegree x)
    omega
  refine ⟨G, Classical.decRel G.Adj, hFG, hGmax, ?_, outside_mono_of_triangles hFG htri⟩
  apply low_degree_ball G hGdeg
  intro u v hu hv hne hnv
  by_contra hno
  let J := G ⊔ SimpleGraph.edge u v
  have hGJ : G < J := G.lt_sup_edge u v hne hnv
  have hJ : J ∈ S := by
    refine ⟨hFG.trans hGJ.le, bound_after_edge G hGdeg hne hu hv, ?_⟩
    intro x y z hxy hyz hzx
    have old := triangle_edge_old G hno
    exact htri x y z (old x y z hxy hyz hzx) (old y z x hyz hzx hxy)
      (old z x y hzx hxy hyz)
  exact hGJ.not_ge (hmax hJ hGJ.le)

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1.H4 := by
  exact OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H4.solve
