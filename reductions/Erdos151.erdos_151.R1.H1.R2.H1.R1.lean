import OMAReductions.R_Erdos151_erdos_151_R1_H1_R2

namespace OMA.R_Erdos151_erdos_151_R1_H1_R2_H1_R1
open SimpleGraph

open scoped Classical

/-- The remaining graphs have small degrees and large balls of radius two. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    Erdos151.H n < Erdos151.H (n + 1) →
    G.CliqueFree 4 →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    ¬ G.Colorable 5 →
    (∀ v, (G.neighborFinset v).card < Erdos151.H (n + 1)) →
    (∀ v, (Finset.univ.filter (fun x => x ≠ v ∧ x ∉ G.neighborFinset v ∧ ∀ y ∈ G.neighborFinset v, ¬ G.Adj x y)).card ≤
      (Erdos151.H (n + 1) - 1 - (G.neighborFinset v).card) * Erdos151.H (n + 1)) →
    cliqueTransversalNumber G ≤ (n + 1) - Erdos151.H (n + 1)

/-- Greedy packing in any prescribed vertex set. -/
def H2 : Prop :=
  ∀ (m d : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)),
    (∀ x ∈ S, (G.neighborFinset x).card < d) →
    ∃ I ⊆ S, G.IsIndepSet (I : Set (Fin m)) ∧ S.card ≤ I.card * d

theorem proved_H2 : H2 := by
  classical
  intro m d G S hd
  let P := S.powerset.filter (fun I : Finset (Fin m) => G.IsIndepSet (I : Set (Fin m)))
  have hp : P.Nonempty := ⟨∅, by simp [P, SimpleGraph.IsIndepSet]⟩
  obtain ⟨I, hi, hmax⟩ := Finset.exists_max_image P Finset.card hp
  obtain ⟨his, hind⟩ := Finset.mem_filter.mp hi
  have sub := Finset.mem_powerset.mp his
  refine ⟨I, sub, hind, ?_⟩
  let B := fun x => insert x (G.neighborFinset x)
  apply le_trans _ (Finset.card_biUnion_le_card_mul I B d (by
    intro x hx
    exact (Finset.card_insert_le _ _).trans (hd x (sub hx))))
  apply Finset.card_le_card
  intro x hx
  by_contra h
  have hn : ∀ y ∈ I, x ≠ y ∧ ¬ G.Adj y x := by
    intro y hy
    exact ⟨fun e => h (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_insert.mpr (.inl e)⟩),
      fun a => h (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_insert.mpr
        (.inr ((G.mem_neighborFinset y x).mpr a))⟩)⟩
  have hnew : insert x I ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx sub), ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact fun e => (hn b hb).2 e.symm
    · exact (hn a ha).2
    · exact hind ha hb hab
  have hl := hmax _ hnew
  rw [Finset.card_insert_of_notMem (fun hx' => (hn x hx').1 rfl)] at hl
  omega

/-- A neighborhood can be augmented by an independent set far from its center. -/
lemma packing_bound {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m)
    (I : Finset (Fin m)) (hi : I ⊆ Finset.univ.filter (fun x => x ≠ v ∧ x ∉ G.neighborFinset v ∧ ∀ y ∈ G.neighborFinset v, ¬ G.Adj x y)) (hind : G.IsIndepSet (I : Set (Fin m))) :
    cliqueTransversalNumber G ≤ m - ((G.neighborFinset v).card + I.card) := by
  classical
  have far (x : Fin m) (hx : x ∈ I) :
      x ≠ v ∧ x ∉ G.neighborFinset v ∧ ∀ y ∈ G.neighborFinset v, ¬ G.Adj x y :=
    (Finset.mem_filter.mp (hi hx)).2
  have dis : Disjoint (G.neighborFinset v) I :=
    Finset.disjoint_left.mpr (fun x a b => (far x b).2.1 a)
  have ht : G.IsCliqueTransversal (G.neighborFinset v ∪ I)ᶜ := by
    intro s hs
    by_contra h
    have sub : s ⊆ G.neighborFinset v ∪ I := by
      intro x hx
      by_contra hn
      exact h ⟨x, hx, Finset.mem_compl.mpr hn⟩
    have sn : s ⊆ G.neighborFinset v := by
      intro x hx
      rcases Finset.mem_union.mp (sub hx) with hn | xi
      · exact hn
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hs.2
      have ex : ∃ y ∈ s, x ≠ y := by
        by_cases e : x = a
        · exact ⟨b, hb, e.symm ▸ hab⟩
        exact ⟨a, ha, e⟩
      obtain ⟨y, hy, ne⟩ := ex
      have adj := hs.1.1 hx hy ne
      rcases Finset.mem_union.mp (sub hy) with yn | yi
      · exact ((far x xi).2.2 y yn adj).elim
      · exact (hind xi yi ne adj).elim
    have cl : G.IsClique (↑(insert v s) : Set (Fin m)) := by
      rw [Finset.coe_insert]
      exact G.isClique_insert.mpr ⟨hs.1.1, fun x hx _ => ((G.mem_neighborFinset v x).mp (sn hx))⟩
    have vs : v ∈ s := hs.1.2 cl (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
    exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (sn vs))
  apply csInf_le'
  exact ⟨_, ht, by rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint dis]⟩

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R1_H1_R2.H1 := by
  intro h1 h2 n G hj hk hn hc
  by_contra bad
  have small (v : Fin (n + 1)) : (G.neighborFinset v).card < Erdos151.H (n + 1) := by
    have hb := packing_bound G v ∅ (Finset.empty_subset _) (by simp [SimpleGraph.IsIndepSet])
    omega
  apply bad
  apply h1 n G hj hk hn hc small
  intro v
  obtain ⟨I, hi, hind, hsize⟩ := h2 _ (Erdos151.H (n + 1)) G (Finset.univ.filter (fun x => x ≠ v ∧ x ∉ G.neighborFinset v ∧ ∀ y ∈ G.neighborFinset v, ¬ G.Adj x y)) (fun x _ => small x)
  have hb := packing_bound G v I hi hind
  exact hsize.trans (Nat.mul_le_mul_right _ (by omega))

end OMA.R_Erdos151_erdos_151_R1_H1_R2_H1_R1
