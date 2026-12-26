import OMAReductions.R_Erdos159_erdos_159_R1

/-!
Choose a maximum independent set I. The vertices with at most one neighbour
in I cost only linearly many triangles. Indeed outside I each such vertex
has a unique neighbour in I by maximality, and the vertices assigned to
one neighbour form a clique by the one-for-two exchange. Three of them
would complete a K4. This gives H1.

H2 asks for a bound on a packing supported entirely on vertices with
multiple neighbours in I. Their neighbourhoods in I form a linear set
system by four-cycle exclusion. The exchange condition bounds independent
subfamilies by the size of their union. Only the packing and its anchors
enter this problem, with no ambient Ramsey parameter or degree window.
-/
namespace OMA.R_Erdos159_erdos_159_R1_H2_R2
open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (I : Finset (Fin m)),
    ¬ (cycleGraph 4).IsContained G → G.IsIndepSet I →
    (∀ J : Finset (Fin m), G.IsIndepSet J → J.card ≤ I.card) →
    (Finset.univ.filter (fun x => (I.filter (G.Adj x)).card ≤ 1)).card ≤ 3*I.card

def H2 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ A ∧
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (I : Finset (Fin m))
      (F : Finset (Finset (Fin m))),
      ¬ (cycleGraph 4).IsContained G → G.IsIndepSet I →
      (∀ B ∈ F, G.IsNClique 3 B ∧ ∀ x ∈ B, 2 ≤ (I.filter (G.Adj x)).card) →
      (∀ U ∈ F, ∀ W ∈ F, U ≠ W → Disjoint U W) →
      (∀ J ⊆ F.biUnion id, G.IsIndepSet J →
        J.card ≤ (I.filter (fun y => ∃ x ∈ J, G.Adj x y)).card) →
      (F.card : ℝ) ≤ A*(I.card:ℝ)^(2-ε)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1.H2 := by
  rintro low ⟨e,A,ep,eu,hA,bound⟩
  refine ⟨e,6*(A+3),ep,eu,by linarith,?_⟩
  rintro n m G S hn free ind _ ⟨F,cover,tri,sep⟩
  let pool := (Finset.univ : Finset (Fin m)).powerset.filter (fun J : Finset (Fin m) => G.IsIndepSet J)
  obtain ⟨I,hI,best⟩ := Finset.exists_max_image pool Finset.card
    (show pool.Nonempty from ⟨∅,by simp [pool]⟩)
  have hi := (Finset.mem_filter.mp hI).2
  have mx (J : Finset (Fin m)) (hj : G.IsIndepSet J) : J.card ≤ I.card :=
    best J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hj⟩)
  have small : I.card < n := by
    by_contra! h
    obtain ⟨J,sub,card⟩ := Finset.exists_subset_card_eq h
    apply ind
    apply ((Gᶜ).not_cliqueFree_iff_top_isContained n).mp
    intro cf
    rw [← isClique_compl] at hi
    exact cf J ⟨SimpleGraph.IsClique.subset sub hi,card⟩
  let L := Finset.univ.filter (fun x => (I.filter (G.Adj x)).card ≤ 1)
  have lc : L.card ≤ 3*I.card := low m G I free hi mx
  let D := F.filter (fun B => ∀ x ∈ B, 2 ≤ (I.filter (G.Adj x)).card)
  have sub : D ⊆ F := Finset.filter_subset _ _
  have dc := bound m G I D free hi
    (fun B hb => ⟨(tri B (sub hb)).2,(Finset.mem_filter.mp hb).2⟩)
    (fun U hu W hw ne => (sep U (sub hu) W (sub hw) ne).1) (by
      intro J hj ij
      let N := I.filter (fun y => ∃ x ∈ J, G.Adj x y)
      let K := I \ N
      have ks : K ⊆ I := Finset.sdiff_subset
      have cross (x y : Fin m) (hx : x ∈ J) (hy : y ∈ K) : ¬ G.Adj x y :=
        fun a => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨ks hy,x,hx,a⟩)
      have dis : Disjoint J K := by
        apply Finset.disjoint_left.mpr
        intro x hx hk
        obtain ⟨B,hb,xb⟩ := Finset.mem_biUnion.mp (hj hx)
        have big := (Finset.mem_filter.mp hb).2 x xb
        obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (I.filter (G.Adj x)).card by omega)
        exact hi (ks hk) (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2.ne
          (Finset.mem_filter.mp hy).2
      have size := mx (J ∪ K) (by
        intro x hx y hy ne
        rcases Finset.mem_union.mp hx with a|a <;> rcases Finset.mem_union.mp hy with b|b
        · exact ij a b ne
        · exact cross x y a b
        · exact fun h => cross y x b a h.symm
        · exact hi (ks a) (ks b) ne)
      rw [Finset.card_union_of_disjoint dis] at size
      have split : I.card ≤ K.card + N.card := Finset.card_le_card_sdiff_add_card
      change J.card ≤ N.card
      omega)
  have bad : (F \ D).card ≤ L.card := by
    have hit (B : Finset (Fin m)) (hb : B ∈ F \ D) : ∃ x ∈ B, x ∈ L := by
      by_contra! h
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hb).1,fun x hx => Nat.lt_of_not_ge
          (fun le => h x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩))⟩)
    rcases isEmpty_or_nonempty (Fin m) with empty | inst
    ·
      have z : F \ D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun B hb => empty.false (hit B hb).choose)
      simp [z]
    choose! f hf hg using hit
    apply Finset.card_le_card_of_injOn f (fun B hb => hg B hb)
    intro B hb C hc eq
    by_contra ne
    exact Finset.disjoint_left.mp (sep B (Finset.mem_sdiff.mp hb).1 C
      (Finset.mem_sdiff.mp hc).1 ne).1 (hf B hb) (eq.symm ▸ (hf C hc))
  have count : (F.biUnion id).card ≤ 3*F.card := by
    calc
      _ ≤ ∑ B ∈ F, B.card := Finset.card_biUnion_le
      _ = ∑ _B ∈ F, 3 := Finset.sum_congr rfl (fun B hb => (tri B hb).2.card_eq)
      _ = _ := by simp [Nat.mul_comm]
  have split : F.card ≤ (F \ D).card + D.card := Finset.card_le_card_sdiff_add_card
  have cv : S.card ≤ 2*(F.biUnion id).card := by
    convert cover using 4 <;> apply Subsingleton.elim
  have total : (S.card:ℝ) ≤ 6*((D.card:ℝ)+3*n) := by
    exact_mod_cast (show S.card ≤ 6*(D.card+3*n) by omega)
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nx : (n:ℝ) ≤ (n:ℝ)^(2-e) := by
    simpa using Real.rpow_le_rpow_of_exponent_le nn (show (1:ℝ) ≤ 2-e by linarith)
  have dx := dc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (show (I.card:ℝ) ≤ n by exact_mod_cast small.le)
      (show 0 ≤ 2-e by linarith)) (by linarith))
  linarith

end OMA.R_Erdos159_erdos_159_R1_H2_R2
