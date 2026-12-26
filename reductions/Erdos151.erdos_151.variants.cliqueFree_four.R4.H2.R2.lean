import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R4

/-!
A vertex set is useful here if its induced graph is triangle-free and each of its
edges has a common neighbour in the ambient graph. Its complement then meets
every maximal clique of size at least two.

First deal with graphs admitting an edge colouring with no monochromatic triangle.
For the rest, minimize the order and then minimize under edge deletion. At the
minimum order, H has to jump, and even retaining an independent set of triangle
neighbours of a vertex cannot leave enough room to apply induction and add it back.
Edge minimality rules out every nontrivial bipartite component in a vertex link.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R4_H2_R2

/-- The two-colour case, with the red graph represented by F. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G F : SimpleGraph (Fin n)), F.CliqueFree 3 → (G \ F).CliqueFree 3 →
    ∃ S : Finset (Fin n), Erdos151.H n ≤ S.card ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z)

/-- The remaining set problem at a jump of H. The condition on A says that
every independent set of nonisolated vertices in a link has a two-step walk
leaving the set. The condition on U obstructs extending a set by one vertex. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    Erdos151.H (n - 1) < Erdos151.H n →
    (∀ v : Fin n, (G.neighborFinset v).card < Erdos151.H n) →
    (∀ F : SimpleGraph (Fin n), F.CliqueFree 3 → ¬ (G \ F).CliqueFree 3) →
    (∀ (v : Fin n) (A : Finset (Fin n)), A.Nonempty → G.IsIndepSet A →
      (∀ a ∈ A, G.Adj v a ∧ ∃ b, G.Adj v b ∧ G.Adj a b) →
      ∃ a ∈ A, ∃ b, G.Adj v b ∧ G.Adj a b ∧ ∃ c, G.Adj v c ∧ G.Adj b c ∧ c ∉ A) →
    (∀ (v : Fin n) (U : Finset (Fin n)), v ∉ U →
      (∀ x ∈ U, G.Adj v x → ∃ z, G.Adj v z ∧ G.Adj x z) →
      (∀ x ∈ U, ∀ y ∈ U, G.Adj v x → G.Adj v y → ¬ G.Adj x y) →
      Erdos151.H U.card + 1 < Erdos151.H n) →
    ∃ S : Finset (Fin n), Erdos151.H n ≤ S.card ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z)

/-- Include all edges outside triangles in the red graph before using H. -/
theorem H1_proof : H1 := by
  intro n G F hF hblue
  let R : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (F.Adj x y ∨ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)
    symm := ⟨by
      rintro x y ⟨h, h' | h'⟩
      · exact ⟨h.symm, Or.inl h'.symm⟩
      · exact ⟨h.symm, Or.inr fun ⟨z, hy, hx⟩ => h' ⟨z, hx, hy⟩⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  have hR : R.CliqueFree 3 := by
    intro t ht
    obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := is3Clique_iff.mp ht
    exact hF _ (is3Clique_triple_iff.mpr
      ⟨xy.2.resolve_right (fun h => h ⟨z, xz.1, yz.1⟩),
       xz.2.resolve_right (fun h => h ⟨y, xy.1, yz.1.symm⟩),
       yz.2.resolve_right (fun h => h ⟨x, xy.1.symm, xz.1.symm⟩)⟩)
  have ⟨S, hS, hs⟩ := (Nat.sSup_mem ⟨0, fun _ _ => ⟨∅, by simp, rfl⟩⟩
    ⟨_, fun _ h => let ⟨s, i⟩ := h R hR; i.2 ▸ s.card_le_univ⟩ :
    Erdos151.H n ∈ _) R hR
  have blue : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → (G \ F).Adj x y := by
    intro x hx y hy h
    exact ⟨h, fun hf => hS hx hy h.ne ⟨h, Or.inl hf⟩⟩
  refine ⟨S, hs.ge, ?_, ?_⟩
  · intro x hx y hy h
    by_contra hn
    exact hS hx hy h.ne ⟨h, Or.inr hn⟩
  · intro x hx y hy z hz xy xz yz
    exact hblue _ (is3Clique_triple_iff.mpr
      ⟨blue x hx y hy xy, blue x hx z hz xz, blue y hy z hz yz⟩)

/-- Delete the spokes to one side of a bipartite component of the link of v.
Each remaining spoke to the opposite side now belongs to no triangle. -/
lemma peel (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n))
    (hne : A.Nonempty) (hi : G.IsIndepSet A)
    (ha : ∀ a ∈ A, G.Adj v a ∧ ∃ b, G.Adj v b ∧ G.Adj a b)
    (closed : ∀ a ∈ A, ∀ b, G.Adj v b → G.Adj a b →
      ∀ c, G.Adj v c → G.Adj b c → c ∈ A) :
    ∃ F : SimpleGraph (Fin n), F < G ∧ ∀ S : Finset (Fin n),
      (∀ x ∈ S, ∀ y ∈ S, F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, F.Adj x y → F.Adj x z → ¬ F.Adj y z) →
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z) := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (x = v → y ∉ A) ∧ (y = v → x ∉ A)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨F, lt_of_le_not_ge (fun _ _ h => h.1) ?_, ?_⟩
  · intro h
    obtain ⟨a, hA⟩ := hne
    exact (h (ha a hA).1).2.1 rfl hA
  intro S hpair htri
  constructor
  · intro x hx y hy xy
    by_cases hxv : x = v ∧ y ∈ A
    · obtain ⟨rfl, hyA⟩ := hxv
      exact (ha y hyA).2
    by_cases hyv : y = v ∧ x ∈ A
    · obtain ⟨rfl, hxA⟩ := hyv
      obtain ⟨z, hyz, hxz⟩ := (ha x hxA).2
      exact ⟨z, hxz, hyz⟩
    obtain ⟨z, hxz, hyz⟩ := hpair x hx y hy
      ⟨xy, fun e h => hxv ⟨e, h⟩, fun e h => hyv ⟨e, h⟩⟩
    exact ⟨z, hxz.1, hyz.1⟩
  · have keep : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → G.Adj y z →
        x = v → y ∉ A := by
      intro x hx y hy z hz xy xz yz ex hyA
      subst x
      have hzA : z ∉ A := fun h => hi hyA h yz.ne yz
      have fvz : F.Adj v z := ⟨xz, fun _ => hzA, fun e => (xz.ne e.symm).elim⟩
      obtain ⟨c, vc, zc⟩ := hpair v hx z hz fvz
      exact vc.2.1 rfl (closed y hyA z xz yz c vc.1 zc.1)
    intro x hx y hy z hz xy xz yz
    exact htri x hx y hy z hz
      ⟨xy, keep x hx y hy z hz xy xz yz, keep y hy x hx z hz xy.symm yz xz⟩
      ⟨xz, keep x hx z hz y hy xz xy yz.symm, keep z hz x hx y hy xz.symm yz.symm xy⟩
      ⟨yz, keep y hy z hz x hx yz xy.symm xz.symm, keep z hz y hy x hx yz.symm xz.symm xy.symm⟩

/-- Minimize first on the number of vertices and then under edge inclusion. -/
lemma find_set (h1 : H1) (h2 : H2) (n : ℕ) (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), Erdos151.H n ≤ S.card ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z) := by
  let Good := fun (m : ℕ) (F : SimpleGraph (Fin m)) (S : Finset (Fin m)) =>
    (∀ x ∈ S, ∀ y ∈ S, F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, F.Adj x y → F.Adj x z → ¬ F.Adj y z)
  let P := fun (m : ℕ) (F : SimpleGraph (Fin m)) =>
    ∃ S : Finset (Fin m), Erdos151.H m ≤ S.card ∧ Good m F S
  change P n G
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hbad
    let failures := {F : SimpleGraph (Fin n) | F.CliqueFree 4 ∧ ¬ P n F}
    obtain ⟨K, hmin⟩ := failures.toFinite.exists_minimal ⟨G, h4, hbad⟩
    have hk : K.CliqueFree 4 := hmin.1.1
    have fail : ¬ P n K := hmin.1.2
    have ram : ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 → ¬ (K \ F).CliqueFree 3 :=
      fun F hf hb => fail (h1 n K F hf hb)
    -- On a proper subset, a common neighbour in the smaller graph remains
    -- a common neighbour after mapping the vertices back.
    have smaller (v : Fin n) (U : Finset (Fin n)) (hv : v ∉ U) :
        ∃ S ⊆ U, Erdos151.H U.card ≤ S.card ∧ Good n K S := by
      have hlt : U.card < n := by
        simpa using (card_lt_iff_ne_univ U).mpr (fun e => hv (e.symm ▸ mem_univ v))
      let f : Fin U.card ↪ Fin n := (U.orderEmbOfFin rfl).toEmbedding
      have hf : (K.comap f).CliqueFree 4 :=
        CliqueFree.comap (SimpleGraph.Embedding.comap f K).isContained hk
      obtain ⟨T, ht, ep, nt⟩ := ih U.card hlt (K.comap f) hf
      refine ⟨T.map f, ?_, by rwa [card_map], ?_, ?_⟩
      · intro x hx
        obtain ⟨a, _, rfl⟩ := mem_map.mp hx
        exact U.orderEmbOfFin_mem rfl a
      · intro x hx y hy xy
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        obtain ⟨c, ac, bc⟩ := ep a ha b hb xy
        exact ⟨f c, ac, bc⟩
      · intro x hx y hy z hz xy xz yz
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        obtain ⟨c, hc, rfl⟩ := mem_map.mp hz
        exact nt a ha b hb c hc xy xz yz
    apply fail
    refine h2 n K hk ?_ ?_ ram ?_ ?_
    · have ht : ¬ K.CliqueFree 3 := by
        intro h
        exact ram K h (CliqueFree.anti sdiff_le h)
      obtain ⟨t, hc⟩ := not_forall_not.mp ht
      obtain ⟨v, _, _, _, _, _, _⟩ := is3Clique_iff.mp hc
      obtain ⟨S, _, hs, good⟩ := smaller v (univ.erase v) (notMem_erase _ _)
      rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hs
      exact lt_of_not_ge fun h => fail ⟨S, h.trans hs, good⟩
    · intro v
      apply lt_of_not_ge
      intro h
      apply fail
      have adj : ∀ x ∈ K.neighborFinset v, K.Adj v x :=
        fun x hx => (K.mem_neighborFinset v x).mp hx
      refine ⟨K.neighborFinset v, h, ?_, ?_⟩
      · exact fun x hx y hy _ => ⟨v, (adj x hx).symm, (adj y hy).symm⟩
      · intro x hx y hy z hz xy xz yz
        have tri : K.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩
        apply hk _ (tri.insert (a := v) ?_)
        simpa [forall_mem_insert] using
          And.intro (adj x hx) (And.intro (adj y hy) (adj z hz))
    · intro v A hne hi ha
      by_contra! closed
      obtain ⟨F, hF, lift⟩ := peel n K v A hne hi ha closed
      have pf : P n F := by
        by_contra h
        exact hF.not_ge (hmin.2 (show F ∈ failures from ⟨CliqueFree.anti hF.le hk, h⟩) hF.le)
      obtain ⟨S, hs, ep, nt⟩ := pf
      exact fail ⟨S, hs, lift S ep nt⟩
    · intro v U hv pair link
      obtain ⟨S, hsub, hs, ep, nt⟩ := smaller v U hv
      have hvS : v ∉ S := fun h => hv (hsub h)
      apply lt_of_not_ge
      intro h
      apply fail
      refine ⟨insert v S, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hvS]
        exact h.trans (Nat.add_le_add_right hs 1)
      · intro x hx y hy xy
        rcases mem_insert.mp hx with rfl | hxS
        · rcases mem_insert.mp hy with rfl | hyS
          · exact (xy.ne rfl).elim
          · exact pair y (hsub hyS) xy
        rcases mem_insert.mp hy with rfl | hyS
        · obtain ⟨z, yz, xz⟩ := pair x (hsub hxS) xy.symm
          exact ⟨z, xz, yz⟩
        exact ep x hxS y hyS xy
      · intro x hx y hy z hz xy xz yz
        rcases mem_insert.mp hx with rfl | hxS
        · exact link y (hsub ((mem_insert.mp hy).resolve_left xy.ne.symm))
            z (hsub ((mem_insert.mp hz).resolve_left xz.ne.symm)) xy xz yz
        rcases mem_insert.mp hy with rfl | hyS
        · exact link x (hsub hxS) z (hsub ((mem_insert.mp hz).resolve_left yz.ne.symm))
            xy.symm yz xz
        rcases mem_insert.mp hz with rfl | hzS
        · exact link x (hsub hxS) y (hsub hyS) xz.symm yz.symm xy
        exact nt x hxS y hyS z hzS xy xz yz

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R4.H2 := by
  intro h1 h2 n G h4 _
  obtain ⟨S, hs, ep, nt⟩ := find_set h1 h2 n G h4
  have cover : G.IsCliqueTransversal Sᶜ := by
    intro t ht
    obtain ⟨⟨cl, mx⟩, size⟩ := ht
    simp
    by_contra! hsub
    have sub : t ⊆ S := fun _ h => hsub _ h
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp size
    have xy := cl hx hy ne
    obtain ⟨z, xz, yz⟩ := ep x (sub hx) y (sub hy) xy
    have larger : G.IsClique (↑(insert z t) : Set (Fin n)) := by
      rw [coe_insert]
      apply cl.insert
      intro w hw _
      by_cases ex : x = w
      · exact ex ▸ xz.symm
      by_cases ey : y = w
      · exact ey ▸ yz.symm
      exact (nt x (sub hx) y (sub hy) w (sub hw) xy (cl hx hw ex) (cl hy hw ey)).elim
    have hz : z ∈ t := mx larger (subset_insert z t) (mem_insert_self z t)
    exact nt x (sub hx) y (sub hy) z (sub hz) xy xz yz
  calc
    cliqueTransversalNumber G ≤ Sᶜ.card := Nat.sInf_le ⟨Sᶜ, cover, rfl⟩
    _ ≤ n - Erdos151.H n := by
      rw [card_compl, Fintype.card_fin]
      exact Nat.sub_le_sub_left hs n

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R4_H2_R2
