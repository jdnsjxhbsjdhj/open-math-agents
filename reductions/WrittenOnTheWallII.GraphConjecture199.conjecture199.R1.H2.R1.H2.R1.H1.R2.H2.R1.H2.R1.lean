import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-!
Eliminating connectivity six in the non-pentagon-colorable triangle-free step of
Written on the Wall II, Conjecture 199 (unrestricted graph order).

Alexander Richard Towell (@queelius) with Shannon (Antigravity).
Adapts the induced-pentagon, minimum-degree and tree-order framework from our
connectivity-five proof (#325327) and parent reductions (#325766, selius-lab R2,
Apache-2.0), and formalizes the iterative all-pentagons and induced-forest
exclusion at minimum degree six from ledger/evidence/wowii-199-pentagons
(Shannon, Codex GPT-6).

Main unrestricted-order result proved inside this reduction (no_k6):
  Every connected finite simple triangle-free graph with minimum degree at least 6,
  containing a pentagon, with largest induced tree at most 8, has independence
  number at most 7 (in fact every pentagon dominates G, and no 8-independent set
  exists). This eliminates vertexConnectivity G = 6 completely and splits the
  remaining frontier cleanly into H1 (vertexConnectivity G = 7) and
  H2 (8 <= vertexConnectivity G).
-/

-- Reduction WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1 of step WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2
-- Credit: @queelius

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | tail _ he ih =>
        rename_i a b hab
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y, hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK

omit [Fintype V] [DecidableEq V] in
private theorem singleton_isTree (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  have hmem : ∀ x : ↥(↑({v} : Finset V) : Set V), x.val = v :=
    fun x => Finset.mem_singleton.mp x.property
  let _ : Nonempty ↥(↑({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  let _ : Subsingleton ↥(↑({v} : Finset V) : Set V) :=
    ⟨fun x y => Subtype.ext ((hmem x).trans (hmem y).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem tree_add_unique_leaves (T S : Finset V)
    (hT : (G.induce (↑T : Set V)).IsTree)
    (hdis : Disjoint S T)
    (hi : G.IsIndepSet (S : Set V))
    (huniq : ∀ x ∈ S, ∃ v ∈ T, G.Adj x v ∧ ∀ y ∈ T, G.Adj x y → y = v) :
    (G.induce (↑(T ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | @insert a S haS ih =>
    have hST : Disjoint S T := hdis.mono_left (subset_insert _ _)
    have hSi : G.IsIndepSet (S : Set V) :=
      hi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have htree := ih hST hSi (fun x hx => huniq x (mem_insert_of_mem hx))
    obtain ⟨v, hvT, hav, hvuniq⟩ := huniq a (mem_insert_self a S)
    have haT : a ∉ T := fun h => Finset.disjoint_left.mp hdis (mem_insert_self _ _) h
    have haU : a ∉ (T ∪ S) := by simp [haS, haT]
    have hvU : v ∈ T ∪ S := mem_union.mpr (Or.inl hvT)
    have hnew := htree.induce_insert_of_unique_adj haU hvU hav (by
      intro y hy hay
      rcases mem_union.mp hy with hyT | hyS
      · exact hvuniq y hyT hay
      · exact (hi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rwa [union_insert]

omit [Fintype V] in
private theorem induced_p2_isTree {a b : V} (hab : G.Adj a b) :
    (G.induce (↑({a, b} : Finset V) : Set V)).IsTree := by
  have h1 := singleton_isTree (G := G) b
  have hna : a ∉ ({b} : Finset V) := by simp [hab.ne]
  exact h1.induce_insert_of_unique_adj hna (mem_singleton_self b) hab (by
    intro y hy _
    exact mem_singleton.mp hy)

omit [Fintype V] in
private theorem induced_p4_isTree {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (G.induce (↑({a, b, c, d} : Finset V) : Set V)).IsTree := by
  have h2 := induced_p2_isTree hcd
  have hnb : b ∉ ({c, d} : Finset V) := by simp [hbc.ne, hbd]
  have h3 := h2.induce_insert_of_unique_adj hnb (mem_insert_self c {d}) hbc (by
    intro y hy hby
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    · rw [mem_singleton.mp hy] at hby
      exact (hnbd hby).elim)
  have hna : a ∉ ({b, c, d} : Finset V) := by simp [hab.ne, hac, had]
  exact h3.induce_insert_of_unique_adj hna (mem_insert_self b {c, d}) hab (by
    intro y hy hay
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact (hnac hay).elim
    · rw [mem_singleton.mp hy] at hay
      exact (hnad hay).elim)

omit [Fintype V] in
private lemma no_triangle (htf : G.CliqueFree 3) {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  apply htf {x, y, z}
  constructor
  · intro a ha b hb hn
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hn rfl).elim | exact xy | exact xy.symm | exact xz | exact xz.symm |
        exact yz | exact yz.symm
  · simp [xy.ne, xz.ne, yz.ne]

private lemma deg_le_seven [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (ht : largestInducedTreeSize G ≤ 8) (v : V) :
    (G.neighborFinset v).card ≤ 7 := by
  let S := G.neighborFinset v
  have hdis : Disjoint S {v} := by
    rw [disjoint_singleton_right]
    simp [S]
  have hi : G.IsIndepSet (S : Set V) := by
    intro x hx y hy _ hxy
    exact no_triangle htf ((G.mem_neighborFinset v x).mp hx)
      ((G.mem_neighborFinset v y).mp hy) hxy
  have htree := tree_add_unique_leaves {v} S (singleton_isTree v) hdis hi (by
    intro x hx
    refine ⟨v, mem_singleton_self v, ((G.mem_neighborFinset v x).mp hx).symm, ?_⟩
    intro y hy _
    exact mem_singleton.mp hy)
  have hc := (card_le_largestInducedTreeSize htree).trans ht
  rw [card_union_of_disjoint hdis.symm, card_singleton] at hc
  dsimp only [S] at hc
  omega

omit [Fintype V] in
private theorem exists_induced_c5 (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    ∃ v : Fin 5 → V, Function.Injective v ∧
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) := by
  obtain ⟨a, p, hp, hlen⟩ := h5
  cases p with
  | nil => simp at hlen
  | @cons _ b _ hab p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ c _ hbc p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ d _ hcd p3 =>
        cases p3 with
        | nil => simp at hlen
        | @cons _ e _ hde p4 =>
          cases p4 with
          | nil => simp at hlen
          | @cons _ f _ hef p5 =>
            cases p5 with
            | cons _ _ => simp at hlen
            | nil =>
              have hnd : [b, c, d, e, a].Nodup := by
                simpa using hp.support_nodup
              let v : Fin 5 → V := ![a, b, c, d, e]
              have hinj : Function.Injective v := by
                intro i j hij
                fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;>
                  (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    not_or] at hnd; tauto)
              have hadj_succ : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
                intro i
                fin_cases i
                · exact hab
                · exact hbc
                · exact hcd
                · exact hde
                · exact hef
              have hno_two : ∀ i : Fin 5, ¬ G.Adj (v i) (v (i + 2)) := by
                intro i hadj
                have h1 := hadj_succ i
                have h2 : G.Adj (v (i + 1)) (v (i + 2)) :=
                  (show i + 1 + 1 = i + 2 by fin_cases i <;> decide) ▸ hadj_succ (i + 1)
                exact no_triangle htf h1 hadj h2
              refine ⟨v, hinj, fun i j => ?_⟩
              constructor
              · intro h
                by_contra hnot
                fin_cases i <;> fin_cases j <;> simp at hnot <;>
                  first
                  | exact h.ne rfl
                  | exact hno_two 0 h
                  | exact hno_two 1 h
                  | exact hno_two 2 h
                  | exact hno_two 3 h
                  | exact hno_two 4 h
                  | exact hno_two 0 h.symm
                  | exact hno_two 1 h.symm
                  | exact hno_two 2 h.symm
                  | exact hno_two 3 h.symm
                  | exact hno_two 4 h.symm
              · rintro (rfl | rfl)
                · exact hadj_succ i
                · exact (hadj_succ j).symm

/- Joining two disjoint induced trees across a unique bridge edge yields an induced tree. -/
omit [Fintype V] in
private def liftWalk {S T : Finset V} (hST : S ⊆ T) :
    ∀ {x y : ↥(↑S : Set V)}, (G.induce (↑S : Set V)).Walk x y →
      (G.induce (↑T : Set V)).Walk ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩
  | _, _, .nil => .nil
  | x, _, .cons (v := z) h q =>
    .cons (show (G.induce (↑T : Set V)).Adj ⟨x.1, hST x.2⟩ ⟨z.1, hST z.2⟩ from h) (liftWalk hST q)

omit [Fintype V] in
private lemma walk_no_cross {A B : Finset V} (_hdis : Disjoint A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = v) :
    let H := G.induce (↑(A ∪ B) : Set V)
    let u' : ↥(↑(A ∪ B) : Set V) := ⟨u, mem_union_left B hu⟩
    let v' : ↥(↑(A ∪ B) : Set V) := ⟨v, mem_union_right A hv⟩
    ∀ {x y : ↥(↑(A ∪ B) : Set V)} (q : H.Walk x y),
      s(u', v') ∉ q.edges → (x.1 ∈ A ↔ y.1 ∈ A) := by
  intro H u' v' x y q hne
  induction q with
  | nil => exact Iff.rfl
  | @cons a b c hab q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hne
    have hstep : a.1 ∈ A ↔ b.1 ∈ A := by
      constructor
      · intro haA
        by_contra hbA
        have hbB : b.1 ∈ B := (mem_union.mp b.2).resolve_left hbA
        obtain ⟨rfl, rfl⟩ := huniq a.1 haA b.1 hbB hab
        exact hne.1 rfl
      · intro hbA
        by_contra haA
        have haB : a.1 ∈ B := (mem_union.mp a.2).resolve_left haA
        obtain ⟨rfl, rfl⟩ := huniq b.1 hbA a.1 haB hab.symm
        exact hne.1 Sym2.eq_swap
    exact hstep.trans (ih hne.2)

omit [Fintype V] in
private lemma split_walk_at_edge {W : Type} {K : SimpleGraph W} {e : Sym2 W} :
    ∀ {x y : W} (p : K.Walk x y), p.edges.Nodup → e ∈ p.edges →
      ∃ a b : W, s(a, b) = e ∧
        (∃ q1 : K.Walk x a, e ∉ q1.edges) ∧
        (∃ q2 : K.Walk b y, e ∉ q2.edges)
  | _, _, .nil, _, he => by simp at he
  | x, _, .cons (v := z) h q, hnd, he => by
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hmem
    · exact ⟨x, z, rfl, ⟨.nil, by simp⟩, ⟨q, hnd.1⟩⟩
    · obtain ⟨a, b, hab, ⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := split_walk_at_edge q hnd.2 hmem
      have hxz : e ≠ s(x, z) := fun hs => hnd.1 (hs ▸ hmem)
      exact ⟨a, b, hab, ⟨.cons h q1, by rw [Walk.edges_cons, List.mem_cons, not_or]; exact ⟨hxz, hq1⟩⟩, ⟨q2, hq2⟩⟩

omit [Fintype V] in
private lemma support_mem_of_not_edge {A B : Finset V} (hdis : Disjoint A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = v) :
    let H := G.induce (↑(A ∪ B) : Set V)
    let u' : ↥(↑(A ∪ B) : Set V) := ⟨u, mem_union_left B hu⟩
    let v' : ↥(↑(A ∪ B) : Set V) := ⟨v, mem_union_right A hv⟩
    ∀ {x y : ↥(↑(A ∪ B) : Set V)} (q : H.Walk x y),
      s(u', v') ∉ q.edges → ∀ z ∈ q.support, (z.1 ∈ A ↔ x.1 ∈ A) := by
  intro H u' v' x y q hne
  induction q with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact Iff.rfl
  | @cons a b c hab q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hne
    have hstep : b.1 ∈ A ↔ a.1 ∈ A :=
      (walk_no_cross hdis hu hv huniq (.cons hab .nil)
        (by rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]; exact hne.1)).symm
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact Iff.rfl
    · exact (ih hne.2 z hz').trans hstep

omit [Fintype V] [DecidableEq V] in
private def restrictWalk {S T : Finset V} :
    ∀ {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
      (hp : ∀ z ∈ p.support, z.1 ∈ S),
      (G.induce (↑S : Set V)).Walk
        ⟨x.1, hp x (Walk.start_mem_support p)⟩
        ⟨y.1, hp y (Walk.end_mem_support p)⟩
  | _, _, .nil, _ => .nil
  | x, _, .cons (v := z) h q, hp =>
    .cons (show (G.induce (↑S : Set V)).Adj ⟨x.1, hp x (Walk.start_mem_support (.cons h q))⟩
        ⟨z.1, hp z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q))⟩ from h)
      (restrictWalk q (fun w hw => hp w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw)))

omit [Fintype V] [DecidableEq V] in
private lemma restrictWalk_support_map {S T : Finset V}
    {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) :
    (restrictWalk p hp).support.map Subtype.val = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [restrictWalk, Walk.support_cons, List.map_cons]
    congr 1
    exact ih _

omit [Fintype V] [DecidableEq V] in
private lemma restrictWalk_edges_map {S T : Finset V}
    {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) :
    (restrictWalk p hp).edges.map (Sym2.map Subtype.val) = p.edges.map (Sym2.map Subtype.val) := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [restrictWalk, Walk.edges_cons, List.map_cons]
    congr 1
    exact ih _

omit [Fintype V] [DecidableEq V] in
private lemma restrictWalk_length {S T : Finset V}
    {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) :
    (restrictWalk p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [restrictWalk, Walk.length_cons]
    congr 1
    exact ih _

omit [Fintype V] [DecidableEq V] in
private lemma isCycle_restrictWalk {S T : Finset V}
    {x : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x x)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) (hcyc : p.IsCycle) :
    (restrictWalk p hp).IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · have hmap := restrictWalk_edges_map p hp
    have hnd : (p.edges.map (Sym2.map Subtype.val)).Nodup :=
      hcyc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
    rw [← hmap] at hnd
    exact List.Nodup.of_map _ hnd
  · intro hnil
    have hl := restrictWalk_length p hp
    rw [hnil, Walk.length_nil] at hl
    cases p with
    | nil => exact hcyc.ne_nil rfl
    | cons _ _ => simp at hl
  · have hmap : (restrictWalk p hp).support.tail.map Subtype.val = p.support.tail.map Subtype.val := by
      rw [List.map_tail, List.map_tail, restrictWalk_support_map p hp]
    have hnd : (p.support.tail.map Subtype.val).Nodup :=
      hcyc.support_nodup.map Subtype.val_injective
    rw [← hmap] at hnd
    exact List.Nodup.of_map _ hnd

omit [Fintype V] in
private theorem isTree_union_bridge {A B : Finset V} (hdis : Disjoint A B)
    (hA : (G.induce (↑A : Set V)).IsTree) (hB : (G.induce (↑B : Set V)).IsTree)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) (huv : G.Adj u v)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = v) :
    (G.induce (↑(A ∪ B) : Set V)).IsTree := by
  let H := G.induce (↑(A ∪ B) : Set V)
  let u' : ↥(↑(A ∪ B) : Set V) := ⟨u, mem_union_left B hu⟩
  let v' : ↥(↑(A ∪ B) : Set V) := ⟨v, mem_union_right A hv⟩
  let _ : Nonempty ↥(↑(A ∪ B) : Set V) := ⟨u'⟩
  have hreach_u : ∀ x : ↥(↑(A ∪ B) : Set V), H.Reachable x u' := by
    intro x
    rcases mem_union.mp x.2 with hxA | hxB
    · obtain ⟨q⟩ := hA.connected ⟨x.1, hxA⟩ ⟨u, hu⟩
      exact ⟨liftWalk subset_union_left q⟩
    · obtain ⟨q⟩ := hB.connected ⟨x.1, hxB⟩ ⟨v, hv⟩
      have q' : H.Walk x v' := liftWalk subset_union_right q
      exact ⟨q'.append (.cons (show H.Adj v' u' from huv.symm) .nil)⟩
  refine ⟨⟨fun x y => (hreach_u x).trans (hreach_u y).symm⟩, ?_⟩
  intro w p hp
  by_cases he : s(u', v') ∈ p.edges
  · obtain ⟨a, b, hab, ⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := split_walk_at_edge p hp.edges_nodup he
    have hq21 : s(u', v') ∉ (q2.append q1).edges := by
      rw [Walk.edges_append, List.mem_append, not_or]
      exact ⟨hq2, hq1⟩
    have hiff := walk_no_cross hdis hu hv huniq (q2.append q1) hq21
    have hne : ¬ (u ∈ A ↔ v ∈ A) := by
      intro h
      exact Finset.disjoint_left.mp hdis (h.mp hu) hv
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne hiff.symm
    · exact hne hiff
  · have hsame := support_mem_of_not_edge hdis hu hv huniq p he
    rcases mem_union.mp w.2 with hwA | hwB
    · have hall : ∀ z ∈ p.support, z.1 ∈ A := fun z hz => (hsame z hz).mpr hwA
      exact hA.isAcyclic _ (isCycle_restrictWalk p hall hp)
    · have hwNA : w.1 ∉ A := fun h => Finset.disjoint_left.mp hdis h hwB
      have hall : ∀ z ∈ p.support, z.1 ∈ B := fun z hz =>
        (mem_union.mp z.2).resolve_left (fun h => hwNA ((hsame z hz).mp h))
      exact hB.isAcyclic _ (isCycle_restrictWalk p hall hp)

/- Weighted path double-count at k = 6 (t(G) <= 8, alpha(G) >= 8). -/
private def path (k : Bool) (i : Fin 5) : Finset (Fin 5) :=
  if k then {i, i + 1, i + 2, i + 3} else {i, i + 1, i + 2}

private def cost (s e : Finset (Fin 5)) (k : Bool) (i : Fin 5) : ℕ :=
  if Disjoint e (path k i) ∧ (path k i ∩ s).card = 1 then 1 else 0

private def weight (s e : Finset (Fin 5)) : ℕ :=
  ∑ i, (2 * cost s e false i + cost s e true i)

set_option maxHeartbeats 2000000 in
private theorem cost_external : ∀ s : Finset (Fin 5),
    s.Nonempty → (∀ i ∈ s, i + 1 ∉ s) → weight s ∅ = 10 := by
  decide +kernel

private theorem cost_internal : ∀ j : Fin 5,
    weight (univ.filter fun i => i = j + 1 ∨ j = i + 1) {j} = 4 := by
  decide +kernel

private theorem cycle_alpha : ∀ s : Finset (Fin 5),
    (∀ i ∈ s, i + 1 ∉ s) → s.card ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 1100000 in
omit [Fintype V] in
private lemma path_tree (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (k : Bool) (i : Fin 5) :
    (G.induce (↑((path k i).image v) : Set V)).IsTree := by
  have h1 : G.Adj (v i) (v (i + 1)) := (ha _ _).mpr (Or.inl rfl)
  have h2 : G.Adj (v (i + 1)) (v (i + 2)) := (ha _ _).mpr (by fin_cases i <;> decide)
  have h3 : G.Adj (v (i + 2)) (v (i + 3)) := (ha _ _).mpr (by fin_cases i <;> decide)
  have n2 : ¬ G.Adj (v i) (v (i + 2)) := by rw [ha]; fin_cases i <;> decide
  have ne : v i ≠ v (i + 2) := fun h => absurd (hv h) (by fin_cases i <;> decide)
  cases k
  · rw [show path false i = {i, i + 1, i + 2} from rfl, image_insert, image_insert, image_singleton]
    apply (induced_p2_isTree h2).induce_insert_of_unique_adj
      (show v i ∉ ({v (i + 1), v (i + 2)} : Finset V) by simp [h1.ne, ne]) (mem_insert_self _ _) h1
    intro y hy hiy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · rfl
    · exact (n2 hiy).elim
  · rw [show path true i = {i, i + 1, i + 2, i + 3} from rfl,
      image_insert, image_insert, image_insert, image_singleton]
    exact induced_p4_isTree h1 h2 h3 n2
      (by rw [ha]; fin_cases i <;> decide) (by rw [ha]; fin_cases i <;> decide)
      ne (fun h => absurd (hv h) (by fin_cases i <;> decide))
      (fun h => absurd (hv h) (by fin_cases i <;> decide))

variable [DecidableRel G.Adj]

private def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin 5 → V) (x : V) :=
  univ.filter fun i => G.Adj x (v i)

private def place (v : Fin 5 → V) (x : V) := univ.filter fun i => v i = x

private lemma cost_path_le_eight (ht : largestInducedTreeSize G ≤ 8)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) (k : Bool) (i : Fin 5) :
    (∑ x ∈ I, cost (contacts G v x) (place v x) k i) + (path k i).card ≤ 8 := by
  let T := (path k i).image v
  let S := I.filter fun x =>
    Disjoint (place v x) (path k i) ∧ (path k i ∩ contacts G v x).card = 1
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun x hx h => ?_
    obtain ⟨j, hj, hjx⟩ := mem_image.mp h
    exact Finset.disjoint_left.mp (mem_filter.mp hx).2.1
      (mem_filter.mpr ⟨mem_univ _, hjx⟩) hj
  have hsi : G.IsIndepSet (S : Set V) := hi.mono (by exact_mod_cast filter_subset _ _)
  have ht' := tree_add_unique_leaves T S (path_tree v hv ha k i) hd hsi (by
    intro x hx
    obtain ⟨j, hj⟩ := card_eq_one.mp (mem_filter.mp hx).2.2
    have hj' := mem_inter.mp (hj.symm ▸ mem_singleton_self j :
      j ∈ path k i ∩ contacts G v x)
    refine ⟨v j, mem_image_of_mem _ hj'.1, (mem_filter.mp hj'.2).2, ?_⟩
    intro y hy hxy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    have hm : l ∈ path k i ∩ contacts G v x :=
      mem_inter.mpr ⟨hl, mem_filter.mpr ⟨mem_univ l, hxy⟩⟩
    rw [hj, mem_singleton] at hm
    rw [hm])
  have he := (card_le_largestInducedTreeSize ht').trans ht
  rw [card_union_of_disjoint hd.symm, show T.card = (path k i).card from
    card_image_of_injective _ hv, Nat.add_comm, show S.card = _ from card_filter _ _] at he
  exact he

private lemma dom_inter_eq_two (ht : largestInducedTreeSize G ≤ 8)
    (htf : G.CliqueFree 3) (hα : 8 ≤ G.indepNum)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (hdom : ∀ x : V, ∃ i, G.Adj x (v i)) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ 8 ≤ I.card ∧ (I ∩ univ.image v).card = 2 := by
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hi := hI.isIndepSet
  have hc := G.maximumIndepSet_card_eq_indepNum I hI
  let C := univ.image v
  let J := univ.filter fun i => v i ∈ I
  have hj : J.card ≤ 2 := by
    apply cycle_alpha
    intro i hu hw
    have he := (ha i (i + 1)).mpr (Or.inl rfl)
    exact hi (mem_filter.mp hu).2 (mem_filter.mp hw).2 he.ne he
  have hic : (I ∩ C).card ≤ 2 := by
    have hsub : I ∩ C ⊆ J.image v := by
      intro x hx
      obtain ⟨hi', hm⟩ := mem_inter.mp hx
      obtain ⟨i, hu, rfl⟩ := mem_image.mp hm
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hu, hi'⟩)
    exact (card_le_card hsub).trans (card_image_le.trans hj)
  have hw (x : V) : weight (contacts G v x) (place v x) + (if x ∈ C then 6 else 0) = 10 := by
    by_cases hx : x ∈ C
    · rw [if_pos hx]
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      have hp : place v (v j) = {j} := by ext; simp [place, hv.eq_iff]
      have hm : contacts G v (v j) = univ.filter fun i => i = j + 1 ∨ j = i + 1 := by
        ext; simp [contacts, ha]
      rw [hp, hm, cost_internal]
    · have hp : place v x = ∅ := by
        ext i
        have hn : v i ≠ x := fun he => hx (mem_image.mpr ⟨i, mem_univ _, he⟩)
        simp [place, hn]
      rw [hp, if_neg hx, Nat.add_zero]
      apply cost_external
      · obtain ⟨j, hj'⟩ := hdom x
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj'⟩⟩
      · intro i hi' hj'
        exact no_triangle htf (mem_filter.mp hi').2 (mem_filter.mp hj').2
          ((ha i (i + 1)).mpr (Or.inl rfl))
  have hup : (∑ x ∈ I, weight (contacts G v x) (place v x)) ≤ 70 := by
    unfold weight
    rw [sum_comm]
    have hb : ∀ k i, (path k i).card = if k then 4 else 3 := by decide +kernel
    have h70 : 70 = ∑ _i : Fin 5, (14 : ℕ) := by simp
    rw [h70]
    refine sum_le_sum fun i _ => ?_
    rw [sum_add_distrib, ← mul_sum]
    have h3 := cost_path_le_eight ht v hv ha I hi false i
    have h4 := cost_path_le_eight ht v hv ha I hi true i
    rw [hb] at h3 h4
    simp only [Bool.false_eq_true, ↓reduceIte] at h3 h4
    omega
  have hsum := sum_congr (s₁ := I) rfl (fun x _ => hw x)
  rw [sum_add_distrib, sum_ite_mem] at hsum
  simp only [sum_const, smul_eq_mul] at hsum
  have hic_eq : (I ∩ C).card = 2 := by omega
  exact ⟨I, hi, by omega, hic_eq⟩

omit [DecidableEq V] in
private lemma boundary (hg : G.Connected) (v : Fin 5 → V)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (hf : ∃ x : V, ∀ i, ¬ G.Adj x (v i)) :
    ∃ x y : V, (∀ i, ¬ G.Adj x (v i)) ∧ G.Adj x y ∧ ∃ i, G.Adj y (v i) := by
  obtain ⟨a, ha'⟩ := hf
  by_contra hn
  have spread (b : V) : ∀ i, ¬ G.Adj b (v i) := by
    have hr := (G.reachable_iff_reflTransGen a b).mp (hg a b)
    induction hr with
    | refl => exact ha'
    | tail _ he ih => exact fun i h => hn ⟨_, _, ih, he, i, h⟩
  exact spread (v 0) (0 + 1) ((ha _ _).mpr (Or.inl rfl))

/- Dihedral action on C5 contact masks and canonical missed-seed tuples. -/
private def validMasks : List ℕ := [0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20]
private def singMasks  : List ℕ := [0, 1, 2, 4, 8, 16]
private def domMasks   : List ℕ := [2, 8, 10, 16, 18]

private def dih (a : Fin 5) (flip : Bool) (i : Fin 5) : Fin 5 :=
  if flip then a - i else a + i

private theorem dih_inj : ∀ a : Fin 5, ∀ flip : Bool, Function.Injective (dih a flip) := by
  intro a flip i j h
  fin_cases a <;> cases flip <;> fin_cases i <;> fin_cases j <;> simp [dih] at h ⊢

private theorem dih_adj : ∀ a : Fin 5, ∀ flip : Bool, ∀ i j : Fin 5,
    (dih a flip j = dih a flip i + 1 ∨ dih a flip i = dih a flip j + 1) ↔
      (j = i + 1 ∨ i = j + 1) := by
  decide +kernel

private def pullRot1 : ℕ → ℕ
  | 0 => 0 | 1 => 16 | 2 => 1 | 4 => 2 | 5 => 18 | 8 => 4
  | 9 => 20 | 10 => 5 | 16 => 8 | 18 => 9 | 20 => 10 | _ => 0

private def pullFlip0 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 16 | 4 => 8 | 5 => 9 | 8 => 4
  | 9 => 5 | 10 => 20 | 16 => 2 | 18 => 18 | 20 => 10 | _ => 0

private def pullRot : ℕ → ℕ → ℕ
  | 0, m => m
  | 1, m => pullRot1 m
  | 2, m => pullRot1 (pullRot1 m)
  | 3, m => pullRot1 (pullRot1 (pullRot1 m))
  | 4, m => pullRot1 (pullRot1 (pullRot1 (pullRot1 m)))
  | _, _ => 0

private def pullMask (a : ℕ) (flip : Bool) (m : ℕ) : ℕ :=
  let r := pullRot a m
  if flip then pullFlip0 r else r

private def dihActions : List (ℕ × Bool) :=
  [(0, false), (1, false), (2, false), (3, false), (4, false),
   (0, true), (1, true), (2, true), (3, true), (4, true)]

private lemma nat_beq_true (a : ℕ) : Nat.beq a a = true := Nat.beq_eq.mpr rfl
private lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact h (Nat.beq_eq.mp h')
private lemma nat_ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact h (Nat.ble_eq.mp h')

private def insertSort (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertSort x ys

private def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSort x (sortList xs)

private def insertBy {α : Type} (key : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

private def sortByKey {α : Type} (key : α → ℕ) : List α → List α
  | [] => []
  | x :: xs => insertBy key x (sortByKey key xs)

private lemma perm_insertBy {α : Type} (key : α → ℕ) (x : α) (l : List α) :
    (insertBy key x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertBy]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma perm_sortByKey {α : Type} (key : α → ℕ) (l : List α) :
    (sortByKey key l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (perm_insertBy key x (sortByKey key xs)).trans (ih.cons x)

private lemma map_insertBy {α : Type} (key : α → ℕ) (x : α) (l : List α) :
    (insertBy key x l).map key = insertSort (key x) (l.map key) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertBy, List.map_cons, insertSort]
    by_cases h : key x ≤ key y
    · simp [h, Nat.ble_eq]
    · have hf : Nat.ble (key x) (key y) = false := nat_ble_false h
      simp [h, hf, ih]

private lemma map_sortByKey {α : Type} (key : α → ℕ) (l : List α) :
    (sortByKey key l).map key = sortList (l.map key) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortByKey, List.map_cons, sortList, map_insertBy, ih]

private def lexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if Nat.beq x y then lexLe xs ys else Nat.ble x y

private def minLex : List (List ℕ) → List ℕ
  | [] => []
  | [x] => x
  | x :: xs =>
    let m := minLex xs
    if lexLe x m then x else m

private def canon6 (xs : List ℕ) : List ℕ :=
  minLex (dihActions.map fun p => sortList (xs.map (pullMask p.1 p.2)))

/- 44-bit packed histogram keys for O(1) sub-multiset testing in checkMissFast. -/
private def maskWeight : ℕ → ℕ
  | 0 => 0x1 | 1 => 0x10 | 2 => 0x100 | 4 => 0x1000 | 5 => 0x10000
  | 8 => 0x100000 | 9 => 0x1000000 | 10 => 0x10000000 | 16 => 0x100000000
  | 18 => 0x1000000000 | 20 => 0x10000000000 | _ => 0

private def maskKey : List ℕ → ℕ
  | [] => 0
  | m :: ms => maskWeight m + maskKey ms

private def subKey (a b : ℕ) : Bool :=
  Nat.beq ((b + 0x88888888888 - a) &&& 0x88888888888) 0x88888888888

private lemma pullMask_inv : ∀ a : Fin 5, ∀ flip : Bool,
    ∃ p ∈ dihActions, ∀ m ∈ validMasks, pullMask p.1 p.2 (pullMask a.val flip m) = m := by
  decide +kernel

private lemma pullMask_valid : ∀ a : Fin 5, ∀ flip : Bool, ∀ m ∈ validMasks,
    pullMask a.val flip m ∈ validMasks := by
  decide +kernel

private lemma pullMask_sing : ∀ a : Fin 5, ∀ m ∈ singMasks,
    pullMask a.val false m ∈ singMasks := by
  decide +kernel

private lemma pullMask_pair_to_five : ∀ m ∈ validMasks, m ∉ singMasks →
    ∃ a : Fin 5, pullMask a.val false m = 5 := by
  decide +kernel

private lemma pullMask_sing_to_one : ∀ m ∈ singMasks, m ≠ 0 →
    ∃ a : Fin 5, pullMask a.val false m = 1 := by
  decide +kernel

private lemma minLex_mem : ∀ {l : List (List ℕ)}, l ≠ [] → minLex l ∈ l
  | [], h => (h rfl).elim
  | [x], _ => List.mem_singleton_self x
  | x :: y :: xs, _ => by
    simp only [minLex]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (minLex_mem (List.cons_ne_nil y xs))

private lemma canon6_mem (xs : List ℕ) :
    ∃ p ∈ dihActions, canon6 xs = sortList (xs.map (pullMask p.1 p.2)) := by
  have hne : (dihActions.map fun p => sortList (xs.map (pullMask p.1 p.2))) ≠ [] := by
    simp [dihActions]
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (minLex_mem hne)
  exact ⟨p, hp, he.symm⟩

private lemma count_insertSort (x a : ℕ) (l : List ℕ) :
    (insertSort x l).count a = (x :: l).count a := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSort]
    split
    · rfl
    · simp only [List.count_cons, ih]
      omega

private lemma count_sortList (a : ℕ) (l : List ℕ) : (sortList l).count a = l.count a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sortList, count_insertSort, List.count_cons, List.count_cons, ih]

private lemma length_insertSort (x : ℕ) (l : List ℕ) : (insertSort x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSort]
    split
    · rfl
    · simp [ih]

private lemma length_sortList (l : List ℕ) : (sortList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [sortList, length_insertSort, ih, List.length_cons]

private lemma mem_insertSort {x a : ℕ} {l : List ℕ} :
    a ∈ insertSort x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertSort]
  | cons y ys ih =>
    simp only [insertSort]
    split
    · simp
    · simp [ih, or_left_comm]

private lemma mem_sortList {a : ℕ} {l : List ℕ} : a ∈ sortList l ↔ a ∈ l := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => simp [sortList, mem_insertSort, ih]

private lemma sorted_insertSort {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertSort x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSort]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    simp only [insertSort]
    split
    · rename_i hxy
      have hle : x ≤ y := Nat.ble_eq.mp hxy
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hle
      · exact hle.trans (hl.1 z hz')
    · rename_i hxy
      have hgt : y < x := by
        have hnf : ¬ x ≤ y := fun h => hxy (Nat.ble_eq.mpr h)
        omega
      rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro z hz
      rcases mem_insertSort.mp hz with rfl | hz'
      · omega
      · exact hl.1 z hz'

private lemma sorted_sortList (l : List ℕ) : (sortList l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => exact sorted_insertSort ih

private lemma sortList_perm_eq {xs ys : List ℕ} (h : xs.Perm ys) :
    sortList xs = sortList ys := by
  have hcnt : ∀ a, (sortList xs).count a = (sortList ys).count a := by
    intro a
    rw [count_sortList, count_sortList]
    exact List.perm_iff_count.mp h a
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (sorted_sortList _) (sorted_sortList _) (List.perm_iff_count.mpr hcnt)

private lemma canon6_perm {xs ys : List ℕ} (h : xs.Perm ys) : canon6 xs = canon6 ys := by
  unfold canon6
  congr 1
  apply List.map_congr_left
  intro p _
  exact sortList_perm_eq (h.map _)

private lemma lexLe_refl (l : List ℕ) : lexLe l l = true := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [lexLe, ih]

private lemma lexLe_trans {a b c : List ℕ} (h1 : lexLe a b = true) (h2 : lexLe b c = true) :
    lexLe a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLe] at h1
    | cons y ys =>
      cases c with
      | nil => simp [lexLe] at h2
      | cons z zs =>
        simp only [lexLe] at h1 h2 ⊢
        by_cases hxy : x = y
        · subst hxy
          simp only [nat_beq_true, ↓reduceIte] at h1
          by_cases hyz : x = z
          · subst hyz
            simp only [nat_beq_true, ↓reduceIte] at h2 ⊢
            exact ih h1 h2
          · simp only [nat_beq_false hyz, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
            exact h2
        · simp only [nat_beq_false hxy, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h1
          by_cases hyz : y = z
          · subst hyz
            simp only [nat_beq_false hxy, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq]
            exact h1
          · simp only [nat_beq_false hyz, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h2
            have hxz : x ≠ z := by omega
            simp only [nat_beq_false hxz, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq]
            omega

private lemma lexLe_total (a b : List ℕ) : lexLe a b = true ∨ lexLe b a = true := by
  induction a generalizing b with
  | nil => left; rfl
  | cons x xs ih =>
    cases b with
    | nil => right; rfl
    | cons y ys =>
      simp only [lexLe]
      by_cases hxy : x = y
      · subst hxy; simp only [nat_beq_true, ↓reduceIte]; exact ih ys
      · simp only [nat_beq_false hxy, nat_beq_false (Ne.symm hxy), Bool.false_eq_true,
          ↓reduceIte, Nat.ble_eq]
        omega

private lemma lexLe_antisymm {a b : List ℕ} (h1 : lexLe a b = true) (h2 : lexLe b a = true) :
    a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp [lexLe] at h2
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLe] at h1
    | cons y ys =>
      simp only [lexLe] at h1 h2
      by_cases hxy : x = y
      · subst hxy
        simp only [nat_beq_true, ↓reduceIte] at h1 h2
        rw [ih h1 h2]
      · simp only [nat_beq_false hxy, nat_beq_false (Ne.symm hxy), Bool.false_eq_true,
          ↓reduceIte, Nat.ble_eq] at h1 h2
        omega

private lemma minLex_le : ∀ {l : List (List ℕ)} {x : List ℕ}, x ∈ l → lexLe (minLex l) x = true
  | [], _, hx => by simp at hx
  | [a], x, hx => by
    rw [List.mem_singleton.mp hx]; exact lexLe_refl a
  | a :: b :: xs, x, hx => by
    simp only [minLex]
    rcases List.mem_cons.mp hx with rfl | hx'
    · split
      · exact lexLe_refl _
      · rename_i h
        rcases lexLe_total _ (minLex (b :: xs)) with h1 | h2
        · exact (h h1).elim
        · exact h2
    · have hm := minLex_le hx'
      split
      · rename_i h; exact lexLe_trans h hm
      · exact hm

private lemma pullMask_comp : ∀ p ∈ dihActions, ∀ q ∈ dihActions,
    ∃ r ∈ dihActions, ∀ m ∈ validMasks, pullMask p.1 p.2 (pullMask q.1 q.2 m) = pullMask r.1 r.2 m := by
  decide +kernel

private lemma canon6_dih_inv {xs : List ℕ} (hxs : ∀ m ∈ xs, m ∈ validMasks)
    (a : Fin 5) (flip : Bool) :
    canon6 (xs.map (pullMask a.val flip)) = canon6 xs := by
  have ha_mem : (a.val, flip) ∈ dihActions := by
    fin_cases a <;> cases flip <;> decide
  have hle1 : lexLe (canon6 xs) (canon6 (xs.map (pullMask a.val flip))) = true := by
    obtain ⟨p, hp, hcp⟩ := canon6_mem (xs.map (pullMask a.val flip))
    obtain ⟨r, hr, hcomp⟩ := pullMask_comp p hp (a.val, flip) ha_mem
    have hEq : canon6 (xs.map (pullMask a.val flip)) = sortList (xs.map (pullMask r.1 r.2)) := by
      rw [hcp, List.map_map]
      congr 1
      exact List.map_congr_left fun m hm => hcomp m (hxs m hm)
    rw [hEq]
    exact minLex_le (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hle2 : lexLe (canon6 (xs.map (pullMask a.val flip))) (canon6 xs) = true := by
    obtain ⟨q, hq, hcq⟩ := canon6_mem xs
    obtain ⟨inv, hinv_mem, hinv_eq⟩ := pullMask_inv a flip
    obtain ⟨r, hr, hcomp⟩ := pullMask_comp q hq inv hinv_mem
    have hEq : canon6 xs = sortList ((xs.map (pullMask a.val flip)).map (pullMask r.1 r.2)) := by
      rw [hcq, List.map_map]
      congr 1
      apply List.map_congr_left
      intro m hm
      have hvm := pullMask_valid a flip m (hxs m hm)
      simp only [Function.comp_apply]
      rw [← hcomp _ hvm, hinv_eq m (hxs m hm)]
    rw [hEq]
    exact minLex_le (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact lexLe_antisymm hle2 hle1

private lemma maskKey_eq_sum (xs : List ℕ) (hxs : ∀ m ∈ xs, m ∈ validMasks) :
    maskKey xs = ∑ i : Fin 11, xs.count (validMasks.getD i.val 0) * 16 ^ i.val := by
  induction xs with
  | nil => simp [maskKey]
  | cons m ms ih =>
    have h1 : maskWeight m =
        ∑ i : Fin 11, (if m == validMasks.getD i.val 0 then 1 else 0) * 16 ^ i.val := by
      have hm := hxs m List.mem_cons_self
      simp only [validMasks, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [maskWeight, Fin.sum_univ_succ, validMasks]
    rw [maskKey, h1, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [List.count_cons, Nat.add_mul]
    by_cases he : m = validMasks.getD i.val 0
    · simp [he]; omega
    · simp [Nat.add_comm]

private lemma subKey_of_count_le {a b : List ℕ}
    (ha : ∀ m ∈ a, m ∈ validMasks) (hb : ∀ m ∈ b, m ∈ validMasks)
    (hle : ∀ m ∈ validMasks, a.count m ≤ b.count m) (hblen : b.length ≤ 6) :
    subKey (maskKey a) (maskKey b) = true := by
  let c : ℕ → ℕ := fun i => 8 + b.count (validMasks.getD i 0) - a.count (validMasks.getD i 0)
  have hvm_all : ∀ i < 11, validMasks.getD i 0 ∈ validMasks := by
    intro i hi; interval_cases i <;> decide
  have hc_bd : ∀ i < 11, 8 ≤ c i ∧ c i < 16 := by
    intro i hi
    have h1 := hle _ (hvm_all i hi)
    have h2 : b.count (validMasks.getD i 0) ≤ 6 := (List.count_le_length).trans hblen
    dsimp only [c]
    omega
  have h8 : (0x88888888888 : ℕ) = ∑ i ∈ range 11, 8 * 16 ^ i := by
    norm_num [Finset.sum_range_succ]
  have hka : maskKey a = ∑ i ∈ range 11, a.count (validMasks.getD i 0) * 16 ^ i := by
    rw [maskKey_eq_sum a ha, Fin.sum_univ_eq_sum_range (fun i => a.count (validMasks.getD i 0) * 16 ^ i)]
  have hkb : maskKey b = ∑ i ∈ range 11, b.count (validMasks.getD i 0) * 16 ^ i := by
    rw [maskKey_eq_sum b hb, Fin.sum_univ_eq_sum_range (fun i => b.count (validMasks.getD i 0) * 16 ^ i)]
  have hdiff : maskKey b + 0x88888888888 - maskKey a = ∑ i ∈ range 11, c i * 16 ^ i := by
    rw [hkb, h8, hka, ← sum_add_distrib]
    apply Nat.sub_eq_of_eq_add
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi11 : i < 11 := mem_range.mp hi
    have hle_i := hle _ (hvm_all i hi11)
    dsimp only [c]
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1; omega
  unfold subKey
  rw [Nat.beq_eq, hdiff]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and]
  by_cases ht : (0x88888888888 : ℕ).testBit t = true
  · rw [ht, Bool.and_true]
    have ht_lt : t < 44 := by
      by_contra hge
      have hlt : (0x88888888888 : ℕ) < 2 ^ 44 := by norm_num
      rw [Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at ht
      simp at ht
    have ht_mod : t % 4 = 3 := by
      have hdec : (List.range 44).all (fun k => !(0x88888888888 : ℕ).testBit k || (k % 4 == 3)) = true := by
        decide +kernel
      have hmem := (List.all_eq_true.mp hdec) t (List.mem_range.mpr ht_lt)
      simpa [ht] using hmem
    set q := t / 4
    have hq : q < 11 := by omega
    have ht_eq : t = 4 * q + 3 := by omega
    have hlow : ∑ i ∈ range q, c i * 16 ^ i < 16 ^ q := by
      have aux : ∀ m ≤ 11, ∑ i ∈ range m, c i * 16 ^ i < 16 ^ m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [sum_range_succ]
          have hcm := (hc_bd m (by omega)).2
          have hprev := ihm (by omega)
          have hpow : 16 ^ (m + 1) = 16 ^ m * 16 := Nat.pow_succ 16 m
          have hle : c m * 16 ^ m ≤ 15 * 16 ^ m := Nat.mul_le_mul_right (16 ^ m) (by omega)
          omega
      exact aux q hq.le
    have hsplit : ∑ i ∈ range 11, c i * 16 ^ i =
        (∑ i ∈ range q, c i * 16 ^ i) + c q * 16 ^ q +
        16 ^ (q + 1) * (∑ j ∈ range (11 - (q + 1)), c (q + 1 + j) * 16 ^ j) := by
      have h1 : ∑ i ∈ range 11, c i * 16 ^ i =
          (∑ i ∈ range (q + 1), c i * 16 ^ i) +
          ∑ j ∈ range (11 - (q + 1)), c (q + 1 + j) * 16 ^ (q + 1 + j) := by
        rw [← sum_range_add, Nat.add_sub_cancel' (by omega)]
      rw [h1, sum_range_succ, mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.pow_add]; ring
    rw [hsplit, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ht_eq]
    have h2p : 2 ^ (4 * q + 3) = 8 * 16 ^ q := by
      rw [Nat.pow_add, Nat.pow_mul]; norm_num; ring
    have h16p : 16 ^ (q + 1) = 2 * (8 * 16 ^ q) := by
      rw [Nat.pow_succ]; ring
    rw [h2p, h16p]
    set L := ∑ i ∈ range q, c i * 16 ^ i
    set H := ∑ j ∈ range (11 - (q + 1)), c (q + 1 + j) * 16 ^ j
    have hcq := hc_bd q hq
    have hdiv : (L + c q * 16 ^ q + 2 * (8 * 16 ^ q) * H) / (8 * 16 ^ q) = 1 + 2 * H := by
      have hpos : 0 < 8 * 16 ^ q := by positivity
      have heq : L + c q * 16 ^ q + 2 * (8 * 16 ^ q) * H =
          (L + (c q - 8) * 16 ^ q) + (8 * 16 ^ q) * (1 + 2 * H) := by
        have : c q * 16 ^ q = (c q - 8) * 16 ^ q + 8 * 16 ^ q := by
          rw [← Nat.add_mul]; congr 1; omega
        linarith
      rw [heq, Nat.add_mul_div_left _ _ hpos]
      have hrem : L + (c q - 8) * 16 ^ q < 8 * 16 ^ q := by nlinarith
      rw [Nat.div_eq_of_lt hrem, Nat.zero_add]
    rw [hdiv]
    omega
  · have htf : (0x88888888888 : ℕ).testBit t = false := Bool.eq_false_iff.mpr ht
    simp [htf]

/- Finite labelled graphs, trees, forests, and fast kernel certificate verifier for k = 6. -/
private abbrev Rows := ℕ → ℕ

private def extend (r : Rows) (n m : ℕ) : Rows :=
  fun j => if Nat.beq j n then m else r j

private def edge (r : Rows) (i j : ℕ) : Bool :=
  if Nat.beq i j then false
  else if Nat.ble i j then (r j).testBit i
  else (r i).testBit j

private def neighbours (r : Rows) (n u : ℕ) : List ℕ :=
  (List.range n).filter (edge r u)

private def nbMask (r : Rows) (n i : ℕ) : ℕ :=
  (List.range n).foldl (fun acc j => if edge r i j then acc ||| 2 ^ j else acc) 0

private def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, w => (w % 16) :: unpack d (w / 16)

private lemma length_unpack (d w : ℕ) : (unpack d w).length = d := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih => simp [unpack, ih]

private def isTreeOrder (r : Rows) (n : ℕ) : List ℕ → Bool
  | [] => false
  | i :: rest => Nat.ble (i + 1) n &&
    (rest.isEmpty || (!rest.contains i &&
      ((rest.filter (edge r i)).length == 1) && isTreeOrder r n rest))

private def nodupB : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

private lemma nodup_of_nodupB {l : List ℕ} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, ih h.2⟩

private def splitByMask (b : ℕ) : ℕ → List ℕ → List ℕ → List (List ℕ)
  | _, [], acc => [acc.reverse]
  | _, [x], acc => [(x :: acc).reverse]
  | p, x :: xs, acc =>
    if b.testBit p then (x :: acc).reverse :: splitByMask b (p + 1) xs []
    else splitByMask b (p + 1) xs (x :: acc)

private def unpackForest (code : ℕ) : List (List ℕ) :=
  splitByMask (code / 2 ^ 32) 0 (unpack 8 (code % 2 ^ 32)) []

private lemma flatten_splitByMask (b : ℕ) :
    ∀ (p : ℕ) (xs acc : List ℕ), (splitByMask b p xs acc).flatten.length = acc.length + xs.length
  | _, [], acc => by simp [splitByMask]
  | _, [x], acc => by simp [splitByMask]
  | p, x :: y :: ys, acc => by
    simp only [splitByMask]
    split
    · simp only [List.flatten_cons, List.length_append, List.length_reverse, List.length_cons]
      rw [flatten_splitByMask b (p + 1) (y :: ys) []]
      simp; omega
    · rw [flatten_splitByMask b (p + 1) (y :: ys) (x :: acc)]
      simp; omega

private lemma length_flatten_unpackForest (code : ℕ) :
    (unpackForest code).flatten.length = 8 := by
  unfold unpackForest
  rw [flatten_splitByMask, length_unpack]
  rfl

private def noCrossEdges (r : Rows) : List (List ℕ) → Bool
  | [] => true
  | c :: cs =>
    cs.all (fun c' => c.all fun x => c'.all fun y => !edge r x y) && noCrossEdges r cs

private def validForest (r : Rows) (n : ℕ) (comps : List (List ℕ)) : Bool :=
  nodupB comps.flatten &&
  comps.all (isTreeOrder r n) &&
  noCrossEdges r comps

private def compMask (c : List ℕ) : ℕ :=
  c.foldl (fun a v => a ||| 2 ^ v) 0

private def forestKillsMask (fms : List ℕ) (m : ℕ) : Bool :=
  fms.all fun cm =>
    let x := m &&& cm
    !Nat.beq x 0 && Nat.beq (x &&& (x - 1)) 0

private def forestKills (comps : List (List ℕ)) (m : ℕ) : Bool :=
  comps.all fun c => (c.filter fun v => m.testBit v).length == 1

private def popCountAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, m, acc => popCountAux n (m / 2) (acc + m % 2)

private def twinReqFor (nbs : List ℕ) (u i : ℕ) : ℕ :=
  let ni := nbs.getD i 0
  (List.range i).foldl (fun acc j =>
    if !Nat.beq j u && Nat.beq (nbs.getD j 0) ni then acc ||| 2 ^ j else acc) 0

private def masksFast (dom : Bool) (r : Rows) (nbs : List ℕ) (forb u : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 0)]
  | i + 1 =>
    let prev := masksFast dom r nbs forb u i
    let cur :=
      if Nat.beq i u then
        let ri := r i
        let bit := 2 ^ i
        prev.flatMap fun mc =>
          if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 then [(mc.1 ||| bit, mc.2 + 1)] else []
      else if forb.testBit i then
        prev
      else
        let ri := r i
        let bit := 2 ^ i
        let treq := twinReqFor nbs u i
        prev.flatMap fun mc =>
          if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 && Nat.beq (mc.1 &&& treq) treq then
            [mc, (mc.1 ||| bit, mc.2 + 1)]
          else [mc]
    if dom && Nat.beq i 4 then cur.filter fun mc => !Nat.beq mc.1 0 else cur

private def forbMaskFast (nbs : List ℕ) (n u : ℕ) : ℕ :=
  let nu := nbs.getD u 0
  (List.range n).foldl (fun acc i =>
    if Nat.ble 7 (popCountAux n (nbs.getD i 0) 0) || nu.testBit i then acc ||| 2 ^ i else acc) 0

private def isTwinCanonWith (nbs : List ℕ) (n u m : ℕ) : Bool :=
  (List.range n).all fun i =>
    if i == u || !m.testBit i then true
    else
      let ni := nbs.getD i 0
      (List.range i).all fun j =>
        if j == u || nbs.getD j 0 != ni then true else m.testBit j

private def isTwinCanon (r : Rows) (n u m : ℕ) : Bool :=
  isTwinCanonWith ((List.range n).map (nbMask r n)) n u m

private def validCanonMasks (dom : Bool) (r : Rows) (n u : ℕ) : List ℕ :=
  let nbs := (List.range n).map (nbMask r n)
  let forb := forbMaskFast nbs n u
  (masksFast dom r nbs forb u n).map Prod.fst

private def contactOn (r : Rows) (c0 c1 c2 c3 c4 w : ℕ) : ℕ :=
  (if edge r w c0 then 1 else 0) +
  (if edge r w c1 then 2 else 0) +
  (if edge r w c2 then 4 else 0) +
  (if edge r w c3 then 8 else 0) +
  (if edge r w c4 then 16 else 0)

private def checkMissFast (dom : Bool) (live : List (List ℕ)) (liveKeys : List ℕ) (r : Rows) (n pk : ℕ) : Bool :=
  let c0 := pk % 16
  let c1 := (pk / 16) % 16
  let c2 := (pk / 256) % 16
  let c3 := (pk / 4096) % 16
  let c4 := (pk / 65536) % 16
  let u  := (pk / 1048576) % 16
  let dr := (pk / 16777216) % 16
  let cyc := [c0, c1, c2, c3, c4]
  cyc.all (fun x => Nat.ble (x + 1) n) &&
  nodupB cyc &&
  edge r c0 c1 && edge r c1 c2 && edge r c2 c3 && edge r c3 c4 && edge r c4 c0 &&
  Nat.ble (u + 1) n &&
  cyc.all (fun x => !edge r u x) &&
  if dom then true
  else
    let nbs := neighbours r n u
    if Nat.ble nbs.length 6 then
      let M := nbs.map (contactOn r c0 c1 c2 c3 c4)
      let mKeys := dihActions.map fun p => maskKey (M.map (pullMask p.1 p.2))
      M.any (fun m => !Nat.beq m 0) && !mKeys.any fun mk => liveKeys.any fun sk => subKey mk sk
    else if Nat.beq nbs.length 7 then
      Nat.ble (dr + 1) 7 &&
      let M := (nbs.eraseIdx dr).map (contactOn r c0 c1 c2 c3 c4)
      M.any (fun m => !Nat.beq m 0) && !live.contains (canon6 M)
    else false

private inductive Cert
  | tree (order : ℕ)
  | miss (pack : ℕ)
  | ask (vertex : ℕ) (forests : List ℕ) (subtrees : List Cert)

private def covered {α : Type} (p : ℕ → α → Bool) : List ℕ → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | [m], c :: _ => p m c
  | m :: ms, c :: cs => p m c && covered p ms cs

private def verifyAux (dom : Bool) (live : List (List ℕ)) (liveKeys : List ℕ) :
    ℕ → Rows → ℕ → Cert → Bool
  | 0, _, _, _ => false
  | _ + 1, r, n, .tree w => isTreeOrder r n (unpack 9 w)
  | _ + 1, r, n, .miss pk => checkMissFast dom live liveKeys r n pk
  | d + 1, r, n, .ask u fs cs =>
    Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 6 &&
    let fComps := fs.map unpackForest
    fComps.all (validForest r n) &&
    let fMasks := fComps.map (·.map compMask)
    let surv := (validCanonMasks dom r n u).filter fun m =>
      !fMasks.any fun fm => forestKillsMask fm m
    covered (fun m c => verifyAux dom live liveKeys d (extend r n m) (n + 1) c) surv cs

private def verify (dom : Bool) (live : List (List ℕ)) (d : ℕ) (r : Rows) (n : ℕ) (c : Cert) : Bool :=
  verifyAux dom live (if dom then [] else live.map maskKey) d r n c

private lemma verify_ask_split {dom : Bool} {live : List (List ℕ)} {d : ℕ} {r : Rows} {n u : ℕ}
    {fs : List ℕ} {cs : List Cert} {surv : List ℕ}
    (hhead : (Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 6 &&
      (fs.map unpackForest).all (validForest r n)) = true)
    (hsurv : ((validCanonMasks dom r n u).filter fun m =>
      !((fs.map unpackForest).map (·.map compMask)).any fun fm => forestKillsMask fm m) = surv)
    (hcov : covered (fun m c => verify dom live d (extend r n m) (n + 1) c) surv cs = true) :
    verify dom live (d + 1) r n (.ask u fs cs) = true := by
  change (Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 6 &&
    ((fs.map unpackForest).all (validForest r n) &&
     covered (fun m c => verify dom live d (extend r n m) (n + 1) c)
       ((validCanonMasks dom r n u).filter fun m =>
         !((fs.map unpackForest).map (·.map compMask)).any fun fm => forestKillsMask fm m) cs)) = true
  rw [hsurv, hcov, Bool.and_true]
  exact hhead

/- Prefix-tree verifier for initial missed-seed 9-trees (avoids canon6 on dead tuples). -/
private inductive InitCert
  | tree (order : ℕ)
  | surv
  | branch (cs : List InitCert)

private def verifyInitGo (rec : Rows → ℕ → List ℕ → List ℕ → InitCert → Bool)
    (r : Rows) (n : ℕ) (chosen : List ℕ) : List ℕ → List InitCert → Bool
  | [], [] => true
  | m :: ms, c :: cs =>
    rec (extend r n (m + 32)) (n + 1) (m :: chosen) (m :: ms) c &&
    verifyInitGo rec r n chosen ms cs
  | _, _ => false

private def verifyInit (live : List (List ℕ)) :
    ℕ → Rows → ℕ → List ℕ → List ℕ → InitCert → Bool
  | _, r, n, _, _, .tree w => isTreeOrder r n (unpack 9 w)
  | 0, _, _, chosen, _, .surv => live.contains (canon6 chosen)
  | _ + 1, _, _, _, _, .surv => false
  | 0, _, _, _, _, .branch _ => false
  | rem + 1, r, n, chosen, alpha, .branch cs =>
    verifyInitGo (verifyInit live rem) r n chosen alpha cs

/- Soundness of Labelled embeddings, trees, forests, twin symmetry, and checkMissFast. -/
private structure Labelled (G : SimpleGraph V) (r : Rows) (n : ℕ) (f : ℕ → V) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  adj : ∀ i < n, ∀ j < n, edge r i j = true ↔ G.Adj (f i) (f j)

private lemma edge_self (r : Rows) (i : ℕ) : edge r i i = false := by
  simp [edge]

private lemma edge_of_lt (r : Rows) {i j : ℕ} (h : i < j) :
    edge r i j = (r j).testBit i := by
  have h1 : Nat.beq i j = false := nat_beq_false (Nat.ne_of_lt h)
  have h2 : Nat.ble i j = true := Nat.ble_eq.mpr h.le
  simp [edge, h1, h2]

private lemma edge_symm (r : Rows) (i j : ℕ) : edge r i j = edge r j i := by
  unfold edge
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hle : i ≤ j
    · have h1 : Nat.beq i j = false := nat_beq_false hij
      have h2 : Nat.beq j i = false := nat_beq_false (Ne.symm hij)
      have h3 : Nat.ble i j = true := Nat.ble_eq.mpr hle
      have h4 : Nat.ble j i = false := nat_ble_false (by omega)
      simp [h1, h2, h3, h4]
    · have h1 : Nat.beq i j = false := nat_beq_false hij
      have h2 : Nat.beq j i = false := nat_beq_false (Ne.symm hij)
      have h3 : Nat.ble i j = false := nat_ble_false (by omega)
      have h4 : Nat.ble j i = true := Nat.ble_eq.mpr (by omega)
      simp [h1, h2, h3, h4]

private lemma extend_self (r : Rows) (n m : ℕ) : extend r n m n = m := by
  simp [extend]

private lemma extend_ne (r : Rows) {n j : ℕ} (h : j ≠ n) (m : ℕ) : extend r n m j = r j := by
  simp [extend, nat_beq_false h]

private lemma edge_extend_lt (r : Rows) {n i j : ℕ} (hi : i < n) (hj : j < n) (m : ℕ) :
    edge (extend r n m) i j = edge r i j := by
  simp [edge, extend_ne r hi.ne, extend_ne r hj.ne]

private lemma foldl_or_bit (p : ℕ → Bool) :
    ∀ (l : List ℕ) (acc i : ℕ),
      (l.foldl (fun a j => if p j then a ||| 2 ^ j else a) acc).testBit i =
        (acc.testBit i || (l.contains i && p i)) := by
  intro l
  induction l with
  | nil => intro acc i; simp
  | cons x xs ih =>
    intro acc i
    simp only [List.foldl_cons, ih]
    by_cases hpx : p x = true
    · rw [if_pos hpx, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hxi : x = i
      · subst hxi; simp [hpx]
      · simp [hxi, Ne.symm hxi]
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      rw [if_neg hpx]
      by_cases hxi : x = i
      · subst hxi; simp [hpxf]
      · simp [Ne.symm hxi]

private lemma nbMask_testBit (r : Rows) (n i j : ℕ) :
    (nbMask r n i).testBit j = (decide (j < n) && edge r i j) := by
  unfold nbMask
  rw [foldl_or_bit (edge r i) (List.range n) 0 j]
  simp [List.mem_range]

private lemma testBit_div_two (m j : ℕ) : (m / 2).testBit j = m.testBit (j + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_div_eq_div_mul, Nat.pow_succ']

private lemma popCountAux_eq : ∀ (k m acc : ℕ),
    popCountAux k m acc = acc + ((List.range k).filter fun j => m.testBit j).length
  | 0, _, acc => by simp [popCountAux]
  | k + 1, m, acc => by
    rw [popCountAux, popCountAux_eq k (m / 2), List.range_succ_eq_map, List.filter_cons,
      List.filter_map]
    have hmap : ((List.range k).filter (fun j => m.testBit (j + 1))).length =
        ((List.range k).filter (fun j => (m / 2).testBit j)).length := by
      congr 1
      apply List.filter_congr
      intro j _
      exact (testBit_div_two m j).symm
    cases Nat.mod_two_eq_zero_or_one m with
    | inl h =>
      have h0 : m.testBit 0 = false := by rw [Nat.testBit_zero, h]; rfl
      simp [h, h0, Function.comp_def, hmap]
    | inr h =>
      have h0 : m.testBit 0 = true := by rw [Nat.testBit_zero, h]; rfl
      simp [h, h0, Function.comp_def, hmap]; omega

private lemma popCountAux_nbMask (r : Rows) (n i : ℕ) :
    popCountAux n (nbMask r n i) 0 = (neighbours r n i).length := by
  rw [popCountAux_eq, Nat.zero_add]
  unfold neighbours
  congr 1
  apply List.filter_congr
  intro j hj
  rw [nbMask_testBit, decide_eq_true (List.mem_range.mp hj), Bool.true_and]

private lemma forbMaskFast_testBit (r : Rows) (n u i : ℕ) (hu : u < n) :
    let nbs := (List.range n).map (nbMask r n)
    (forbMaskFast nbs n u).testBit i = true ↔
      i < n ∧ (7 ≤ (neighbours r n i).length ∨ edge r u i = true) := by
  intro nbs
  unfold forbMaskFast
  rw [foldl_or_bit _ (List.range n) 0 i]
  have hget : ∀ k < n, nbs.getD k 0 = nbMask r n k := fun k hk => by
    simp [nbs, List.getD_eq_getElem?_getD, hk]
  simp only [Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem,
    List.mem_range, Bool.or_eq_true, Nat.ble_eq]
  constructor
  · rintro ⟨hi, h⟩
    rw [hget i hi, hget u hu, popCountAux_nbMask, nbMask_testBit, decide_eq_true hi, Bool.true_and] at h
    exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    rw [hget i hi, hget u hu, popCountAux_nbMask, nbMask_testBit, decide_eq_true hi, Bool.true_and]
    exact h

private lemma twinReqFor_testBit (r : Rows) (n u i j : ℕ) (hi : i < n) :
    let nbs := (List.range n).map (nbMask r n)
    (twinReqFor nbs u i).testBit j = true ↔
      j < i ∧ j ≠ u ∧ nbMask r n j = nbMask r n i := by
  intro nbs
  unfold twinReqFor
  rw [foldl_or_bit _ (List.range i) 0 j]
  have hget : ∀ k < n, nbs.getD k 0 = nbMask r n k := fun k hk => by
    simp [nbs, List.getD_eq_getElem?_getD, hk]
  simp only [Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem,
    List.mem_range, Bool.not_eq_true', Nat.beq_eq]
  constructor
  · rintro ⟨hj, hju, hnb⟩
    rw [hget i hi, hget j (by omega)] at hnb
    exact ⟨hj, fun h => by subst h; simp at hju, hnb⟩
  · rintro ⟨hj, hju, hnb⟩
    refine ⟨hj, nat_beq_false hju, ?_⟩
    rw [hget i hi, hget j (by omega)]
    exact hnb

private lemma compMask_testBit (c : List ℕ) (v : ℕ) :
    (compMask c).testBit v = true ↔ v ∈ c := by
  unfold compMask
  have h := foldl_or_bit (fun _ => true) c 0 v
  simp only [Nat.zero_testBit, Bool.false_or, Bool.and_true, ite_true] at h
  rw [h, List.contains_iff_mem]

private lemma unique_bit_of_pow2 : ∀ (x : ℕ), x ≠ 0 → x &&& (x - 1) = 0 →
    ∀ a b : ℕ, x.testBit a = true → x.testBit b = true → a = b := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx hand a b ha hb
    by_cases hx1 : x = 1
    · subst hx1
      have h0 : ∀ t, (1 : ℕ).testBit t = true → t = 0 := fun t ht => by
        cases t with
        | zero => rfl
        | succ t =>
          have hlt : (1 : ℕ) < 2 ^ (t + 1) := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le t))
            omega
          rw [Nat.testBit_lt_two_pow hlt] at ht; simp at ht
      exact (h0 a ha).trans (h0 b hb).symm
    · have hmod : x % 2 = 0 := by
        by_contra hne
        have hdiv : (x - 1) / 2 = x / 2 := by omega
        have hpos : x / 2 ≠ 0 := by omega
        have h0 : (x &&& (x - 1)) / 2 = 0 := by rw [hand]
        have hbit : ∀ t, ((x &&& (x - 1)) / 2).testBit t = (x / 2).testBit t := by
          intro t
          rw [testBit_div_two, Nat.testBit_and, ← testBit_div_two, ← testBit_div_two, hdiv, Bool.and_self]
        apply hpos
        apply Nat.eq_of_testBit_eq
        intro t
        rw [← hbit t, h0, Nat.zero_testBit]
      have hkx : x / 2 < x := Nat.div_lt_self (by omega) (by decide)
      have hk0 : x / 2 ≠ 0 := by omega
      have hkand : (x / 2) &&& (x / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro t
        have hsub : (x - 1) / 2 = x / 2 - 1 := by omega
        rw [Nat.zero_testBit, Nat.testBit_and, ← hsub, testBit_div_two, testBit_div_two,
          ← Nat.testBit_and, hand, Nat.zero_testBit]
      have ha0 : a ≠ 0 := by
        intro hz; subst hz; rw [Nat.testBit_zero, hmod] at ha; simp at ha
      have hb0 : b ≠ 0 := by
        intro hz; subst hz; rw [Nat.testBit_zero, hmod] at hb; simp at hb
      have ha' : (x / 2).testBit (a - 1) = true := by
        rw [testBit_div_two, show a - 1 + 1 = a by omega]; exact ha
      have hb' : (x / 2).testBit (b - 1) = true := by
        rw [testBit_div_two, show b - 1 + 1 = b by omega]; exact hb
      have heq := ih (x / 2) hkx hk0 hkand (a - 1) (b - 1) ha' hb'
      omega

private lemma forestKills_of_mask {comps : List (List ℕ)} {m : ℕ}
    (hnd : comps.flatten.Nodup) (hk : forestKillsMask (comps.map compMask) m = true) :
    forestKills comps m = true := by
  unfold forestKills
  rw [List.all_eq_true]
  intro c hc
  rw [beq_iff_eq]
  unfold forestKillsMask at hk
  rw [List.all_eq_true] at hk
  have hcm := hk (compMask c) (List.mem_map_of_mem hc)
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hcm
  set x := m &&& compMask c
  have hx0 : x ≠ 0 := fun h => by rw [h] at hcm; simp at hcm
  have hex : ∃ v, x.testBit v = true := by
    by_contra hnone; push Not at hnone
    apply hx0; apply Nat.eq_of_testBit_eq; intro v
    rw [Nat.zero_testBit, Bool.eq_false_iff]; exact hnone v
  obtain ⟨v, hv⟩ := hex
  have hmem : ∀ w, w ∈ c.filter (fun u => m.testBit u) ↔ w = v := by
    intro w
    rw [List.mem_filter, ← compMask_testBit c w, ← Bool.and_eq_true, ← Nat.testBit_and]
    constructor
    · intro hw
      have hxw : x.testBit w = true := by
        dsimp only [x]; rw [Nat.testBit_and, Bool.and_eq_true]
        rw [Nat.testBit_and, Bool.and_eq_true] at hw
        exact ⟨hw.2, hw.1⟩
      exact unique_bit_of_pow2 x hx0 hcm.2 w v hxw hv
    · rintro rfl
      rw [Nat.testBit_and, Bool.and_eq_true]
      dsimp only [x] at hv
      rw [Nat.testBit_and, Bool.and_eq_true] at hv
      exact ⟨hv.2, hv.1⟩
  have hc_nd : c.Nodup := by
    clear hk hcm hx0 hv hmem
    induction comps with
    | nil => simp at hc
    | cons a as ih =>
      rw [List.flatten_cons, List.nodup_append] at hnd
      rcases List.mem_cons.mp hc with rfl | hcas
      · exact hnd.1
      · exact ih hnd.2.1 hcas
  have hf_nd : (c.filter fun u => m.testBit u).Nodup := hc_nd.filter _
  cases hf : c.filter (fun u => m.testBit u) with
  | nil =>
    have : v ∈ ([] : List ℕ) := hf ▸ (hmem v).mpr rfl
    simp at this
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l' =>
      rw [hf, List.nodup_cons] at hf_nd
      have ha : a = v := (hmem a).mp (by rw [hf]; simp)
      have hb : b = v := (hmem b).mp (by rw [hf]; simp)
      subst ha; subst hb
      exact (hf_nd.1 List.mem_cons_self).elim

private lemma pullMask_testBit (a : Fin 5) (flip : Bool) {m : ℕ} (hm : m ∈ validMasks) (i : ℕ) :
    (pullMask a.val flip m).testBit i =
      (decide (i < 5) && m.testBit (if flip then (a.val + 5 - i) % 5 else (a.val + i) % 5)) := by
  by_cases hi : i < 5
  · have hdec : ∀ (a : Fin 5) (flip : Bool), ∀ m ∈ validMasks, ∀ i : Fin 5,
        (pullMask a.val flip m).testBit i.val =
          m.testBit (if flip then (a.val + 5 - i.val) % 5 else (a.val + i.val) % 5) := by
      decide +kernel
    simpa [hi] using hdec a flip m hm ⟨i, hi⟩
  · have hlt : ∀ (a : Fin 5) (flip : Bool), ∀ m ∈ validMasks, pullMask a.val flip m < 2 ^ 5 := by
      decide +kernel
    rw [decide_eq_false hi, Bool.false_and,
      Nat.testBit_lt_two_pow ((hlt a flip m hm).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private lemma dih_val (a : Fin 5) (flip : Bool) (i : Fin 5) :
    (dih a flip i).val = if flip then (a.val + 5 - i.val) % 5 else (a.val + i.val) % 5 := by
  fin_cases a <;> cases flip <;> fin_cases i <;> decide

omit [Fintype V] [DecidableRel G.Adj] in
private lemma tree_of_order {n : ℕ} {r : Rows} {f : ℕ → V} (hl : Labelled G r n f)
    (l : List ℕ) (ht : isTreeOrder r n l = true) :
    (∀ i ∈ l, i < n) ∧ (l.toFinset.image f).card = l.length ∧
      (G.induce (↑(l.toFinset.image f) : Set V)).IsTree := by
  induction l with
  | nil => simp [isTreeOrder] at ht
  | cons i l ih =>
    rw [isTreeOrder, Bool.and_eq_true, Nat.ble_eq] at ht
    obtain ⟨hi, ht⟩ := ht
    have hi' : i < n := by omega
    by_cases h : l = []
    · subst l
      rw [show [i].toFinset = {i} by ext; simp, image_singleton]
      simpa [hi'] using singleton_isTree (G := G) (f i)
    have hempty : l.isEmpty = false := by simpa using h
    simp only [hempty, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ht
    obtain ⟨⟨hnot, hone⟩, hl'⟩ := ht
    have hne : i ∉ l := by simpa using hnot
    obtain ⟨hb, hc, htree⟩ := ih hl'
    have hn : f i ∉ l.toFinset.image f := by
      intro hm
      obtain ⟨j, hj, he⟩ := mem_image.mp hm
      have hj' := List.mem_toFinset.mp hj
      exact hne ((hl.inj j (hb j hj') i hi' he) ▸ hj')
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact hi'
      · exact hb _ hm
    · rw [List.toFinset_cons, image_insert, card_insert_of_notMem hn, hc, List.length_cons]
    · obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hone
      have hj' : j ∈ l.filter (edge r i) := by rw [hj]; simp
      obtain ⟨hm, he⟩ := List.mem_filter.mp hj'
      rw [List.toFinset_cons, image_insert]
      apply htree.induce_insert_of_unique_adj hn
        (mem_image_of_mem _ (List.mem_toFinset.mpr hm)) ((hl.adj _ hi' j (hb j hm)).mp he)
      intro y hy hay
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
      have hk' := List.mem_toFinset.mp hk
      have hm' : k ∈ l.filter (edge r i) :=
        List.mem_filter.mpr ⟨hk', (hl.adj i hi' k (hb k hk')).mpr hay⟩
      rw [hj, List.mem_singleton] at hm'
      rw [hm']

private def Outside (n : ℕ) (f : ℕ → V) (x : V) := ∀ i < n, f i ≠ x

private def observe (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (y : V) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if G.Adj y (f k) then observe G f y k ||| 2 ^ k else observe G f y k

omit [Fintype V] [DecidableEq V] in
private lemma observe_bit (f : ℕ → V) (y : V) (k i : ℕ) :
    (observe G f y k).testBit i = true ↔ i < k ∧ G.Adj y (f i) := by
  induction k with
  | zero => simp [observe]
  | succ k ih =>
    rw [observe]
    split
    · rename_i hk
      rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
      by_cases he : k = i
      · subst i; simp [hk]
      · rw [or_iff_left he, show (i < k + 1) = (i < k) by apply propext; omega]
    · rename_i hk
      rw [ih]
      by_cases he : k = i
      · subst i; simp [hk]
      · rw [show (i < k + 1) = (i < k) by apply propext; omega]

omit [Fintype V] [DecidableEq V] in
private lemma observe_lt_two_pow (f : ℕ → V) (y : V) (k : ℕ) :
    observe G f y k < 2 ^ k := by
  induction k with
  | zero => simp [observe]
  | succ k ih =>
    rw [observe]
    have hlt : observe G f y k < 2 ^ (k + 1) :=
      ih.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
    split
    · exact Nat.or_lt_two_pow hlt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
    · exact hlt

omit [Fintype V] [DecidableEq V] in
private lemma observe_five (f : ℕ → V) (y : V) {n : ℕ} (hn : 5 ≤ n) :
    observe G f y n % 32 = observe G f y 5 := by
  change observe G f y n % 2 ^ 5 = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq,
    observe_bit, observe_bit]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.trans_le hn, h.2⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma observe_dih (v : Fin 5 → V) (a : Fin 5) (flip : Bool) (y : V)
    (hm : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5 ∈ validMasks) :
    observe G (fun i => v (dih a flip ⟨i % 5, Nat.mod_lt _ (by decide)⟩)) y 5 =
      pullMask a.val flip (observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, observe_bit, pullMask_testBit a flip hm i, Bool.and_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hadj⟩
    refine ⟨hi, ?_⟩
    rw [observe_bit]
    have hlt : (dih a flip ⟨i, hi⟩).val < 5 := (dih a flip ⟨i, hi⟩).isLt
    rw [← dih_val a flip ⟨i, hi⟩]
    refine ⟨hlt, ?_⟩
    have hmod : i % 5 = i := Nat.mod_eq_of_lt hi
    have hmod2 : (dih a flip ⟨i, hi⟩).val % 5 = (dih a flip ⟨i, hi⟩).val := Nat.mod_eq_of_lt hlt
    simpa [Fin.ext_iff, hmod, hmod2] using hadj
  · rintro ⟨hi, hbit⟩
    rw [← dih_val a flip ⟨i, hi⟩, observe_bit] at hbit
    refine ⟨hi, ?_⟩
    have hmod : i % 5 = i := Nat.mod_eq_of_lt hi
    have hmod2 : (dih a flip ⟨i, hi⟩).val % 5 = (dih a flip ⟨i, hi⟩).val :=
      Nat.mod_eq_of_lt (dih a flip ⟨i, hi⟩).isLt
    simpa [Fin.ext_iff, hmod, hmod2] using hbit.2

omit [Fintype V] in
private lemma forestKills_tree {r : Rows} {n : ℕ} {f : ℕ → V} {y : V}
    (hl : Labelled G r n f) (ho : Outside n f y)
    (comps : List (List ℕ)) (hvf : validForest r n comps = true)
    (hk : forestKillsMask (comps.map compMask) (observe G f y n) = true) :
    let T := insert y (comps.flatten.toFinset.image f)
    T.card = comps.flatten.length + 1 ∧ (G.induce (↑T : Set V)).IsTree := by
  simp only [validForest, Bool.and_eq_true, List.all_eq_true] at hvf
  obtain ⟨⟨hndB, htrees⟩, hnc⟩ := hvf
  have hnd := nodup_of_nodupB hndB
  have hk' := forestKills_of_mask hnd hk
  simp only [forestKills, List.all_eq_true, beq_iff_eq] at hk'
  have aux : ∀ (cs : List (List ℕ)),
      cs.flatten.Nodup →
      (∀ c ∈ cs, isTreeOrder r n c = true) →
      noCrossEdges r cs = true →
      (∀ c ∈ cs, (c.filter fun v => (observe G f y n).testBit v).length = 1) →
      (∀ i ∈ cs.flatten, i < n) ∧
      (insert y (cs.flatten.toFinset.image f)).card = cs.flatten.length + 1 ∧
      (G.induce (↑(insert y (cs.flatten.toFinset.image f)) : Set V)).IsTree := by
    intro cs
    induction cs with
    | nil =>
      intro _ _ _ _
      refine ⟨by simp, by simp, ?_⟩
      simpa using singleton_isTree (G := G) y
    | cons c cs ih =>
      intro hndc htc hncc hkc
      rw [List.flatten_cons, List.nodup_append] at hndc
      rw [noCrossEdges, Bool.and_eq_true, List.all_eq_true] at hncc
      obtain ⟨hbd_c, hcard_c, htree_c⟩ := tree_of_order hl c (htc c List.mem_cons_self)
      obtain ⟨hbd_cs, hcard_cs, htree_cs⟩ := ih hndc.2.1
        (fun c' hc' => htc c' (List.mem_cons_of_mem _ hc')) hncc.2
        (fun c' hc' => hkc c' (List.mem_cons_of_mem _ hc'))
      let A := insert y (cs.flatten.toFinset.image f)
      let B := c.toFinset.image f
      have hdis : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hzB
        have hjc : j ∈ c := List.mem_toFinset.mp hj
        rcases mem_insert.mp hzA with hzy | hzcs
        · exact ho j (hbd_c j hjc) hzy
        · obtain ⟨i, hi, hij⟩ := mem_image.mp hzcs
          have hics : i ∈ cs.flatten := List.mem_toFinset.mp hi
          have heq : j = i := hl.inj j (hbd_c j hjc) i (hbd_cs i hics) hij.symm
          exact hndc.2.2 j hjc i hics heq
      obtain ⟨a, ha_eq⟩ := List.length_eq_one_iff.mp (hkc c List.mem_cons_self)
      have ha_mem : a ∈ c.filter (fun v => (observe G f y n).testBit v) := by rw [ha_eq]; simp
      obtain ⟨hac, hab⟩ := List.mem_filter.mp ha_mem
      have hy_a : G.Adj y (f a) := ((observe_bit f y n a).mp hab).2
      have huniq : ∀ x ∈ A, ∀ z ∈ B, G.Adj x z → x = y ∧ z = f a := by
        intro x hxA z hzB hxz
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hzB
        have hjc : j ∈ c := List.mem_toFinset.mp hj
        rcases mem_insert.mp hxA with hxy | hxcs
        · rw [hxy] at hxz ⊢
          have hjf : j ∈ c.filter (fun v => (observe G f y n).testBit v) :=
            List.mem_filter.mpr ⟨hjc, (observe_bit f y n j).mpr ⟨hbd_c j hjc, hxz⟩⟩
          rw [ha_eq, List.mem_singleton] at hjf
          exact ⟨rfl, congrArg f hjf⟩
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hxcs
          have hics : i ∈ cs.flatten := List.mem_toFinset.mp hi
          obtain ⟨c', hc's, hic'⟩ := List.mem_flatten.mp hics
          have hno := hncc.1 c' hc's
          simp only [List.all_eq_true, Bool.not_eq_true'] at hno
          have hf1 := hno j hjc i hic'
          have hf2 := (hl.adj j (hbd_c j hjc) i (hbd_cs i hics)).mpr hxz.symm
          rw [hf1] at hf2; simp at hf2
      have hunion : insert y ((c :: cs).flatten.toFinset.image f) = A ∪ B := by
        ext z
        simp only [A, B, List.flatten_cons, List.toFinset_append, image_union, mem_insert,
          mem_union]
        tauto
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [List.flatten_cons, List.mem_append] at hi
        rcases hi with hic | hics
        · exact hbd_c i hic
        · exact hbd_cs i hics
      · rw [hunion, card_union_of_disjoint hdis, hcard_cs, hcard_c, List.flatten_cons,
          List.length_append]
        omega
      · rw [hunion]
        exact isTree_union_bridge hdis htree_cs htree_c (mem_insert_self y _)
          (mem_image_of_mem _ (List.mem_toFinset.mpr hac)) hy_a huniq
  have hres := aux comps hnd htrees hnc hk'
  exact ⟨hres.2.1, hres.2.2⟩

omit [Fintype V] in
private lemma valid_c5_mask (htf : G.CliqueFree 3) (v : Fin 5 → V)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) (y : V) :
    observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5 ∈ validMasks := by
  have hlt : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5 < 32 :=
    observe_lt_two_pow _ y 5
  have hna : ∀ i : Fin 5,
      (observe G (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) y 5).testBit i.val = true →
      (observe G (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) y 5).testBit (i + 1).val = false := by
    intro i hi
    rw [Bool.eq_false_iff]
    intro hi1
    have h1 := ((observe_bit _ y 5 i.val).mp hi).2
    have h2 := ((observe_bit _ y 5 (i + 1).val).mp hi1).2
    have hm1 : (⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hm2 : (⟨(i + 1).val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i + 1 :=
      Fin.ext (Nat.mod_eq_of_lt (i + 1).isLt)
    rw [hm1] at h1; rw [hm2] at h2
    exact no_triangle htf h1 h2 ((ha i (i + 1)).mpr (Or.inl rfl))
  have hdec : ∀ m : Fin 32,
      (∀ i : Fin 5, m.val.testBit i.val = true → m.val.testBit (i + 1).val = false) →
      m.val ∈ validMasks := by decide +kernel
  exact hdec ⟨_, hlt⟩ hna

/- Swap two twins i, j != u in a Labelled embedding to reach twin-canonicality by descent on observe. -/
private def swapFn (f : ℕ → V) (i j : ℕ) : ℕ → V :=
  fun k => if k = i then f j else if k = j then f i else f k

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma labelled_swap {r : Rows} {n i j : ℕ} {f : ℕ → V}
    (hl : Labelled G r n f) (hi : i < n) (hj : j < n)
    (heq : nbMask r n i = nbMask r n j) :
    Labelled G r n (swapFn f i j) := by
  by_cases hij : i = j
  · subst hij
    have hfn : swapFn f i i = f := by funext k; by_cases hk : k = i <;> simp [swapFn, hk]
    rw [hfn]; exact hl
  have hnb : ∀ k < n, edge r i k = edge r j k := by
    intro k hk
    have hb := congrArg (fun m => m.testBit k) heq
    rw [nbMask_testBit, nbMask_testBit] at hb
    simpa [hk] using hb
  let sw : ℕ → ℕ := fun k => if k = i then j else if k = j then i else k
  have hsw_fn : ∀ k, swapFn f i j k = f (sw k) := fun k => by
    simp only [swapFn, sw]; split_ifs <;> rfl
  have hsw_inv : ∀ k, sw (sw k) = k := fun k => by
    simp only [sw]
    by_cases hki : k = i
    · rw [hki]; simp [Ne.symm hij]
    · by_cases hkj : k = j
      · rw [hkj]; simp [Ne.symm hij]
      · simp [hki, hkj]
  have hsw_lt : ∀ k < n, sw k < n := fun k hk => by
    simp only [sw]; split_ifs <;> assumption
  have hsw_edge : ∀ a < n, ∀ b < n, edge r (sw a) (sw b) = edge r a b := by
    intro a ha b hb
    by_cases hai : a = i
    · by_cases hbi : b = i
      · simp [sw, hai, hbi, edge_self]
      · by_cases hbj : b = j
        · simp [sw, hai, hbj, Ne.symm hij, edge_symm]
        · simp [sw, hai, hbi, hbj, (hnb b hb).symm]
    · by_cases haj : a = j
      · by_cases hbi : b = i
        · simp [sw, haj, hbi, Ne.symm hij, edge_symm]
        · by_cases hbj : b = j
          · simp [sw, haj, hbj, Ne.symm hij, edge_self]
          · simp [sw, haj, Ne.symm hij, hbi, hbj, hnb b hb]
      · by_cases hbi : b = i
        · simp only [sw, hai, haj, hbi, ↓reduceIte]
          rw [edge_symm r a j, ← hnb a ha, edge_symm r i a]
        · by_cases hbj : b = j
          · simp only [sw, hai, haj, hbj, Ne.symm hij, ↓reduceIte]
            rw [edge_symm r a i, hnb a ha, edge_symm r j a]
          · simp [sw, hai, haj, hbi, hbj]
  constructor
  · intro a ha b hb hab
    rw [hsw_fn, hsw_fn] at hab
    have h := hl.inj (sw a) (hsw_lt a ha) (sw b) (hsw_lt b hb) hab
    have h2 := congrArg sw h
    rwa [hsw_inv, hsw_inv] at h2
  · intro a ha b hb
    rw [hsw_fn, hsw_fn, ← hsw_edge a ha b hb]
    exact hl.adj (sw a) (hsw_lt a ha) (sw b) (hsw_lt b hb)

omit [Fintype V] [DecidableEq V] in
private lemma outside_swap {n i j : ℕ} {f : ℕ → V} {y : V}
    (hi : i < n) (hj : j < n) (ho : Outside n f y) :
    Outside n (swapFn f i j) y := by
  intro k hk
  simp only [swapFn]
  split
  · exact ho j hj
  · split
    · exact ho i hi
    · exact ho k hk

private lemma or_two_pow_eq_add {a k : ℕ} (ha : a < 2 ^ k) : a ||| 2 ^ k = a + 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases htk : t < k
  · have hne : k ≠ t := by omega
    simp only [decide_eq_false hne, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ t * 2 ^ (k - t) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' htk.le]
    have hdiv : (a + 2 ^ k) / 2 ^ t = a / 2 ^ t + 2 ^ (k - t) := by
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
    have heven : 2 ^ (k - t) % 2 = 0 := by
      have hk1 : k - t = (k - t - 1) + 1 := by omega
      rw [hk1, Nat.pow_succ']
      omega
    rw [hdiv]
    have hmod : (a / 2 ^ t + 2 ^ (k - t)) % 2 = a / 2 ^ t % 2 := by omega
    rw [hmod]
  · by_cases hteq : t = k
    · subst hteq
      simp only [decide_true, Bool.or_true]
      symm
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
        Nat.add_div_right a (Nat.two_pow_pos t), Nat.div_eq_of_lt ha]
    · have hne : k ≠ t := by omega
      have hlt1 : a < 2 ^ t := ha.trans (Nat.pow_lt_pow_right (by decide) (by omega))
      have hlt2 : a + 2 ^ k < 2 ^ t := by
        have h2 : 2 ^ (k + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ'] at h2
        omega
      rw [decide_eq_false hne, Bool.or_false, Nat.testBit_lt_two_pow hlt1,
        Nat.testBit_lt_two_pow hlt2]

omit [Fintype V] [DecidableEq V] in
private lemma observe_succ_eq_add (f : ℕ → V) (y : V) (k : ℕ) :
    observe G f y (k + 1) = observe G f y k + if G.Adj y (f k) then 2 ^ k else 0 := by
  rw [observe]
  split
  · exact or_two_pow_eq_add (observe_lt_two_pow f y k)
  · simp

omit [Fintype V] [DecidableEq V] in
private lemma observe_swap_lt {n i j : ℕ} {f : ℕ → V} {y : V}
    (hj : j < i) (hi : i < n)
    (hbi : (observe G f y n).testBit i = true)
    (hbj : (observe G f y n).testBit j = false) :
    observe G (swapFn f i j) y n < observe G f y n := by
  have h1 : G.Adj y (f i) := ((observe_bit f y n i).mp hbi).2
  have h2 : ¬ G.Adj y (f j) := fun h => by
    have := (observe_bit f y n j).mpr ⟨by omega, h⟩
    rw [hbj] at this; simp at this
  have hbal : ∀ k, observe G (swapFn f i j) y k + (if i < k then 2 ^ i else 0) =
      observe G f y k + (if j < k then 2 ^ j else 0) := by
    intro k
    induction k with
    | zero => simp [observe]
    | succ k ih =>
      rw [observe_succ_eq_add, observe_succ_eq_add]
      by_cases hkj : k = j
      · rw [hkj] at ih ⊢
        have hji : j ≠ i := by omega
        have hfn : swapFn f i j j = f i := by simp [swapFn, hji]
        rw [hfn]
        simp only [if_pos h1, if_neg h2,
          if_neg (show ¬ i < j by omega), if_neg (show ¬ i < j + 1 by omega),
          if_neg (show ¬ j < j by omega), if_pos (show j < j + 1 by omega)] at ih ⊢
        omega
      · by_cases hki : k = i
        · rw [hki] at ih ⊢
          have hfn : swapFn f i j i = f j := by simp [swapFn]
          rw [hfn]
          simp only [if_neg h2, if_pos h1,
            if_neg (show ¬ i < i by omega), if_pos (show i < i + 1 by omega),
            if_pos hj, if_pos (show j < i + 1 by omega)] at ih ⊢
          omega
        · have hfn : swapFn f i j k = f k := by simp [swapFn, hki, hkj]
          rw [hfn]
          have hi_iff : (i < k + 1) ↔ (i < k) := by omega
          have hj_iff : (j < k + 1) ↔ (j < k) := by omega
          simp only [hi_iff, hj_iff]
          omega
  have hfinal := hbal n
  simp only [if_pos hi, if_pos (hj.trans hi)] at hfinal
  have hpow : 2 ^ j < 2 ^ i := Nat.pow_lt_pow_right (by decide) hj
  omega

omit [Fintype V] [DecidableEq V] in
private lemma make_twin_canon {r : Rows} {n u : ℕ} {f : ℕ → V} {y : V}
    (hl : Labelled G r n f) (ho : Outside n f y) (hu : u < n) (huy : G.Adj (f u) y) :
    ∃ f' : ℕ → V, Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧
      isTwinCanon r n u (observe G f' y n) = true := by
  suffices ∀ (M : ℕ) (f : ℕ → V), observe G f y n ≤ M →
      Labelled G r n f → Outside n f y → G.Adj (f u) y →
      ∃ f' : ℕ → V, Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧
        isTwinCanon r n u (observe G f' y n) = true by
    exact this (observe G f y n) f le_rfl hl ho huy
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro f hle hl ho huy
    by_cases hc : isTwinCanon r n u (observe G f y n) = true
    · exact ⟨f, hl, ho, huy, hc⟩
    · have hfalse : isTwinCanon r n u (observe G f y n) = false := Bool.eq_false_iff.mpr hc
      unfold isTwinCanon isTwinCanonWith at hfalse
      simp only [List.all_eq_false, List.mem_range] at hfalse
      obtain ⟨i, hi, hi_bad⟩ := hfalse
      by_cases hiu : i = u
      · subst hiu; simp at hi_bad
      by_cases hbi : (observe G f y n).testBit i = true
      · have hci : (i == u || !(observe G f y n).testBit i) = false := by simp [hiu, hbi]
        rw [hci] at hi_bad
        simp only [Bool.false_eq_true, ↓reduceIte] at hi_bad
        have hi_bad' := Bool.eq_false_iff.mpr hi_bad
        simp only [List.all_eq_false, List.mem_range] at hi_bad'
        obtain ⟨j, hj, hj_bad⟩ := hi_bad'
        by_cases hju : j = u
        · subst hju; simp at hj_bad
        have hget : ∀ k < n, ((List.range n).map (nbMask r n)).getD k 0 = nbMask r n k := by
          intro k hk
          simp [List.getD_eq_getElem?_getD, hk]
        rw [hget i hi, hget j (by omega)] at hj_bad
        by_cases hnb : nbMask r n j = nbMask r n i
        · have hcj : (j == u || (nbMask r n j != nbMask r n i)) = false := by simp [hju, hnb]
          rw [hcj] at hj_bad
          simp only [Bool.false_eq_true, ↓reduceIte] at hj_bad
          have hj_bad' : (observe G f y n).testBit j = false := Bool.eq_false_iff.mpr hj_bad
          have hlt := observe_swap_lt (G := G) hj hi hbi hj_bad'
          have hl' := labelled_swap hl hi (by omega) hnb.symm
          have ho' := outside_swap (i := i) (j := j) hi (by omega) ho
          have huy' : G.Adj (swapFn f i j u) y := by
            simp only [swapFn, Ne.symm hiu, Ne.symm hju, ↓reduceIte]; exact huy
          exact ih (observe G (swapFn f i j) y n) (hlt.trans_le hle) (swapFn f i j) le_rfl hl' ho' huy'
        · simp [hnb] at hj_bad
      · simp [hbi] at hi_bad

private def more (f : ℕ → V) (n : ℕ) (y : V) : ℕ → V := fun i => if i = n then y else f i

omit [Fintype V] [DecidableEq V] in
private lemma labelled_more {r : Rows} {n : ℕ} {f : ℕ → V} {y : V}
    (hl : Labelled G r n f) (ho : Outside n f y) :
    Labelled G (extend r n (observe G f y n)) (n + 1) (more f n y) := by
  constructor
  · intro i hi j hj he
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hi <;>
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | hj
    · rfl
    · simp [more, hj.ne, (ho j hj).symm] at he
    · simp [more, hi.ne, ho i hi] at he
    · exact hl.inj i hi j hj (by simpa [more, hi.ne, hj.ne] using he)
  · intro i hi j hj
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hi <;>
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | hj
    · simp [edge_self, more]
    · rw [edge_symm, edge_of_lt _ hj, extend_self]
      simp [more, hj.ne, observe_bit, hj]
    · rw [edge_of_lt _ hi, extend_self]
      simp [more, hi.ne, observe_bit, hi, adj_comm]
    · rw [edge_extend_lt r hi hj]
      simpa [more, hi.ne, hj.ne] using hl.adj i hi j hj

private lemma new_neighbour (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    {r : Rows} {n u : ℕ} {f : ℕ → V}
    (hl : Labelled G r n f) (hu : u < n) (hsmall : (neighbours r n u).length < 6) :
    ∃ y, Outside n f y ∧ G.Adj (f u) y := by
  let S := (neighbours r n u).toFinset.image f
  have hs : S.card < (G.neighborFinset (f u)).card :=
    (card_image_le.trans (List.toFinset_card_le _)).trans_lt (hsmall.trans_le (hdeg _))
  obtain ⟨y, hy, hny⟩ := exists_mem_notMem_of_card_lt_card hs
  have he := (G.mem_neighborFinset _ _).mp hy
  refine ⟨y, ?_, he⟩
  intro i hi hei
  subst y
  apply hny
  exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_range.mpr hi, (hl.adj _ hu i hi).mpr he⟩))

private lemma masksFast_cover (htf : G.CliqueFree 3)
    (hdeg_hi : ∀ x : V, (G.neighborFinset x).card ≤ 7)
    {dom : Bool} {r : Rows} {n u : ℕ} {f : ℕ → V} {y : V}
    (hn5 : 5 ≤ n) (hl : Labelled G r n f) (ho : Outside n f y) (hu : u < n)
    (huy : G.Adj (f u) y) (htc : isTwinCanon r n u (observe G f y n) = true)
    (hdom_nz : dom = true → observe G f y n % 32 ≠ 0) :
    let nbs := (List.range n).map (nbMask r n)
    ∀ k ≤ n, (observe G f y k, ((List.range k).filter fun i => G.Adj y (f i)).length) ∈
      masksFast dom r nbs (forbMaskFast nbs n u) u k := by
  intro nbs k hk
  induction k with
  | zero => exact List.mem_singleton.mpr rfl
  | succ k ih =>
    have hprev := ih (by omega)
    rw [masksFast]
    have hstep_adj (hyk : G.Adj y (f k)) :
        ((List.range k).filter fun i => G.Adj y (f i)).length < 7 ∧
        r k &&& observe G f y k = 0 ∧
        (forbMaskFast nbs n u).testBit k = false := by
      have hlen : ((List.range k).filter fun i => G.Adj y (f i)).length < 7 := by
        let S := ((List.range k).filter fun i => G.Adj y (f i)).toFinset.image f
        have hsub : insert (f k) S ⊆ G.neighborFinset y := by
          intro z hz
          rw [G.mem_neighborFinset]
          rcases mem_insert.mp hz with rfl | hzS
          · exact hyk
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp hzS
            exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
        have hfk : f k ∉ S := by
          intro h
          obtain ⟨i, hi, heq⟩ := mem_image.mp h
          have hik : i < k := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
          have := hl.inj i (by omega) k (by omega) heq
          omega
        have hcardS : S.card = ((List.range k).filter fun i => G.Adj y (f i)).length := by
          dsimp only [S]
          rw [card_image_of_injOn (fun a ha b hb hab =>
            hl.inj a (by have := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1; omega)
              b (by have := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1; omega) hab)]
          rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        have hle := (card_le_card hsub).trans (hdeg_hi y)
        rw [card_insert_of_notMem hfk, hcardS] at hle
        omega
      have hband : r k &&& observe G f y k = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true, observe_bit]
        simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false]
        rintro ⟨hb, hi, hyi⟩
        have he : edge r i k = true := by rw [edge_of_lt r hi]; exact hb
        exact no_triangle htf hyi hyk ((hl.adj i (by omega) k (by omega)).mp he)
      have hforb : (forbMaskFast nbs n u).testBit k = false := by
        rw [Bool.eq_false_iff]
        intro hf
        obtain ⟨_, h7 | huk⟩ := (forbMaskFast_testBit r n u k hu).mp hf
        · let Sn := (neighbours r n k).toFinset.image f
          have hsub : insert y Sn ⊆ G.neighborFinset (f k) := by
            intro z hz
            rw [G.mem_neighborFinset]
            rcases mem_insert.mp hz with rfl | hzS
            · exact hyk.symm
            · obtain ⟨i, hi, rfl⟩ := mem_image.mp hzS
              have hfi := List.mem_filter.mp (List.mem_toFinset.mp hi)
              exact (hl.adj k (by omega) i (List.mem_range.mp hfi.1)).mp hfi.2
          have hySn : y ∉ Sn := by
            intro h
            obtain ⟨i, hi, heq⟩ := mem_image.mp h
            exact ho i (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1) heq
          have hcardSn : Sn.card = (neighbours r n k).length := by
            dsimp only [Sn, neighbours]
            rw [card_image_of_injOn (fun a ha b hb hab =>
              hl.inj a (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1)
                b (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1) hab)]
            rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          have hle := (card_le_card hsub).trans (hdeg_hi (f k))
          rw [card_insert_of_notMem hySn, hcardSn] at hle
          omega
        · exact no_triangle htf huy.symm hyk ((hl.adj u hu k (by omega)).mp huk)
      exact ⟨hlen, hband, hforb⟩
    have hcur_mem : (observe G f y (k + 1),
        ((List.range (k + 1)).filter fun i => G.Adj y (f i)).length) ∈
        (if Nat.beq k u then
          let ri := r k
          let bit := 2 ^ k
          (masksFast dom r nbs (forbMaskFast nbs n u) u k).flatMap fun mc =>
            if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 then [(mc.1 ||| bit, mc.2 + 1)] else []
        else if (forbMaskFast nbs n u).testBit k then
          masksFast dom r nbs (forbMaskFast nbs n u) u k
        else
          let ri := r k
          let bit := 2 ^ k
          let treq := twinReqFor nbs u k
          (masksFast dom r nbs (forbMaskFast nbs n u) u k).flatMap fun mc =>
            if Nat.ble (mc.2 + 1) 7 && Nat.beq (ri &&& mc.1) 0 && Nat.beq (mc.1 &&& treq) treq then
              [mc, (mc.1 ||| bit, mc.2 + 1)]
            else [mc]) := by
      rw [observe, List.range_succ, List.filter_append]
      by_cases hku : k = u
      · subst hku
        have hyk : G.Adj y (f k) := huy.symm
        obtain ⟨hlen, hband, _⟩ := hstep_adj hyk
        simp only [nat_beq_true, ↓reduceIte, List.mem_flatMap]
        refine ⟨(observe G f y k, ((List.range k).filter fun i => G.Adj y (f i)).length), hprev, ?_⟩
        have hble : Nat.ble (((List.range k).filter fun i => G.Adj y (f i)).length + 1) 7 = true :=
          Nat.ble_eq.mpr (by omega)
        simp [hyk, hble, hband]
      · simp only [nat_beq_false hku, Bool.false_eq_true, ↓reduceIte]
        by_cases hforb : (forbMaskFast nbs n u).testBit k = true
        · simp only [hforb, ↓reduceIte]
          have hny : ¬ G.Adj y (f k) := fun hyk => by
            have := (hstep_adj hyk).2.2; rw [hforb] at this; simp at this
          simpa [hny] using hprev
        · have hforbf : (forbMaskFast nbs n u).testBit k = false := Bool.eq_false_iff.mpr hforb
          simp only [hforbf, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
          refine ⟨(observe G f y k, ((List.range k).filter fun i => G.Adj y (f i)).length), hprev, ?_⟩
          by_cases hyk : G.Adj y (f k)
          · obtain ⟨hlen, hband, _⟩ := hstep_adj hyk
            have hble : Nat.ble (((List.range k).filter fun i => G.Adj y (f i)).length + 1) 7 = true :=
              Nat.ble_eq.mpr (by omega)
            have htreq : observe G f y k &&& twinReqFor nbs u k = twinReqFor nbs u k := by
              apply Nat.eq_of_testBit_eq
              intro j
              rw [Nat.testBit_and]
              by_cases hj : (twinReqFor nbs u k).testBit j = true
              · rw [hj, Bool.and_true]
                obtain ⟨hjk, hju, hnb_eq⟩ := (twinReqFor_testBit r n u k j (by omega)).mp hj
                unfold isTwinCanon isTwinCanonWith at htc
                rw [List.all_eq_true] at htc
                have hk_ok := htc k (List.mem_range.mpr (by omega))
                have hbitk : (observe G f y n).testBit k = true :=
                  (observe_bit f y n k).mpr ⟨by omega, hyk⟩
                have hci : (k == u || !(observe G f y n).testBit k) = false := by simp [hku, hbitk]
                rw [hci] at hk_ok
                simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hk_ok
                have hj_ok := hk_ok j (List.mem_range.mpr hjk)
                have hget : ∀ t < n, ((List.range n).map (nbMask r n)).getD t 0 = nbMask r n t :=
                  fun t ht => by simp [List.getD_eq_getElem?_getD, ht]
                rw [hget k (by omega), hget j (by omega), hnb_eq] at hj_ok
                have hcj : (j == u || (nbMask r n k != nbMask r n k)) = false := by simp [hju]
                rw [hcj] at hj_ok
                simp only [Bool.false_eq_true, ↓reduceIte] at hj_ok
                exact (observe_bit f y k j).mpr ⟨hjk, ((observe_bit f y n j).mp hj_ok).2⟩
              · have hjf : (twinReqFor nbs u k).testBit j = false := Bool.eq_false_iff.mpr hj
                simp [hjf]
            simp [hyk, hble, hband, htreq]
          · simp only [if_neg hyk, List.filter_singleton, decide_eq_false hyk]
            split <;> simp
    by_cases hdom4 : dom = true ∧ k = 4
    · rcases hdom4 with ⟨rfl, rfl⟩
      simp only [nat_beq_true, Bool.and_self, ↓reduceIte, List.mem_filter, Bool.not_eq_true']
      refine ⟨hcur_mem, nat_beq_false ?_⟩
      rw [← observe_five f y hn5]
      exact hdom_nz rfl
    · have hf : (dom && Nat.beq k 4) = false := by
        rw [Bool.eq_false_iff]; intro h
        rw [Bool.and_eq_true, Nat.beq_eq] at h
        exact hdom4 h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact hcur_mem

private lemma covered_mem {α : Type} {p : ℕ → α → Bool} {l : List ℕ} {cs : List α}
    (h : covered p l cs = true) {m : ℕ} (hm : m ∈ l) : ∃ c, p m c = true := by
  induction l generalizing cs with
  | nil => simp at hm
  | cons a l ih =>
    cases cs with
    | nil => simp [covered] at h
    | cons c cs =>
      cases l with
      | nil =>
        simp only [covered] at h
        rw [List.mem_singleton.mp hm]
        exact ⟨c, h⟩
      | cons a' l' =>
        simp only [covered, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hm with rfl | hs
        · exact ⟨c, h.1⟩
        · exact ih h.2 hs

/- Round invariant I(live): every missed-pentagon 6-neighbor tuple has canon6 in live. -/
private def RoundInv (G : SimpleGraph V) [DecidableRel G.Adj] (live : List (List ℕ)) : Prop :=
  ∀ (v : Fin 5 → V), Function.Injective v →
    (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
    ∀ (x : V), (∀ i, ¬ G.Adj x (v i)) →
    ∀ (W : List V), W.Nodup → W.length = 6 → (∀ w ∈ W, G.Adj x w) →
      (∃ w ∈ W, ∃ i, G.Adj w (v i)) →
      canon6 (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) ∈ live

private def AllPentagonsDom (G : SimpleGraph V) : Prop :=
  ∀ (v : Fin 5 → V), Function.Injective v →
    (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
    ∀ x : V, ∃ i, G.Adj x (v i)

omit [Fintype V] [DecidableEq V] in
private lemma contactOn_eq_observe {r : Rows} {n c0 c1 c2 c3 c4 w : ℕ} {f : ℕ → V}
    (hl : Labelled G r n f) (h0 : c0 < n) (h1 : c1 < n) (h2 : c2 < n) (h3 : c3 < n) (h4 : c4 < n)
    (hw : w < n) :
    let v : Fin 5 → V := ![f c0, f c1, f c2, f c3, f c4]
    contactOn r c0 c1 c2 c3 c4 w =
      observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (f w) 5 := by
  intro v
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · rw [Bool.eq_iff_iff, observe_bit]
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    have hbit : ∀ (b0 b1 b2 b3 b4 : Bool) (k : Fin 5),
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0)).testBit k.val =
        ![b0, b1, b2, b3, b4] k := by decide +kernel
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 0
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 0 = edge r w c0 at hb
      rw [hb]; simp [v, hl.adj w hw c0 h0]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 1
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 1 = edge r w c1 at hb
      rw [hb]; simp [v, hl.adj w hw c1 h1]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 2
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 2 = edge r w c2 at hb
      rw [hb]; simp [v, hl.adj w hw c2 h2]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 3
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 3 = edge r w c3 at hb
      rw [hb]; simp [v, hl.adj w hw c3 h3]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 4
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 4 = edge r w c4 at hb
      rw [hb]; simp [v, hl.adj w hw c4 h4]
  · have hlt1 : contactOn r c0 c1 c2 c3 c4 w < 2 ^ 5 := by
      unfold contactOn
      split <;> split <;> split <;> split <;> split <;> omega
    have hlt2 : observe G (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) (f w) 5 < 2 ^ 5 :=
      observe_lt_two_pow _ (f w) 5
    rw [Nat.testBit_lt_two_pow (hlt1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (hlt2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private lemma checkMiss_sound (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) {dom : Bool} {live : List (List ℕ)}
    (hinv : if dom then AllPentagonsDom G else RoundInv G live)
    {r : Rows} {n pk : ℕ} {f : ℕ → V} (hl : Labelled G r n f)
    (hm : checkMissFast dom live (if dom then [] else live.map maskKey) r n pk = true) : False := by
  unfold checkMissFast at hm
  set c0 := pk % 16
  set c1 := (pk / 16) % 16
  set c2 := (pk / 256) % 16
  set c3 := (pk / 4096) % 16
  set c4 := (pk / 65536) % 16
  set u  := (pk / 1048576) % 16
  set dr := (pk / 16777216) % 16
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    Nat.ble_eq, Bool.not_eq_true'] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbd, hndB⟩, he01⟩, he12⟩, he23⟩, he34⟩, he40⟩, hu'⟩, hmiss⟩, hrest⟩ := hm
  have h0 : c0 < n := by have := hbd c0 (Or.inl rfl); omega
  have h1 : c1 < n := by have := hbd c1 (Or.inr (Or.inl rfl)); omega
  have h2 : c2 < n := by have := hbd c2 (Or.inr (Or.inr (Or.inl rfl))); omega
  have h3 : c3 < n := by have := hbd c3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
  have h4 : c4 < n := by have := hbd c4 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))); omega
  have hu : u < n := by omega
  have hnd := nodup_of_nodupB hndB
  let v : Fin 5 → V := ![f c0, f c1, f c2, f c3, f c4]
  have hvinj : Function.Injective v := by
    intro i j hij
    have hneq : ∀ a b : Fin 5, a ≠ b → ![c0, c1, c2, c3, c4] a ≠ ![c0, c1, c2, c3, c4] b := by
      intro a b hab
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> tauto
    by_contra hne
    have hlt : ∀ a : Fin 5, ![c0, c1, c2, c3, c4] a < n := by
      intro a; fin_cases a <;> assumption
    have hv_eq : ∀ a : Fin 5, v a = f (![c0, c1, c2, c3, c4] a) := by
      intro a; fin_cases a <;> rfl
    rw [hv_eq, hv_eq] at hij
    exact hneq i j hne (hl.inj _ (hlt i) _ (hlt j) hij)
  have hv_adj_succ : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
    intro i
    fin_cases i
    · exact (hl.adj c0 h0 c1 h1).mp he01
    · exact (hl.adj c1 h1 c2 h2).mp he12
    · exact (hl.adj c2 h2 c3 h3).mp he23
    · exact (hl.adj c3 h3 c4 h4).mp he34
    · exact (hl.adj c4 h4 c0 h0).mp he40
  have hv_no_two : ∀ i : Fin 5, ¬ G.Adj (v i) (v (i + 2)) := by
    intro i hadj
    have h_a := hv_adj_succ i
    have h_b : G.Adj (v (i + 1)) (v (i + 2)) :=
      (show i + 1 + 1 = i + 2 by fin_cases i <;> decide) ▸ hv_adj_succ (i + 1)
    exact no_triangle htf h_a hadj h_b
  have hva : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := by
    intro i j
    constructor
    · intro h
      by_contra hnot
      fin_cases i <;> fin_cases j <;> simp at hnot <;>
        first
        | exact h.ne rfl
        | exact hv_no_two 0 h | exact hv_no_two 1 h | exact hv_no_two 2 h
        | exact hv_no_two 3 h | exact hv_no_two 4 h
        | exact hv_no_two 0 h.symm | exact hv_no_two 1 h.symm | exact hv_no_two 2 h.symm
        | exact hv_no_two 3 h.symm | exact hv_no_two 4 h.symm
    · rintro (rfl | rfl)
      · exact hv_adj_succ i
      · exact (hv_adj_succ j).symm
  have humiss : ∀ i : Fin 5, ¬ G.Adj (f u) (v i) := by
    intro i hadj
    fin_cases i
    · have := (hl.adj u hu c0 h0).mpr hadj; rw [hmiss c0 (Or.inl rfl)] at this; simp at this
    · have := (hl.adj u hu c1 h1).mpr hadj; rw [hmiss c1 (Or.inr (Or.inl rfl))] at this; simp at this
    · have := (hl.adj u hu c2 h2).mpr hadj; rw [hmiss c2 (Or.inr (Or.inr (Or.inl rfl)))] at this; simp at this
    · have := (hl.adj u hu c3 h3).mpr hadj; rw [hmiss c3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))] at this; simp at this
    · have := (hl.adj u hu c4 h4).mpr hadj; rw [hmiss c4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))] at this; simp at this
  cases dom
  · simp only [Bool.false_eq_true, ↓reduceIte] at hinv hrest
    set nbs := neighbours r n u
    have hnbs_nd : nbs.Nodup := List.nodup_range.filter _
    have hnbs_lt : ∀ w ∈ nbs, w < n := fun w hw => List.mem_range.mp (List.mem_filter.mp hw).1
    have hnbs_adj : ∀ w ∈ nbs, G.Adj (f u) (f w) := fun w hw =>
      (hl.adj u hu w (hnbs_lt w hw)).mp (List.mem_filter.mp hw).2
    have hmap_obs : ∀ l : List ℕ, (∀ w ∈ l, w < n) →
        l.map (contactOn r c0 c1 c2 c3 c4) =
          (l.map f).map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) := by
      intro l hl'
      rw [List.map_map]
      apply List.map_congr_left
      intro w hw
      exact contactOn_eq_observe hl h0 h1 h2 h3 h4 (hl' w hw)
    by_cases hle6 : nbs.length ≤ 6
    · rw [if_pos hle6] at hrest
      simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true', List.any_eq_false] at hrest
      obtain ⟨⟨m0, hm0_mem, hm0_nz_b⟩, hnot_sub⟩ := hrest
      have hm0_nz : m0 ≠ 0 := fun h => by rw [h] at hm0_nz_b; simp at hm0_nz_b
      let S := nbs.toFinset.image f
      have hSsub : S ⊆ G.neighborFinset (f u) := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        exact (G.mem_neighborFinset _ _).mpr (hnbs_adj w (List.mem_toFinset.mp hw))
      have hScard : S.card = nbs.length := by
        dsimp only [S]
        rw [card_image_of_injOn (fun a ha b hb hab =>
          hl.inj a (hnbs_lt a (List.mem_toFinset.mp ha)) b (hnbs_lt b (List.mem_toFinset.mp hb)) hab)]
        exact List.toFinset_card_of_nodup hnbs_nd
      have hextra_card : 6 - nbs.length ≤ (G.neighborFinset (f u) \ S).card := by
        rw [card_sdiff, inter_eq_left.mpr hSsub, hScard]
        have := hdeg (f u); omega
      obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hextra_card
      let W := nbs.map f ++ E.toList
      have hW_nd : W.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnbs_nd.map_on (fun a ha b hb hab => hl.inj a (hnbs_lt a ha) b (hnbs_lt b hb) hab),
          E.nodup_toList, ?_⟩
        intro z hz1 z2 hz2 heq
        subst heq
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz1
        have hmemS : f w ∈ S := mem_image_of_mem _ (List.mem_toFinset.mpr hw)
        have hmemD := hEsub (Finset.mem_toList.mp hz2)
        exact (mem_sdiff.mp hmemD).2 hmemS
      have hW_len : W.length = 6 := by
        simp [W, hEcard]; omega
      have hW_adj : ∀ w ∈ W, G.Adj (f u) w := by
        intro w hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw1
          exact hnbs_adj j hj
        · exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hw2))).1
      have hW_near : ∃ w ∈ W, ∃ i, G.Adj w (v i) := by
        obtain ⟨j, hj, hcm⟩ := List.mem_map.mp hm0_mem
        have hobs := contactOn_eq_observe hl h0 h1 h2 h3 h4 (hnbs_lt j hj)
        rw [hcm] at hobs
        have hnz : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (f j) 5 ≠ 0 := by
          rw [← hobs]; exact hm0_nz
        by_contra hnone
        push Not at hnone
        apply hnz
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.zero_testBit, Bool.eq_false_iff]
        intro hb
        obtain ⟨hi, hadj⟩ := (observe_bit _ (f j) 5 i).mp hb
        exact hnone (f j) (List.mem_append_left _ (List.mem_map_of_mem hj)) _ hadj
      let M_nbs := nbs.map (contactOn r c0 c1 c2 c3 c4)
      let M_W := W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
      have hlive := hinv v hvinj hva (f u) humiss W hW_nd hW_len hW_adj hW_near
      set seed := canon6 M_W
      obtain ⟨p, hp, hseed_eq⟩ := canon6_mem M_W
      have hp_lt : p.1 < 5 := by
        simp only [dihActions, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hM_nbs_valid : ∀ m ∈ M_nbs, m ∈ validMasks := by
        intro m hm
        have h1 : M_nbs = (nbs.map f).map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) :=
          hmap_obs nbs hnbs_lt
        rw [h1] at hm
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
        exact valid_c5_mask htf v hva w
      have hM_W_valid : ∀ m ∈ M_W, m ∈ validMasks := by
        intro m hm
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
        exact valid_c5_mask htf v hva w
      have hImg_valid : ∀ m ∈ M_nbs.map (pullMask p.1 p.2), m ∈ validMasks := by
        intro m hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        exact pullMask_valid ⟨p.1, hp_lt⟩ p.2 x (hM_nbs_valid x hx)
      have hSeed_valid : ∀ m ∈ seed, m ∈ validMasks := by
        intro m hm
        dsimp only [seed] at hm
        rw [hseed_eq, mem_sortList, List.mem_map] at hm
        obtain ⟨x, hx, rfl⟩ := hm
        exact pullMask_valid ⟨p.1, hp_lt⟩ p.2 x (hM_W_valid x hx)
      have hSeed_len : seed.length ≤ 6 := by
        dsimp only [seed]
        rw [hseed_eq, length_sortList, List.length_map, List.length_map, hW_len]
      have hCount_le : ∀ mk ∈ validMasks, (M_nbs.map (pullMask p.1 p.2)).count mk ≤ seed.count mk := by
        intro mk _
        dsimp only [seed]
        rw [hseed_eq, count_sortList]
        have h1 : M_nbs = (nbs.map f).map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) :=
          hmap_obs nbs hnbs_lt
        have h2 : M_W = M_nbs ++ E.toList.map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) := by
          dsimp only [M_W, W]; rw [List.map_append, h1]
        rw [h2, List.map_append, List.count_append]
        omega
      have hsk := subKey_of_count_le hImg_valid hSeed_valid hCount_le hSeed_len
      exact hnot_sub (maskKey (M_nbs.map (pullMask p.1 p.2)))
        (List.mem_map.mpr ⟨p, hp, rfl⟩) ⟨maskKey seed, List.mem_map.mpr ⟨seed, hlive, rfl⟩, hsk⟩
    · rw [if_neg hle6] at hrest
      by_cases h7 : nbs.length = 7
      · rw [if_pos (Nat.beq_eq.mpr h7)] at hrest
        simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, Bool.not_eq_true'] at hrest
        obtain ⟨hdr', ⟨m0, hm0_mem, hm0_nz_b⟩, hnot_live⟩ := hrest
        have hdr : dr < 7 := by omega
        have hm0_nz : m0 ≠ 0 := fun h => by rw [h] at hm0_nz_b; simp at hm0_nz_b
        let nbs' := nbs.eraseIdx dr
        have hsub_nbs : ∀ w ∈ nbs', w ∈ nbs := fun w hw => List.mem_of_mem_eraseIdx hw
        let W := nbs'.map f
        have hW_nd : W.Nodup :=
          (hnbs_nd.eraseIdx dr).map_on (fun a ha b hb hab =>
            hl.inj a (hnbs_lt a (hsub_nbs a ha)) b (hnbs_lt b (hsub_nbs b hb)) hab)
        have hW_len : W.length = 6 := by
          rw [List.length_map, List.length_eraseIdx_of_lt (by omega), h7]
        have hW_adj : ∀ w ∈ W, G.Adj (f u) w := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
          exact hnbs_adj j (hsub_nbs j hj)
        have hW_near : ∃ w ∈ W, ∃ i, G.Adj w (v i) := by
          obtain ⟨j, hj, hcm⟩ := List.mem_map.mp hm0_mem
          have hobs := contactOn_eq_observe hl h0 h1 h2 h3 h4 (hnbs_lt j (hsub_nbs j hj))
          rw [hcm] at hobs
          have hnz : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (f j) 5 ≠ 0 := by
            rw [← hobs]; exact hm0_nz
          by_contra hnone; push Not at hnone
          apply hnz; apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.zero_testBit, Bool.eq_false_iff]
          intro hb
          obtain ⟨hi, hadj⟩ := (observe_bit _ (f j) 5 i).mp hb
          exact hnone (f j) (List.mem_map_of_mem hj) _ hadj
        have hlive := hinv v hvinj hva (f u) humiss W hW_nd hW_len hW_adj hW_near
        rw [← hmap_obs nbs' (fun w hw => hnbs_lt w (hsub_nbs w hw))] at hlive
        have hcont : live.contains (canon6 (nbs'.map (contactOn r c0 c1 c2 c3 c4))) = true :=
          List.contains_iff_mem.mpr hlive
        rw [hcont] at hnot_live; simp at hnot_live
      · simp [nat_beq_false h7] at hrest
  · simp only [↓reduceIte] at hinv
    obtain ⟨i, hi⟩ := hinv v hvinj hva (f u)
    exact humiss i hi

omit [Fintype V] [DecidableEq V] in
private lemma observe_five_nonzero_of_dom (hdom : AllPentagonsDom G)
    {r : Rows} {n : ℕ} {f : ℕ → V} (hn : 5 ≤ n) (hl : Labelled G r n f)
    (hc5 : ∀ i j : Fin 5, edge r i.val j.val = true ↔ j = i + 1 ∨ i = j + 1) (y : V) :
    observe G f y n % 32 ≠ 0 := by
  rw [observe_five f y hn]
  let v : Fin 5 → V := fun i => f i.val
  have hvinj : Function.Injective v := fun i j h =>
    Fin.ext (hl.inj i.val (by omega) j.val (by omega) h)
  have hva : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
    (hl.adj i.val (by omega) j.val (by omega)).symm.trans (hc5 i j)
  obtain ⟨i, hi⟩ := hdom v hvinj hva y
  intro hz
  have hb := (observe_bit f y 5 i.val).mpr ⟨i.isLt, hi⟩
  rw [hz] at hb; simp at hb

private theorem verify_sound (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 8)
    {dom : Bool} {live : List (List ℕ)}
    (hinv : if dom then AllPentagonsDom G else RoundInv G live)
    {r : Rows} {n : ℕ} {f : ℕ → V} (hn : 5 ≤ n)
    (hc5 : ∀ i j : Fin 5, edge r i.val j.val = true ↔ j = i + 1 ∨ i = j + 1)
    (hl : Labelled G r n f) {d : ℕ} {c : Cert}
    (hv : verify dom live d r n c = true) : False := by
  have hdeg_hi : ∀ x : V, (G.neighborFinset x).card ≤ 7 := deg_le_seven htf ht
  unfold verify at hv
  induction d generalizing r n f c with
  | zero => simp [verifyAux] at hv
  | succ d ih =>
    cases c with
    | tree w =>
      rw [verifyAux] at hv
      obtain ⟨_, hc, ht'⟩ := tree_of_order hl _ hv
      have h := (card_le_largestInducedTreeSize ht').trans ht
      rw [hc, length_unpack] at h
      omega
    | miss pk =>
      rw [verifyAux] at hv
      exact checkMiss_sound hdeg htf hinv hl hv
    | ask u fs cs =>
      simp only [verifyAux, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hv
      obtain ⟨⟨hu', hsmall'⟩, hfvalid, hcov⟩ := hv
      have hu : u < n := by omega
      have hsmall : (neighbours r n u).length < 6 := by omega
      obtain ⟨y, ho, huy⟩ := new_neighbour hdeg hl hu hsmall
      obtain ⟨f', hl', ho', huy', htc⟩ := make_twin_canon hl ho hu huy
      set m := observe G f' y n
      have hdom_nz : dom = true → m % 32 ≠ 0 := by
        intro hd; subst hd
        simp only [↓reduceIte] at hinv
        exact observe_five_nonzero_of_dom hinv hn hl' hc5 y
      have hm_cand : m ∈ validCanonMasks dom r n u := by
        unfold validCanonMasks
        rw [List.mem_map]
        exact ⟨(m, ((List.range n).filter fun i => G.Adj y (f' i)).length),
          masksFast_cover htf hdeg_hi hn hl' ho' hu huy' htc hdom_nz n le_rfl, rfl⟩
      by_cases hkill : ((fs.map unpackForest).map (·.map compMask)).any (fun fm => forestKillsMask fm m) = true
      · rw [List.any_eq_true] at hkill
        obtain ⟨fm, hfm_mem, hfm_kill⟩ := hkill
        obtain ⟨fc, hfc_mem, rfl⟩ := List.mem_map.mp hfm_mem
        obtain ⟨code, _, rfl⟩ := List.mem_map.mp hfc_mem
        obtain ⟨hcard, htree⟩ := forestKills_tree hl' ho' (unpackForest code) (hfvalid _ hfc_mem) hfm_kill
        have h := (card_le_largestInducedTreeSize htree).trans ht
        rw [hcard, length_flatten_unpackForest] at h
        omega
      · have hsurv : m ∈ (validCanonMasks dom r n u).filter
            (fun m => !((fs.map unpackForest).map (·.map compMask)).any fun fm => forestKillsMask fm m) := by
          rw [List.mem_filter]
          exact ⟨hm_cand, by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact hkill⟩
        obtain ⟨c', hc'⟩ := covered_mem hcov hsurv
        have hc5' : ∀ i j : Fin 5, edge (extend r n m) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
          intro i j
          rw [edge_extend_lt r (by omega) (by omega)]
          exact hc5 i j
        exact ih (by omega) hc5' (labelled_more hl' ho') hc'

/- Initial seed constructors, prefix-tree soundness, and enumeration. -/
private def baseRows : Rows
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9
  | _ => 0

private def extendSeq (r : Rows) (n : ℕ) : List ℕ → Rows
  | [] => r
  | m :: xs => extendSeq (extend r n (m + 32)) (n + 1) xs

private def seedRowsMissed (s : List ℕ) : Rows
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9
  | 5 => 0
  | 6 => s.getD 0 0 + 32
  | 7 => s.getD 1 0 + 32
  | 8 => s.getD 2 0 + 32
  | 9 => s.getD 3 0 + 32
  | 10 => s.getD 4 0 + 32
  | 11 => s.getD 5 0 + 32
  | _ => 0

private def seedRowsDom (s : List ℕ) : Rows
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9
  | 5 => s.getD 0 0
  | 6 => s.getD 1 0
  | 7 => s.getD 2 0
  | 8 => s.getD 3 0
  | 9 => s.getD 4 0
  | 10 => s.getD 5 0
  | _ => 0

private lemma extendSeq_eq_seedRowsMissed {s : List ℕ} (hs : s.length = 6) :
    ∀ i < 12, extendSeq baseRows 6 s i = seedRowsMissed s i := by
  rcases s with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hs
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma labelled_extendSeq_prefix {f : ℕ → V} :
    ∀ (xs : List ℕ) (r : Rows) (n : ℕ),
      Labelled G (extendSeq r n xs) (n + xs.length) f → Labelled G r n f
  | [], r, n, hl => by simpa [extendSeq] using hl
  | m :: xs, r, n, hl => by
    have hl1 : Labelled G (extend r n (m + 32)) (n + 1) f :=
      labelled_extendSeq_prefix xs (extend r n (m + 32)) (n + 1)
        (by simpa [extendSeq, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hl)
    refine ⟨fun i hi j hj => hl1.inj i (by omega) j (by omega), fun i hi j hj => ?_⟩
    rw [← edge_extend_lt r hi hj (m + 32)]
    exact hl1.adj i (by omega) j (by omega)

omit [DecidableRel G.Adj] in
private lemma verifyInit_sound (ht : largestInducedTreeSize G ≤ 8) {live : List (List ℕ)} :
    ∀ (rem : ℕ) (r : Rows) (n : ℕ) (chosen alpha xs : List ℕ) (cert : InitCert) (f : ℕ → V),
      verifyInit live rem r n chosen alpha cert = true →
      alpha.Pairwise (· ≤ ·) →
      xs.length = rem →
      xs.Pairwise (· ≤ ·) →
      (∀ m ∈ xs, m ∈ alpha) →
      Labelled G (extendSeq r n xs) (n + rem) f →
      canon6 (xs.reverse ++ chosen) ∈ live := by
  intro rem
  induction rem with
  | zero =>
    intro r n chosen alpha xs cert f hv _ hlen _ _ hl
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      cases cert with
      | tree w =>
        rw [verifyInit] at hv
        obtain ⟨_, hc, htree⟩ := tree_of_order (by simpa [extendSeq] using hl) _ hv
        have h := (card_le_largestInducedTreeSize htree).trans ht
        rw [hc, length_unpack] at h
        omega
      | surv =>
        rw [verifyInit] at hv
        exact List.contains_iff_mem.mp hv
      | branch _ => simp [verifyInit] at hv
  | succ d ih =>
    intro r n chosen alpha xs cert f hv ha hlen hxs hsub hl
    cases cert with
    | tree w =>
      rw [verifyInit] at hv
      have hl0 : Labelled G r n f := labelled_extendSeq_prefix xs r n (by rwa [hlen])
      obtain ⟨_, hc, htree⟩ := tree_of_order hl0 _ hv
      have h := (card_le_largestInducedTreeSize htree).trans ht
      rw [hc, length_unpack] at h
      omega
    | surv => simp [verifyInit] at hv
    | branch cs =>
      cases xs with
      | nil => simp at hlen
      | cons a as =>
        rw [verifyInit] at hv
        have hlen_as : as.length = d := by simpa using hlen
        have hxs_cons := List.pairwise_cons.mp hxs
        have aux : ∀ (al : List ℕ) (cs' : List InitCert),
            verifyInitGo (verifyInit live d) r n chosen al cs' = true →
            al.Pairwise (· ≤ ·) →
            (∀ y ∈ a :: as, y ∈ al) →
            canon6 ((a :: as).reverse ++ chosen) ∈ live := by
          intro al
          induction al with
          | nil =>
            intro _ _ _ hmem
            exact (List.not_mem_nil (hmem a List.mem_cons_self)).elim
          | cons m ms ih_al =>
            intro cs' hgo hal hmem
            cases cs' with
            | nil => simp [verifyInitGo] at hgo
            | cons c cs'' =>
              rw [verifyInitGo, Bool.and_eq_true] at hgo
              by_cases ham : a = m
              · subst ham
                have hrev : (a :: as).reverse ++ chosen = as.reverse ++ (a :: chosen) := by
                  simp [List.reverse_cons, List.append_assoc]
                rw [hrev]
                have hl' : Labelled G (extendSeq (extend r n (a + 32)) (n + 1) as) ((n + 1) + d) f := by
                  simpa [extendSeq, Nat.add_assoc, Nat.add_comm 1] using hl
                exact ih (extend r n (a + 32)) (n + 1) (a :: chosen) (a :: ms) as c f
                  hgo.1 hal hlen_as hxs_cons.2 (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hl'
              · have hsub_ms : ∀ y ∈ a :: as, y ∈ ms := by
                  intro y hy
                  rcases List.mem_cons.mp (hmem y hy) with rfl | hms
                  · rcases List.mem_cons.mp hy with rfl | hy'
                    · exact (ham rfl).elim
                    · have hle1 : a ≤ y := hxs_cons.1 y hy'
                      have ha_ms : a ∈ ms := (List.mem_cons.mp (hmem a List.mem_cons_self)).resolve_left ham
                      have hle2 : y ≤ a := (List.pairwise_cons.mp hal).1 a ha_ms
                      exact (ham (le_antisymm hle1 hle2)).elim
                  · exact hms
                exact ih_al cs'' hgo.2 (List.pairwise_cons.mp hal).2 hsub_ms
        exact aux alpha cs hv ha hsub

private def sortedTuplesGo (rec : List ℕ → List (List ℕ)) : List ℕ → List (List ℕ)
  | [] => []
  | x :: xs => (rec (x :: xs)).map (x :: ·) ++ sortedTuplesGo rec xs

private def sortedTuples : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, alpha => sortedTuplesGo (sortedTuples k) alpha

private lemma mem_sortedTuples : ∀ (k : ℕ) (alpha ys : List ℕ),
    alpha.Pairwise (· ≤ ·) → ys.length = k → ys.Pairwise (· ≤ ·) →
    (∀ x ∈ ys, x ∈ alpha) → ys ∈ sortedTuples k alpha
  | 0, _, ys, _, hlen, _, _ => by
    cases ys with | nil => simp [sortedTuples] | cons _ _ => simp at hlen
  | k + 1, alpha, ys, ha, hlen, hys, hsub => by
    induction alpha with
    | nil =>
      cases ys with
      | nil => simp at hlen
      | cons a _ => exact (List.not_mem_nil (hsub a List.mem_cons_self)).elim
    | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons a as =>
        simp only [sortedTuples, sortedTuplesGo, List.mem_append]
        by_cases hax : a = x
        · left
          subst hax
          rw [List.mem_map]
          refine ⟨as, mem_sortedTuples k (a :: xs) as ha (by simpa using hlen)
            (List.pairwise_cons.mp hys).2 ?_, rfl⟩
          intro y hy
          exact hsub y (List.mem_cons_of_mem _ hy)
        · right
          have has : ∀ y ∈ a :: as, y ∈ xs := by
            intro y hy
            have hmem := hsub y hy
            rcases List.mem_cons.mp hmem with rfl | hxs
            · rcases List.mem_cons.mp hy with rfl | hy'
              · exact (hax rfl).elim
              · have hle1 : a ≤ y := (List.pairwise_cons.mp hys).1 y hy'
                have ha_in : a ∈ xs := (List.mem_cons.mp (hsub a List.mem_cons_self)).resolve_left hax
                have hle2 : y ≤ a := (List.pairwise_cons.mp ha).1 a ha_in
                exact (hax (le_antisymm hle1 hle2)).elim
            · exact hxs
          exact ih (List.pairwise_cons.mp ha).2 has

private def allDomSeeds : List (List ℕ) :=
  sortedTuples 6 domMasks

private def liveSeeds : ℕ → List (List ℕ)
  | 0 => [[0,0,1,1,1,1],[0,0,1,18,18,18],[0,0,5,5,5,5],[0,0,5,5,9,9],[0,0,5,5,9,20],[0,1,1,10,18,20],[0,1,2,4,5,5],[0,1,2,8,9,10],[0,1,4,5,5,5],[0,1,4,5,9,9],[0,1,4,5,9,20],[0,1,5,5,9,9],[0,1,5,5,9,20],[0,1,5,9,10,10],[0,1,5,9,18,18],[0,1,5,10,10,20],[0,1,5,10,18,20],[0,1,5,18,20,20],[0,1,10,10,20,20],[0,5,5,5,9,20],[0,5,5,9,9,10],[0,5,5,9,10,10],[0,5,5,9,10,18],[0,5,5,9,18,18],[0,5,9,10,18,20],[1,1,4,4,5,5],[1,1,4,5,8,9],[1,1,4,5,9,20],[1,2,4,5,10,18],[1,2,5,5,18,18],[1,2,5,8,9,10],[1,2,5,9,18,20],[1,4,5,5,9,20],[1,4,5,9,9,20],[1,4,5,9,10,18],[1,5,5,9,10,18],[1,5,9,10,18,18],[1,5,9,10,18,20],[5,5,9,10,18,20]]
  | 1 => [[0,0,1,1,1,1],[0,0,5,5,5,5],[0,0,5,5,9,9],[0,1,4,5,5,5],[0,1,4,5,9,9],[0,1,5,5,9,9],[0,1,5,5,9,20],[0,5,5,5,9,20],[0,5,5,9,9,10],[0,5,9,10,18,20],[1,1,4,4,5,5],[1,1,4,5,8,9],[1,1,4,5,9,20],[1,4,5,5,9,20],[1,4,5,9,9,20],[1,5,9,10,18,20]]
  | 2 => [[0,0,1,1,1,1],[0,0,5,5,5,5],[0,1,4,5,5,5],[0,1,5,5,9,9],[0,5,5,5,9,20],[0,5,5,9,9,10],[1,1,4,4,5,5],[1,1,4,5,8,9],[1,1,4,5,9,20],[1,4,5,5,9,20],[1,4,5,9,9,20]]
  | 3 => [[0,0,1,1,1,1],[0,0,5,5,5,5],[0,1,4,5,5,5],[0,1,5,5,9,9],[0,5,5,5,9,20],[1,1,4,4,5,5],[1,1,4,5,9,20],[1,4,5,5,9,20],[1,4,5,9,9,20]]
  | 4 => [[0,0,5,5,5,5],[0,1,4,5,5,5],[0,5,5,5,9,20],[1,1,4,4,5,5],[1,4,5,5,9,20],[1,4,5,9,9,20]]
  | 5 => [[0,0,5,5,5,5],[0,1,4,5,5,5],[0,5,5,5,9,20],[1,1,4,4,5,5],[1,4,5,5,9,20]]
  | 6 => [[0,0,5,5,5,5],[0,1,4,5,5,5],[1,1,4,4,5,5]]
  | 7 => [[0,1,4,5,5,5],[1,1,4,4,5,5]]
  | _ => []

private def initSingCert : InitCert :=
  .branch [.branch [.branch [.tree 0x16253789,.branch [.branch [.surv,.tree 0x4635278b,.tree 0x1463578b,.tree 0x1462578b,.tree 0x1625378b],.tree 0x4635278a,.tree 0x1463578a,.tree 0x1462578a,.tree 0x1625378a],.tree 0x46352789,.tree 0x14635789,.tree 0x14625789,.tree 0x16253789],.branch [.branch [.branch [.tree 0x1689ab23,.tree 0x12b354678,.tree 0x123b45678,.tree 0x1234b5678,.tree 0x1234b5678],.tree 0x12a354678,.tree 0x123a45678,.tree 0x1234a5678,.tree 0x1234a5678],.tree 0x129354678,.tree 0x123945678,.tree 0x123495678,.tree 0x123495678],.branch [.tree 0x46352789,.branch [.tree 0x1463579a,.tree 0x465789a2,.tree 0x65789a23],.branch [.tree 0x1462579a,.tree 0x65789a32],.branch [.tree 0x1625379a]],.branch [.tree 0x14635789,.branch [.tree 0x1462579a,.tree 0x165789a3],.branch [.tree 0x1625379a]],.branch [.tree 0x14625789,.branch [.tree 0x1625379a]],.branch [.tree 0x16253789]],.branch [.branch [.branch [.tree 0x16789a23,.tree 0x12a354678,.tree 0x123a45678,.tree 0x1234a5678,.tree 0x1234a5678],.tree 0x129354678,.tree 0x123945678,.tree 0x123495678,.tree 0x123495678],.branch [.branch [.tree 0x4635289a,.tree 0x1672893a,.tree 0x1672893a,.tree 0x1467289a],.branch [.tree 0x1672839a,.tree 0x1672839a,.tree 0x146728a9],.branch [.tree 0x1672839a,.tree 0x146783a9],.branch [.tree 0x1467289a]],.branch [.branch [.tree 0x1463589a,.tree 0x1672389a,.tree 0x14672a89],.branch [.tree 0x1672389a,.tree 0x4673a298],.branch [.tree 0x146729a8]],.branch [.branch [.tree 0x1462589a,.tree 0x14673a89],.branch [.tree 0x146739a8]],.branch [.branch [.tree 0x1625389a]]],.branch [.branch [.tree 0x46352789,.branch [.tree 0x1627839a,.tree 0x1627839a,.tree 0x146278a9],.branch [.tree 0x1627839a,.tree 0x146783a9],.branch [.tree 0x1462789a]],.branch [.branch [.tree 0x1463589a,.tree 0x1627389a,.tree 0x14627a89],.branch [.tree 0x1627389a,.branch [.tree 0x14627ab8]],.branch [.tree 0x146279a8]],.branch [.branch [.tree 0x1462589a,.tree 0x14673a89],.branch [.tree 0x146739a8]],.branch [.branch [.tree 0x1625389a]]],.branch [.branch [.tree 0x14635789,.branch [.tree 0x1623789a,.tree 0x463a2978],.branch [.tree 0x14629a78]],.branch [.branch [.tree 0x1462589a,.tree 0x463a2897],.branch [.tree 0x4639a287]],.branch [.branch [.tree 0x1625389a]]],.branch [.branch [.tree 0x14625789,.branch [.tree 0x14639a78]],.branch [.branch [.tree 0x1625389a]]],.branch [.branch [.tree 0x16253789]]]

private def initPairCert0 : InitCert :=
  .branch [.branch [.tree 0x14635789,.tree 0x123645789,.branch [.tree 0x6253789a,.tree 0x1463578a,.branch [.surv,.tree 0x1429578b,.tree 0x195678b34,.tree 0x432b5789,.tree 0x1293578b,.tree 0x43b25789,.tree 0x195678b43],.tree 0x1429578a,.tree 0x195678a34,.tree 0x432a5789,.tree 0x1293578a,.tree 0x43a25789,.tree 0x195678a43],.tree 0x14635789,.branch [.branch [.surv,.tree 0x34b56789a,.tree 0x34b56789a,.tree 0x1b3546789,.tree 0x34b56789a,.tree 0x1b4536789,.tree 0x34b56789a],.branch [.tree 0x146578ab,.tree 0x14b2578a,.tree 0x1b3546789,.tree 0x123a578b,.tree 0x1b4536789,.tree 0x16578ab3],.branch [.surv,.tree 0x1b3546789,.tree 0x126578ab4,.tree 0x1b4536789,.surv],.tree 0x1a3546789,.branch [.tree 0x625378ab,.tree 0x1b4536789,.tree 0x123b578a],.tree 0x1a4536789,.branch [.surv]],.branch [.tree 0x1465789a,.tree 0x14a25789,.tree 0x142a5789,.tree 0x1239578a,.branch [.tree 0x625378ab,.tree 0x165789b3],.tree 0x165789a3],.branch [.branch [.tree 0x1265789ab,.surv,.tree 0x1265789b4,.tree 0x12b45789a,.tree 0x12b45789a],.branch [.tree 0x462578ab,.tree 0x1265789b4,.tree 0x265789ab4,.tree 0x1a56789b4],.tree 0x1265789a4,.branch [.tree 0x625378ab,.tree 0x1a56789b3],.branch [.tree 0x193578ab]],.branch [.tree 0x4625789a,.branch [.tree 0x625378ab,.tree 0x12b3578a,.tree 0x123b578a],.branch [.tree 0x625378ab,.tree 0x65789ab3],.branch [.tree 0x193578ab]],.branch [.tree 0x6253789a,.tree 0x12a35789,.tree 0x123a5789],.branch [.tree 0x6253789a,.branch [.surv]],.branch [.branch [.tree 0x165789ab]]],.branch [.tree 0x123645789,.branch [.tree 0x4835279a,.branch [.tree 0x146357ab,.surv,.tree 0x195678b34,.tree 0x195678b34,.tree 0x1b354678a,.tree 0x195678b43,.tree 0x1b453678a,.tree 0x195678b43],.branch [.tree 0x1468ab93,.tree 0x195678b34,.tree 0x195678b34,.tree 0x1b354678a,.tree 0x195678b43,.tree 0x1b453678a,.tree 0x195678b43],.tree 0x195678a34,.tree 0x195678a34,.branch [.tree 0x462579ab,.tree 0x195678b43,.tree 0x8579ab32,.tree 0x195678b43],.tree 0x195678a43,.branch [.tree 0x625379ab,.tree 0x195678b43],.tree 0x195678a43],.branch [.tree 0x1463579a,.branch [.surv,.tree 0x34b56789a,.tree 0x34b56789a,.tree 0x1b3546789,.tree 0x34b56789a,.tree 0x1b4536789,.tree 0x34b56789a],.branch [.tree 0x148257ab,.surv,.tree 0x1b3546789,.tree 0x126578ab4,.tree 0x1b4536789,.tree 0x16579ab3],.branch [.surv,.tree 0x1b3546789,.tree 0x126578ab4,.tree 0x1b4536789,.surv],.tree 0x1a3546789,.branch [.tree 0x182537ab,.tree 0x1b4536789,.surv],.tree 0x1a4536789,.branch [.surv]],.branch [.branch [.tree 0x14689ab3,.tree 0x14689a3b,.tree 0x34b56789a,.tree 0x1b3546789,.tree 0x14689a3b,.tree 0x1b4536789,.tree 0x14689a3b],.branch [.tree 0x148257ab,.surv,.tree 0x1b3546789,.tree 0x126578ab4,.tree 0x1b4536789,.tree 0x146893ba],.branch [.surv,.tree 0x1b3546789,.tree 0x126578ab4,.tree 0x1b4536789,.surv],.tree 0x1a3546789,.branch [.tree 0x182537ab,.tree 0x1b4536789,.tree 0x146893ab],.tree 0x1a4536789,.branch [.tree 0x146893ab]],.branch [.tree 0x1482579a,.branch [.tree 0x1265789ab,.surv,.tree 0x1265789b4,.tree 0x12b45789a,.tree 0x12b45789a],.branch [.tree 0x462579ab,.tree 0x1265789b4,.tree 0x265789ab4,.tree 0x1a56789b4],.tree 0x1265789a4,.branch [.tree 0x8579ab32,.tree 0x1a56789b3],.branch [.tree 0x16579ab3]],.branch [.branch [.tree 0x1265789ab,.surv,.tree 0x1265789b4,.tree 0x12b45789a,.tree 0x12b45789a],.branch [.surv,.tree 0x1265789b4,.tree 0x265789ab4,.tree 0x1a56789b4],.tree 0x1265789a4,.branch [.surv,.tree 0x1a56789b3],.branch [.surv]],.branch [.branch [.tree 0x462579ab,.tree 0x265789ab4,.tree 0x265789ab4,.surv],.branch [.tree 0x182537ab,.tree 0x8579ab32,.tree 0x1935678ab],.branch [.tree 0x8579ab32,.surv],.branch [.tree 0x1935678ab]],.branch [.tree 0x1825379a,.branch [.tree 0x625379ab,.tree 0x8579ab23],.branch [.tree 0x146839ab]],.branch [.branch [.tree 0x625379ab,.tree 0x8579ab23],.branch [.surv]],.branch [.branch [.tree 0x146839ab]]],.branch [.branch [.tree 0x6253789a,.tree 0x432a5789,.branch [.tree 0x146ab893,.tree 0x432b5789,.tree 0x18567ab34,.tree 0x432b5789,.tree 0x43b25789,.tree 0x43b25789,.tree 0x18567ab43],.tree 0x432a5789,.branch [.tree 0x1289364ab,.tree 0x432b5789,.tree 0x43b25789,.tree 0x43b25789,.surv],.tree 0x432a5789,.tree 0x43a25789,.tree 0x43a25789,.branch [.tree 0x146893ab]],.branch [.tree 0x1463579a,.branch [.tree 0x128369ab4,.tree 0x185679b34,.tree 0x185679b34,.tree 0x1b354679a,.tree 0x185679b43,.tree 0x1b453679a,.tree 0x185679b43],.tree 0x185679a34,.tree 0x185679a34,.branch [.tree 0x462578ab,.tree 0x185679b43,.tree 0x4b5789a2,.tree 0x185679b43],.tree 0x185679a43,.branch [.tree 0x625378ab,.tree 0x185679b43],.tree 0x185679a43],.branch [.branch [.tree 0x1469ab83,.tree 0x185679b34,.tree 0x185679b34,.tree 0x1b354679a,.tree 0x185679b43,.tree 0x1b453679a,.tree 0x185679b43],.tree 0x185679a34,.tree 0x185679a34,.branch [.tree 0x462578ab,.tree 0x185679b43,.surv,.tree 0x185679b43],.tree 0x185679a43,.branch [.tree 0x625378ab,.tree 0x185679b43],.tree 0x185679a43],.branch [.tree 0x1428579a,.branch [.tree 0x1283649ab,.tree 0x4625789b,.tree 0x126579ab4,.tree 0x265789ab4,.tree 0x185679ab4],.tree 0x4625789a,.branch [.tree 0x128357ab,.tree 0x625378ab,.tree 0x16579ab3],.branch [.tree 0x625378ab,.tree 0x65789ab3],.branch [.tree 0x16579ab3]],.branch [.branch [.tree 0x1283649ab,.surv,.tree 0x126579ab4,.tree 0x265789ab4,.tree 0x185679ab4],.branch [.tree 0x462578ab,.tree 0x265789ab4,.tree 0x265789ab4,.surv],.branch [.tree 0x128357ab,.tree 0x625378ab,.tree 0x185679ab3],.branch [.tree 0x625378ab,.surv],.branch [.tree 0x185679ab3]],.branch [.tree 0x4625789a,.branch [.tree 0x128357ab,.tree 0x625378ab,.tree 0x65789ab3],.branch [.tree 0x625378ab,.tree 0x65789ab3],.branch [.tree 0x65789ab3]],.branch [.tree 0x1283579a,.tree 0x6253789a,.branch [.tree 0x146839ab]],.branch [.tree 0x6253789a,.branch [.surv]],.branch [.branch [.tree 0x146839ab]]],.branch [.tree 0x14635789,.branch [.branch [.tree 0x123689ab4,.tree 0x123689a4b,.tree 0x123689a4b,.tree 0x1b3546789,.tree 0x123689a4b,.tree 0x1b4536789,.tree 0x34b56789a],.branch [.tree 0x142857ab,.tree 0x1236894ab,.tree 0x1b3546789,.tree 0x16578ab3,.tree 0x1b4536789,.tree 0x16578ab3],.branch [.tree 0x1236894ab,.tree 0x1b3546789,.tree 0x1236894ab,.tree 0x1b4536789,.surv],.tree 0x1a3546789,.branch [.tree 0x123857ab,.tree 0x1b4536789,.surv],.tree 0x1a4536789,.branch [.surv]],.branch [.tree 0x1428579a,.branch [.tree 0x1236849ab,.tree 0x4a5789b2,.tree 0x165789b3,.tree 0x1b456789a,.tree 0x165789b3],.branch [.tree 0x462579ab,.tree 0x165789b3,.tree 0x4b5789a2,.tree 0x165789b3],.tree 0x165789a3,.branch [.tree 0x65789ab3,.tree 0x165789b3],.tree 0x165789a3],.branch [.branch [.tree 0x1236849ab,.surv,.tree 0x126579ab4,.tree 0x1b456789a,.surv],.branch [.tree 0x49578ab2,.tree 0x1a56789b4,.surv,.tree 0x1a56789b4],.branch [.tree 0x123857ab,.tree 0x1b56789a3,.tree 0x193578ab],.branch [.surv,.tree 0x1a56789b3],.branch [.tree 0x193578ab]],.branch [.branch [.tree 0x462579ab,.tree 0x4b5789a2,.tree 0x4b5789a2,.surv],.branch [.tree 0x123857ab,.tree 0x65789ab3,.tree 0x193578ab],.branch [.tree 0x65789ab3,.tree 0x65789ab3],.branch [.tree 0x193578ab]],.branch [.tree 0x1238579a,.branch [.tree 0x625379ab,.surv],.branch [.tree 0x165789ab]],.branch [.branch [.tree 0x625379ab,.surv],.branch [.surv]],.branch [.branch [.tree 0x165789ab]]],.branch [.branch [.branch [.tree 0x14689ab3,.tree 0x14689a3b,.tree 0x123689a4b,.tree 0x1b3546789,.tree 0x14689a3b,.tree 0x1b4536789,.tree 0x14689a3b],.branch [.tree 0x146893ab,.tree 0x1236894ab,.tree 0x1b3546789,.tree 0x146893ba,.tree 0x1b4536789,.tree 0x146893ba],.branch [.tree 0x1236894ab,.tree 0x1b3546789,.tree 0x1236894ab,.tree 0x1b4536789,.surv],.tree 0x1a3546789,.branch [.tree 0x146893ab,.tree 0x1b4536789,.tree 0x146893ab],.tree 0x1a4536789,.branch [.tree 0x146893ab]],.branch [.branch [.tree 0x146579ab,.tree 0x14b2579a,.tree 0x142b579a,.tree 0x142b579a,.tree 0x1b456789a,.tree 0x14683b9a],.branch [.tree 0x1236849ab,.surv,.tree 0x126579ab4,.tree 0x1b456789a,.surv],.branch [.tree 0x462579ab,.tree 0x1a56789b4,.surv,.tree 0x1a56789b4],.branch [.tree 0x123957ab,.tree 0x1b56789a3,.tree 0x16579ab3],.branch [.surv,.tree 0x1a56789b3],.branch [.tree 0x16579ab3]],.branch [.branch [.tree 0x1236849ab,.surv,.tree 0x126579ab4,.tree 0x1b456789a,.surv],.branch [.surv,.tree 0x1a56789b4,.surv,.tree 0x1a56789b4],.branch [.tree 0x1236849ab,.tree 0x1b56789a3,.surv],.branch [.surv,.tree 0x1a56789b3],.branch [.surv]],.branch [.branch [.tree 0x462579ab,.surv,.surv,.surv],.branch [.tree 0x1935678ab,.surv,.tree 0x1935678ab],.branch [.surv,.surv],.branch [.tree 0x1935678ab]],.branch [.branch [.tree 0x625379ab,.tree 0x12b3579a,.tree 0x123b579a],.branch [.tree 0x625379ab,.surv],.branch [.tree 0x146839ab]],.branch [.branch [.tree 0x625379ab,.surv],.branch [.surv]],.branch [.branch [.tree 0x146839ab]]],.branch [.branch [.tree 0x1465789a,.tree 0x14a25789,.tree 0x142a5789,.tree 0x142a5789,.branch [.tree 0x625789ab,.surv],.branch [.tree 0x16578ab3]],.branch [.branch [.tree 0x1236489ab,.surv,.tree 0x1265789b4,.tree 0x12b45789a,.tree 0x12b45789a],.branch [.tree 0x462578ab,.tree 0x1265789b4,.tree 0x265789ab4,.tree 0x1a56789b4],.tree 0x1265789a4,.branch [.surv,.surv],.branch [.tree 0x16578ab3]],.branch [.tree 0x4625789a,.branch [.tree 0x123857ab,.tree 0x625789ab,.tree 0x16578ab3],.branch [.tree 0x625789ab,.surv],.branch [.tree 0x16578ab3]],.branch [.tree 0x1238579a,.branch [.tree 0x625379ab,.tree 0x165789b3],.tree 0x165789a3],.branch [.branch [.tree 0x625379ab,.tree 0x65789ab3],.branch [.tree 0x16578ab3]],.branch [.tree 0x165789a3]],.branch [.branch [.branch [.tree 0x1236489ab,.surv,.tree 0x1265789b4,.tree 0x12b45789a,.tree 0x12b45789a],.branch [.surv,.tree 0x1265789b4,.tree 0x265789ab4,.tree 0x1a56789b4],.tree 0x1265789a4,.branch [.surv,.surv],.branch [.surv]],.branch [.branch [.tree 0x462579ab,.tree 0x265789ab4,.tree 0x265789ab4,.surv],.branch [.surv,.surv,.surv],.branch [.surv,.surv],.branch [.surv]],.branch [.branch [.tree 0x625379ab,.tree 0x12b3579a,.tree 0x123b579a],.branch [.tree 0x625379ab,.tree 0x1a56789b3],.branch [.tree 0x183579ab]],.branch [.branch [.tree 0x625379ab,.surv],.branch [.tree 0x195678ab3]],.branch [.branch [.tree 0x183579ab]]],.branch [.branch [.tree 0x4625789a,.branch [.tree 0x625789ab,.tree 0x625789ab,.surv],.branch [.tree 0x625789ab,.surv],.branch [.surv]],.branch [.branch [.tree 0x625379ab,.tree 0x12b3579a,.tree 0x123b579a],.branch [.tree 0x625379ab,.tree 0x65789ab3],.branch [.tree 0x183579ab]],.branch [.branch [.tree 0x625379ab,.tree 0x65789ab3],.branch [.tree 0x65789ab3]],.branch [.branch [.tree 0x183579ab]]],.branch [.branch [.tree 0x6253789a,.tree 0x12a35789,.tree 0x123a5789],.branch [.tree 0x6253789a,.branch [.surv]],.branch [.branch [.tree 0x146389ab]]],.branch [.branch [.tree 0x6253789a,.branch [.surv]],.branch [.branch [.surv]]],.branch [.branch [.branch [.tree 0x146389ab]]]]

private def initPairCert1 : InitCert :=
  .branch [.branch [.tree 0x123645789,.branch [.tree 0x146789a3,.branch [.tree 0x178293ab,.tree 0x14678b93,.tree 0x1467893b,.tree 0x195678b34,.tree 0x1b354678a,.tree 0x1467893b,.tree 0x1b453678a,.tree 0x1467893b],.tree 0x14678a93,.tree 0x1467893a,.tree 0x195678a34,.branch [.tree 0x147829ab,.tree 0x1467893b,.tree 0x16789ab3,.tree 0x1467893b],.tree 0x1467893a,.branch [.tree 0x17829ab3,.tree 0x1467893b],.tree 0x1467893a],.branch [.branch [.tree 0x146359ab,.surv,.tree 0x178239ab,.tree 0x1478b29a,.tree 0x1b3546789,.tree 0x14782b9a,.tree 0x1b4536789,.tree 0x178239ab],.branch [.tree 0x14678ab3,.tree 0x14678a3b,.tree 0x34b56789a,.tree 0x1b3546789,.tree 0x14678a3b,.tree 0x1b4536789,.tree 0x14678a3b],.branch [.tree 0x146783ab,.surv,.tree 0x1b3546789,.tree 0x146783ba,.tree 0x1b4536789,.tree 0x146783ba],.branch [.tree 0x1478ab29,.tree 0x1b3546789,.tree 0x126578ab4,.tree 0x1b4536789,.surv],.tree 0x1a3546789,.branch [.tree 0x146783ab,.tree 0x1b4536789,.tree 0x146783ab],.tree 0x1a4536789,.branch [.tree 0x146783ab]],.branch [.tree 0x146789a3,.tree 0x1467893a,.branch [.tree 0x146789ab,.tree 0x1b3546789,.tree 0x1467893b,.tree 0x1b4536789,.tree 0x1467893b],.tree 0x1a3546789,.tree 0x1467893a,.tree 0x1a4536789,.tree 0x1467893a],.branch [.tree 0x1467839a,.branch [.tree 0x1265789ab,.surv,.tree 0x146783b9,.tree 0x12b45789a,.tree 0x146783b9],.branch [.tree 0x478329ab,.tree 0x146783b9,.tree 0x4783b29a,.tree 0x146783b9],.tree 0x146783a9,.branch [.tree 0x1782ab39,.tree 0x146783b9],.tree 0x146783a9],.branch [.branch [.tree 0x14789ab2,.tree 0x14789a2b,.tree 0x1265789b4,.tree 0x12b45789a,.tree 0x12b45789a],.branch [.tree 0x147892ab,.tree 0x1265789b4,.tree 0x265789ab4,.tree 0x146789ab],.tree 0x1265789a4,.branch [.tree 0x16789ab3,.tree 0x1a56789b3],.branch [.tree 0x146783ab]],.branch [.branch [.tree 0x147829ab,.tree 0x147829ab,.tree 0x4783b29a,.tree 0x67823b9a],.branch [.tree 0x146783ab,.tree 0x4783ab29,.tree 0x146783ab],.branch [.tree 0x4783ab29,.tree 0x46783ab9],.branch [.tree 0x146783ab]],.branch [.tree 0x1467839a,.branch [.tree 0x47839ab2,.tree 0x1467839b],.tree 0x1467839a],.branch [.branch [.tree 0x17829ab3,.tree 0x17829a3b],.branch [.tree 0x146783ab]],.branch [.tree 0x1467839a]],.branch [.branch [.tree 0x4735289a,.branch [.tree 0x128936ab4,.tree 0x1467b893,.tree 0x1467893b,.tree 0x18567ab34,.tree 0x147289ba,.tree 0x1467893b,.tree 0x17289b3a,.tree 0x1467893b],.tree 0x1467a893,.tree 0x1467893a,.branch [.tree 0x1289364ab,.tree 0x147a289b,.tree 0x1467893b,.tree 0x167a89b3,.tree 0x1467893b],.branch [.tree 0x462589ab,.tree 0x1467893b,.tree 0x7589ab32,.tree 0x1467893b],.tree 0x1467893a,.branch [.tree 0x625389ab,.tree 0x1467893b],.tree 0x1467893a],.branch [.branch [.tree 0x146359ab,.tree 0x128369ab4,.tree 0x185679b34,.tree 0x185679b34,.tree 0x1b354679a,.tree 0x185679b43,.tree 0x1b453679a,.tree 0x185679b43],.branch [.tree 0x1467ab83,.tree 0x185679b34,.tree 0x185679b34,.tree 0x1b354679a,.tree 0x185679b43,.tree 0x1b453679a,.tree 0x185679b43],.tree 0x185679a34,.tree 0x185679a34,.branch [.tree 0x14728ab9,.tree 0x185679b43,.surv,.tree 0x185679b43],.tree 0x185679a43,.branch [.tree 0x1728ab39,.tree 0x185679b43],.tree 0x185679a43],.branch [.tree 0x14679a83,.tree 0x1467983a,.tree 0x185679a34,.branch [.tree 0x146798ab,.tree 0x1467983b,.tree 0x16798ab3,.tree 0x1467983b],.tree 0x1467983a,.branch [.surv,.tree 0x1467983b],.tree 0x1467983a],.branch [.tree 0x1467839a,.branch [.tree 0x1283649ab,.surv,.tree 0x146783b9,.tree 0x167a8b39,.tree 0x146783b9],.branch [.tree 0x462589ab,.tree 0x146783b9,.tree 0x1678ab39,.tree 0x146783b9],.tree 0x146783a9,.branch [.tree 0x1728ab39,.tree 0x146783b9],.tree 0x146783a9],.branch [.branch [.tree 0x1283649ab,.tree 0x1479a28b,.tree 0x126579ab4,.tree 0x265789ab4,.tree 0x14679a8b],.branch [.tree 0x147928ab,.tree 0x147928ab,.tree 0x265789ab4,.tree 0x146798ab],.branch [.tree 0x146783ab,.surv,.tree 0x146783ab],.branch [.tree 0x16798ab3,.surv],.branch [.tree 0x146783ab]],.branch [.branch [.tree 0x462589ab,.tree 0x147289ab,.tree 0x265789ab4,.tree 0x146789ab],.branch [.tree 0x146783ab,.tree 0x7589ab32,.tree 0x146783ab],.branch [.tree 0x7589ab32,.surv],.branch [.tree 0x146783ab]],.branch [.tree 0x1467839a,.branch [.tree 0x625389ab,.tree 0x1467839b],.tree 0x1467839a],.branch [.branch [.tree 0x625389ab,.tree 0x17289a3b],.branch [.tree 0x146783ab]],.branch [.tree 0x1467839a]],.branch [.branch [.tree 0x1463589a,.branch [.tree 0x123689ab4,.tree 0x123689a4b,.tree 0x123689a4b,.tree 0x1b3546789,.tree 0x123689a4b,.tree 0x1b4536789,.tree 0x34b56789a],.branch [.tree 0x1236894ab,.tree 0x1236894ab,.tree 0x1b3546789,.tree 0x1236894ab,.tree 0x1b4536789,.tree 0x16589ab3],.branch [.tree 0x1236894ab,.tree 0x1b3546789,.tree 0x1236894ab,.tree 0x1b4536789,.surv],.tree 0x1a3546789,.branch [.tree 0x1236894ab,.tree 0x1b4536789,.surv],.tree 0x1a4536789,.branch [.tree 0x172389ab]],.branch [.branch [.tree 0x14679ab3,.tree 0x14679a3b,.tree 0x123689a4b,.tree 0x1b3546789,.tree 0x14679a3b,.tree 0x1b4536789,.tree 0x14679a3b],.branch [.tree 0x146793ab,.tree 0x1236894ab,.tree 0x1b3546789,.tree 0x146793ba,.tree 0x1b4536789,.tree 0x146793ba],.branch [.tree 0x1236894ab,.tree 0x1b3546789,.tree 0x1236894ab,.tree 0x1b4536789,.surv],.tree 0x1a3546789,.branch [.tree 0x146793ab,.tree 0x1b4536789,.tree 0x146793ab],.tree 0x1a4536789,.branch [.tree 0x146793ab]],.branch [.branch [.tree 0x147259ab,.tree 0x1236849ab,.tree 0x47329ab8,.tree 0x14673b9a,.tree 0x172b389a,.tree 0x14673b9a],.branch [.tree 0x1236849ab,.surv,.tree 0x126579ab4,.tree 0x1b456789a,.surv],.branch [.tree 0x47329ab8,.tree 0x473b29a8,.tree 0x473b29a8,.tree 0x67238b9a],.branch [.tree 0x14673ab9,.tree 0x473ab298,.tree 0x14673ab9],.branch [.tree 0x172ab389,.tree 0x172a38b9],.branch [.tree 0x14673ab9]],.branch [.branch [.tree 0x1236849ab,.tree 0x1479a2b8,.tree 0x126579ab4,.tree 0x4679ab28,.surv],.branch [.tree 0x14792ab8,.tree 0x14792ab8,.surv,.tree 0x1a56789b4],.branch [.tree 0x1236849ab,.tree 0x4679ab28,.surv],.branch [.tree 0x4679ab28,.tree 0x1a56789b3],.branch [.surv]],.branch [.branch [.tree 0x14729ab8,.tree 0x14729ab8,.tree 0x473b29a8,.tree 0x67238b9a],.branch [.tree 0x14729ab8,.tree 0x473ab298,.tree 0x1935678ab],.branch [.tree 0x473ab298,.surv],.branch [.tree 0x67238ab9]],.branch [.branch [.tree 0x172539ab,.tree 0x4739ab28,.tree 0x146739ab],.branch [.tree 0x4739ab28,.surv],.branch [.tree 0x146739ab]],.branch [.branch [.tree 0x1729ab38,.tree 0x1729a38b],.branch [.tree 0x172938ab]],.branch [.branch [.tree 0x146739ab]]],.branch [.branch [.tree 0x146789a3,.tree 0x1467893a,.branch [.tree 0x1236894ab,.tree 0x1b3546789,.tree 0x1467893b,.tree 0x1b4536789,.tree 0x1467893b],.tree 0x1a3546789,.tree 0x1467893a,.tree 0x1a4536789,.tree 0x1467893a],.branch [.tree 0x1467839a,.branch [.tree 0x1236849ab,.surv,.tree 0x146783b9,.tree 0x1678ab39,.tree 0x146783b9],.branch [.tree 0x467839ab,.tree 0x146783b9,.tree 0x1678ab39,.tree 0x146783b9],.tree 0x146783a9,.branch [.tree 0x46783ab9,.tree 0x146783b9],.tree 0x146783a9],.branch [.branch [.tree 0x1236849ab,.tree 0x146789ab,.tree 0x126579ab4,.tree 0x1b456789a,.tree 0x146789ab],.branch [.tree 0x146789ab,.tree 0x146789ab,.surv,.tree 0x146789ab],.branch [.tree 0x146783ab,.tree 0x1b56789a3,.tree 0x146783ab],.branch [.tree 0x16789ab3,.tree 0x1a56789b3],.branch [.tree 0x146783ab]],.branch [.branch [.tree 0x146789ab,.tree 0x146789ab,.tree 0x46783b9a,.tree 0x146789ab],.branch [.tree 0x146783ab,.tree 0x46783ab9,.tree 0x146783ab],.branch [.tree 0x16789ab3,.tree 0x46783ab9],.branch [.tree 0x146783ab]],.branch [.tree 0x1467839a,.branch [.tree 0x467839ab,.tree 0x1467839b],.tree 0x1467839a],.branch [.branch [.tree 0x467839ab,.tree 0x467839ab],.branch [.tree 0x146783ab]],.branch [.tree 0x1467839a]],.branch [.branch [.tree 0x1472589a,.branch [.tree 0x1236489ab,.surv,.tree 0x14673b89,.tree 0x12b45789a,.tree 0x14673b89],.branch [.tree 0x462589ab,.tree 0x14673b89,.tree 0x473b289a,.tree 0x14673b89],.tree 0x14673a89,.branch [.tree 0x172ab389,.tree 0x14673b89],.tree 0x14673a89],.branch [.branch [.tree 0x1236489ab,.surv,.tree 0x1265789b4,.tree 0x12b45789a,.tree 0x12b45789a],.branch [.surv,.tree 0x1265789b4,.tree 0x265789ab4,.tree 0x1a56789b4],.tree 0x1265789a4,.branch [.tree 0x1679ab38,.surv],.branch [.tree 0x14673ab8]],.branch [.branch [.tree 0x462589ab,.tree 0x473b289a,.tree 0x473b289a,.tree 0x6723b89a],.branch [.tree 0x14673ab8,.tree 0x473ab289,.tree 0x14673ab8],.branch [.tree 0x473ab289,.tree 0x4673ab89],.branch [.tree 0x14673ab8]],.branch [.tree 0x146739a8,.branch [.tree 0x4739ab28,.tree 0x146739b8],.tree 0x146739a8],.branch [.branch [.tree 0x1729ab38,.tree 0x1729a3b8],.branch [.tree 0x14673ab8]],.branch [.tree 0x146739a8]],.branch [.branch [.branch [.tree 0x1236489ab,.tree 0x14789a2b,.tree 0x1265789b4,.tree 0x12b45789a,.tree 0x12b45789a],.branch [.tree 0x147892ab,.tree 0x1265789b4,.tree 0x265789ab4,.tree 0x146789ab],.tree 0x1265789a4,.branch [.tree 0x46789ab2,.surv],.branch [.tree 0x146789ab]],.branch [.branch [.tree 0x147829ab,.tree 0x147829ab,.tree 0x265789ab4,.tree 0x146789ab],.branch [.tree 0x147829ab,.surv,.tree 0x146789ab],.branch [.surv,.surv],.branch [.tree 0x146789ab]],.branch [.branch [.tree 0x172539ab,.tree 0x46789ab2,.tree 0x146739ab],.branch [.tree 0x46789ab2,.tree 0x1a56789b3],.branch [.tree 0x146739ab]],.branch [.branch [.tree 0x16789ab3,.surv],.branch [.tree 0x195678ab3]],.branch [.branch [.tree 0x146739ab]]],.branch [.branch [.branch [.tree 0x462589ab,.tree 0x147289ab,.tree 0x473b289a,.tree 0x6723b89a],.branch [.tree 0x147289ab,.tree 0x473ab289,.tree 0x146789ab],.branch [.tree 0x473ab289,.tree 0x4673ab89],.branch [.tree 0x6723ab89]],.branch [.branch [.tree 0x172539ab,.tree 0x4739ab28,.tree 0x146739ab],.branch [.tree 0x4739ab28,.tree 0x46739ab8],.branch [.tree 0x146739ab]],.branch [.branch [.tree 0x4739ab28,.tree 0x46739ab8],.branch [.tree 0x46739ab8]],.branch [.branch [.tree 0x146739ab]]],.branch [.branch [.tree 0x1725389a,.branch [.tree 0x625389ab,.tree 0x1467389b],.tree 0x1467389a],.branch [.branch [.tree 0x625389ab,.tree 0x7589ab23],.branch [.tree 0x146738ab]],.branch [.tree 0x1467389a]],.branch [.branch [.branch [.tree 0x625389ab,.tree 0x17289a3b],.branch [.tree 0x172893ab]],.branch [.branch [.tree 0x146739ab]]],.branch [.branch [.tree 0x1467389a]]]

private def initPairCert2 : InitCert :=
  .branch [.branch [.branch [.tree 0x146789a3,.tree 0x432a5789,.tree 0x146a7893,.tree 0x432a5789,.tree 0x12789364a,.tree 0x432a5789,.tree 0x43a25789,.tree 0x43a25789,.tree 0x1467893a],.branch [.tree 0x1278369a4,.tree 0x1278369a4,.tree 0x12783694a,.tree 0x12783694a,.branch [.tree 0x462578ab,.tree 0x12783694b,.tree 0x4b5789a2,.tree 0x1278a69b4],.tree 0x12783694a,.branch [.tree 0x625378ab,.tree 0x1278a39b],.branch [.tree 0x146783ab]],.branch [.tree 0x1469a783,.tree 0x1469783a,.tree 0x12783694a,.branch [.tree 0x462578ab,.tree 0x1469783b,.tree 0x16978ab3,.tree 0x1469783b],.tree 0x1469783a,.branch [.tree 0x625378ab,.tree 0x1469783b],.tree 0x1469783a],.branch [.tree 0x1467839a,.tree 0x12783649a,.tree 0x4625789a,.tree 0x146783a9,.branch [.tree 0x625378ab,.tree 0x146783b9],.tree 0x146783a9],.branch [.tree 0x12783649a,.branch [.tree 0x462578ab,.tree 0x12783649b,.tree 0x265789ab4,.tree 0x146978ab],.tree 0x12783649a,.branch [.tree 0x625378ab,.tree 0x1278a36b9],.branch [.tree 0x146783ab]],.branch [.tree 0x4625789a,.branch [.tree 0x146783ab,.tree 0x625378ab,.tree 0x146783ab],.branch [.tree 0x625378ab,.tree 0x65789ab3],.branch [.tree 0x146783ab]],.branch [.tree 0x1467839a,.tree 0x6253789a,.tree 0x1467839a],.branch [.tree 0x6253789a,.branch [.tree 0x146783ab]],.branch [.tree 0x1467839a]],.branch [.branch [.tree 0x1463589a,.tree 0x1273689a4,.tree 0x12736894a,.tree 0x12736894a,.branch [.tree 0x1427ab89,.tree 0x12736894b,.tree 0x127ab6894,.tree 0x175689b43],.tree 0x12736894a,.branch [.tree 0x127ab389,.tree 0x175689b43],.tree 0x175689a43],.branch [.tree 0x1273689a4,.tree 0x12736894a,.tree 0x12736894a,.branch [.surv,.tree 0x12736894b,.tree 0x127ab6894,.tree 0x175689b43],.tree 0x12736894a,.branch [.tree 0x127ab3689,.tree 0x175689b43],.tree 0x175689a43],.branch [.tree 0x12736849a,.tree 0x12736849a,.branch [.tree 0x462579ab,.tree 0x12736849b,.tree 0x4b5789a2,.surv],.tree 0x12736849a,.branch [.tree 0x127ab389,.tree 0x127a38b9],.branch [.tree 0x14673ab9]],.branch [.tree 0x12736849a,.branch [.tree 0x14927ab8,.tree 0x12736849b,.surv,.surv],.tree 0x12736849a,.branch [.tree 0x127ab3689,.tree 0x127a368b9],.branch [.tree 0x127368ab9]],.branch [.branch [.tree 0x462579ab,.tree 0x14279ab8,.tree 0x4b5789a2,.tree 0x1279a68b4],.branch [.tree 0x1273684ab,.tree 0x1279b684a,.tree 0x127968b4a],.branch [.tree 0x65789ab3,.tree 0x65789ab3],.branch [.tree 0x65789ab3]],.branch [.tree 0x12736849a,.branch [.tree 0x625379ab,.surv],.branch [.tree 0x146739ab]],.branch [.branch [.tree 0x625379ab,.tree 0x1279a38b],.branch [.tree 0x127938ab]],.branch [.branch [.tree 0x146739ab]]],.branch [.branch [.tree 0x14689a73,.tree 0x1468973a,.tree 0x12736894a,.branch [.tree 0x146897ab,.tree 0x1468973b,.tree 0x16897ab3,.tree 0x1468973b],.tree 0x1468973a,.branch [.tree 0x127ab3689,.tree 0x1468973b],.tree 0x1468973a],.branch [.tree 0x1468739a,.tree 0x12736849a,.branch [.tree 0x462579ab,.tree 0x146873b9,.tree 0x1687ab39,.tree 0x146873b9],.tree 0x146873a9,.branch [.tree 0x127ab3689,.tree 0x146873b9],.tree 0x146873a9],.branch [.tree 0x12736849a,.branch [.tree 0x146897ab,.tree 0x12736849b,.surv,.tree 0x146897ab],.tree 0x12736849a,.branch [.tree 0x16897ab3,.tree 0x127a368b9],.branch [.tree 0x146873ab]],.branch [.branch [.tree 0x462579ab,.tree 0x146879ab,.tree 0x1279ab684,.tree 0x146879ab],.branch [.tree 0x146873ab,.tree 0x1279b684a,.tree 0x146873ab],.branch [.tree 0x16879ab3,.surv],.branch [.tree 0x146873ab]],.branch [.tree 0x1468739a,.branch [.tree 0x625379ab,.tree 0x1468739b],.tree 0x1468739a],.branch [.branch [.tree 0x625379ab,.tree 0x1279a368b],.branch [.tree 0x146873ab]],.branch [.tree 0x1468739a]],.branch [.branch [.tree 0x1427589a,.tree 0x12736489a,.tree 0x4625789a,.tree 0x14673a89,.branch [.tree 0x127ab389,.tree 0x14673b89],.tree 0x14673a89],.branch [.tree 0x12736489a,.branch [.tree 0x462578ab,.tree 0x12736489b,.tree 0x265789ab4,.surv],.tree 0x12736489a,.branch [.tree 0x1697ab38,.tree 0x127a36b89],.branch [.tree 0x14673ab8]],.branch [.tree 0x4625789a,.branch [.tree 0x14673ab8,.tree 0x625789ab,.tree 0x14673ab8],.branch [.tree 0x1679ab38,.surv],.branch [.tree 0x14673ab8]],.branch [.tree 0x146739a8,.branch [.tree 0x625379ab,.tree 0x146739b8],.tree 0x146739a8],.branch [.branch [.tree 0x625379ab,.tree 0x1279a3b8],.branch [.tree 0x14673ab8]],.branch [.tree 0x146739a8]],.branch [.branch [.tree 0x12736489a,.branch [.tree 0x148927ab,.tree 0x12736489b,.tree 0x265789ab4,.tree 0x146897ab],.tree 0x12736489a,.branch [.tree 0x127ab3689,.tree 0x127a36b89],.branch [.tree 0x12736ab89]],.branch [.branch [.tree 0x462579ab,.tree 0x148279ab,.tree 0x265789ab4,.tree 0x146879ab],.branch [.tree 0x1273648ab,.surv,.tree 0x146879ab],.branch [.surv,.surv],.branch [.tree 0x146879ab]],.branch [.tree 0x12736489a,.branch [.tree 0x625379ab,.surv],.branch [.tree 0x146739ab]],.branch [.branch [.tree 0x625379ab,.tree 0x1279a36b8],.branch [.tree 0x127936ab8]],.branch [.branch [.tree 0x146739ab]]],.branch [.branch [.tree 0x4625789a,.branch [.tree 0x142789ab,.tree 0x12789b64a,.tree 0x146789ab],.branch [.tree 0x625789ab,.surv],.branch [.tree 0x146789ab]],.branch [.branch [.tree 0x127359ab,.tree 0x625379ab,.tree 0x146739ab],.branch [.tree 0x625379ab,.tree 0x65789ab3],.branch [.tree 0x146739ab]],.branch [.branch [.tree 0x625379ab,.tree 0x65789ab3],.branch [.tree 0x65789ab3]],.branch [.branch [.tree 0x146739ab]]],.branch [.branch [.tree 0x1273589a,.tree 0x6253789a,.tree 0x1467389a],.branch [.tree 0x6253789a,.branch [.tree 0x146738ab]],.branch [.tree 0x1467389a]],.branch [.branch [.tree 0x6253789a,.branch [.tree 0x127893ab]],.branch [.branch [.tree 0x146739ab]]],.branch [.branch [.tree 0x1467389a]]]

private def initPairCert3 : InitCert :=
  .branch [.branch [.tree 0x14635789,.branch [.tree 0x1236789a4,.tree 0x12367894a,.tree 0x12367894a,.tree 0x1a3546789,.tree 0x12367894a,.tree 0x1a4536789,.branch [.tree 0x1236789ab]],.branch [.tree 0x12367849a,.tree 0x12367849a,.branch [.tree 0x4329ab78,.tree 0x12367849b,.tree 0x43b29a78,.tree 0x165789b3],.tree 0x12367849a,.branch [.tree 0x12ab3789,.tree 0x165789b3],.tree 0x165789a3],.branch [.tree 0x12367849a,.branch [.tree 0x1492ab78,.tree 0x12367849b,.tree 0x2367849ab,.tree 0x1a56789b4],.tree 0x12367849a,.branch [.tree 0x12ab36789,.tree 0x12a3678b9],.branch [.tree 0x193578ab]],.branch [.branch [.tree 0x1429ab78,.tree 0x1429ab78,.tree 0x43b29a78,.tree 0x62378b9a],.branch [.tree 0x1236784ab,.tree 0x43ab2978,.tree 0x193578ab],.branch [.tree 0x43ab2978,.tree 0x65789ab3],.branch [.tree 0x193578ab]],.branch [.tree 0x12367849a,.branch [.tree 0x439ab278,.surv],.branch [.tree 0x165789ab]],.branch [.branch [.tree 0x129ab378,.tree 0x129a378b],.branch [.tree 0x129378ab]],.branch [.branch [.tree 0x123789ab]]],.branch [.branch [.tree 0x1236789a4,.tree 0x12367894a,.tree 0x12367894a,.tree 0x1a3546789,.tree 0x12367894a,.tree 0x1a4536789,.branch [.tree 0x146893ab]],.branch [.tree 0x12367849a,.tree 0x12367849a,.branch [.tree 0x2367849ab,.tree 0x12367849b,.tree 0x2367849ab,.tree 0x1a56789b4],.tree 0x12367849a,.branch [.tree 0x12ab36789,.tree 0x12a3678b9],.branch [.tree 0x16579ab3]],.branch [.tree 0x12367849a,.branch [.tree 0x2367849ab,.tree 0x12367849b,.tree 0x2367849ab,.tree 0x1a56789b4],.tree 0x12367849a,.branch [.tree 0x12ab36789,.tree 0x12a3678b9],.branch [.tree 0x123678ab9]],.branch [.branch [.tree 0x2367849ab,.tree 0x2367849ab,.tree 0x129ab6784,.tree 0x129a678b4],.branch [.tree 0x1236784ab,.tree 0x129b6784a,.tree 0x129678b4a],.branch [.tree 0x2367849ab,.surv],.branch [.tree 0x1935678ab]],.branch [.tree 0x12367849a,.branch [.tree 0x2367849ab,.surv],.branch [.tree 0x146839ab]],.branch [.branch [.tree 0x129ab3678,.tree 0x129a3678b],.branch [.tree 0x1293678ab]],.branch [.branch [.tree 0x146839ab]]],.branch [.branch [.tree 0x1427589a,.tree 0x12367489a,.branch [.tree 0x462589ab,.tree 0x12367489b,.tree 0x43b289a7,.tree 0x6237b89a],.tree 0x12367489a,.branch [.tree 0x12ab3789,.tree 0x12a37b89],.branch [.tree 0x16578ab3]],.branch [.tree 0x12367489a,.branch [.tree 0x49578ab2,.tree 0x12367489b,.tree 0x2367489ab,.tree 0x1a56789b4],.tree 0x12367489a,.branch [.tree 0x12ab36789,.tree 0x12a367b89],.branch [.tree 0x16578ab3]],.branch [.branch [.tree 0x462589ab,.tree 0x43b289a7,.tree 0x43b289a7,.tree 0x6237b89a],.branch [.tree 0x1236748ab,.tree 0x43ab2897,.tree 0x16578ab3],.branch [.tree 0x43ab2897,.surv],.branch [.tree 0x16578ab3]],.branch [.tree 0x12367489a,.branch [.tree 0x439ab287,.tree 0x165789b3],.tree 0x165789a3],.branch [.branch [.tree 0x129ab378,.tree 0x129a37b8],.branch [.tree 0x16578ab3]],.branch [.tree 0x165789a3]],.branch [.branch [.tree 0x12367489a,.branch [.tree 0x14892ab7,.tree 0x12367489b,.tree 0x2367489ab,.tree 0x1a56789b4],.tree 0x12367489a,.branch [.tree 0x12ab36789,.tree 0x12a367b89],.branch [.tree 0x12367ab89]],.branch [.branch [.tree 0x14829ab7,.tree 0x14829ab7,.tree 0x2367489ab,.surv],.branch [.tree 0x1236748ab,.tree 0x2367489ab,.surv],.branch [.tree 0x2367489ab,.surv],.branch [.surv]],.branch [.tree 0x12367489a,.branch [.tree 0x4689ab27,.tree 0x1a56789b3],.branch [.tree 0x183579ab]],.branch [.branch [.tree 0x129ab3678,.tree 0x129a367b8],.branch [.tree 0x129367ab8]],.branch [.branch [.tree 0x183579ab]]],.branch [.branch [.branch [.tree 0x462589ab,.tree 0x14289ab7,.tree 0x43b289a7,.tree 0x6237b89a],.branch [.tree 0x14289ab7,.tree 0x43ab2897,.tree 0x128967b4a],.branch [.tree 0x43ab2897,.surv],.branch [.tree 0x6237ab89]],.branch [.branch [.tree 0x123759ab,.tree 0x439ab287,.tree 0x183579ab],.branch [.tree 0x439ab287,.tree 0x65789ab3],.branch [.tree 0x183579ab]],.branch [.branch [.tree 0x439ab287,.tree 0x65789ab3],.branch [.tree 0x65789ab3]],.branch [.branch [.tree 0x183579ab]]],.branch [.branch [.tree 0x1237589a,.branch [.tree 0x625389ab,.surv],.branch [.tree 0x146389ab]],.branch [.branch [.tree 0x625389ab,.surv],.branch [.surv]],.branch [.branch [.tree 0x146389ab]]],.branch [.branch [.branch [.tree 0x625389ab,.tree 0x1289a37b],.branch [.tree 0x128937ab]],.branch [.branch [.tree 0x128379ab]]],.branch [.branch [.branch [.tree 0x146389ab]]]]

private def initPairCert4 : InitCert :=
  .branch [.branch [.branch [.tree 0x146789a3,.tree 0x1467893a,.tree 0x12367894a,.tree 0x1a3546789,.tree 0x1467893a,.tree 0x1a4536789,.tree 0x1467893a],.branch [.tree 0x1467839a,.tree 0x12367849a,.branch [.tree 0x467839ab,.tree 0x146783b9,.tree 0x1678ab39,.tree 0x146783b9],.tree 0x146783a9,.branch [.tree 0x12ab36789,.tree 0x146783b9],.tree 0x146783a9],.branch [.tree 0x12367849a,.branch [.tree 0x146789ab,.tree 0x12367849b,.tree 0x2367849ab,.tree 0x146789ab],.tree 0x12367849a,.branch [.tree 0x16789ab3,.tree 0x12a3678b9],.branch [.tree 0x146783ab]],.branch [.branch [.tree 0x146789ab,.tree 0x146789ab,.tree 0x129ab6784,.tree 0x146789ab],.branch [.tree 0x146783ab,.tree 0x129b6784a,.tree 0x146783ab],.branch [.tree 0x16789ab3,.tree 0x46783ab9],.branch [.tree 0x146783ab]],.branch [.tree 0x1467839a,.branch [.tree 0x467839ab,.tree 0x1467839b],.tree 0x1467839a],.branch [.branch [.tree 0x129ab3678,.tree 0x129a3678b],.branch [.tree 0x146783ab]],.branch [.tree 0x1467839a]],.branch [.branch [.tree 0x1467389a,.tree 0x12367489a,.branch [.tree 0x462589ab,.tree 0x14673b89,.tree 0x167ab389,.tree 0x14673b89],.tree 0x14673a89,.branch [.tree 0x12ab36789,.tree 0x14673b89],.tree 0x14673a89],.branch [.tree 0x12367489a,.branch [.tree 0x2367489ab,.tree 0x12367489b,.tree 0x2367489ab,.tree 0x1a56789b4],.tree 0x12367489a,.branch [.tree 0x1679ab38,.tree 0x12a367b89],.branch [.tree 0x14673ab8]],.branch [.branch [.tree 0x462589ab,.tree 0x4673b89a,.tree 0x4673b89a,.tree 0x4673b89a],.branch [.tree 0x14673ab8,.tree 0x4673ab89,.tree 0x14673ab8],.branch [.tree 0x1679ab38,.tree 0x4673ab89],.branch [.tree 0x14673ab8]],.branch [.tree 0x146739a8,.branch [.tree 0x46739ab8,.tree 0x146739b8],.tree 0x146739a8],.branch [.branch [.tree 0x129ab3678,.tree 0x129a367b8],.branch [.tree 0x14673ab8]],.branch [.tree 0x146739a8]],.branch [.branch [.tree 0x12367489a,.branch [.tree 0x146789ab,.tree 0x12367489b,.tree 0x2367489ab,.tree 0x146789ab],.tree 0x12367489a,.branch [.tree 0x12ab36789,.tree 0x12a367b89],.branch [.tree 0x12367ab89]],.branch [.branch [.tree 0x146789ab,.tree 0x146789ab,.tree 0x2367489ab,.tree 0x146789ab],.branch [.tree 0x1236748ab,.tree 0x2367489ab,.tree 0x146789ab],.branch [.tree 0x2367489ab,.surv],.branch [.tree 0x146789ab]],.branch [.tree 0x12367489a,.branch [.tree 0x2367489ab,.tree 0x1a56789b3],.branch [.tree 0x146739ab]],.branch [.branch [.tree 0x16789ab3,.tree 0x129a367b8],.branch [.tree 0x129367ab8]],.branch [.branch [.tree 0x146739ab]]],.branch [.branch [.branch [.tree 0x462589ab,.tree 0x146789ab,.tree 0x1289ab674,.tree 0x146789ab],.branch [.tree 0x146789ab,.tree 0x1289b674a,.tree 0x146789ab],.branch [.tree 0x4673ab89,.tree 0x4673ab89],.branch [.tree 0x146789ab]],.branch [.branch [.tree 0x146739ab,.tree 0x128b6749a,.tree 0x146739ab],.branch [.tree 0x46739ab8,.tree 0x46739ab8],.branch [.tree 0x146739ab]],.branch [.branch [.tree 0x16789ab3,.tree 0x46739ab8],.branch [.tree 0x46739ab8]],.branch [.branch [.tree 0x146739ab]]],.branch [.branch [.tree 0x1467389a,.branch [.tree 0x625389ab,.tree 0x1467389b],.tree 0x1467389a],.branch [.branch [.tree 0x625389ab,.tree 0x467389ab],.branch [.tree 0x146738ab]],.branch [.tree 0x1467389a]],.branch [.branch [.branch [.tree 0x625389ab,.tree 0x1289a367b],.branch [.tree 0x1289367ab]],.branch [.branch [.tree 0x146739ab]]],.branch [.branch [.tree 0x1467389a]]]

private def initPairCert5 : InitCert :=
  .branch [.branch [.branch [.tree 0x1463789a,.tree 0x14a25789,.tree 0x142a5789,.tree 0x142a5789,.branch [.tree 0x12ab3789,.tree 0x1463b789],.tree 0x1463a789],.branch [.tree 0x12364789a,.branch [.tree 0x462578ab,.tree 0x12364789b,.tree 0x2364789ab,.tree 0x1a56789b4],.tree 0x12364789a,.branch [.tree 0x169ab378,.tree 0x12a36b789],.branch [.tree 0x1463ab78]],.branch [.tree 0x4625789a,.branch [.tree 0x1463ab78,.tree 0x43ab2789,.tree 0x1463ab78],.branch [.tree 0x43ab2789,.tree 0x463ab789],.branch [.tree 0x1463ab78]],.branch [.tree 0x14639a78,.branch [.tree 0x439ab278,.tree 0x14639b78],.tree 0x14639a78],.branch [.branch [.tree 0x129ab378,.tree 0x129a3b78],.branch [.tree 0x1463ab78]],.branch [.tree 0x14639a78]],.branch [.branch [.tree 0x12364789a,.branch [.tree 0x2364789ab,.tree 0x12364789b,.tree 0x2364789ab,.tree 0x1a56789b4],.tree 0x12364789a,.branch [.tree 0x12ab36789,.tree 0x12a36b789],.branch [.tree 0x1236ab789]],.branch [.branch [.tree 0x462579ab,.tree 0x2364789ab,.tree 0x2364789ab,.surv],.branch [.tree 0x1236478ab,.tree 0x2364789ab,.surv],.branch [.tree 0x2364789ab,.surv],.branch [.surv]],.branch [.tree 0x12364789a,.branch [.tree 0x2364789ab,.surv],.branch [.tree 0x14639ab7]],.branch [.branch [.tree 0x1689ab37,.tree 0x129a36b78],.branch [.tree 0x12936ab78]],.branch [.branch [.tree 0x14639ab7]]],.branch [.branch [.tree 0x4625789a,.branch [.tree 0x43ab2789,.tree 0x43ab2789,.tree 0x463ab789],.branch [.tree 0x43ab2789,.tree 0x463ab789],.branch [.tree 0x623ab789]],.branch [.branch [.tree 0x123759ab,.tree 0x439ab278,.tree 0x14639ab7],.branch [.tree 0x439ab278,.tree 0x4639ab78],.branch [.tree 0x14639ab7]],.branch [.branch [.tree 0x439ab278,.tree 0x4639ab78],.branch [.tree 0x4639ab78]],.branch [.branch [.tree 0x14639ab7]]],.branch [.branch [.tree 0x1237589a,.branch [.tree 0x625389ab,.tree 0x146389b7],.tree 0x146389a7],.branch [.branch [.tree 0x625389ab,.tree 0x46389ab7],.branch [.tree 0x14638ab7]],.branch [.tree 0x146389a7]],.branch [.branch [.branch [.tree 0x625389ab,.tree 0x1289a3b7],.branch [.tree 0x12893ab7]],.branch [.branch [.tree 0x14639ab7]]],.branch [.branch [.tree 0x146389a7]]]

private def initPairCert6 : InitCert :=
  .branch [.branch [.branch [.tree 0x12364789a,.branch [.tree 0x147892ab,.tree 0x12364789b,.tree 0x2364789ab,.tree 0x146789ab],.tree 0x12364789a,.branch [.tree 0x12ab36789,.tree 0x12a36b789],.branch [.tree 0x1236ab789]],.branch [.branch [.tree 0x147829ab,.tree 0x147829ab,.tree 0x2364789ab,.tree 0x146789ab],.branch [.tree 0x1236478ab,.tree 0x2364789ab,.tree 0x146789ab],.branch [.tree 0x2364789ab,.surv],.branch [.tree 0x146789ab]],.branch [.tree 0x12364789a,.branch [.tree 0x46789ab2,.surv],.branch [.tree 0x146789ab]],.branch [.branch [.tree 0x129ab3678,.tree 0x129a36b78],.branch [.tree 0x12936ab78]],.branch [.branch [.tree 0x12369ab78]]],.branch [.branch [.branch [.tree 0x462589ab,.tree 0x147289ab,.tree 0x2364789ab,.tree 0x146789ab],.branch [.tree 0x147289ab,.tree 0x2364789ab,.tree 0x146789ab],.branch [.tree 0x2364789ab,.surv],.branch [.tree 0x146789ab]],.branch [.branch [.tree 0x1236479ab,.tree 0x2364789ab,.tree 0x146789ab],.branch [.tree 0x2364789ab,.surv],.branch [.tree 0x146789ab]],.branch [.branch [.tree 0x2364789ab,.surv],.branch [.surv]],.branch [.branch [.tree 0x146789ab]]],.branch [.branch [.tree 0x12364789a,.branch [.tree 0x625389ab,.tree 0x1a56789b3],.branch [.tree 0x146389ab]],.branch [.branch [.tree 0x625389ab,.surv],.branch [.tree 0x195678ab3]],.branch [.branch [.tree 0x146389ab]]],.branch [.branch [.branch [.tree 0x625389ab,.tree 0x1289a36b7],.branch [.tree 0x128936ab7]],.branch [.branch [.tree 0x128369ab7]]],.branch [.branch [.branch [.tree 0x146389ab]]]]

private def initPairCert7 : InitCert :=
  .branch [.branch [.branch [.tree 0x4625789a,.branch [.tree 0x142789ab,.tree 0x43ab2789,.tree 0x146789ab],.branch [.tree 0x43ab2789,.tree 0x463ab789],.branch [.tree 0x623ab789]],.branch [.branch [.tree 0x142789ab,.tree 0x439ab278,.tree 0x146789ab],.branch [.tree 0x439ab278,.tree 0x4639ab78],.branch [.tree 0x146789ab]],.branch [.branch [.tree 0x439ab278,.tree 0x4639ab78],.branch [.tree 0x4639ab78]],.branch [.branch [.tree 0x6239ab78]]],.branch [.branch [.branch [.tree 0x146389ab,.tree 0x12b3589a,.tree 0x123b589a],.branch [.tree 0x625389ab,.tree 0x46389ab7],.branch [.tree 0x146389ab]],.branch [.branch [.tree 0x625389ab,.tree 0x46389ab7],.branch [.tree 0x46389ab7]],.branch [.branch [.tree 0x146389ab]]],.branch [.branch [.branch [.tree 0x625389ab,.tree 0x46389ab7],.branch [.tree 0x46389ab7]],.branch [.branch [.tree 0x46389ab7]]],.branch [.branch [.branch [.tree 0x146389ab]]]]

private def initPairCert8 : InitCert :=
  .branch [.branch [.branch [.tree 0x1463789a,.tree 0x12a35789,.tree 0x123a5789],.branch [.tree 0x6253789a,.branch [.tree 0x146378ab]],.branch [.tree 0x1463789a]],.branch [.branch [.tree 0x6253789a,.branch [.tree 0x463789ab]],.branch [.branch [.tree 0x146379ab]]],.branch [.branch [.tree 0x1463789a]]]

private def initPairCert9 : InitCert :=
  .branch [.branch [.branch [.tree 0x6253789a,.branch [.tree 0x127893ab]],.branch [.branch [.tree 0x127839ab]]],.branch [.branch [.branch [.tree 0x146389ab]]]]

private def initPairCert10 : InitCert :=
  .branch [.branch [.branch [.tree 0x1463789a]]]

private def initTreesDom : List ℕ := [
  0x12567893,0x12567893,0x12567893,0x12567893,0x12567893,0x12567839,0x12567839,0x12567839,
  0x12567839,0x14256789,0x14256789,0x14256789,0x14256789,0x14256789,0x12567893,0x12567389,
  0x12567389,0x12567389,0x12567389,0x1425679a,0x145673a8,0x12567a38,0x14567398,0x14567398,
  0x12567938,0x14256789,0x14256789,0x14256789,0x14256789,0x14256789,0x125679a3,0x14256789,
  0x14256789,0x125679a3,0x12567893,0x12563789,0x12563789,0x12563789,0x12563789,0x14563a78,
  0x1256a378,0x14563978,0x14563978,0x12569378,0x1425689a,0x1425689a,0x145639a7,0x12569a37,
  0x14563897,0x14563897,0x12569a37,0x12568937,0x14256789,0x14256789,0x14256789,0x14256789,
  0x14256789,0x1256789a,0x14256789,0x14256789,0x125689a3,0x14256789,0x14256789,0x125689a3,
  0x12567893,0x12536789,0x12536789,0x12536789,0x12536789,0x4326789a,0x1453a678,0x125a3678,
  0x14539678,0x14539678,0x12593678,0x4326789a,0x43a26789,0x43a26789,0x14539a67,0x439a2678,
  0x1259a367,0x14538967,0x14538967,0x1259a367,0x12589367,0x1425789a,0x1425789a,0x43a26789,
  0x1425789a,0x439a2678,0x439a2678,0x145389a6,0x4389a267,0x4389a267,0x12589a36,0x14537896,
  0x14537896,0x43789a26,0x12589a36,0x12578936,0x14256789,0x14256789,0x14256789,0x14256789,
  0x14256789,0x439a2678,0x14256789,0x14256789,0x4389a267,0x4389a267,0x14256789,0x14256789,
  0x43789a26,0x43789a26,0x125789a3,0x14256789,0x14256789,0x436789a2,0x436789a2,0x125789a3,
  0x12567893,0x12356789,0x12356789,0x12356789,0x12356789,0x43256789,0x43256789,0x43256789,
  0x14395678,0x14395678,0x12935678,0x43256789,0x43256789,0x43256789,0x43925678,0x43925678,
  0x43925678,0x14389567,0x14389567,0x43892567,0x12893567,0x43256789,0x43256789,0x43256789,
  0x43925678,0x43925678,0x43925678,0x43892567,0x43892567,0x43892567,0x43892567,0x14378956,
  0x14378956,0x43789256,0x43789256,0x12789356,0x43256789,0x43256789,0x43256789,0x43925678,
  0x43925678,0x43925678,0x43892567,0x43892567,0x43892567,0x43892567,0x43789256,0x43789256,
  0x43789256,0x43789256,0x43789256,0x14367895,0x14367895,0x43678925,0x43678925,0x43678925,
  0x12678935,0x14256789,0x14256789,0x14256789,0x14256789,0x14256789,0x43925678,0x14256789,
  0x14256789,0x43892567,0x43892567,0x14256789,0x14256789,0x43789256,0x43789256,0x43789256,
  0x14256789,0x14256789,0x43678925,0x43678925,0x43678925,0x43678925,0x14256789,0x14256789,
  0x43567892,0x43567892,0x43567892,0x43567892,0x12567893
]

private def domSurvSeeds : List (List ℕ) := [[2,2,8,8,10,10],[2,2,8,10,10,18],[2,2,8,10,16,18],[2,2,10,16,18,18],[2,2,16,16,18,18]]

private def roundCerts0 : List (List ℕ × Cert) := [
  ([0,0,1,18,18,18], .ask 1 [0x4839ab2,0x4392567,0x4060439ab2,0x1829ab3] []),
  ([0,0,5,5,9,20], .ask 0 [0x4b56789a,0x607601489a,0x12384567,0x1483567,0x406123894a] []),
  ([0,1,1,10,18,20], .ask 0 [0x19354678,0x12b45678,0x856781234,0x12a35678,0x7569a32,0x64a6239078] []),
  ([0,1,2,4,5,5], .ask 0 [0x123a4567,0x12839ab4,0x203418579a,0x4735268,0x12835467,0x4060147ab3,0x20341857ab] []),
  ([0,1,2,8,9,10], .ask 0 [0x1234a567,0x18567a34,0x12b5679a,0x4735268,0x789862047a,0x6286239b07,0x78b862047a] []),
  ([0,1,4,5,9,20], .ask 0 [0x12b4567a,0x34a56789,0x12394567,0x1473568,0x4060147a28,0x608601479a] []),
  ([0,1,5,9,10,10], .ask 0 [0x1a354678,0x14789ab,0x12384567,0x1b354678,0x78ba620479] []),
  ([0,1,5,9,18,18], .ask 1 [0x93526ab,0x82536ab,0x285679a4,0x4060473ab2,0x4060478ab2,0x74876391ab,0x12384567,0x238567ab] []),
  ([0,1,5,10,10,20], .ask 0 [0x19354678,0x12384567,0x1a5678b4,0x406014729a,0x482569a,0x406014783b] []),
  ([0,1,5,10,18,20], .ask 0 [0x19354678,0x12384567,0x285679a4,0x7569a32,0x406014783b,0x406014789b,0x74ba639078] []),
  ([0,1,5,18,20,20], .miss 0xf275940),
  ([0,1,10,10,20,20], .ask 1 [0x4a25689,0x75689b2,0x4060473289,0x17289ab,0x64764ab189,0x4060147289,0x72ba638907] []),
  ([0,5,5,9,10,10], .ask 0 [0x1a354678,0x14789ab,0x4061237849,0x406237849a] []),
  ([0,5,5,9,10,18], .ask 2 [0x1b453678,0x1a354678,0x1b567893,0x40601789b3,0x27569ab4,0x4061237849,0x74a964b278] []),
  ([0,5,5,9,18,18], .ask 1 [0x93526ab,0x72536ab,0x40623849ab,0x74876391ab,0x1a567893,0x82536ab,0x237849ab] []),
  ([1,2,4,5,10,18], .ask 0 [0x1a354689,0x29567ab4,0x1b453689,0x74b873a069,0x4b56789a,0x4080146973,0x14627a8] []),
  ([1,2,5,5,18,18], .ask 2 [0x1a453689,0x1468973,0x40704893ab,0x82537ab,0x78ba762389] []),
  ([1,2,5,8,9,10], .ask 0 [0x17568934,0x1468739,0x17568a34,0x285679ab] []),
  ([1,2,5,9,18,20], .ask 1 [0x657ab23,0x285679a4,0x1627a3b,0x6286349b17,0x74b863917a,0x6096127a84,0x60b301687a] []),
  ([1,4,5,9,10,18], .ask 2 [0x1b453678,0x1a354678,0x1b567893,0x27569ab4,0x74a964b278,0x4061237849,0x7096412a78] []),
  ([1,5,5,9,10,18], .ask 2 [0x1b453678,0x16789b3,0x1a354678,0x74a964b278,0x4061237849,0x146789a,0x7096412a78,0x27569ab4] []),
  ([1,5,9,10,18,18], .ask 4 [0x659ab32,0x463ab29,0x1678ab3,0x40612ab378,0x1679ab3,0x729864ab27,0x4673ab9] []),
  ([5,5,9,10,18,20], .ask 0 [0x195678b4,0x146789b,0x2367489a] [.miss 0xf2ca580])
]

private def roundCerts1 : List (List ℕ × Cert) := [
  ([0,0,5,5,9,9], .ask 2 [0x1483567,0x60760189a3,0x34a56789,0x40612389ab,0x12384567,0x6567ab412,0x78ba641289] [.ask 2 [0x14893c6,0x1483c57,0x6076014893,0x12384567] []]),
  ([0,1,4,5,9,9], .ask 2 [0x1493568,0x34a56789,0x1473568,0x78a7641289,0x6567ab412,0x12384567,0x607612389a,0x78ba641289] [.ask 2 [0x1473c58,0x1b3568c,0x12389cb6,0x1473568,0x78b7641289] []]),
  ([0,1,5,5,9,20], .ask 2 [0x147893b,0x3a56789b,0x40601789a3,0x12384567,0x78a7641289] [.ask 4 [0x123bc56,0x143bc56,0x40612389bc,0x618634bc71,0x79987634b1,0x3a56789b,0x7187634ab1] [.ask 4 [0x12d3bc5,0x12d3bc6,0x143bc56] []]]),
  ([0,5,9,10,18,20], .ask 0 [0x195678b4,0x275689a4,0x1a5678b3,0x406237489a,0x40612a37b8,0x7569ab3] [.ask 2 [0x1a5678b3,0x147c356,0x7569ab3,0x4060178c3b,0x8569ab2,0x1935c467] [],.miss 0xf3c6570,.miss 0xf375a10,.miss 0xf972b40]),
  ([1,5,9,10,18,20], .ask 0 [0x195678b4,0x146789b,0x40904678a2] [.ask 2 [0x1a5678b3,0x1935c467,0x67c9ab3,0x6086129a7b,0x6086127b4c,0x275689a4,0x1678c3b] [.miss 0xf54d210]])
]

private def roundCerts2 : List (List ℕ × Cert) := [
  ([0,5,5,9,9,10], .ask 3 [0x237849ab,0x4060149a2b,0x40601479ab,0x14789ab,0x60871b349a] [.miss 0xf543c10,.ask 1 [0x432bc56,0x142bc56,0x406019a2bc,0x404285c6ab,0x78a96412bc,0x14789ab] [.ask 1 [0x43d2bc5,0x43d2bc6,0x142bc56] []]]),
  ([1,1,4,5,8,9], .ask 2 [0x146793a,0x6076123894,0x34b56789,0x12384567,0x607612389a,0x78a7641289,0x6567ab412,0x78ba641289] [.miss 0xf0ca582,.ask 2 [0x1463c58,0x1493c58,0x167238c,0x146793a] [],.miss 0xf54c210,.ask 2 [0x1473c58,0x1758a3c,0x1493c58,0x146793a,0x12384567] []])
]

private def roundCerts3 : List (List ℕ × Cert) := [
  ([0,0,1,1,1,1], .ask 2 [0x4569ab123,0x14b3567,0x7898761234,0x1b25367,0x7cba986123,0x7ca9876123,0x607601ab23,0x4567ab123] [.ask 2 [0x4569ab123,0x14b3567,0x105670123c,0x7898761234,0x1b25367,0x7ca9876123,0x607601ab23] [.ask 1 [0x1489ab2,0x20560123cd,0x1b5cd67,0x10567012cd,0x7076301bcd,0x85c6723,0x403085cd67] []],.ask 2 [0x14b3c57,0x45679a123,0x6076014ab3,0x143c657,0x1b25367,0x6076019a23,0x7ca9876123,0x40701b23c6,0x7cb9876123,0x7cba986123,0x7cba987123,0x60b7123c6a] [.ask 7 [0x20570123cd,0x4070149ab2,0x20570143cd,0x4072c4689a,0x60a712d49b,0x6567cd301,0x40701b23c6,0x60760149a2,0x1825367,0x6076014892,0x7da9876341,0x7db9876341,0x6076014ab2,0x7dba876341] [.ask 7 [0x1057e012cd,0x1057e0143c,0x40701489a2,0x123c657,0x123c65e,0x456789234] []]]]),
  ([0,1,5,5,9,9], .ask 2 [0x34b56789,0x4060147893,0x40601789b3,0x12384567,0x6567ab412,0x78ba741289] [.ask 2 [0x147893c,0x12389c47,0x256789c34,0x78a7641289,0x40601789a3] [],.ask 2 [0x1483c56,0x147893c,0x12384567,0x406014893c] [],.ask 2 [0x1483c56,0x406014893c,0x3b56789c,0x12384567,0x34c75689] []]),
  ([1,1,4,5,9,20], .ask 2 [0x146793b,0x607612389b,0x167238b,0x40612389ba] [.ask 4 [0x17238bc,0x1a35c8b,0x67c238b,0x4071239bc6,0x79238bc,0x7198734bc1,0x60761239ba,0x12384567,0x408014693b,0x7198634ab1] [.ask 4 [0x1238bcd,0x1725d3c,0x1473c58,0x75db23c] [],.miss 0xf5d4321,.ask 4 [0x12d38bc,0x75d823c,0x1473c58,0x12d3bc5] [],.ask 4 [0x12d3bc5,0x17238bc,0x1473c58,0x75db23c] []]])
]

private def roundCerts4 : List (List ℕ × Cert) := [
  ([1,4,5,9,9,20], .ask 2 [0x12378b9a,0x60961278b4,0x78a9641278,0x40612378ba,0x14689ab,0x60a91278b4] [.miss 0xf54c210,.ask 3 [0x1469a27,0x12b4569a,0x4689a27,0x40701489ab,0x71876349a1,0x406127c49a,0x1237849a,0x469ab27,0x406128c49a,0x61874bc9a1] [.ask 3 [0x1469a2d,0x12349ad6,0x149a27d,0x71876349a1,0x6176349ab1,0x406128c49a] [.ask 4 [0x1935c7b,0x16237bc,0x40412e85da,0x18d37bc,0x7187634bc1,0x13a5c67b1,0x70a9412e6d,0x1469a27,0x70a9412e8d] [.miss 0xf195b43]],.ask 3 [0x1469a2d,0x2b45d69a,0x4689a2d,0x1469a27,0x1237849a,0x71876349a1,0x406127c49a] [.miss 0xf543e10],.miss 0xf543d10,.ask 3 [0x4689ad2,0x23849ad6,0x469ad72,0x71876349a1,0x12b4569a,0x406127c49a] [.ask 4 [0x1935c7b,0x16237bc,0x40412d85ea,0x18e37bc,0x7187634bc1,0x13a5c67b1,0x70a9412d6e,0x1469a27,0x70a9412d8e] [.miss 0xf195b43]]]])
]

private def roundCerts5 : List (List ℕ × Cert) := [
  ([0,5,5,5,9,20], .ask 3 [0x4b56789a,0x406123894a,0x34a56789,0x14b5689a1,0x79987634a1,0x556789341,0x7187634ab1,0x40601479ab,0x7198734ab1,0x78987634ab] [.ask 3 [0x12b45c6a,0x14789ac,0x14b5c69a1,0x1234ac56,0x7198634ac1,0x40601479ac,0x40623894ac,0x619834ac71] [.miss 0xf6a3210,.miss 0xf1a5b43,.miss 0xf1a5b43],.miss 0xfc95b40,.ask 12 [0x3a56789b,0x147893b,0x134b57891,0x40601789a3,0x40612378ba,0x14935c6,0x556789341,0x67a97c8641] [.ask 1 [0x24dac5612,0x23cbd5601,0x134c85691,0x13a5d6781,0x14b5c69a1,0x4163c78bd1,0x12b5c6d,0x718764d9a1,0x40601489ac,0x20560123cd,0x1a25d6c] []],.miss 0xfca5b40,.ask 12 [0x3a56789b,0x147893b,0x34b56789,0x556789341,0x1237894a,0x1234ac56] [],.miss 0xf6a3210,.miss 0xf6a3210,.miss 0xf543c10,.miss 0xf1a5b43,.miss 0xf543c10,.miss 0xf1a5b43]),
  ([1,4,5,5,9,20], .ask 3 [0x4b56789a,0x407014689a,0x40701469ab,0x406123794a,0x34a56789,0x14b5679a1,0x79987634a1,0x14b5789a1,0x7187634ab1,0x7198634ab1,0x7198734ab1,0x78987634ab] [.ask 12 [0x3a56789b,0x146893b,0x40623789ba,0x407014683b,0x134b56891,0x406123789b,0x719763c8b1,0x1657bc3,0x134b56781,0x40701689a3,0x40612378ba,0x13a5678b1] [.miss 0xf78cb40,.miss 0xf78cb40,.miss 0xf5d4321,.miss 0xf78cb40],.miss 0xfc65b40,.ask 12 [0x3a56789b,0x146893b,0x40623789ba,0x134b56891,0x70a6412789,0x14635c7,0x40701689a3,0x4fa8c97641] [],.ask 12 [0x3a56789b,0x146893b,0x406123789b,0x123789ba,0x1234ac56] [],.miss 0xfca5b40,.ask 12 [0x3a56789b,0x146893b,0x134b56891,0x1237894a,0x40701689a3,0x146a2c7] [],.ask 12 [0x3a56789b,0x146893b,0x134a56781,0x1469ac7,0x556789341] [.miss 0xf26cd40],.ask 4 [0x3a56789b,0x123789ba,0x70a6412789,0x13a5679b1,0x407014693b,0x1237894a,0x79987634b1,0x40612379ba,0x13a5689b1,0x7187634ab1,0x7198634ab1,0x7198734ab1,0x78987634ab] [.ask 13 [0x104da127c6,0x1237894a,0x134a57891,0x128cd64a,0x40701468ab,0x719764d8a1,0x24da56c12,0x406123894a,0x14b5789a1] [.miss 0xf26ed40,.miss 0xf543e10,.miss 0xf543e10],.miss 0xfd75a32,.ask 3 [0x1275cad4,0x129cd64a,0x24da56c12,0x123745d6,0x1462d5c,0x556789341,0x406123894a,0x61764d89a1] [],.miss 0xfdb5a32,.miss 0xf6b4d72,.ask 13 [0x4b56789a,0x34ac6789,0x14689ab,0x407014689a,0x143bd57] [],.ask 13 [0x4b56789a,0x34ac6789,0x1237894a,0x1279d46a,0x556789341] [.miss 0xf79e340],.ask 3 [0x4b56789a,0x14689ab,0x407014689a,0x14b5679a1,0x406123794a,0x1237894a,0x79987634a1,0x40701469ab,0x14b5789a1,0x7187634ab1,0x7198634ab1,0x7198734ab1,0x78987634ab] [.miss 0xf7a3e80,.miss 0xfe65b40,.miss 0xf7a3e80,.ask 1 [0xa35d2ce,0x1a35dce,0x13a5789b1,0x13ac67891,0x1237894a] [],.miss 0xfea5b40,.miss 0xf7a3e60,.ask 1 [0xa35d2ce,0x1a35dce,0x13a5678b1,0x13ac67891,0x1237894a] [],.ask 1 [0xa35d2ce,0x1a35dce,0x13c6789b1,0x134a56781] [],.miss 0xf543e10,.miss 0xf543e10,.miss 0xf1a5b43,.miss 0xf543e10,.miss 0xf743e10,.miss 0xf543e10,.miss 0xf1a5b43],.miss 0xf5d4321,.miss 0xf5d4321,.miss 0xf6d4321,.miss 0xf5d4321,.miss 0xf1a5b43,.miss 0xf5d4321,.miss 0xf1a5b43],.miss 0xf543c10,.miss 0xf543c10,.miss 0xf1a5b43,.miss 0xf543c10,.miss 0xf1a5b43,.miss 0xf543c10,.miss 0xf1a5b43])
]

private def roundCerts6 : List (List ℕ × Cert) := [
  ([0,0,5,5,5,5], .ask 3 [0x25689ab34,0x123b4567,0x55679b341,0x6076014ab3,0x5579ab341,0x7da9876341,0x4060149ab3,0x7dba986341,0x7eba987634] [.ask 3 [0x4825c67,0x105670432c,0x6076239ab4,0x12389ab4,0x7da9876341,0x6076014ab3,0x7eba987634,0x1485c67,0x617634cab1] [.ask 1 [0x432cd75,0x123cd75,0x5569ab341,0x1489ab3,0x617634c9a1,0x7da9876341,0x7db9876341,0x617634cab1,0x13d6789a1,0x134d67891] []],.ask 12 [0x1489ab3,0x1483567,0x55689a341,0x143c657,0x40701489b3,0x70ba73c689,0x556789341,0x13c657ab1] [],.ask 12 [0x1489ab3,0x1483567,0x256789a34,0x143c657,0x41b3c689a1] [.miss 0xf5d4321],.ask 4 [0x25679ab34,0x123c657,0x6076049ab3,0x14b3567,0x5567ab341,0x7da9876341,0x6076014ab3,0x7dba986341,0x7dba987341,0x7eba987634,0x143c657,0x13c689ab1] [.miss 0xf643210,.ask 4 [0x12d3c65,0xb25367d,0x12d37c5,0x25789ab34,0x43d2756,0x5589ab341,0x7da9876341,0x7db9876341] [.miss 0xf643210,.miss 0xf643210],.miss 0xf643210,.miss 0xf643210],.ask 4 [0x25679ab34,0x25789ab34,0x1abc367,0x60761239ab,0x5567ab341,0x1483567,0x55789a341,0x60760149a3,0x7da9876341,0x7db9876341,0x7dba986341,0x7eba987634,0x13c6789a1] [.miss 0xf1c8d43,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.ask 4 [0x43d2c75,0x12d3c75,0x25689ab34,0x5589ab341,0x1483567,0x7da9876341,0x7db9876341,0x13c6789a1] [.miss 0xf643210,.miss 0xf643210],.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.miss 0xf543c10,.ask 3 [0x4825c67,0x105670432c,0x6076239ab4,0x12389ab4,0x7da9876341,0x6076014ab3,0x7eba987634] [.ask 3 [0x432cd75,0x4b25c7d,0x1056d0142c,0x60760149a3,0x7eba987634] [.miss 0xf643210],.miss 0xf543d10,.ask 3 [0x432cd75,0x4b25c7d,0x142cd65,0x12389ab4,0x7dba876341] [.ask 3 [0x432cd75,0x4b25c7d,0x492cd6e,0x6076123894,0x7eba987634] []]],.ask 3 [0x4b2567c,0x142c657,0x25689ab34,0x70763019ab,0x55679a341,0x14b3567,0x707630189a,0x40712389a4,0x7da9876341,0x7db9876341,0x7dba986341,0x7dba987341,0x7eba987634] [.ask 3 [0x4a25c7d,0x142c65d,0x432cd75,0x1057d0142c,0x142c657] [],.ask 3 [0x4b256cd,0x142c65d,0x432cd75,0x1057d0142c,0x14bc57d] [],.ask 3 [0x4a25c7d,0x142cd65,0x432cd65,0x4a2567d,0x4b25d6c,0x12389ab4,0x7dba876341] [.ask 3 [0x4a25c7d,0x482cd6e,0x142cd65,0x142cd75,0x4b25d6c,0x12389ab4,0x7dba876341] []],.ask 3 [0x4825cd7,0x20570432cd,0x25789ab34,0x256789a34,0x142c657,0x1483567,0x556789341] [],.ask 3 [0x4925c7d,0x142cd75,0x4a2c6d7,0x1d36459a,0x4a25c7d,0x4b2567c,0x6076123894,0x7da9876341,0x7dba976341,0x7dba987341] [.ask 3 [0x4925c7d,0x492ce6d,0x142cd75,0x4825c7e,0x1d38459a,0x4a25c7d,0x7da9876341] [],.ask 3 [0x4925c7d,0x4b2d6ce,0x142cd75,0x4825c7e,0x1d38459a,0x4b2567c,0x7db9876341] []],.ask 3 [0x4a25c7d,0x4b256cd,0x142cd75,0x432cd75,0x25689ab34,0x4b2567c,0x7dba876341] [.ask 3 [0x4a25c7d,0x4b2e6cd,0x142cd75,0x432cd75,0x4925c7e,0x6076123894,0x4b2567c] []]],.ask 4 [0x256789b34,0x14b3567,0x607612389b,0x55679b341,0x5579ab341,0x1abc367,0x60ba1c3678,0x6076014893,0x60ba1c3789,0x7da9876341,0x6076014ab3,0x7dba876341,0x7dba986341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.ask 3 [0x43d2c75,0x12389ab4,0x707630189b,0x70763019ab,0x556789341,0x7da9876341,0x7dba876341,0x7eba987634] [.ask 4 [0x43d2c75,0x12d3e75,0x25689ab34,0x1483567,0x5589ab341,0x7da9876341,0x7dba876341,0x7dba976341] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 4 [0x43d2c75,0x12d3e75,0x25689ab34,0xb25d3ce,0xb25d6ce,0x1483567] [],.ask 4 [0x43d2c75,0x1489ab3,0x607612389b,0x256789a34,0x60761239ab,0x7da9876341,0x7dba876341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 4 [0x43d2c75,0xb25d3ce,0xb25d6ce,0x1489ab3,0x1483567] [],.ask 4 [0xa25d3ce,0xa25d367,0x4ab3e67,0xa25d6ce,0x1489ab3] []],.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210]])
]

private def sc0 : Cert :=
  .ask 3 [0x14725c6,0x14285c6,0x25679ab34,0x5568ab341,0x1473568,0x70863017ab,0x7da9876341,0x55678b341,0x5569ab341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634] [.ask 3 [0x14725cd,0x4b25c6d,0x432cd65,0x1472cd6,0x14285cd,0x7db9876341] [.ask 3 [0x14725cd,0x4b25c6d,0x492cd6e,0x14285cd,0x142e65d,0x1473568,0x7db9876341] []],.ask 3 [0x4925cd6,0x20560432cd,0x25679ab34,0x256789a34,0x14725c6,0x1473568,0x55679a341] [],.ask 3 [0x1472d5c,0x432cd65,0x1472dc6,0x142d85c,0x7da9876341,0x5569ab341] [.ask 3 [0x1472d5c,0x4a25c6e,0x142d85c,0x1472d86,0x432cd65,0x4b25c6e,0x7dba876341] []],.ask 3 [0x1472d5c,0x4b25c6d,0x432cd65,0x1472dc6,0x55689a341,0x7db9876341,0x7dba976341] [.ask 3 [0x1472d5c,0x4b25c6d,0x47ce82d,0x432cd65,0x14725c6,0x4a25c6e,0x7dba876341] [],.ask 3 [0x1472d5c,0x4b25c6d,0x492cd6e,0x14725c6,0x432cd65,0x4a25c6e,0x7dba976341] []],.ask 3 [0x4b25c6d,0x142d85c,0x432cd65,0x142d86c,0x708630179a,0x7db9876341,0x7dba986341] [.ask 3 [0x1472e5c,0x4b25c6d,0x47cd82e,0x432cd65,0x14725c6,0x4a25c6e,0x7dba876341] [],.ask 3 [0x4b25c6d,0x142d85c,0x492cd6e,0x14725c6,0x4a25c6e,0x25679ab34,0x1473568,0x7dba986341,0x14285c6] []],.ask 3 [0x4a25c6d,0x14725c6,0x4b25c6d,0x432cd65,0x25679ab34,0x14285c6,0x556789341,0x7dba876341,0x7dba976341,0x7dba986341,0x7eba987634] [.ask 3 [0x14725ce,0x4a25c6d,0x492cd6e,0x14285ce,0x142d65e,0x1473568,0x7da9876341] [],.ask 3 [0x1472e5c,0x4a25c6d,0x142e85c,0x1472e86,0x432cd65,0x4b25c6d,0x7dba876341] [],.ask 3 [0x1472e5c,0x4a25c6d,0x492cd6e,0x14725c6,0x432cd65,0x4b25c6d,0x7dba976341] [],.ask 3 [0x4a25c6d,0x142e85c,0x492cd6e,0x14725c6,0x4b25c6d,0x25679ab34,0x1473568,0x7dba986341,0x14285c6] []]]

set_option maxHeartbeats 8000000 in
private theorem st0 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3976) 13 sc0 = true := by decide +kernel

private def sc1 : Cert :=
  .ask 3 [0x147256c,0x25678ab34,0x5568ab341,0x70863017ab,0x1234c657,0x60761238b4,0x7da9876341,0x55678b341,0x5569ab341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf543d10,.ask 3 [0x432cd65,0x1056c0142d,0x147256c,0x60761238a4,0x60761239a4,0x60761238b4,0x6076123ab4,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 3 [0x142d65c,0x142d85c,0x47352cd,0x14728c6,0x70863019ab,0x7da9876341] [.ask 4 [0x75e32cd,0x47352cd,0x1479ab3,0x25679ab34,0x607612389a] []],.ask 3 [0x47582cd,0x142d65c,0x47352cd,0x1472d6c,0x70863019ab,0x7da9876341,0x7db9876341] [.ask 4 [0x2285cde04,0x25678ab34,0x75e32cd,0x1473568,0x47352cd] [],.ask 4 [0x2285cde04,0x256789b34,0x75e32cd,0x47352cd,0x1473568] []],.ask 3 [0x475d82c,0x142d65c,0x142d85c,0x1473568,0x25679ab34,0x7da9876341,0x7db9876341,0x5569ab341] [.ask 3 [0x475d82c,0x142d65c,0x142d85c,0x1473568,0x25679ab34,0x7da9876341,0x7db9876341,0x5569ab341] [.ask 4 [0x432cdef,0x1479ab3,0x256789b34,0x19ae368] [],.ask 4 [0x432cdef,0x1479ab3,0x25679ab34,0x2285cef04] []],.ask 3 [0x4925cde,0x47de82c,0x142d65c,0x142d85c,0x1473568,0x4b256de,0x7dba876341] [.ask 4 [0x432cdef,0x1479ab3,0x25679ab34,0x2285cef04] []]],.ask 3 [0x142d65c,0x14728c6,0x55789b341,0x1473568,0x147256c,0x256789b34,0x70863079ab,0x7da9876341,0x5568ab341,0x7dba876341,0x7dba976341,0x7dba986341] [.ask 4 [0x75d32ce,0x47352ce,0x1479ab3,0x25679ab34,0x607612389a] [],.ask 4 [0x2285cde04,0x256789b34,0x75d32ce,0x1473568,0x47352ce] [],.ask 4 [0x2285cde04,0x256789b34,0x75d32ce,0x47352ce,0x1473568] [],.ask 3 [0x475e82c,0x142d65c,0x142e85c,0x1473568,0x25679ab34,0x7da9876341,0x7dba876341,0x5569ab341] [.ask 4 [0x432cdef,0x1479ab3,0x25679ab34,0x2285cdf04] [],.ask 4 [0x432cdef,0x1479ab3,0x256789a34,0x1abd368] []],.ask 3 [0x4925cde,0x47de82c,0x142d65c,0x142e85c,0x1473568,0x4b256de,0x7dba876341] [.ask 4 [0x432cdef,0x1479ab3,0x25679ab34,0x2285cdf04] []],.ask 4 [0x2285cde04,0x256789b34,0x40412deb5c,0x14b3568,0x4042b5c7de,0x55689a341,0x17bc368,0x556789341,0x7dba976341] [.ask 4 [0x43f2cde,0x1479ab3,0x428cde04f,0x1493568] [],.miss 0xf643210,.miss 0xf643210],.ask 4 [0x2285cde04,0x256789b34,0x4042b5c7de,0x1493568,0x40412deb5c,0x17bc368,0x4925cde,0x7dba976341] [.ask 4 [0x43f2cde,0x1479ab3,0x256789a34,0x1abd368] []]]]

set_option maxHeartbeats 8000000 in
private theorem st1 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3912) 13 sc1 = true := by decide +kernel

private def sc2 : Cert :=
  .ask 3 [0x142856c,0x25678ab34,0x70863017ab,0x143c658,0x5568ab341,0x60860147a3,0x55678b341,0x7da9876341,0x5569ab341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.ask 3 [0x1472d5c,0x475c82d,0x432cd65,0x1472c86,0x1056c0142d] [],.ask 3 [0x432cd65,0x1056c0142d,0x142856c,0x70863017ab,0x60860147a3,0x12394567,0x60761239a4,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 3 [0x1472d5c,0x142d65c,0x432cd85,0x1472c86,0x7da9876341,0x5569ab341] [.ask 3 [0x1472d5c,0x4a2cd8e,0x142d65c,0x4925cde,0x12394567,0x55689a341,0x7dba876341,0x4b2cd8e] []],.ask 3 [0x1472d5c,0x475c82d,0x142d65c,0x12384c67,0x7da9876341,0x7db9876341,0x5569ab341] [.ask 3 [0x1472d5c,0x475c82d,0x142d65c,0x12384c67,0x7da9876341,0x7db9876341,0x5569ab341] [.ask 4 [0x432cdef,0x1479ab3,0x256789b34,0x256cdef04] [],.ask 4 [0x432cdef,0x1479ab3,0x25789ab34,0x256cdef04] []],.ask 3 [0x1472d5c,0x475c82d,0x4b2c6de,0x142d65c,0x1473568,0x7db9876341,0x7dba876341] [.ask 4 [0x432cdef,0x1479ab3,0x25789ab34,0x256cdef04] []]],.ask 3 [0x475cd82,0x142d65c,0x432cd85,0x142d86c,0x70863019ab,0x7da9876341,0x7db9876341] [.ask 3 [0x475cd82,0x142d65c,0x492cd8e,0x142856c,0x432cd85,0x4a2cd8e,0x708630179a,0x7da9876341] [],.ask 3 [0x4925cde,0x47cde82,0x142d65c,0x432cd85,0x142856c,0x4b256de,0x7dba876341,0x4a2cd8e] []],.ask 3 [0x142d65c,0x1472c86,0x55789b341,0x1473568,0x142856c,0x256789b34,0x70863079ab,0x7da9876341,0x5568ab341,0x7dba876341,0x7dba976341,0x7dba986341] [.ask 3 [0x1472e5c,0x4a2ce8d,0x142d65c,0x4925cde,0x12394567,0x55689a341,0x7dba876341,0x4b2ce8d] [],.ask 3 [0x1472e5c,0x475c82e,0x142d65c,0x12384c67,0x7da9876341,0x7dba876341,0x5569ab341] [.ask 4 [0x432cdef,0x1479ab3,0x25789ab34,0x256cdef04] [],.ask 4 [0x432cdef,0x1479ab3,0x256789a34,0x256cdef04] []],.ask 3 [0x1472e5c,0x475c82e,0x4b2c6de,0x142d65c,0x1473568,0x7db9876341,0x7dba876341] [.ask 4 [0x432cdef,0x1479ab3,0x25789ab34,0x256cdef04] []],.ask 3 [0x475ce82,0x142d65c,0x4a2ce8d,0x142856c,0x432ce85,0x4b2ce8d,0x708630179a,0x7dba876341] [],.ask 3 [0x4925cde,0x47cde82,0x142d65c,0x432ce85,0x142856c,0x4b256de,0x7dba876341,0x4a2ce8d] [],.ask 3 [0x14bde5c,0x4b256de,0x4b2c8de,0x14b3568,0x55679a341,0x7db9876341,0x7dba876341,0x7dba986341] [.ask 4 [0x432cdef,0x1479ab3,0x25789ab34,0x256cdef04] [],.ask 4 [0x432cdef,0x1479ab3,0x25789ab34,0x256cdef04] [],.ask 4 [0x432cdef,0x1479ab3,0x25789ab34,0x256cdef04] []],.ask 3 [0x4925cde,0x4a2c6de,0x142d65c,0x4a2c8de,0x1493568,0x4b256de,0x7dba876341] [.ask 4 [0x432cdef,0x1479ab3,0x256789a34,0x256cdef04] []]]]

set_option maxHeartbeats 8000000 in
private theorem st2 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3784) 13 sc2 = true := by decide +kernel

private def sc3 : Cert :=
  .ask 3 [0x1472c56,0x475682c,0x25679ab34,0x6076123ab4,0x1473568,0x5568ab341,0x5579ab341,0x7da9876341,0x60761238b4,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634] [.ask 3 [0x1472c5d,0x475d82c,0x432cd65,0x1472d86,0x1056d0142c] [],.ask 3 [0x1472c5d,0x4b25c6d,0x432cd65,0x1472cd6,0x1056d0142c] [],.ask 4 [0x2285cd604,0x75d632c,0x256789b34,0x20560432cd,0x1473568,0x40612389ab,0x47352c6] [],.ask 3 [0x1472cd5,0x47582cd,0x142cd65,0x1473568,0x4b25c6d,0x256789a34,0x7db9876341] [.ask 4 [0x2285cde04,0x25678ab34,0x75e32cd,0x47352cd,0x1473568,0x607612389a] []],.ask 3 [0x475d82c,0x142cd65,0x432cd65,0x475682c,0x4b25c6d,0x25679ab34,0x7db9876341] [.ask 3 [0x475d82c,0x492cd6e,0x142cd65,0x4b25c6d,0x1e3b459a,0x475682c,0x7db9876341] []],.ask 3 [0x4a25c6d,0x142cd65,0x47d682c,0x4b25c6d,0x25679ab34,0x1d3645ab,0x7dba876341,0x7dba976341,0x7dba986341] [.ask 4 [0x2285cde04,0x256789b34,0x75d32ce,0x47352ce,0x1473568,0x607612389a] [],.ask 3 [0x4a25c6d,0x47de82c,0x142cd65,0x4925c6e,0x1d3945ab,0x475682c,0x7da9876341] []]]

set_option maxHeartbeats 8000000 in
private theorem st3 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3850) 13 sc3 = true := by decide +kernel

private def sc4 : Cert :=
  .ask 4 [0x25678ab34,0x25789ab34,0x14a3568,0x55678a341,0x60761238ab,0x5567ab341,0x60b61c379a,0x60762389ab,0x123a4567,0x60860147a3,0x55678b341,0x1c3a456b,0x1473568,0x55679a341,0x7da9876341,0x123b4567,0x14b3568,0x60860147b3,0x7db9876341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634,0x60b61c3784] [.miss 0xf78d432,.ask 4 [0x4285c604d,0x43d2856,0x2056043d2c,0x105680143d,0x1473568] [],.ask 1 [0x4ad25c6,0x75cd632,0x2056043d2c,0x4d825c6,0x55678a341,0x1725d36,0x71a9634d71,0x55678b341] [],.ask 1 [0x4d825c6,0x2056043d2c,0x75cd632,0x1725d36,0x20560142cd,0x556789341,0x55678a341,0x4ad25c6] [],.miss 0xfbc7d43,.ask 4 [0x75cd632,0xb25d36c,0x12385d6,0x2056043d2c,0x256789b34,0x1bc5d36,0x1473568] [],.miss 0xf79d432,.miss 0xf78d432,.ask 3 [0x142cd65,0x4d6582c,0x25678ab34,0x123856d,0x70863079ab,0x12384567,0x55679a341,0x7da9876341,0x7db9876341,0x7dba986341] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 3 [0x142cd65,0x43d2c65,0x25789ab34,0x55789a341,0x55789b341,0x256789a34,0x5578ab341,0x12384567,0x7da9876341,0x7db9876341,0x7dba876341,0x5569ab341,0x7dba976341,0x7dba986341,0x36d789b31] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.miss 0xfbc7d43,.miss 0xf5d4321,.miss 0xf5d4321,.ask 4 [0x4285c604d,0x43d2856,0x2056043d2c,0x256789a34,0x1cd3856] [],.ask 3 [0x4d825c6,0x4ad25c6,0x2056043d2c,0x256789a34,0x14a3568,0x25789ab34,0x55678a341,0x12384567,0x75cd632] [],.miss 0xf5d43c1,.miss 0xf7d4321,.miss 0xf7d4321,.miss 0xf7d4321,.ask 3 [0x4d6582c,0x43d2c65,0x708630179a,0x256789b34,0x708630179b,0x6086014ab3,0x5579ab341,0x12384567,0x7da9876341,0x7db9876341,0x7dba876341,0x7dba986341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.miss 0xfbd43c1,.ask 3 [0x43d2c65,0x25789ab34,0x70863017ab,0x12389ab4,0x70a931d78b,0x60761238a4,0x55789a341,0x70863019ab,0x5568ab341,0x7da9876341,0x7db9876341,0x7dba976341,0x7dba986341,0x7eba987634,0x4061c378a4,0x60a91d4783] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.miss 0xfbd43c1]

set_option maxHeartbeats 8000000 in
private theorem st4 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 1930) 13 sc4 = true := by decide +kernel

private def sc6 : Cert :=
  .ask 3 [0x1472c5d,0x142c65d,0x142c85d,0x4732c86,0x7da9876341,0x256789a34,0x7db9876341,0x5569ab341] [.ask 3 [0x1472c5d,0x142c65d,0x142c85d,0x4732c86,0x7da9876341,0x256789a34,0x7db9876341,0x5569ab341] [.ask 4 [0x432cdef,0x1479ab3,0x256789b34,0x19ae368] [],.ask 4 [0x432cdef,0x1479ab3,0x25679ab34,0x2285def04] []],.ask 3 [0x1472c5d,0x4b256de,0x47bde2c,0x123b4567,0x142c85d,0x7db9876341,0x7dba876341] [.ask 4 [0x432cdef,0x1479ab3,0x25679ab34,0x2285def04] []]]

set_option maxHeartbeats 8000000 in
private theorem st6 :
  verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3658) 13 1992) 14 sc6 = true := by decide +kernel

private def sc7 : Cert :=
  .ask 3 [0x47568c2,0x4732c86,0x708630179b,0x25689ab34,0x60761238b4,0x70863017ab,0x5569ab341,0x60871c36b4,0x5589ab341,0x6086014793,0x6076123894,0x7da9876341,0x7dba876341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634,0x60871c3694] [.ask 3 [0x1472c5e,0x4a25e6d,0x142c85e,0x1472c86,0x432ce65,0x4b25e6d,0x7dba876341] [],.ask 4 [0x75d32ce,0x47352ce,0x1479ab3,0x25679ab34,0x607612389a] [],.ask 3 [0x1472c5e,0x4a2ce8d,0x142c65e,0x4925cde,0x12394567,0x55689a341,0x7dba876341,0x4b2ce8d] [],.ask 3 [0x1472c5e,0x142c65e,0x142c85e,0x4732c86,0x7da9876341,0x256789a34,0x7dba876341,0x5569ab341] [.ask 4 [0x432cdef,0x1479ab3,0x25679ab34,0x2285def04] [],.ask 4 [0x432cdef,0x1479ab3,0x256789a34,0x1abd368] []],.ask 3 [0x1472c5e,0x4b256de,0x47bde2c,0x123b4567,0x142c85e,0x7db9876341,0x7dba876341] [.ask 4 [0x432cdef,0x1479ab3,0x25679ab34,0x2285def04] []],.ask 3 [0x4a25e6d,0x142ce65,0x47d68c2,0x206c047e82,0x1d3645ab,0x4b25e6d,0x708630179a,0x7dba876341] [],.ask 1 [0x432ce65,0x4925cde,0x47bde2c,0x4b2c8de,0x4042b5c7de,0x142ce65,0x556789341,0x2285e6c04,0x7db9876341,0x7dba876341,0x4a25e6d] [],.ask 4 [0x75d32ce,0x47352ce,0x1479ab3,0x1d3645ab,0x607612389a] [],.ask 4 [0x75d32ce,0x47352ce,0x1479ab3,0x1493568,0x25689ab34] [],.ask 3 [0x4a5ce8d,0x142ce85,0x47d68c2,0x2028047e6c,0x1d3845ab,0x4b2ce8d,0x708630179a,0x7dba876341] [],.ask 1 [0x432ce85,0x4925cde,0x4b2c6de,0x47bde2c,0x4042b5c7de,0x142ce85,0x556789341,0x22856ce04,0x7db9876341,0x7dba876341,0x4a2ce8d] [],.ask 3 [0x47bde2c,0x4b256de,0x4b2c8de,0x4732c86,0x60761239a4,0x7db9876341,0x7dba876341,0x7eba987634] [.ask 4 [0x432cdef,0x1479ab3,0x25679ab34,0x2285def04] [],.ask 4 [0x432cdef,0x1479ab3,0x25679ab34,0x2285def04] [],.miss 0xf643210],.ask 3 [0x4925cde,0x4a2c6de,0x47ade2c,0x4a2c8de,0x4732c86,0x4b256de,0x7dba876341] [.ask 4 [0x432cdef,0x1479ab3,0x256789a34,0x1abd368] []]]

set_option maxHeartbeats 8000000 in
private theorem st7 :
  verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3658) 13 970) 14 sc7 = true := by decide +kernel

private def sc5 : Cert :=
  .ask 3 [0x47568c2,0x25679ab34,0x4732c86,0x6076123ab4,0x5568ab341,0x70863079ab,0x60871c36b4,0x12394567,0x7da9876341,0x60860147b3,0x60761238b4,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634] [.ask 3 [0x1472c5d,0x432cd65,0x1472cd6,0x142c85d,0x7da9876341,0x5569ab341] [.ask 3 [0x1472c5d,0x4a25d6e,0x142c85d,0x1472c86,0x432cd65,0x4b25d6e,0x7dba876341] []], .ask 3 [0x142c65d,0x142c85d,0x47352cd,0x1472c86,0x70863019ab,0x7da9876341] [.ask 4 [0x75e32cd,0x47352cd,0x1479ab3,0x25679ab34,0x607612389a] []], .ask 3 [0x1472c5d,0x142c65d,0x432cd85,0x1472c86,0x7da9876341,0x5569ab341] [.ask 3 [0x1472c5d,0x4a2cd8e,0x142c65d,0x4925cde,0x12394567,0x55689a341,0x7dba876341,0x4b2cd8e] []], sc6, .ask 3 [0x142cd65,0x432cd65,0x206c047d82,0x47568c2,0x25679ab34,0x7da9876341,0x7db9876341,0x5569ab341] [.ask 3 [0x4925d6e,0x142cd65,0x206c047d82,0x47e68c2,0x432cd65,0x4a25d6e,0x708630179a,0x7da9876341] [],.ask 1 [0x432cd65,0x4925cde,0x47bde2c,0x4b2c8de,0x4042b5c7de,0x142cd65,0x556789341,0x2285d6c04,0x7db9876341,0x7dba876341,0x4a25d6e] []], .ask 3 [0x1472cd5,0x47352cd,0x428d6c047,0x47568c2,0x7da9876341,0x256789a34,0x7db9876341,0x5569ab341] [.ask 4 [0x75e32cd,0x47352cd,0x1479ab3,0x1e36459a,0x607612389a] [],.ask 4 [0x75e32cd,0x47352cd,0x1479ab3,0x1493568,0x25689ab34] []], .ask 3 [0x142cd85,0x432cd85,0x2028047d6c,0x47568c2,0x25679ab34,0x7da9876341,0x7db9876341,0x5569ab341] [.ask 3 [0x495cd8e,0x142cd85,0x2028047d6c,0x47e68c2,0x432cd85,0x4a2cd8e,0x708630179a,0x7da9876341] [],.ask 1 [0x432cd85,0x4925cde,0x4b2c6de,0x47bde2c,0x4042b5c7de,0x142cd85,0x556789341,0x22856cd04,0x7db9876341,0x7dba876341,0x4a2cd8e] []], sc7]

set_option maxHeartbeats 16000000 in
private theorem st5 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3658) 13 sc5 = true := by
  refine verify_ask_split (surv := [3976,3912,3784,1992,1930,1866,1738,970]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3658) 13 3976) 14 (.ask 3 [0x1472c5d,0x432cd65,0x1472cd6,0x142c85d,0x7da9876341,0x5569ab341] [.ask 3 [0x1472c5d,0x4a25d6e,0x142c85d,0x1472c86,0x432cd65,0x4b25d6e,0x7dba876341] []]) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3658) 13 3912) 14 (.ask 3 [0x142c65d,0x142c85d,0x47352cd,0x1472c86,0x70863019ab,0x7da9876341] [.ask 4 [0x75e32cd,0x47352cd,0x1479ab3,0x25679ab34,0x607612389a] []]) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3658) 13 3784) 14 (.ask 3 [0x1472c5d,0x142c65d,0x432cd85,0x1472c86,0x7da9876341,0x5569ab341] [.ask 3 [0x1472c5d,0x4a2cd8e,0x142c65d,0x4925cde,0x12394567,0x55689a341,0x7dba876341,0x4b2cd8e] []]) = true), st6, (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3658) 13 1930) 14 (.ask 3 [0x142cd65,0x432cd65,0x206c047d82,0x47568c2,0x25679ab34,0x7da9876341,0x7db9876341,0x5569ab341] [.ask 3 [0x4925d6e,0x142cd65,0x206c047d82,0x47e68c2,0x432cd65,0x4a25d6e,0x708630179a,0x7da9876341] [],.ask 1 [0x432cd65,0x4925cde,0x47bde2c,0x4b2c8de,0x4042b5c7de,0x142cd65,0x556789341,0x2285d6c04,0x7db9876341,0x7dba876341,0x4a25d6e] []]) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3658) 13 1866) 14 (.ask 3 [0x1472cd5,0x47352cd,0x428d6c047,0x47568c2,0x7da9876341,0x256789a34,0x7db9876341,0x5569ab341] [.ask 4 [0x75e32cd,0x47352cd,0x1479ab3,0x1e36459a,0x607612389a] [],.ask 4 [0x75e32cd,0x47352cd,0x1479ab3,0x1493568,0x25689ab34] []]) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3658) 13 1738) 14 (.ask 3 [0x142cd85,0x432cd85,0x2028047d6c,0x47568c2,0x25679ab34,0x7da9876341,0x7db9876341,0x5569ab341] [.ask 3 [0x495cd8e,0x142cd85,0x2028047d6c,0x47e68c2,0x432cd85,0x4a2cd8e,0x708630179a,0x7da9876341] [],.ask 1 [0x432cd85,0x4925cde,0x4b2c6de,0x47bde2c,0x4042b5c7de,0x142cd85,0x556789341,0x22856cd04,0x7db9876341,0x7dba876341,0x4a2cd8e] []]) = true), st7⟩

private def sc8 : Cert :=
  .ask 4 [0x25678ab34,0x256789a34,0x60761238ab,0x40412c8b67,0x5567ab341,0x4081c3679a,0x14a3568,0x55678a341,0x607612389a,0x60b81c367a,0x55679a341,0x60860147b3,0x55678b341,0x6076239ab4,0x7da9876341,0x7db9876341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634] [.ask 1 [0x43d2c65,0x43d2c85,0x142cd86,0x618634d7a1,0x5569ab341,0x7da9876341,0x7db9876341,0x7dba986341,0x156789ab1,0x618634d9a1,0x618634d7b1,0x618634dab1,0x238b4c67] [],.miss 0xf843c10,.miss 0xf843c10,.miss 0xf843c10,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf843c10,.ask 3 [0x43d2c65,0x43d2c85,0x25679ab34,0x70863017ab,0x12394567,0x708630179a,0x7da9876341,0x7db9876341,0x5569ab341,0x7dba986341,0x7eba987634] [.ask 4 [0x428e6c04d,0x75d6e32,0x43dc658,0x75cd32e,0x1479ab3,0x607612389a] [],.ask 4 [0x428e6c04d,0x12d3e65,0x19ae368,0x43d2856,0x5579ab341,0x25679ab34,0x7da9876341,0x7db9876341,0x7dba876341,0x7dba986341] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 4 [0x428e6c04d,0x12d3e65,0x19be368,0xb25d6ce,0xb25d3ce,0x256789a34,0x1473568] [],.ask 4 [0x428e6c04d,0x75d6e32,0x43dc658,0x75cd32e,0x1479ab3,0x607612389a] [],.ask 4 [0x42856c04d,0x43d2856,0x75d6e32,0x75cd32e,0x1479ab3,0x607612389a] [],.ask 4 [0x428e6c04d,0x43d2c86,0x1479ab3,0x60761239ab,0x60860179ab,0x60b81c379a,0x7da9876341,0x60860147b3,0x7db9876341,0x5567ab341,0x7dba986341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 4 [0x428e6c04d,0xb25d3ce,0x43d2856,0xb5d8e3c,0x256789a34,0x1473568] []],.miss 0xf843c10,.miss 0xf843c10,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210]

set_option maxHeartbeats 8000000 in
private theorem st8 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 1738) 13 sc8 = true := by decide +kernel

private def sc9 : Cert :=
  .ask 4 [0x256789b34,0x1abc368,0x5568ab341,0x60ba3c6789,0x607612389b,0x40412cab67,0x55679b341,0x60761239ab,0x60ba1c3678,0x1473568,0x6086014793,0x5578ab341,0x7da9876341,0x60860147b3,0x7dba876341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634,0x60ba1c3694] [.miss 0xfbc7d43,.miss 0xfbc7d43,.ask 3 [0x142cd65,0x43d2c65,0x25679ab34,0x55789b341,0x5578ab341,0x23ab4c67,0x7da9876341,0x7dba876341,0x5569ab341,0x7dba976341,0x7dba986341] [.miss 0xf843e10,.ask 4 [0x75d6e32,0x43d2e65,0x75cd32e,0x25678ab34,0x1473568,0x607612389a] [],.ask 4 [0x75d6e32,0xb25d3ce,0x43d2e65,0x75cd32e,0x256789a34,0x1473568] [],.miss 0xf843e10,.miss 0xf843e10,.ask 4 [0xb25d3ce,0x43d2c65,0xb25d6ce,0x1479ab3,0x1473568] [],.ask 4 [0xa25d3ce,0x25678ab34,0xa25d6ce,0x43d2e65,0x1473568] []],.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf5d4321,.ask 4 [0x43d2c65,0x12d3856,0x25789ab34,0x55789b341,0x256789a34,0x60860147b3,0x60761238ab,0x5579ab341,0x1473568,0x6086014793,0x7da9876341,0x60761239b4,0x7dba876341,0x7dba976341,0x7dba986341,0x7eba987634,0x75d6823] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 3 [0x43d2c65,0x25789ab34,0x1c3745ab,0x708630179b,0x4397d8ab63,0x70863019ab,0x6076123894,0x556789341,0x60ba1c3784,0x7da9876341,0x60761238b4,0x55689b341,0x7dba876341,0x7dba976341,0x7dba986341,0x7eba987634] [.ask 4 [0x12d3e65,0x75cd32e,0x256789b34,0x75d6e32,0x43d2c65,0x1473568,0x607612389a] [],.miss 0xf87e340,.miss 0xf9e7d43,.ask 4 [0x12d3e65,0xb25d3ce,0x256789b34,0xb25d6ce,0x43d2c65,0x1473568] [],.miss 0xf843e10,.miss 0xf9e34d1,.ask 4 [0x75d6e32,0xb25d3ce,0x43d2e65,0x75cd32e,0x256789a34,0x1473568] [],.miss 0xf843e10,.miss 0xf843e10,.miss 0xf9e34d1,.ask 4 [0xa25d3ce,0x25678ab34,0xa25d6ce,0x43d2e65,0x1473568] []],.miss 0xfbd43c1,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210]

set_option maxHeartbeats 8000000 in
private theorem st9 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 970) 13 sc9 = true := by decide +kernel

private def r7Cert0 : Cert :=
  .ask 3 [0x25678ab34,0x25679ab34,0x55678b341,0x6076123ab4,0x12384567,0x5568ab341,0x70863079ab,0x7da9876341,0x123b4567,0x14b3568,0x60860147b3,0x60761238b4,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634] [.ask 12 [0x1479ab3,0x1493568,0x25689ab34,0x12389ab4,0x556789341,0x172536c] [.miss 0xf5d4321], .ask 12 [0x1479ab3,0x1473568,0x556789341,0x12394567,0x55679a341,0x14725c6] [.miss 0xf27cd40], .ask 12 [0x1479ab3,0x1473568,0x55789a341,0x143c856,0x40601479b3,0x70ba63c789,0x556789341,0x13c756ab1] [], .ask 12 [0x1479ab3,0x1473568,0x256789a34,0x143c856,0x41b3c789a1] [.miss 0xf27cd40], sc0, .ask 12 [0x1493568,0x1479ab3,0x25679ab34,0x12394567,0x61873c69a1,0x556789341,0x7b238c6,0x70b873c69a] [], .ask 12 [0x1479ab3,0x1493568,0x25679ab34,0x4080479ab3,0x143c658] [.miss 0xf5d4321], sc1, sc2, .ask 4 [0x25678ab34,0x1abc368,0x55678a341,0x60761238ab,0x40412abc67,0x5567ab341,0x1473568,0x60860147a3,0x55679a341,0x607612389a,0x55678b341,0x40601479a3,0x7da9876341,0x60860147b3,0x7db9876341,0x5569ab341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634,0x13c6789a1,0x17bc368] [.miss 0xf78d432,.miss 0xf1c7d43,.miss 0xf1c7d43,.miss 0xf1c7d43,.miss 0xf1c7d43,.miss 0xf1c7d43,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf5d4321,.ask 4 [0x12d3c65,0x43d2c65,0x25789ab34,0x75d6823,0x5579ab341,0x5589ab341,0x40601479a3,0x7da9876341,0x7db9876341,0x7dba976341,0x7dba986341,0x13c6789a1] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 4 [0x12d3c65,0x43d2c65,0x25789ab34,0x55789a341,0x55789b341,0x256789a34,0x5578ab341,0x1473568,0x7da9876341,0x7db9876341,0x7dba876341,0x5569ab341,0x7dba976341,0x7dba986341,0x13c6789a1] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.miss 0xfbc7d43,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210], .miss 0xf543c10, sc3, .miss 0xf543c10, sc4, sc5, .ask 4 [0x25678ab34,0x25689ab34,0x17bc368,0x55678a341,0x60761238ab,0x60860147a3,0x5567ab341,0x60b71c369a,0x123a4567,0x60762389ab,0x55678b341,0x60b71c3689,0x1473568,0x40601479a3,0x55679a341,0x7da9876341,0x60860147b3,0x7db9876341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634] [.ask 1 [0x43d2c65,0x473d52c,0x1472cd6,0x617634d8a1,0x5569ab341,0x7da9876341,0x7db9876341,0x7dba976341,0x156789ab1,0x617634d9a1,0x617634d8b1,0x617634dab1,0x147bc68] [],.miss 0xfbc8d43,.miss 0xfbc8d43,.ask 4 [0x75d6c32,0x43d2c65,0x12385d6,0x25689ab34,0x60762389ab,0x60761239ab,0x1493568,0x7da9876341,0x7db9876341,0x7dba976341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf5d4321,.ask 4 [0x75d6c32,0x43d2c65,0x12d3856,0x25689ab34,0x60762389ab,0x60761239ab,0x1493568,0x7da9876341,0x7db9876341,0x7dba976341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 4 [0x75d6c32,0x43d2c65,0x607612389a,0x256789a34,0x607612389b,0x6076123ab4,0x5589ab341,0x1473568,0x7da9876341,0x7db9876341,0x7dba876341,0x7dba976341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.miss 0xfbd43c1,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210], sc8, sc9]

set_option maxHeartbeats 16000000 in
private theorem r7_0_ok :
  verify false (liveSeeds 7) 10 (seedRowsMissed [0,1,4,5,5,5]) 12 r7Cert0 = true := by
  refine verify_ask_split (surv := [3848,3720,904,1928,3976,1608,3656,3912,3784,1992,10,3850,3722,1930,3658,1866,1738,970]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3848) 13 (.ask 12 [0x1479ab3,0x1493568,0x25689ab34,0x12389ab4,0x556789341,0x172536c] [.miss 0xf5d4321]) = true), (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3720) 13 (.ask 12 [0x1479ab3,0x1473568,0x556789341,0x12394567,0x55679a341,0x14725c6] [.miss 0xf27cd40]) = true), (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 904) 13 (.ask 12 [0x1479ab3,0x1473568,0x55789a341,0x143c856,0x40601479b3,0x70ba63c789,0x556789341,0x13c756ab1] []) = true), (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 1928) 13 (.ask 12 [0x1479ab3,0x1473568,0x256789a34,0x143c856,0x41b3c789a1] [.miss 0xf27cd40]) = true), st0, (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 1608) 13 (.ask 12 [0x1493568,0x1479ab3,0x25679ab34,0x12394567,0x61873c69a1,0x556789341,0x7b238c6,0x70b873c69a] []) = true), (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3656) 13 (.ask 12 [0x1479ab3,0x1493568,0x25679ab34,0x4080479ab3,0x143c658] [.miss 0xf5d4321]) = true), st1, st2, (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 1992) 13 (.ask 4 [0x25678ab34,0x1abc368,0x55678a341,0x60761238ab,0x40412abc67,0x5567ab341,0x1473568,0x60860147a3,0x55679a341,0x607612389a,0x55678b341,0x40601479a3,0x7da9876341,0x60860147b3,0x7db9876341,0x5569ab341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634,0x13c6789a1,0x17bc368] [.miss 0xf78d432,.miss 0xf1c7d43,.miss 0xf1c7d43,.miss 0xf1c7d43,.miss 0xf1c7d43,.miss 0xf1c7d43,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf5d4321,.ask 4 [0x12d3c65,0x43d2c65,0x25789ab34,0x75d6823,0x5579ab341,0x5589ab341,0x40601479a3,0x7da9876341,0x7db9876341,0x7dba976341,0x7dba986341,0x13c6789a1] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 4 [0x12d3c65,0x43d2c65,0x25789ab34,0x55789a341,0x55789b341,0x256789a34,0x5578ab341,0x1473568,0x7da9876341,0x7db9876341,0x7dba876341,0x5569ab341,0x7dba976341,0x7dba986341,0x13c6789a1] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.miss 0xfbc7d43,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210]) = true), (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 10) 13 (.miss 0xf543c10) = true), st3, (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 3722) 13 (.miss 0xf543c10) = true), st4, st5, (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [0,1,4,5,5,5]) 12 1866) 13 (.ask 4 [0x25678ab34,0x25689ab34,0x17bc368,0x55678a341,0x60761238ab,0x60860147a3,0x5567ab341,0x60b71c369a,0x123a4567,0x60762389ab,0x55678b341,0x60b71c3689,0x1473568,0x40601479a3,0x55679a341,0x7da9876341,0x60860147b3,0x7db9876341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634] [.ask 1 [0x43d2c65,0x473d52c,0x1472cd6,0x617634d8a1,0x5569ab341,0x7da9876341,0x7db9876341,0x7dba976341,0x156789ab1,0x617634d9a1,0x617634d8b1,0x617634dab1,0x147bc68] [],.miss 0xfbc8d43,.miss 0xfbc8d43,.ask 4 [0x75d6c32,0x43d2c65,0x12385d6,0x25689ab34,0x60762389ab,0x60761239ab,0x1493568,0x7da9876341,0x7db9876341,0x7dba976341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf5d4321,.ask 4 [0x75d6c32,0x43d2c65,0x12d3856,0x25689ab34,0x60762389ab,0x60761239ab,0x1493568,0x7da9876341,0x7db9876341,0x7dba976341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.ask 4 [0x75d6c32,0x43d2c65,0x607612389a,0x256789a34,0x607612389b,0x6076123ab4,0x5589ab341,0x1473568,0x7da9876341,0x7db9876341,0x7dba876341,0x7dba976341,0x7eba987634] [.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210],.miss 0xfbd43c1,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210,.miss 0xf643210]) = true), st8, st9⟩

private def sc10 : Cert :=
  .ask 4 [0x256789b34,0x17bc389,0x55679b341,0x1234c657,0x607612389b,0x1672389,0x6098014ab3,0x556789341,0x5567ab341,0x7da9876341,0x60980146b3,0x60980147b3,0x4080146ab3,0x7dba876341,0x5569ab341,0x7dba986341,0x7dba987341,0x7eba987634] [.miss 0xf68d432,.miss 0xf68d432,.miss 0xf68d432,.miss 0xf1c6d43,.miss 0xf1c6d43,.miss 0xf1c6d43,.miss 0xf1c6d43,.miss 0xf5d4321,.miss 0xf6d4321,.miss 0xf6d4321,.ask 3 [0x47d592c,0x473d52c,0x12d465c7,0x25678ab34,0x61976d8ab3,0x709731d8ab,0x12384567,0x7da9876341,0x7dba976341,0x7dba987341,0x7eba987634] [.miss 0xf86e340,.miss 0xf7d4321,.miss 0xf843e10,.miss 0xf7d4321,.miss 0xf843e10,.miss 0xf7d4321],.ask 4 [0x172d53c,0x473d52c,0x25789ab34,0x5569ab341,0x55689a341,0x1672389,0x7da9876341,0x55689b341,0x7db9876341,0x7dba876341,0x7dba987341] [.miss 0xf6e4321,.miss 0xf6e4321,.miss 0xf6e4321,.ask 3 [0x4de825c,0x1467289,0x75e92cd,0x234cde75,0x25678ab34] [],.ask 3 [0x4de925c,0x473d52c,0x75e92cd,0x12389ab4,0x123a4567] [],.ask 3 [0x4de925c,0x2b5c7e4d,0x234cde75,0x75e92cd,0x25678ab34,0x12384567] [],.ask 3 [0x4bde25c,0x12db45c7,0x25679ab34,0x2b5c7e4d,0x172d53c,0x1463589] []],.ask 3 [0x256789b34,0x25679ab34,0x147bc89,0x709830167b,0x55689b341,0x5579ab341,0x70983016ab,0x12394567,0x556789341,0x60761239b4,0x1463589,0x6076123894,0x7da9876341,0x7dba876341,0x7dba986341,0x7dba987341,0x7eba987634] [.ask 4 [0x4285ce04d,0xb5d89e3,0x12d39e5,0x256789a34,0x43e85901d,0x14b3589] [],.ask 1 [0x75de32c,0x43d2e95,0x65cd32e,0x1672389,0x75de92c,0x12394567,0x14285ce,0x7da9876341,0x619634eab1] [],.ask 4 [0x4285ce04d,0x256789b34,0x1672389,0x65cd32e,0x12384567,0x556789341] [],.ask 1 [0x75d82ce,0x43d2e95,0x47352ce,0x823ce075d,0x1473589,0x4285ce04d,0x13c689ab1] [],.ask 1 [0x12d95ce,0x75d82ce,0x13c689ab1,0x14625ce,0x4285ce04d,0x47352ce,0x823ce075d] [],.ask 4 [0x4285ce04d,0x12d39e5,0x1672389,0x43e85901d,0x143e859,0x1467289] [],.ask 4 [0x4285ce04d,0x1672389,0x75de32c,0x1467289,0x556789341,0x1463589] [],.ask 4 [0x4285ce04d,0x256789b34,0x14b3589,0x65cd32e,0x1672389,0x556789341] [],.ask 4 [0x4285ce04d,0x1de3859,0x65d923e,0x256789a34,0x65cd32e,0x1463589] [],.ask 4 [0x4285ce04d,0x256789a34,0x65cd32e,0x1463589,0x1672389,0x556789341] [],.ask 4 [0x4285ce04d,0x1de3859,0x75d923e,0x256789a34,0x75d82ce,0x1473589] [],.ask 4 [0x4285ce04d,0x256789a34,0x75d82ce,0x1473589,0x47352ce] [],.miss 0xf543e10,.ask 4 [0x4285ce04d,0xb5d89e3,0x43de859,0x1de3859,0x256789a34,0x75de32c,0x75de92c] [],.ask 4 [0x4285ce04d,0x256789b34,0x14b3589,0x75de32c,0x1672389,0x556789341] []],.ask 3 [0x256789a34,0x147bc89,0x55789b341,0x709830167a,0x61b96d78a3,0x12d9b467,0x55689a341,0x60761238a4,0x55679b341,0x5568ab341,0x5579ab341,0x1463589,0x60761239a4,0x709830167b,0x70b931d678,0x6076123894,0x7da9876341,0x60761238b4,0x60761239b4,0x7db9876341,0x6076123ab4,0x4071238ab4,0x7dba876341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634,0x147ac89] [.miss 0xf87e340,.ask 1 [0x75de32c,0x43d2e95,0x65cd32e,0x13ce69a71,0x4d825ce,0x14285ce,0x1672389,0x65d923e] [],.ask 1 [0x75de32c,0x43d2e95,0x65cd32e,0x4d825ce,0x1672389,0x14285ce,0x65d923e] [],.ask 1 [0x65cd32e,0x75de32c,0x4d825ce,0x14285ce,0x12d39b67,0x55679b341,0x4295ce04d] [],.ask 1 [0x43ce9501d,0x12d39e5,0x823ce075d,0x47352ce,0x13c689ab1] [],.ask 1 [0x75d92ce,0x47352ce,0x4d825ce,0x14285ce,0x13c689ab1,0x4295ce04d] [],.miss 0xf86e340,.ask 1 [0x75de32c,0x43d2e95,0x4d825ce,0x14285ce,0x43ce9501d,0x1672389] [],.ask 1 [0x75de32c,0x4d825ce,0x14285ce,0x55679a341,0x12d39b67,0x4295ce04d,0x12d95ce] [],.miss 0xfbe6d43,.ask 4 [0x4295ce04d,0x47352ce,0x75d92ce,0x256789a34,0x14a3589] [],.miss 0xf843e10,.ask 4 [0x65d923e,0x1de3c95,0x75de32c,0x25789ab34,0x65cd32e,0x12394567,0x1463589] [],.ask 4 [0x4295ce04d,0x65cd32e,0x256789a34,0x75de32c,0x1672389,0x12384567,0x556789341] [],.miss 0xfbe34d1,.miss 0xf843e10,.ask 3 [0x823ce075d,0x47352ce,0x1e368ab4] [],.ask 4 [0x4295ce04d,0x47352ce,0x75d92ce,0x256789a34,0x1463589] [],.miss 0xfbe34d1,.miss 0xf543e10,.miss 0xf843e10,.miss 0xf843e10,.ask 4 [0x75de32c,0x1de3c95,0x25789ab34,0x75de92c,0x142e95c,0x1463589] [],.miss 0xf5e34d1,.miss 0xfbe34d1],.ask 3 [0x256789b34,0x1d479cab,0x5579ab341,0x1234c657,0x70ba31d679,0x709830167b,0x55689b341,0x6076123894,0x70983016ab,0x556789341,0x7da9876341,0x60761239b4,0x4080147ab3,0x7dba876341,0x7dba986341,0x7dba987341,0x7eba987634] [.miss 0xf97e340,.ask 3 [0x4d825ce,0x4ad25ce,0x12389ab4,0x134c89ab1] [],.ask 1 [0x4d825ce,0x47352ce,0x13c689ab1,0x4bd25ce,0x14285ce,0x6567ce412,0x7dba876341] [],.miss 0xf96e340,.miss 0xfbe6d43,.ask 4 [0x4d925ce,0x4ab3d89,0x4bd25ce,0x47352ce,0x7dba987341,0x7eba987634,0x1462e5c] [],.miss 0xf943e10,.miss 0xfbe34d1,.miss 0xf943e10,.miss 0xfbe34d1,.miss 0xf543e10,.miss 0xf943e10,.miss 0xf5e34d1]]

set_option maxHeartbeats 8000000 in
private theorem st10 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [1,1,4,4,5,5]) 12 3912) 13 sc10 = true := by decide +kernel

private def sc11 : Cert :=
  .ask 4 [0x25679ab34,0x17bc389,0x55789b341,0x60761239ab,0x1672389,0x6098014673,0x55679a341,0x607612389a,0x60980147a3,0x5567ab341,0x12384567,0x7da9876341,0x60980147b3,0x7db9876341,0x7dba876341,0x7dba986341,0x7eba987634] [.miss 0xf78d432,.miss 0xf78d432,.miss 0xf78d432,.miss 0xf1c6d43,.miss 0xf1c6d43,.miss 0xf1c6d43,.miss 0xf5d4321,.miss 0xf7d4321,.miss 0xf7d4321,.miss 0xf7d4321,.ask 3 [0x25679ab34,0x147bc89,0x55789b341,0x70983017ab,0x12394567,0x60761239a4,0x55679a341,0x709830167b,0x5589ab341,0x1473589,0x6076123894,0x7da9876341,0x60761239b4,0x7db9876341,0x7dba876341,0x7dba986341,0x7eba987634] [.ask 4 [0x4285ce04d,0xa5d89e3,0x12d39e5,0x256789a34,0x43e85901d,0x14a3589] [],.ask 1 [0x75cd32e,0x43d2e95,0x12d85ce,0x43e85901d,0x4285ce04d,0x156789ab1,0x14625ce,0x619734eab1,0x7da9876341,0x7db9876341] [],.ask 4 [0x4285ce04d,0x1672389,0x75cd32e,0x1467289,0x556789341,0x1463589] [],.ask 4 [0x4285ce04d,0x12d39e5,0x25789ab34,0x43e85901d,0x143e859,0x1463589] [],.ask 4 [0x4285ce04d,0x25789ab34,0x1473589,0x12d85ce,0x6076123894,0x1672389] [],.ask 1 [0x12d95ce,0xb25d3ce,0x13c6789a1,0x14725ce,0x4285ce04d,0x14b35ce,0x7db9876341] [],.ask 4 [0x4285ce04d,0x25789ab34,0x65cd32e,0x1473589,0x1672389] [],.ask 4 [0x4285ce04d,0x1de3859,0x75d923e,0x1473589,0x75cd32e,0x256789a34] [],.ask 4 [0x4285ce04d,0x256789a34,0x75cd32e,0x1473589,0x1672389,0x556789341] [],.ask 4 [0x4285ce04d,0x256789b34,0x75cd32e,0x1473589,0x1672389,0x556789341] [],.miss 0xf543e10,.ask 4 [0x4285ce04d,0xa5d89e3,0x43de859,0x256789b34,0x1de3859,0x55678b341,0x7dba976341] [.miss 0xf943e10,.miss 0xf943e10],.ask 4 [0x4285ce04d,0x1de3859,0x43de859,0x25678ab34,0xb25d3ce,0xb5d89e3] [],.ask 4 [0x4285ce04d,0x25789ab34,0x1473589,0xb25d3ce,0x17bc389,0x55689b341] []],.ask 3 [0x25789ab34,0x1467289,0x556789341,0x70983017ab,0x1d47bc9a,0x5589ab341,0x6076123894,0x70a931d678,0x12384567,0x60761238a4,0x55678a341,0x55678b341,0x5579ab341,0x60761239a4,0x7da9876341,0x60761238b4,0x60761239b4,0x7db9876341,0x7dba876341,0x7dba976341,0x7dba986341,0x7eba987634] [.miss 0xf86e340,.ask 1 [0x75cd32e,0x43d2e95,0x4d825ce,0x14285ce,0x75d923e,0x156789ab1,0x55678a341] [],.ask 1 [0x75cd32e,0x4d825ce,0x14285ce,0x55679a341,0x12d39a67,0x4295ce04d,0x12d95ce] [],.miss 0xf86e340,.ask 1 [0x43ce9501d,0x12d39e5,0x14725ce,0x156789ab1,0x14285ce,0x4d825ce,0x1672389] [],.miss 0xfae6d43,.ask 1 [0x4d825ce,0x14285ce,0x4295ce04d,0x12d95ce,0x1672389] [],.ask 4 [0x65cd32e,0x1672389,0x4295ce04d,0x256789a34,0x14a3589,0x556789341] [],.miss 0xf843e10,.ask 4 [0x75d923e,0x1de3c95,0x43d2e95,0x75cd32e,0x25678ab34,0x14a3589] [],.miss 0xfae34d1,.ask 4 [0x4295ce04d,0x75cd32e,0x256789b34,0xb25d3ce,0x17bc389,0x1463589,0x55679b341] [],.miss 0xf543e10,.miss 0xf843e10,.miss 0xf843e10,.miss 0xf5e34d1,.ask 4 [0x12de95c,0xb5d9c3e,0x25789ab34,0xb25d3ce,0x142e95c,0x12384567,0x1463589] [],.miss 0xfae34d1],.miss 0xfbc6d43,.miss 0xfbc6d43]

set_option maxHeartbeats 8000000 in
private theorem st11 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1992) 13 sc11 = true := by decide +kernel

private def sc12 : Cert :=
  .ask 4 [0x256789b34,0x14b3589,0x5579ab341,0x60980147b3,0x607612389b,0x1672389,0x55679b341,0x6098014673,0x556789341,0x7da9876341,0x6076123ab4,0x4080147ab3,0x7dba876341,0x7dba986341,0x7eba987634] [.ask 13 [0x467ac89,0x12389ab4,0x25689ab34,0x70b974d68a,0x67d8239,0x1467289,0x4071238ab4] [],.ask 3 [0x1472cd5,0x47d592c,0x256789b34,0x1473d59,0x63976d8b31,0x44d65712c,0x12384567,0x7da9876341,0x4071238ab4,0x7dba976341,0x619734dab1] [],.ask 3 [0x1472cd5,0x473d52c,0x44d65712c,0x25789ab34,0x5589ab341,0x12384567,0x7da9876341,0x7dba876341] [.miss 0xf543e10,.miss 0xf943e10,.miss 0xf78d432],.ask 3 [0x256789b34,0x129bd467,0x55789b341,0x143d859,0x709830167b,0x1467289,0x6076123ab4,0x556789341,0x5578ab341,0x7da9876341,0x60761238b4,0x60761239b4,0x4061238ab4,0x7dba876341,0x5569ab341,0x7dba976341,0x7dba986341,0x7eba987634] [.miss 0xf86e340,.miss 0xf86e340,.miss 0xf1e6d43,.miss 0xf1e6d43,.miss 0xf86e340,.miss 0xf1e6d43,.miss 0xf1e6d43,.ask 4 [0x47352ce,0x4295ce04d,0x65d92ce,0x25689ab34,0x1463589] [],.miss 0xf843e10,.ask 4 [0x75d9c3e,0x65de32c,0x256789a34,0x65de92c,0x47352ce,0x14a3589] [],.ask 4 [0x4295ce04d,0x47352ce,0x75d92ce,0x256789a34,0x14a3589] [],.miss 0xf543e10,.miss 0xf843e10,.ask 4 [0x65de32c,0x1672389,0x75de92c,0x43dce95,0x25689ab34] [],.ask 4 [0x65de32c,0x67b2389,0x4295ce04d,0x4673289,0x14a3589,0x60ba34e679] []],.ask 3 [0x25679ab34,0x403017bd89,0x55789b341,0x70983017ab,0x12394567,0x60761239a4,0x55679a341,0x709830167b,0x1467289,0x5589ab341,0x6076123894,0x7da9876341,0x60761239b4,0x7db9876341,0x7dba876341,0x7dba986341,0x7eba987634] [.miss 0xf96e340,.miss 0xf96e340,.miss 0xf1e6d43,.miss 0xf96e340,.miss 0xf1e6d43,.miss 0xf1e6d43,.ask 4 [0x47352ce,0x4d925ce,0x14b3d89,0x162ce5d,0x4bd25ce,0x1672389,0x7db9876341] [],.miss 0xf943e10,.ask 4 [0x4d925ce,0x65de32c,0x14b3d89,0x47352ce,0x40412ce657,0x4042a5c67e,0x7dba987341,0x4bd25ce] [],.miss 0xfbe6d43,.miss 0xf543e10,.miss 0xf943e10,.miss 0xf943e10,.miss 0xfbe6d43],.miss 0xf5d4321,.ask 3 [0x47d592c,0x473d52c,0x12cd4657,0x25678ab34,0x61976d8ab3,0x709731d8ab,0x12384567,0x7da9876341,0x7dba976341,0x7dba987341,0x7eba987634] [.miss 0xf86e340,.miss 0xf7d4321,.miss 0xf843e10,.miss 0xf7d4321,.miss 0xf843e10,.miss 0xf7d4321],.ask 3 [0x473d52c,0x12cd4657,0x25689ab34,0x5569ab341,0x6076123894,0x467a289,0x60761239a4,0x55689a341,0x70983016ab,0x7da9876341,0x60761239b4,0x55689b341,0x7db9876341,0x7dba876341,0x7dba987341,0x7eba987634,0x2b5c67d4] [.miss 0xf96e340,.miss 0xf7d4321,.miss 0xf7d4321,.miss 0xf943e10,.miss 0xf7d4321,.miss 0xf543e10,.miss 0xf943e10,.miss 0xf943e10,.miss 0xf7d4321],.ask 3 [0x256789b34,0x123b4567,0x5579ab341,0x60761239b4,0x709830167b,0x1467289,0x55789b341,0x6076123894,0x556789341,0x7da9876341,0x6076123ab4,0x4080147ab3,0x7dba876341,0x7dba986341,0x7eba987634] [.ask 4 [0x4285ce04d,0x1cd39e5,0xb5d89e3,0x256789a34,0x43e85901d,0x14b3589] [],.ask 4 [0x4285ce04d,0x1cd39e5,0x75d89e3,0x256789a34,0x43e85901d,0x1473589] [],.ask 4 [0x4285ce04d,0x256789b34,0x14b3589,0x65de32c,0x1672389,0x556789341] [],.ask 4 [0x65de32c,0x256789b34,0x12d39e5,0x1463589,0x4285ce04d,0x556789341] [],.ask 4 [0x4285ce04d,0x25789ab34,0x65de32c,0x1473589,0x1672389] [],.ask 4 [0x4285ce04d,0x25689ab34,0x47352ce,0x65d82ce,0x1463589] [],.ask 4 [0x4285ce04d,0x1de3859,0x43de859,0x25678ab34,0x65de32c,0x65de92c] [],.ask 4 [0x4285ce04d,0x256789a34,0x65de32c,0x1463589,0x25689ab34,0x1672389,0x556789341] [],.miss 0xf543e10,.ask 4 [0x65de32c,0x1672389,0x4285ce04d,0x256789a34,0x14a3589,0x556789341] [],.ask 4 [0x4285ce04d,0x1672389,0x65de32c,0x1473589,0x25689ab34] []],.ask 3 [0x25789ab34,0x1467289,0x556789341,0x70983017ab,0x5589ab341,0x60761289ab,0x12d9b467,0x709830167a,0x70b931d78a,0x55678b341,0x5579ab341,0x12384567,0x6076123894,0x60761239a4,0x7da9876341,0x60761238b4,0x60761239b4,0x7db9876341,0x7dba876341,0x7dba976341,0x7dba986341,0x7eba987634,0x4091d478a3] [.miss 0xf86e340,.ask 4 [0x65de32c,0x1cd39e5,0x43dce95,0x65de92c,0x256789a34,0x1463589] [],.ask 4 [0x12d39e5,0x65de32c,0x75d9c3e,0x256789a34,0xc567e412c,0x12394567,0x1463589] [],.ask 4 [0x4295ce04d,0x47352ce,0x75d92ce,0x256789a34,0x14a3589] [],.miss 0xf86e340,.ask 4 [0x65de32c,0x12d39e5,0x67a2389,0x65de92c,0x12394567,0x4673289] [],.ask 4 [0x65de32c,0x1672389,0x4295ce04d,0x256789a34,0x14a3589,0x556789341] [],.miss 0xfbe6d43,.ask 4 [0x47352ce,0x4295ce04d,0x65d92ce,0x25689ab34,0x1463589] [],.miss 0xf843e10,.ask 4 [0x75d9c3e,0x65de32c,0x43dce95,0x65de92c,0x25789ab34,0x1463589] [],.ask 4 [0x4295ce04d,0x47352ce,0x75d92ce,0x256789a34,0x14a3589] [],.miss 0xfbe34d1,.miss 0xf543e10,.miss 0xf843e10,.miss 0xf843e10,.ask 4 [0x65de32c,0x1672389,0x75de92c,0x43dce95,0x25689ab34] [],.miss 0xf5e34d1,.miss 0xfbe34d1],.ask 3 [0x256789b34,0x123b4567,0x5579ab341,0x60761239b4,0x709830167b,0x70ba31d789,0x1467289,0x55679a341,0x7da9876341,0x55689b341,0x6076123ab4,0x4080147ab3,0x7dba876341,0x7dba986341,0x7eba987634] [.miss 0xf96e340,.ask 4 [0x4d925ce,0x4ab3d89,0x4bd25ce,0x47352ce,0x7dba987341,0x7eba987634,0x1462c5e] [],.miss 0xf96e340,.miss 0xfbe6d43,.ask 4 [0x47352ce,0x4ab3d89,0x4d925ce,0x4bd25ce,0x7eba987634] [],.miss 0xf943e10,.miss 0xfbe34d1,.miss 0xf543e10,.miss 0xf943e10,.miss 0xf5e34d1]]

set_option maxHeartbeats 8000000 in
private theorem st12 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [1,1,4,4,5,5]) 12 3850) 13 sc12 = true := by decide +kernel

private def sc14 : Cert :=
  .ask 3 [0x256789a34,0x147bc89,0x55789b341,0x709830167a,0x129ad467,0x55689a341,0x143d859,0x55678b341,0x6076123ab4,0x5578ab341,0x5569ab341,0x55679a341,0x709830167b,0x4071c368a4,0x12384567,0x60761238a4,0x60761239a4,0x7da9876341,0x60761238b4,0x60761239b4,0x7db9876341,0x7dba876341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634,0x60b71c3684,0x60b71c3694,0x129bd467] [.miss 0xf87e340,.miss 0xf1e7d43,.miss 0xf86e340,.miss 0xf86e340,.miss 0xf1e6d43,.miss 0xf1e6d43,.miss 0xf86e340,.miss 0xf1e6d43,.miss 0xf1e6d43,.miss 0xf1e6d43,.ask 4 [0x4295ce04d,0x47352ce,0x75d92ce,0x256789a34,0x14a3589] [],.miss 0xf843e10,.ask 4 [0x65d923e,0x75de32c,0x43d2e95,0x65cd32e,0x1467ab3,0x14a3589] [],.ask 4 [0x4295ce04d,0x65cd32e,0x256789a34,0x75de32c,0x1672389,0x12384567,0x556789341] [],.ask 4 [0x4295ce04d,0x65cd32e,0x256789b34,0x75de32c,0x1672389,0x12384567,0x556789341] [],.miss 0xf843e10,.ask 3 [0x1472ce5,0x47352ce,0x823ce075d,0x1467289] [],.ask 4 [0x4295ce04d,0x47352ce,0x75d92ce,0x256789a34,0x1463589] [],.ask 4 [0x4295ce04d,0x47352ce,0x75d92ce,0x256789a34,0x1463589] [],.miss 0xf543e10,.miss 0xf843e10,.miss 0xf843e10,.ask 4 [0x75de32c,0x43d2e95,0x75de92c,0x1467ab3,0x14a3589] [],.ask 4 [0x75de32c,0xb5d9c3e,0x43dce95,0x75de92c,0x1467ab3,0x1463589] [],.ask 4 [0x4295ce04d,0x75de32c,0x256789b34,0xb25d3ce,0x17bc389,0x1463589,0x55679b341] []]

set_option maxHeartbeats 8000000 in
private theorem st14 :
  verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 3536) 14 sc14 = true := by decide +kernel

private def sc15 : Cert :=
  .ask 3 [0x25679ab34,0x1467289,0x556789341,0x70983067ab,0x1cd8947b,0x5569ab341,0x60761239a4,0x709830167a,0x12394567,0x55789a341,0x55789b341,0x709830167b,0x60b71c3694,0x6076123894,0x7da9876341,0x60761239b4,0x7db9876341,0x6076123ab4,0x7dba876341,0x7dba986341,0x7dba987341,0x7eba987634] [.ask 4 [0x4285ce04d,0x65d89e3,0x1cd39e5,0x256789a34,0x43e85901d,0x1463589] [],.ask 4 [0x4285ce04d,0x256789a34,0x65cd32e,0x1463589,0x1672389,0x556789341] [],.ask 4 [0x4285ce04d,0xa5d89e3,0x12d39e5,0x256789a34,0x43e85901d,0x14a3589] [],.ask 4 [0x4285ce04d,0x75d89e3,0x12d39e5,0x256789a34,0x43e85901d,0x1473589] [],.ask 4 [0x4285ce04d,0x256789a34,0x75d82ce,0x1473589,0x47352ce] [],.ask 4 [0x4285ce04d,0x12d39e5,0x143e859,0x43e85901d,0x1467ab3,0x1672389] [],.ask 4 [0x4285ce04d,0x256789a34,0x75de32c,0x1473589,0x1672389,0x556789341] [],.ask 4 [0x4285ce04d,0x256789b34,0x75de32c,0x1473589,0x1672389,0x556789341] [],.ask 4 [0x4285ce04d,0x256789a34,0x65cd32e,0x1463589,0x25689ab34,0x1672389,0x556789341] [],.ask 4 [0x4285ce04d,0x1de3859,0x65d923e,0x1463589,0x65cd32e,0x256789a34] [],.ask 4 [0x4285ce04d,0x256789a34,0x65cd32e,0x1463589,0x1672389,0x556789341] [],.ask 4 [0x4285ce04d,0x256789b34,0x65cd32e,0x1463589,0x1672389,0x556789341] [],.ask 4 [0x4285ce04d,0x1de3859,0x43de859,0x25678ab34,0x75d82ce,0x47352ce] [],.ask 4 [0x4285ce04d,0x256789a34,0x75d82ce,0x1473589,0x47352ce] [],.ask 4 [0x4285ce04d,0x256789a34,0x75d82ce,0x1473589,0x47352ce] [],.miss 0xf543e10,.ask 4 [0x4285ce04d,0x1de3859,0x43de859,0x25678ab34,0x75de32c,0x75de92c] [],.ask 4 [0x4285ce04d,0x1de3859,0x43de859,0x25678ab34,0x75de32c,0x75de92c] [],.ask 4 [0x4285ce04d,0x256789b34,0x75de32c,0x1473589,0x1672389,0x556789341] []]

set_option maxHeartbeats 8000000 in
private theorem st15 :
  verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 3282) 14 sc15 = true := by decide +kernel

private def sc16 : Cert :=
  .ask 3 [0x256789a34,0x147bc89,0x55789b341,0x709830167a,0x12d9a467,0x55689a341,0x70a931d67b,0x60761238a4,0x5568ab341,0x5579ab341,0x60b71c3684,0x1473589,0x556789341,0x60761239a4,0x70a931d78b,0x6076123894,0x55678a341,0x7da9876341,0x60761239b4,0x55679b341,0x7db9876341,0x6076123ab4,0x4071238ab4,0x7dba876341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634,0x60b71c3694] [.ask 4 [0x75de32c,0x12d39e5,0xb5d9c3e,0x256789a34,0x65cd32e,0x40412c657e,0x12394567,0x1463589] [],.ask 4 [0x4295ce04d,0x65cd32e,0x256789a34,0x75de32c,0x1672389,0x12384567,0x556789341] [],.miss 0xf86e340,.ask 4 [0x12d39e5,0x75d9c3e,0x256789a34,0x4d825ce,0x17589e3,0x61973e6ab1,0x60973e68ab,0x7da9876341,0x7db9876341,0x7dba987341] [],.ask 4 [0x4295ce04d,0x47352ce,0x75d92ce,0x256789a34,0x1463589] [],.miss 0xf86e340,.ask 4 [0x12d39e5,0x75de32c,0x43d2e95,0x75de92c,0x1467ab3,0x1672389] [],.miss 0xfae6d43,.ask 4 [0x4295ce04d,0x75de32c,0x256789b34,0xb25d3ce,0x17bc389,0x1463589,0x55679b341] [],.ask 4 [0x4295ce04d,0x47352ce,0x75d92ce,0x256789a34,0x14a3589] [],.miss 0xf843e10,.ask 4 [0x65d923e,0x75de32c,0x43d2e95,0x65cd32e,0x1467ab3,0x14a3589] [],.miss 0xfae34d1,.ask 4 [0x4295ce04d,0x65cd32e,0x256789b34,0x75de32c,0x1672389,0x12384567,0x556789341] [],.miss 0xf843e10,.ask 3 [0x823ce075d,0x47352ce,0x1e368ab4] [],.miss 0xfae34d1,.ask 4 [0x4295ce04d,0x47352ce,0x75d92ce,0x256789a34,0x1463589] [],.miss 0xf543e10,.miss 0xf843e10,.miss 0xf843e10,.miss 0xf5e34d1,.ask 4 [0x75de32c,0xb5d9c3e,0x43dce95,0x75de92c,0x1467ab3,0x1463589] [],.miss 0xfae34d1]

set_option maxHeartbeats 8000000 in
private theorem st16 :
  verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 2514) 14 sc16 = true := by decide +kernel

private def sc13 : Cert :=
  .ask 4 [0x25679ab34,0x1672389,0x556789341,0x60761239ab,0x5567ab341,0x60980167ab,0x17bc389,0x607612389a,0x60b71c369a,0x55679b341,0x12384567,0x6098014673,0x55679a341,0x60980147a3,0x7da9876341,0x60980146b3,0x55689b341,0x60980147b3,0x7db9876341,0x7dba876341,0x7dba986341,0x7dba987341,0x7eba987634,0x4071c369a4] [.miss 0xf68d432, .miss 0xf68d432, .ask 13 [0x467b289,0x1467ab3,0x12384567,0x25678ab34,0x61974d68b1,0x147bc89,0x1234d657,0x71a976d8b3] [], .ask 3 [0x1472cd5,0x47d592c,0x1473d59,0x25678ab34,0x63976d8a31,0x63976d8b31,0x12384567,0x556789341,0x7da9876341,0x7db9876341,0x7dba976341,0x7dba987341,0x619734dab1] [], .ask 3 [0x1472cd5,0x473d52c,0x256789a34,0x55689a341,0x5569ab341,0x1467289,0x7da9876341,0x55689b341,0x7db9876341,0x7dba876341,0x7dba987341] [.miss 0xf943e10,.miss 0xf78d432,.miss 0xf78d432,.miss 0xf543e10,.miss 0xf943e10,.miss 0xf943e10,.miss 0xf78d432], sc14, .ask 3 [0x25679ab34,0x1467289,0x556789341,0x70983067ab,0x403016ad89,0x5569ab341,0x709830167a,0x60761239b4,0x1c39457b,0x55789a341,0x55789b341,0x709830167b,0x6076123894,0x60761239a4,0x7da9876341,0x7db9876341,0x6076123ab4,0x7dba876341,0x7dba986341,0x7dba987341,0x7eba987634,0x60b71c3694,0x129ad467] [.miss 0xf97e340,.miss 0xf1e7d43,.miss 0xf96e340,.miss 0xf1e6d43,.miss 0xf96e340,.miss 0xf1e6d43,.miss 0xf1e6d43,.ask 4 [0x4d925ce,0x65cd32e,0x14a3d89,0x47352ce,0x40412ce657,0x4042b5e67c,0x7dba987341,0x4ad25ce] [],.miss 0xf943e10,.miss 0xfae7d43,.ask 4 [0x4d925ce,0x14a3d89,0x65cd32e,0x4042b567ce,0x60980467b3,0x75de32c] [],.miss 0xf943e10,.miss 0xfae6d43,.ask 4 [0x4d925ce,0xb25d3ce,0x14a3d89,0x47352ce,0x40412ceb57,0x4042b567ce,0x7da9876341,0x4ad25ce] [],.miss 0xf543e10,.miss 0xf943e10,.miss 0xf943e10,.miss 0xfae6d43], .miss 0xfbc6d43, .miss 0xf5d4321, .miss 0xf6d4321, .miss 0xf6d4321, .miss 0xf6d4321, .ask 3 [0x47d592c,0x473d52c,0x25689ab34,0x61976d8ab3,0x70983016ab,0x1467289,0x709731d68a,0x7da9876341,0x60761238b4,0x7db9876341,0x7dba976341,0x7dba987341,0x7eba987634] [.miss 0xf7d4321,.miss 0xf86e340,.miss 0xf7d4321,.miss 0xf7d4321,.miss 0xf843e10,.miss 0xf7d4321,.miss 0xf7d4321,.miss 0xf843e10,.miss 0xf843e10,.miss 0xf7d4321], .ask 3 [0x473d52c,0x25689ab34,0x70a731d69b,0x467a289,0x70983016ab,0x60761239a4,0x55689a341,0x70a731d89b,0x12384567,0x60980146a3,0x7da9876341,0x7db9876341,0x7dba876341,0x5569ab341,0x7dba987341,0x7eba987634,0x4071c369a4] [.miss 0xf7d4321,.miss 0xf96e340,.miss 0xf7d4321,.miss 0xf7d4321,.miss 0xf943e10,.miss 0xf7d4321,.miss 0xf7d4321,.miss 0xf543e10,.miss 0xf943e10,.miss 0xf943e10,.miss 0xf7d4321], .miss 0xf5d43c1, sc15, sc16, .miss 0xfbd43c1, .miss 0xfbd43c1]

set_option maxHeartbeats 16000000 in
private theorem st13 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 sc13 = true := by
  refine verify_ask_split (surv := [1424,3984,2384,3408,3920,3536,3024,2000,3858,3474,2962,1938,3410,2898,1874,3282,2514,1490,978]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 1424) 14 (.miss 0xf68d432) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 3984) 14 (.miss 0xf68d432) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 2384) 14 (.ask 13 [0x467b289,0x1467ab3,0x12384567,0x25678ab34,0x61974d68b1,0x147bc89,0x1234d657,0x71a976d8b3] []) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 3408) 14 (.ask 3 [0x1472cd5,0x47d592c,0x1473d59,0x25678ab34,0x63976d8a31,0x63976d8b31,0x12384567,0x556789341,0x7da9876341,0x7db9876341,0x7dba976341,0x7dba987341,0x619734dab1] []) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 3920) 14 (.ask 3 [0x1472cd5,0x473d52c,0x256789a34,0x55689a341,0x5569ab341,0x1467289,0x7da9876341,0x55689b341,0x7db9876341,0x7dba876341,0x7dba987341] [.miss 0xf943e10,.miss 0xf78d432,.miss 0xf78d432,.miss 0xf543e10,.miss 0xf943e10,.miss 0xf943e10,.miss 0xf78d432]) = true), st14, (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 3024) 14 (.ask 3 [0x25679ab34,0x1467289,0x556789341,0x70983067ab,0x403016ad89,0x5569ab341,0x709830167a,0x60761239b4,0x1c39457b,0x55789a341,0x55789b341,0x709830167b,0x6076123894,0x60761239a4,0x7da9876341,0x7db9876341,0x6076123ab4,0x7dba876341,0x7dba986341,0x7dba987341,0x7eba987634,0x60b71c3694,0x129ad467] [.miss 0xf97e340,.miss 0xf1e7d43,.miss 0xf96e340,.miss 0xf1e6d43,.miss 0xf96e340,.miss 0xf1e6d43,.miss 0xf1e6d43,.ask 4 [0x4d925ce,0x65cd32e,0x14a3d89,0x47352ce,0x40412ce657,0x4042b5e67c,0x7dba987341,0x4ad25ce] [],.miss 0xf943e10,.miss 0xfae7d43,.ask 4 [0x4d925ce,0x14a3d89,0x65cd32e,0x4042b567ce,0x60980467b3,0x75de32c] [],.miss 0xf943e10,.miss 0xfae6d43,.ask 4 [0x4d925ce,0xb25d3ce,0x14a3d89,0x47352ce,0x40412ceb57,0x4042b567ce,0x7da9876341,0x4ad25ce] [],.miss 0xf543e10,.miss 0xf943e10,.miss 0xf943e10,.miss 0xfae6d43]) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 2000) 14 (.miss 0xfbc6d43) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 3858) 14 (.miss 0xf5d4321) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 3474) 14 (.miss 0xf6d4321) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 2962) 14 (.miss 0xf6d4321) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 1938) 14 (.miss 0xf6d4321) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 3410) 14 (.ask 3 [0x47d592c,0x473d52c,0x25689ab34,0x61976d8ab3,0x70983016ab,0x1467289,0x709731d68a,0x7da9876341,0x60761238b4,0x7db9876341,0x7dba976341,0x7dba987341,0x7eba987634] [.miss 0xf7d4321,.miss 0xf86e340,.miss 0xf7d4321,.miss 0xf7d4321,.miss 0xf843e10,.miss 0xf7d4321,.miss 0xf7d4321,.miss 0xf843e10,.miss 0xf843e10,.miss 0xf7d4321]) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 2898) 14 (.ask 3 [0x473d52c,0x25689ab34,0x70a731d69b,0x467a289,0x70983016ab,0x60761239a4,0x55689a341,0x70a731d89b,0x12384567,0x60980146a3,0x7da9876341,0x7db9876341,0x7dba876341,0x5569ab341,0x7dba987341,0x7eba987634,0x4071c369a4] [.miss 0xf7d4321,.miss 0xf96e340,.miss 0xf7d4321,.miss 0xf7d4321,.miss 0xf943e10,.miss 0xf7d4321,.miss 0xf7d4321,.miss 0xf543e10,.miss 0xf943e10,.miss 0xf943e10,.miss 0xf7d4321]) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 1874) 14 (.miss 0xf5d43c1) = true), st15, st16, (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 1490) 14 (.miss 0xfbd43c1) = true), (by decide +kernel : verify false (liveSeeds 7) 8 (extend (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1866) 13 978) 14 (.miss 0xfbd43c1) = true)⟩

private def sc17 : Cert :=
  .ask 4 [0x25789ab34,0x1672389,0x556789341,0x60762389ab,0x40412c9b67,0x60b91c378a,0x5579ab341,0x607612389b,0x60b91c367a,0x1473589,0x55678b341,0x60980147b3,0x60761239ab,0x7da9876341,0x7db9876341,0x7dba876341,0x7dba976341,0x7dba986341,0x7eba987634] [.miss 0xf943c10,.miss 0xf78d432,.miss 0xf78d432,.miss 0xf943c10,.miss 0xf943c10,.ask 3 [0x142cd95,0x43d2c95,0x25679ab34,0x5567ab341,0x5578ab341,0x1467289,0x556789341,0x7da9876341,0x7db9876341,0x7dba976341,0x7dba986341] [.ask 4 [0x65cd32e,0x1672389,0x75cd92e,0x43dce95,0x25689ab34] [],.miss 0xf843e10,.ask 4 [0x75cd32e,0x43d2c95,0x75cd92e,0x1467ab3,0x14a3589] [],.ask 4 [0x75cd32e,0xb5d9e3c,0x43dce95,0x75cd92e,0x1467ab3,0x1463589] [],.miss 0xf843e10,.miss 0xf843e10,.ask 4 [0xb25d3ce,0x1bc5d39,0x25678ab34,0x1c34db59,0xb5d9e3c] []],.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf7d4321,.miss 0xf943c10,.miss 0xf943c10,.ask 4 [0x43d2c95,0x1cd3859,0x25678ab34,0x5578ab341,0x6098014673,0x67a2389,0x55678a341,0x60980147a3,0x60761238ab,0x7da9876341,0x55678b341,0x60980147b3,0x7db9876341,0x7dba976341,0x7dba986341,0x7eba987634,0xb5d89c3] [.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10],.miss 0xf943c10,.miss 0xf943c10,.ask 3 [0x43d2c95,0x25678ab34,0x12384567,0x70983017ab,0x70a931d678,0x5578ab341,0x70983067ab,0x60761238a4,0x556789341,0x7da9876341,0x60761238b4,0x7db9876341,0x7dba976341,0x7dba986341,0x7eba987634,0x4091c378a4] [.ask 4 [0x75cd32e,0x1cd3e95,0x25789ab34,0x75cd92e,0x43d2c95,0x1463589] [],.miss 0xf86e340,.miss 0xfae6d43,.ask 4 [0x12cd95e,0xb5d9e3c,0x25789ab34,0xb25d3ce,0x43d2c95,0x12384567,0x1463589] [],.ask 4 [0x65cd32e,0x1672389,0x75cd92e,0x43dce95,0x25689ab34] [],.miss 0xf843e10,.miss 0xfae34d1,.ask 4 [0x75cd32e,0xb5d9e3c,0x43dce95,0x75cd92e,0x1467ab3,0x1463589] [],.miss 0xf843e10,.miss 0xf843e10,.miss 0xfae34d1],.miss 0xf5d43c1,.miss 0xf943c10]

set_option maxHeartbeats 8000000 in
private theorem st17 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1482) 13 sc17 = true := by decide +kernel

private def sc18 : Cert :=
  .ask 4 [0x256789b34,0x14b3589,0x5579ab341,0x60980147b3,0x607612389b,0x60ba1c3679,0x1672389,0x55789a341,0x7da9876341,0x55678b341,0x6076123ab4,0x4080147ab3,0x7dba876341,0x7dba986341,0x7eba987634] [.miss 0xf78d432,.miss 0xf78d432,.ask 3 [0x256789b34,0x1c79d4ab,0x5579ab341,0x1467289,0x556789341,0x60761238b4,0x709830167b,0x123b4567,0x55789b341,0x6076123894,0x7da9876341,0x60761239b4,0x6076123ab4,0x5568ab341,0x4080147ab3,0x7dba876341,0x7dba976341,0x7dba986341,0x7eba987634,0x60ba1c3784,0x60ba1c3794] [.miss 0xf86e340,.miss 0xf1e6d43,.miss 0xf86e340,.miss 0xf1e6d43,.miss 0xf1e6d43,.ask 4 [0x65cd32e,0x67b2389,0x4295ce04d,0x4673289,0x14a3589,0x60ba34c679] [],.miss 0xf843e10,.ask 4 [0x75d923e,0x43d2e95,0x75cd32e,0x25678ab34,0x14a3589] [],.ask 4 [0x4295ce04d,0x75cd32e,0x256789b34,0xb25d3ce,0x7abc389,0x4ab3c89,0x55679b341,0x1239bd67] [],.miss 0xf543e10,.miss 0xf843e10,.ask 4 [0xb25d3ce,0x1be5d39,0x25678ab34,0x1e34db59,0xb5d9c3e] [],.ask 4 [0xa25d3ce,0x25789ab34,0x4295ce04d,0x1473589,0x1abc389,0x5569ab341] []],.miss 0xfbc6d43,.miss 0xf5d4321,.miss 0xf7d4321,.miss 0xf7d4321,.ask 3 [0x256789b34,0x123b4567,0x5579ab341,0x60761239b4,0x709830167b,0x1467289,0x55789b341,0x6076123894,0x556789341,0x7da9876341,0x6076123ab4,0x4080147ab3,0x7dba876341,0x7dba986341,0x7eba987634,0x60ba1c3794] [.ask 4 [0x4285ce04d,0x75d89e3,0x1cd39e5,0x256789a34,0x43e85901d,0x1473589] [],.ask 4 [0x4285ce04d,0x256789b34,0x14b3589,0x75cd32e,0x1672389,0x556789341] [],.ask 4 [0x4285ce04d,0x12d39e5,0x256789b34,0x43e85901d,0x14b3589,0x60ba1c3894] [],.ask 4 [0x4285ce04d,0x25789ab34,0x1473589,0xb25d3ce,0x1abc389,0x55689b341] [],.ask 4 [0x4285ce04d,0x1672389,0x65cd32e,0x1473589,0x25689ab34] [],.ask 4 [0x4285ce04d,0x1de3859,0x75d923e,0x256789a34,0x75cd32e,0x1473589] [],.ask 4 [0x4285ce04d,0x256789b34,0x75cd32e,0x1473589,0x1672389,0x556789341] [],.miss 0xf543e10,.ask 4 [0x4285ce04d,0x1de3859,0x43de859,0x25678ab34,0xb25d3ce,0xb5d89e3] [],.ask 4 [0x4285ce04d,0x67a2389,0xa25d3ce,0x4673289,0x60762389a4] []],.miss 0xfbd43c1,.miss 0xf5d43c1]

set_option maxHeartbeats 8000000 in
private theorem st18 :
  verify false (liveSeeds 7) 9 (extend (seedRowsMissed [1,1,4,4,5,5]) 12 970) 13 sc18 = true := by decide +kernel

private def r7Cert1 : Cert :=
  .ask 3 [0x256789b34,0x25679ab34,0x1467289,0x60761239b4,0x55789b341,0x709830167b,0x70983017ab,0x12384567,0x6076123894,0x556789341,0x7da9876341,0x7dba876341,0x5569ab341,0x7dba986341,0x7eba987634] [.ask 12 [0x67a2389,0x1467ab3,0x25678ab34,0x70b973c68a,0x467c829,0x1672389,0x4071238ab4] [], .ask 12 [0x1467ab3,0x67a2389,0x25678ab34,0x14672c9,0x1672389,0x4071238ab4] [], sc10, .ask 4 [0x256789b34,0x25789ab34,0x1672389,0x607612389b,0x123b4567,0x55678b341,0x60761238ab,0x5579ab341,0x556789341,0x60980147b3,0x6098014673,0x7da9876341,0x7dba876341,0x7dba976341,0x7dba986341,0x7eba987634,0x404129bc67] [.miss 0xf96c340,.miss 0xf96c340,.miss 0xf78d432,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf1c6d43,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf7d4321,.miss 0xf96c340,.ask 4 [0x12d39c5,0x43d2c95,0x43c85901d,0x25679ab34,0x5567ab341,0x1463589,0x7da9876341,0x7dba986341] [.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340],.miss 0xf96c340,.ask 4 [0x12d39c5,0x43d2c95,0x256789a34,0x55678a341,0x5578ab341,0x1672389,0x7da9876341,0x55678b341,0x7db9876341,0x7dba976341,0x7dba986341] [.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340],.miss 0xf96c340], sc11, sc12, .ask 4 [0x256789b34,0x25689ab34,0x1672389,0x55678b341,0x607612389b,0x123b4567,0x55679b341,0x60971c36ab,0x40612389ab,0x556789341,0x60980147b3,0x5578ab341,0x60971c368a,0x6098014673,0x7da9876341,0x7dba876341,0x5569ab341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634,0x1c3b4579] [.miss 0xf68d432,.miss 0xf68d432,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.ask 1 [0x473d52c,0x43d2c95,0x1472cd9,0x619734d6b1,0x5578ab341,0x1467289,0x7da9876341,0x7dba976341,0x7dba987341,0x619734d681,0x619734d8b1,0x619734dab1,0x556789341] [],.miss 0xf943c10,.miss 0xf943c10,.ask 4 [0x75d923c,0x43d2c95,0x1c385d9,0x25689ab34,0x60973c68ab,0x60971c36ab,0x1463589,0x7da9876341,0x7dba976341,0x7dba987341,0x7eba987634] [.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10],.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf6d4321,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf5d43c1,.miss 0xf943c10,.ask 4 [0x75d923c,0x43d2c95,0x1cd3859,0x25689ab34,0x60973c68ab,0x60971c36ab,0x1463589,0x7da9876341,0x7dba976341,0x7dba987341,0x7eba987634] [.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10],.miss 0xf943c10,.ask 4 [0x75d923c,0x43d2c95,0x25678ab34,0x60973c68ab,0x60761238ab,0x1672389,0x60971c368a,0x7da9876341,0x60980146b3,0x7db9876341,0x7dba976341,0x7dba987341,0x7eba987634] [.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10],.miss 0xf943c10], sc13, .miss 0xf543c10, sc17, sc18]

set_option maxHeartbeats 16000000 in
private theorem r7_1_ok :
  verify false (liveSeeds 7) 10 (seedRowsMissed [1,1,4,4,5,5]) 12 r7Cert1 = true := by
  refine verify_ask_split (surv := [1352,3400,3912,3528,1992,3850,3402,1866,3274,1482,970]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [1,1,4,4,5,5]) 12 1352) 13 (.ask 12 [0x67a2389,0x1467ab3,0x25678ab34,0x70b973c68a,0x467c829,0x1672389,0x4071238ab4] []) = true), (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [1,1,4,4,5,5]) 12 3400) 13 (.ask 12 [0x1467ab3,0x67a2389,0x25678ab34,0x14672c9,0x1672389,0x4071238ab4] []) = true), st10, (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [1,1,4,4,5,5]) 12 3528) 13 (.ask 4 [0x256789b34,0x25789ab34,0x1672389,0x607612389b,0x123b4567,0x55678b341,0x60761238ab,0x5579ab341,0x556789341,0x60980147b3,0x6098014673,0x7da9876341,0x7dba876341,0x7dba976341,0x7dba986341,0x7eba987634,0x404129bc67] [.miss 0xf96c340,.miss 0xf96c340,.miss 0xf78d432,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf1c6d43,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf7d4321,.miss 0xf96c340,.ask 4 [0x12d39c5,0x43d2c95,0x43c85901d,0x25679ab34,0x5567ab341,0x1463589,0x7da9876341,0x7dba986341] [.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340],.miss 0xf96c340,.ask 4 [0x12d39c5,0x43d2c95,0x256789a34,0x55678a341,0x5578ab341,0x1672389,0x7da9876341,0x55678b341,0x7db9876341,0x7dba976341,0x7dba986341] [.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340,.miss 0xf96c340],.miss 0xf96c340]) = true), st11, st12, (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [1,1,4,4,5,5]) 12 3402) 13 (.ask 4 [0x256789b34,0x25689ab34,0x1672389,0x55678b341,0x607612389b,0x123b4567,0x55679b341,0x60971c36ab,0x40612389ab,0x556789341,0x60980147b3,0x5578ab341,0x60971c368a,0x6098014673,0x7da9876341,0x7dba876341,0x5569ab341,0x7dba976341,0x7dba986341,0x7dba987341,0x7eba987634,0x1c3b4579] [.miss 0xf68d432,.miss 0xf68d432,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.ask 1 [0x473d52c,0x43d2c95,0x1472cd9,0x619734d6b1,0x5578ab341,0x1467289,0x7da9876341,0x7dba976341,0x7dba987341,0x619734d681,0x619734d8b1,0x619734dab1,0x556789341] [],.miss 0xf943c10,.miss 0xf943c10,.ask 4 [0x75d923c,0x43d2c95,0x1c385d9,0x25689ab34,0x60973c68ab,0x60971c36ab,0x1463589,0x7da9876341,0x7dba976341,0x7dba987341,0x7eba987634] [.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10],.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf6d4321,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf5d43c1,.miss 0xf943c10,.ask 4 [0x75d923c,0x43d2c95,0x1cd3859,0x25689ab34,0x60973c68ab,0x60971c36ab,0x1463589,0x7da9876341,0x7dba976341,0x7dba987341,0x7eba987634] [.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10],.miss 0xf943c10,.ask 4 [0x75d923c,0x43d2c95,0x25678ab34,0x60973c68ab,0x60761238ab,0x1672389,0x60971c368a,0x7da9876341,0x60980146b3,0x7db9876341,0x7dba976341,0x7dba987341,0x7eba987634] [.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10,.miss 0xf943c10],.miss 0xf943c10]) = true), st13, (by decide +kernel : verify false (liveSeeds 7) 9 (extend (seedRowsMissed [1,1,4,4,5,5]) 12 3274) 13 (.miss 0xf543c10) = true), st17, st18⟩

private def roundCerts7 : List (List ℕ × Cert) := [
  ([0,1,4,5,5,5], r7Cert0),
  ([1,1,4,4,5,5], r7Cert1)
]

private def sc19 : Cert :=
  .ask 4 [0x156a378,0x407012569a,0x606504389a,0x1456378,0x608701456a,0x608701269a,0x7e98765204,0x606504378a,0x7ea9765204,0x7ea9875204] [.miss 0xf84c210,.ask 0 [0x156a3478,0x41523789a0,0x608701469a,0x1456378,0x606504378a,0x61652389a0,0x7e98765204,0x608701456a,0x7ea9765204,0x7ea9875204] [.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.ask 0 [0x123bd478,0x8347815bd,0x608701469a,0x156a3478,0x606504329a,0x1256378,0x7e98765204,0x608701456a,0x7ea9875204] [.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf6e2340,.ask 4 [0x14bde3c,0xe56739a,0x1569378] []],.ask 0 [0x16bd7348,0x1a3b478d,0x3489ad56,0x6087014269,0x1456378,0x6165237890,0x6087014569,0x7e98765204,0x608701456a,0x7ea8765204,0x156a3478,0x606504329a,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x608701469a] [.ask 4 [0x14bde3c,0x4e35629,0x1256378,0x1456378] [],.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.ask 4 [0x14bde3c,0x4b2569a,0x1256378,0x407012569a,0x4e35679,0x1456378] [],.ask 8 [0x14bde3c,0x14bde38,0x408012569a,0x1256378] [],.ask 4 [0x14bde3c,0x4e3569a,0x4b35678,0x1256378] []],.ask 4 [0x156a378,0xd56739a,0x404129ad78,0x608701256a,0x60a90d2678,0x608701269a,0x1456378,0x606504328a,0x60a90d2568,0x7e98765204,0x606504378a,0x7ea9765204,0x606504389a,0x7ea9875204,0x7ea9876504,0xd56839a] [.miss 0xf84e510,.ask 6 [0x14bd3ce,0x406234789a,0x1bd73ce,0x606204e789,0x12563478] [],.miss 0xf84e510,.miss 0xfad5e40,.ask 5 [0x14bd3ce,0x405234789a,0x1bd73ce,0x15bd73ce] [],.miss 0xf84e210,.miss 0xf84e210,.miss 0xfad2e40,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf9d2e40]],.miss 0xf74c210,.miss 0xf84c210,.miss 0xf84c210,.miss 0xf84c210,.ask 0 [0x15693478,0x169ac478,0x61653789a0,0x6087014259,0x1456378,0x608701469a,0x4162c57890,0x156ac478,0x61652389a0,0x61a65c7890,0x6087014269,0x6087014569,0x7e98765204,0x608701456a,0x7ea8765204,0x7ea9765204,0x608701459a,0x7ea9875204,0x7ea9876204] [.miss 0xf6d7340,.ask 4 [0x1569378,0xd68ac29,0x407012569a,0x60920d5678,0x608701569a,0x1456378,0x6065043789,0x6087012569,0x60a604c289,0x60920d568a,0x7e98765204,0x7ea8765204,0x606504378a,0x606504329a,0x7ea9765204,0x606504389a,0x7ea9875204,0x7ea9876204,0x60a604c589] [.miss 0xf2d5e40,.ask 6 [0x14bd3ce,0x1bd73ce,0x406234789a,0x16bd73ce,0x12563478] [],.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9d6e40,.ask 0 [0x14bd3ce,0x14d2978] [],.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9d5e40,.ask 6 [0x14bd3ce,0x1bd73ce,0x14d2978,0x406043278a,0x60a604c278] [],.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9d5e40],.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.ask 0 [0x1a3bd478,0x14bd378,0x84c781abd,0x6087014259,0x608701469a,0x6087014269,0x6087014569,0x7e98765204,0x608701456a,0x7ea8765204,0x606504329a,0x608701459a,0x7ea9875204,0x7ea9876204] [.ask 4 [0x14bde3c,0xe567329,0x1256378] [],.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xfae2c40],.ask 0 [0x193b478d,0x16bd7348,0x1abd7c48,0x15bd7348,0x608712569a,0x1456378,0x6087014256,0x6087014259,0x6087014269,0x6087014569,0x7e98765204,0x608701425a,0x608701426a,0x608701456a,0x7ea8765204,0x606504329a,0x7ea9765204,0x7ea9865204,0x608701459a,0x7ea9875204,0x608701469a,0x7ea9876204,0x7ea9876504] [.miss 0xf5e7340,.miss 0xf6e7340,.ask 4 [0x14bde3c,0x4b2569a,0x1256378,0x407012569a,0x4e35627] [],.ask 8 [0x14bde3c,0x14bde38,0x408012569a,0x1256378] [],.ask 4 [0x14bde3c,0x4e35629,0x4b35678,0x1256378] [],.miss 0xfae5c40,.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xfae2c40],.miss 0xfad2c40,.miss 0xfad2c40],.miss 0xf74c210,.miss 0xf84c210,.ask 0 [0x156a3478,0x169ac478,0x608701426a,0x61652378a0,0x61a92c5680,0x1456378,0x61652389a0,0x608701456a,0x61a92c6780,0x7e98765204,0x7ea9765204,0x41523789a0,0x7ea9875204,0x608701469a,0x7ea9876504] [.miss 0xf6d7340,.miss 0xf6d7340,.ask 0 [0x16bd7348,0x12bc478d,0x19bd7c48,0x608701426a,0x129ac78,0x608701456a,0x1abd7c48,0x6087014256,0x7e98765204,0x606504329a,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x608701469a,0x7ea9876504] [.miss 0xf6e7340,.miss 0xfae5c40,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf9e2c40],.miss 0xfad5c40,.miss 0xf5d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.ask 0 [0x193bd478,0x84c7819bd,0x14bd378,0x608701426a,0x608701456a,0x6087014256,0x7e98765204,0x606504329a,0x7ea9875204,0x608701469a,0x7ea9876504] [.miss 0xf6e7340,.miss 0xfae5c40,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf9e2c40],.miss 0xfad2c40,.miss 0xf9d2c40]]

set_option maxHeartbeats 8000000 in
private theorem st19 :
  verify true [] 9 (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 1637) 12 sc19 = true := by decide +kernel

private def sc21 : Cert :=
  .ask 0 [0x15693478,0x41523789a0,0x3489ab56,0x61653789a0,0x6087014269,0x1456378,0x6065043279,0x156a3478,0x61652389a0,0x60a804b679,0x6087014569,0x7e98765204,0x608701456a,0x7ea8765204,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x608701469a,0x60a804b567] [.miss 0xf6d7340,.ask 4 [0x1569378,0x4042b69d8a,0xb56738a,0x608701269a,0x404129ad78,0x60a80b5679,0x60920d678a,0x1456378,0x60920d568a,0x6065043279,0x6065043289,0x7e98765204,0x6065043789,0x7ea8765204,0x7ea9765204,0x606504379a,0x408012569a,0x7ea9865204,0x606504389a,0x7ea9875204] [.miss 0xf2d5e40,.ask 5 [0x14bd3ce,0x16bd83ce,0x405234789a,0x1bd83ce,0x14563ce] [],.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9d5e40,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40],.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.ask 0 [0x16bd7348,0x1a3d478b,0x3489ab56,0x6087014269,0x1456378,0x6165237890,0x6087014569,0x7e98765204,0x608701456a,0x7ea8765204,0x156a3478,0x606504329a,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x608701469a] [.ask 4 [0x14bde3c,0x4e35629,0x1256378,0x1456378] [],.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.ask 4 [0x14bde3c,0xb56738a,0x1569378,0x408012569a,0x1456378] [],.ask 8 [0x14bde3c,0x14bde38,0x408012569a,0x1256378] [],.ask 4 [0x14bde3c,0x4e3569a,0x4d35678,0x1256378] []],.ask 4 [0x40419abd78,0x1256378,0xb56938a,0x608701269a,0x60a80b2567,0xb56738a,0x60970d568a,0x4d35679,0x6065043278,0x6087012569,0x60a80b2679,0x60970d268a,0x6065043289,0x7e98765204,0x6065043789,0x606504327a,0x7ea8765204,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x7ea9876504] [.miss 0xf74e510,.miss 0xf84e510,.ask 6 [0x14bd3ce,0x15bde43c,0x4064e5789a,0x1bd73ce,0x156e73c,0x406234789a] [],.miss 0xf74e510,.miss 0xf84e510,.miss 0xf9d5e40,.miss 0xfab5e40,.ask 5 [0x14bd3ce,0x16bd73ce,0x405234789a,0x1bd73ce,0x14563ce] [],.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9d2e40,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40],.ask 0 [0x1a3478bd,0x14bda78,0x6087014269,0x15693478,0x6165237890,0x6087014569,0x60a804b679,0x60a704d689,0x7e98765204,0x608701456a,0x7ea8765204,0x606504329a,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x608701469a,0x60a804b567,0x60a704d568] [.ask 4 [0x14bde3c,0x4e35629,0x432789a,0x1256378] [],.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf6e2340,.ask 4 [0x14bde3c,0xb56738a,0x1034c15bde,0x156a378,0xd56837a] [],.ask 4 [0x14bde3c,0xd56837a,0x1034c15bde,0x156a378,0xb56738a] [],.ask 4 [0x14bde3c,0x156a378,0x1034c15bde,0x1456378,0x4e3569a] []],.ask 4 [0x1256378,0xb56938a,0xd567389,0x608701269a,0x606523789a,0x60980d2567,0x408012569a,0x60a80b5679,0x1456378,0x6065043278,0x60980d267a,0x6065043279,0x6065043289,0x7e98765204,0x6065043789,0x606504328a,0x608701256a,0x156a378,0x7ea8765204,0x606504378a,0x7ea9765204,0x606504379a,0x7ea9865204,0x606504389a,0x7ea9875204,0x7ea9876504,0xb25638a,0xd256389] [.miss 0xf84e510,.ask 6 [0x14bd3ce,0x838ce16bd,0x406043789a,0x406234789a,0x606204e578,0x15bde43c,0x1456378] [],.miss 0xf74e510,.miss 0xf84e510,.miss 0xf9d5e40,.miss 0xfab5e40,.miss 0xf84e210,.ask 8 [0x14bd3ce,0x838ce15bd,0x12563ce,0x1256378] [],.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9d2e40,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40],.ask 0 [0x16abd348,0x1a3478bd,0x15693478,0x60a804b269,0x1456378,0x6165237890,0x6087014569,0x7e98765204,0x7ea8765204,0x156a3478,0x606504329a,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x60a804b567,0x60a804b679] [.ask 4 [0x14bde3c,0x4e35629,0x432789a,0x1256378] [],.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.ask 4 [0x14bde3c,0x4e35679,0x4d3568a,0xb25638a] [],.ask 8 [0x14bde3c,0x14bde38,0x4080b25679,0xb25638a] [],.ask 4 [0x14bde3c,0x156a378,0xb56938a,0x408012569a,0x4b3568a] []],.ask 4 [0x40419ab7d8,0xb25638a,0x1569378,0x608701256a,0x60a80b2679,0x156a378,0x60a90d5678,0x4d3569a,0x6065043278,0x608701269a,0x60a80b2569,0x6065043289,0x7e98765204,0x6065043789,0x606504327a,0x606504328a,0x7ea8765204,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x7ea9876504,0x60a904d268] [.miss 0xf74e510,.miss 0xf84e510,.ask 6 [0x14bd3ce,0x15bde43c,0x4064e5789a,0x1bd83ce,0x156e83c,0x406234789a] [],.miss 0xf74e510,.miss 0xf84e510,.miss 0xf9d5e40,.miss 0xfab5e40,.ask 5 [0x14bd3ce,0x16bd83ce,0x405234789a,0x1bd83ce,0x14563ce] [],.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9d2e40,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40]]

set_option maxHeartbeats 8000000 in
private theorem st21 :
  verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1940) 13 sc21 = true := by decide +kernel

private def sc22 : Cert :=
  .ask 0 [0x12563478,0x169ac478,0x61653789a0,0x3489ab56,0x61962c5780,0x608712569a,0x1569c478,0x61652379a0,0x61962c58a0,0x41623789a0,0x60a804b267,0x60a804b259,0x2bc6948a,0x1256378,0x6087014256,0x6065043289,0x6087014269,0x6087014569,0x7e98765204,0x608701426a,0x608701456a,0x7ea8765204,0x156a3478,0x7ea9765204,0x7ea9865204,0x608701459a,0x7ea9875204,0x608701469a,0x7ea9876204,0x7ea9876504,0x60a804b567,0x60a804b579,0x60a804b679,0x61962c57a0] [.miss 0xf5d7340,.miss 0xf5d7340,.miss 0xf6d8340,.miss 0xf6d7340,.miss 0xf6d7340,.ask 4 [0x40412abd78,0x1569378,0xb25638a,0x608701256a,0x60a80b5679,0xb679c8a,0x60720d689a,0x608701259a,0x60a80b2679,0x4d35627,0x60720d5689,0x6065043278,0x6065043289,0x7e98765204,0x6065043789,0x156a378,0x7ea8765204,0x7ea9765204,0x606504379a,0x7ea9865204,0x7ea9875204,0x7ea9876204,0x7ea9876504,0x60a804b257,0x609604c258,0x1269c78,0x609604c578,0x609604c57a,0x609604c58a] [.miss 0xf84e610,.miss 0xf2d6e40,.miss 0xf84e510,.miss 0xf2d5e40,.miss 0xf74e510,.miss 0xf84e510,.miss 0xf2d5e40,.miss 0xfab5e40,.ask 6 [0x14bd3ce,0x15bcd43e,0x406234789a,0x1bd73ce,0x156c73e] [],.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.ask 0 [0x14bd3ce,0x4bd278a] [],.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.ask 6 [0x14bd3ce,0x193bd4ce,0x406043789a,0x406234789a,0x1bd73ce,0x60a804b279] [],.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40],.ask 4 [0x1256378,0xb56938a,0xd679c28,0x608701569a,0x60a80b2567,0x156a378,0x606523789a,0x60820d5679,0x608701259a,0x408012569a,0x608701269a,0xb25638a,0x609604c27a,0x60820d567a,0x1456378,0x6065043278,0x6065043279,0x6065043289,0x1569378,0x7e98765204,0x6065043789,0x606504328a,0x7ea8765204,0x606504378a,0x7ea9765204,0x606504379a,0x7ea9865204,0x606504389a,0x7ea9875204,0x7ea9876204,0x7ea9876504,0x609604c258,0x609604c578,0x609604c58a,0xd569328] [.miss 0xf2d6e40,.miss 0xf74e510,.miss 0xf84e510,.miss 0xf2d5e40,.miss 0xf74e510,.miss 0xf84e510,.miss 0xf2d5e40,.miss 0xfab5e40,.miss 0xf84e210,.ask 6 [0x14bd3ce,0x838ce16bd,0x406043789a,0x406234789a,0x609604c78a,0x156c83e,0x15bcd43e] [],.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.ask 8 [0x14bd3ce,0x43ce956,0x15bcd43e,0x15bcd83e,0x4080142569] [],.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf84e210,.ask 6 [0x14bd3ce,0x838ce16bd,0x406043789a,0x193bd4ce,0x406234789a,0x16938ce] [],.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40],.miss 0xf9d5c40,.ask 4 [0x40412ab7d8,0xb56938a,0x1256378,0x608701569a,0x60a80b2567,0x169ac78,0x60a20d6789,0x608701259a,0x4d3562a,0x60a20d5789,0x608701269a,0x6065043278,0x6065043279,0x6065043289,0x7e98765204,0x156a378,0x7ea8765204,0x7ea9765204,0x606504379a,0x7ea9865204,0x606504389a,0x7ea9875204,0x7ea9876204,0x7ea9876504,0x609604c258,0x1269c78,0x609604c57a,0x609604c58a,0x60a204d568] [.miss 0xf84e610,.miss 0xf2d6e40,.miss 0xf84e510,.miss 0xf2d5e40,.miss 0xf74e510,.miss 0xf84e510,.miss 0xf2d5e40,.miss 0xfab5e40,.ask 6 [0x14bd3ce,0x15bcd43e,0x406234789a,0x1bd83ce,0x156c83e] [],.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.ask 0 [0x14bd3ce,0x14d2a78] [],.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.ask 6 [0x14bd3ce,0x193bd4ce,0x406043789a,0x406234789a,0x1bd83ce,0x60a204d689] [],.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40],.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.ask 0 [0x1a3d478b,0x16bd7348,0x19bd7c48,0x15bd7348,0x608712569a,0x1456378,0x6087014256,0x6087014259,0x6087014269,0x6087014569,0x7e98765204,0x608701425a,0x608701426a,0x608701456a,0x7ea8765204,0x606504329a,0x7ea9765204,0x7ea9865204,0x608701459a,0x7ea9875204,0x608701469a,0x7ea9876204,0x7ea9876504] [.miss 0xf5e7340,.miss 0xf6e7340,.ask 4 [0x14bde3c,0xb56738a,0x1256378,0x408012569a,0x1456378] [],.ask 8 [0x14bde3c,0x14bde38,0x408012569a,0x1256378] [],.miss 0xf9e5c40,.ask 4 [0x14bde3c,0x4e3562a,0x4d35678,0x1256378] [],.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf9e2c40],.miss 0xf9d2c40,.ask 0 [0x1a3478bd,0x14bda78,0x608712569a,0x12563478,0x60a804b279,0x60a704d289,0x6087014256,0x15693478,0x61962c5780,0x6087014259,0x6087014269,0x6087014569,0x7e98765204,0x608701425a,0x608701426a,0x608701456a,0x7ea8765204,0x606504329a,0x7ea9765204,0x7ea9865204,0x608701459a,0x7ea9875204,0x608701469a,0x7ea9876204,0x7ea9876504,0x60a804b267,0x60a804b567,0x60a804b579,0x60a804b679,0x60a704d268,0x60a704d568,0x60a704d589,0x60a704d689] [.miss 0xf5e7340,.miss 0xf6e7340,.ask 4 [0x14bde3c,0xb56738a,0x1034c16bde,0x156a378,0xd56837a] [],.ask 4 [0x14bde3c,0xd56837a,0x1034c16bde,0x156a378,0xb56738a] [],.miss 0xf9e5c40,.ask 4 [0x14bde3c,0x156a378,0x1034c16bde,0x1456378,0x4e3562a] [],.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf9e2c40,.miss 0xf9e2c40,.miss 0xf9e2c40],.miss 0xf9d2c40,.ask 0 [0x1a3478bd,0x16abd348,0x19abdc48,0x15abd348,0x60a82b5679,0x1456378,0x60a804b256,0x6065043279,0x6087014259,0x6087014269,0x6087014569,0x7e98765204,0x7ea8765204,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x7ea9876204,0x7ea9876504,0x60a804b257,0x60a804b267,0x60a804b567,0x60a804b579,0x60a804b679] [.miss 0xf5e7340,.miss 0xf6e7340,.ask 4 [0x14bde3c,0x4e35627,0x4d3568a,0xb25638a] [],.ask 8 [0x14bde3c,0x14bde38,0x4080b25679,0xb25638a] [],.miss 0xf9e5c40,.ask 4 [0x14bde3c,0x156a378,0xb25638a,0x408012569a,0x4b3568a] [],.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf9e2c40],.miss 0xf9d2c40]

set_option maxHeartbeats 8000000 in
private theorem st22 :
  verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1460) 13 sc22 = true := by decide +kernel

private def sc20 : Cert :=
  .ask 4 [0x1569378,0xb56938a,0x608701569a,0x6065043279,0x1456378,0x606504389a,0x4080b25679,0xb56738a,0x608701269a,0x60a80b5679,0x6065043289,0x7e98765204,0x6065043789,0x7ea8765204,0x606504378a,0x7ea9765204,0x606504379a,0x7ea9865204,0x7ea9875204] [.miss 0xf84c510, .ask 0 [0x15693478,0x2b69c48a,0x61652389a0,0x4395c67820,0x1456378,0x6087014569,0x61653789a0,0x41523789a0,0x60a804b269,0x4395c67a20,0x6065043279,0x7e98765204,0x7ea8765204,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x608701469a,0x60a804b679,0x609204c68a] [.miss 0xf2d5c40,.miss 0xf5d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.ask 0 [0x16bd7348,0x1acd478b,0x12bd7c48,0x6087014269,0x1429c78,0x6087014569,0x19bd7c48,0x7e98765204,0x608701456a,0x7ea8765204,0x606504329a,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x608701469a] [.miss 0xf2e5c40,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf9e5c40],.miss 0xf9d5c40,.ask 0 [0x1a3478bd,0x14bda78,0x12379c560,0x608701469a,0x12389c560,0x6165237890,0x4395c67820,0x6087014269,0x6087014569,0x7e98765204,0x608701456a,0x7ea8765204,0x606504329a,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x60a804b679,0x60a704d689] [.miss 0xf2e5c40,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf9e5c40,.miss 0xf9e5c40,.miss 0xf9e5c40],.miss 0xf9d5c40,.ask 0 [0x16abd348,0x1ac478bd,0x12abdc48,0x60a804b269,0x1429c78,0x60a804b567,0x19abdc48,0x6065043279,0x6087014569,0x7e98765204,0x7ea8765204,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x60a804b679] [.miss 0xf2e5c40,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf9e5c40],.miss 0xf9d5c40], .miss 0xf84c210, sc21, .miss 0xf74c210, .miss 0xf74c210, .miss 0xf74c210, .miss 0xf74c210, .miss 0xf84c210, .miss 0xf84c210, .miss 0xf84c210, sc22, .miss 0xfab2c40, .miss 0xf74c210, .miss 0xf74c210, .miss 0xf74c210, .miss 0xf84c210, .miss 0xf84c210, .miss 0xfab2c40]

set_option maxHeartbeats 16000000 in
private theorem st20 :
  verify true [] 9 (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 sc20 = true := by
  refine verify_ask_split (surv := [1200,1520,1684,1940,1588,308,820,1844,1204,692,1716,1460,948,1652,1396,884,1268,756,500]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1200) 13 (.miss 0xf84c510) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1520) 13 (.ask 0 [0x15693478,0x2b69c48a,0x61652389a0,0x4395c67820,0x1456378,0x6087014569,0x61653789a0,0x41523789a0,0x60a804b269,0x4395c67a20,0x6065043279,0x7e98765204,0x7ea8765204,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x608701469a,0x60a804b679,0x609204c68a] [.miss 0xf2d5c40,.miss 0xf5d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.ask 0 [0x16bd7348,0x1acd478b,0x12bd7c48,0x6087014269,0x1429c78,0x6087014569,0x19bd7c48,0x7e98765204,0x608701456a,0x7ea8765204,0x606504329a,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x608701469a] [.miss 0xf2e5c40,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf9e5c40],.miss 0xf9d5c40,.ask 0 [0x1a3478bd,0x14bda78,0x12379c560,0x608701469a,0x12389c560,0x6165237890,0x4395c67820,0x6087014269,0x6087014569,0x7e98765204,0x608701456a,0x7ea8765204,0x606504329a,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x60a804b679,0x60a704d689] [.miss 0xf2e5c40,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf9e5c40,.miss 0xf9e5c40,.miss 0xf9e5c40],.miss 0xf9d5c40,.ask 0 [0x16abd348,0x1ac478bd,0x12abdc48,0x60a804b269,0x1429c78,0x60a804b567,0x19abdc48,0x6065043279,0x6087014569,0x7e98765204,0x7ea8765204,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x60a804b679] [.miss 0xf2e5c40,.miss 0xf5e2340,.miss 0xf6e2340,.miss 0xf6e2340,.miss 0xf9e5c40],.miss 0xf9d5c40]) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1684) 13 (.miss 0xf84c210) = true), st21, (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1588) 13 (.miss 0xf74c210) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 308) 13 (.miss 0xf74c210) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 820) 13 (.miss 0xf74c210) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1844) 13 (.miss 0xf74c210) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1204) 13 (.miss 0xf84c210) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 692) 13 (.miss 0xf84c210) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1716) 13 (.miss 0xf84c210) = true), st22, (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 948) 13 (.miss 0xfab2c40) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1652) 13 (.miss 0xf74c210) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1396) 13 (.miss 0xf74c210) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 884) 13 (.miss 0xf74c210) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 1268) 13 (.miss 0xf84c210) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 756) 13 (.miss 0xf84c210) = true), (by decide +kernel : verify true [] 8 (extend (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 741) 12 500) 13 (.miss 0xfab2c40) = true)⟩

private def sc23 : Cert :=
  .ask 4 [0x156a378,0xb56839a,0x606504328a,0x608701256a,0x60a90b2678,0x1456378,0x608701269a,0x606504378a,0x60a90b2568,0x7e98765204,0x407012569a,0x7ea9765204,0x606504389a,0x7ea9875204,0x7ea9876504] [.miss 0xf84c510,.ask 0 [0x156a3478,0x2b68c49a,0x12563478,0x61652389a0,0x2b56c49a,0x4365c78a20,0x14b9a78,0x6087014256,0x6065043278,0x7e98765204,0x608701425a,0x608701426a,0x608701456a,0x7ea9765204,0x608701459a,0x7ea9875204,0x608701469a,0x7ea9876204,0x7ea9876504,0x60a904b258,0x60a904b268,0x60a904b568,0x60a904b678] [.miss 0xf5d7340,.miss 0xf5d7340,.miss 0xf6d7340,.miss 0xf2d5c40,.miss 0xf2d5c40,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf5d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.ask 4 [0x156a378,0xb268c9a,0x608701256a,0x60a90b5678,0x407012569a,0x1456378,0x606504378a,0x608701259a,0x60a90b2568,0x606204c58a,0x6065043278,0x7e98765204,0x606504328a,0x7ea9765204,0x606504389a,0x7ea9875204,0x608701269a,0x7ea9876204,0x7ea9876504] [.miss 0xf84e610,.ask 0 [0x14bd3ce,0x14b9a78] [],.ask 6 [0x14bd3ce,0x123bd4ce,0x4064c5789a] [],.miss 0xf84e510,.miss 0xfab5e40,.ask 6 [0x14bd3ce,0x406234789a,0x1bd73ce,0x606204c789,0x12563478] [],.miss 0xf84e210,.miss 0xfab2e40,.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf9b2e40],.ask 4 [0x40419ad7b8,0xd25638a,0x1569378,0x608701256a,0x60a90b5678,0x126ac78,0x60a80d2569,0x4b3569a,0x60a90b2578,0x60a80d2679,0x608701259a,0x6065043289,0x7e98765204,0x6065043789,0x606504327a,0x606504328a,0x156a378,0x7ea8765204,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x608701269a,0x7ea9876204,0x7ea9876504,0x60a904b268,0x606204c579,0x606204c589,0x1269c78,0x606204c57a,0x606204c58a] [.miss 0xf74e610,.miss 0xf84e610,.ask 0 [0x14bd3ce,0x14b9a78] [],.ask 6 [0x14bd3ce,0x123bd4ce,0x4064c5789a] [],.miss 0xf74e510,.miss 0xf84e510,.miss 0xf9b5e40,.miss 0xfab5e40,.ask 6 [0x14bd3ce,0x15bcd43e,0x4064c5789a,0x1bd83ce,0x156c83e,0x406234789a] [],.miss 0xf74e210,.miss 0xf84e210,.miss 0xf9b2e40,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9b2e40,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9b2e40],.ask 4 [0x156a378,0xb268c9a,0x608701256a,0x4090b25678,0x606504378a,0x407012569a,0x60a90b2568,0x608701259a,0x60a90b2578,0x606204c58a,0x1456378,0x7e98765204,0x606504328a,0x7ea9765204,0x606504389a,0x7ea9875204,0x608701269a,0x7ea9876204,0x7ea9876504,0x60a90b2678] [.miss 0xf84e610,.ask 0 [0x14bd3ce,0x14b9a78] [],.ask 6 [0x14bd3ce,0x123bd4ce,0x4064c5789a] [],.miss 0xf84e510,.miss 0xfab5e40,.ask 6 [0x14bd3ce,0x406234789a,0x1bd93ce,0x606204c79a,0x12563478] [],.miss 0xf84e210,.miss 0xfab2e40,.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf9b2e40]],.miss 0xf84c510,.miss 0xfab5c40,.ask 0 [0x156a3478,0x41523789a0,0x23b49a56,0x12563478,0x61652378a0,0x6087014256,0x606504329a,0x1256378,0x7e98765204,0x608701426a,0x608701456a,0x7ea9765204,0x61652389a0,0x7ea9875204,0x608701469a,0x7ea9876504,0x60a904b268,0x60a904b568,0x3489ab56,0x60a904b678] [.miss 0xf6d7340,.miss 0xf6d7340,.ask 4 [0x156a378,0x4042b68d9a,0x404129ab78,0x60a90b2678,0x608701269a,0x60820d567a,0x1456378,0x60a90b2568,0x4b3569a,0x7e98765204,0x606504327a,0x606504328a,0x606504378a,0x7ea9765204,0x606504379a,0x7ea9865204,0x606504389a,0x7ea9875204,0x7ea9876504] [.miss 0xf74e510,.miss 0xf2d5e40,.miss 0xf74e510,.miss 0xf84e510,.miss 0xfab5e40,.ask 5 [0x14bd3ce,0x16bd83ce,0x405234789a,0x1bd83ce,0x14563ce] [],.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf9b2e40],.ask 4 [0x156a378,0xb25639a,0x404126ad78,0x608701269a,0x60a90b2678,0x4d3562a,0x60a20d5689,0x6065043289,0x6065043789,0x608701256a,0xb56839a,0x7e98765204,0x606504328a,0x7ea8765204,0x606504378a,0x7ea9765204,0x606504389a,0x7ea9875204,0x7ea9876504] [.miss 0xf84e510,.miss 0xf2d5e40,.miss 0xf84e510,.miss 0xf9b5e40,.miss 0xfab5e40,.ask 5 [0x14bd3ce,0x16abd3ce,0x405234789a,0x1bda3ce,0x14563ce] [],.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9b2e40,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9b2e40],.miss 0xf5d2340,.miss 0xf6d2340,.miss 0xf6d2340,.miss 0xf6d2340,.ask 4 [0x156a378,0xb56739a,0x404129ab78,0x608701256a,0x60a90b2678,0x608701269a,0x1456378,0x606504328a,0x60a90b2568,0x7e98765204,0x606504378a,0x7ea9765204,0x606504389a,0x7ea9875204,0x7ea9876504,0xb56839a] [.miss 0xf84e510,.ask 6 [0x14bd3ce,0x406234789a,0x1bd73ce,0x606204e789,0x12563478] [],.miss 0xf84e510,.miss 0xfab5e40,.ask 5 [0x14bd3ce,0x405234789a,0x1bd73ce,0x15bd73ce] [],.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf9b2e40],.ask 4 [0x40419ad7b8,0xd25638a,0x1569378,0x608701256a,0x60a90b2678,0x156a378,0x60a80d5679,0x608701269a,0x4b3569a,0x6065043279,0x60a90b2568,0x6065043289,0x7e98765204,0x6065043789,0x606504327a,0x606504328a,0x7ea8765204,0x7ea9765204,0x7ea9865204,0x7ea9875204,0x7ea9876504] [.miss 0xf74e510,.miss 0xf84e510,.ask 6 [0x14bd3ce,0x15bde43c,0x4064e5789a,0x1bd83ce,0x156e83c,0x406234789a] [],.miss 0xf74e510,.miss 0xf84e510,.miss 0xf9b5e40,.miss 0xfab5e40,.ask 5 [0x14bd3ce,0x16bd83ce,0x405234789a,0x1bd83ce,0x14563ce] [],.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9b2e40,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf84e210,.miss 0xf9b2e40],.ask 4 [0x1569378,0xb56839a,0x404129ab78,0x608701256a,0x60a90b2678,0x608701269a,0x606504328a,0x4b3569a,0x60a90b2568,0x7e98765204,0x156a378,0x606504378a,0x7ea9765204,0x606504389a,0x7ea9875204,0x7ea9876504] [.miss 0xf84e510,.ask 6 [0x14bd3ce,0x406234789a,0x1bd93ce,0x606204e79a,0x12563478] [],.miss 0xf84e510,.miss 0xfab5e40,.ask 5 [0x14bd3ce,0x405234789a,0x1bd93ce,0x159bd3ce] [],.miss 0xf84e210,.miss 0xf84e210,.miss 0xfab2e40,.miss 0xf74e210,.miss 0xf84e210,.miss 0xf9b2e40]],.miss 0xf84c210,.miss 0xf84c210,.miss 0xfab2c40,.miss 0xf74c210,.miss 0xf84c210,.miss 0xf9b2c40]

set_option maxHeartbeats 8000000 in
private theorem st23 :
  verify true [] 9 (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 485) 12 sc23 = true := by decide +kernel

private def domCert0 : Cert :=
  .ask 0 [0x156a3478,0x41523789a0,0x608701469a,0x1456378,0x606504378a,0x61652389a0,0x7e98765204,0x608701456a,0x7ea9765204,0x7ea9875204] [.miss 0xf5b2340, .miss 0xf5b2340, .miss 0xf6b2340, .miss 0xf6b2340, .miss 0xf6b2340, .miss 0xf6b2340, .miss 0xf6b2340, sc19, sc20, sc23]

set_option maxHeartbeats 16000000 in
private theorem dom0_ok :
  verify true [] 10 (seedRowsDom (domSurvSeeds.getD 0 [])) 11 domCert0 = true := by
  refine verify_ask_split (surv := [1669,1925,1573,165,677,1701,933,1637,741,485]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : verify true [] 9 (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 1669) 12 (.miss 0xf5b2340) = true), (by decide +kernel : verify true [] 9 (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 1925) 12 (.miss 0xf5b2340) = true), (by decide +kernel : verify true [] 9 (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 1573) 12 (.miss 0xf6b2340) = true), (by decide +kernel : verify true [] 9 (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 165) 12 (.miss 0xf6b2340) = true), (by decide +kernel : verify true [] 9 (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 677) 12 (.miss 0xf6b2340) = true), (by decide +kernel : verify true [] 9 (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 1701) 12 (.miss 0xf6b2340) = true), (by decide +kernel : verify true [] 9 (extend (seedRowsDom (domSurvSeeds.getD 0 [])) 11 933) 12 (.miss 0xf6b2340) = true), st19, st20, st23⟩

private def domCert1 : Cert :=
  .ask 3 [0x405234789a,0x1425689,0x61a5237890,0x1256a37] []

set_option maxHeartbeats 8000000 in
private theorem dom1_ok :
  verify true [] 10 (seedRowsDom (domSurvSeeds.getD 1 [])) 11 domCert1 = true := by decide +kernel

private def domCert2 : Cert :=
  .ask 3 [0x12568a49,0x606523478a,0x12563479,0x71a6523780,0x509370156a,0x71a9523780] [.ask 3 [0x14b2568,0x606523478b,0x1256a37,0x1049b12568,0x12568a49] [.miss 0xf9c3210],.miss 0xf9b3210,.ask 3 [0x12568ab4,0x12568b94,0x6065043278,0x12563479,0x7196523780,0x6065234789,0x40623478b5,0x71a9523780] [.ask 9 [0x168347bc,0x849bc1268,0x44749bc168,0x7086204b5c,0x70862049c5,0x4090125637,0x7086204bac,0x405043a278,0x79a9652370] [.ask 9 [0x449bcd126,0x168347bc,0x42749bcd12,0x14d637c,0x618649bcd2] []]]]

set_option maxHeartbeats 8000000 in
private theorem dom2_ok :
  verify true [] 10 (seedRowsDom (domSurvSeeds.getD 2 [])) 11 domCert2 = true := by decide +kernel


/- Kernel checks of initial dead trees, 8 missed-seed rounds, and 3 unique dominating orbits. -/
set_option maxHeartbeats 8000000 in
private theorem initSing_ok :
    verifyInit (liveSeeds 0) 5 (extend baseRows 6 33) 7 [1] singMasks initSingCert = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem initPair0_ok :
    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 32) 8 [0, 5] (validMasks.drop 0) initPairCert0 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem initPair1_ok :
    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 33) 8 [1, 5] (validMasks.drop 1) initPairCert1 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem initPair2_ok :
    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 34) 8 [2, 5] (validMasks.drop 2) initPairCert2 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem initPair3_ok :
    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 36) 8 [4, 5] (validMasks.drop 3) initPairCert3 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem initPair4_ok :
    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 37) 8 [5, 5] (validMasks.drop 4) initPairCert4 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem initPair5_ok :
    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 40) 8 [8, 5] (validMasks.drop 5) initPairCert5 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem initPair6_ok :
    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 41) 8 [9, 5] (validMasks.drop 6) initPairCert6 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem initPair7_ok :
    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 42) 8 [10, 5] (validMasks.drop 7) initPairCert7 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem initPair8_ok :
    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 48) 8 [16, 5] (validMasks.drop 8) initPairCert8 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem initPair9_ok :
    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 50) 8 [18, 5] (validMasks.drop 9) initPairCert9 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem initPair10_ok :
    verifyInit (liveSeeds 0) 4 (extend (extend baseRows 6 37) 7 52) 8 [20, 5] (validMasks.drop 10) initPairCert10 = true := by
  decide +kernel

private def deadDomSeeds : List (List ℕ) :=
  allDomSeeds.filter fun s => !domSurvSeeds.contains s

private def coveredPairs {α : Type} (p : List ℕ → α → Bool) : List (List ℕ) → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | s :: ss, c :: cs => p s c && coveredPairs p ss cs

private lemma coveredPairs_mem {α : Type} {p : List ℕ → α → Bool}
    {ss : List (List ℕ)} {cs : List α} (h : coveredPairs p ss cs = true)
    {s : List ℕ} (hs : s ∈ ss) : ∃ c, p s c = true := by
  induction ss generalizing cs with
  | nil => simp at hs
  | cons a ss ih =>
    cases cs with
    | nil => simp [coveredPairs] at h
    | cons c cs =>
      rw [coveredPairs, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨c, h.1⟩
      · exact ih h.2 hs'

set_option maxHeartbeats 4000000 in
private theorem deadDom_ok :
    coveredPairs (fun s w => isTreeOrder (seedRowsDom s) 11 (unpack 9 w))
      deadDomSeeds initTreesDom = true := by
  decide +kernel

private def checkRound (r : ℕ) (certs : List (List ℕ × Cert)) : Bool :=
  (liveSeeds r).all (fun s => (liveSeeds (r + 1)).contains s || certs.any (fun p => p.1 == s)) &&
  let lKeys := (liveSeeds r).map maskKey
  certs.all (fun p => verifyAux false (liveSeeds r) lKeys 10 (seedRowsMissed p.1) 12 p.2)

set_option maxHeartbeats 16000000 in
private theorem round0_ok : checkRound 0 roundCerts0 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round1_ok : checkRound 1 roundCerts1 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round2_ok : checkRound 2 roundCerts2 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round3_ok : checkRound 3 roundCerts3 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round4_ok : checkRound 4 roundCerts4 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round5_ok : checkRound 5 roundCerts5 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem round6_ok : checkRound 6 roundCerts6 = true := by decide +kernel

private theorem round7_ok : checkRound 7 roundCerts7 = true := by
  unfold checkRound
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · decide +kernel
  · simp only [roundCerts7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨r7_0_ok, r7_1_ok⟩

private lemma seedRowsMissed_c5 (s : List ℕ) :
    ∀ i j : Fin 5, edge (seedRowsMissed s) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [edge, seedRowsMissed] <;> decide

private lemma seedRowsDom_c5 (s : List ℕ) :
    ∀ i j : Fin 5, edge (seedRowsDom s) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [edge, seedRowsDom] <;> decide

/- Embedding any ordered 6-neighbor list L around a missed pentagon into seedRowsMissed / extendSeq. -/
omit [Fintype V] in
private lemma labelled_ordered_missed (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (L : List V) (hL_nd : L.Nodup) (hL_len : L.length = 6) (hL_adj : ∀ w ∈ L, G.Adj x w) :
    let obs (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    ∃ f : ℕ → V, Labelled G (seedRowsMissed (L.map obs)) 12 f := by
  intro obs
  let s := L.map obs
  let f : ℕ → V := fun i =>
    if h : i < 5 then v ⟨i, h⟩
    else if i = 5 then x
    else L.getD (i - 6) x
  have hf_lt5 (i : ℕ) (hi : i < 5) : f i = v ⟨i, hi⟩ := dif_pos hi
  have hf_5 : f 5 = x := by simp [f]
  have hf_ge6 (i : ℕ) (hi : 6 ≤ i) (hi12 : i < 12) : f i = L[i - 6]'(by omega) := by
    simp [f, show ¬ i < 5 by omega, show i ≠ 5 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i - 6 < L.length by omega)]
  have hx_ne_v (i : Fin 5) : x ≠ v i := by
    intro h
    have had := (ha i (i + 1)).mpr (Or.inl rfl)
    rw [← h] at had
    exact hx _ had
  have hw_ne_v (j : ℕ) (hj : j < 6) (i : Fin 5) : L[j]'(by omega) ≠ v i := by
    intro h
    have had := hL_adj (L[j]'(by omega)) (List.getElem_mem _)
    rw [h] at had
    exact hx i had
  have hw_ne_x (j : ℕ) (hj : j < 6) : L[j]'(by omega) ≠ x :=
    (hL_adj (L[j]'(by omega)) (List.getElem_mem _)).ne.symm
  have hs_get (j : ℕ) (hj : j < 6) : s.getD j 0 = obs (L[j]'(by omega)) := by
    dsimp only [s]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j < L.length by omega)]
  have hobs_lt32 (j : ℕ) (hj : j < 6) : s.getD j 0 < 32 := by
    have hmem : s.getD j 0 ∈ validMasks := by
      rw [hs_get j hj]
      exact valid_c5_mask htf v ha _
    have hle : ∀ m ∈ validMasks, m < 32 := by decide +kernel
    exact hle _ hmem
  have hrow_ge6 (i : ℕ) (hi : 6 ≤ i) (hi12 : i < 12) : seedRowsMissed s i = s.getD (i - 6) 0 + 32 := by
    have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hbit_add32 : ∀ m < 32, ∀ k < 12,
      (m + 32).testBit k = if k < 5 then m.testBit k else if k = 5 then true else false := by
    decide +kernel
  refine ⟨f, ⟨?_, ?_⟩⟩
  · intro i hi j hj hij
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
    · rw [hf_lt5 i hi5, hf_lt5 j hj5] at hij
      exact congrArg Fin.val (hv hij)
    · rw [hf_lt5 i hi5] at hij
      by_cases hj' : j = 5
      · subst hj'; rw [hf_5] at hij; exact (hx_ne_v _ hij.symm).elim
      · rw [hf_ge6 j (by omega) hj] at hij; exact (hw_ne_v (j - 6) (by omega) _ hij.symm).elim
    · rw [hf_lt5 j hj5] at hij
      by_cases hi' : i = 5
      · subst hi'; rw [hf_5] at hij; exact (hx_ne_v _ hij).elim
      · rw [hf_ge6 i (by omega) hi] at hij; exact (hw_ne_v (i - 6) (by omega) _ hij).elim
    · by_cases hi' : i = 5 <;> by_cases hj' : j = 5
      · omega
      · subst hi'; rw [hf_5, hf_ge6 j (by omega) hj] at hij
        exact (hw_ne_x (j - 6) (by omega) hij.symm).elim
      · subst hj'; rw [hf_5, hf_ge6 i (by omega) hi] at hij
        exact (hw_ne_x (i - 6) (by omega) hij).elim
      · rw [hf_ge6 i (by omega) hi, hf_ge6 j (by omega) hj] at hij
        have heq := (List.Nodup.getElem_inj_iff hL_nd).mp hij
        omega
  · intro i hi j hj
    by_cases hij : i = j
    · subst hij; simp [edge_self]
    wlog hlt : i < j generalizing i j
    · rw [edge_symm, adj_comm]
      exact this j hj i hi (Ne.symm hij) (by omega)
    by_cases hj5 : j < 5
    · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]
      exact seedRowsMissed_c5 s ⟨i, by omega⟩ ⟨j, hj5⟩
    · by_cases hj' : j = 5
      · subst hj'
        rw [edge_of_lt _ hlt, hf_lt5 i (by omega), hf_5, adj_comm]
        simp [seedRowsMissed, hx]
      · rw [edge_of_lt _ hlt, hf_ge6 j (by omega) hj]
        have hrow := hrow_ge6 j (by omega) hj
        have hbit := hbit_add32 (s.getD (j - 6) 0) (hobs_lt32 (j - 6) (by omega)) i hi
        dsimp only [s] at hrow hbit
        rw [hrow, hbit]
        by_cases hi5 : i < 5
        · rw [if_pos hi5, hf_lt5 i hi5, hs_get (j - 6) (by omega)]
          simp only [obs, observe_bit, hi5, true_and, adj_comm]
          have hm : (⟨i % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i, hi5⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hi5)
          rw [hm]
        · rw [if_neg hi5]
          by_cases hi' : i = 5
          · subst hi'
            rw [if_pos rfl, hf_5]
            simp [hL_adj (L[j - 6]'(by omega)) (List.getElem_mem _)]
          · rw [if_neg hi', hf_ge6 i (by omega) hi]
            simp only [Bool.false_eq_true, false_iff]
            intro hadj
            exact no_triangle htf (hL_adj _ (List.getElem_mem _))
              (hL_adj _ (List.getElem_mem _)) hadj

omit [Fintype V] in
private lemma labelled_ordered_extendSeq (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (L : List V) (hL_nd : L.Nodup) (hL_len : L.length = 6) (hL_adj : ∀ w ∈ L, G.Adj x w) :
    let obs (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    ∃ f : ℕ → V, Labelled G (extendSeq baseRows 6 (L.map obs)) 12 f := by
  intro obs
  obtain ⟨f, hl⟩ := labelled_ordered_missed htf v hv ha x hx L hL_nd hL_len hL_adj
  have heq := extendSeq_eq_seedRowsMissed (s := L.map obs) (by simp [hL_len])
  refine ⟨f, ⟨hl.inj, fun i hi j hj => ?_⟩⟩
  simpa [edge, heq i hi, heq j hj] using hl.adj i hi j hj

omit [Fintype V] in
private lemma labelled_missed_seed (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (W : List V) (hW_nd : W.Nodup) (hW_len : W.length = 6) (hW_adj : ∀ w ∈ W, G.Adj x w) :
    let s := canon6 (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
    ∃ f : ℕ → V, Labelled G (seedRowsMissed s) 12 f := by
  intro s
  obtain ⟨p, hp, hseq⟩ := canon6_mem (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
  have hp_lt : p.1 < 5 := by
    simp only [dihActions, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let a : Fin 5 := ⟨p.1, hp_lt⟩
  let v' : Fin 5 → V := fun i => v (dih a p.2 i)
  have hv'_inj : Function.Injective v' := hv.comp (dih_inj a p.2)
  have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
    (ha _ _).trans (dih_adj a p.2 i j)
  have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a p.2 i)
  let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
  let W' := sortByKey obs W
  have hpermW : W'.Perm W := perm_sortByKey obs W
  have hW'_nd : W'.Nodup := hpermW.nodup_iff.mpr hW_nd
  have hW'_len : W'.length = 6 := by rw [hpermW.length_eq, hW_len]
  have hW'_adj : ∀ w ∈ W', G.Adj x w := fun w hw => hW_adj w (hpermW.subset hw)
  have hW'_map_eq : W'.map obs = s := by
    dsimp only [W', s]
    rw [map_sortByKey, hseq]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun w _ => observe_dih v a p.2 w (valid_c5_mask htf v ha w)
  rw [← hW'_map_eq]
  exact labelled_ordered_missed htf v' hv'_inj hv'_adj x hx' W' hW'_nd hW'_len hW'_adj

/- Phase 1: InitCert base case + 8-round induction proves AllPentagonsDom G. -/
private lemma validMasks_drop_mem : ∀ (i : Fin 11), ∀ y ∈ validMasks,
    validMasks.getD i.val 0 ≤ y → y ∈ validMasks.drop i.val := by
  decide +kernel

private lemma round0_inv (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 8) :
    RoundInv G (liveSeeds 0) := by
  intro v hv ha x hx W hW_nd hW_len hW_adj hW_near
  let obs0 (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
  have hvalid0 : ∀ w ∈ W, obs0 w ∈ validMasks := fun w _ => valid_c5_mask htf v ha w
  by_cases hpair : ∃ w ∈ W, obs0 w ∉ singMasks
  · obtain ⟨w0, hw0, hw0_pair⟩ := hpair
    obtain ⟨a, ha5⟩ := pullMask_pair_to_five (obs0 w0) (hvalid0 w0 hw0) hw0_pair
    let v' : Fin 5 → V := fun i => v (dih a false i)
    have hv'_inj : Function.Injective v' := hv.comp (dih_inj a false)
    have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj a false i j)
    have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a false i)
    let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    have hobs_eq : ∀ w : V, obs w = pullMask a.val false (obs0 w) := fun w =>
      observe_dih v a false w (valid_c5_mask htf v ha w)
    have hw0_5 : obs w0 = 5 := by rw [hobs_eq, ha5]
    let W_rest := W.erase w0
    have hperm0 : (w0 :: W_rest).Perm W := (List.perm_cons_erase hw0).symm
    have hW_rest_len : W_rest.length = 5 := by
      have h := hperm0.length_eq; simp [hW_len] at h; exact h
    let W_rest' := sortByKey obs W_rest
    have hperm_rest : W_rest'.Perm W_rest := perm_sortByKey obs W_rest
    have hW_rest'_len : W_rest'.length = 5 := by rw [hperm_rest.length_eq, hW_rest_len]
    have hW_rest'_sorted : (W_rest'.map obs).Pairwise (· ≤ ·) := by
      dsimp only [W_rest']; rw [map_sortByKey]; exact sorted_sortList _
    cases hW_eq : W_rest' with
    | nil => simp [hW_eq] at hW_rest'_len
    | cons w1 W4 =>
      have hW4_len : W4.length = 4 := by simp [hW_eq] at hW_rest'_len; exact hW_rest'_len
      let L := w0 :: w1 :: W4
      have hpermL : L.Perm W := ((hW_eq ▸ hperm_rest).cons w0).trans hperm0
      have hL_nd : L.Nodup := hpermL.nodup_iff.mpr hW_nd
      have hL_len : L.length = 6 := by rw [hpermL.length_eq, hW_len]
      have hL_adj : ∀ w ∈ L, G.Adj x w := fun w hw => hW_adj w (hpermL.subset hw)
      obtain ⟨f, hl⟩ := labelled_ordered_extendSeq htf v' hv'_inj hv'_adj x hx' L hL_nd hL_len hL_adj
      set m2 := obs w1
      set xs4 := W4.map obs
      have hxs4_len : xs4.length = 4 := by simp [xs4, hW4_len]
      have hpair_cons : (m2 :: xs4).Pairwise (· ≤ ·) := by
        simpa [hW_eq, m2, xs4] using hW_rest'_sorted
      have hxs4_sorted : xs4.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair_cons).2
      have hxs4_ge : ∀ y ∈ xs4, m2 ≤ y := (List.pairwise_cons.mp hpair_cons).1
      have hxs4_valid : ∀ y ∈ xs4, y ∈ validMasks := by
        intro y hy
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
        exact valid_c5_mask htf v' hv'_adj w
      have hm2_valid : m2 ∈ validMasks := valid_c5_mask htf v' hv'_adj w1
      have hhl_rw : Labelled G (extendSeq (extend (extend baseRows 6 37) 7 (m2 + 32)) 8 xs4) (8 + 4) f := by
        change Labelled G (extendSeq (extend (extend baseRows 6 (obs w0 + 32)) 7 (m2 + 32)) 8 xs4) (8 + 4) f at hl
        rwa [hw0_5] at hl
      have hcanon_eq : canon6 (xs4.reverse ++ [m2, 5]) = canon6 (W.map obs0) := by
        have hp1 : (xs4.reverse ++ [m2, 5]).Perm (5 :: m2 :: xs4) := by
          have h1 : (xs4.reverse ++ [m2, 5]).Perm ([m2, 5] ++ xs4.reverse) := List.perm_append_comm
          have h2 : ([m2, 5] ++ xs4.reverse).Perm ([5, m2] ++ xs4) :=
            (List.Perm.swap 5 m2 []).append (List.reverse_perm xs4)
          exact h1.trans h2
        have hp2 : (5 :: m2 :: xs4).Perm (W.map obs) := by
          have : 5 :: m2 :: xs4 = L.map obs := by simp [L, hw0_5, m2, xs4]
          rw [this]; exact hpermL.map obs
        have hmap_pull : W.map obs = (W.map obs0).map (pullMask a.val false) := by
          rw [List.map_map]; exact List.map_congr_left fun w _ => hobs_eq w
        rw [canon6_perm (hp1.trans hp2), hmap_pull]
        exact canon6_dih_inv (fun m hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact hvalid0 w hw) a false
      rw [← hcanon_eq]
      have hvm_drop_sorted : ∀ k : ℕ, (validMasks.drop k).Pairwise (· ≤ ·) := fun _ =>
        (by decide +kernel : validMasks.Pairwise (· ≤ ·)).drop
      have hm2_cases : m2 = 0 ∨ m2 = 1 ∨ m2 = 2 ∨ m2 = 4 ∨ m2 = 5 ∨ m2 = 8 ∨
          m2 = 9 ∨ m2 = 10 ∨ m2 = 16 ∨ m2 = 18 ∨ m2 = 20 := by
        simpa [validMasks] using hm2_valid
      rcases hm2_cases with h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [0, 5] (validMasks.drop 0) xs4 initPairCert0 f
          initPair0_ok (hvm_drop_sorted 0) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 0 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [1, 5] (validMasks.drop 1) xs4 initPairCert1 f
          initPair1_ok (hvm_drop_sorted 1) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 1 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [2, 5] (validMasks.drop 2) xs4 initPairCert2 f
          initPair2_ok (hvm_drop_sorted 2) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 2 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [4, 5] (validMasks.drop 3) xs4 initPairCert3 f
          initPair3_ok (hvm_drop_sorted 3) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 3 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [5, 5] (validMasks.drop 4) xs4 initPairCert4 f
          initPair4_ok (hvm_drop_sorted 4) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 4 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [8, 5] (validMasks.drop 5) xs4 initPairCert5 f
          initPair5_ok (hvm_drop_sorted 5) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 5 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [9, 5] (validMasks.drop 6) xs4 initPairCert6 f
          initPair6_ok (hvm_drop_sorted 6) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 6 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [10, 5] (validMasks.drop 7) xs4 initPairCert7 f
          initPair7_ok (hvm_drop_sorted 7) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 7 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [16, 5] (validMasks.drop 8) xs4 initPairCert8 f
          initPair8_ok (hvm_drop_sorted 8) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 8 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [18, 5] (validMasks.drop 9) xs4 initPairCert9 f
          initPair9_ok (hvm_drop_sorted 9) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 9 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs4_ge ⊢
        exact verifyInit_sound ht 4 _ 8 [20, 5] (validMasks.drop 10) xs4 initPairCert10 f
          initPair10_ok (hvm_drop_sorted 10) hxs4_len hxs4_sorted
          (fun y hy => validMasks_drop_mem 10 y (hxs4_valid y hy) (hxs4_ge y hy)) hhl_rw
  · push Not at hpair
    obtain ⟨w0, hw0, i0, hw0_i⟩ := hW_near
    have hw0_nz : obs0 w0 ≠ 0 := by
      intro hz
      have hb := (observe_bit (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) w0 5 i0.val).mpr
        ⟨i0.isLt, by simpa [Fin.ext_iff, Nat.mod_eq_of_lt i0.isLt] using hw0_i⟩
      dsimp only [obs0] at hz
      rw [hz] at hb; simp at hb
    obtain ⟨a, ha1⟩ := pullMask_sing_to_one (obs0 w0) (hpair w0 hw0) hw0_nz
    let v' : Fin 5 → V := fun i => v (dih a false i)
    have hv'_inj : Function.Injective v' := hv.comp (dih_inj a false)
    have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj a false i j)
    have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a false i)
    let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    have hobs_eq : ∀ w : V, obs w = pullMask a.val false (obs0 w) := fun w =>
      observe_dih v a false w (valid_c5_mask htf v ha w)
    have hw0_1 : obs w0 = 1 := by rw [hobs_eq, ha1]
    let W_rest := W.erase w0
    have hperm0 : (w0 :: W_rest).Perm W := (List.perm_cons_erase hw0).symm
    have hW_rest_len : W_rest.length = 5 := by
      have h := hperm0.length_eq; simp [hW_len] at h; exact h
    let W_rest' := sortByKey obs W_rest
    have hperm_rest : W_rest'.Perm W_rest := perm_sortByKey obs W_rest
    have hW_rest'_len : W_rest'.length = 5 := by rw [hperm_rest.length_eq, hW_rest_len]
    let L := w0 :: W_rest'
    have hpermL : L.Perm W := (hperm_rest.cons w0).trans hperm0
    have hL_nd : L.Nodup := hpermL.nodup_iff.mpr hW_nd
    have hL_len : L.length = 6 := by rw [hpermL.length_eq, hW_len]
    have hL_adj : ∀ w ∈ L, G.Adj x w := fun w hw => hW_adj w (hpermL.subset hw)
    obtain ⟨f, hl⟩ := labelled_ordered_extendSeq htf v' hv'_inj hv'_adj x hx' L hL_nd hL_len hL_adj
    set xs5 := W_rest'.map obs
    have hxs5_len : xs5.length = 5 := by simp [xs5, hW_rest'_len]
    have hxs5_sorted : xs5.Pairwise (· ≤ ·) := by
      dsimp only [xs5, W_rest']; rw [map_sortByKey]; exact sorted_sortList _
    have hxs5_sing : ∀ y ∈ xs5, y ∈ singMasks := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      have hwW : w ∈ W := hperm0.subset (List.mem_cons_of_mem _ (hperm_rest.subset hw))
      rw [hobs_eq]
      exact pullMask_sing a (obs0 w) (hpair w hwW)
    have hhl_rw : Labelled G (extendSeq (extend baseRows 6 33) 7 xs5) (7 + 5) f := by
      change Labelled G (extendSeq (extend baseRows 6 (obs w0 + 32)) 7 xs5) (7 + 5) f at hl
      rwa [hw0_1] at hl
    have hcanon_eq : canon6 (xs5.reverse ++ [1]) = canon6 (W.map obs0) := by
      have hp1 : (xs5.reverse ++ [1]).Perm (1 :: xs5) :=
        List.perm_append_comm.trans ((List.reverse_perm xs5).cons 1)
      have hp2 : (1 :: xs5).Perm (W.map obs) := by
        have : 1 :: xs5 = L.map obs := by simp [L, hw0_1, xs5]
        rw [this]; exact hpermL.map obs
      have hmap_pull : W.map obs = (W.map obs0).map (pullMask a.val false) := by
        rw [List.map_map]; exact List.map_congr_left fun w _ => hobs_eq w
      rw [canon6_perm (hp1.trans hp2), hmap_pull]
      exact canon6_dih_inv (fun m hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact hvalid0 w hw) a false
    rw [← hcanon_eq]
    have hsm_sorted : singMasks.Pairwise (· ≤ ·) := by decide +kernel
    exact verifyInit_sound ht 5 _ 7 [1] singMasks xs5 initSingCert f
      initSing_ok hsm_sorted hxs5_len hxs5_sorted hxs5_sing hhl_rw

private lemma round_step (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 8)
    {r : ℕ} {certs : List (List ℕ × Cert)}
    (hcheck : checkRound r certs = true) (hprev : RoundInv G (liveSeeds r)) :
    RoundInv G (liveSeeds (r + 1)) := by
  unfold checkRound at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.any_eq_true, beq_iff_eq] at hcheck
  intro v hv ha x hx W hW_nd hW_len hW_adj hW_near
  have hcur := hprev v hv ha x hx W hW_nd hW_len hW_adj hW_near
  set s := canon6 (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
  rcases hcheck.1 s hcur with hnext | ⟨⟨s', c⟩, hmem, hs'⟩
  · exact hnext
  · subst hs'
    obtain ⟨f, hl⟩ := labelled_missed_seed htf v hv ha x hx W hW_nd hW_len hW_adj
    have hv_ok : verify false (liveSeeds r) 10 (seedRowsMissed s) 12 c = true := hcheck.2 (s, c) hmem
    exact (verify_sound hdeg htf ht (dom := false) (live := liveSeeds r)
      (by simpa using hprev) (by omega) (seedRowsMissed_c5 s) hl hv_ok).elim

private lemma all_pentagons_dom (hg : G.Connected)
    (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 8) :
    AllPentagonsDom G := by
  have r0 := round0_inv htf ht
  have r1 := round_step hdeg htf ht round0_ok r0
  have r2 := round_step hdeg htf ht round1_ok r1
  have r3 := round_step hdeg htf ht round2_ok r2
  have r4 := round_step hdeg htf ht round3_ok r3
  have r5 := round_step hdeg htf ht round4_ok r4
  have r6 := round_step hdeg htf ht round5_ok r5
  have r7 := round_step hdeg htf ht round6_ok r6
  have r8 := round_step hdeg htf ht round7_ok r7
  intro v hv ha
  by_contra! hf
  obtain ⟨x, y, hx, hxy, i0, hyi⟩ := boundary hg v ha hf
  have hcard : 5 ≤ (G.neighborFinset x \ {y}).card := by
    have hy_in : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    rw [card_sdiff, inter_eq_left.mpr (singleton_subset_iff.mpr hy_in), card_singleton]
    have := hdeg x; omega
  obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hcard
  let W := y :: E.toList
  have hW_nd : W.Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hyE => (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hyE))).2 (mem_singleton_self y),
      E.nodup_toList⟩
  have hW_len : W.length = 6 := by simp [W, hEcard]
  have hW_adj : ∀ w ∈ W, G.Adj x w := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hxy
    · exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hw'))).1
  have hW_near : ∃ w ∈ W, ∃ i, G.Adj w (v i) := ⟨y, List.mem_cons_self, i0, hyi⟩
  have hmem := r8 v hv ha x hx W hW_nd hW_len hW_adj hW_near
  simp [liveSeeds] at hmem

/- Phase 2: AllPentagonsDom + alpha >= 8 gives a dominating seed -> contradiction! -/
omit [Fintype V] [DecidableRel G.Adj] in
private lemma rotate_inter_zero_two (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    {I : Finset V} (hi : G.IsIndepSet (I : Set V))
    (hic : (I ∩ univ.image v).card = 2) :
    ∃ a : Fin 5, v a ∈ I ∧ v (a + 2) ∈ I := by
  let J := univ.filter fun i : Fin 5 => v i ∈ I
  have hJ_card : J.card = 2 := by
    have heq : I ∩ univ.image v = J.image v := by
      ext x
      simp only [mem_inter, mem_image, mem_univ, true_and, J, mem_filter]
      constructor
      · rintro ⟨hxI, i, rfl⟩; exact ⟨i, hxI, rfl⟩
      · rintro ⟨i, hiI, rfl⟩; exact ⟨hiI, i, rfl⟩
    rw [heq, card_image_of_injective _ hv] at hic
    exact hic
  have hJ_ind : ∀ i ∈ J, i + 1 ∉ J := by
    intro i hiJ hi1J
    have he := (ha i (i + 1)).mpr (Or.inl rfl)
    exact hi (mem_filter.mp hiJ).2 (mem_filter.mp hi1J).2 he.ne he
  have hfin : ∀ S : Finset (Fin 5), S.card = 2 → (∀ i ∈ S, i + 1 ∉ S) →
      ∃ a : Fin 5, a ∈ S ∧ a + 2 ∈ S := by decide +kernel
  obtain ⟨a, ha1, ha2⟩ := hfin J hJ_card hJ_ind
  exact ⟨a, (mem_filter.mp ha1).2, (mem_filter.mp ha2).2⟩

omit [Fintype V] in
private lemma labelled_dom_seed (htf : G.CliqueFree 3)
    (hdom : AllPentagonsDom G)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    {I : Finset V} (hi : G.IsIndepSet (I : Set V))
    (h0I : v 0 ∈ I) (h2I : v 2 ∈ I)
    (W : List V) (hW_nd : W.Nodup) (hW_len : W.length = 6)
    (hW_I : ∀ w ∈ W, w ∈ I) (hW_out : ∀ w ∈ W, ∀ i : Fin 5, w ≠ v i) :
    let obs (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    let s := sortList (W.map obs)
    s ∈ allDomSeeds ∧ ∃ f : ℕ → V, Labelled G (seedRowsDom s) 11 f := by
  intro obs s
  have hobs_dom : ∀ w ∈ W, obs w ∈ domMasks := by
    intro w hw
    have hvm := valid_c5_mask htf v ha w
    have hnz : obs w ≠ 0 := by
      obtain ⟨i, hwi⟩ := hdom v hv ha w
      intro hz
      have hb := (observe_bit (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) w 5 i.val).mpr
        ⟨i.isLt, by simpa [Fin.ext_iff, Nat.mod_eq_of_lt i.isLt] using hwi⟩
      dsimp only [obs] at hz
      rw [hz] at hb; simp at hb
    have hb0 : (obs w).testBit 0 = false := by
      rw [Bool.eq_false_iff]
      intro hb
      obtain ⟨_, hadj⟩ := (observe_bit (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5 0).mp hb
      exact hi (hW_I w hw) h0I hadj.ne hadj
    have hb2 : (obs w).testBit 2 = false := by
      rw [Bool.eq_false_iff]
      intro hb
      obtain ⟨_, hadj⟩ := (observe_bit (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5 2).mp hb
      exact hi (hW_I w hw) h2I hadj.ne hadj
    have hdec : ∀ m ∈ validMasks, m ≠ 0 → m.testBit 0 = false → m.testBit 2 = false → m ∈ domMasks := by
      decide +kernel
    exact hdec (obs w) hvm hnz hb0 hb2
  have hs_dom : s ∈ allDomSeeds := by
    unfold allDomSeeds
    have hdm_sorted : domMasks.Pairwise (· ≤ ·) := by decide +kernel
    refine mem_sortedTuples 6 domMasks s hdm_sorted (by rw [length_sortList, List.length_map, hW_len])
      (sorted_sortList _) ?_
    intro m hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (mem_sortList.mp hm)
    exact hobs_dom w hw
  refine ⟨hs_dom, ?_⟩
  let W' := sortByKey obs W
  have hpermW : W'.Perm W := perm_sortByKey obs W
  have hW'_nd : W'.Nodup := hpermW.nodup_iff.mpr hW_nd
  have hW'_len : W'.length = 6 := by rw [hpermW.length_eq, hW_len]
  have hW'_I : ∀ w ∈ W', w ∈ I := fun w hw => hW_I w (hpermW.subset hw)
  have hW'_out : ∀ w ∈ W', ∀ i : Fin 5, w ≠ v i := fun w hw => hW_out w (hpermW.subset hw)
  have hW'_map_eq : W'.map obs = s := map_sortByKey obs W
  let f : ℕ → V := fun i => if h : i < 5 then v ⟨i, h⟩ else W'.getD (i - 5) (v 0)
  have hf_lt5 (i : ℕ) (hi5 : i < 5) : f i = v ⟨i, hi5⟩ := dif_pos hi5
  have hf_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi11 : i < 11) : f i = W'[i - 5]'(by omega) := by
    simp [f, show ¬ i < 5 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i - 5 < W'.length by omega)]
  have hs_get (j : ℕ) (hj : j < 6) : s.getD j 0 = obs (W'[j]'(by omega)) := by
    rw [← hW'_map_eq]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j < W'.length by omega)]
  have hrow_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi11 : i < 11) : seedRowsDom s i = s.getD (i - 5) 0 := by
    have : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨f, ⟨?_, ?_⟩⟩
  · intro i hi11 j hj11 hij
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
    · rw [hf_lt5 i hi5, hf_lt5 j hj5] at hij
      exact congrArg Fin.val (hv hij)
    · rw [hf_lt5 i hi5, hf_ge5 j (by omega) hj11] at hij
      exact (hW'_out _ (List.getElem_mem _) _ hij.symm).elim
    · rw [hf_ge5 i (by omega) hi11, hf_lt5 j hj5] at hij
      exact (hW'_out _ (List.getElem_mem _) _ hij).elim
    · rw [hf_ge5 i (by omega) hi11, hf_ge5 j (by omega) hj11] at hij
      have heq := (List.Nodup.getElem_inj_iff hW'_nd).mp hij
      omega
  · intro i hi11 j hj11
    by_cases hij : i = j
    · subst hij; simp [edge_self]
    wlog hlt : i < j generalizing i j
    · rw [edge_symm, adj_comm]
      exact this j hj11 i hi11 (Ne.symm hij) (by omega)
    by_cases hj5 : j < 5
    · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]
      exact seedRowsDom_c5 s ⟨i, by omega⟩ ⟨j, hj5⟩
    · rw [edge_of_lt _ hlt, hf_ge5 j (by omega) hj11]
      have hrow := hrow_ge5 j (by omega) hj11
      rw [hrow, hs_get (j - 5) (by omega)]
      by_cases hi5 : i < 5
      · rw [hf_lt5 i hi5]
        simp only [obs, observe_bit, hi5, true_and, adj_comm]
        have hm : (⟨i % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i, hi5⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hi5)
        rw [hm]
      · rw [hf_ge5 i (by omega) hi11]
        have hlt32 : obs (W'[j - 5]'(by omega)) < 2 ^ 5 := by
          have hm := hobs_dom (W'[j - 5]'(by omega)) (hpermW.subset (List.getElem_mem _))
          have hle : ∀ m ∈ domMasks, m < 32 := by decide +kernel
          exact hle _ hm
        rw [Nat.testBit_lt_two_pow (hlt32.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp only [Bool.false_eq_true, false_iff]
        intro hadj
        exact hi (hW'_I _ (List.getElem_mem _)) (hW'_I _ (List.getElem_mem _)) hadj.ne hadj

/- Main unrestricted-order k = 6 impossibility theorem. -/
private theorem no_k6 (hg : G.Connected)
    (hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card)
    (hα : 8 ≤ G.indepNum) (ht : largestInducedTreeSize G ≤ 8)
    (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) : False := by
  have hdom : AllPentagonsDom G := all_pentagons_dom hg hdeg htf ht
  obtain ⟨v0, hv0, ha0⟩ := exists_induced_c5 htf h5
  obtain ⟨I, hI_ind, hI_card, hIC_card⟩ := dom_inter_eq_two ht htf hα v0 hv0 ha0 (hdom v0 hv0 ha0)
  obtain ⟨a, ha1, ha2⟩ := rotate_inter_zero_two v0 hv0 ha0 hI_ind hIC_card
  let v : Fin 5 → V := fun i => v0 (dih a false i)
  have hv : Function.Injective v := hv0.comp (dih_inj a false)
  have ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
    (ha0 _ _).trans (dih_adj a false i j)
  have h0I : v 0 ∈ I := by simpa [v, dih] using ha1
  have h2I : v 2 ∈ I := by simpa [v, dih] using ha2
  have hC_eq : univ.image v = univ.image v0 := by
    ext x
    simp only [mem_image, mem_univ, true_and, v]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨dih a false i, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j - a, by simp [dih]⟩
  have hdiff_card : 6 ≤ (I \ univ.image v).card := by
    rw [card_sdiff, inter_comm, hC_eq, hIC_card]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hdiff_card
  let W := E.toList
  have hW_nd : W.Nodup := E.nodup_toList
  have hW_len : W.length = 6 := by simp [W, hEcard]
  have hW_I : ∀ w ∈ W, w ∈ I := fun w hw => (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hw))).1
  have hW_out : ∀ w ∈ W, ∀ i : Fin 5, w ≠ v i := by
    intro w hw i hwi
    exact (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hw))).2 (hwi ▸ mem_image_of_mem v (mem_univ i))
  obtain ⟨hs_dom, f, hl⟩ := labelled_dom_seed htf hdom v hv ha hI_ind h0I h2I W hW_nd hW_len hW_I hW_out
  set s := sortList (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
  have hreflect : ∀ (target : List ℕ), sortList (s.map (pullMask 2 true)) = target →
      ∃ f' : ℕ → V, Labelled G (seedRowsDom target) 11 f' := by
    intro target htgt
    let v' : Fin 5 → V := fun i => v (dih 2 true i)
    have hv' : Function.Injective v' := hv.comp (dih_inj 2 true)
    have ha' : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj 2 true i j)
    have h0I' : v' 0 ∈ I := by simpa [v', dih] using h2I
    have h2I' : v' 2 ∈ I := by simpa [v', dih] using h0I
    have hW_out' : ∀ w ∈ W, ∀ i : Fin 5, w ≠ v' i := fun w hw i => hW_out w hw (dih 2 true i)
    obtain ⟨_, f', hl'⟩ := labelled_dom_seed htf hdom v' hv' ha' hI_ind h0I' h2I' W hW_nd hW_len hW_I hW_out'
    have hs'_eq : sortList (W.map fun w => observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) = target := by
      have hmap : (W.map fun w => observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) =
          (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5).map (pullMask 2 true) := by
        rw [List.map_map]
        exact List.map_congr_left fun w _ => observe_dih v 2 true w (valid_c5_mask htf v ha w)
      rw [hmap, ← htgt]
      have hperm : (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5).Perm s :=
        List.perm_iff_count.mpr fun k => (count_sortList k _).symm
      exact sortList_perm_eq (hperm.map (pullMask 2 true))
    rw [hs'_eq] at hl'
    exact ⟨f', hl'⟩
  by_cases hsurv : s ∈ domSurvSeeds
  · have hcases : s = domSurvSeeds.getD 0 [] ∨ s = domSurvSeeds.getD 1 [] ∨
        s = domSurvSeeds.getD 2 [] ∨ s = domSurvSeeds.getD 3 [] ∨ s = domSurvSeeds.getD 4 [] := by
      simp only [domSurvSeeds, List.mem_cons, List.not_mem_nil, or_false] at hsurv ⊢
      exact hsurv
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · rw [h0] at hl
      exact verify_sound hdeg htf ht (dom := true) (live := []) (by simpa using hdom)
        (by omega) (seedRowsDom_c5 _) hl dom0_ok
    · rw [h1] at hl
      exact verify_sound hdeg htf ht (dom := true) (live := []) (by simpa using hdom)
        (by omega) (seedRowsDom_c5 _) hl dom1_ok
    · rw [h2] at hl
      exact verify_sound hdeg htf ht (dom := true) (live := []) (by simpa using hdom)
        (by omega) (seedRowsDom_c5 _) hl dom2_ok
    · obtain ⟨f', hl'⟩ := hreflect (domSurvSeeds.getD 1 []) (by rw [h3]; decide +kernel)
      exact verify_sound hdeg htf ht (dom := true) (live := []) (by simpa using hdom)
        (by omega) (seedRowsDom_c5 _) hl' dom1_ok
    · obtain ⟨f', hl'⟩ := hreflect (domSurvSeeds.getD 0 []) (by rw [h4]; decide +kernel)
      exact verify_sound hdeg htf ht (dom := true) (live := []) (by simpa using hdom)
        (by omega) (seedRowsDom_c5 _) hl' dom0_ok
  · have hdead : s ∈ deadDomSeeds := by
      unfold deadDomSeeds
      rw [List.mem_filter]
      exact ⟨hs_dom, by simp [hsurv]⟩
    obtain ⟨w, hw⟩ := coveredPairs_mem deadDom_ok hdead
    obtain ⟨_, hc, htree⟩ := tree_of_order hl (unpack 9 w) hw
    have h := (card_le_largestInducedTreeSize htree).trans ht
    rw [hc, length_unpack] at h
    omega

end

/-- Connectivity seven case (next finite degree barrier). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → vertexConnectivity G = 7 →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 → G.girth = 4 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    (¬ ∃ c : V → Fin 5, ∀ a b, G.Adj a b → c b = c a + 1 ∨ c a = c b + 1) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- Connectivity eight and above, where the 25-vertex extremal family starts. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 8 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 → G.girth = 4 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    (¬ ∃ c : V → Fin 5, ∀ a b, G.Adj a b → c b = c a + 1 ∨ c a = c b + 1) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  classical
  intro h7 h8 V _ _ G hg hgc hk hα ht hs hb htri hgirth h5 hnp
  by_cases hk6 : vertexConnectivity G = 6
  · have hdeg : ∀ x : V, 6 ≤ (G.neighborFinset x).card := fun x =>
      hk6 ▸ connectivity_le_neighbor_card (G := G) x
    exact (no_k6 hg hdeg (by omega) (by omega) htri h5).elim
  · by_cases hk7 : vertexConnectivity G = 7
    · exact h7 G hg hgc hk7 hα ht hs hb htri hgirth h5 hnp
    · exact h8 G hg hgc (by omega) hα ht hs hb htri hgirth h5 hnp

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1
