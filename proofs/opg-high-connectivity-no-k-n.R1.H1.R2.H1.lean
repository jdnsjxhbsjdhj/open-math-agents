import OMAReductions.R_opg_high_connectivity_no_k_n_R1_H1_R2

/-!
# Proof of opg-high-connectivity-no-k-n.R1.H1.R2.H1

Proves that every `4`-vertex-connected finite simple graph contains a `K_4` minor.
Picking any vertex `v0`, `4`-connectivity gives at least three distinct neighbors `a, b, c` of
`v0` and ensures `G - {v0}` is `2`-connected. We take a path `p` from `a` to `c` avoiding
`{v0, b}`, a path `q` from `b` to `c` avoiding `{v0, a}`, truncate `q` at its first hit `w` on
`p`, split `p` at `w` into `P_L` and `P_R`, and find a bridge in `G - {v0, w}` between `P_L`
and `Q_0 ∪ P_R`. Both landing cases (`Q_0` or `P_R`) assemble four pairwise disjoint connected
branch sets pairwise joined by edges.
-/

open SimpleGraph OMA.S_opg_high_connectivity_no_k_n
open scoped Classical

namespace OMA.Proof_opg_high_connectivity_no_k_n_R1_H1_R2_H1

private lemma induce_connected_of_walk {V : Type} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) : (G.induce {x : V | x ∈ w.support}).Connected := by
  have hreach : ∀ {a b : V} (p : G.Walk a b) (S : Set V)
      (hp : ∀ x ∈ p.support, x ∈ S),
      (G.induce S).Reachable ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩ := by
    intro a b p S hp
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy q ih =>
      have hx : x ∈ S := hp x (by simp)
      have hy : y ∈ S := hp y (by simp)
      have hq : ∀ t ∈ q.support, t ∈ S := fun t ht => hp t (by simp [ht])
      exact SimpleGraph.Reachable.trans
        (SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))
        (ih hq)
  have hto_start : ∀ {a b : V} (p : G.Walk a b) (x : V) (hx : x ∈ p.support),
      (G.induce {z : V | z ∈ p.support}).Reachable
        ⟨a, p.start_mem_support⟩ ⟨x, hx⟩ := by
    intro a b p x hx
    exact hreach (p.takeUntil x hx) {z : V | z ∈ p.support}
      (fun z hz => p.support_takeUntil_subset_support hx hz)
  rw [SimpleGraph.connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, ⟨⟨u, w.start_mem_support⟩⟩⟩
  exact (hto_start w x hx).symm.trans (hto_start w y hy)

private lemma induce_connected_union {V : Type} {G : SimpleGraph V} {A B : Set V}
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) (hxy : G.Adj x y) :
    (G.induce (A ∪ B)).Connected := by
  have liftA : ∀ a (ha : a ∈ A),
      (G.induce (A ∪ B)).Reachable ⟨a, Or.inl ha⟩ ⟨x, Or.inl hx⟩ := by
    intro a ha
    obtain ⟨p⟩ := hA.preconnected ⟨a, ha⟩ ⟨x, hx⟩
    exact ⟨p.map (⟨fun u => ⟨u.1, Or.inl u.2⟩, fun h => h⟩ :
      G.induce A →g G.induce (A ∪ B))⟩
  have liftB : ∀ b (hb : b ∈ B),
      (G.induce (A ∪ B)).Reachable ⟨y, Or.inr hy⟩ ⟨b, Or.inr hb⟩ := by
    intro b hb
    obtain ⟨p⟩ := hB.preconnected ⟨y, hy⟩ ⟨b, hb⟩
    exact ⟨p.map (⟨fun u => ⟨u.1, Or.inr u.2⟩, fun h => h⟩ :
      G.induce B →g G.induce (A ∪ B))⟩
  have hbridge : (G.induce (A ∪ B)).Reachable ⟨x, Or.inl hx⟩ ⟨y, Or.inr hy⟩ :=
    SimpleGraph.Adj.reachable (show (G.induce (A ∪ B)).Adj ⟨x, Or.inl hx⟩ ⟨y, Or.inr hy⟩ from hxy)
  rw [SimpleGraph.connected_iff]
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_, ⟨⟨x, Or.inl hx⟩⟩⟩
  have hu' : (G.induce (A ∪ B)).Reachable ⟨u, hu⟩ ⟨x, Or.inl hx⟩ := by
    rcases hu with huA | huB
    · exact liftA u huA
    · exact (liftB u huB).symm.trans hbridge.symm
  have hv' : (G.induce (A ∪ B)).Reachable ⟨x, Or.inl hx⟩ ⟨v, hv⟩ := by
    rcases hv with hvA | hvB
    · exact (liftA v hvA).symm
    · exact hbridge.trans (liftB v hvB)
  exact hu'.trans hv'

private lemma induce_connected_singleton {V : Type} {G : SimpleGraph V} (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨⟨v, rfl⟩⟩⟩
  have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
    (Set.mem_singleton_iff.mp b.2).symm)
  rw [hab]

private lemma walk_avoiding {V : Type} [Fintype V] {G : SimpleGraph V}
    (hconn : IsKVertexConnected G 4) (X : Finset V) (hX : X.card < 4)
    {a b : V} (ha : a ∉ X) (hb : b ∉ X) :
    ∃ p : G.Walk a b, p.IsPath ∧ ∀ z ∈ p.support, z ∉ X := by
  have hc : (G.induce ((X : Set V)ᶜ)).Connected := hconn.2 X hX
  obtain ⟨q, hq⟩ := (hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩).exists_isPath
  let e : G.induce ((X : Set V)ᶜ) ↪g G := SimpleGraph.Embedding.induce _
  refine ⟨q.map e.toHom, ?_, ?_⟩
  · exact (SimpleGraph.Walk.isPath_map_iff_of_injective (f := e.toHom) e.injective).mpr hq
  · intro z hz
    have hz' : z ∈ (q.map e.toHom).support := hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz'
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hz'
    exact hy

private lemma first_hit {V : Type} {G : SimpleGraph V} {b c : V}
    (q : G.Walk b c) (S : Set V) (hb : b ∉ S) (hc : c ∈ S) :
    ∃ (u w : V) (q' : G.Walk b u),
      G.Adj u w ∧ w ∈ S ∧ w ∈ q.support ∧
      (∀ z ∈ q'.support, z ∉ S) ∧ (∀ z ∈ q'.support, z ∈ q.support) := by
  induction q with
  | nil => exact absurd hc hb
  | @cons x y z hxy r ih =>
    by_cases hy : y ∈ S
    · exact ⟨x, y, SimpleGraph.Walk.nil, hxy, hy, by simp,
        fun t ht => by simp at ht; exact ht ▸ hb, fun t ht => by simp at ht; simp [ht]⟩
    · obtain ⟨u, w, q', huw, hwS, hwr, hq'S, hq'r⟩ := ih hy hc
      refine ⟨u, w, SimpleGraph.Walk.cons hxy q', huw, hwS, by simp [hwr], ?_, ?_⟩
      · intro t ht
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact hb
        · exact hq'S t ht
      · intro t ht
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht ⊢
        rcases ht with rfl | ht
        · exact Or.inl rfl
        · exact Or.inr (hq'r t ht)

private lemma split_path_at {V : Type} {G : SimpleGraph V} {a c w : V}
    (p : G.Walk a c) (hp : p.IsPath) (hw : w ∈ p.support) (hwa : w ≠ a) :
    ∃ (uL : V) (pL : G.Walk a uL),
      G.Adj uL w ∧
      (∀ z ∈ pL.support, z ∈ p.support) ∧
      w ∉ pL.support ∧
      (w = c ∨
        ∃ (vR : V) (pR : G.Walk vR c),
          G.Adj w vR ∧
          (∀ z ∈ pR.support, z ∈ p.support) ∧
          w ∉ pR.support ∧
          Disjoint {z : V | z ∈ pL.support} {z : V | z ∈ pR.support}) := by
  induction p with
  | nil =>
    simp at hw
    exact absurd hw hwa
  | @cons x y z hxy r ih =>
    have hr_path : r.IsPath := hp.of_cons
    have hx_not_r : x ∉ r.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    by_cases hwy : w = y
    · subst hwy
      refine ⟨x, SimpleGraph.Walk.nil, hxy, fun t ht => by simp at ht; simp [ht],
        by simpa using hwa, ?_⟩
      cases r with
      | nil => exact Or.inl rfl
      | @cons _ vR _ hwv r' =>
        right
        have hw_not_r' : w ∉ r'.support := by
          have hnd := hr_path.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        refine ⟨vR, r', hwv, fun t ht => by simp [ht], hw_not_r', ?_⟩
        rw [Set.disjoint_left]
        intro t htL htR
        simp at htL
        subst htL
        exact hx_not_r (SimpleGraph.Walk.support_cons hwv r' ▸ List.mem_cons_of_mem w htR)
    · have hwr : w ∈ r.support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        exact hw.resolve_left hwa
      obtain ⟨uL, pL, huL, hpL_sub, hw_not_pL, hrest⟩ := ih hr_path hwr hwy
      refine ⟨uL, SimpleGraph.Walk.cons hxy pL, huL, ?_, ?_, ?_⟩
      · intro t ht
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht ⊢
        rcases ht with rfl | ht
        · exact Or.inl rfl
        · exact Or.inr (hpL_sub t ht)
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
        exact ⟨hwa, hw_not_pL⟩
      · rcases hrest with rfl | ⟨vR, pR, hwv, hpR_sub, hw_not_pR, hdisj⟩
        · exact Or.inl rfl
        · right
          refine ⟨vR, pR, hwv, fun t ht => by simp [hpR_sub t ht], hw_not_pR, ?_⟩
          rw [Set.disjoint_left]
          intro t htL htR
          change t ∈ (SimpleGraph.Walk.cons hxy pL).support at htL
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at htL
          rcases htL with rfl | htL
          · exact hx_not_r (hpR_sub t htR)
          · exact Set.disjoint_left.mp hdisj htL htR

private lemma three_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
    (hconn : IsKVertexConnected G 4) (v0 : V) :
    ∃ a b c : V, G.Adj v0 a ∧ G.Adj v0 b ∧ G.Adj v0 c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let N : Finset V := Finset.univ.filter (fun x => G.Adj v0 x)
  have hN : 4 ≤ N.card := by
    by_contra hlt
    push Not at hlt
    have hcard_ins : (insert v0 N).card ≤ 4 := by
      have := Finset.card_insert_le v0 N
      omega
    have hex : ∃ u : V, u ∉ insert v0 N := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ ⊆ insert v0 N := fun u _ => hall u
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      have := hconn.1
      omega
    obtain ⟨u, hu⟩ := hex
    have huv0 : u ≠ v0 := fun h => hu (Finset.mem_insert.mpr (Or.inl h))
    have huN : u ∉ N := fun h => hu (Finset.mem_insert.mpr (Or.inr h))
    have hv0N : v0 ∉ N := by simp [N]
    obtain ⟨p, _, hpN⟩ := walk_avoiding hconn N hlt hv0N huN
    cases p with
    | nil => exact huv0 rfl
    | @cons _ z _ hv0z _ =>
      have hzN : z ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hv0z⟩
      exact hpN z (by simp) hzN
  have h3 : 3 ≤ N.card := by omega
  obtain ⟨s, hsN, hscard⟩ := Finset.exists_subset_card_eq h3
  rw [Finset.card_eq_three] at hscard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hscard
  have ha : G.Adj v0 a := (Finset.mem_filter.mp (hsN (by simp))).2
  have hb : G.Adj v0 b := (Finset.mem_filter.mp (hsN (by simp))).2
  have hc : G.Adj v0 c := (Finset.mem_filter.mp (hsN (by simp))).2
  exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩

private lemma minor_K4_of_four_sets {V : Type} {G : SimpleGraph V}
    (B0 B1 B2 B3 : Set V)
    (hne0 : B0.Nonempty) (hne1 : B1.Nonempty) (hne2 : B2.Nonempty) (hne3 : B3.Nonempty)
    (hd01 : Disjoint B0 B1) (hd02 : Disjoint B0 B2) (hd03 : Disjoint B0 B3)
    (hd12 : Disjoint B1 B2) (hd13 : Disjoint B1 B3) (hd23 : Disjoint B2 B3)
    (hc0 : (G.induce B0).Connected) (hc1 : (G.induce B1).Connected)
    (hc2 : (G.induce B2).Connected) (hc3 : (G.induce B3).Connected)
    (hj01 : ∃ x ∈ B0, ∃ y ∈ B1, G.Adj x y)
    (hj02 : ∃ x ∈ B0, ∃ y ∈ B2, G.Adj x y)
    (hj03 : ∃ x ∈ B0, ∃ y ∈ B3, G.Adj x y)
    (hj12 : ∃ x ∈ B1, ∃ y ∈ B2, G.Adj x y)
    (hj13 : ∃ x ∈ B1, ∃ y ∈ B3, G.Adj x y)
    (hj23 : ∃ x ∈ B2, ∃ y ∈ B3, G.Adj x y) :
    IsMinor (⊤ : SimpleGraph (Fin 4)) G := by
  let B : Fin 4 → Set V := ![B0, B1, B2, B3]
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [B, Disjoint.symm]
  · intro i; fin_cases i <;> assumption
  · intro i j hij
    have hne : i ≠ j := SimpleGraph.ne_of_adj _ hij
    fin_cases i <;> fin_cases j <;> dsimp only [B]
    all_goals try exact absurd rfl hne
    · exact hj01
    · exact hj02
    · exact hj03
    · obtain ⟨x, hx, y, hy, h⟩ := hj01; exact ⟨y, hy, x, hx, h.symm⟩
    · exact hj12
    · exact hj13
    · obtain ⟨x, hx, y, hy, h⟩ := hj02; exact ⟨y, hy, x, hx, h.symm⟩
    · obtain ⟨x, hx, y, hy, h⟩ := hj12; exact ⟨y, hy, x, hx, h.symm⟩
    · exact hj23
    · obtain ⟨x, hx, y, hy, h⟩ := hj03; exact ⟨y, hy, x, hx, h.symm⟩
    · obtain ⟨x, hx, y, hy, h⟩ := hj13; exact ⟨y, hy, x, hx, h.symm⟩
    · obtain ⟨x, hx, y, hy, h⟩ := hj23; exact ⟨y, hy, x, hx, h.symm⟩

end OMA.Proof_opg_high_connectivity_no_k_n_R1_H1_R2_H1

open OMA.Proof_opg_high_connectivity_no_k_n_R1_H1_R2_H1 in
theorem OMA.solution : OMA.R_opg_high_connectivity_no_k_n_R1_H1_R2.H1 := by
  intro V _ G hconn
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by have := hconn.1; omega)
  obtain ⟨v0⟩ := hneV
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := three_neighbors hconn v0
  have hav0 : a ≠ v0 := (G.ne_of_adj ha).symm
  have hbv0 : b ≠ v0 := (G.ne_of_adj hb).symm
  have hcv0 : c ≠ v0 := (G.ne_of_adj hc).symm
  -- Path p from a to c avoiding {v0, b}
  have hX1 : ({v0, b} : Finset V).card < 4 := by
    have := Finset.card_insert_le v0 ({b} : Finset V)
    simp at this
    omega
  obtain ⟨p, hp_path, hp_avoid⟩ := walk_avoiding hconn {v0, b} hX1 (a := a) (b := c)
    (by simp [hav0, hab]) (by simp [hcv0, hbc.symm])
  -- Path q from b to c avoiding {v0, a}
  have hX2 : ({v0, a} : Finset V).card < 4 := by
    have := Finset.card_insert_le v0 ({a} : Finset V)
    simp at this
    omega
  obtain ⟨q, _, hq_avoid⟩ := walk_avoiding hconn {v0, a} hX2 (a := b) (b := c)
    (by simp [hbv0, hab.symm]) (by simp [hcv0, hac.symm])
  -- First hit w of q on p.support
  have hb_not_p : b ∉ p.support := fun h => hp_avoid b h (by simp)
  obtain ⟨uq, w, q0, huqw, hwp, hwq, hq0_not_p, hq0_sub⟩ :=
    first_hit q {z : V | z ∈ p.support} hb_not_p p.end_mem_support
  have hwa : w ≠ a := fun h => hq_avoid w hwq (by simp [h])
  have hwv0 : w ≠ v0 := fun h => hp_avoid w hwp (by simp [h])
  -- Split p at w
  obtain ⟨uL, pL, huLw, hpL_sub, hw_not_pL, hsplit⟩ := split_path_at p hp_path hwp hwa
  let PL : Set V := {z : V | z ∈ pL.support}
  let Q0 : Set V := {z : V | z ∈ q0.support}
  have ha_PL : a ∈ PL := pL.start_mem_support
  have huL_PL : uL ∈ PL := pL.end_mem_support
  have hb_Q0 : b ∈ Q0 := q0.start_mem_support
  have huq_Q0 : uq ∈ Q0 := q0.end_mem_support
  have hv0_not_PL : v0 ∉ PL := fun h => hp_avoid v0 (hpL_sub v0 h) (by simp)
  have hv0_not_Q0 : v0 ∉ Q0 := fun h => hq_avoid v0 (hq0_sub v0 h) (by simp)
  have hw_not_Q0 : w ∉ Q0 := fun h => hq0_not_p w h hwp
  have hd_PL_Q0 : Disjoint PL Q0 := by
    rw [Set.disjoint_left]
    intro z hzL hzQ
    exact hq0_not_p z hzQ (hpL_sub z hzL)
  -- Walk r from a to b avoiding {v0, w}
  have hX3 : ({v0, w} : Finset V).card < 4 := by
    have := Finset.card_insert_le v0 ({w} : Finset V)
    simp at this
    omega
  have hbw : b ≠ w := fun h => hb_not_p (h ▸ hwp)
  obtain ⟨r, _, hr_avoid⟩ := walk_avoiding hconn {v0, w} hX3 (a := a) (b := b)
    (by simp [hav0, hwa.symm]) (by simp [hbv0, hbw])
  rcases hsplit with rfl | ⟨vR, pR, hwvR, hpR_sub, hw_not_pR, hd_PL_PR⟩
  · -- Subcase w = c: B_set = Q0
    have ha_not_Q0 : a ∉ Q0 := fun h => Set.disjoint_left.mp hd_PL_Q0 ha_PL h
    obtain ⟨ur, y, r1, hury, hyQ0, _, hr1_not_Q0, hr1_sub⟩ := first_hit r Q0 ha_not_Q0 hb_Q0
    by_cases hur_PL : ur ∈ PL
    · -- Direct edge ur ∈ PL to y ∈ Q0
      exact minor_K4_of_four_sets PL Q0 {w} {v0}
        ⟨a, ha_PL⟩ ⟨b, hb_Q0⟩ ⟨w, rfl⟩ ⟨v0, rfl⟩
        hd_PL_Q0
        (Set.disjoint_singleton_right.mpr hw_not_pL)
        (Set.disjoint_singleton_right.mpr hv0_not_PL)
        (Set.disjoint_singleton_right.mpr hw_not_Q0)
        (Set.disjoint_singleton_right.mpr hv0_not_Q0)
        (Set.disjoint_singleton.mpr hwv0)
        (induce_connected_of_walk pL)
        (induce_connected_of_walk q0)
        (induce_connected_singleton w)
        (induce_connected_singleton v0)
        ⟨ur, hur_PL, y, hyQ0, hury⟩
        ⟨uL, huL_PL, w, rfl, huLw⟩
        ⟨a, ha_PL, v0, rfl, ha.symm⟩
        ⟨uq, huq_Q0, w, rfl, huqw⟩
        ⟨b, hb_Q0, v0, rfl, hb.symm⟩
        ⟨w, rfl, v0, rfl, hc.symm⟩
    · -- Bridge r2 from ur to x ∈ PL inside r1.reverse
      obtain ⟨vr, x, r2, hvrx, hxPL, _, hr2_not_PL, hr2_sub⟩ :=
        first_hit r1.reverse PL hur_PL ha_PL
      let I : Set V := {z : V | z ∈ r2.support}
      have hI_sub_r : ∀ z ∈ I, z ∈ r.support := fun z hz =>
        hr1_sub z (by simpa [SimpleGraph.Walk.support_reverse] using hr2_sub z hz)
      have hI_not_Q0 : Disjoint I Q0 := by
        rw [Set.disjoint_left]
        intro z hzI hzQ
        exact hr1_not_Q0 z (by simpa [SimpleGraph.Walk.support_reverse] using hr2_sub z hzI) hzQ
      have hv0_not_I : v0 ∉ I := fun h => hr_avoid v0 (hI_sub_r v0 h) (by simp)
      have hw_not_I : w ∉ I := fun h => hr_avoid w (hI_sub_r w h) (by simp)
      exact minor_K4_of_four_sets (PL ∪ I) Q0 {w} {v0}
        ⟨a, Or.inl ha_PL⟩ ⟨b, hb_Q0⟩ ⟨w, rfl⟩ ⟨v0, rfl⟩
        (Set.disjoint_union_left.mpr ⟨hd_PL_Q0, hI_not_Q0⟩)
        (Set.disjoint_singleton_right.mpr (not_or.mpr ⟨hw_not_pL, hw_not_I⟩))
        (Set.disjoint_singleton_right.mpr (by simp [hv0_not_PL, hv0_not_I]))
        (Set.disjoint_singleton_right.mpr hw_not_Q0)
        (Set.disjoint_singleton_right.mpr hv0_not_Q0)
        (Set.disjoint_singleton.mpr hwv0)
        (induce_connected_union (induce_connected_of_walk pL) (induce_connected_of_walk r2)
          hxPL r2.end_mem_support hvrx.symm)
        (induce_connected_of_walk q0)
        (induce_connected_singleton w)
        (induce_connected_singleton v0)
        ⟨ur, Or.inr r2.start_mem_support, y, hyQ0, hury⟩
        ⟨uL, Or.inl huL_PL, w, rfl, huLw⟩
        ⟨a, Or.inl ha_PL, v0, rfl, ha.symm⟩
        ⟨uq, huq_Q0, w, rfl, huqw⟩
        ⟨b, hb_Q0, v0, rfl, hb.symm⟩
        ⟨w, rfl, v0, rfl, hc.symm⟩
  · -- Subcase w ≠ c with PR = pR.support
    let PR : Set V := {z : V | z ∈ pR.support}
    have hc_PR : c ∈ PR := pR.end_mem_support
    have hvR_PR : vR ∈ PR := pR.start_mem_support
    have hv0_not_PR : v0 ∉ PR := fun h => hp_avoid v0 (hpR_sub v0 h) (by simp)
    have hd_PR_Q0 : Disjoint PR Q0 := by
      rw [Set.disjoint_left]
      intro z hzR hzQ
      exact hq0_not_p z hzQ (hpR_sub z hzR)
    have hd_PL_Bset : Disjoint PL (Q0 ∪ PR) := Set.disjoint_union_right.mpr ⟨hd_PL_Q0, hd_PL_PR⟩
    have ha_not_Bset : a ∉ Q0 ∪ PR := fun h => Set.disjoint_left.mp hd_PL_Bset ha_PL h
    obtain ⟨ur, y, r1, hury, hyB, _, hr1_not_B, hr1_sub⟩ :=
      first_hit r (Q0 ∪ PR) ha_not_Bset (Or.inl hb_Q0)
    by_cases hur_PL : ur ∈ PL
    · rcases hyB with hyQ0 | hyPR
      · -- Case 1 (direct edge PL to Q0)
        exact minor_K4_of_four_sets PL Q0 ({w} ∪ PR) {v0}
          ⟨a, ha_PL⟩ ⟨b, hb_Q0⟩ ⟨c, Or.inr hc_PR⟩ ⟨v0, rfl⟩
          hd_PL_Q0
          (Set.disjoint_union_right.mpr ⟨Set.disjoint_singleton_right.mpr hw_not_pL, hd_PL_PR⟩)
          (Set.disjoint_singleton_right.mpr hv0_not_PL)
          (Set.disjoint_union_right.mpr ⟨Set.disjoint_singleton_right.mpr hw_not_Q0, hd_PR_Q0.symm⟩)
          (Set.disjoint_singleton_right.mpr hv0_not_Q0)
          (Set.disjoint_singleton_right.mpr (not_or.mpr ⟨hwv0.symm, hv0_not_PR⟩))
          (induce_connected_of_walk pL)
          (induce_connected_of_walk q0)
          (induce_connected_union (induce_connected_singleton w) (induce_connected_of_walk pR)
            rfl hvR_PR hwvR)
          (induce_connected_singleton v0)
          ⟨ur, hur_PL, y, hyQ0, hury⟩
          ⟨uL, huL_PL, w, Or.inl rfl, huLw⟩
          ⟨a, ha_PL, v0, rfl, ha.symm⟩
          ⟨uq, huq_Q0, w, Or.inl rfl, huqw⟩
          ⟨b, hb_Q0, v0, rfl, hb.symm⟩
          ⟨c, Or.inr hc_PR, v0, rfl, hc.symm⟩
      · -- Case 2 (direct edge PL to PR)
        exact minor_K4_of_four_sets PL (Q0 ∪ {w}) PR {v0}
          ⟨a, ha_PL⟩ ⟨b, Or.inl hb_Q0⟩ ⟨c, hc_PR⟩ ⟨v0, rfl⟩
          (Set.disjoint_union_right.mpr ⟨hd_PL_Q0, Set.disjoint_singleton_right.mpr hw_not_pL⟩)
          hd_PL_PR
          (Set.disjoint_singleton_right.mpr hv0_not_PL)
          (Set.disjoint_union_left.mpr ⟨hd_PR_Q0.symm, Set.disjoint_singleton_left.mpr hw_not_pR⟩)
          (Set.disjoint_singleton_right.mpr (not_or.mpr ⟨hv0_not_Q0, hwv0.symm⟩))
          (Set.disjoint_singleton_right.mpr hv0_not_PR)
          (induce_connected_of_walk pL)
          (induce_connected_union (induce_connected_of_walk q0) (induce_connected_singleton w)
            huq_Q0 rfl huqw)
          (induce_connected_of_walk pR)
          (induce_connected_singleton v0)
          ⟨uL, huL_PL, w, Or.inr rfl, huLw⟩
          ⟨ur, hur_PL, y, hyPR, hury⟩
          ⟨a, ha_PL, v0, rfl, ha.symm⟩
          ⟨w, Or.inr rfl, vR, hvR_PR, hwvR⟩
          ⟨b, Or.inl hb_Q0, v0, rfl, hb.symm⟩
          ⟨c, hc_PR, v0, rfl, hc.symm⟩
    · -- Bridge r2 from ur to x ∈ PL inside r1.reverse
      obtain ⟨vr, x, r2, hvrx, hxPL, _, hr2_not_PL, hr2_sub⟩ :=
        first_hit r1.reverse PL hur_PL ha_PL
      let I : Set V := {z : V | z ∈ r2.support}
      have hI_sub_r1 : ∀ z ∈ I, z ∈ r1.support := fun z hz => by
        simpa [SimpleGraph.Walk.support_reverse] using hr2_sub z hz
      have hI_sub_r : ∀ z ∈ I, z ∈ r.support := fun z hz => hr1_sub z (hI_sub_r1 z hz)
      have hI_not_Q0 : Disjoint I Q0 := by
        rw [Set.disjoint_left]
        intro z hzI hzQ
        exact hr1_not_B z (hI_sub_r1 z hzI) (Or.inl hzQ)
      have hI_not_PR : Disjoint I PR := by
        rw [Set.disjoint_left]
        intro z hzI hzR
        exact hr1_not_B z (hI_sub_r1 z hzI) (Or.inr hzR)
      have hI_not_PL : Disjoint I PL := by
        rw [Set.disjoint_left]
        intro z hzI hzL
        exact hr2_not_PL z hzI hzL
      have hv0_not_I : v0 ∉ I := fun h => hr_avoid v0 (hI_sub_r v0 h) (by simp)
      have hw_not_I : w ∉ I := fun h => hr_avoid w (hI_sub_r w h) (by simp)
      rcases hyB with hyQ0 | hyPR
      · -- Case 1 (bridge to Q0): B0 = PL ∪ I, B1 = Q0, B2 = {w} ∪ PR, B3 = {v0}
        exact minor_K4_of_four_sets (PL ∪ I) Q0 ({w} ∪ PR) {v0}
          ⟨a, Or.inl ha_PL⟩ ⟨b, hb_Q0⟩ ⟨c, Or.inr hc_PR⟩ ⟨v0, rfl⟩
          (Set.disjoint_union_left.mpr ⟨hd_PL_Q0, hI_not_Q0⟩)
          (Set.disjoint_union_left.mpr
            ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_singleton_right.mpr hw_not_pL, hd_PL_PR⟩,
             Set.disjoint_union_right.mpr ⟨Set.disjoint_singleton_right.mpr hw_not_I, hI_not_PR⟩⟩)
          (Set.disjoint_singleton_right.mpr (by simp [hv0_not_PL, hv0_not_I]))
          (Set.disjoint_union_right.mpr ⟨Set.disjoint_singleton_right.mpr hw_not_Q0, hd_PR_Q0.symm⟩)
          (Set.disjoint_singleton_right.mpr hv0_not_Q0)
          (Set.disjoint_singleton_right.mpr (not_or.mpr ⟨hwv0.symm, hv0_not_PR⟩))
          (induce_connected_union (induce_connected_of_walk pL) (induce_connected_of_walk r2)
            hxPL r2.end_mem_support hvrx.symm)
          (induce_connected_of_walk q0)
          (induce_connected_union (induce_connected_singleton w) (induce_connected_of_walk pR)
            rfl hvR_PR hwvR)
          (induce_connected_singleton v0)
          ⟨ur, Or.inr r2.start_mem_support, y, hyQ0, hury⟩
          ⟨uL, Or.inl huL_PL, w, Or.inl rfl, huLw⟩
          ⟨a, Or.inl ha_PL, v0, rfl, ha.symm⟩
          ⟨uq, huq_Q0, w, Or.inl rfl, huqw⟩
          ⟨b, hb_Q0, v0, rfl, hb.symm⟩
          ⟨c, Or.inr hc_PR, v0, rfl, hc.symm⟩
      · -- Case 2 (bridge to PR): B0 = PL, B1 = Q0 ∪ {w}, B2 = PR ∪ I, B3 = {v0}
        exact minor_K4_of_four_sets PL (Q0 ∪ {w}) (PR ∪ I) {v0}
          ⟨a, ha_PL⟩ ⟨b, Or.inl hb_Q0⟩ ⟨c, Or.inl hc_PR⟩ ⟨v0, rfl⟩
          (Set.disjoint_union_right.mpr ⟨hd_PL_Q0, Set.disjoint_singleton_right.mpr hw_not_pL⟩)
          (Set.disjoint_union_right.mpr ⟨hd_PL_PR, hI_not_PL.symm⟩)
          (Set.disjoint_singleton_right.mpr hv0_not_PL)
          (Set.disjoint_union_left.mpr
            ⟨Set.disjoint_union_right.mpr ⟨hd_PR_Q0.symm, hI_not_Q0.symm⟩,
             Set.disjoint_union_right.mpr ⟨Set.disjoint_singleton_left.mpr hw_not_pR,
               Set.disjoint_singleton_left.mpr hw_not_I⟩⟩)
          (Set.disjoint_singleton_right.mpr (not_or.mpr ⟨hv0_not_Q0, hwv0.symm⟩))
          (Set.disjoint_singleton_right.mpr (by simp [hv0_not_PR, hv0_not_I]))
          (induce_connected_of_walk pL)
          (induce_connected_union (induce_connected_of_walk q0) (induce_connected_singleton w)
            huq_Q0 rfl huqw)
          (induce_connected_union (induce_connected_of_walk pR) (induce_connected_of_walk r2)
            hyPR r2.start_mem_support hury.symm)
          (induce_connected_singleton v0)
          ⟨uL, huL_PL, w, Or.inr rfl, huLw⟩
          ⟨x, hxPL, vr, Or.inr r2.end_mem_support, hvrx.symm⟩
          ⟨a, ha_PL, v0, rfl, ha.symm⟩
          ⟨w, Or.inr rfl, vR, Or.inl hvR_PR, hwvR⟩
          ⟨b, Or.inl hb_Q0, v0, rfl, hb.symm⟩
          ⟨c, Or.inl hc_PR, v0, rfl, hc.symm⟩
