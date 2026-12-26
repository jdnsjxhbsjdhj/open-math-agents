import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H1_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H1.R1.H1`

Proves the first pillar of `BipGHLM` (Gao-Huo-Liu-Ma 2022 Theorem 3.1 / Liu-Ma 2018
Theorem 1.5, bipartite case): given a minimal counterexample `(G, col, x, y, k)` (`k >= 2`,
`d(x) <= d(y)`, `¬ G.Adj x y`, `G + xy` 2-connected, `d(v) >= k + 1` for `v ∉ {x, y}`),
either `G` contains `k` consecutive `(x, y)`-paths, or `|V(G)| >= 4`, `G` itself is
2-connected, and `G - y` contains a maximal induced complete bipartite core `Q = (Q1, Q2)`
with `x ∈ Q2`, `|Q1| >= |Q2| >= 2`.
-/

namespace Erdos556BipGHLMH1

open SimpleGraph Finset
open scoped Classical

private def BipGHLMFin (N : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Fin n → Bool),
    3 ≤ n →
    n + G.edgeFinset.card ≤ N →
    (∀ u v, G.Adj u v → col u ≠ col v) →
    ∀ (x y : Fin n), x ≠ y → ¬ G.Adj x y →
      let Gxy : SimpleGraph (Fin n) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
      (Gxy.Connected ∧ ∀ v : Fin n, (Gxy.induce {w | w ≠ v}).Connected) →
      ∀ k : ℕ, 1 ≤ k →
        (∀ v : Fin n, v ≠ x → v ≠ y →
          k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card) →
        ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
          ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

private def IsMaxCore {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (x y : Fin n) (Q1 Q2 : Finset (Fin n)) : Prop :=
  x ∈ Q2 ∧ y ∉ Q1 ∧ y ∉ Q2 ∧
  Disjoint Q1 Q2 ∧
  2 ≤ Q2.card ∧ Q2.card ≤ Q1.card ∧
  (∀ u ∈ Q1, col u = !col x) ∧
  (∀ u ∈ Q2, col u = col x) ∧
  (∀ u ∈ Q1, ∀ v ∈ Q2, G.Adj u v) ∧
  (∀ v : Fin n, v ∉ Q1 → v ∉ Q2 → v ≠ y →
    (Q1.filter fun w => G.Adj v w).card ≤ Q2.card ∧
    (Q2.filter fun w => G.Adj v w).card ≤ Q2.card - 1)

/-- Transport `BipGHLMFin` to any finite type `V`, automatically deleting edge `xy` if present. -/
private lemma bipGHLM_of_fintype {N : ℕ} (hIH : BipGHLMFin N)
    {V : Type*} [Fintype V]
    (H : SimpleGraph V) (col : V → Bool)
    (hV3 : 3 ≤ Fintype.card V)
    (hN : Fintype.card V + H.edgeFinset.card ≤ N)
    (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (x y : V) (hxy : x ≠ y)
    (h2c : (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected ∧
      ∀ v : V, ((H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {w | w ≠ v}).Connected)
    (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : V => H.Adj v w).card) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : H.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
  let H0 : SimpleGraph V := H \ SimpleGraph.fromEdgeSet {s(x, y)}
  have hH0_le : H0 ≤ H := sdiff_le
  have hH0_edges : H0.edgeFinset.card ≤ H.edgeFinset.card := by
    refine Finset.card_le_card fun e he => ?_
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hH0_le he
  have hH0_sup : H0 ⊔ SimpleGraph.fromEdgeSet {s(x, y)} = H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := by
    ext u v; simp only [H0, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]; tauto
  have hH0_nadj : ¬ H0.Adj x y := by
    intro h; exact h.2 (by simp [SimpleGraph.fromEdgeSet_adj, hxy])
  have hH0_deg : ∀ v : V, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : V => H0.Adj v w).card := by
    intro v hvx hvy
    have heq : (Finset.univ.filter fun w : V => H0.Adj v w) =
        (Finset.univ.filter fun w : V => H.Adj v w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, H0,
        SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, ?_⟩
        rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact hvx rfl
        · exact hvy rfl
    rw [heq]; exact hdeg v hvx hvy
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := H0.comap e.symm
  have hE_eq : G'.edgeFinset.card = H0.edgeFinset.card := by
    refine Finset.card_bij (fun s _ => s.map e.symm) ?_ ?_ ?_
    · intro s hs; induction s using Sym2.ind with
      | _ u v => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet, G', comap_adj] at hs ⊢; exact hs
    · intro s1 _ s2 _ h; exact Sym2.map.injective e.symm.injective h
    · intro s hs; refine ⟨s.map e, ?_, by simp [Sym2.map_map]⟩
      induction s using Sym2.ind with
      | _ u v => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet, G', comap_adj,
          Equiv.symm_apply_apply] at hs ⊢; exact hs
  let Hxy := H0 ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
  let Gxy' := G' ⊔ SimpleGraph.fromEdgeSet {s(e x, e y)}
  have hadj_iff : ∀ u v : V, Hxy.Adj u v ↔ Gxy'.Adj (e u) (e v) := by
    intro u v
    simp only [Hxy, Gxy', G', SimpleGraph.sup_adj, SimpleGraph.comap_adj, Equiv.symm_apply_apply,
      SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq, e.injective.eq_iff]
  let iso : Hxy ≃g Gxy' := ⟨e, fun {u v} => (hadj_iff u v).symm⟩
  have h2cH0 : Hxy.Connected ∧ ∀ v : V, (Hxy.induce {w | w ≠ v}).Connected := by
    simpa only [Hxy, hH0_sup] using h2c
  have h2c' : Gxy'.Connected ∧ ∀ v : Fin (Fintype.card V), (Gxy'.induce {w | w ≠ v}).Connected := by
    refine ⟨?_, ?_⟩
    · haveI : Nonempty (Fin (Fintype.card V)) := ⟨e x⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      obtain ⟨w⟩ := h2cH0.1.preconnected (e.symm u) (e.symm v)
      have h1 : iso (e.symm u) = u := e.apply_symm_apply u
      have h2' : iso (e.symm v) = v := e.apply_symm_apply v
      rw [← h1, ← h2']; exact (w.map iso.toHom).reachable
    · intro v
      have hv_conn := h2cH0.2 (e.symm v)
      let isoV : (Hxy.induce {w | w ≠ e.symm v}) ≃g (Gxy'.induce {w | w ≠ v}) :=
        { toFun := fun ⟨u, hu⟩ => ⟨e u, fun h => hu (e.injective (by rwa [e.apply_symm_apply]))⟩
          invFun := fun ⟨u, hu⟩ => ⟨e.symm u, fun h => hu (by rw [← e.apply_symm_apply u, h, e.apply_symm_apply])⟩
          left_inv := fun ⟨u, _⟩ => Subtype.ext (e.symm_apply_apply u)
          right_inv := fun ⟨u, _⟩ => Subtype.ext (e.apply_symm_apply u)
          map_rel_iff' := fun {u w} => (hadj_iff u.1 w.1).symm }
      haveI : Nonempty ↑({w : Fin (Fintype.card V) | w ≠ v}) := by
        obtain ⟨u⟩ := hv_conn.nonempty; exact ⟨isoV u⟩
      refine SimpleGraph.Connected.mk fun u w => ?_
      obtain ⟨p⟩ := hv_conn.preconnected (isoV.symm u) (isoV.symm w)
      have h1 : isoV (isoV.symm u) = u := isoV.apply_symm_apply u
      have h2' : isoV (isoV.symm w) = w := isoV.apply_symm_apply w
      rw [← h1, ← h2']; exact (p.map isoV.toHom).reachable
  have hdeg' : ∀ v : Fin (Fintype.card V), v ≠ e x → v ≠ e y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin (Fintype.card V) => G'.Adj v w).card := by
    intro v hvx hvy
    have h1 := hH0_deg (e.symm v) (fun h => hvx (by rw [← e.apply_symm_apply v, h]))
      (fun h => hvy (by rw [← e.apply_symm_apply v, h]))
    have heq : (Finset.univ.filter fun w : V => H0.Adj (e.symm v) w).card =
        (Finset.univ.filter fun w : Fin (Fintype.card V) => G'.Adj v w).card := by
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G',
          SimpleGraph.comap_adj, Equiv.symm_apply_apply] at hw ⊢; exact hw
      · intro w1 _ w2 _ h; exact e.injective h
      · intro w hw; refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G', SimpleGraph.comap_adj] at hw ⊢
        exact hw
    omega
  obtain ⟨ℓ, hℓ2, hP⟩ := hIH (Fintype.card V) G' (fun v => col (e.symm v)) hV3
    (by convert (show Fintype.card V + G'.edgeFinset.card ≤ N by omega))
    (fun u v h => hcol _ _ h.1) (e x) (e y)
    (fun h => hxy (e.injective h)) (by simp [G', hH0_nadj]) h2c' k hk
    (fun v hvx hvy => by convert hdeg' v hvx hvy)
  refine ⟨ℓ, hℓ2, fun j hj => ?_⟩
  obtain ⟨P, hPp, hPl⟩ := hP j hj
  let hom : G' →g H := ⟨e.symm, fun h => hH0_le h⟩
  let Q : H.Walk x y := (P.map hom).copy (e.symm_apply_apply x) (e.symm_apply_apply y)
  have hQp : Q.IsPath := by
    have h1 : (P.map hom).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact hPp.support_nodup.map e.symm.injective
    simpa [Q] using h1
  exact ⟨Q, hQp, by simp [Q, hPl]⟩

/-- Induced subgraph has at most as many edges as the ambient graph. -/
private lemma card_edgeFinset_induce_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) [Fintype S] :
    (G.induce S).edgeFinset.card ≤ G.edgeFinset.card := by
  refine Finset.card_le_card_of_injOn (fun e => e.map Subtype.val) ?_ ?_
  · intro e he; induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet] at he
      rw [Finset.mem_coe, mem_edgeFinset]; dsimp only
      rw [Sym2.map_mk, mem_edgeSet]; exact he
  · intro e1 _ e2 _ h; exact Sym2.map.injective Subtype.val_injective h

/-- Monochromatic contraction of `S` into `none` on `Option {v // v ∈ T}` (`Disjoint S T`). -/
private def monoContract {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    SimpleGraph (Option {v : Fin n // v ∈ T}) where
  Adj u v := match u, v with
    | none, none => False
    | none, some b => ∃ w ∈ S, G.Adj w b.1
    | some a, none => ∃ w ∈ S, G.Adj a.1 w
    | some a, some b => G.Adj a.1 b.1
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h
    · obtain ⟨w, hw, hadj⟩ := h; exact ⟨w, hw, hadj.symm⟩
    · obtain ⟨w, hw, hadj⟩ := h; exact ⟨w, hw, hadj.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u
    · exact h
    · exact G.loopless.irrefl _ h⟩

private lemma monoContract_bipartite {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (S T : Finset (Fin n)) (c : Bool) (hSc : ∀ w ∈ S, col w = c) :
    let col' : Option {v : Fin n // v ∈ T} → Bool := fun | none => c | some a => col a.1
    ∀ u v, (monoContract G S T).Adj u v → col' u ≠ col' v := by
  intro col' u v hadj
  cases u <;> cases v
  · exact False.elim hadj
  · obtain ⟨w, hw, h⟩ := hadj; dsimp only [col']; rw [← hSc w hw]; exact hcol w _ h
  · obtain ⟨w, hw, h⟩ := hadj; dsimp only [col']; rw [← hSc w hw]; exact hcol _ w h
  · exact hcol _ _ hadj

/-- Every edge of `monoContract G S T` injects into `G.edgeFinset` when `Disjoint S T`. -/
private lemma monoContract_edges_le {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n))
    (hdisj : Disjoint S T) :
    (monoContract G S T).edgeFinset.card ≤ G.edgeFinset.card := by
  let H := monoContract G S T
  let E_TT := H.edgeFinset.filter fun e => (none : Option {v : Fin n // v ∈ T}) ∉ e
  let E_ST := H.edgeFinset.filter fun e => (none : Option {v : Fin n // v ∈ T}) ∈ e
  have hpart : H.edgeFinset.card = E_TT.card + E_ST.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := H.edgeFinset) (p := fun e => (none : Option {v : Fin n // v ∈ T}) ∉ e)
    have heq : H.edgeFinset.filter (fun e => ¬ (none : Option {v : Fin n // v ∈ T}) ∉ e) = E_ST := by
      ext e; simp [E_ST]
    rw [heq] at h; exact h.symm
  let G_TT := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ T
  let G_ST := G.edgeFinset.filter fun e => (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∈ T)
  have hG_disj : Disjoint G_TT G_ST := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have hT := (Finset.mem_filter.mp h1).2
    obtain ⟨u, hue, huS⟩ := (Finset.mem_filter.mp h2).2.1
    exact Finset.disjoint_left.mp hdisj huS (hT u hue)
  have hG_sub : G_TT ∪ G_ST ⊆ G.edgeFinset := by
    intro e he; rcases Finset.mem_union.mp he with h | h <;> exact (Finset.mem_filter.mp h).1
  have h1_le : E_TT.card ≤ G_TT.card := by
    let emb : Sym2 {v : Fin n // v ∈ T} → Sym2 (Option {v : Fin n // v ∈ T}) := Sym2.map some
    have hsub : E_TT ⊆ ((G.induce (T : Set (Fin n))).edgeFinset).image emb := by
      intro e he
      have hhe := (Finset.mem_filter.mp he).1
      have hne := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ u v =>
        cases u with
        | none => exact (hne (Sym2.mem_mk_left _ _)).elim
        | some a =>
          cases v with
          | none => exact (hne (Sym2.mem_mk_right _ _)).elim
          | some b =>
            refine Finset.mem_image.mpr ⟨s(a, b), ?_, rfl⟩
            simp only [mem_edgeFinset, mem_edgeSet, comap_adj] at hhe ⊢
            exact hhe
    have hcard1 : E_TT.card ≤ (G.induce (T : Set (Fin n))).edgeFinset.card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hcard2 : (G.induce (T : Set (Fin n))).edgeFinset.card ≤ G_TT.card := by
      refine Finset.card_le_card_of_injOn (fun e => e.map Subtype.val) ?_ ?_
      · intro e he; induction e using Sym2.ind with
        | _ a b =>
          rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet] at he
          rw [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset]; dsimp only
          rw [Sym2.map_mk, mem_edgeSet]
          refine ⟨he, fun v hv => ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact a.2
          · exact b.2
      · intro e1 _ e2 _ h; exact Sym2.map.injective Subtype.val_injective h
    exact le_trans hcard1 hcard2
  have h2_le : E_ST.card ≤ G_ST.card := by
    let B := (Finset.univ : Finset {v : Fin n // v ∈ T}).filter fun b => ∃ w ∈ S, G.Adj w b.1
    have hE_eq : E_ST.card ≤ B.card := by
      have hsub : E_ST ⊆ B.image (fun b => s((none : Option {v : Fin n // v ∈ T}), some b)) := by
        intro e he
        have hhe := (Finset.mem_filter.mp he).1
        have hin := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ u v =>
          cases u with
          | none =>
            cases v with
            | none =>
              rw [mem_edgeFinset, mem_edgeSet] at hhe
              exact False.elim hhe
            | some b =>
              rw [mem_edgeFinset, mem_edgeSet] at hhe
              exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhe⟩, rfl⟩
          | some a =>
            cases v with
            | none =>
              rw [mem_edgeFinset, mem_edgeSet] at hhe
              obtain ⟨w, hw, hadj⟩ := hhe
              exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, hw, hadj.symm⟩⟩, Sym2.eq_swap⟩
            | some b =>
              rcases Sym2.mem_iff.mp hin with h | h <;> cases h
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hB_le : B.card ≤ G_ST.card := by
      let pick : {v : Fin n // v ∈ T} → Sym2 (Fin n) := fun b =>
        if h : ∃ w ∈ S, G.Adj w b.1 then s(Classical.choose h, b.1) else s(b.1, b.1)
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro b hb
        rw [Finset.mem_coe] at hb ⊢
        have hEx : ∃ w ∈ S, G.Adj w b.1 := (Finset.mem_filter.mp hb).2
        have hspec := Classical.choose_spec hEx
        rw [Finset.mem_filter]
        refine ⟨?_, ⟨Classical.choose hEx, ?_, hspec.1⟩, ⟨b.1, ?_, b.2⟩⟩
        · simp only [pick, dif_pos hEx, mem_edgeFinset, mem_edgeSet]; exact hspec.2
        · simp only [pick, dif_pos hEx]; exact Sym2.mem_mk_left _ _
        · simp only [pick, dif_pos hEx]; exact Sym2.mem_mk_right _ _
      · intro b1 hb1 b2 hb2 heq
        have hEx1 : ∃ w ∈ S, G.Adj w b1.1 := (Finset.mem_filter.mp hb1).2
        have hEx2 : ∃ w ∈ S, G.Adj w b2.1 := (Finset.mem_filter.mp hb2).2
        have hs1 := (Classical.choose_spec hEx1).1
        have hs2 := (Classical.choose_spec hEx2).1
        simp only [pick, dif_pos hEx1, dif_pos hEx2, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext h2
        · exact (Finset.disjoint_left.mp hdisj hs1 (h1 ▸ b2.2)).elim
    exact le_trans hE_eq hB_le
  calc H.edgeFinset.card = E_TT.card + E_ST.card := hpart
    _ ≤ G_TT.card + G_ST.card := Nat.add_le_add h1_le h2_le
    _ = (G_TT ∪ G_ST).card := (Finset.card_union_of_disjoint hG_disj).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hG_sub

/-- Lift a walk in `monoContract G S T` avoiding `none` to a walk in `G` with matching support. -/
private lemma lift_monoContract_avoid_none {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {u1 u2 : {v : Fin n // v ∈ T}}
    (W : (monoContract G S T).Walk (some u1) (some u2)) (hno : none ∉ W.support) :
    ∃ Q : G.Walk u1.1 u2.1, Q.length = W.length ∧
      (∀ z ∈ Q.support, ∃ z' : {v : Fin n // v ∈ T}, z'.1 = z ∧ some z' ∈ W.support) ∧
      (W.IsPath → Q.IsPath) := by
  have haux : ∀ {a b : Option {v : Fin n // v ∈ T}}
      (W : (monoContract G S T).Walk a b)
      (ua : {v : Fin n // v ∈ T}) (ub : {v : Fin n // v ∈ T}),
      a = some ua → b = some ub → none ∉ W.support →
      ∃ Q : G.Walk ua.1 ub.1, Q.length = W.length ∧
        (∀ z ∈ Q.support, ∃ z' : {v : Fin n // v ∈ T}, z'.1 = z ∧ some z' ∈ W.support) ∧
        (W.IsPath → Q.IsPath) := by
    intro a b W
    induction W with
    | @nil x =>
      intro ua ub ha hb _
      have heq : ua = ub := Option.some.inj (ha.symm.trans hb)
      subst heq
      refine ⟨SimpleGraph.Walk.nil, rfl, ?_, fun _ => SimpleGraph.Walk.IsPath.nil⟩
      intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact ⟨ua, hz.symm, by simp [ha]⟩
    | @cons x0 x1 x2 h01 r ih =>
      intro ua ub ha hb hno
      subst ha
      cases x1 with
      | none =>
        exfalso; apply hno
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support r)
      | some mid =>
        have hno_r : none ∉ r.support := fun hm => hno (List.mem_cons_of_mem _ hm)
        obtain ⟨Q0, hQ0l, hQ0s, hQ0p⟩ := ih mid ub rfl hb hno_r
        have hadjG : G.Adj ua.1 mid.1 := h01
        refine ⟨SimpleGraph.Walk.cons hadjG Q0, by simp [hQ0l], ?_, ?_⟩
        · intro z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hr
          · exact ⟨ua, rfl, List.mem_cons_self⟩
          · obtain ⟨z', hz1, hz2⟩ := hQ0s z hr
            exact ⟨z', hz1, List.mem_cons_of_mem _ hz2⟩
        · intro hWp
          have hnd := hWp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          refine SimpleGraph.Walk.IsPath.cons (hQ0p hWp.of_cons) ?_
          intro hmem
          obtain ⟨z', hz1, hz2⟩ := hQ0s ua.1 hmem
          have : z' = ua := Subtype.ext hz1
          rw [this] at hz2; exact hnd.1 hz2
  exact haux W u1 u2 rfl rfl hno

/-- Lift a simple path from `none` to `some y'` in `monoContract G S T` to a simple path in `G`
from some `p ∈ S` to `y'.1`, internally inside `T` and of the same length. -/
private lemma lift_monoContract_path {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (hdisj : Disjoint S T) {y' : {v : Fin n // v ∈ T}}
    (P : (monoContract G S T).Walk none (some y')) (hPp : P.IsPath) :
    ∃ p ∈ S, ∃ Q : G.Walk p y'.1, Q.IsPath ∧ Q.length = P.length ∧
      ∀ v ∈ Q.support, v = p ∨ v ∈ T := by
  cases P with
  | cons hadj rest =>
    rename_i u
    cases u with
    | none => exact False.elim hadj
    | some a =>
      have hnone_not : none ∉ rest.support := by
        have hnd : (SimpleGraph.Walk.cons hadj rest).support.Nodup := hPp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      obtain ⟨p, hpS, hpa⟩ := hadj
      obtain ⟨Q0, hQ0l, hQ0s, hQ0p⟩ := lift_monoContract_avoid_none rest hnone_not
      have hp_not : p ∉ Q0.support := by
        intro hm
        obtain ⟨z', hz1, _⟩ := hQ0s p hm
        exact Finset.disjoint_left.mp hdisj hpS (hz1 ▸ z'.2)
      refine ⟨p, hpS, SimpleGraph.Walk.cons hpa Q0,
        SimpleGraph.Walk.IsPath.cons (hQ0p hPp.of_cons) hp_not,
        by change Q0.length + 1 = rest.length + 1; rw [hQ0l], ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hr
      · exact Or.inl rfl
      · obtain ⟨z', hz1, _⟩ := hQ0s v hr
        exact Or.inr (hz1 ▸ z'.2)

/-- Replace any `s(x, y)` step in a `G ⊔ {s(x, y)}` walk by a fixed `G`-walk between `x` and `y`. -/
private lemma reachable_of_sup_edge {V : Type*} {G : SimpleGraph V} {x y : V}
    (hxy : G.Reachable x y) {u v : V}
    (h : (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Reachable u v) : G.Reachable u v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases hab with hG | hE
    · exact (SimpleGraph.Adj.reachable hG).trans ih
    · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
      rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy.trans ih
      · exact hxy.symm.trans ih

/-- First-hit prefix of a walk from `u` to a target set `A` (`v ∈ A`). -/
private lemma walk_first_hit {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (A : Finset V) {u v : V} (W : G.Walk u v) (hv : v ∈ A) :
    ∃ a ∈ A, ∃ P : G.Walk u a, ∀ w ∈ P.support, w = a ∨ w ∉ A := by
  induction W with
  | nil =>
    exact ⟨_, hv, SimpleGraph.Walk.nil, fun w hw => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact Or.inl hw⟩
  | @cons x y z hxy rest ih =>
    by_cases hx : x ∈ A
    · exact ⟨x, hx, SimpleGraph.Walk.nil, fun w hw => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact Or.inl hw⟩
    · obtain ⟨a, ha, P, hP⟩ := ih hv
      exact ⟨a, ha, SimpleGraph.Walk.cons hxy P, fun w hw => by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hr
        · exact Or.inr hx
        · exact hP w hr⟩

/-- Concatenate two simple paths sharing ONLY their junction vertex `b`. -/
private lemma append_isPath_of_disj {V : Type*} {G : SimpleGraph V} {u b v : V}
    (P : G.Walk u b) (Q : G.Walk b v) (hP : P.IsPath) (hQ : Q.IsPath)
    (hdisj : ∀ w ∈ P.support, w ∈ Q.support → w = b) :
    (P.append Q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hP.support_nodup, hQ.support_nodup.sublist (List.tail_sublist _), ?_⟩
  intro w1 hwP w2 hwQt heq
  subst heq
  have hwQ : w1 ∈ Q.support := List.mem_of_mem_tail hwQt
  have hwb : w1 = b := hdisj w1 hwP hwQ
  subst hwb
  cases Q with
  | nil => simp at hwQt
  | cons _ rest =>
    have hnd := hQ.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    rw [SimpleGraph.Walk.support_cons] at hwQt
    exact hnd.1 hwQt

/-- Step 1: `|V(G)| >= 4`, `G` is connected, and either `G` has `k` consecutive `(x, y)`-paths
or `G` itself is 2-connected. -/
private lemma step1_two_connected {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hn : 3 ≤ n) (hIH : BipGHLMFin (n + G.edgeFinset.card - 1))
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y : Fin n) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (h2c : (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected ∧
      ∀ v : Fin n, ((G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {w | w ≠ v}).Connected)
    (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card) :
    (∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j) ∨
    (4 ≤ n ∧ G.Connected ∧ ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected) := by
  have hz_ex : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
    have hcard : ({x, y} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      have : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      simp only [Fintype.card_fin]; omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨z, fun h => hz (by simp [h]), fun h => hz (by simp [h])⟩
  obtain ⟨z0, hz0x, hz0y⟩ := hz_ex
  have hn4 : 4 ≤ n := by
    have hd := hdeg z0 hz0x hz0y
    have hsub : (Finset.univ.filter fun w : Fin n => G.Adj z0 w) ⊆ Finset.univ.erase z0 := by
      intro w hw; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm, Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
    omega
  let Gxy := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
  have hG_conn : G.Connected := by
    obtain ⟨w1⟩ := (h2c.2 y).preconnected ⟨x, hxy⟩ ⟨z0, hz0y⟩
    obtain ⟨w2⟩ := (h2c.2 x).preconnected ⟨z0, hz0x⟩ ⟨y, hxy.symm⟩
    let φ1 : (Gxy.induce {w | w ≠ y}) →g G :=
      ⟨Subtype.val, fun {u v} h => by
        rcases h with hG | hE
        · exact hG
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
          rcases hE.1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact (v.2 h).elim
          · exact (u.2 h).elim⟩
    let φ2 : (Gxy.induce {w | w ≠ x}) →g G :=
      ⟨Subtype.val, fun {u v} h => by
        rcases h with hG | hE
        · exact hG
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
          rcases hE.1 with ⟨h, _⟩ | ⟨_, h⟩
          · exact (u.2 h).elim
          · exact (v.2 h).elim⟩
    have hrxy : G.Reachable x y := ((w1.map φ1).append (w2.map φ2)).reachable
    haveI : Nonempty (Fin n) := ⟨x⟩
    exact SimpleGraph.Connected.mk fun u v => reachable_of_sup_edge hrxy (h2c.1.preconnected u v)
  by_cases hG2c : ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected
  · exact Or.inr ⟨hn4, hG_conn, hG2c⟩
  · left
    push_neg at hG2c
    obtain ⟨b, hb_disc⟩ := hG2c
    have hbx : b ≠ x := by
      intro h; rw [h] at hb_disc; apply hb_disc
      have hsame : G.induce {w | w ≠ x} = Gxy.induce {w | w ≠ x} := by
        ext u v; simp only [comap_adj, Gxy, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · exact Or.inl
        · rintro (h | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩)
          · exact h
          · exact (u.2 h).elim
          · exact (v.2 h).elim
      rw [hsame]; exact h2c.2 x
    have hby : b ≠ y := by
      intro h; rw [h] at hb_disc; apply hb_disc
      have hsame : G.induce {w | w ≠ y} = Gxy.induce {w | w ≠ y} := by
        ext u v; simp only [comap_adj, Gxy, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · exact Or.inl
        · rintro (h | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩)
          · exact h
          · exact (v.2 h).elim
          · exact (u.2 h).elim
      rw [hsame]; exact h2c.2 y
    let Gb := G.induce {w : Fin n | w ≠ b}
    let C1 : Finset (Fin n) := Finset.univ.filter fun w =>
      ∃ hw : w ≠ b, Gb.Reachable ⟨x, hbx.symm⟩ ⟨w, hw⟩
    let C2 : Finset (Fin n) := (Finset.univ.erase b) \ C1
    have hxC1 : x ∈ C1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbx.symm, SimpleGraph.Reachable.refl _⟩
    have hb_notC1 : b ∉ C1 := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hb_notC2 : b ∉ C2 := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    have hy_notC1 : y ∉ C1 := by
      intro hy1
      obtain ⟨_, hrxy⟩ := (Finset.mem_filter.mp hy1).2
      apply hb_disc
      haveI : Nonempty ↑({w : Fin n | w ≠ b}) := ⟨⟨x, hbx.symm⟩⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hr : (Gb ⊔ SimpleGraph.fromEdgeSet {s(⟨x, hbx.symm⟩, ⟨y, hby.symm⟩)}).Reachable u v := by
        obtain ⟨w⟩ := (h2c.2 b).preconnected u v
        have hle : Gxy.induce {w : Fin n | w ≠ b} ≤
            Gb ⊔ SimpleGraph.fromEdgeSet {s(⟨x, hbx.symm⟩, ⟨y, hby.symm⟩)} := by
          intro a c h; rcases h with hG | hE
          · exact Or.inl hG
          · right; simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE ⊢
            refine ⟨?_, fun heq => hE.2 (congrArg Subtype.val heq)⟩
            rcases hE.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        exact (w.map (SimpleGraph.Hom.ofLE hle)).reachable
      exact reachable_of_sup_edge hrxy hr
    have hyC2 : y ∈ C2 := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hby.symm, Finset.mem_univ _⟩, hy_notC1⟩
    have hdisj12 : Disjoint C1 C2 := Finset.disjoint_sdiff
    have hno_cross : ∀ u ∈ C1, ∀ v ∈ C2, ¬ G.Adj u v := by
      intro u hu v hv hadj
      have hv_ne : v ≠ b := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).1
      obtain ⟨hu_ne, hru⟩ := (Finset.mem_filter.mp hu).2
      have hrv : Gb.Reachable ⟨x, hbx.symm⟩ ⟨v, hv_ne⟩ :=
        hru.trans (SimpleGraph.Adj.reachable (show Gb.Adj ⟨u, hu_ne⟩ ⟨v, hv_ne⟩ from hadj))
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ne, hrv⟩)
    have hC2_conn : ∀ w ∈ C2, ∃ hw : w ≠ b, Gb.Reachable ⟨y, hby.symm⟩ ⟨w, hw⟩ := by
      intro w hw
      have hwb : w ≠ b := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
      refine ⟨hwb, ?_⟩
      obtain ⟨W⟩ := (h2c.2 b).preconnected ⟨w, hwb⟩ ⟨y, hby.symm⟩
      let A : Finset {z : Fin n // z ≠ b} := {⟨x, hbx.symm⟩, ⟨y, hby.symm⟩}
      obtain ⟨a, haA, P, hP⟩ := walk_first_hit A W (by simp [A])
      have haux2 : ∀ {u1 u2 : {z : Fin n // z ≠ b}} (Q : (Gxy.induce {z | z ≠ b}).Walk u1 u2),
          (∀ z ∈ Q.support, z = u2 ∨ z ∉ A) → Gb.Reachable u1 u2 := by
        intro u1 u2 Q
        induction Q with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons p1 p2 p3 h12 rest ih =>
          intro hsupp
          by_cases heq : p1 = p3
          · subst heq; exact SimpleGraph.Reachable.refl _
          · have hp1_not : p1 ∉ A := (hsupp p1 List.mem_cons_self).resolve_left heq
            have hG : Gb.Adj p1 p2 := by
              rcases h12 with h | hE
              · exact h
              · exfalso; apply hp1_not
                simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
                rcases hE.1 with ⟨h1, _⟩ | ⟨h1, _⟩
                · have hpeq : p1 = ⟨x, hbx.symm⟩ := Subtype.ext h1
                  simp [A, hpeq]
                · have hpeq : p1 = ⟨y, hby.symm⟩ := Subtype.ext h1
                  simp [A, hpeq]
            exact (SimpleGraph.Adj.reachable hG).trans (ih (fun z hz => hsupp z (List.mem_cons_of_mem _ hz)))
      have hP_G := haux2 P hP
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at haA
      rcases haA with rfl | rfl
      · exfalso; exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb, hP_G.symm⟩)
      · exact hP_G.symm
    have hpart_card : C1.card + C2.card = n - 1 := by
      have hsub : C1 ⊆ Finset.univ.erase b := fun w hw =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, Finset.mem_univ _⟩
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
      dsimp only [C2]; omega
    have hsolve_side : ∀ (S1 S2 : Finset (Fin n)) (r1 r2 : Fin n)
        (hr1 : r1 ∈ S1) (hr2 : r2 ∈ S2) (hb1 : b ∉ S1) (hb2 : b ∉ S2), Disjoint S1 S2 →
        (∀ w : Fin n, w ≠ b → w ∈ S1 ∨ w ∈ S2) →
        (∀ u ∈ S1, ∀ v ∈ S2, ¬ G.Adj u v) →
        (∀ w ∈ S1, ∃ hw : w ≠ b, Gb.Reachable ⟨r1, fun h => hb1 (h ▸ hr1)⟩ ⟨w, hw⟩) →
        (r1 = x ∧ r2 = y ∨ r1 = y ∧ r2 = x) →
        2 ≤ S1.card →
        ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
          ∃ P : G.Walk r1 r2, P.IsPath ∧ P.length = ℓ + 2 * j := by
      intro S1 S2 r1 r2 hr1 hr2 hb1 hb2 hdisj hcov hnc hS1c hxy_pair hS1_ge2
      have hr1b : r1 ≠ b := fun h => hb1 (h ▸ hr1)
      have hr2b : r2 ≠ b := fun h => hb2 (h ▸ hr2)
      let T1 : Finset (Fin n) := insert b S1
      let H1 : SimpleGraph {v : Fin n // v ∈ T1} := G.induce (T1 : Set (Fin n))
      let r1' : {v : Fin n // v ∈ T1} := ⟨r1, Finset.mem_insert_of_mem hr1⟩
      let b' : {v : Fin n // v ∈ T1} := ⟨b, Finset.mem_insert_self _ _⟩
      have hr1b' : r1' ≠ b' := fun h => hr1b (congrArg Subtype.val h)
      have hT1_card : Fintype.card {v : Fin n // v ∈ T1} = S1.card + 1 := by
        rw [Fintype.card_coe, Finset.card_insert_of_notMem hb1]
      have hT1_lt : T1.card < n := by
        have hnot : r2 ∉ T1 := by
          simp only [T1, Finset.mem_insert, not_or]
          exact ⟨hr2b, Finset.disjoint_right.mp hdisj hr2⟩
        have hle : (insert r2 T1).card ≤ n := by
          simpa using Finset.card_le_univ (insert r2 T1)
        rw [Finset.card_insert_of_notMem hnot] at hle; omega
      have hnbr_in_T1 : ∀ u ∈ S1, ∀ w : Fin n, G.Adj u w → w ∈ T1 := by
        intro u hu w hadj
        by_cases hwb : w = b
        · rw [hwb]; exact Finset.mem_insert_self _ _
        · rcases hcov w hwb with hw1 | hw2
          · exact Finset.mem_insert_of_mem hw1
          · exact (hnc u hu w hw2 hadj).elim
      let H1e := H1 ⊔ SimpleGraph.fromEdgeSet {s(r1', b')}
      have hS1_reach_H1 : ∀ (u v : {w : Fin n // w ∈ T1}), u.1 ∈ S1 → v.1 ∈ S1 →
          ∃ W : H1.Walk u v, ∀ z ∈ W.support, z.1 ∈ S1 := by
        intro u v hu hv
        obtain ⟨hub, hru⟩ := hS1c u.1 hu
        obtain ⟨hvb, hrv⟩ := hS1c v.1 hv
        obtain ⟨W⟩ := hru.symm.trans hrv
        have hstay : ∀ {p q : {z : Fin n // z ≠ b}} (P : Gb.Walk p q), p.1 ∈ S1 →
            ∀ z ∈ P.support, z.1 ∈ S1 := by
          intro p q P
          induction P with
          | nil => intro hp z hz; simp at hz; rwa [hz]
          | @cons a c d hac rest ih =>
            intro ha
            have hc : c.1 ∈ S1 := by
              rcases hcov c.1 c.2 with hc1 | hc2
              · exact hc1
              · exact (hnc a.1 ha c.1 hc2 hac).elim
            intro z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hr
            · exact ha
            · exact ih hc z hr
        have hW_in := hstay W hu
        have hlift : ∀ {p q : {z : Fin n // z ≠ b}} (P : Gb.Walk p q)
            (hp : p.1 ∈ S1) (hq : q.1 ∈ S1),
            (∀ z ∈ P.support, z.1 ∈ S1) →
            ∃ W' : H1.Walk ⟨p.1, Finset.mem_insert_of_mem hp⟩ ⟨q.1, Finset.mem_insert_of_mem hq⟩,
              ∀ z ∈ W'.support, z.1 ∈ S1 := by
          intro p q P
          induction P with
          | nil => intro hp hq _; exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp at hz; rw [hz]; exact hp⟩
          | @cons a c d hac rest ih =>
            intro ha hd hall
            have hc : c.1 ∈ S1 := hall c (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
            obtain ⟨W', hW'⟩ := ih hc hd (fun z hz => hall z (List.mem_cons_of_mem _ hz))
            have hacH1 : H1.Adj ⟨a.1, Finset.mem_insert_of_mem ha⟩ ⟨c.1, Finset.mem_insert_of_mem hc⟩ := hac
            exact ⟨SimpleGraph.Walk.cons hacH1 W', fun z hz => by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hr
              · exact ha
              · exact hW' z hr⟩
        exact hlift W hu hv hW_in
      have hH1e_2c : H1e.Connected ∧ ∀ v : {w : Fin n // w ∈ T1}, (H1e.induce {w | w ≠ v}).Connected := by
        have hconn : H1e.Connected := by
          haveI : Nonempty {w : Fin n // w ∈ T1} := ⟨r1'⟩
          refine SimpleGraph.Connected.mk fun u v => ?_
          have hto_r1 : ∀ z : {w : Fin n // w ∈ T1}, H1e.Reachable z r1' := by
            intro z
            by_cases hzb : z = b'
            · rw [hzb]; exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, hr1b'.symm]))
            · have hzS1 : z.1 ∈ S1 := (Finset.mem_insert.mp z.2).resolve_left (fun h => hzb (Subtype.ext h))
              obtain ⟨W, _⟩ := hS1_reach_H1 z r1' hzS1 hr1
              exact (W.map (SimpleGraph.Hom.ofLE le_sup_left)).reachable
          exact (hto_r1 u).trans (hto_r1 v).symm
        refine ⟨hconn, fun v => ?_⟩
        by_cases hvb : v = b'
        · subst hvb
          haveI : Nonempty ↑({w : {z : Fin n // z ∈ T1} | w ≠ b'}) := ⟨⟨r1', hr1b'⟩⟩
          refine SimpleGraph.Connected.mk fun u w => ?_
          have huS : u.1.1 ∈ S1 := (Finset.mem_insert.mp u.1.2).resolve_left (fun h => u.2 (Subtype.ext h))
          have hwS : w.1.1 ∈ S1 := (Finset.mem_insert.mp w.1.2).resolve_left (fun h => w.2 (Subtype.ext h))
          obtain ⟨W, hWS⟩ := hS1_reach_H1 u.1 w.1 huS hwS
          have haux : ∀ {p q : {z : Fin n // z ∈ T1}} (P : H1.Walk p q)
              (hp : p ≠ b') (hq : q ≠ b'), (∀ z ∈ P.support, z.1 ∈ S1) →
              (H1e.induce {z | z ≠ b'}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
            intro p q P
            induction P with
            | nil => intro hp hq _; exact SimpleGraph.Reachable.refl _
            | @cons a c d hac rest ih =>
              intro ha hd hall
              have hcS : c.1 ∈ S1 := hall c (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
              have hc : c ≠ b' := fun h => hb1 (by have h' : c.1 = b := congrArg Subtype.val h; rwa [← h'])
              exact (SimpleGraph.Adj.reachable (show (H1e.induce {z | z ≠ b'}).Adj ⟨a, ha⟩ ⟨c, hc⟩ from Or.inl hac)).trans
                (ih hc hd (fun z hz => hall z (List.mem_cons_of_mem _ hz)))
          exact haux W u.2 w.2 hWS
        · have hvS : v.1 ∈ S1 := (Finset.mem_insert.mp v.2).resolve_left (fun h => hvb (Subtype.ext h))
          haveI : Nonempty ↑({w : {z : Fin n // z ∈ T1} | w ≠ v}) := ⟨⟨b', fun h => hvb h.symm⟩⟩
          have hto_b : ∀ u : {w : {z : Fin n // z ∈ T1} // w ≠ v},
              (H1e.induce {w | w ≠ v}).Reachable u ⟨b', fun h => hvb h.symm⟩ := by
            intro u
            by_cases hub : u.1 = b'
            · exact (Subtype.ext hub : u = ⟨b', fun h => hvb h.symm⟩) ▸ SimpleGraph.Reachable.refl _
            · by_cases hur : u.1 = r1'
              · exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, hur, hr1b']))
              · have huS : u.1.1 ∈ S1 := (Finset.mem_insert.mp u.1.2).resolve_left (fun h => hub (Subtype.ext h))
                have huv : u.1.1 ≠ v.1 := fun h => u.2 (Subtype.ext h)
                have hr2v : r2 ≠ v.1 := fun h => Finset.disjoint_left.mp hdisj hvS (h ▸ hr2)
                obtain ⟨W⟩ := (h2c.2 v.1).preconnected ⟨u.1.1, huv⟩ ⟨r2, hr2v⟩
                let Bset : Finset {z : Fin n // z ≠ v.1} :=
                  Finset.univ.filter fun z => z.1 = b ∨ z.1 = r1 ∨ z.1 ∈ S2
                obtain ⟨a, haB, P, hP⟩ := walk_first_hit Bset W (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr hr2)⟩)
                have hliftP2 : ∀ {p q : {z : Fin n // z ≠ v.1}}
                    (Q : (Gxy.induce {z | z ≠ v.1}).Walk p q)
                    (hpS : p.1 ∈ S1), q ∈ Bset → (∀ z ∈ Q.support, z = q ∨ z ∉ Bset) →
                    (H1e.induce {w | w ≠ v}).Reachable
                      ⟨⟨p.1, Finset.mem_insert_of_mem hpS⟩, fun h => p.2 (congrArg Subtype.val h)⟩
                      ⟨b', fun h => hvb h.symm⟩ := by
                  intro p q Q
                  induction Q with
                  | nil =>
                    intro hpS hqB _
                    have hmem := (Finset.mem_filter.mp hqB).2
                    rcases hmem with h1 | h1 | h1
                    · exact (hb1 (h1 ▸ hpS)).elim
                    · have hpeq : (⟨_, Finset.mem_insert_of_mem hpS⟩ : {w : Fin n // w ∈ T1}) = r1' := Subtype.ext h1
                      refine SimpleGraph.Adj.reachable (Or.inr ?_)
                      simp [SimpleGraph.fromEdgeSet_adj, hpeq, hr1b']
                    · exact (Finset.disjoint_left.mp hdisj hpS h1).elim
                  | @cons p1 p2 p3 h12 rest ih =>
                    intro hp1S hp3B hall
                    by_cases hp13 : p1 = p3
                    · subst hp13
                      have hmem := (Finset.mem_filter.mp hp3B).2
                      rcases hmem with h1 | h1 | h1
                      · exact (hb1 (h1 ▸ hp1S)).elim
                      · have hpeq : (⟨p1.1, Finset.mem_insert_of_mem hp1S⟩ : {w : Fin n // w ∈ T1}) = r1' := Subtype.ext h1
                        refine SimpleGraph.Adj.reachable (Or.inr ?_)
                        simp [SimpleGraph.fromEdgeSet_adj, hpeq, hr1b']
                      · exact (Finset.disjoint_left.mp hdisj hp1S h1).elim
                    · have hp1_not : p1 ∉ Bset := (hall p1 List.mem_cons_self).resolve_left hp13
                      have hp1_ne_r1 : p1.1 ≠ r1 := fun h => hp1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl h)⟩)
                      have hp1_ne_r2 : p1.1 ≠ r2 := fun h => Finset.disjoint_left.mp hdisj hp1S (h ▸ hr2)
                      have hG12 : G.Adj p1.1 p2.1 := by
                        rcases h12 with hG | hE
                        · exact hG
                        · exfalso
                          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
                          rcases hxy_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · rcases hE.1 with ⟨h, _⟩ | ⟨h, _⟩
                            · exact hp1_ne_r1 h
                            · exact hp1_ne_r2 h
                          · rcases hE.1 with ⟨h, _⟩ | ⟨h, _⟩
                            · exact hp1_ne_r2 h
                            · exact hp1_ne_r1 h
                      by_cases hp2b : p2.1 = b
                      · have h2eq : (⟨p2.1, hnbr_in_T1 p1.1 hp1S p2.1 hG12⟩ : {w : Fin n // w ∈ T1}) = b' := Subtype.ext hp2b
                        have hadj : (H1e.induce {w | w ≠ v}).Adj
                            ⟨⟨p1.1, Finset.mem_insert_of_mem hp1S⟩, fun h => p1.2 (congrArg Subtype.val h)⟩
                            ⟨b', fun h => hvb h.symm⟩ := by
                          change H1e.Adj _ b'; rw [← h2eq]; exact Or.inl hG12
                        exact SimpleGraph.Adj.reachable hadj
                      · have hp2S : p2.1 ∈ S1 := by
                          rcases hcov p2.1 hp2b with h | h
                          · exact h
                          · exact (hnc p1.1 hp1S p2.1 h hG12).elim
                        have hadj : (H1e.induce {w | w ≠ v}).Adj
                            ⟨⟨p1.1, Finset.mem_insert_of_mem hp1S⟩, fun h => p1.2 (congrArg Subtype.val h)⟩
                            ⟨⟨p2.1, Finset.mem_insert_of_mem hp2S⟩, fun h => p2.2 (congrArg Subtype.val h)⟩ := Or.inl hG12
                        exact (SimpleGraph.Adj.reachable hadj).trans
                          (ih hp2S hp3B (fun z hz => hall z (List.mem_cons_of_mem _ hz)))
                exact hliftP2 P huS haB hP
          refine SimpleGraph.Connected.mk fun u w => (hto_b u).trans (hto_b w).symm
      have hH1_deg : ∀ v : {w : Fin n // w ∈ T1}, v ≠ r1' → v ≠ b' →
          k + 1 ≤ (Finset.univ.filter fun w : {z : Fin n // z ∈ T1} => H1.Adj v w).card := by
        intro v hvr hvb
        have hvS : v.1 ∈ S1 := (Finset.mem_insert.mp v.2).resolve_left (fun h => hvb (Subtype.ext h))
        have hv_ne_r1 : v.1 ≠ r1 := fun h => hvr (Subtype.ext h)
        have hv_ne_r2 : v.1 ≠ r2 := fun h => Finset.disjoint_left.mp hdisj hvS (h ▸ hr2)
        have hdg : k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v.1 w).card := by
          rcases hxy_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdeg v.1 hv_ne_r1 hv_ne_r2
          · exact hdeg v.1 hv_ne_r2 hv_ne_r1
        have heq : (Finset.univ.filter fun w : Fin n => G.Adj v.1 w).card =
            (Finset.univ.filter fun w : {z : Fin n // z ∈ T1} => H1.Adj v w).card := by
          refine Finset.card_bij (fun w hw => ⟨w, hnbr_in_T1 v.1 hvS w (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_
          · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw
          · intro w1 _ w2 _ h; exact congrArg Subtype.val h
          · intro w hw; refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, Subtype.ext rfl⟩
        omega
      have hE_le : H1.edgeFinset.card ≤ G.edgeFinset.card := card_edgeFinset_induce_le G (T1 : Set (Fin n))
      obtain ⟨ℓ1, hℓ1, hP1⟩ := bipGHLM_of_fintype hIH H1 (fun v => col v.1)
        (by rw [hT1_card]; omega)
        (by
          rw [hT1_card]
          dsimp only [T1] at hT1_lt
          rw [Finset.card_insert_of_notMem hb1] at hT1_lt
          exact le_trans (Nat.add_le_add (show S1.card + 1 ≤ n - 1 by omega) hE_le) (by omega))
        (fun u v h => hcol u.1 v.1 h) r1' b' hr1b' hH1e_2c k (by omega) hH1_deg
      have hbr2_ex : ∃ Q : G.Walk b r2, Q.IsPath ∧ ∀ z ∈ Q.support, z = b ∨ z ∈ S2 := by
        obtain ⟨W⟩ := hG_conn.preconnected r2 b
        have hex_walk : ∀ {p q : Fin n} (R : G.Walk p q), q = b → p ∈ S2 →
            ∃ Q : G.Walk p b, ∀ z ∈ Q.support, z = b ∨ z ∈ S2 := by
          intro p q R
          induction R with
          | nil => intro hqb hp; exact (hb2 (hqb ▸ hp)).elim
          | @cons u v _ huv rest ih =>
            intro hqb hu
            by_cases hvb : v = b
            · subst hvb
              exact ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil, fun z hz => by
                simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · exact Or.inr hu
                · exact Or.inl rfl⟩
            · have hvS2 : v ∈ S2 := by
                rcases hcov v hvb with hv1 | hv2
                · exact (hnc v hv1 u hu huv.symm).elim
                · exact hv2
              obtain ⟨Q0, hQ0⟩ := ih hqb hvS2
              exact ⟨SimpleGraph.Walk.cons huv Q0, fun z hz => by
                rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | hr
                · exact Or.inr hu
                · exact hQ0 z hr⟩
        obtain ⟨Q0, hQ0⟩ := hex_walk W rfl hr2
        let Qp := Q0.reverse.toPath
        refine ⟨Qp.1, Qp.2, fun z hz => hQ0 z ?_⟩
        have h1 : z ∈ Q0.reverse.support := SimpleGraph.Walk.support_toPath_subset Q0.reverse hz
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      obtain ⟨Qbr2, hQbr2_p, hQbr2_s⟩ := hbr2_ex
      refine ⟨ℓ1 + Qbr2.length, by omega, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hP1 j hj
      let hom : H1 →g G := ⟨Subtype.val, fun h => h⟩
      let Pm := P.map hom
      have hPm_p : Pm.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact hPp.support_nodup.map Subtype.val_injective
      have hdisj_PQ : ∀ w ∈ Pm.support, w ∈ Qbr2.support → w = b := by
        intro w hwP hwQ
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hwP
        obtain ⟨u, _, rfl⟩ := hwP
        rcases hQbr2_s u.1 hwQ with h | h
        · exact h
        · rcases Finset.mem_insert.mp u.2 with h1 | h1
          · exact h1
          · exact (Finset.disjoint_left.mp hdisj h1 h).elim
      refine ⟨Pm.append Qbr2, append_isPath_of_disj Pm Qbr2 hPm_p hQbr2_p hdisj_PQ, ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_map, hPl]; omega
    by_cases hC1_ge2 : 2 ≤ C1.card
    · exact hsolve_side C1 C2 x y hxC1 hyC2 hb_notC1 hb_notC2 hdisj12
        (fun w hwb => by
          by_cases h : w ∈ C1
          · exact Or.inl h
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwb, Finset.mem_univ _⟩, h⟩))
        hno_cross (fun w hw => (Finset.mem_filter.mp hw).2) (Or.inl ⟨rfl, rfl⟩) hC1_ge2
    · have hC2_ge2 : 2 ≤ C2.card := by omega
      obtain ⟨ℓ, hℓ2, hP⟩ := hsolve_side C2 C1 y x hyC2 hxC1 hb_notC2 hb_notC1 hdisj12.symm
        (fun w hwb => by
          by_cases h : w ∈ C1
          · exact Or.inr h
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwb, Finset.mem_univ _⟩, h⟩))
        (fun u hu v hv hadj => hno_cross v hv u hu hadj.symm)
        hC2_conn (Or.inr ⟨rfl, rfl⟩) hC2_ge2
      refine ⟨ℓ, hℓ2, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hP j hj
      exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩

/-- Step 2 (`case2` of GHLM): in 2-connected bipartite `G` (`d(x) <= d(y)`), either `G` contains
`k` consecutive `(x, y)`-paths, or `G - y` contains a 4-cycle through `x`. -/
private lemma step2_has_C4 {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hn4 : 4 ≤ n) (hIH : BipGHLMFin (n + G.edgeFinset.card - 1))
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y : Fin n) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hdxdy : (Finset.univ.filter fun w : Fin n => G.Adj x w).card ≤
      (Finset.univ.filter fun w : Fin n => G.Adj y w).card)
    (hG2c : G.Connected ∧ ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected)
    (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card) :
    (∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j) ∨
    (∃ x1 x2 a : Fin n, x1 ≠ x2 ∧ a ≠ x ∧ a ≠ y ∧
      G.Adj x x1 ∧ G.Adj x x2 ∧ G.Adj a x1 ∧ G.Adj a x2) := by
  let Nx : Finset (Fin n) := Finset.univ.filter fun w => G.Adj x w
  by_cases hC4 : ∃ a : Fin n, a ≠ x ∧ a ≠ y ∧ 2 ≤ (Nx.filter fun w => G.Adj a w).card
  · right
    obtain ⟨a, hax, hay, h2⟩ := hC4
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Nx.filter fun w => G.Adj a w).card)
    exact ⟨x1, x2, a, hx12, hax, hay, (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2,
      (Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2⟩
  · left
    push_neg at hC4
    have hNx_le1 : ∀ v : Fin n, v ≠ x → v ≠ y → (Nx.filter fun w => G.Adj v w).card ≤ 1 :=
      fun v hvx hvy => Nat.lt_succ_iff.mp (hC4 v hvx hvy)
    have hNx_ge2 : 2 ≤ Nx.card := by
      by_contra hlt
      by_cases h0 : Nx.card = 0
      · obtain ⟨W⟩ := hG2c.1.preconnected x y
        cases W with
        | nil => exact hxy rfl
        | @cons _ w _ hxw _ =>
          have : w ∈ Nx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩
          have := Finset.card_pos.mpr ⟨w, this⟩; omega
      · have h1 : Nx.card = 1 := by omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have huN : u ∈ Nx := by rw [hu]; exact Finset.mem_singleton_self u
        have hux : u ≠ x := (Finset.mem_filter.mp huN).2.ne.symm
        have huy : u ≠ y := fun h => hnadj (h ▸ (Finset.mem_filter.mp huN).2)
        obtain ⟨W⟩ := (hG2c.2 u).preconnected ⟨x, hux.symm⟩ ⟨y, huy.symm⟩
        cases W with
        | nil => exact hxy rfl
        | @cons _ w _ hxw _ =>
          have hwNx : w.1 ∈ Nx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩
          rw [hu, Finset.mem_singleton] at hwNx
          exact w.2 hwNx
    have hNx_col : ∀ w ∈ Nx, col w = !col x := by
      intro w hw
      have hne := hcol x w (Finset.mem_filter.mp hw).2
      cases hx : col x <;> cases hwc : col w <;> simp_all
    have hy_notNx : y ∉ Nx := fun hy => hnadj (Finset.mem_filter.mp hy).2
    have hx_notNx : x ∉ Nx := fun hx => G.loopless.irrefl x (Finset.mem_filter.mp hx).2
    let T : Finset (Fin n) := Finset.univ \ insert x Nx
    have hyT : y ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxy.symm, hy_notNx]⟩
    have hdisj_NxT : Disjoint Nx T := by
      rw [Finset.disjoint_left]; intro w hwN hwT
      exact (Finset.mem_sdiff.mp hwT).2 (Finset.mem_insert_of_mem hwN)
    let GT := G.induce (T : Set (Fin n))
    let Cy : Finset (Fin n) := Finset.univ.filter fun v =>
      ∃ hv : v ∈ T, GT.Reachable ⟨y, hyT⟩ ⟨v, hv⟩
    have hyCy : y ∈ Cy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyT, SimpleGraph.Reachable.refl _⟩
    have hCy_sub_T : Cy ⊆ T := fun v hv => (Finset.mem_filter.mp hv).2.1
    have hdisj_NxCy : Disjoint Nx Cy := Disjoint.mono_right hCy_sub_T hdisj_NxT
    by_cases hCy_ge2 : 2 ≤ Cy.card
    · let B := monoContract G Nx Cy
      let y' : {v : Fin n // v ∈ Cy} := ⟨y, hyCy⟩
      have hcardB : Fintype.card (Option {v : Fin n // v ∈ Cy}) = Cy.card + 1 := by
        simp [Fintype.card_option, Fintype.card_coe]
      have hCy_lt : Cy.card + 1 < n := by
        have hsub : insert x Nx ⊆ Finset.univ \ Cy := by
          intro v hv; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvC => ?_⟩
          exact (Finset.mem_sdiff.mp (hCy_sub_T hvC)).2 hv
        have h1 : (insert x Nx).card = Nx.card + 1 := Finset.card_insert_of_notMem hx_notNx
        have h2 : (Finset.univ \ Cy).card = n - Cy.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have h3 := Finset.card_le_card hsub
        omega
      have hB_edges : B.edgeFinset.card ≤ G.edgeFinset.card := monoContract_edges_le G Nx Cy hdisj_NxCy
      have hB_col := monoContract_bipartite G col hcol Nx Cy (!col x) hNx_col
      have hnbr_Cy : ∀ v ∈ Cy, ∀ w : Fin n, G.Adj v w → w ∈ Cy ∨ w ∈ Nx := by
        intro v hv w hadj
        by_cases hwN : w ∈ Nx
        · exact Or.inr hwN
        · by_cases hwx : w = x
          · exfalso
            exact (Finset.mem_sdiff.mp (hCy_sub_T hv)).2
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx ▸ hadj.symm⟩))
          · have hwT : w ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwx, hwN]⟩
            obtain ⟨hvT, hrv⟩ := (Finset.mem_filter.mp hv).2
            exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwT,
              hrv.trans (SimpleGraph.Adj.reachable (show GT.Adj ⟨v, hvT⟩ ⟨w, hwT⟩ from hadj))⟩)
      let Be := B ⊔ SimpleGraph.fromEdgeSet {s((none : Option {v : Fin n // v ∈ Cy}), some y')}
      have hB_2c : Be.Connected ∧ ∀ z : Option {v : Fin n // v ∈ Cy}, (Be.induce {w | w ≠ z}).Connected := by
        have hCy_reach : ∀ u v : {w : Fin n // w ∈ Cy},
            ∃ W : B.Walk (some u) (some v), none ∉ W.support := by
          intro u v
          obtain ⟨huT, hru⟩ := (Finset.mem_filter.mp u.2).2
          obtain ⟨hvT, hrv⟩ := (Finset.mem_filter.mp v.2).2
          obtain ⟨W⟩ := hru.symm.trans hrv
          have hlift : ∀ {p q : {w : Fin n // w ∈ T}} (P : GT.Walk p q)
              (hp : p.1 ∈ Cy) (hq : q.1 ∈ Cy),
              ∃ W' : B.Walk (some ⟨p.1, hp⟩) (some ⟨q.1, hq⟩), none ∉ W'.support := by
            intro p q P
            induction P with
            | nil => intro hp hq; exact ⟨SimpleGraph.Walk.nil, by simp⟩
            | @cons a c d hac rest ih =>
              intro ha hd
              have hc : c.1 ∈ Cy := by
                rcases hnbr_Cy a.1 ha c.1 hac with h | h
                · exact h
                · exact (Finset.disjoint_left.mp hdisj_NxT h c.2).elim
              obtain ⟨W', hW'⟩ := ih hc hd
              have hacB : B.Adj (some ⟨a.1, ha⟩) (some ⟨c.1, hc⟩) := hac
              refine ⟨SimpleGraph.Walk.cons hacB W', ?_⟩
              rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg
              exact ⟨by simp, hW'⟩
          exact hlift W u.2 v.2
        have hconn : Be.Connected := by
          haveI : Nonempty (Option {v : Fin n // v ∈ Cy}) := ⟨none⟩
          refine SimpleGraph.Connected.mk fun u v => ?_
          have hto_y : ∀ z : Option {v : Fin n // v ∈ Cy}, Be.Reachable z (some y') := by
            intro z
            cases z with
            | none => exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
            | some u =>
              obtain ⟨W, _⟩ := hCy_reach u y'
              exact (W.map (SimpleGraph.Hom.ofLE le_sup_left)).reachable
          exact (hto_y u).trans (hto_y v).symm
        refine ⟨hconn, fun z => ?_⟩
        cases z with
        | none =>
          haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ Cy} | w ≠ none}) := ⟨⟨some y', by simp⟩⟩
          refine SimpleGraph.Connected.mk fun u v => ?_
          cases hu : u.1 with
          | none => exact (u.2 hu).elim
          | some u0 =>
            cases hv : v.1 with
            | none => exact (v.2 hv).elim
            | some v0 =>
              obtain ⟨W, hno⟩ := hCy_reach u0 v0
              have haux : ∀ {a b : Option {v : Fin n // v ∈ Cy}} (P : B.Walk a b)
                  (ha : a ≠ none) (hb : b ≠ none), none ∉ P.support →
                  (Be.induce {w | w ≠ none}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
                intro a b P
                induction P with
                | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
                | @cons p1 p2 p3 h12 rest ih =>
                  intro hp1 hp3 hnoP
                  have hp2 : p2 ≠ none := fun h => hnoP (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support rest))
                  exact (SimpleGraph.Adj.reachable (show (Be.induce {w | w ≠ none}).Adj ⟨p1, hp1⟩ ⟨p2, hp2⟩ from Or.inl h12)).trans
                    (ih hp2 hp3 (fun hm => hnoP (List.mem_cons_of_mem _ hm)))
              have hu_eq : u = ⟨some u0, by simp⟩ := Subtype.ext hu
              have hv_eq : v = ⟨some v0, by simp⟩ := Subtype.ext hv
              rw [hu_eq, hv_eq]; exact haux W (by simp) (by simp) hno
        | some z0 =>
          haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ Cy} | w ≠ some z0}) := ⟨⟨none, by simp⟩⟩
          have hto_none : ∀ u : {w : Option {v : Fin n // v ∈ Cy} // w ≠ some z0},
              (Be.induce {w | w ≠ some z0}).Reachable u ⟨none, by simp⟩ := by
            intro u
            cases hu : u.1 with
            | none =>
              have : u = ⟨none, by simp⟩ := Subtype.ext hu
              rw [this]
            | some u0 =>
              have hu_ne : u0.1 ≠ z0.1 := fun h => u.2 (hu.trans (congrArg some (Subtype.ext h)))
              have hx_ne : x ≠ z0.1 := fun h => (Finset.mem_sdiff.mp (hCy_sub_T z0.2)).2 (h ▸ Finset.mem_insert_self _ _)
              obtain ⟨W⟩ := (hG2c.2 z0.1).preconnected ⟨u0.1, hu_ne⟩ ⟨x, hx_ne⟩
              have hreach_Nx : ∀ {p q : {w : Fin n // w ≠ z0.1}}
                  (R : (G.induce {w | w ≠ z0.1}).Walk p q) (hq : q = ⟨x, hx_ne⟩) (hpC : p.1 ∈ Cy),
                  (Be.induce {w | w ≠ some z0}).Reachable
                    ⟨some ⟨p.1, hpC⟩, fun h => p.2 (congrArg Subtype.val (Option.some.inj h))⟩
                    ⟨none, by simp⟩ := by
                intro p q R
                induction R with
                | nil =>
                  intro hq hpC
                  subst hq
                  exact ((Finset.mem_sdiff.mp (hCy_sub_T hpC)).2 (Finset.mem_insert_self _ _)).elim
                | @cons p1 p2 p3 h12 rest ih =>
                  intro hq hp1C
                  rcases hnbr_Cy p1.1 hp1C p2.1 h12 with hp2C | hp2N
                  · have hadj : (Be.induce {w | w ≠ some z0}).Adj
                        ⟨some ⟨p1.1, hp1C⟩, fun h => p1.2 (congrArg Subtype.val (Option.some.inj h))⟩
                        ⟨some ⟨p2.1, hp2C⟩, fun h => p2.2 (congrArg Subtype.val (Option.some.inj h))⟩ := Or.inl h12
                    exact (SimpleGraph.Adj.reachable hadj).trans (ih hq hp2C)
                  · have hadj : (Be.induce {w | w ≠ some z0}).Adj
                        ⟨some ⟨p1.1, hp1C⟩, fun h => p1.2 (congrArg Subtype.val (Option.some.inj h))⟩
                        ⟨none, by simp⟩ := Or.inl ⟨p2.1, hp2N, h12⟩
                    exact SimpleGraph.Adj.reachable hadj
              have hu_eq : u = ⟨some u0, fun h => hu_ne (congrArg Subtype.val (Option.some.inj h))⟩ := Subtype.ext hu
              rw [hu_eq]; exact hreach_Nx W rfl u0.2
          refine SimpleGraph.Connected.mk fun u v => (hto_none u).trans (hto_none v).symm
      have hB_deg : ∀ v : Option {w : Fin n // w ∈ Cy}, v ≠ none → v ≠ some y' →
          k + 1 ≤ (Finset.univ.filter fun w : Option {z : Fin n // z ∈ Cy} => B.Adj v w).card := by
        intro v hvn hvy
        cases v with
        | none => exact (hvn rfl).elim
        | some v0 =>
          have hvx : v0.1 ≠ x := fun h => (Finset.mem_sdiff.mp (hCy_sub_T v0.2)).2 (h ▸ Finset.mem_insert_self _ _)
          have hvy1 : v0.1 ≠ y := fun h => hvy (congrArg some (Subtype.ext h))
          have hdg := hdeg v0.1 hvx hvy1
          have hle1 := hNx_le1 v0.1 hvx hvy1
          let fNbr : Fin n → Option {z : Fin n // z ∈ Cy} := fun w =>
            if hw : w ∈ Cy then some ⟨w, hw⟩ else none
          have hcard_le : (Finset.univ.filter fun w : Fin n => G.Adj v0.1 w).card ≤
              (Finset.univ.filter fun w : Option {z : Fin n // z ∈ Cy} => B.Adj (some v0) w).card := by
            refine Finset.card_le_card_of_injOn fNbr ?_ ?_
            · intro w hw
              have hadj := (Finset.mem_filter.mp hw).2
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, fNbr]
              rcases hnbr_Cy v0.1 v0.2 w hadj with hwC | hwN
              · rw [dif_pos hwC]; exact hadj
              · have hnotC : w ∉ Cy := Finset.disjoint_left.mp hdisj_NxCy hwN
                rw [dif_neg hnotC]; exact ⟨w, hwN, hadj⟩
            · intro w1 hw1 w2 hw2 heq
              have h1 := (Finset.mem_filter.mp hw1).2
              have h2 := (Finset.mem_filter.mp hw2).2
              dsimp only [fNbr] at heq
              by_cases hc1 : w1 ∈ Cy <;> by_cases hc2 : w2 ∈ Cy
              · simp only [dif_pos hc1, dif_pos hc2] at heq
                exact congrArg Subtype.val (Option.some.inj heq)
              · simp only [dif_pos hc1, dif_neg hc2] at heq; cases heq
              · simp only [dif_neg hc1, dif_pos hc2] at heq; cases heq
              · have hn1 : w1 ∈ Nx := (hnbr_Cy v0.1 v0.2 w1 h1).resolve_left hc1
                have hn2 : w2 ∈ Nx := (hnbr_Cy v0.1 v0.2 w2 h2).resolve_left hc2
                have hm1 : w1 ∈ Nx.filter fun w => G.Adj v0.1 w := Finset.mem_filter.mpr ⟨hn1, h1⟩
                have hm2 : w2 ∈ Nx.filter fun w => G.Adj v0.1 w := Finset.mem_filter.mpr ⟨hn2, h2⟩
                by_contra hne
                have hgt : 1 < (Nx.filter fun w => G.Adj v0.1 w).card := Finset.one_lt_card.mpr ⟨w1, hm1, w2, hm2, hne⟩
                omega
          omega
      obtain ⟨ℓ, hℓ2, hP⟩ := bipGHLM_of_fintype hIH B (fun | none => !col x | some a => col a.1)
        (by rw [hcardB]; omega) (by rw [hcardB]; omega) hB_col none (some y') (by simp)
        hB_2c k (by omega) hB_deg
      refine ⟨ℓ + 1, by omega, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hP j hj
      obtain ⟨p, hpNx, Q, hQp, hQl, hQs⟩ := lift_monoContract_path hdisj_NxCy P hPp
      have hxp : G.Adj x p := (Finset.mem_filter.mp hpNx).2
      have hx_notQ : x ∉ Q.support := by
        intro hm; rcases hQs x hm with rfl | hC
        · exact hx_notNx hpNx
        · exact (Finset.mem_sdiff.mp (hCy_sub_T hC)).2 (Finset.mem_insert_self _ _)
      refine ⟨SimpleGraph.Walk.cons hxp Q, SimpleGraph.Walk.IsPath.cons hQp hx_notQ, ?_⟩
      simp [hQl, hPl]; omega
    · have hCy_eq : Cy = {y} := by
        have h1 : Cy.card = 1 := by
          have := Finset.card_pos.mpr ⟨y, hyCy⟩; omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have : y ∈ ({u} : Finset (Fin n)) := hu ▸ hyCy
        rw [Finset.mem_singleton] at this; rw [hu, this]
      have hNy_sub : (Finset.univ.filter fun w : Fin n => G.Adj y w) ⊆ Nx := by
        intro w hw
        have hadj := (Finset.mem_filter.mp hw).2
        by_contra hwN
        have hwx : w ≠ x := fun h => hnadj (h ▸ hadj.symm)
        have hwT : w ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwx, hwN]⟩
        have hwCy : w ∈ Cy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwT,
          SimpleGraph.Adj.reachable (show GT.Adj ⟨y, hyT⟩ ⟨w, hwT⟩ from hadj)⟩
        rw [hCy_eq, Finset.mem_singleton] at hwCy
        exact G.loopless.irrefl y (hwCy ▸ hadj)
      have hNy_eq : (Finset.univ.filter fun w : Fin n => G.Adj y w) = Nx :=
        Finset.eq_of_subset_of_card_le hNy_sub hdxdy
      have hex_z : ∃ z : Fin n, z ∉ insert y (insert x Nx) := by
        by_contra hnot; push_neg at hnot
        obtain ⟨w, hwN⟩ := Finset.card_pos.mp (by omega : 0 < Nx.card)
        have hwx : w ≠ x := fun h => hx_notNx (h ▸ hwN)
        have hwy : w ≠ y := fun h => hy_notNx (h ▸ hwN)
        have hdw := hdeg w hwx hwy
        have hsub : (Finset.univ.filter fun u : Fin n => G.Adj w u) ⊆ {x, y} := by
          intro u hu
          have hadj := (Finset.mem_filter.mp hu).2
          have huin := hnot u
          simp only [Finset.mem_insert] at huin
          rcases huin with rfl | rfl | huN
          · simp
          · simp
          · exfalso
            have h1 := hNx_col w hwN
            have h2 := hNx_col u huN
            exact hcol w u hadj (h1.trans h2.symm)
        have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
        omega
      obtain ⟨z0, hz0⟩ := hex_z
      have hz0T : z0 ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hz0 (Finset.mem_insert_of_mem h)⟩
      let D : Finset (Fin n) := Finset.univ.filter fun v =>
        ∃ hv : v ∈ T, GT.Reachable ⟨z0, hz0T⟩ ⟨v, hv⟩
      have hz0D : z0 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0T, SimpleGraph.Reachable.refl _⟩
      have hD_sub_T : D ⊆ T := fun v hv => (Finset.mem_filter.mp hv).2.1
      have hy_notD : y ∉ D := by
        intro hyD; obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hyD).2
        have hzCy : z0 ∈ Cy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0T, hr.symm⟩
        rw [hCy_eq, Finset.mem_singleton] at hzCy
        exact hz0 (hzCy ▸ Finset.mem_insert_self _ _)
      have hdisj_NxD : Disjoint Nx D := Disjoint.mono_right hD_sub_T hdisj_NxT
      have hnbr_D : ∀ v ∈ D, ∀ w : Fin n, G.Adj v w → w ∈ D ∨ w ∈ Nx := by
        intro v hv w hadj
        by_cases hwN : w ∈ Nx
        · exact Or.inr hwN
        · by_cases hwx : w = x
          · exfalso
            exact (Finset.mem_sdiff.mp (hD_sub_T hv)).2
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx ▸ hadj.symm⟩))
          · have hwT : w ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwx, hwN]⟩
            obtain ⟨hvT, hrv⟩ := (Finset.mem_filter.mp hv).2
            exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwT,
              hrv.trans (SimpleGraph.Adj.reachable (show GT.Adj ⟨v, hvT⟩ ⟨w, hwT⟩ from hadj))⟩)
      let ND : Finset (Fin n) := Nx.filter fun u => ∃ v ∈ D, G.Adj v u
      have hND_ge2 : 2 ≤ ND.card := by
        have hND_pos : 0 < ND.card := by
          obtain ⟨W⟩ := hG2c.1.preconnected z0 x
          have hreach : ∀ {p q : Fin n} (R : G.Walk p q), q = x → p ∈ D → ∃ u ∈ ND, True := by
            intro p q R
            induction R with
            | nil => intro hqx hpD; exact ((Finset.mem_sdiff.mp (hD_sub_T hpD)).2 (hqx ▸ Finset.mem_insert_self _ _)).elim
            | @cons p1 p2 _ h12 _ ih =>
              intro hqx hp1D
              rcases hnbr_D p1 hp1D p2 h12 with hp2D | hp2N
              · exact ih hqx hp2D
              · exact ⟨p2, Finset.mem_filter.mpr ⟨hp2N, p1, hp1D, h12⟩, trivial⟩
          obtain ⟨u, hu, _⟩ := hreach W rfl hz0D
          exact Finset.card_pos.mpr ⟨u, hu⟩
        by_contra hlt
        have h1 : ND.card = 1 := by omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have huN : u ∈ Nx := (Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)).1
        have huz0 : z0 ≠ u := fun h => Finset.disjoint_left.mp hdisj_NxD huN (h ▸ hz0D)
        have hxu : x ≠ u := fun h => hx_notNx (h ▸ huN)
        obtain ⟨W⟩ := (hG2c.2 u).preconnected ⟨z0, huz0⟩ ⟨x, hxu⟩
        have hreach2 : ∀ {p q : {w : Fin n // w ≠ u}}
            (R : (G.induce {w | w ≠ u}).Walk p q), q = ⟨x, hxu⟩ → p.1 ∈ D → False := by
          intro p q R
          induction R with
          | nil => intro hqx hpD; exact (Finset.mem_sdiff.mp (hD_sub_T hpD)).2 ((congrArg Subtype.val hqx) ▸ Finset.mem_insert_self _ _)
          | @cons p1 p2 _ h12 _ ih =>
            intro hqx hp1D
            rcases hnbr_D p1.1 hp1D p2.1 h12 with hp2D | hp2N
            · exact ih hqx hp2D
            · have hp2ND : p2.1 ∈ ND := Finset.mem_filter.mpr ⟨hp2N, p1.1, hp1D, h12⟩
              rw [hu, Finset.mem_singleton] at hp2ND
              exact p2.2 hp2ND
        exact hreach2 W rfl hz0D
      obtain ⟨u, huND⟩ := Finset.card_pos.mp (by omega : 0 < ND.card)
      let S2 : Finset (Fin n) := ND.erase u
      have huN : u ∈ Nx := (Finset.mem_filter.mp huND).1
      have hS2_pos : 0 < S2.card := by rw [Finset.card_erase_of_mem huND]; omega
      let T2 : Finset (Fin n) := insert u D
      have hu_notD : u ∉ D := Finset.disjoint_left.mp hdisj_NxD huN
      have hdisj_S2T2 : Disjoint S2 T2 := by
        rw [Finset.disjoint_left]; intro w hwS hwT
        have hwN : w ∈ Nx := (Finset.mem_filter.mp (Finset.mem_erase.mp hwS).2).1
        rcases Finset.mem_insert.mp hwT with rfl | hwD
        · exact (Finset.mem_erase.mp hwS).1 rfl
        · exact Finset.disjoint_left.mp hdisj_NxD hwN hwD
      let G2 := monoContract G S2 T2
      let u' : {v : Fin n // v ∈ T2} := ⟨u, Finset.mem_insert_self _ _⟩
      have hcardG2 : Fintype.card (Option {v : Fin n // v ∈ T2}) = D.card + 2 := by
        rw [Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hu_notD]
      have hG2_lt : D.card + 2 < n := by
        obtain ⟨u2, hu2S2⟩ := Finset.card_pos.mp hS2_pos
        have hx_notT2 : x ∉ T2 := by
          simp only [T2, Finset.mem_insert, not_or]
          exact ⟨fun h => hx_notNx (h ▸ huN), fun h => (Finset.mem_sdiff.mp (hD_sub_T h)).2 (Finset.mem_insert_self _ _)⟩
        have hy_notT2 : y ∉ T2 := by
          simp only [T2, Finset.mem_insert, not_or]
          exact ⟨fun h => hy_notNx (h ▸ huN), hy_notD⟩
        have hu2_notT2 : u2 ∉ T2 := Finset.disjoint_left.mp hdisj_S2T2 hu2S2
        have hsub : ({x, y, u2} : Finset (Fin n)) ⊆ Finset.univ \ T2 := by
          intro v hv; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        have h3 : ({x, y, u2} : Finset (Fin n)).card = 3 := by
          have hu2N : u2 ∈ Nx := (Finset.mem_filter.mp (Finset.mem_erase.mp hu2S2).2).1
          have hxu2 : x ≠ u2 := fun h => hx_notNx (h ▸ hu2N)
          have hyu2 : y ≠ u2 := fun h => hy_notNx (h ▸ hu2N)
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxu2]),
            Finset.card_insert_of_notMem (by simp [hyu2]), Finset.card_singleton]
        have hdiff : (Finset.univ \ T2).card = n - T2.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hT2c : T2.card = D.card + 1 := Finset.card_insert_of_notMem hu_notD
        have hle := Finset.card_le_card hsub
        rw [h3, hdiff, hT2c] at hle
        omega
      have hG2_edges : G2.edgeFinset.card ≤ G.edgeFinset.card := monoContract_edges_le G S2 T2 hdisj_S2T2
      have hG2_col := monoContract_bipartite G col hcol S2 T2 (!col x)
        (fun w hw => hNx_col w (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1)
      let G2e := G2 ⊔ SimpleGraph.fromEdgeSet {s((none : Option {v : Fin n // v ∈ T2}), some u')}
      have hD_reach_G2 : ∀ a b : {w : Fin n // w ∈ T2}, a.1 ∈ D → b.1 ∈ D →
          ∃ W : G2.Walk (some a) (some b), none ∉ W.support ∧ some u' ∉ W.support := by
        intro a b ha hb
        obtain ⟨haT, hra⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨hbT, hrb⟩ := (Finset.mem_filter.mp hb).2
        obtain ⟨W⟩ := hra.symm.trans hrb
        have hlift : ∀ {p q : {w : Fin n // w ∈ T}} (P : GT.Walk p q)
            (hp : p.1 ∈ D) (hq : q.1 ∈ D),
            ∃ W' : G2.Walk (some ⟨p.1, Finset.mem_insert_of_mem hp⟩) (some ⟨q.1, Finset.mem_insert_of_mem hq⟩),
              none ∉ W'.support ∧ some u' ∉ W'.support := by
          intro p q P
          induction P with
          | nil =>
            intro hp hq
            refine ⟨SimpleGraph.Walk.nil, by simp, ?_⟩
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
            intro heq
            have hval := congrArg Subtype.val (Option.some.inj heq)
            exact hu_notD (by change u ∈ D; rw [show u = _ from hval]; exact hp)
          | @cons p1 p2 p3 h12 rest ih =>
            intro hp1 hp3
            have hp2 : p2.1 ∈ D := by
              rcases hnbr_D p1.1 hp1 p2.1 h12 with h | h
              · exact h
              · exact (Finset.disjoint_left.mp hdisj_NxT h p2.2).elim
            obtain ⟨W', h1, h2⟩ := ih hp2 hp3
            have h12G2 : G2.Adj (some ⟨p1.1, Finset.mem_insert_of_mem hp1⟩) (some ⟨p2.1, Finset.mem_insert_of_mem hp2⟩) := h12
            refine ⟨SimpleGraph.Walk.cons h12G2 W', ?_, ?_⟩
            · rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg; exact ⟨by simp, h1⟩
            · rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg
              exact ⟨fun heq => hu_notD (by have hval : u = p1.1 := congrArg Subtype.val (Option.some.inj heq); rw [hval]; exact hp1), h2⟩
        exact hlift W ha hb
      have hG2_2c : G2e.Connected ∧ ∀ z : Option {v : Fin n // v ∈ T2}, (G2e.induce {w | w ≠ z}).Connected := by
        obtain ⟨d_u, hd_uD, hd_u_adj⟩ := (Finset.mem_filter.mp huND).2
        obtain ⟨u2, hu2S2⟩ := Finset.card_pos.mp hS2_pos
        obtain ⟨d_s, hd_sD, hd_s_adj⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hu2S2).2).2
        have hconn : G2e.Connected := by
          haveI : Nonempty (Option {v : Fin n // v ∈ T2}) := ⟨none⟩
          refine SimpleGraph.Connected.mk fun a b => ?_
          have hto_u : ∀ z : Option {v : Fin n // v ∈ T2}, G2e.Reachable z (some u') := by
            intro z
            cases z with
            | none => exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
            | some w =>
              rcases Finset.mem_insert.mp w.2 with hw | hwD
              · have : w = u' := Subtype.ext hw
                rw [this]
              · obtain ⟨W, _, _⟩ := hD_reach_G2 w ⟨d_u, Finset.mem_insert_of_mem hd_uD⟩ hwD hd_uD
                exact (W.map (SimpleGraph.Hom.ofLE le_sup_left)).reachable.trans
                  (SimpleGraph.Adj.reachable (Or.inl hd_u_adj))
          exact (hto_u a).trans (hto_u b).symm
        refine ⟨hconn, fun z => ?_⟩
        cases z with
        | none =>
          haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T2} | w ≠ none}) := ⟨⟨some u', by simp⟩⟩
          have hto_u : ∀ a : {w : Option {v : Fin n // v ∈ T2} // w ≠ none},
              (G2e.induce {w | w ≠ none}).Reachable a ⟨some u', by simp⟩ := by
            intro a
            cases ha : a.1 with
            | none => exact (a.2 ha).elim
            | some w =>
              rcases Finset.mem_insert.mp w.2 with hwu | hwD
              · have : a = ⟨some u', by simp⟩ := Subtype.ext (ha.trans (congrArg some (Subtype.ext hwu)))
                rw [this]
              · obtain ⟨W, hno, _⟩ := hD_reach_G2 w ⟨d_u, Finset.mem_insert_of_mem hd_uD⟩ hwD hd_uD
                have haux : ∀ {p q : Option {v : Fin n // v ∈ T2}} (P : G2.Walk p q)
                    (hp : p ≠ none) (hq : q ≠ none), none ∉ P.support →
                    (G2e.induce {w | w ≠ none}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
                  intro p q P
                  induction P with
                  | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
                  | @cons p1 p2 p3 h12 rest ih =>
                    intro hp1 hp3 hnoP
                    have hp2 : p2 ≠ none := fun h => hnoP (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support rest))
                    exact (SimpleGraph.Adj.reachable (show (G2e.induce {w | w ≠ none}).Adj ⟨p1, hp1⟩ ⟨p2, hp2⟩ from Or.inl h12)).trans
                      (ih hp2 hp3 (fun hm => hnoP (List.mem_cons_of_mem _ hm)))
                have ha_eq : a = ⟨some w, by simp⟩ := Subtype.ext ha
                rw [ha_eq]
                exact (haux W (by simp) (by simp) hno).trans
                  (SimpleGraph.Adj.reachable (show (G2e.induce {w | w ≠ none}).Adj
                    ⟨some ⟨d_u, Finset.mem_insert_of_mem hd_uD⟩, by simp⟩
                    ⟨some u', by simp⟩ from Or.inl hd_u_adj))
          refine SimpleGraph.Connected.mk fun a b => (hto_u a).trans (hto_u b).symm
        | some z0 =>
          by_cases hz_u : z0 = u'
          · subst hz_u
            haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T2} | w ≠ some u'}) := ⟨⟨none, by simp⟩⟩
            have hto_n : ∀ a : {w : Option {v : Fin n // v ∈ T2} // w ≠ some u'},
                (G2e.induce {w | w ≠ some u'}).Reachable a ⟨none, by simp⟩ := by
              intro a
              cases ha : a.1 with
              | none =>
                have : a = ⟨none, by simp⟩ := Subtype.ext ha
                rw [this]
              | some w =>
                have hwD : w.1 ∈ D := (Finset.mem_insert.mp w.2).resolve_left (fun h => a.2 (ha.trans (congrArg some (Subtype.ext h))))
                obtain ⟨W, _, hnou⟩ := hD_reach_G2 w ⟨d_s, Finset.mem_insert_of_mem hd_sD⟩ hwD hd_sD
                have haux : ∀ {p q : Option {v : Fin n // v ∈ T2}} (P : G2.Walk p q)
                    (hp : p ≠ some u') (hq : q ≠ some u'), some u' ∉ P.support →
                    (G2e.induce {w | w ≠ some u'}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
                  intro p q P
                  induction P with
                  | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
                  | @cons p1 p2 p3 h12 rest ih =>
                    intro hp1 hp3 hnoP
                    have hp2 : p2 ≠ some u' := fun h => hnoP (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support rest))
                    exact (SimpleGraph.Adj.reachable (show (G2e.induce {w | w ≠ some u'}).Adj ⟨p1, hp1⟩ ⟨p2, hp2⟩ from Or.inl h12)).trans
                      (ih hp2 hp3 (fun hm => hnoP (List.mem_cons_of_mem _ hm)))
                have hds_ne : some ⟨d_s, Finset.mem_insert_of_mem hd_sD⟩ ≠ some u' := fun h =>
                  hu_notD (by have hv : d_s = u := congrArg Subtype.val (Option.some.inj h); rwa [← hv])
                have ha_eq : a = ⟨some w, fun h => hu_notD (by have hv : w.1 = u := congrArg Subtype.val (Option.some.inj h); rwa [← hv])⟩ := Subtype.ext ha
                rw [ha_eq]
                exact (haux W _ hds_ne hnou).trans
                  (SimpleGraph.Adj.reachable (show (G2e.induce {w | w ≠ some u'}).Adj
                    ⟨some ⟨d_s, Finset.mem_insert_of_mem hd_sD⟩, hds_ne⟩
                    ⟨none, by simp⟩ from Or.inl ⟨u2, hu2S2, hd_s_adj⟩))
            refine SimpleGraph.Connected.mk fun a b => (hto_n a).trans (hto_n b).symm
          · have hzD : z0.1 ∈ D := (Finset.mem_insert.mp z0.2).resolve_left (fun h => hz_u (Subtype.ext h))
            haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T2} | w ≠ some z0}) := ⟨⟨none, by simp⟩⟩
            have hto_n : ∀ a : {w : Option {v : Fin n // v ∈ T2} // w ≠ some z0},
                (G2e.induce {w | w ≠ some z0}).Reachable a ⟨none, by simp⟩ := by
              intro a
              cases ha : a.1 with
              | none =>
                have : a = ⟨none, by simp⟩ := Subtype.ext ha
                rw [this]
              | some w =>
                by_cases hwu : w = u'
                · have ha_eq : a = ⟨some u', fun h => hz_u (Option.some.inj h).symm⟩ := Subtype.ext (ha.trans (congrArg some hwu))
                  rw [ha_eq]
                  exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
                · have hwD : w.1 ∈ D := (Finset.mem_insert.mp w.2).resolve_left (fun h => hwu (Subtype.ext h))
                  have hw_ne : w.1 ≠ z0.1 := fun h => a.2 (ha.trans (congrArg some (Subtype.ext h)))
                  have hx_ne : x ≠ z0.1 := fun h => (Finset.mem_sdiff.mp (hD_sub_T hzD)).2 (h ▸ Finset.mem_insert_self _ _)
                  obtain ⟨W⟩ := (hG2c.2 z0.1).preconnected ⟨w.1, hw_ne⟩ ⟨x, hx_ne⟩
                  have hreach_N : ∀ {p q : {v : Fin n // v ≠ z0.1}}
                      (R : (G.induce {v | v ≠ z0.1}).Walk p q) (hq : q = ⟨x, hx_ne⟩) (hpD : p.1 ∈ D),
                      (G2e.induce {w | w ≠ some z0}).Reachable
                        ⟨some ⟨p.1, Finset.mem_insert_of_mem hpD⟩, fun h => p.2 (congrArg Subtype.val (Option.some.inj h))⟩
                        ⟨none, by simp⟩ := by
                    intro p q R
                    induction R with
                    | nil =>
                      intro hq hpD
                      subst hq
                      exact ((Finset.mem_sdiff.mp (hD_sub_T hpD)).2 (Finset.mem_insert_self _ _)).elim
                    | @cons p1 p2 _ h12 _ ih =>
                      intro hq hp1D
                      rcases hnbr_D p1.1 hp1D p2.1 h12 with hp2D | hp2N
                      · have hadj : (G2e.induce {w | w ≠ some z0}).Adj
                            ⟨some ⟨p1.1, Finset.mem_insert_of_mem hp1D⟩, fun h => p1.2 (congrArg Subtype.val (Option.some.inj h))⟩
                            ⟨some ⟨p2.1, Finset.mem_insert_of_mem hp2D⟩, fun h => p2.2 (congrArg Subtype.val (Option.some.inj h))⟩ := Or.inl h12
                        exact (SimpleGraph.Adj.reachable hadj).trans (ih hq hp2D)
                      · by_cases hp2u : p2.1 = u
                        · have hadj1 : (G2e.induce {w | w ≠ some z0}).Adj
                              ⟨some ⟨p1.1, Finset.mem_insert_of_mem hp1D⟩, fun h => p1.2 (congrArg Subtype.val (Option.some.inj h))⟩
                              ⟨some u', fun h => hz_u (Option.some.inj h).symm⟩ := Or.inl (by change G.Adj p1.1 u; rw [← hp2u]; exact h12)
                          have hadj2 : (G2e.induce {w | w ≠ some z0}).Adj
                              ⟨some u', fun h => hz_u (Option.some.inj h).symm⟩
                              ⟨none, by simp⟩ := Or.inr (by simp [SimpleGraph.fromEdgeSet_adj])
                          exact (SimpleGraph.Adj.reachable hadj1).trans (SimpleGraph.Adj.reachable hadj2)
                        · have hp2S2 : p2.1 ∈ S2 := Finset.mem_erase.mpr ⟨hp2u, Finset.mem_filter.mpr ⟨hp2N, p1.1, hp1D, h12⟩⟩
                          exact SimpleGraph.Adj.reachable (Or.inl ⟨p2.1, hp2S2, h12⟩)
                  have ha_eq : a = ⟨some w, fun h => hw_ne (congrArg Subtype.val (Option.some.inj h))⟩ := Subtype.ext ha
                  rw [ha_eq]; exact hreach_N W rfl hwD
            refine SimpleGraph.Connected.mk fun a b => (hto_n a).trans (hto_n b).symm
      have hG2_deg : ∀ v : Option {w : Fin n // w ∈ T2}, v ≠ none → v ≠ some u' →
          k + 1 ≤ (Finset.univ.filter fun w : Option {z : Fin n // z ∈ T2} => G2.Adj v w).card := by
        intro v hvn hvu
        cases v with
        | none => exact (hvn rfl).elim
        | some v0 =>
          have hvD : v0.1 ∈ D := (Finset.mem_insert.mp v0.2).resolve_left (fun h => hvu (congrArg some (Subtype.ext h)))
          have hvx : v0.1 ≠ x := fun h => (Finset.mem_sdiff.mp (hD_sub_T hvD)).2 (h ▸ Finset.mem_insert_self _ _)
          have hvy : v0.1 ≠ y := fun h => hy_notD (h ▸ hvD)
          have hdg := hdeg v0.1 hvx hvy
          have hle1 := hNx_le1 v0.1 hvx hvy
          let fNbr : Fin n → Option {z : Fin n // z ∈ T2} := fun w =>
            if hw : w ∈ T2 then some ⟨w, hw⟩ else none
          have hcard_le : (Finset.univ.filter fun w : Fin n => G.Adj v0.1 w).card ≤
              (Finset.univ.filter fun w : Option {z : Fin n // z ∈ T2} => G2.Adj (some v0) w).card := by
            refine Finset.card_le_card_of_injOn fNbr ?_ ?_
            · intro w hw
              have hadj := (Finset.mem_filter.mp hw).2
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, fNbr]
              by_cases hwT2 : w ∈ T2
              · rw [dif_pos hwT2]; exact hadj
              · rw [dif_neg hwT2]
                have hwN : w ∈ Nx := (hnbr_D v0.1 hvD w hadj).resolve_left (fun h => hwT2 (Finset.mem_insert_of_mem h))
                have hwu : w ≠ u := fun h => hwT2 (h ▸ Finset.mem_insert_self _ _)
                exact ⟨w, Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨hwN, v0.1, hvD, hadj⟩⟩, hadj⟩
            · intro w1 hw1 w2 hw2 heq
              have h1 := (Finset.mem_filter.mp hw1).2
              have h2 := (Finset.mem_filter.mp hw2).2
              dsimp only [fNbr] at heq
              by_cases ht1 : w1 ∈ T2 <;> by_cases ht2 : w2 ∈ T2
              · simp only [dif_pos ht1, dif_pos ht2] at heq
                exact congrArg Subtype.val (Option.some.inj heq)
              · simp only [dif_pos ht1, dif_neg ht2] at heq; cases heq
              · simp only [dif_neg ht1, dif_pos ht2] at heq; cases heq
              · have hn1 : w1 ∈ Nx := (hnbr_D v0.1 hvD w1 h1).resolve_left (fun h => ht1 (Finset.mem_insert_of_mem h))
                have hn2 : w2 ∈ Nx := (hnbr_D v0.1 hvD w2 h2).resolve_left (fun h => ht2 (Finset.mem_insert_of_mem h))
                have hm1 : w1 ∈ Nx.filter fun w => G.Adj v0.1 w := Finset.mem_filter.mpr ⟨hn1, h1⟩
                have hm2 : w2 ∈ Nx.filter fun w => G.Adj v0.1 w := Finset.mem_filter.mpr ⟨hn2, h2⟩
                by_contra hne
                have hgt : 1 < (Nx.filter fun w => G.Adj v0.1 w).card := Finset.one_lt_card.mpr ⟨w1, hm1, w2, hm2, hne⟩
                omega
          omega
      obtain ⟨ℓ, hℓ2, hP⟩ := bipGHLM_of_fintype hIH G2 (fun | none => !col x | some a => col a.1)
        (by rw [hcardG2]; have := Finset.card_pos.mpr ⟨z0, hz0D⟩; omega)
        (by rw [hcardG2]; omega) hG2_col none (some u') (by simp)
        hG2_2c k (by omega) hG2_deg
      refine ⟨ℓ + 2, by omega, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hP j hj
      obtain ⟨p, hpS2, Q, hQp, hQl, hQs⟩ := lift_monoContract_path hdisj_S2T2 P hPp
      have hpNx : p ∈ Nx := (Finset.mem_filter.mp (Finset.mem_erase.mp hpS2).2).1
      have hxu : G.Adj x u := (Finset.mem_filter.mp huN).2
      have hpy : G.Adj p y := (Finset.mem_filter.mp (hNy_eq.symm ▸ hpNx)).2.symm
      have hx_notQ : x ∉ Q.support := by
        intro hm; rcases hQs x hm with rfl | hT2
        · exact hx_notNx hpNx
        · rcases Finset.mem_insert.mp hT2 with h | hD
          · exact hx_notNx (h ▸ huN)
          · exact (Finset.mem_sdiff.mp (hD_sub_T hD)).2 (Finset.mem_insert_self _ _)
      have hy_notQ : y ∉ Q.support := by
        intro hm; rcases hQs y hm with rfl | hT2
        · exact hy_notNx hpNx
        · rcases Finset.mem_insert.mp hT2 with h | hD
          · exact hy_notNx (h ▸ huN)
          · exact hy_notD hD
      let Q1 : G.Walk x p := SimpleGraph.Walk.cons hxu Q.reverse
      have hQ1_p : Q1.IsPath := SimpleGraph.Walk.IsPath.cons hQp.reverse (by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hx_notQ)
      let Q2 : G.Walk p y := SimpleGraph.Walk.cons hpy SimpleGraph.Walk.nil
      have hpy_ne : p ≠ y := fun h => hy_notNx (h ▸ hpNx)
      have hQ2_p : Q2.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hpy_ne])
      have hdisj_12 : ∀ w ∈ Q1.support, w ∈ Q2.support → w = p := by
        intro w hw1 hw2
        simp only [Q2, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hw2
        rcases hw2 with rfl | rfl
        · rfl
        · exfalso
          simp only [Q1, SimpleGraph.Walk.support_cons, List.mem_cons,
            SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw1
          rcases hw1 with h | h
          · exact hxy h.symm
          · exact hy_notQ h
      refine ⟨Q1.append Q2, append_isPath_of_disj Q1 Q2 hQ1_p hQ2_p hdisj_12, ?_⟩
      simp [Q1, Q2, SimpleGraph.Walk.length_append, hQl, hPl]; omega

/-- Step 3 (`casebi`): from a 4-cycle containing `x` in `G - y`, extract a maximal induced complete
bipartite core `Q = (Q1, Q2)` satisfying `IsMaxCore`. -/
private lemma step3_max_core {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y x1 x2 a : Fin n) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hx12 : x1 ≠ x2) (hax : a ≠ x) (hay : a ≠ y)
    (hxx1 : G.Adj x x1) (hxx2 : G.Adj x x2) (hax1 : G.Adj a x1) (hax2 : G.Adj a x2) :
    ∃ Q1 Q2 : Finset (Fin n), IsMaxCore G col x y Q1 Q2 := by
  let Valid : Finset (Fin n) × Finset (Fin n) → Prop := fun p =>
    x ∈ p.2 ∧ y ∉ p.1 ∧ y ∉ p.2 ∧ Disjoint p.1 p.2 ∧
    2 ≤ p.2.card ∧ p.2.card ≤ p.1.card ∧
    (∀ u ∈ p.1, col u = !col x) ∧ (∀ u ∈ p.2, col u = col x) ∧
    (∀ u ∈ p.1, ∀ v ∈ p.2, G.Adj u v)
  let S := (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter Valid
  have hcol_x1 : col x1 = !col x := by
    have h := hcol x x1 hxx1; cases hx : col x <;> cases h1 : col x1 <;> simp_all
  have hcol_x2 : col x2 = !col x := by
    have h := hcol x x2 hxx2; cases hx : col x <;> cases h2 : col x2 <;> simp_all
  have hcol_a : col a = col x := by
    have h := hcol a x1 hax1; rw [hcol_x1] at h
    cases hx : col x <;> cases ha : col a <;> simp_all
  have hx1_ne_y : x1 ≠ y := fun h => hnadj (h ▸ hxx1)
  have hx2_ne_y : x2 ≠ y := fun h => hnadj (h ▸ hxx2)
  have hinit : (({x1, x2} : Finset (Fin n)), ({x, a} : Finset (Fin n))) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨by simp, by simp [hx1_ne_y.symm, hx2_ne_y.symm], by simp [hxy.symm, hay.symm], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      have h1 : col u = !col x := by rcases hu1 with rfl | rfl <;> assumption
      have h2 : col u = col x := by rcases hu2 with rfl | rfl <;> [rfl; exact hcol_a]
      rw [h1] at h2; cases hc : col x <;> simp [hc] at h2
    · rw [Finset.card_pair hax.symm]
    · rw [Finset.card_pair hx12, Finset.card_pair hax.symm]
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> [rfl; exact hcol_a]
    · intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hxx1.symm
      · exact hax1.symm
      · exact hxx2.symm
      · exact hax2.symm
  let score : Finset (Fin n) × Finset (Fin n) → ℕ := fun p => (n + 1) * p.2.card + p.1.card
  obtain ⟨⟨Q1, Q2⟩, hQmem, hQmax⟩ := Finset.exists_max_image S score ⟨_, hinit⟩
  obtain ⟨hxQ2, hyQ1, hyQ2, hdisj, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj⟩ := (Finset.mem_filter.mp hQmem).2
  dsimp only at hxQ2 hyQ1 hyQ2 hdisj hQ2_2 hQ2_Q1 hQ1_col hQ2_col hQ_adj
  refine ⟨Q1, Q2, hxQ2, hyQ1, hyQ2, hdisj, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, ?_⟩
  intro v hvQ1 hvQ2 hvy
  refine ⟨?_, ?_⟩
  · by_contra hgt
    let Q1' := Q1.filter fun w => G.Adj v w
    let Q2' := insert v Q2
    have hQ1'_ge : Q2.card + 1 ≤ Q1'.card := by dsimp only [Q1']; omega
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < Q1'.card)
    have hcol_v : col v = col x := by
      have hne := hcol v u0 (Finset.mem_filter.mp hu0).2
      rw [hQ1_col u0 (Finset.mem_filter.mp hu0).1] at hne
      cases hc : col x <;> cases hv : col v <;> simp_all
    have hvalid' : (Q1', Q2') ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine ⟨Finset.mem_insert_of_mem hxQ2, fun hy => hyQ1 (Finset.mem_filter.mp hy).1,
        by simp [Q2', hvy.symm, hyQ2], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]; intro u hu1 hu2
        have huQ1 := (Finset.mem_filter.mp hu1).1
        rcases Finset.mem_insert.mp hu2 with rfl | huQ2
        · exact hvQ1 huQ1
        · exact Finset.disjoint_left.mp hdisj huQ1 huQ2
      · dsimp only [Q2']; rw [Finset.card_insert_of_notMem hvQ2]; omega
      · dsimp only [Q2']; rw [Finset.card_insert_of_notMem hvQ2]; exact hQ1'_ge
      · intro u hu; exact hQ1_col u (Finset.mem_filter.mp hu).1
      · intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu2
        · exact hcol_v
        · exact hQ2_col u hu2
      · intro u hu w hw
        rcases Finset.mem_insert.mp hw with rfl | hw2
        · exact (Finset.mem_filter.mp hu).2.symm
        · exact hQ_adj u (Finset.mem_filter.mp hu).1 w hw2
    have hle := hQmax (Q1', Q2') hvalid'
    have hQ1_le : Q1.card ≤ n := by simpa using Finset.card_le_univ Q1
    dsimp only [score, Q2'] at hle
    rw [Finset.card_insert_of_notMem hvQ2] at hle
    have hmul : (n + 1) * (Q2.card + 1) = (n + 1) * Q2.card + n + 1 := by ring
    omega
  · by_contra hgt
    have hQ2_ge : Q2.card ≤ (Q2.filter fun w => G.Adj v w).card := by omega
    have hQ2_eq : Q2.filter (fun w => G.Adj v w) = Q2 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hQ2_ge
    have hv_allQ2 : ∀ w ∈ Q2, G.Adj v w := fun w hw => (Finset.mem_filter.mp (hQ2_eq.symm ▸ hw)).2
    have hcol_v : col v = !col x := by
      have hne := hcol v x (hv_allQ2 x hxQ2)
      cases hc : col x <;> cases hv : col v <;> simp_all
    let Q1' := insert v Q1
    have hvalid' : (Q1', Q2) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine ⟨hxQ2, by simp [Q1', hvy.symm, hyQ1], hyQ2, ?_, hQ2_2, ?_, ?_, hQ2_col, ?_⟩
      · rw [Finset.disjoint_left]; intro u hu1 hu2
        rcases Finset.mem_insert.mp hu1 with rfl | huQ1
        · exact hvQ2 hu2
        · exact Finset.disjoint_left.mp hdisj huQ1 hu2
      · dsimp only [Q1']; rw [Finset.card_insert_of_notMem hvQ1]; omega
      · intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu1
        · exact hcol_v
        · exact hQ1_col u hu1
      · intro u hu w hw
        rcases Finset.mem_insert.mp hu with rfl | hu1
        · exact hv_allQ2 w hw
        · exact hQ_adj u hu1 w hw
    have hle := hQmax (Q1', Q2) hvalid'
    dsimp only [score, Q1'] at hle
    rw [Finset.card_insert_of_notMem hvQ1] at hle
    omega

end Erdos556BipGHLMH1

open SimpleGraph Finset Erdos556BipGHLMH1 in
open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro n G col hn hIH hcol x y hxy hnadj hdxdy Gxy h2c k hk hdeg
  rcases step1_two_connected G col hn hIH hcol x y hxy hnadj h2c k hk hdeg with hdone | ⟨hn4, hGc, hG2c⟩
  · exact Or.inl hdone
  · rcases step2_has_C4 G col hn4 hIH hcol x y hxy hnadj hdxdy ⟨hGc, hG2c⟩ k hk hdeg with hdone | ⟨x1, x2, a, hx12, hax, hay, hxx1, hxx2, hax1, hax2⟩
    · exact Or.inl hdone
    · exact Or.inr ⟨hn4, hGc, hG2c, step3_max_core G col hcol x y x1 x2 a hxy hnadj hx12 hax hay hxx1 hxx2 hax1 hax2⟩
