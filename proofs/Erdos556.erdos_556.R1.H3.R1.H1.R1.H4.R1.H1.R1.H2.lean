import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H1_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H1.R1.H2`

Proves Subsection `|V(C)| = 1` (`N_G(y) subseteq Q_1 union Q_2`) of `BipGHLM`
(Gao-Huo-Liu-Ma 2022 Theorem 3.1 / Liu-Ma 2018 Theorem 1.5, bipartite case) for all `k >= 2`.
-/

namespace Erdos556BipGHLMH2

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

/- ### Part 1: Reusable Graph, Contraction, Path-Concatenation, and End-Block Primitives -/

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
  have hH0_nadj : ¬ H0.Adj x y := fun h => h.2 (by simp [SimpleGraph.fromEdgeSet_adj, hxy])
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
            | none => rw [mem_edgeFinset, mem_edgeSet] at hhe; exact False.elim hhe
            | some b =>
              rw [mem_edgeFinset, mem_edgeSet] at hhe
              exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhe⟩, rfl⟩
          | some a =>
            cases v with
            | none =>
              rw [mem_edgeFinset, mem_edgeSet] at hhe
              obtain ⟨w, hw, hadj⟩ := hhe
              exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, hw, hadj.symm⟩⟩, Sym2.eq_swap⟩
            | some b => rcases Sym2.mem_iff.mp hin with h | h <;> cases h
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
        simp only [pick, dif_pos hEx1, dif_pos hEx2, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext h2
        · exact (Finset.disjoint_left.mp hdisj hs1 (h1 ▸ b2.2)).elim
    exact le_trans hE_eq hB_le
  calc H.edgeFinset.card = E_TT.card + E_ST.card := hpart
    _ ≤ G_TT.card + G_ST.card := Nat.add_le_add h1_le h2_le
    _ = (G_TT ∪ G_ST).card := (Finset.card_union_of_disjoint hG_disj).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hG_sub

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

/-- Degree lower bound in `monoContract G S T`: if `v ∈ T` has all its `G`-neighbors inside
`T ∪ S ∪ E_del`, loses at most `d_del` neighbors in `E_del`, and has at most `mS` neighbors in `S`
(which collapse to at most 1 vertex `none`), then `d_G(v) <= d_H(some v) + d_del + (mS - 1)` when
`mS >= 1` (or `d_G(v) <= d_H(some v) + d_del` when `mS = 0`). -/
private lemma monoContract_deg_ge {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (hdisj : Disjoint S T) (v : {w : Fin n // w ∈ T})
    (E_out : Finset (Fin n)) (mS hdrop : ℕ)
    (hcov : ∀ w : Fin n, G.Adj v.1 w → w ∈ T ∨ w ∈ S ∨ w ∈ E_out)
    (hmS : ∀ A : Finset (Fin n), (∀ w ∈ A, w ∈ S ∧ G.Adj v.1 w) → A.card ≤ mS)
    (hdrop_ge : E_out.card + (mS - 1) ≤ hdrop) :
    (Finset.univ.filter fun w : Fin n => G.Adj v.1 w).card ≤
      (Finset.univ.filter fun w : Option {z : Fin n // z ∈ T} =>
        (monoContract G S T).Adj (some v) w).card + hdrop := by
  let N := Finset.univ.filter fun w : Fin n => G.Adj v.1 w
  let NT := N.filter fun w => w ∈ T
  let NS := N.filter fun w => w ∈ S
  have hN_sub : N ⊆ NT ∪ (NS ∪ E_out) := by
    intro w hw
    rcases hcov w (Finset.mem_filter.mp hw).2 with hwT | hwS | hwE
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwT⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwS⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hwE)
  have hN_le : N.card ≤ NT.card + NS.card + E_out.card := by
    calc N.card ≤ (NT ∪ (NS ∪ E_out)).card := Finset.card_le_card hN_sub
      _ ≤ NT.card + (NS ∪ E_out).card := Finset.card_union_le _ _
      _ ≤ NT.card + (NS.card + E_out.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = NT.card + NS.card + E_out.card := by omega
  have hNS_le : NS.card ≤ mS := hmS NS fun w hw =>
    ⟨(Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2⟩
  let NH := Finset.univ.filter fun w : Option {z : Fin n // z ∈ T} =>
    (monoContract G S T).Adj (some v) w
  have hNT_le : NT.card ≤ (NH.filter fun w => w ≠ none).card := by
    refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ T then some ⟨w, hw⟩ else none) ?_ ?_
    · intro w hw
      rw [Finset.mem_coe] at hw ⊢
      have h1 := (Finset.mem_filter.mp hw).1
      have h2 := (Finset.mem_filter.mp hw).2
      have hadj : G.Adj v.1 w := (Finset.mem_filter.mp h1).2
      simp only [dif_pos h2, NH, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hadj, by simp⟩
    · intro w1 hw1 w2 hw2 heq
      have h1 := (Finset.mem_filter.mp hw1).2
      have h2 := (Finset.mem_filter.mp hw2).2
      simp only [dif_pos h1, dif_pos h2] at heq
      exact congrArg Subtype.val (Option.some.inj heq)
  by_cases hNS0 : NS.card = 0
  · have hle : (NH.filter fun w => w ≠ none).card ≤ NH.card := Finset.card_filter_le _ _
    change N.card ≤ NH.card + hdrop
    omega
  · have hNS_pos : 0 < NS.card := by omega
    obtain ⟨s0, hs0⟩ := Finset.card_pos.mp hNS_pos
    have hnone_mem : (none : Option {z : Fin n // z ∈ T}) ∈ NH := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact ⟨s0, (Finset.mem_filter.mp hs0).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hs0).1).2⟩
    have hNH_ge : (NH.filter fun w => w ≠ none).card + 1 ≤ NH.card := by
      have hsub : insert (none : Option {z : Fin n // z ∈ T}) (NH.filter fun w => w ≠ none) ⊆ NH := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hnone_mem
        · exact (Finset.mem_filter.mp hw').1
      have hnot : (none : Option {z : Fin n // z ∈ T}) ∉ NH.filter fun w => w ≠ none := by simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hle; exact hle
    change N.card ≤ NH.card + hdrop
    omega

/-- Complete bipartite even-length paths: given disjoint `A, B` with every `a ∈ A` adjacent to
every `b ∈ B`, distinct `u, v ∈ B`, and `1 <= t <= min |A| (|B| - 1)`, there is a simple
`(u, v)`-path of length `2 * t` supported inside `A ∪ B`. -/
private lemma complete_bip_paths_even {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (hdisj : Disjoint A B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (u v : Fin n) (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v)
    (t : ℕ) (ht1 : 1 ≤ t) (htA : t ≤ A.card) (htB : t ≤ B.card - 1) :
    ∃ P : G.Walk u v, P.IsPath ∧ P.length = 2 * t ∧ ∀ w ∈ P.support, w ∈ A ∨ w ∈ B := by
  let B' := (B.erase u).erase v
  have hB'_card : t - 1 ≤ B'.card := by
    have h1 : v ∈ B.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hu]; omega
  obtain ⟨As, hAs_sub, hAs_card⟩ := Finset.exists_subset_card_eq htA
  obtain ⟨Bs, hBs_sub, hBs_card⟩ := Finset.exists_subset_card_eq hB'_card
  let eA : Fin t ≃ {w : Fin n // w ∈ As} := (Finset.equivFinOfCardEq hAs_card).symm
  let eB : Fin (t - 1) ≃ {w : Fin n // w ∈ Bs} := (Finset.equivFinOfCardEq hBs_card).symm
  have hA_mem : ∀ i : Fin t, (eA i).1 ∈ A := fun i => hAs_sub (eA i).2
  have hB_mem : ∀ i : Fin (t - 1), (eB i).1 ∈ B := fun i =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hBs_sub (eB i).2)).2).2
  have hB_ne_u : ∀ i : Fin (t - 1), (eB i).1 ≠ u := fun i =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hBs_sub (eB i).2)).2).1
  have hB_ne_v : ∀ i : Fin (t - 1), (eB i).1 ≠ v := fun i =>
    (Finset.mem_erase.mp (hBs_sub (eB i).2)).1
  -- Build by downward induction a path from `eA ⟨r, hr⟩` to `v` of length `2 * (t - 1 - r) + 1`
  -- using only `{eA i : r <= i}`, `{eB j : r <= j}`, and `v`.
  have hbuild : ∀ (d : ℕ) (r : ℕ) (hr : r < t), r + d = t - 1 →
      ∃ Q : G.Walk (eA ⟨r, hr⟩).1 v, Q.IsPath ∧ Q.length = 2 * d + 1 ∧
        ∀ w ∈ Q.support, w = v ∨
          (∃ i : Fin t, r ≤ i.val ∧ (eA i).1 = w) ∨
          (∃ j : Fin (t - 1), r ≤ j.val ∧ (eB j).1 = w) := by
    intro d
    induction d with
    | zero =>
      intro r hr hrd
      have hav : G.Adj (eA ⟨r, hr⟩).1 v := hadj _ (hA_mem _) v hv
      have hne : (eA ⟨r, hr⟩).1 ≠ v := fun h => Finset.disjoint_left.mp hdisj (hA_mem _) (h ▸ hv)
      refine ⟨SimpleGraph.Walk.cons hav SimpleGraph.Walk.nil,
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne]), rfl, ?_⟩
      intro w hw
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inr (Or.inl ⟨⟨r, hr⟩, le_refl _, rfl⟩)
      · exact Or.inl rfl
    | succ d' ih =>
      intro r hr hrd
      have hr1 : r + 1 < t := by omega
      have hrt : r < t - 1 := by omega
      obtain ⟨Q0, hQ0p, hQ0l, hQ0s⟩ := ih (r + 1) hr1 (by omega)
      have hab : G.Adj (eA ⟨r, hr⟩).1 (eB ⟨r, hrt⟩).1 := hadj _ (hA_mem _) _ (hB_mem _)
      have hba : G.Adj (eB ⟨r, hrt⟩).1 (eA ⟨r + 1, hr1⟩).1 := (hadj _ (hA_mem _) _ (hB_mem _)).symm
      have hb_not : (eB ⟨r, hrt⟩).1 ∉ Q0.support := by
        intro hm; rcases hQ0s _ hm with h | ⟨i, _, hi⟩ | ⟨j, hj, hjeq⟩
        · exact hB_ne_v _ h
        · exact Finset.disjoint_left.mp hdisj (hA_mem i) (hi ▸ hB_mem _)
        · have : j = ⟨r, hrt⟩ := eB.injective (Subtype.ext hjeq)
          have : j.val = r := congrArg Fin.val this; omega
      let Q1 := SimpleGraph.Walk.cons hba Q0
      have hQ1p : Q1.IsPath := SimpleGraph.Walk.IsPath.cons hQ0p hb_not
      have ha_not : (eA ⟨r, hr⟩).1 ∉ Q1.support := by
        intro hm; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hm
        rcases hm with h | hm0
        · exact Finset.disjoint_left.mp hdisj (hA_mem _) (h ▸ hB_mem _)
        · rcases hQ0s _ hm0 with h | ⟨i, hi, hieq⟩ | ⟨j, _, hjeq⟩
          · exact Finset.disjoint_left.mp hdisj (hA_mem _) (h ▸ hv)
          · have : i = ⟨r, hr⟩ := eA.injective (Subtype.ext hieq)
            have : i.val = r := congrArg Fin.val this; omega
          · exact Finset.disjoint_left.mp hdisj (hA_mem _) (hjeq ▸ hB_mem j)
      refine ⟨SimpleGraph.Walk.cons hab Q1, SimpleGraph.Walk.IsPath.cons hQ1p ha_not,
        by simp [Q1, hQ0l]; omega, ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw1
      · exact Or.inr (Or.inl ⟨⟨r, hr⟩, le_refl _, rfl⟩)
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw1
        rcases hw1 with rfl | hw0
        · exact Or.inr (Or.inr ⟨⟨r, hrt⟩, le_refl _, rfl⟩)
        · rcases hQ0s w hw0 with h | ⟨i, hi, hieq⟩ | ⟨j, hj, hjeq⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨i, by omega, hieq⟩)
          · exact Or.inr (Or.inr ⟨j, by omega, hjeq⟩)
  obtain ⟨Q, hQp, hQl, hQs⟩ := hbuild (t - 1) 0 (by omega) (by omega)
  have hua : G.Adj u (eA ⟨0, by omega⟩).1 := (hadj _ (hA_mem _) u hu).symm
  have hu_not : u ∉ Q.support := by
    intro hm; rcases hQs u hm with h | ⟨i, _, hi⟩ | ⟨j, _, hj⟩
    · exact huv h
    · exact Finset.disjoint_left.mp hdisj (hA_mem i) (hi ▸ hu)
    · exact hB_ne_u j hj
  refine ⟨SimpleGraph.Walk.cons hua Q, SimpleGraph.Walk.IsPath.cons hQp hu_not,
    by simp [hQl]; omega, ?_⟩
  intro w hw; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
  rcases hw with rfl | hwQ
  · exact Or.inr hu
  · rcases hQs w hwQ with rfl | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact Or.inr hv
    · exact Or.inl (hA_mem i)
    · exact Or.inr (hB_mem j)

/-- Complete bipartite odd-length paths: given disjoint `A, B` with every `a ∈ A` adjacent to
every `b ∈ B`, `u ∈ B`, `v ∈ A`, and `1 <= t <= min |A| |B|`, there is a simple `(u, v)`-path
of length `2 * t - 1` supported inside `A ∪ B`. -/
private lemma complete_bip_paths_odd {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (hdisj : Disjoint A B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (u v : Fin n) (hu : u ∈ B) (hv : v ∈ A)
    (t : ℕ) (ht1 : 1 ≤ t) (htA : t ≤ A.card) (htB : t ≤ B.card) :
    ∃ P : G.Walk u v, P.IsPath ∧ P.length = 2 * t - 1 ∧ ∀ w ∈ P.support, w ∈ A ∨ w ∈ B := by
  by_cases ht_eq : t = 1
  · subst ht_eq
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj hv (h ▸ hu)
    refine ⟨SimpleGraph.Walk.cons (hadj v hv u hu).symm SimpleGraph.Walk.nil,
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv]), rfl, ?_⟩
    intro w hw
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr hu
    · exact Or.inl hv
  · have ht2 : 2 ≤ t := by omega
    obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega : 0 < (B.erase u).card)
    have hb'B : b' ∈ B := (Finset.mem_erase.mp hb').2
    have hb'u : u ≠ b' := (Finset.mem_erase.mp hb').1.symm
    have hdisj' : Disjoint (A.erase v) B := Disjoint.mono_left (Finset.erase_subset _ _) hdisj
    have hA' : t - 1 ≤ (A.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨P0, hP0p, hP0l, hP0s⟩ := complete_bip_paths_even G (A.erase v) B hdisj'
      (fun a ha b hb => hadj a (Finset.mem_erase.mp ha).2 b hb) u b' hu hb'B hb'u
      (t - 1) (by omega) hA' (by omega)
    have hb'v : G.Adj b' v := (hadj v hv b' hb'B).symm
    have hv_ne_b' : b' ≠ v := fun h => Finset.disjoint_left.mp hdisj hv (h ▸ hb'B)
    let Q := SimpleGraph.Walk.cons hb'v SimpleGraph.Walk.nil
    have hQp : Q.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hv_ne_b'])
    have hdisj_PQ : ∀ w ∈ P0.support, w ∈ Q.support → w = b' := by
      intro w hwP hwQ
      simp only [Q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hwQ
      rcases hwQ with hw | hw
      · exact hw
      · exfalso; rw [hw] at hwP; rcases hP0s v hwP with h | h
        · exact (Finset.mem_erase.mp h).1 rfl
        · exact Finset.disjoint_left.mp hdisj hv h
    refine ⟨P0.append Q, append_isPath_of_disj P0 Q hP0p hQp hdisj_PQ,
      by simp [Q, SimpleGraph.Walk.length_append, hP0l]; omega, ?_⟩
    intro w hw
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append P0 Q ▸ hw) with hP | hQ
    · rcases hP0s w hP with h | h
      · exact Or.inl (Finset.mem_erase.mp h).2
      · exact Or.inr h
    · have hwQ : w ∈ Q.support := List.mem_of_mem_tail hQ
      simp only [Q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hwQ
      rcases hwQ with hw | hw
      · exact Or.inr (hw ▸ hb'B)
      · exact Or.inl (hw ▸ hv)

/-- Consecutive-length concatenation (`lemconcatenat` of GHLM): combining `m1` paths of lengths
`ℓ0 + 2*i` (`i < m1`) from `p_i` to `y` with `m2` paths of lengths `c0 + 2*j` (`j < m2`) from
`x` to `p_i` (disjoint except at `p_i`) yields `m1 + m2 - 1` consecutive `(x, y)`-paths. -/
private lemma concat_consecutive {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (k m1 m2 ℓ0 c0 : ℕ) (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2) (hsum : k ≤ m1 + m2 - 1) (hmin2 : 2 ≤ ℓ0 + c0)
    (hbuild : ∀ i : ℕ, i < m1 → ∃ p : Fin n, ∃ P : G.Walk p y, P.IsPath ∧ P.length = ℓ0 + 2 * i ∧
      ∀ j : ℕ, j < m2 → ∃ R : G.Walk x p, R.IsPath ∧ R.length = c0 + 2 * j ∧
        ∀ w ∈ R.support, w ∈ P.support → w = p) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ t : ℕ, t < k → ∃ W : G.Walk x y, W.IsPath ∧ W.length = ℓ + 2 * t := by
  refine ⟨ℓ0 + c0, hmin2, fun t ht => ?_⟩
  by_cases htm : t < m2
  · obtain ⟨p, P, hPp, hPl, hR⟩ := hbuild 0 (by omega)
    obtain ⟨R, hRp, hRl, hdisj⟩ := hR t htm
    exact ⟨R.append P, append_isPath_of_disj R P hRp hPp hdisj,
      by rw [SimpleGraph.Walk.length_append, hRl, hPl]; omega⟩
  · have hi : t - (m2 - 1) < m1 := by omega
    obtain ⟨p, P, hPp, hPl, hR⟩ := hbuild (t - (m2 - 1)) hi
    obtain ⟨R, hRp, hRl, hdisj⟩ := hR (m2 - 1) (by omega)
    exact ⟨R.append P, append_isPath_of_disj R P hRp hPp hdisj,
      by rw [SimpleGraph.Walk.length_append, hRl, hPl]; omega⟩

/-- Strong-induction end-block extractor: in a connected induced subgraph `G[D]` with a cut-vertex
`c ∈ D` and a component `K ⊆ D \ {c}` of `G[D] - c`, `K` contains a separating end-block
`(B_int, b)` (`B_int ⊆ K`, `b ∈ insert c K \ B_int`, `N_D(B_int) ⊆ insert b B_int`) that is either
a single vertex (`|B_int| = 1`) or 2-connected (`G[insert b B_int]` 2-connected). -/
private lemma exists_endblock_in_comp {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (c : Fin n) (hcD : c ∈ D) (K : Finset (Fin n))
    (hKsub : K ⊆ D) (hcnotK : c ∉ K) (hKne : K.Nonempty)
    (hKconn : (G.induce (K : Set (Fin n))).Connected)
    (hKsep : ∀ u ∈ K, ∀ w ∈ D, G.Adj u w → w ∈ K ∨ w = c)
    (hKadjc : ∃ u ∈ K, G.Adj u c) :
    ∃ B_int : Finset (Fin n), ∃ b : Fin n,
      B_int ⊆ K ∧ b ∈ insert c K ∧ b ∉ B_int ∧ B_int.Nonempty ∧
      (G.induce (B_int : Set (Fin n))).Connected ∧
      (∀ u ∈ B_int, ∀ w ∈ D, G.Adj u w → w ∈ B_int ∨ w = b) ∧
      (B_int.card = 1 ∨
        let HB := G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))
        HB.Connected ∧ ∀ z : {v : Fin n // v ∈ insert b B_int}, (HB.induce {w | w ≠ z}).Connected) := by
  have hstrong : ∀ m : ℕ, ∀ (c0 : Fin n) (K0 : Finset (Fin n)),
      K0.card ≤ m → c0 ∈ D → K0 ⊆ D → c0 ∉ K0 → K0.Nonempty →
      (G.induce (K0 : Set (Fin n))).Connected →
      (∀ u ∈ K0, ∀ w ∈ D, G.Adj u w → w ∈ K0 ∨ w = c0) →
      (∃ u ∈ K0, G.Adj u c0) →
      ∃ B_int : Finset (Fin n), ∃ b : Fin n,
        B_int ⊆ K0 ∧ b ∈ insert c0 K0 ∧ b ∉ B_int ∧ B_int.Nonempty ∧
        (G.induce (B_int : Set (Fin n))).Connected ∧
        (∀ u ∈ B_int, ∀ w ∈ D, G.Adj u w → w ∈ B_int ∨ w = b) ∧
        (B_int.card = 1 ∨
          let HB := G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))
          HB.Connected ∧ ∀ z : {v : Fin n // v ∈ insert b B_int}, (HB.induce {w | w ≠ z}).Connected) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro c0 K0 hK0m hc0D hK0sub hc0notK0 hK0ne hK0conn hK0sep hK0adj
      by_cases h1 : K0.card = 1
      · exact ⟨K0, c0, Subset.refl _, Finset.mem_insert_self _ _, hc0notK0, hK0ne, hK0conn, hK0sep, Or.inl h1⟩
      · let T0 := insert c0 K0
        let H0 := G.induce (T0 : Set (Fin n))
        have hH0_conn : H0.Connected := by
          obtain ⟨u0, hu0K, hu0c⟩ := hK0adj
          haveI : Nonempty {v : Fin n // v ∈ T0} := ⟨⟨c0, Finset.mem_insert_self _ _⟩⟩
          have hto_c : ∀ v : {w : Fin n // w ∈ T0}, H0.Reachable v ⟨c0, Finset.mem_insert_self _ _⟩ := by
            intro v
            rcases Finset.mem_insert.mp v.2 with hv | hvK
            · exact (Subtype.ext hv : v = ⟨c0, Finset.mem_insert_self _ _⟩) ▸ SimpleGraph.Reachable.refl _
            · obtain ⟨W⟩ := hK0conn.preconnected ⟨v.1, hvK⟩ ⟨u0, hu0K⟩
              let hom : G.induce (K0 : Set (Fin n)) →g H0 :=
                ⟨fun z => ⟨z.1, Finset.mem_insert_of_mem z.2⟩, fun h => h⟩
              exact (W.map hom).reachable.trans
                (SimpleGraph.Adj.reachable (show H0.Adj ⟨u0, Finset.mem_insert_of_mem hu0K⟩ ⟨c0, Finset.mem_insert_self _ _⟩ from hu0c))
          exact SimpleGraph.Connected.mk fun a b => (hto_c a).trans (hto_c b).symm
        by_cases h2c : ∀ z : {v : Fin n // v ∈ T0}, (H0.induce {w | w ≠ z}).Connected
        · exact ⟨K0, c0, Subset.refl _, Finset.mem_insert_self _ _, hc0notK0, hK0ne, hK0conn, hK0sep,
            Or.inr ⟨hH0_conn, h2c⟩⟩
        · push_neg at h2c
          obtain ⟨z, hz_disc⟩ := h2c
          have hzc0 : z.1 ≠ c0 := by
            intro heq; apply hz_disc
            let iso : G.induce (K0 : Set (Fin n)) ≃g H0.induce {w | w ≠ z} :=
              { toFun := fun a => ⟨⟨a.1, Finset.mem_insert_of_mem a.2⟩,
                  fun h => hc0notK0 (by have h1 : a.1 = z.1 := congrArg Subtype.val h; rw [← heq, ← h1]; exact a.2)⟩
                invFun := fun a => ⟨a.1.1, (Finset.mem_insert.mp a.1.2).resolve_left
                  (fun h => a.2 (Subtype.ext (h.trans heq.symm)))⟩
                left_inv := fun a => Subtype.ext rfl
                right_inv := fun a => Subtype.ext (Subtype.ext rfl)
                map_rel_iff' := fun {_ _} => Iff.rfl }
            haveI : Nonempty ↑({w : {v : Fin n // v ∈ T0} | w ≠ z}) := by
              obtain ⟨u⟩ := hK0conn.nonempty; exact ⟨iso u⟩
            refine SimpleGraph.Connected.mk fun a b => ?_
            obtain ⟨W⟩ := hK0conn.preconnected (iso.symm a) (iso.symm b)
            have ha : iso (iso.symm a) = a := iso.apply_symm_apply a
            have hb : iso (iso.symm b) = b := iso.apply_symm_apply b
            rw [← ha, ← hb]; exact (W.map iso.toHom).reachable
          have hzK0 : z.1 ∈ K0 := (Finset.mem_insert.mp z.2).resolve_left hzc0
          have hc0_ne_z : (⟨c0, Finset.mem_insert_self _ _⟩ : {v : Fin n // v ∈ T0}) ≠ z :=
            fun h => hzc0 (congrArg Subtype.val h).symm
          let Hz := H0.induce {w | w ≠ z}
          let CompC : Finset {v : Fin n // v ∈ T0} := Finset.univ.filter fun w =>
            ∃ hw : w ≠ z, Hz.Reachable ⟨⟨c0, Finset.mem_insert_self _ _⟩, hc0_ne_z⟩ ⟨w, hw⟩
          have hex_out : ∃ a : {v : Fin n // v ∈ T0}, a ≠ z ∧ a ∉ CompC := by
            by_contra hall; push_neg at hall
            apply hz_disc
            haveI : Nonempty ↑({w : {v : Fin n // v ∈ T0} | w ≠ z}) :=
              ⟨⟨⟨c0, Finset.mem_insert_self _ _⟩, hc0_ne_z⟩⟩
            refine SimpleGraph.Connected.mk fun a b => ?_
            obtain ⟨_, ha⟩ := (Finset.mem_filter.mp (hall a.1 a.2)).2
            obtain ⟨_, hb⟩ := (Finset.mem_filter.mp (hall b.1 b.2)).2
            exact ha.symm.trans hb
          obtain ⟨a0, ha0z, ha0notC⟩ := hex_out
          let K1 : Finset (Fin n) := K0.filter fun w =>
            ∃ hwT : w ∈ T0, ∃ hwz : (⟨w, hwT⟩ : {v : Fin n // v ∈ T0}) ≠ z,
              Hz.Reachable ⟨a0, ha0z⟩ ⟨⟨w, hwT⟩, hwz⟩
          have ha0_ne_c0 : a0.1 ≠ c0 := by
            intro h; apply ha0notC
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0z, ?_⟩
            have heq : (⟨a0, ha0z⟩ : {w : {v : Fin n // v ∈ T0} // w ≠ z}) =
                ⟨⟨c0, Finset.mem_insert_self _ _⟩, hc0_ne_z⟩ := Subtype.ext (Subtype.ext h)
            rw [heq]
          have ha0K0 : a0.1 ∈ K0 := (Finset.mem_insert.mp a0.2).resolve_left ha0_ne_c0
          have ha0K1 : a0.1 ∈ K1 := Finset.mem_filter.mpr ⟨ha0K0, a0.2, ha0z, SimpleGraph.Reachable.refl _⟩
          have hK1_sub_K0 : K1 ⊆ K0 := Finset.filter_subset _ _
          have hz_notK1 : z.1 ∉ K1 := by
            intro h; obtain ⟨_, hwz, _⟩ := (Finset.mem_filter.mp h).2
            exact hwz (Subtype.ext rfl)
          have hK1_lt : K1.card < K0.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hK1_sub_K0, fun h => hz_notK1 (h ▸ hzK0)⟩)
          have hK1_sep : ∀ u ∈ K1, ∀ w ∈ D, G.Adj u w → w ∈ K1 ∨ w = z.1 := by
            intro u hu w hwD hadj
            by_cases hwz : w = z.1
            · exact Or.inr hwz
            · left
              obtain ⟨huK0, huT, huz, hru⟩ := Finset.mem_filter.mp hu
              rcases hK0sep u huK0 w hwD hadj with hwK0 | hwc0
              · have hwT : w ∈ T0 := Finset.mem_insert_of_mem hwK0
                have hwz' : (⟨w, hwT⟩ : {v : Fin n // v ∈ T0}) ≠ z := fun h => hwz (congrArg Subtype.val h)
                refine Finset.mem_filter.mpr ⟨hwK0, hwT, hwz',
                  hru.trans (SimpleGraph.Adj.reachable (show Hz.Adj ⟨⟨u, huT⟩, huz⟩ ⟨⟨w, hwT⟩, hwz'⟩ from hadj))⟩
              · exfalso; apply ha0notC
                have hrc : Hz.Reachable ⟨a0, ha0z⟩ ⟨⟨c0, Finset.mem_insert_self _ _⟩, hc0_ne_z⟩ :=
                  hru.trans (SimpleGraph.Adj.reachable (show Hz.Adj ⟨⟨u, huT⟩, huz⟩
                    ⟨⟨c0, Finset.mem_insert_self _ _⟩, hc0_ne_z⟩ from hwc0 ▸ hadj))
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0z, hrc.symm⟩
          have hK1_conn : (G.induce (K1 : Set (Fin n))).Connected := by
            haveI : Nonempty {v : Fin n // v ∈ K1} := ⟨⟨a0.1, ha0K1⟩⟩
            have hto_a0 : ∀ u : {v : Fin n // v ∈ K1}, (G.induce (K1 : Set (Fin n))).Reachable ⟨a0.1, ha0K1⟩ u := by
              intro u
              obtain ⟨_, huT, huz, hru⟩ := Finset.mem_filter.mp u.2
              obtain ⟨W⟩ := hru
              have hlift : ∀ {p q : {w : {v : Fin n // v ∈ T0} // w ≠ z}} (P : Hz.Walk p q)
                  (hp : p.1.1 ∈ K1) (hq : q.1.1 ∈ K1),
                  (G.induce (K1 : Set (Fin n))).Reachable ⟨p.1.1, hp⟩ ⟨q.1.1, hq⟩ := by
                intro p q P
                induction P with
                | nil => intro hp hq; exact SimpleGraph.Reachable.refl _
                | @cons p1 p2 _ h12 _ ih =>
                  intro hp1 hp3
                  have hp2D : p2.1.1 ∈ D := by
                    rcases Finset.mem_insert.mp p2.1.2 with h | h
                    · exact h ▸ hc0D
                    · exact hK0sub h
                  have hp2K1 : p2.1.1 ∈ K1 := (hK1_sep p1.1.1 hp1 p2.1.1 hp2D h12).resolve_right
                    (fun h => p2.2 (Subtype.ext h))
                  exact (SimpleGraph.Adj.reachable (show (G.induce (K1 : Set (Fin n))).Adj
                    ⟨p1.1.1, hp1⟩ ⟨p2.1.1, hp2K1⟩ from h12)).trans (ih hp2K1 hp3)
              exact hlift W ha0K1 u.2
            exact SimpleGraph.Connected.mk fun u v => (hto_a0 u).symm.trans (hto_a0 v)
          have hK1_adjz : ∃ u ∈ K1, G.Adj u z.1 := by
            obtain ⟨W⟩ := hK0conn.preconnected ⟨a0.1, ha0K0⟩ ⟨z.1, hzK0⟩
            have hfind : ∀ {p q : {v : Fin n // v ∈ K0}} (P : (G.induce (K0 : Set (Fin n))).Walk p q),
                q = ⟨z.1, hzK0⟩ → p.1 ∈ K1 → ∃ u ∈ K1, G.Adj u z.1 := by
              intro p q P
              induction P with
              | nil => intro hq hp; subst hq; exact (hz_notK1 hp).elim
              | @cons p1 p2 _ h12 _ ih =>
                intro hq hp1
                rcases hK1_sep p1.1 hp1 p2.1 (hK0sub p2.2) h12 with hp2K1 | hp2z
                · exact ih hq hp2K1
                · exact ⟨p1.1, hp1, hp2z ▸ h12⟩
            exact hfind W rfl ha0K1
          obtain ⟨B_int, b, hBsub, hbmem, hbnotB, hBne, hBconn, hBsep, hB2c⟩ :=
            ih K1.card (by omega) z.1 K1 (le_refl _) (hK0sub hzK0) (Subset.trans hK1_sub_K0 hK0sub)
              hz_notK1 ⟨a0.1, ha0K1⟩ hK1_conn hK1_sep hK1_adjz
          refine ⟨B_int, b, Subset.trans hBsub hK1_sub_K0, ?_, hbnotB, hBne, hBconn, hBsep, hB2c⟩
          rcases Finset.mem_insert.mp hbmem with rfl | hbK1
          · exact Finset.mem_insert_of_mem hzK0
          · exact Finset.mem_insert_of_mem (hK1_sub_K0 hbK1)
  exact hstrong K.card c K (le_refl _) hcD hKsub hcnotK hKne hKconn hKsep hKadjc

/- ### Part 2: Component Properties & Contractions `G1..G5` -/

/-- Helper: reachability from any vertex `u ∈ D \ {z}` to a target set `A` avoiding `z` in a
2-connected graph `G`, stopping at the first exit from `D`. -/
private lemma first_exit_from_D {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {z : Fin n}
    (hG2c : ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected)
    (u tgt : Fin n) (huD : u ∈ D) (huz : u ≠ z) (htgt_notD : tgt ∉ D) (htgt_z : tgt ≠ z) :
    ∃ a ∈ D, ∃ b ∉ D, ∃ haz : a ≠ z, b ≠ z ∧ G.Adj a b ∧
      ∃ W : (G.induce {w | w ≠ z}).Walk ⟨u, huz⟩ ⟨a, haz⟩, ∀ v ∈ W.support, v.1 ∈ D := by
  obtain ⟨W⟩ := (hG2c z).preconnected ⟨u, huz⟩ ⟨tgt, htgt_z⟩
  have haux : ∀ {p q : {w : Fin n // w ≠ z}} (P : (G.induce {w | w ≠ z}).Walk p q),
      p.1 ∈ D → q.1 ∉ D →
      ∃ a ∈ D, ∃ b ∉ D, ∃ haz : a ≠ z, b ≠ z ∧ G.Adj a b ∧
        ∃ R : (G.induce {w | w ≠ z}).Walk p ⟨a, haz⟩, ∀ v ∈ R.support, v.1 ∈ D := by
    intro p q P
    induction P with
    | nil => intro hp hq; exact (hq hp).elim
    | @cons p1 p2 _ h12 _ ih =>
      intro hp1 hq
      by_cases hp2D : p2.1 ∈ D
      · obtain ⟨a, haD, b, hbD, haz, hbz, hab, R, hR⟩ := ih hp2D hq
        refine ⟨a, haD, b, hbD, haz, hbz, hab, SimpleGraph.Walk.cons h12 R, fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hr
        · exact hp1
        · exact hR v hr
      · exact ⟨p1.1, hp1, p2.1, hp2D, p1.2, p2.2, h12, SimpleGraph.Walk.nil,
          fun v hv => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv; exact hv ▸ hp1⟩
  obtain ⟨a, haD, b, hbD, haz, hbz, hab, R, hR⟩ := haux W huD htgt_notD
  exact ⟨a, haD, b, hbD, haz, hbz, hab, R, hR⟩

/-- Step 2-connectivity of `monoContract G S (insert u0 D) ⊔ {none, some u0'}` when `D` is a
connected component of `G - V_out` (`x ∈ V_out`), `N_G(D) ⊆ insert u0 S` (with `u0 ∈ V_out`,
`S ⊆ V_out`, `u0 ∉ S`, `S.Nonempty`, `∃ d ∈ D, G.Adj d u0`, `∃ d ∈ D, ∃ s ∈ S, G.Adj d s`),
and `G` is 2-connected. -/
private lemma contract_comp_2conn {n : ℕ} (G : SimpleGraph (Fin n))
    (hG2c : ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected)
    (D S : Finset (Fin n)) (u0 x : Fin n)
    (hDconn : (G.induce (D : Set (Fin n))).Connected)
    (hu0_notD : u0 ∉ D) (hdisj_SD : Disjoint S D) (hu0_notS : u0 ∉ S)
    (hx_notD : x ∉ D) (hx_notu0 : x ≠ u0) (hx_notS : x ∉ S)
    (hnbrD : ∀ v ∈ D, ∀ w : Fin n, G.Adj v w → w ∈ D ∨ w = u0 ∨ w ∈ S)
    (hadj_u0 : ∃ d ∈ D, G.Adj d u0) (hadj_S : ∃ d ∈ D, ∃ s ∈ S, G.Adj d s) :
    let T := insert u0 D
    let H := monoContract G S T
    let u0' : {v : Fin n // v ∈ T} := ⟨u0, Finset.mem_insert_self _ _⟩
    let He := H ⊔ SimpleGraph.fromEdgeSet {s((none : Option {v : Fin n // v ∈ T}), some u0')}
    He.Connected ∧ ∀ z : Option {v : Fin n // v ∈ T}, (He.induce {w | w ≠ z}).Connected := by
  intro T H u0' He
  obtain ⟨du, hduD, hdu_adj⟩ := hadj_u0
  obtain ⟨ds, hdsD, s0, hs0S, hds_adj⟩ := hadj_S
  have hD_reach : ∀ a b : {w : Fin n // w ∈ T}, a.1 ∈ D → b.1 ∈ D →
      ∃ W : H.Walk (some a) (some b), none ∉ W.support ∧ some u0' ∉ W.support := by
    intro a b ha hb
    obtain ⟨W⟩ := hDconn.preconnected ⟨a.1, ha⟩ ⟨b.1, hb⟩
    have hlift : ∀ {p q : {w : Fin n // w ∈ D}} (P : (G.induce (D : Set (Fin n))).Walk p q),
        ∃ W' : H.Walk (some ⟨p.1, Finset.mem_insert_of_mem p.2⟩) (some ⟨q.1, Finset.mem_insert_of_mem q.2⟩),
          none ∉ W'.support ∧ some u0' ∉ W'.support := by
      intro p q P
      induction P with
      | @nil u =>
        refine ⟨SimpleGraph.Walk.nil, by simp, ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
        intro heq; have hv : u0 = u.1 := congrArg Subtype.val (Option.some.inj heq)
        exact hu0_notD (by rw [hv]; exact u.2)
      | @cons p1 p2 _ h12 _ ih =>
        obtain ⟨W', h1, h2⟩ := ih
        have h12H : H.Adj (some ⟨p1.1, Finset.mem_insert_of_mem p1.2⟩) (some ⟨p2.1, Finset.mem_insert_of_mem p2.2⟩) := h12
        refine ⟨SimpleGraph.Walk.cons h12H W', ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg; exact ⟨by simp, h1⟩
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg
          exact ⟨fun heq => hu0_notD (by have hv : u0 = p1.1 := congrArg Subtype.val (Option.some.inj heq); rw [hv]; exact p1.2), h2⟩
    exact hlift W
  have hconn : He.Connected := by
    haveI : Nonempty (Option {v : Fin n // v ∈ T}) := ⟨none⟩
    have hto : ∀ z : Option {v : Fin n // v ∈ T}, He.Reachable z (some u0') := by
      intro z; cases z with
      | none => exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
      | some w =>
        rcases Finset.mem_insert.mp w.2 with hw | hwD
        · exact (congrArg some (Subtype.ext hw) : some w = some u0') ▸ SimpleGraph.Reachable.refl _
        · obtain ⟨W, _, _⟩ := hD_reach w ⟨du, Finset.mem_insert_of_mem hduD⟩ hwD hduD
          exact (W.map (SimpleGraph.Hom.ofLE le_sup_left)).reachable.trans
            (SimpleGraph.Adj.reachable (Or.inl hdu_adj))
    exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
  refine ⟨hconn, fun z => ?_⟩
  cases z with
  | none =>
    haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T} | w ≠ none}) := ⟨⟨some u0', by simp⟩⟩
    have hto : ∀ a : {w : Option {v : Fin n // v ∈ T} // w ≠ none},
        (He.induce {w | w ≠ none}).Reachable a ⟨some u0', by simp⟩ := by
      intro a; cases ha : a.1 with
      | none => exact (a.2 ha).elim
      | some w =>
        rcases Finset.mem_insert.mp w.2 with hwu | hwD
        · have : a = ⟨some u0', by simp⟩ := Subtype.ext (ha.trans (congrArg some (Subtype.ext hwu)))
          rw [this]
        · obtain ⟨W, hno, _⟩ := hD_reach w ⟨du, Finset.mem_insert_of_mem hduD⟩ hwD hduD
          have haux : ∀ {p q : Option {v : Fin n // v ∈ T}} (P : H.Walk p q)
              (hp : p ≠ none) (hq : q ≠ none), none ∉ P.support →
              (He.induce {w | w ≠ none}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
            intro p q P
            induction P with
            | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
            | @cons p1 p2 _ h12 rest ih =>
              intro hp1 hp3 hnoP
              have hp2 : p2 ≠ none := fun h => hnoP (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support rest))
              exact (SimpleGraph.Adj.reachable (show (He.induce {w | w ≠ none}).Adj ⟨p1, hp1⟩ ⟨p2, hp2⟩ from Or.inl h12)).trans
                (ih hp2 hp3 (fun hm => hnoP (List.mem_cons_of_mem _ hm)))
          have ha_eq : a = ⟨some w, by simp⟩ := Subtype.ext ha
          rw [ha_eq]
          exact (haux W (by simp) (by simp) hno).trans
            (SimpleGraph.Adj.reachable (show (He.induce {w | w ≠ none}).Adj
              ⟨some ⟨du, Finset.mem_insert_of_mem hduD⟩, by simp⟩ ⟨some u0', by simp⟩ from Or.inl hdu_adj))
    exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
  | some z0 =>
    by_cases hzu : z0 = u0'
    · subst hzu
      haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T} | w ≠ some u0'}) := ⟨⟨none, by simp⟩⟩
      have hto : ∀ a : {w : Option {v : Fin n // v ∈ T} // w ≠ some u0'},
          (He.induce {w | w ≠ some u0'}).Reachable a ⟨none, by simp⟩ := by
        intro a; cases ha : a.1 with
        | none => have : a = ⟨none, by simp⟩ := Subtype.ext ha; rw [this]
        | some w =>
          have hwD : w.1 ∈ D := (Finset.mem_insert.mp w.2).resolve_left
            (fun h => a.2 (ha.trans (congrArg some (Subtype.ext h))))
          obtain ⟨W, _, hnou⟩ := hD_reach w ⟨ds, Finset.mem_insert_of_mem hdsD⟩ hwD hdsD
          have haux : ∀ {p q : Option {v : Fin n // v ∈ T}} (P : H.Walk p q)
              (hp : p ≠ some u0') (hq : q ≠ some u0'), some u0' ∉ P.support →
              (He.induce {w | w ≠ some u0'}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
            intro p q P
            induction P with
            | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
            | @cons p1 p2 _ h12 rest ih =>
              intro hp1 hp3 hnoP
              have hp2 : p2 ≠ some u0' := fun h => hnoP (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support rest))
              exact (SimpleGraph.Adj.reachable (show (He.induce {w | w ≠ some u0'}).Adj ⟨p1, hp1⟩ ⟨p2, hp2⟩ from Or.inl h12)).trans
                (ih hp2 hp3 (fun hm => hnoP (List.mem_cons_of_mem _ hm)))
          have hds_ne : some ⟨ds, Finset.mem_insert_of_mem hdsD⟩ ≠ some u0' := fun h =>
            hu0_notD (by have hv : ds = u0 := congrArg Subtype.val (Option.some.inj h); rwa [← hv])
          have ha_eq : a = ⟨some w, fun h => hu0_notD (by have hv : w.1 = u0 := congrArg Subtype.val (Option.some.inj h); rwa [← hv])⟩ := Subtype.ext ha
          rw [ha_eq]
          exact (haux W _ hds_ne hnou).trans
            (SimpleGraph.Adj.reachable (show (He.induce {w | w ≠ some u0'}).Adj
              ⟨some ⟨ds, Finset.mem_insert_of_mem hdsD⟩, hds_ne⟩ ⟨none, by simp⟩ from Or.inl ⟨s0, hs0S, hds_adj⟩))
      exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
    · have hzD : z0.1 ∈ D := (Finset.mem_insert.mp z0.2).resolve_left (fun h => hzu (Subtype.ext h))
      haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T} | w ≠ some z0}) := ⟨⟨none, by simp⟩⟩
      have hto : ∀ a : {w : Option {v : Fin n // v ∈ T} // w ≠ some z0},
          (He.induce {w | w ≠ some z0}).Reachable a ⟨none, by simp⟩ := by
        intro a; cases ha : a.1 with
        | none => have : a = ⟨none, by simp⟩ := Subtype.ext ha; rw [this]
        | some w =>
          by_cases hwu : w = u0'
          · have ha_eq : a = ⟨some u0', fun h => hzu (Option.some.inj h).symm⟩ := Subtype.ext (ha.trans (congrArg some hwu))
            rw [ha_eq]
            exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
          · have hwD : w.1 ∈ D := (Finset.mem_insert.mp w.2).resolve_left (fun h => hwu (Subtype.ext h))
            have hwz : w.1 ≠ z0.1 := fun h => a.2 (ha.trans (congrArg some (Subtype.ext h)))
            have hxz : x ≠ z0.1 := fun h => hx_notD (h ▸ hzD)
            obtain ⟨a1, ha1D, b1, hb1notD, ha1z, _, ha1b1, W, hWD⟩ :=
              first_exit_from_D hG2c w.1 x hwD hwz hx_notD hxz
            have hlift : ∀ {p q : {v : Fin n // v ≠ z0.1}} (P : (G.induce {v | v ≠ z0.1}).Walk p q)
                (hp : p.1 ∈ D) (hq : q.1 ∈ D), (∀ v ∈ P.support, v.1 ∈ D) →
                (He.induce {v | v ≠ some z0}).Reachable
                  ⟨some ⟨p.1, Finset.mem_insert_of_mem hp⟩, fun h => p.2 (congrArg Subtype.val (Option.some.inj h))⟩
                  ⟨some ⟨q.1, Finset.mem_insert_of_mem hq⟩, fun h => q.2 (congrArg Subtype.val (Option.some.inj h))⟩ := by
              intro p q P
              induction P with
              | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
              | @cons p1 p2 _ h12 rest ih =>
                intro hp1 hq hall
                have hp2D : p2.1 ∈ D := hall p2 (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
                exact (SimpleGraph.Adj.reachable (show (He.induce {v | v ≠ some z0}).Adj
                  ⟨some ⟨p1.1, Finset.mem_insert_of_mem hp1⟩, fun h => p1.2 (congrArg Subtype.val (Option.some.inj h))⟩
                  ⟨some ⟨p2.1, Finset.mem_insert_of_mem hp2D⟩, fun h => p2.2 (congrArg Subtype.val (Option.some.inj h))⟩
                  from Or.inl h12)).trans (ih hp2D hq (fun v hv => hall v (List.mem_cons_of_mem _ hv)))
            have ha_eq : a = ⟨some w, fun h => hwz (congrArg Subtype.val (Option.some.inj h))⟩ := Subtype.ext ha
            rw [ha_eq]
            have hreach1 := hlift W hwD ha1D hWD
            rcases (hnbrD a1 ha1D b1 ha1b1).resolve_left hb1notD with hb1u0 | hb1S
            · have hadj1 : (He.induce {v | v ≠ some z0}).Adj
                  ⟨some ⟨a1, Finset.mem_insert_of_mem ha1D⟩, fun h => ha1z (congrArg Subtype.val (Option.some.inj h))⟩
                  ⟨some u0', fun h => hzu (Option.some.inj h).symm⟩ :=
                Or.inl (by change G.Adj a1 u0; rw [← hb1u0]; exact ha1b1)
              have hadj2 : (He.induce {v | v ≠ some z0}).Adj
                  ⟨some u0', fun h => hzu (Option.some.inj h).symm⟩ ⟨none, by simp⟩ :=
                Or.inr (by simp [SimpleGraph.fromEdgeSet_adj])
              exact hreach1.trans ((SimpleGraph.Adj.reachable hadj1).trans (SimpleGraph.Adj.reachable hadj2))
            · have hadj1 : (He.induce {v | v ≠ some z0}).Adj
                  ⟨some ⟨a1, Finset.mem_insert_of_mem ha1D⟩, fun h => ha1z (congrArg Subtype.val (Option.some.inj h))⟩
                  ⟨none, by simp⟩ := Or.inl ⟨b1, hb1S, ha1b1⟩
              exact hreach1.trans (SimpleGraph.Adj.reachable hadj1)
      exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm

/-- Given `s <= k - 2` and a component `D` of `G - (Q1 ∪ Q2 ∪ {y})`, either `G` has `k`
consecutive `(x, y)`-paths, or `D` satisfies:
1. `N_G(D) ∩ Q1` and `N_G(D) ∩ (Q2 \ {x})` are both nonempty;
2. There is a matching of size 2 between `D` and `Q1`;
3. For every 2-connected end-block `(B_int, b)` of `D`, `N_G(B_int) ∩ Q1` is nonempty. -/
private lemma comp_properties {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hn4 : 4 ≤ n) (hIH : BipGHLMFin (n + G.edgeFinset.card - 1))
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y : Fin n) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hG2c : G.Connected ∧ ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected)
    (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card)
    (Q1 Q2 : Finset (Fin n)) (hQ : IsMaxCore G col x y Q1 Q2)
    (hNxQ1 : ∀ w, G.Adj x w ↔ w ∈ Q1) (hNyQ1 : ∀ w, G.Adj y w ↔ w ∈ Q1)
    (hs_le : Q2.card - 1 ≤ k - 2)
    (D : Finset (Fin n)) (hDne : D.Nonempty)
    (hDsub : D ⊆ Finset.univ \ (Q1 ∪ Q2 ∪ {y}))
    (hDconn : (G.induce (D : Set (Fin n))).Connected)
    (hDnbr : ∀ v ∈ D, ∀ w : Fin n, G.Adj v w → w ∈ D ∨ w ∈ Q1 ∨ w ∈ Q2.erase x) :
    (∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k → ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j) ∨
    ((∃ d ∈ D, ∃ q ∈ Q1, G.Adj d q) ∧
     (∃ d ∈ D, ∃ q ∈ Q2.erase x, G.Adj d q) ∧
     (∃ d1 ∈ D, ∃ d2 ∈ D, ∃ q1 ∈ Q1, ∃ q2 ∈ Q1, d1 ≠ d2 ∧ q1 ≠ q2 ∧ G.Adj d1 q1 ∧ G.Adj d2 q2) ∧
     (∀ (B_int : Finset (Fin n)) (b : Fin n), B_int ⊆ D → b ∈ D → b ∉ B_int → B_int.Nonempty →
       (∀ u ∈ B_int, ∀ w ∈ D, G.Adj u w → w ∈ B_int ∨ w = b) →
       ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).Connected ∧
         ∀ z : {v : Fin n // v ∈ insert b B_int},
           ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ z}).Connected) →
       ∃ u ∈ B_int, ∃ q ∈ Q1, G.Adj u q)) := by
  obtain ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ := hQ
  set s := Q2.card - 1
  have hs1 : 1 ≤ s := by omega
  have hk3 : 3 ≤ k := by omega
  have hD_notQ1 : Disjoint Q1 D := by
    rw [Finset.disjoint_left]; intro w hwQ hwD
    exact (Finset.mem_sdiff.mp (hDsub hwD)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hwQ))
  have hD_notQ2 : Disjoint Q2 D := by
    rw [Finset.disjoint_left]; intro w hwQ hwD
    exact (Finset.mem_sdiff.mp (hDsub hwD)).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hwQ))
  have hy_notD : y ∉ D := fun h => (Finset.mem_sdiff.mp (hDsub h)).2 (Finset.mem_union_right _ (Finset.mem_singleton_self y))
  have hx_notD : x ∉ D := Finset.disjoint_left.mp hD_notQ2 hxQ2
  have hD_not_xy : ∀ v ∈ D, v ≠ x ∧ v ≠ y := fun v hv =>
    ⟨fun h => hx_notD (h ▸ hv), fun h => hy_notD (h ▸ hv)⟩
  -- Every vertex in `D` has `|N_G(v) ∩ Q1| <= s + 1`, `|N_G(v) ∩ Q2| <= s`, and touches AT MOST ONE of Q1, Q2.
  have hD_bipQ : ∀ v ∈ D, (∀ w ∈ Q1, ¬ G.Adj v w) ∨ (∀ w ∈ Q2, ¬ G.Adj v w) := by
    intro v hv
    by_cases hcv : col v = col x
    · right; intro w hw hadj; exact hcol v w hadj (hcv.trans (hQ2_col w hw).symm)
    · left; intro w hw hadj
      have h1 : col v = !col x := by cases hc : col x <;> cases hv' : col v <;> simp [hc, hv'] at hcv ⊢
      exact hcol v w hadj (h1.trans (hQ1_col w hw).symm)
  have hD_degD : ∀ v ∈ D, 2 ≤ (D.filter fun w => G.Adj v w).card := by
    intro v hv
    have hvxy := hD_not_xy v hv
    have hdv := hdeg v hvxy.1 hvxy.2
    have hmax := hQ_max v (Finset.disjoint_right.mp hD_notQ1 hv)
      (Finset.disjoint_right.mp hD_notQ2 hv) hvxy.2
    rcases hD_bipQ v hv with hno1 | hno2
    · have hsub : (Finset.univ.filter fun w => G.Adj v w) ⊆
          (D.filter fun w => G.Adj v w) ∪ (Q2.filter fun w => G.Adj v w) := by
        intro w hw; have hadj := (Finset.mem_filter.mp hw).2
        rcases hDnbr v hv w hadj with hD | h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, hadj⟩)
        · exact (hno1 w h1 hadj).elim
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp h2).2, hadj⟩)
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _); omega
    · have hsub : (Finset.univ.filter fun w => G.Adj v w) ⊆
          (D.filter fun w => G.Adj v w) ∪ (Q1.filter fun w => G.Adj v w) := by
        intro w hw; have hadj := (Finset.mem_filter.mp hw).2
        rcases hDnbr v hv w hadj with hD | h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, hadj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, hadj⟩)
        · exact (hno2 w (Finset.mem_erase.mp h2).2 hadj).elim
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _); omega
  have hD_ge3 : 3 ≤ D.card := by
    obtain ⟨v0, hv0⟩ := hDne
    have h2 := hD_degD v0 hv0
    have hv0_not : v0 ∉ D.filter fun w => G.Adj v0 w := fun h => G.loopless.irrefl v0 (Finset.mem_filter.mp h).2
    have hsub : insert v0 (D.filter fun w => G.Adj v0 w) ⊆ D := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | h
      · exact hv0
      · exact (Finset.mem_filter.mp h).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv0_not] at hle; omega
  have hD_card_lt : D.card + 2 < n := by
    have hQ12y : (Q1 ∪ Q2 ∪ {y}).card = Q1.card + Q2.card + 1 := by
      have hdisj1 : Disjoint (Q1 ∪ Q2) {y} := by
        rw [Finset.disjoint_singleton_right]; simp [hyQ1, hyQ2]
      rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisjQ, Finset.card_singleton]
    have hdiff : (Finset.univ \ (Q1 ∪ Q2 ∪ {y})).card = n - (Q1.card + Q2.card + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hQ12y]
    have hle := Finset.card_le_card hDsub; omega
  let NQ1 := Q1.filter fun q => ∃ d ∈ D, G.Adj d q
  let NQ2 := (Q2.erase x).filter fun q => ∃ d ∈ D, G.Adj d q
  -- Claim B: `NQ1` is nonempty (`G_1`).
  by_cases hNQ1_empty : NQ1.card = 0
  · left
    have hnoQ1 : ∀ d ∈ D, ∀ q ∈ Q1, ¬ G.Adj d q := by
      intro d hd q hq hadj
      have hm : q ∈ NQ1 := Finset.mem_filter.mpr ⟨hq, d, hd, hadj⟩
      have := Finset.card_pos.mpr ⟨q, hm⟩; omega
    have hNQ2_ge2 : 2 ≤ NQ2.card := by
      obtain ⟨d0, hd0⟩ := hDne
      have hpos : 0 < NQ2.card := by
        obtain ⟨W⟩ := hG2c.1.preconnected d0 x
        have hfind : ∀ {p q : Fin n} (P : G.Walk p q), p ∈ D → q ∉ D → ∃ w ∈ NQ2, True := by
          intro p q P
          induction P with
          | nil => intro hp hq; exact (hq hp).elim
          | @cons p1 p2 _ h12 _ ih =>
            intro hp1 hq
            rcases hDnbr p1 hp1 p2 h12 with hp2D | hp2Q1 | hp2Q2
            · exact ih hp2D hq
            · exact (hnoQ1 p1 hp1 p2 hp2Q1 h12).elim
            · exact ⟨p2, Finset.mem_filter.mpr ⟨hp2Q2, p1, hp1, h12⟩, trivial⟩
        obtain ⟨w, hw, _⟩ := hfind W hd0 hx_notD
        exact Finset.card_pos.mpr ⟨w, hw⟩
      by_contra hlt
      have h1 : NQ2.card = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      have huQ2 : u ∈ Q2.erase x := (Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)).1
      have hd0u : d0 ≠ u := fun h => Finset.disjoint_left.mp hD_notQ2 (Finset.mem_erase.mp huQ2).2 (h ▸ hd0)
      have hxu : x ≠ u := (Finset.mem_erase.mp huQ2).1.symm
      obtain ⟨a, haD, b, hbnotD, _, hbu, hab, _, _⟩ := first_exit_from_D hG2c.2 d0 x hd0 hd0u hx_notD hxu
      rcases (hDnbr a haD b hab).resolve_left hbnotD with hb1 | hb2
      · exact hnoQ1 a haD b hb1 hab
      · have hbN : b ∈ NQ2 := Finset.mem_filter.mpr ⟨hb2, a, haD, hab⟩
        rw [hu, Finset.mem_singleton] at hbN; exact hbu hbN
    have hs2 : 2 ≤ s := by
      have hle : NQ2.card ≤ (Q2.erase x).card := Finset.card_filter_le _ _
      rw [Finset.card_erase_of_mem hxQ2] at hle; omega
    obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < NQ2.card)
    have hu1Q2e : u1 ∈ Q2.erase x := (Finset.mem_filter.mp hu1).1
    have hu1Q2 : u1 ∈ Q2 := (Finset.mem_erase.mp hu1Q2e).2
    have hu1x : u1 ≠ x := (Finset.mem_erase.mp hu1Q2e).1
    let S1 := NQ2.erase u1
    have hS1_pos : 0 < S1.card := by rw [Finset.card_erase_of_mem hu1]; omega
    obtain ⟨s1, hs1_mem⟩ := Finset.card_pos.mp hS1_pos
    have hS1_sub : S1 ⊆ (Q2.erase x).erase u1 := fun w hw =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1⟩
    have hS1_card : S1.card ≤ s - 1 := by
      have h1 := Finset.card_le_card hS1_sub
      rw [Finset.card_erase_of_mem hu1Q2e, Finset.card_erase_of_mem hxQ2] at h1; exact h1
    let T1 := insert u1 D
    have hu1_notD : u1 ∉ D := Finset.disjoint_left.mp hD_notQ2 hu1Q2
    have hdisj_S1T1 : Disjoint S1 T1 := by
      rw [Finset.disjoint_left]; intro w hwS hwT
      rcases Finset.mem_insert.mp hwT with rfl | hwD
      · exact (Finset.mem_erase.mp hwS).1 rfl
      · exact Finset.disjoint_left.mp hD_notQ2 (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hwS).2).1).2 hwD
    let G1 := monoContract G S1 T1
    let u1' : {v : Fin n // v ∈ T1} := ⟨u1, Finset.mem_insert_self _ _⟩
    have hG1_2c := contract_comp_2conn G hG2c.2 D S1 u1 x hDconn hu1_notD
      (Disjoint.mono_right (Finset.subset_insert _ _) hdisj_S1T1) (Finset.notMem_erase _ _)
      hx_notD hu1x.symm (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1).1 rfl)
      (fun v hv w hadj => by
        rcases hDnbr v hv w hadj with hD | h1 | h2
        · exact Or.inl hD
        · exact (hnoQ1 v hv w h1 hadj).elim
        · by_cases hwu : w = u1
          · exact Or.inr (Or.inl hwu)
          · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨h2, v, hv, hadj⟩⟩)))
      (Finset.mem_filter.mp hu1).2
      (by obtain ⟨d, hd, hds⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hs1_mem).2).2; exact ⟨d, hd, s1, hs1_mem, hds⟩)
    have hG1_col := monoContract_bipartite G col hcol S1 T1 (col x)
      (fun w hw => hQ2_col w (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1).2)
    have hG1_edges := monoContract_edges_le G S1 T1 hdisj_S1T1
    have hG1_deg : ∀ v : Option {w : Fin n // w ∈ T1}, v ≠ none → v ≠ some u1' →
        (k - s + 2) + 1 ≤ (Finset.univ.filter fun w => G1.Adj v w).card := by
      intro v hvn hvu; cases v with
      | none => exact (hvn rfl).elim
      | some v0 =>
        have hvD : v0.1 ∈ D := (Finset.mem_insert.mp v0.2).resolve_left (fun h => hvu (congrArg some (Subtype.ext h)))
        have hdv := hdeg v0.1 (hD_not_xy v0.1 hvD).1 (hD_not_xy v0.1 hvD).2
        have hge := monoContract_deg_ge hdisj_S1T1 v0 ∅ (s - 1) (s - 2)
          (fun w hadj => by
            rcases hDnbr v0.1 hvD w hadj with hD | h1 | h2
            · exact Or.inl (Finset.mem_insert_of_mem hD)
            · exact (hnoQ1 v0.1 hvD w h1 hadj).elim
            · by_cases hwu : w = u1
              · exact Or.inl (hwu ▸ Finset.mem_insert_self _ _)
              · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨h2, v0.1, hvD, hadj⟩⟩)))
          (fun A hA => le_trans (Finset.card_le_card fun w hw => (hA w hw).1) hS1_card)
          (by simp; omega)
        dsimp only [G1] at hge ⊢; omega
    have hcardG1 : Fintype.card (Option {v : Fin n // v ∈ T1}) = D.card + 2 := by
      rw [Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hu1_notD]
    obtain ⟨ℓ1, hℓ1, hP1⟩ := bipGHLM_of_fintype hIH G1 (fun | none => col x | some a => col a.1)
      (by rw [hcardG1]; omega)
      (by rw [hcardG1]; exact le_trans (Nat.add_le_add (show D.card + 2 ≤ n - 1 by omega) hG1_edges) (by omega))
      hG1_col none (some u1') (by simp)
      hG1_2c (k - s + 2) (by omega) hG1_deg
    obtain ⟨w0, hw0Q1⟩ := Finset.card_pos.mp (by omega : 0 < Q1.card)
    refine concat_consecutive k (k - s + 2) (s - 1) (ℓ1 + 2) 2 (by omega) (by omega) (by omega) (by omega) ?_
    intro i hi
    obtain ⟨P, hPp, hPl⟩ := hP1 i hi
    obtain ⟨p, hpS1, Qp, hQpp, hQpl, hQps⟩ := lift_monoContract_path hdisj_S1T1 P hPp
    have hpQ2 : p ∈ Q2 := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hpS1).2).1).2
    have hpu1 : p ≠ u1 := (Finset.mem_erase.mp hpS1).1
    have hpx : x ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hpS1).2).1).1.symm
    have hw0_notQ : w0 ∉ Qp.support := by
      intro hm; rcases hQps w0 hm with rfl | hT1
      · exact Finset.disjoint_left.mp hdisjQ hw0Q1 hpQ2
      · rcases Finset.mem_insert.mp hT1 with h | hD
        · exact Finset.disjoint_left.mp hdisjQ hw0Q1 (h ▸ hu1Q2)
        · exact Finset.disjoint_left.mp hD_notQ1 hw0Q1 hD
    have hy_notQ : y ∉ Qp.support := by
      intro hm; rcases hQps y hm with rfl | hT1
      · exact hyQ2 hpQ2
      · rcases Finset.mem_insert.mp hT1 with h | hD
        · exact hyQ2 (h ▸ hu1Q2)
        · exact hy_notD hD
    let Tail : G.Walk u1 y := SimpleGraph.Walk.cons (hQ_adj w0 hw0Q1 u1 hu1Q2).symm
      (SimpleGraph.Walk.cons ((hNyQ1 w0).mpr hw0Q1).symm SimpleGraph.Walk.nil)
    have hTail_p : Tail.IsPath := by
      have hw0y : w0 ≠ y := fun h => hyQ1 (h ▸ hw0Q1)
      have hu1w0 : u1 ≠ w0 := fun h => Finset.disjoint_left.mp hdisjQ hw0Q1 (h ▸ hu1Q2)
      have hu1y : u1 ≠ y := fun h => hyQ2 (h ▸ hu1Q2)
      exact SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hw0y]))
        (by simp [hu1w0, hu1y])
    have hdisj_QT : ∀ w ∈ Qp.support, w ∈ Tail.support → w = u1 := by
      intro w hwQ hwT
      simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hwT
      rcases hwT with h | h | h
      · exact h
      · exact (hw0_notQ (h ▸ hwQ)).elim
      · exact (hy_notQ (h ▸ hwQ)).elim
    refine ⟨p, Qp.append Tail, append_isPath_of_disj Qp Tail hQpp hTail_p hdisj_QT,
      by simp [Tail, SimpleGraph.Walk.length_append, hQpl, hPl]; omega, fun j hj => ?_⟩
    have hQ1e : j + 1 ≤ (Q1.erase w0).card := by rw [Finset.card_erase_of_mem hw0Q1]; omega
    have hQ2e : j + 1 ≤ (Q2.erase u1).card - 1 := by rw [Finset.card_erase_of_mem hu1Q2]; omega
    obtain ⟨R, hRp, hRl, hRs⟩ := complete_bip_paths_even G (Q1.erase w0) (Q2.erase u1)
      (Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisjQ)
      (fun a ha b hb => hQ_adj a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2)
      x p (Finset.mem_erase.mpr ⟨hu1x.symm, hxQ2⟩) (Finset.mem_erase.mpr ⟨hpu1, hpQ2⟩) hpx
      (j + 1) (by omega) hQ1e hQ2e
    refine ⟨R, hRp, by omega, fun w hwR hwP => ?_⟩
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qp Tail ▸ hwP) with hQ | hT
    · rcases hQps w hQ with rfl | hT1
      · rfl
      · exfalso; rcases hRs w hwR with h1 | h2
        · rcases Finset.mem_insert.mp hT1 with rfl | hD
          · exact Finset.disjoint_left.mp hdisjQ (Finset.mem_erase.mp h1).2 hu1Q2
          · exact Finset.disjoint_left.mp hD_notQ1 (Finset.mem_erase.mp h1).2 hD
        · rcases Finset.mem_insert.mp hT1 with rfl | hD
          · exact (Finset.mem_erase.mp h2).1 rfl
          · exact Finset.disjoint_left.mp hD_notQ2 (Finset.mem_erase.mp h2).2 hD
    · exfalso
      have hwT : w ∈ Tail.support := List.mem_of_mem_tail hT
      simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hwT
      rcases hwT with h | h | h
      · rw [h] at hwR; rcases hRs u1 hwR with h1 | h2
        · exact Finset.disjoint_left.mp hdisjQ (Finset.mem_erase.mp h1).2 hu1Q2
        · exact (Finset.mem_erase.mp h2).1 rfl
      · rw [h] at hwR; rcases hRs w0 hwR with h1 | h2
        · exact (Finset.mem_erase.mp h1).1 rfl
        · exact Finset.disjoint_left.mp hdisjQ hw0Q1 (Finset.mem_erase.mp h2).2
      · rw [h] at hwR; rcases hRs y hwR with h1 | h2
        · exact hyQ1 (Finset.mem_erase.mp h1).2
        · exact hyQ2 (Finset.mem_erase.mp h2).2
  -- Now `NQ1` is nonempty!
  have hNQ1_ne : ∃ d ∈ D, ∃ q ∈ Q1, G.Adj d q := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < NQ1.card)
    obtain ⟨d, hd, hadj⟩ := (Finset.mem_filter.mp hq).2
    exact ⟨d, hd, q, (Finset.mem_filter.mp hq).1, hadj⟩
  -- Claim C: `NQ2` is nonempty (`G_2`).
  by_cases hNQ2_empty : NQ2.card = 0
  · left
    have hnoQ2 : ∀ d ∈ D, ∀ q ∈ Q2.erase x, ¬ G.Adj d q := by
      intro d hd q hq hadj
      have hm : q ∈ NQ2 := Finset.mem_filter.mpr ⟨hq, d, hd, hadj⟩
      have := Finset.card_pos.mpr ⟨q, hm⟩; omega
    have hNQ1_ge2 : 2 ≤ NQ1.card := by
      obtain ⟨d0, hd0⟩ := hDne
      by_contra hlt
      have h1 : NQ1.card = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      have huQ1 : u ∈ Q1 := (Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)).1
      have hd0u : d0 ≠ u := fun h => Finset.disjoint_left.mp hD_notQ1 huQ1 (h ▸ hd0)
      have hxu : x ≠ u := fun h => Finset.disjoint_left.mp hdisjQ huQ1 (h ▸ hxQ2)
      obtain ⟨a, haD, b, hbnotD, _, hbu, hab, _, _⟩ := first_exit_from_D hG2c.2 d0 x hd0 hd0u hx_notD hxu
      rcases (hDnbr a haD b hab).resolve_left hbnotD with hb1 | hb2
      · have hbN : b ∈ NQ1 := Finset.mem_filter.mpr ⟨hb1, a, haD, hab⟩
        rw [hu, Finset.mem_singleton] at hbN; exact hbu hbN
      · exact hnoQ2 a haD b hb2 hab
    obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by omega : 0 < NQ1.card)
    have hu2Q1 : u2 ∈ Q1 := (Finset.mem_filter.mp hu2).1
    let S2 := NQ1.erase u2
    have hS2_pos : 0 < S2.card := by rw [Finset.card_erase_of_mem hu2]; omega
    obtain ⟨s2, hs2_mem⟩ := Finset.card_pos.mp hS2_pos
    let T2 := insert u2 D
    have hu2_notD : u2 ∉ D := Finset.disjoint_left.mp hD_notQ1 hu2Q1
    have hdisj_S2T2 : Disjoint S2 T2 := by
      rw [Finset.disjoint_left]; intro w hwS hwT
      rcases Finset.mem_insert.mp hwT with rfl | hwD
      · exact (Finset.mem_erase.mp hwS).1 rfl
      · exact Finset.disjoint_left.mp hD_notQ1 (Finset.mem_filter.mp (Finset.mem_erase.mp hwS).2).1 hwD
    let G2 := monoContract G S2 T2
    let u2' : {v : Fin n // v ∈ T2} := ⟨u2, Finset.mem_insert_self _ _⟩
    have hG2_2c := contract_comp_2conn G hG2c.2 D S2 u2 x hDconn hu2_notD
      (Disjoint.mono_right (Finset.subset_insert _ _) hdisj_S2T2) (Finset.notMem_erase _ _)
      hx_notD (fun h => Finset.disjoint_left.mp hdisjQ hu2Q1 (h ▸ hxQ2))
      (fun h => Finset.disjoint_left.mp hdisjQ (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1 hxQ2)
      (fun v hv w hadj => by
        rcases hDnbr v hv w hadj with hD | h1 | h2
        · exact Or.inl hD
        · by_cases hwu : w = u2
          · exact Or.inr (Or.inl hwu)
          · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨h1, v, hv, hadj⟩⟩))
        · exact (hnoQ2 v hv w h2 hadj).elim)
      (Finset.mem_filter.mp hu2).2
      (by obtain ⟨d, hd, hds⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hs2_mem).2).2; exact ⟨d, hd, s2, hs2_mem, hds⟩)
    have hG2_col := monoContract_bipartite G col hcol S2 T2 (!col x)
      (fun w hw => hQ1_col w (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1)
    have hG2_edges := monoContract_edges_le G S2 T2 hdisj_S2T2
    let eps : ℕ := if s + 2 ≤ Q1.card then 0 else 1
    have hG2_deg : ∀ v : Option {w : Fin n // w ∈ T2}, v ≠ none → v ≠ some u2' →
        (k - s + eps) + 1 ≤ (Finset.univ.filter fun w => G2.Adj v w).card := by
      intro v hvn hvu; cases v with
      | none => exact (hvn rfl).elim
      | some v0 =>
        have hvD : v0.1 ∈ D := (Finset.mem_insert.mp v0.2).resolve_left (fun h => hvu (congrArg some (Subtype.ext h)))
        have hdv := hdeg v0.1 (hD_not_xy v0.1 hvD).1 (hD_not_xy v0.1 hvD).2
        have hge := monoContract_deg_ge hdisj_S2T2 v0 ∅ (s + 1 - eps) (s - eps)
          (fun w hadj => by
            rcases hDnbr v0.1 hvD w hadj with hD | h1 | h2
            · exact Or.inl (Finset.mem_insert_of_mem hD)
            · by_cases hwu : w = u2
              · exact Or.inl (hwu ▸ Finset.mem_insert_self _ _)
              · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨h1, v0.1, hvD, hadj⟩⟩))
            · exact (hnoQ2 v0.1 hvD w h2 hadj).elim)
          (fun A hA => by
            dsimp only [eps]; split_ifs with hge
            · have hsub : A ⊆ Q1.filter fun w => G.Adj v0.1 w := fun w hw =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp (hA w hw).1).2).1, (hA w hw).2⟩
              have hmax := (hQ_max v0.1 (Finset.disjoint_right.mp hD_notQ1 hvD)
                (Finset.disjoint_right.mp hD_notQ2 hvD) (hD_not_xy v0.1 hvD).2).1
              exact le_trans (Finset.card_le_card hsub) (by omega)
            · have hsub : A ⊆ Q1.erase u2 := fun w hw =>
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hA w hw).1).1,
                  (Finset.mem_filter.mp (Finset.mem_erase.mp (hA w hw).1).2).1⟩
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hu2Q1] at h1; omega)
          (by simp; dsimp only [eps]; split_ifs <;> omega)
        have heps : eps ≤ 1 := by dsimp only [eps]; split_ifs <;> omega
        dsimp only [G2] at hge ⊢; omega
    have hcardG2 : Fintype.card (Option {v : Fin n // v ∈ T2}) = D.card + 2 := by
      rw [Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hu2_notD]
    obtain ⟨ℓ2, hℓ2, hP2⟩ := bipGHLM_of_fintype hIH G2 (fun | none => !col x | some a => col a.1)
      (by rw [hcardG2]; omega)
      (by rw [hcardG2]; exact le_trans (Nat.add_le_add (show D.card + 2 ≤ n - 1 by omega) hG2_edges) (by omega))
      hG2_col none (some u2') (by simp)
      hG2_2c (k - s + eps) (by dsimp only [eps]; omega) hG2_deg
    refine concat_consecutive k (k - s + eps) (s + 1 - eps) (ℓ2 + 1) 1
      (by dsimp only [eps]; omega) (by dsimp only [eps]; split_ifs <;> omega)
      (by dsimp only [eps]; split_ifs <;> omega) (by omega) ?_
    intro i hi
    obtain ⟨P, hPp, hPl⟩ := hP2 i hi
    obtain ⟨p, hpS2, Qp, hQpp, hQpl, hQps⟩ := lift_monoContract_path hdisj_S2T2 P hPp
    have hpQ1 : p ∈ Q1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hpS2).2).1
    have hpu2 : p ≠ u2 := (Finset.mem_erase.mp hpS2).1
    have hy_notQ : y ∉ Qp.support := by
      intro hm; rcases hQps y hm with rfl | hT2
      · exact hyQ1 hpQ1
      · rcases Finset.mem_insert.mp hT2 with h | hD
        · exact hyQ1 (h ▸ hu2Q1)
        · exact hy_notD hD
    let Tail : G.Walk u2 y := SimpleGraph.Walk.cons ((hNyQ1 u2).mpr hu2Q1).symm SimpleGraph.Walk.nil
    have hu2y : u2 ≠ y := fun h => hyQ1 (h ▸ hu2Q1)
    have hTail_p : Tail.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hu2y])
    have hdisj_QT : ∀ w ∈ Qp.support, w ∈ Tail.support → w = u2 := by
      intro w hwQ hwT
      simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hwT
      rcases hwT with h | h
      · exact h
      · exact (hy_notQ (h ▸ hwQ)).elim
    refine ⟨p, Qp.append Tail, append_isPath_of_disj Qp Tail hQpp hTail_p hdisj_QT,
      by simp [Tail, SimpleGraph.Walk.length_append, hQpl, hPl]; omega, fun j hj => ?_⟩
    have hQ1e : j + 1 ≤ (Q1.erase u2).card := by
      rw [Finset.card_erase_of_mem hu2Q1]; dsimp only [eps] at hj; split_ifs at hj <;> omega
    have hQ2e : j + 1 ≤ Q2.card := by dsimp only [eps] at hj; split_ifs at hj <;> omega
    obtain ⟨R, hRp, hRl, hRs⟩ := complete_bip_paths_odd G (Q1.erase u2) Q2
      (Disjoint.mono_left (Finset.erase_subset _ _) hdisjQ)
      (fun a ha b hb => hQ_adj a (Finset.mem_erase.mp ha).2 b hb)
      x p hxQ2 (Finset.mem_erase.mpr ⟨hpu2, hpQ1⟩) (j + 1) (by omega) hQ1e hQ2e
    refine ⟨R, hRp, by omega, fun w hwR hwP => ?_⟩
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qp Tail ▸ hwP) with hQ | hT
    · rcases hQps w hQ with rfl | hT2
      · rfl
      · exfalso; rcases hRs w hwR with h1 | h2
        · rcases Finset.mem_insert.mp hT2 with rfl | hD
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact Finset.disjoint_left.mp hD_notQ1 (Finset.mem_erase.mp h1).2 hD
        · rcases Finset.mem_insert.mp hT2 with rfl | hD
          · exact Finset.disjoint_left.mp hdisjQ hu2Q1 h2
          · exact Finset.disjoint_left.mp hD_notQ2 h2 hD
    · exfalso
      have hwT : w ∈ Tail.support := List.mem_of_mem_tail hT
      simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hwT
      rcases hwT with h | h
      · rw [h] at hwR; rcases hRs u2 hwR with h1 | h2
        · exact (Finset.mem_erase.mp h1).1 rfl
        · exact Finset.disjoint_left.mp hdisjQ hu2Q1 h2
      · rw [h] at hwR; rcases hRs y hwR with h1 | h2
        · exact hyQ1 (Finset.mem_erase.mp h1).2
        · exact hyQ2 h2
  -- Now BOTH `NQ1` and `NQ2` are nonempty!
  have hNQ2_ne : ∃ d ∈ D, ∃ q ∈ Q2.erase x, G.Adj d q := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < NQ2.card)
    obtain ⟨d, hd, hadj⟩ := (Finset.mem_filter.mp hq).2
    exact ⟨d, hd, q, (Finset.mem_filter.mp hq).1, hadj⟩
  -- Claim D: Matching of size 2 between `D` and `Q1` (`G_3`).
  by_cases hM2 : ∃ d1 ∈ D, ∃ d2 ∈ D, ∃ q1 ∈ Q1, ∃ q2 ∈ Q1, d1 ≠ d2 ∧ q1 ≠ q2 ∧ G.Adj d1 q1 ∧ G.Adj d2 q2
  · -- Claim E: Every 2-connected end-block `(B_int, b)` of `D` has `N_G(B_int) ∩ Q1 ≠ ∅` (`G_4`).
    by_cases hEB : ∀ (B_int : Finset (Fin n)) (b : Fin n), B_int ⊆ D → b ∈ D → b ∉ B_int → B_int.Nonempty →
        (∀ u ∈ B_int, ∀ w ∈ D, G.Adj u w → w ∈ B_int ∨ w = b) →
        ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).Connected ∧
          ∀ z : {v : Fin n // v ∈ insert b B_int},
            ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ z}).Connected) →
        ∃ u ∈ B_int, ∃ q ∈ Q1, G.Adj u q
    · exact Or.inr ⟨hNQ1_ne, hNQ2_ne, hM2, hEB⟩
    · left
      push_neg at hEB
      obtain ⟨B_int, b, hBsub, hbD, hbnotB, hBne, hBsep, hB2c, hBnoQ1⟩ := hEB
      let S4 := (Q2.erase x).filter fun q => ∃ u ∈ B_int, G.Adj u q
      have hS4_pos : 0 < S4.card := by
        obtain ⟨u0, hu0B⟩ := hBne
        have hu0b : u0 ≠ b := fun h => hbnotB (h ▸ hu0B)
        have hxb : x ≠ b := fun h => hx_notD (h ▸ hbD)
        obtain ⟨a1, ha1B, w1, hw1notB, _, hw1b, ha1w1, _, _⟩ :=
          first_exit_from_D hG2c.2 u0 x hu0B hu0b (fun h => hx_notD (hBsub h)) hxb
        rcases hDnbr a1 (hBsub ha1B) w1 ha1w1 with hw1D | hw1Q1 | hw1Q2
        · rcases hBsep a1 ha1B w1 hw1D ha1w1 with h | h
          · exact (hw1notB h).elim
          · exact (hw1b h).elim
        · exact (hBnoQ1 a1 ha1B w1 hw1Q1 ha1w1).elim
        · exact Finset.card_pos.mpr ⟨w1, Finset.mem_filter.mpr ⟨hw1Q2, a1, ha1B, ha1w1⟩⟩
      obtain ⟨s4, hs4⟩ := Finset.card_pos.mp hS4_pos
      obtain ⟨u4, hu4B, hu4s4⟩ := (Finset.mem_filter.mp hs4).2
      let T4 := insert b B_int
      have hT4_sub : T4 ⊆ D := Finset.insert_subset hbD hBsub
      have hdisj_S4T4 : Disjoint S4 T4 := Disjoint.mono (fun w hw => (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2) hT4_sub hD_notQ2
      let G4 := monoContract G S4 T4
      let b' : {v : Fin n // v ∈ T4} := ⟨b, Finset.mem_insert_self _ _⟩
      let G4e := G4 ⊔ SimpleGraph.fromEdgeSet {s((none : Option {v : Fin n // v ∈ T4}), some b')}
      have hG4_2c : G4e.Connected ∧ ∀ z : Option {v : Fin n // v ∈ T4}, (G4e.induce {w | w ≠ z}).Connected := by
        let homT : G.induce (T4 : Set (Fin n)) →g G4 := ⟨some, fun h => h⟩
        have hconn : G4e.Connected := by
          haveI : Nonempty (Option {v : Fin n // v ∈ T4}) := ⟨none⟩
          have hto : ∀ z : Option {v : Fin n // v ∈ T4}, G4e.Reachable z (some b') := by
            intro z; cases z with
            | none => exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
            | some w =>
              obtain ⟨W⟩ := hB2c.1.preconnected w b'
              exact (W.map (homT.comp SimpleGraph.Hom.id |>.comp SimpleGraph.Hom.id)).map (SimpleGraph.Hom.ofLE le_sup_left) |>.reachable
          exact SimpleGraph.Connected.mk fun u v => (hto u).trans (hto v).symm
        refine ⟨hconn, fun z => ?_⟩
        cases z with
        | none =>
          haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T4} | w ≠ none}) := ⟨⟨some b', by simp⟩⟩
          let homN : G.induce (T4 : Set (Fin n)) →g G4e.induce {w | w ≠ none} :=
            ⟨fun a => ⟨some a, by simp⟩, fun h => Or.inl h⟩
          refine SimpleGraph.Connected.mk fun u v => ?_
          cases hu : u.1 with
          | none => exact (u.2 hu).elim
          | some u0 =>
            cases hv : v.1 with
            | none => exact (v.2 hv).elim
            | some v0 =>
              obtain ⟨W⟩ := hB2c.1.preconnected u0 v0
              have hu_eq : u = homN u0 := Subtype.ext hu
              have hv_eq : v = homN v0 := Subtype.ext hv
              rw [hu_eq, hv_eq]; exact (W.map homN).reachable
        | some z0 =>
          haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T4} | w ≠ some z0}) := ⟨⟨none, by simp⟩⟩
          let homZ : (G.induce (T4 : Set (Fin n))).induce {w | w ≠ z0} →g G4e.induce {w | w ≠ some z0} :=
            ⟨fun a => ⟨some a.1, fun h => a.2 (Option.some.inj h)⟩, fun h => Or.inl h⟩
          have hto : ∀ u : {w : Option {v : Fin n // v ∈ T4} // w ≠ some z0},
              (G4e.induce {w | w ≠ some z0}).Reachable u ⟨none, by simp⟩ := by
            intro u; cases hu : u.1 with
            | none => have : u = ⟨none, by simp⟩ := Subtype.ext hu; rw [this]
            | some w =>
              have hwz : w ≠ z0 := fun h => u.2 (hu.trans (congrArg some h))
              have hu_eq : u = homZ ⟨w, hwz⟩ := Subtype.ext hu
              rw [hu_eq]
              by_cases hzb : z0 = b'
              · have hu4z : (⟨u4, Finset.mem_insert_of_mem hu4B⟩ : {v : Fin n // v ∈ T4}) ≠ z0 := by
                  intro h; exact hbnotB (by have hv : u4 = b := congrArg Subtype.val (h.trans hzb); rwa [← hv])
                obtain ⟨W⟩ := (hB2c.2 z0).preconnected ⟨w, hwz⟩ ⟨⟨u4, Finset.mem_insert_of_mem hu4B⟩, hu4z⟩
                exact (W.map homZ).reachable.trans
                  (SimpleGraph.Adj.reachable (show (G4e.induce {v | v ≠ some z0}).Adj
                    (homZ ⟨⟨u4, Finset.mem_insert_of_mem hu4B⟩, hu4z⟩) ⟨none, by simp⟩ from Or.inl ⟨s4, hs4, hu4s4⟩))
              · obtain ⟨W⟩ := (hB2c.2 z0).preconnected ⟨w, hwz⟩ ⟨b', fun h => hzb h.symm⟩
                exact (W.map homZ).reachable.trans
                  (SimpleGraph.Adj.reachable (show (G4e.induce {v | v ≠ some z0}).Adj
                    (homZ ⟨b', fun h => hzb h.symm⟩) ⟨none, by simp⟩ from Or.inr (by
                      dsimp only [homZ]
                      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
                      exact ⟨Or.inr ⟨rfl, rfl⟩, by simp⟩)))
          exact SimpleGraph.Connected.mk fun u v => (hto u).trans (hto v).symm
      have hG4_col := monoContract_bipartite G col hcol S4 T4 (col x)
        (fun w hw => hQ2_col w (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2)
      have hG4_edges := monoContract_edges_le G S4 T4 hdisj_S4T4
      have hG4_deg : ∀ v : Option {w : Fin n // w ∈ T4}, v ≠ none → v ≠ some b' →
          (k - s + 1) + 1 ≤ (Finset.univ.filter fun w => G4.Adj v w).card := by
        intro v hvn hvb; cases v with
        | none => exact (hvn rfl).elim
        | some v0 =>
          have hvB : v0.1 ∈ B_int := (Finset.mem_insert.mp v0.2).resolve_left (fun h => hvb (congrArg some (Subtype.ext h)))
          have hvD : v0.1 ∈ D := hBsub hvB
          have hdv := hdeg v0.1 (hD_not_xy v0.1 hvD).1 (hD_not_xy v0.1 hvD).2
          have hge := monoContract_deg_ge hdisj_S4T4 v0 ∅ s (s - 1)
            (fun w hadj => by
              rcases hDnbr v0.1 hvD w hadj with hD | h1 | h2
              · rcases hBsep v0.1 hvB w hD hadj with hB | hbeq
                · exact Or.inl (Finset.mem_insert_of_mem hB)
                · exact Or.inl (hbeq ▸ Finset.mem_insert_self _ _)
              · exact (hBnoQ1 v0.1 hvB w h1 hadj).elim
              · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨h2, v0.1, hvB, hadj⟩)))
            (fun A hA => by
              have hsub : A ⊆ Q2.filter fun w => G.Adj v0.1 w := fun w hw =>
                Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp (hA w hw).1).1).2, (hA w hw).2⟩
              exact le_trans (Finset.card_le_card hsub)
                (hQ_max v0.1 (Finset.disjoint_right.mp hD_notQ1 hvD)
                  (Finset.disjoint_right.mp hD_notQ2 hvD) (hD_not_xy v0.1 hvD).2).2)
            (by simp)
          dsimp only [G4] at hge ⊢; omega
      have hBint_ge2 : 2 ≤ B_int.card := by
        obtain ⟨u0, hu0B⟩ := hBne
        have h2 := hD_degD u0 (hBsub hu0B)
        have hsub : (D.filter fun w => G.Adj u0 w) ⊆ insert b (B_int.erase u0) := by
          intro w hw; rcases hBsep u0 hu0B w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2 with hB | hbeq
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm, hB⟩)
          · exact hbeq ▸ Finset.mem_insert_self _ _
        have hle := Finset.card_le_card hsub
        have hnot : b ∉ B_int.erase u0 := fun h => hbnotB (Finset.mem_erase.mp h).2
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hu0B] at hle; omega
      have hcardG4 : Fintype.card (Option {v : Fin n // v ∈ T4}) = B_int.card + 2 := by
        rw [Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hbnotB]
      have hBint_le_D : B_int.card ≤ D.card := Finset.card_le_card hBsub
      obtain ⟨ℓ4, hℓ4, hP4⟩ := bipGHLM_of_fintype hIH G4 (fun | none => col x | some a => col a.1)
        (by rw [hcardG4]; omega)
        (by rw [hcardG4]; exact le_trans (Nat.add_le_add (show B_int.card + 2 ≤ n - 1 by omega) hG4_edges) (by omega))
        hG4_col none (some b') (by simp)
        hG4_2c (k - s + 1) (by omega) hG4_deg
      -- Find a simple path `Rba` from `b` to some `a ∈ Q1` inside `(D \ B_int) ∪ {a}`!
      obtain ⟨d1, hd1D, a1, ha1Q1, hd1a1⟩ := hNQ1_ne
      have hd1_notB : d1 ∉ B_int := fun h => hBnoQ1 d1 h a1 ha1Q1 hd1a1
      have hRba_ex : ∃ Rba : G.Walk b a1, Rba.IsPath ∧ ∀ v ∈ Rba.support, v = a1 ∨ (v ∈ D ∧ v ∉ B_int) := by
        obtain ⟨W⟩ := hDconn.preconnected ⟨d1, hd1D⟩ ⟨b, hbD⟩
        have hwalk : ∀ {p q : {v : Fin n // v ∈ D}} (P : (G.induce (D : Set (Fin n))).Walk p q),
            q = ⟨b, hbD⟩ → p.1 ∉ B_int →
            ∃ Q0 : G.Walk p.1 b, ∀ v ∈ Q0.support, v ∈ D ∧ v ∉ B_int := by
          intro p q P
          induction P with
          | nil =>
            intro hq hp; subst hq
            exact ⟨SimpleGraph.Walk.nil, fun v hv => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv; exact ⟨hv ▸ hbD, hv ▸ hbnotB⟩⟩
          | @cons p1 p2 _ h12 _ ih =>
            intro hq hp1
            by_cases hp2B : p2.1 ∈ B_int
            · have hp1b : p1.1 = b := (hBsep p2.1 hp2B p1.1 p1.2 h12.symm).resolve_left hp1
              subst hp1b
              exact ⟨SimpleGraph.Walk.nil, fun v hv => by
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv; exact ⟨hv ▸ hbD, hv ▸ hbnotB⟩⟩
            · obtain ⟨Q0, hQ0⟩ := ih hq hp2B
              have h12G : G.Adj p1.1 p2.1 := h12
              exact ⟨SimpleGraph.Walk.cons h12G Q0, fun v hv => by
                rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
                rcases hv with rfl | hr
                · exact ⟨p1.2, hp1⟩
                · exact hQ0 v hr⟩
        obtain ⟨Q0, hQ0⟩ := hwalk W rfl hd1_notB
        let Qp := Q0.reverse.toPath
        have hQp_supp : ∀ v ∈ Qp.1.support, v ∈ D ∧ v ∉ B_int := fun v hv => by
          have h1 := SimpleGraph.Walk.support_toPath_subset Q0.reverse hv
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          exact hQ0 v h1
        have ha1_notQ : a1 ∉ Qp.1.support := fun h => Finset.disjoint_left.mp hD_notQ1 ha1Q1 (hQp_supp a1 h).1
        let Qend := SimpleGraph.Walk.cons hd1a1 SimpleGraph.Walk.nil
        have hd1a1_ne : d1 ≠ a1 := fun h => Finset.disjoint_left.mp hD_notQ1 ha1Q1 (h ▸ hd1D)
        have hQend_p : Qend.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hd1a1_ne])
        have hdisj_Qe : ∀ w ∈ Qp.1.support, w ∈ Qend.support → w = d1 := by
          intro w hw1 hw2
          simp only [Qend, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hw2
          rcases hw2 with hw | hw
          · exact hw
          · exact (ha1_notQ (hw ▸ hw1)).elim
        refine ⟨Qp.1.append Qend, append_isPath_of_disj Qp.1 Qend Qp.2 hQend_p hdisj_Qe, fun v hv => ?_⟩
        rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qp.1 Qend ▸ hv) with h1 | h2
        · exact Or.inr (hQp_supp v h1)
        · have hv2 : v ∈ Qend.support := List.mem_of_mem_tail h2
          simp only [Qend, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with hv' | hv'
          · exact Or.inr (hv' ▸ ⟨hd1D, hd1_notB⟩)
          · exact Or.inl hv'
      obtain ⟨Rba, hRba_p, hRba_s⟩ := hRba_ex
      let Ray : G.Walk a1 y := SimpleGraph.Walk.cons ((hNyQ1 a1).mpr ha1Q1).symm SimpleGraph.Walk.nil
      have ha1y : a1 ≠ y := fun h => hyQ1 (h ▸ ha1Q1)
      have hRay_p : Ray.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [ha1y])
      have hdisj_Rby : ∀ w ∈ Rba.support, w ∈ Ray.support → w = a1 := by
        intro w hw1 hw2
        simp only [Ray, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hw2
        rcases hw2 with hw | hw
        · exact hw
        · exfalso; rw [hw] at hw1; rcases hRba_s y hw1 with h | ⟨hD, _⟩
          · exact hyQ1 (h ▸ ha1Q1)
          · exact hy_notD hD
      let Rby := Rba.append Ray
      have hRby_p : Rby.IsPath := append_isPath_of_disj Rba Ray hRba_p hRay_p hdisj_Rby
      have hRby_s : ∀ v ∈ Rby.support, v = y ∨ v = a1 ∨ (v ∈ D ∧ v ∉ B_int) := by
        intro v hv
        rcases List.mem_append.mp (SimpleGraph.Walk.support_append Rba Ray ▸ hv) with h1 | h2
        · rcases hRba_s v h1 with rfl | hD
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hD)
        · have hv2 : v ∈ Ray.support := List.mem_of_mem_tail h2
          simp only [Ray, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with hv' | hv'
          · exact Or.inr (Or.inl hv')
          · exact Or.inl hv'
      refine concat_consecutive k (k - s + 1) s (ℓ4 + Rby.length) 2 (by omega) (by omega) (by omega) (by omega) ?_
      intro i hi
      obtain ⟨P, hPp, hPl⟩ := hP4 i hi
      obtain ⟨p, hpS4, Qp, hQpp, hQpl, hQps⟩ := lift_monoContract_path hdisj_S4T4 P hPp
      have hpQ2e : p ∈ Q2.erase x := (Finset.mem_filter.mp hpS4).1
      have hpQ2 : p ∈ Q2 := (Finset.mem_erase.mp hpQ2e).2
      have hpx : x ≠ p := (Finset.mem_erase.mp hpQ2e).1.symm
      have hdisj_QR : ∀ w ∈ Qp.support, w ∈ Rby.support → w = b := by
        intro w hwQ hwR
        rcases hQps w hwQ with rfl | hT4
        · exfalso; rcases hRby_s w hwR with h | h | ⟨hD, _⟩
          · exact hyQ2 (h ▸ hpQ2)
          · exact Finset.disjoint_left.mp hdisjQ ha1Q1 (h ▸ hpQ2)
          · exact Finset.disjoint_left.mp hD_notQ2 hpQ2 hD
        · rcases Finset.mem_insert.mp hT4 with h | hwB
          · exact h
          · exfalso; rcases hRby_s w hwR with h | h | ⟨_, hnB⟩
            · exact hy_notD (h ▸ hBsub hwB)
            · exact Finset.disjoint_left.mp hD_notQ1 ha1Q1 (h ▸ hBsub hwB)
            · exact hnB hwB
      refine ⟨p, Qp.append Rby, append_isPath_of_disj Qp Rby hQpp hRby_p hdisj_QR,
        by rw [SimpleGraph.Walk.length_append, hQpl, hPl]; omega, fun j hj => ?_⟩
      have hQ1e : j + 1 ≤ (Q1.erase a1).card := by rw [Finset.card_erase_of_mem ha1Q1]; omega
      have hQ2e : j + 1 ≤ Q2.card - 1 := by omega
      obtain ⟨R, hRp, hRl, hRs⟩ := complete_bip_paths_even G (Q1.erase a1) Q2
        (Disjoint.mono_left (Finset.erase_subset _ _) hdisjQ)
        (fun a ha b hb => hQ_adj a (Finset.mem_erase.mp ha).2 b hb)
        x p hxQ2 hpQ2 hpx (j + 1) (by omega) hQ1e hQ2e
      refine ⟨R, hRp, by omega, fun w hwR hwP => ?_⟩
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qp Rby ▸ hwP) with hQ | hR2
      · rcases hQps w hQ with rfl | hT4
        · rfl
        · exfalso; rcases hRs w hwR with h1 | h2
          · exact Finset.disjoint_left.mp hD_notQ1 (Finset.mem_erase.mp h1).2 (hT4_sub hT4)
          · exact Finset.disjoint_left.mp hD_notQ2 h2 (hT4_sub hT4)
      · exfalso
        have hwR2 : w ∈ Rby.support := List.mem_of_mem_tail hR2
        rcases hRby_s w hwR2 with h | h | ⟨hD, _⟩
        · rw [h] at hwR; rcases hRs y hwR with h1 | h2
          · exact hyQ1 (Finset.mem_erase.mp h1).2
          · exact hyQ2 h2
        · rw [h] at hwR; rcases hRs a1 hwR with h1 | h2
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact Finset.disjoint_left.mp hdisjQ ha1Q1 h2
        · rcases hRs w hwR with h1 | h2
          · exact Finset.disjoint_left.mp hD_notQ1 (Finset.mem_erase.mp h1).2 hD
          · exact Finset.disjoint_left.mp hD_notQ2 h2 hD
  · -- Claim D fails: no matching of size 2 between `D` and `Q1` (`G_3`)!
    left
    obtain ⟨d0, hd0D, q0, hq0Q1, hd0q0⟩ := hNQ1_ne
    have hstar : (∀ d ∈ D, ∀ q ∈ Q1, G.Adj d q → q = q0) ∨ (∀ d ∈ D, ∀ q ∈ Q1, G.Adj d q → d = d0) := by
      by_contra hboth; push_neg at hboth
      obtain ⟨⟨d1, hd1, q1, hq1, h1, hq1ne⟩, ⟨d2, hd2, q2, hq2, h2, hd2ne⟩⟩ := hboth
      by_cases hd10 : d1 = d0
      · by_cases hq20 : q2 = q0
        · exact hM2 ⟨d1, hd1, d2, hd2, q1, hq1, q0, hq0Q1, fun h => hd2ne (h.symm.trans hd10), hq1ne, h1, hq20 ▸ h2⟩
        · exact hM2 ⟨d0, hd0D, d2, hd2, q0, hq0Q1, q2, hq2, hd2ne.symm, fun h => hq20 h.symm, hd0q0, h2⟩
      · exact hM2 ⟨d1, hd1, d0, hd0D, q1, hq1, q0, hq0Q1, hd10, hq1ne, h1, hd0q0⟩
    rcases hstar with huniqQ | huniqD
    · -- Subcase D1: `N_G(D) ∩ Q1 = {q0}`: `T3 := insert q0 D`, `S3 := NQ2`.
      let S3 := NQ2
      let T3 := insert q0 D
      have hq0_notD : q0 ∉ D := Finset.disjoint_left.mp hD_notQ1 hq0Q1
      have hdisj_S3T3 : Disjoint S3 T3 := by
        rw [Finset.disjoint_left]; intro w hwS hwT
        have hwQ2 : w ∈ Q2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hwS).1).2
        rcases Finset.mem_insert.mp hwT with rfl | hwD
        · exact Finset.disjoint_left.mp hdisjQ hq0Q1 hwQ2
        · exact Finset.disjoint_left.mp hD_notQ2 hwQ2 hwD
      let G3 := monoContract G S3 T3
      let q0' : {v : Fin n // v ∈ T3} := ⟨q0, Finset.mem_insert_self _ _⟩
      obtain ⟨ds, hdsD, s0, hs0Q2, hds0⟩ := hNQ2_ne
      have hs0S3 : s0 ∈ S3 := Finset.mem_filter.mpr ⟨hs0Q2, ds, hdsD, hds0⟩
      have hG3_2c := contract_comp_2conn G hG2c.2 D S3 q0 x hDconn hq0_notD
        (Disjoint.mono_right (Finset.subset_insert _ _) hdisj_S3T3)
        (fun h => Finset.disjoint_left.mp hdisjQ hq0Q1 (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2)
        hx_notD (fun h => Finset.disjoint_left.mp hdisjQ hq0Q1 (h ▸ hxQ2))
        (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)
        (fun v hv w hadj => by
          rcases hDnbr v hv w hadj with hD | h1 | h2
          · exact Or.inl hD
          · exact Or.inr (Or.inl (huniqQ v hv w h1 hadj))
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨h2, v, hv, hadj⟩)))
        ⟨d0, hd0D, hd0q0⟩ ⟨ds, hdsD, s0, hs0S3, hds0⟩
      have hG3_col := monoContract_bipartite G col hcol S3 T3 (col x)
        (fun w hw => hQ2_col w (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2)
      have hG3_edges := monoContract_edges_le G S3 T3 hdisj_S3T3
      have hG3_deg : ∀ v : Option {w : Fin n // w ∈ T3}, v ≠ none → v ≠ some q0' →
          (k - s + 1) + 1 ≤ (Finset.univ.filter fun w => G3.Adj v w).card := by
        intro v hvn hvq; cases v with
        | none => exact (hvn rfl).elim
        | some v0 =>
          have hvD : v0.1 ∈ D := (Finset.mem_insert.mp v0.2).resolve_left (fun h => hvq (congrArg some (Subtype.ext h)))
          have hdv := hdeg v0.1 (hD_not_xy v0.1 hvD).1 (hD_not_xy v0.1 hvD).2
          have hge := monoContract_deg_ge hdisj_S3T3 v0 ∅ s (s - 1)
            (fun w hadj => by
              rcases hDnbr v0.1 hvD w hadj with hD | h1 | h2
              · exact Or.inl (Finset.mem_insert_of_mem hD)
              · exact Or.inl (huniqQ v0.1 hvD w h1 hadj ▸ Finset.mem_insert_self _ _)
              · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨h2, v0.1, hvD, hadj⟩)))
            (fun A hA => by
              have hsub : A ⊆ Q2.filter fun w => G.Adj v0.1 w := fun w hw =>
                Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp (hA w hw).1).1).2, (hA w hw).2⟩
              exact le_trans (Finset.card_le_card hsub)
                (hQ_max v0.1 (Finset.disjoint_right.mp hD_notQ1 hvD)
                  (Finset.disjoint_right.mp hD_notQ2 hvD) (hD_not_xy v0.1 hvD).2).2)
            (by simp)
          dsimp only [G3] at hge ⊢; omega
      have hcardG3 : Fintype.card (Option {v : Fin n // v ∈ T3}) = D.card + 2 := by
        rw [Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hq0_notD]
      obtain ⟨ℓ3, hℓ3, hP3⟩ := bipGHLM_of_fintype hIH G3 (fun | none => col x | some a => col a.1)
        (by rw [hcardG3]; omega)
        (by rw [hcardG3]; exact le_trans (Nat.add_le_add (show D.card + 2 ≤ n - 1 by omega) hG3_edges) (by omega))
        hG3_col none (some q0') (by simp)
        hG3_2c (k - s + 1) (by omega) hG3_deg
      refine concat_consecutive k (k - s + 1) s (ℓ3 + 1) 2 (by omega) (by omega) (by omega) (by omega) ?_
      intro i hi
      obtain ⟨P, hPp, hPl⟩ := hP3 i hi
      obtain ⟨p, hpS3, Qp, hQpp, hQpl, hQps⟩ := lift_monoContract_path hdisj_S3T3 P hPp
      have hpQ2e : p ∈ Q2.erase x := (Finset.mem_filter.mp hpS3).1
      have hpQ2 : p ∈ Q2 := (Finset.mem_erase.mp hpQ2e).2
      have hpx : x ≠ p := (Finset.mem_erase.mp hpQ2e).1.symm
      have hy_notQ : y ∉ Qp.support := by
        intro hm; rcases hQps y hm with rfl | hT3
        · exact hyQ2 hpQ2
        · rcases Finset.mem_insert.mp hT3 with h | hD
          · exact hyQ1 (h ▸ hq0Q1)
          · exact hy_notD hD
      let Tail : G.Walk q0 y := SimpleGraph.Walk.cons ((hNyQ1 q0).mpr hq0Q1).symm SimpleGraph.Walk.nil
      have hq0y : q0 ≠ y := fun h => hyQ1 (h ▸ hq0Q1)
      have hTail_p : Tail.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hq0y])
      have hdisj_QT : ∀ w ∈ Qp.support, w ∈ Tail.support → w = q0 := by
        intro w hwQ hwT
        simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hwT
        rcases hwT with h | h
        · exact h
        · exact (hy_notQ (h ▸ hwQ)).elim
      refine ⟨p, Qp.append Tail, append_isPath_of_disj Qp Tail hQpp hTail_p hdisj_QT,
        by simp [Tail, SimpleGraph.Walk.length_append, hQpl, hPl]; omega, fun j hj => ?_⟩
      have hQ1e : j + 1 ≤ (Q1.erase q0).card := by rw [Finset.card_erase_of_mem hq0Q1]; omega
      obtain ⟨R, hRp, hRl, hRs⟩ := complete_bip_paths_even G (Q1.erase q0) Q2
        (Disjoint.mono_left (Finset.erase_subset _ _) hdisjQ)
        (fun a ha b hb => hQ_adj a (Finset.mem_erase.mp ha).2 b hb)
        x p hxQ2 hpQ2 hpx (j + 1) (by omega) hQ1e (by omega)
      refine ⟨R, hRp, by omega, fun w hwR hwP => ?_⟩
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qp Tail ▸ hwP) with hQ | hT
      · rcases hQps w hQ with rfl | hT3
        · rfl
        · exfalso; rcases hRs w hwR with h1 | h2
          · rcases Finset.mem_insert.mp hT3 with rfl | hD
            · exact (Finset.mem_erase.mp h1).1 rfl
            · exact Finset.disjoint_left.mp hD_notQ1 (Finset.mem_erase.mp h1).2 hD
          · rcases Finset.mem_insert.mp hT3 with rfl | hD
            · exact Finset.disjoint_left.mp hdisjQ hq0Q1 h2
            · exact Finset.disjoint_left.mp hD_notQ2 h2 hD
      · exfalso
        have hwT : w ∈ Tail.support := List.mem_of_mem_tail hT
        simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hwT
        rcases hwT with h | h
        · rw [h] at hwR; rcases hRs q0 hwR with h1 | h2
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact Finset.disjoint_left.mp hdisjQ hq0Q1 h2
        · rw [h] at hwR; rcases hRs y hwR with h1 | h2
          · exact hyQ1 (Finset.mem_erase.mp h1).2
          · exact hyQ2 h2
    · -- Subcase D2: `N_G(Q1) ∩ D = {d0}`: `T3 := D`, `S3 := NQ2`, endpoints `none` and `some d0'`.
      let S3 := NQ2
      have hdisj_S3D : Disjoint S3 D := Disjoint.mono_left
        (fun w hw => (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2) hD_notQ2
      let G3 := monoContract G S3 D
      let d0' : {v : Fin n // v ∈ D} := ⟨d0, hd0D⟩
      let G3e := G3 ⊔ SimpleGraph.fromEdgeSet {s((none : Option {v : Fin n // v ∈ D}), some d0')}
      obtain ⟨ds, hdsD, s0, hs0Q2, hds0⟩ := hNQ2_ne
      have hs0S3 : s0 ∈ S3 := Finset.mem_filter.mpr ⟨hs0Q2, ds, hdsD, hds0⟩
      have hG3_2c : G3e.Connected ∧ ∀ z : Option {v : Fin n // v ∈ D}, (G3e.induce {w | w ≠ z}).Connected := by
        let homD : G.induce (D : Set (Fin n)) →g G3 := ⟨some, fun h => h⟩
        have hconn : G3e.Connected := by
          haveI : Nonempty (Option {v : Fin n // v ∈ D}) := ⟨none⟩
          have hto : ∀ z : Option {v : Fin n // v ∈ D}, G3e.Reachable z (some d0') := by
            intro z; cases z with
            | none => exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
            | some w =>
              obtain ⟨W⟩ := hDconn.preconnected w d0'
              exact (W.map (homD.comp SimpleGraph.Hom.id)).map (SimpleGraph.Hom.ofLE le_sup_left) |>.reachable
          exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
        refine ⟨hconn, fun z => ?_⟩
        cases z with
        | none =>
          haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ D} | w ≠ none}) := ⟨⟨some d0', by simp⟩⟩
          let homN : G.induce (D : Set (Fin n)) →g G3e.induce {w | w ≠ none} :=
            ⟨fun a => ⟨some a, by simp⟩, fun h => Or.inl h⟩
          refine SimpleGraph.Connected.mk fun a b => ?_
          cases ha : a.1 with
          | none => exact (a.2 ha).elim
          | some a0 =>
            cases hb : b.1 with
            | none => exact (b.2 hb).elim
            | some b0 =>
              obtain ⟨W⟩ := hDconn.preconnected a0 b0
              have ha_eq : a = homN a0 := Subtype.ext ha
              have hb_eq : b = homN b0 := Subtype.ext hb
              rw [ha_eq, hb_eq]; exact (W.map homN).reachable
        | some z0 =>
          haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ D} | w ≠ some z0}) := ⟨⟨none, by simp⟩⟩
          have hto : ∀ a : {w : Option {v : Fin n // v ∈ D} // w ≠ some z0},
              (G3e.induce {w | w ≠ some z0}).Reachable a ⟨none, by simp⟩ := by
            intro a; cases ha : a.1 with
            | none => have : a = ⟨none, by simp⟩ := Subtype.ext ha; rw [this]
            | some w =>
              by_cases hwd : w = d0'
              · have ha_eq : a = ⟨some d0', fun h => a.2 (ha.trans (congrArg some hwd |>.trans h))⟩ :=
                  Subtype.ext (ha.trans (congrArg some hwd))
                rw [ha_eq]
                exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
              · have hwz : w.1 ≠ z0.1 := fun h => a.2 (ha.trans (congrArg some (Subtype.ext h)))
                have hxz : x ≠ z0.1 := fun h => hx_notD (h ▸ z0.2)
                obtain ⟨a1, ha1D, b1, hb1notD, ha1z, _, ha1b1, W, hWD⟩ :=
                  first_exit_from_D hG2c.2 w.1 x w.2 hwz hx_notD hxz
                have hlift : ∀ {p q : {v : Fin n // v ≠ z0.1}} (P : (G.induce {v | v ≠ z0.1}).Walk p q)
                    (hp : p.1 ∈ D) (hq : q.1 ∈ D), (∀ v ∈ P.support, v.1 ∈ D) →
                    (G3e.induce {v | v ≠ some z0}).Reachable
                      ⟨some ⟨p.1, hp⟩, fun h => p.2 (congrArg Subtype.val (Option.some.inj h))⟩
                      ⟨some ⟨q.1, hq⟩, fun h => q.2 (congrArg Subtype.val (Option.some.inj h))⟩ := by
                  intro p q P
                  induction P with
                  | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
                  | @cons p1 p2 _ h12 rest ih =>
                    intro hp1 hq hall
                    have hp2D : p2.1 ∈ D := hall p2 (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
                    exact (SimpleGraph.Adj.reachable (show (G3e.induce {v | v ≠ some z0}).Adj
                      ⟨some ⟨p1.1, hp1⟩, fun h => p1.2 (congrArg Subtype.val (Option.some.inj h))⟩
                      ⟨some ⟨p2.1, hp2D⟩, fun h => p2.2 (congrArg Subtype.val (Option.some.inj h))⟩
                      from Or.inl h12)).trans (ih hp2D hq (fun v hv => hall v (List.mem_cons_of_mem _ hv)))
                have ha_eq : a = ⟨some w, fun h => hwz (congrArg Subtype.val (Option.some.inj h))⟩ := Subtype.ext ha
                rw [ha_eq]
                have hreach1 := hlift W w.2 ha1D hWD
                rcases (hDnbr a1 ha1D b1 ha1b1).resolve_left hb1notD with hb1Q1 | hb1Q2
                · have ha1d0 : a1 = d0 := huniqD a1 ha1D b1 hb1Q1 ha1b1
                  have h1eq : (⟨some ⟨a1, ha1D⟩, fun h => ha1z (congrArg Subtype.val (Option.some.inj h))⟩ :
                      {v : Option {v : Fin n // v ∈ D} // v ≠ some z0}) =
                      ⟨some d0', fun h => ha1z (ha1d0.trans (congrArg Subtype.val (Option.some.inj h)))⟩ :=
                    Subtype.ext (congrArg some (Subtype.ext ha1d0))
                  rw [h1eq] at hreach1
                  exact hreach1.trans (SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj])))
                · have hb1S3 : b1 ∈ S3 := Finset.mem_filter.mpr ⟨hb1Q2, a1, ha1D, ha1b1⟩
                  exact hreach1.trans (SimpleGraph.Adj.reachable (Or.inl ⟨b1, hb1S3, ha1b1⟩))
          exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
      have hG3_col := monoContract_bipartite G col hcol S3 D (col x)
        (fun w hw => hQ2_col w (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2)
      have hG3_edges := monoContract_edges_le G S3 D hdisj_S3D
      have hG3_deg : ∀ v : Option {w : Fin n // w ∈ D}, v ≠ none → v ≠ some d0' →
          (k - s + 1) + 1 ≤ (Finset.univ.filter fun w => G3.Adj v w).card := by
        intro v hvn hvd; cases v with
        | none => exact (hvn rfl).elim
        | some v0 =>
          have hvd0 : v0.1 ≠ d0 := fun h => hvd (congrArg some (Subtype.ext h))
          have hdv := hdeg v0.1 (hD_not_xy v0.1 v0.2).1 (hD_not_xy v0.1 v0.2).2
          have hge := monoContract_deg_ge hdisj_S3D v0 ∅ s (s - 1)
            (fun w hadj => by
              rcases hDnbr v0.1 v0.2 w hadj with hD | h1 | h2
              · exact Or.inl hD
              · exact (hvd0 (huniqD v0.1 v0.2 w h1 hadj)).elim
              · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨h2, v0.1, v0.2, hadj⟩)))
            (fun A hA => by
              have hsub : A ⊆ Q2.filter fun w => G.Adj v0.1 w := fun w hw =>
                Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp (hA w hw).1).1).2, (hA w hw).2⟩
              exact le_trans (Finset.card_le_card hsub)
                (hQ_max v0.1 (Finset.disjoint_right.mp hD_notQ1 v0.2)
                  (Finset.disjoint_right.mp hD_notQ2 v0.2) (hD_not_xy v0.1 v0.2).2).2)
            (by simp)
          dsimp only [G3] at hge ⊢; omega
      have hcardG3 : Fintype.card (Option {v : Fin n // v ∈ D}) = D.card + 1 := by
        rw [Fintype.card_option, Fintype.card_coe]
      obtain ⟨ℓ3, hℓ3, hP3⟩ := bipGHLM_of_fintype hIH G3 (fun | none => col x | some a => col a.1)
        (by rw [hcardG3]; omega)
        (by rw [hcardG3]; exact le_trans (Nat.add_le_add (show D.card + 1 ≤ n - 1 by omega) hG3_edges) (by omega))
        hG3_col none (some d0') (by simp)
        hG3_2c (k - s + 1) (by omega) hG3_deg
      refine concat_consecutive k (k - s + 1) s (ℓ3 + 2) 2 (by omega) (by omega) (by omega) (by omega) ?_
      intro i hi
      obtain ⟨P, hPp, hPl⟩ := hP3 i hi
      obtain ⟨p, hpS3, Qp, hQpp, hQpl, hQps⟩ := lift_monoContract_path hdisj_S3D P hPp
      have hpQ2e : p ∈ Q2.erase x := (Finset.mem_filter.mp hpS3).1
      have hpQ2 : p ∈ Q2 := (Finset.mem_erase.mp hpQ2e).2
      have hpx : x ≠ p := (Finset.mem_erase.mp hpQ2e).1.symm
      have hq0_notQ : q0 ∉ Qp.support := by
        intro hm; rcases hQps q0 hm with rfl | hD
        · exact Finset.disjoint_left.mp hdisjQ hq0Q1 hpQ2
        · exact Finset.disjoint_left.mp hD_notQ1 hq0Q1 hD
      have hy_notQ : y ∉ Qp.support := by
        intro hm; rcases hQps y hm with rfl | hD
        · exact hyQ2 hpQ2
        · exact hy_notD hD
      let Tail : G.Walk d0 y := SimpleGraph.Walk.cons hd0q0
        (SimpleGraph.Walk.cons ((hNyQ1 q0).mpr hq0Q1).symm SimpleGraph.Walk.nil)
      have hTail_p : Tail.IsPath := by
        have hq0y : q0 ≠ y := fun h => hyQ1 (h ▸ hq0Q1)
        have hd0q : d0 ≠ q0 := fun h => Finset.disjoint_left.mp hD_notQ1 hq0Q1 (h ▸ hd0D)
        have hd0y : d0 ≠ y := (hD_not_xy d0 hd0D).2
        exact SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hq0y]))
          (by simp [hd0q, hd0y])
      have hdisj_QT : ∀ w ∈ Qp.support, w ∈ Tail.support → w = d0 := by
        intro w hwQ hwT
        simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hwT
        rcases hwT with h | h | h
        · exact h
        · exact (hq0_notQ (h ▸ hwQ)).elim
        · exact (hy_notQ (h ▸ hwQ)).elim
      refine ⟨p, Qp.append Tail, append_isPath_of_disj Qp Tail hQpp hTail_p hdisj_QT,
        by simp [Tail, SimpleGraph.Walk.length_append, hQpl, hPl]; omega, fun j hj => ?_⟩
      have hQ1e : j + 1 ≤ (Q1.erase q0).card := by rw [Finset.card_erase_of_mem hq0Q1]; omega
      obtain ⟨R, hRp, hRl, hRs⟩ := complete_bip_paths_even G (Q1.erase q0) Q2
        (Disjoint.mono_left (Finset.erase_subset _ _) hdisjQ)
        (fun a ha b hb => hQ_adj a (Finset.mem_erase.mp ha).2 b hb)
        x p hxQ2 hpQ2 hpx (j + 1) (by omega) hQ1e (by omega)
      refine ⟨R, hRp, by omega, fun w hwR hwP => ?_⟩
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qp Tail ▸ hwP) with hQ | hT
      · rcases hQps w hQ with rfl | hD
        · rfl
        · exfalso; rcases hRs w hwR with h1 | h2
          · exact Finset.disjoint_left.mp hD_notQ1 (Finset.mem_erase.mp h1).2 hD
          · exact Finset.disjoint_left.mp hD_notQ2 h2 hD
      · exfalso
        have hwT : w ∈ Tail.support := List.mem_of_mem_tail hT
        simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hwT
        rcases hwT with h | h | h
        · rw [h] at hwR; rcases hRs d0 hwR with h1 | h2
          · exact Finset.disjoint_left.mp hD_notQ1 (Finset.mem_erase.mp h1).2 hd0D
          · exact Finset.disjoint_left.mp hD_notQ2 h2 hd0D
        · rw [h] at hwR; rcases hRs q0 hwR with h1 | h2
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact Finset.disjoint_left.mp hdisjQ hq0Q1 h2
        · rw [h] at hwR; rcases hRs y hwR with h1 | h2
          · exact hyQ1 (Finset.mem_erase.mp h1).2
          · exact hyQ2 h2

/- ### Part 3: Main Closure (`|Q1| = s + 1` via `G_5`, `s = 1`, and `s >= 2` via `G_6`) -/

/-- Helper: given a component `D` with minimum degree `>= 2`, a matching of size 2 to `Q1`, and
every 2-connected end-block touching `Q1`, for ANY `z ∈ D`, every vertex `a ∈ D \ {z}` can reach
a vertex `d ∈ D \ {z}` with a neighbor in `Q1` inside `G[D \ {z}]`. -/
private lemma comp_minus_z_reaches_Q1 {n : ℕ} (G : SimpleGraph (Fin n)) (D Q1 : Finset (Fin n))
    (hDconn : (G.induce (D : Set (Fin n))).Connected)
    (hD_deg2 : ∀ v ∈ D, 2 ≤ (D.filter fun w => G.Adj v w).card)
    (hM2 : ∃ d1 ∈ D, ∃ d2 ∈ D, ∃ q1 ∈ Q1, ∃ q2 ∈ Q1, d1 ≠ d2 ∧ q1 ≠ q2 ∧ G.Adj d1 q1 ∧ G.Adj d2 q2)
    (hEB : ∀ (B_int : Finset (Fin n)) (b : Fin n), B_int ⊆ D → b ∈ D → b ∉ B_int → B_int.Nonempty →
      (∀ u ∈ B_int, ∀ w ∈ D, G.Adj u w → w ∈ B_int ∨ w = b) →
      ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).Connected ∧
        ∀ z : {v : Fin n // v ∈ insert b B_int},
          ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ z}).Connected) →
      ∃ u ∈ B_int, ∃ q ∈ Q1, G.Adj u q)
    (z a : Fin n) (hzD : z ∈ D) (haD : a ∈ D) (haz : a ≠ z) :
    ∃ d : Fin n, ∃ hdD : d ∈ D, ∃ hdz : d ≠ z, ∃ q ∈ Q1, G.Adj d q ∧
      ((G.induce (D : Set (Fin n))).induce {w | w ≠ ⟨z, hzD⟩}).Reachable
        ⟨⟨a, haD⟩, fun h => haz (congrArg Subtype.val h)⟩
        ⟨⟨d, hdD⟩, fun h => hdz (congrArg Subtype.val h)⟩ := by
  let Dz := (G.induce (D : Set (Fin n))).induce {w | w ≠ ⟨z, hzD⟩}
  let K : Finset (Fin n) := D.filter fun w =>
    ∃ hwD : w ∈ D, ∃ hwz : (⟨w, hwD⟩ : {v : Fin n // v ∈ D}) ≠ ⟨z, hzD⟩,
      Dz.Reachable ⟨⟨a, haD⟩, fun h => haz (congrArg Subtype.val h)⟩ ⟨⟨w, hwD⟩, hwz⟩
  have haK : a ∈ K := Finset.mem_filter.mpr ⟨haD, haD, fun h => haz (congrArg Subtype.val h), SimpleGraph.Reachable.refl _⟩
  have hz_notK : z ∉ K := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
  have hKsub : K ⊆ D := Finset.filter_subset _ _
  by_cases hK_all : K = D.erase z
  · obtain ⟨d1, hd1D, d2, hd2D, q1, hq1Q1, q2, hq2Q1, hd12, _, h1, h2⟩ := hM2
    by_cases hd1z : d1 = z
    · have hd2z : d2 ≠ z := fun h => hd12 (hd1z.trans h.symm)
      have hd2K : d2 ∈ K := by rw [hK_all]; exact Finset.mem_erase.mpr ⟨hd2z, hd2D⟩
      obtain ⟨_, _, hreach⟩ := (Finset.mem_filter.mp hd2K).2
      exact ⟨d2, hd2D, hd2z, q2, hq2Q1, h2, hreach⟩
    · have hd1K : d1 ∈ K := by rw [hK_all]; exact Finset.mem_erase.mpr ⟨hd1z, hd1D⟩
      obtain ⟨_, _, hreach⟩ := (Finset.mem_filter.mp hd1K).2
      exact ⟨d1, hd1D, hd1z, q1, hq1Q1, h1, hreach⟩
  · -- `z` is a cut-vertex of `D` and `K` is a proper component of `D - z`!
    have hKsep : ∀ u ∈ K, ∀ w ∈ D, G.Adj u w → w ∈ K ∨ w = z := by
      intro u hu w hwD hadj
      by_cases hwz : w = z
      · exact Or.inr hwz
      · left
        obtain ⟨_, huD, huz, hru⟩ := Finset.mem_filter.mp hu
        have hwz' : (⟨w, hwD⟩ : {v : Fin n // v ∈ D}) ≠ ⟨z, hzD⟩ := fun h => hwz (congrArg Subtype.val h)
        exact Finset.mem_filter.mpr ⟨hwD, hwD, hwz',
          hru.trans (SimpleGraph.Adj.reachable (show Dz.Adj ⟨⟨u, huD⟩, huz⟩ ⟨⟨w, hwD⟩, hwz'⟩ from hadj))⟩
    have hKconn : (G.induce (K : Set (Fin n))).Connected := by
      haveI : Nonempty {v : Fin n // v ∈ K} := ⟨⟨a, haK⟩⟩
      have hto : ∀ u : {v : Fin n // v ∈ K}, (G.induce (K : Set (Fin n))).Reachable ⟨a, haK⟩ u := by
        intro u; obtain ⟨_, huD, huz, hru⟩ := Finset.mem_filter.mp u.2
        obtain ⟨W⟩ := hru
        have hlift : ∀ {p q : {w : {v : Fin n // v ∈ D} // w ≠ ⟨z, hzD⟩}} (P : Dz.Walk p q)
            (hp : p.1.1 ∈ K) (hq : q.1.1 ∈ K),
            (G.induce (K : Set (Fin n))).Reachable ⟨p.1.1, hp⟩ ⟨q.1.1, hq⟩ := by
          intro p q P
          induction P with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | @cons p1 p2 _ h12 _ ih =>
            intro hp1 hq
            have hp2K : p2.1.1 ∈ K := (hKsep p1.1.1 hp1 p2.1.1 p2.1.2 h12).resolve_right
              (fun h => p2.2 (Subtype.ext h))
            exact (SimpleGraph.Adj.reachable (show (G.induce (K : Set (Fin n))).Adj
              ⟨p1.1.1, hp1⟩ ⟨p2.1.1, hp2K⟩ from h12)).trans (ih hp2K hq)
        exact hlift W haK u.2
      exact SimpleGraph.Connected.mk fun u v => (hto u).symm.trans (hto v)
    have hKadjz : ∃ u ∈ K, G.Adj u z := by
      obtain ⟨W⟩ := hDconn.preconnected ⟨a, haD⟩ ⟨z, hzD⟩
      have hfind : ∀ {p q : {v : Fin n // v ∈ D}} (P : (G.induce (D : Set (Fin n))).Walk p q),
          q = ⟨z, hzD⟩ → p.1 ∈ K → ∃ u ∈ K, G.Adj u z := by
        intro p q P
        induction P with
        | nil => intro hq hp; subst hq; exact (hz_notK hp).elim
        | @cons p1 p2 _ h12 _ ih =>
          intro hq hp1
          rcases hKsep p1.1 hp1 p2.1 p2.2 h12 with hp2K | hp2z
          · exact ih hq hp2K
          · exact ⟨p1.1, hp1, hp2z ▸ h12⟩
      exact hfind W rfl haK
    obtain ⟨B_int, b, hBsubK, hbmem, hbnotB, hBne, _, hBsep, hBcase⟩ :=
      exists_endblock_in_comp G D z hzD K hKsub hz_notK ⟨a, haK⟩ hKconn hKsep hKadjz
    have hB2c : (G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).Connected ∧
        ∀ w : {v : Fin n // v ∈ insert b B_int},
          ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {u | u ≠ w}).Connected := by
      rcases hBcase with hcard1 | h2c
      · exfalso
        obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp hcard1
        have hu0B : u0 ∈ B_int := hu0 ▸ Finset.mem_singleton_self u0
        have h2 := hD_deg2 u0 (hKsub (hBsubK hu0B))
        have hsub : (D.filter fun w => G.Adj u0 w) ⊆ {b} := by
          intro w hw; rcases hBsep u0 hu0B w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2 with hB | hbeq
          · rw [hu0, Finset.mem_singleton] at hB
            exact (G.loopless.irrefl u0 (hB ▸ (Finset.mem_filter.mp hw).2)).elim
          · exact Finset.mem_singleton.mpr hbeq
        have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle; omega
      · exact h2c
    have hbD : b ∈ D := by
      rcases Finset.mem_insert.mp hbmem with rfl | hbK
      · exact hzD
      · exact hKsub hbK
    obtain ⟨u, huB, q, hqQ1, huq⟩ := hEB B_int b (Subset.trans hBsubK hKsub) hbD hbnotB hBne hBsep hB2c
    have huK : u ∈ K := hBsubK huB
    obtain ⟨_, huD, huz, hru⟩ := Finset.mem_filter.mp huK
    have huz' : u ≠ z := fun h => huz (Subtype.ext h)
    exact ⟨u, huD, huz', q, hqQ1, huq, hru⟩


private lemma step5_G6_2conn {n : ℕ} (G : SimpleGraph (Fin n))
    (Q1 Q2 H_op : Finset (Fin n)) (x w u6 q2 : Fin n)
    (hdisjQ : Disjoint Q1 Q2)
    (hQ_adj : ∀ u ∈ Q1, ∀ v ∈ Q2, G.Adj u v)
    (hu6Q1 : u6 ∈ Q1) (hq2Q1 : q2 ∈ Q1) (hwQ2 : w ∈ Q2)
    (hq12 : u6 ≠ q2)
    (hH_notQ1 : Disjoint Q1 H_op)
    (hw_notH : w ∉ H_op)
    (hH_all_good : ∀ u ∈ H_op,
      ∃ D : Finset (Fin n), u ∈ D ∧ D ⊆ H_op ∧
        (G.induce (D : Set (Fin n))).Connected ∧
        (∀ v ∈ D, ∀ z : Fin n, G.Adj v z → z ∈ D ∨ z ∈ Q1 ∨ z ∈ Q2.erase x) ∧
        (∀ v ∈ D, 2 ≤ (D.filter fun z => G.Adj v z).card) ∧
        (∃ d ∈ D, G.Adj w d) ∧
        (∃ d1 ∈ D, ∃ d2 ∈ D, ∃ q1 ∈ Q1, ∃ q2 ∈ Q1, d1 ≠ d2 ∧ q1 ≠ q2 ∧ G.Adj d1 q1 ∧ G.Adj d2 q2) ∧
        (∀ (B_int : Finset (Fin n)) (b : Fin n), B_int ⊆ D → b ∈ D → b ∉ B_int → B_int.Nonempty →
          (∀ a ∈ B_int, ∀ z ∈ D, G.Adj a z → z ∈ B_int ∨ z = b) →
          ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).Connected ∧
            ∀ z : {v : Fin n // v ∈ insert b B_int},
              ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {a | a ≠ z}).Connected) →
          ∃ a ∈ B_int, ∃ q ∈ Q1, G.Adj a q)) :
    let S6 := Q1.erase u6
    let T6 := insert u6 (insert w H_op)
    let G6 := monoContract G S6 T6
    let u6' : {v : Fin n // v ∈ T6} := ⟨u6, Finset.mem_insert_self _ _⟩
    let G6e := G6 ⊔ SimpleGraph.fromEdgeSet {s((none : Option {v : Fin n // v ∈ T6}), some u6')}
    G6e.Connected ∧ ∀ z : Option {v : Fin n // v ∈ T6}, (G6e.induce {a | a ≠ z}).Connected := by
  intro S6 T6 G6 u6' G6e
  have hq2S6 : q2 ∈ S6 := Finset.mem_erase.mpr ⟨hq12.symm, hq2Q1⟩
  let w' : {v : Fin n // v ∈ T6} := ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hu6w' : u6' ≠ w' := fun h => Finset.disjoint_left.mp hdisjQ hu6Q1 (by have heq : u6 = w := congrArg Subtype.val h; rwa [heq])
  have hadj_wu6 : G6e.Adj (some w') (some u6') := Or.inl (hQ_adj u6 hu6Q1 w hwQ2).symm
  have hadj_wnone : G6e.Adj (some w') none := Or.inl ⟨q2, hq2S6, (hQ_adj q2 hq2Q1 w hwQ2).symm⟩
  have hadj_u6none : G6e.Adj (some u6') none := Or.inr (by simp [SimpleGraph.fromEdgeSet_adj])
  -- Helper: for any `h ∈ H_op`, `h` reaches `some w'` inside `H_op ∪ {w}` (avoiding `none` and `some u6'`).
  have hH_to_w : ∀ a : {v : Fin n // v ∈ T6}, a.1 ∈ H_op →
      ∃ W : G6.Walk (some a) (some w'), none ∉ W.support ∧ some u6' ∉ W.support := by
    intro a haH
    obtain ⟨D, haD, hDH, hDconn, _, _, ⟨dw, hdwD, hwdw⟩, _, _⟩ := hH_all_good a.1 haH
    obtain ⟨W⟩ := hDconn.preconnected ⟨a.1, haD⟩ ⟨dw, hdwD⟩
    have hlift : ∀ {p q : {v : Fin n // v ∈ D}} (P : (G.induce (D : Set (Fin n))).Walk p q),
        ∃ W' : G6.Walk (some ⟨p.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hDH p.2))⟩)
          (some ⟨q.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hDH q.2))⟩),
          none ∉ W'.support ∧ some u6' ∉ W'.support := by
      intro p q P
      induction P with
      | @nil u =>
        refine ⟨SimpleGraph.Walk.nil, by simp, ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
        intro heq; exact Finset.disjoint_left.mp hH_notQ1 hu6Q1
          (by have hv : u6 = u.1 := congrArg Subtype.val (Option.some.inj heq); rw [hv]; exact hDH u.2)
      | @cons p1 p2 _ h12 _ ih =>
        obtain ⟨W', h1, h2⟩ := ih
        have h12G6 : G6.Adj (some ⟨p1.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hDH p1.2))⟩)
            (some ⟨p2.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hDH p2.2))⟩) := h12
        refine ⟨SimpleGraph.Walk.cons h12G6 W', ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg; exact ⟨by simp, h1⟩
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg
          exact ⟨fun heq => Finset.disjoint_left.mp hH_notQ1 hu6Q1
            (by have hv : u6 = p1.1 := congrArg Subtype.val (Option.some.inj heq); rw [hv]; exact hDH p1.2), h2⟩
    obtain ⟨W', h1, h2⟩ := hlift W
    have hdw_w : G6.Adj (some ⟨dw, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hDH hdwD))⟩) (some w') := hwdw.symm
    let Wf := W'.append (SimpleGraph.Walk.cons hdw_w SimpleGraph.Walk.nil)
    refine ⟨Wf, ?_, ?_⟩
    · intro hm
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append W' _ ▸ hm) with h | h
      · exact h1 h
      · have ht := List.mem_of_mem_tail h
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with h' | h' <;> cases h'
    · intro hm
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append W' _ ▸ hm) with h | h
      · exact h2 h
      · have ht := List.mem_of_mem_tail h
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with h' | h'
        · exact Finset.disjoint_left.mp hH_notQ1 hu6Q1
            (by have hv : u6 = dw := congrArg Subtype.val (Option.some.inj h'); rw [hv]; exact hDH hdwD)
        · exact hu6w' (Option.some.inj h')
  have hconn : G6e.Connected := by
    haveI : Nonempty (Option {v : Fin n // v ∈ T6}) := ⟨none⟩
    have hto : ∀ z : Option {v : Fin n // v ∈ T6}, G6e.Reachable z (some w') := by
      intro z; cases z with
      | none => exact (SimpleGraph.Adj.reachable hadj_wnone).symm
      | some a =>
        rcases Finset.mem_insert.mp a.2 with ha | ha1
        · exact (congrArg some (Subtype.ext ha) : some a = some u6') ▸ (SimpleGraph.Adj.reachable hadj_wu6).symm
        · rcases Finset.mem_insert.mp ha1 with haw | haH
          · exact (congrArg some (Subtype.ext haw) : some a = some w') ▸ SimpleGraph.Reachable.refl _
          · obtain ⟨W, _, _⟩ := hH_to_w a haH
            exact (W.map (SimpleGraph.Hom.ofLE le_sup_left)).reachable
    exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
  refine ⟨hconn, fun z => ?_⟩
  -- Helper to lift a `G6`-walk avoiding `z` into `G6e - z`.
  have hlift_avoid : ∀ {p q : Option {v : Fin n // v ∈ T6}} (P : G6.Walk p q)
      (hp : p ≠ z) (hq : q ≠ z), z ∉ P.support →
      (G6e.induce {v | v ≠ z}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
    intro p q P
    induction P with
    | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
    | @cons p1 p2 _ h12 rest ih =>
      intro hp1 hq hnoz
      have hp2 : p2 ≠ z := fun h => hnoz (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support rest))
      exact (SimpleGraph.Adj.reachable (show (G6e.induce {v | v ≠ z}).Adj ⟨p1, hp1⟩ ⟨p2, hp2⟩ from Or.inl h12)).trans
        (ih hp2 hq (fun hm => hnoz (List.mem_cons_of_mem _ hm)))
  cases z with
  | none =>
    haveI : Nonempty ↑({a : Option {v : Fin n // v ∈ T6} | a ≠ none}) := ⟨⟨some w', by simp⟩⟩
    have hto : ∀ a : {v : Option {v : Fin n // v ∈ T6} // v ≠ none},
        (G6e.induce {v | v ≠ none}).Reachable a ⟨some w', by simp⟩ := by
      intro a; cases ha : a.1 with
      | none => exact (a.2 ha).elim
      | some a0 =>
        rcases Finset.mem_insert.mp a0.2 with hau | ha1
        · have ha_eq : a = ⟨some u6', by simp⟩ := Subtype.ext (ha.trans (congrArg some (Subtype.ext hau)))
          rw [ha_eq]; exact SimpleGraph.Adj.reachable hadj_wu6.symm
        · rcases Finset.mem_insert.mp ha1 with haw | haH
          · have ha_eq : a = ⟨some w', by simp⟩ := Subtype.ext (ha.trans (congrArg some (Subtype.ext haw)))
            rw [ha_eq]
          · obtain ⟨W, hno, _⟩ := hH_to_w a0 haH
            have ha_eq : a = ⟨some a0, by simp⟩ := Subtype.ext ha
            rw [ha_eq]; exact hlift_avoid W (by simp) (by simp) hno
    exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
  | some z0 =>
    by_cases hzu : z0 = u6'
    · subst hzu
      haveI : Nonempty ↑({a : Option {v : Fin n // v ∈ T6} | a ≠ some u6'}) := ⟨⟨some w', by simp [hu6w'.symm]⟩⟩
      have hto : ∀ a : {v : Option {v : Fin n // v ∈ T6} // v ≠ some u6'},
          (G6e.induce {v | v ≠ some u6'}).Reachable a ⟨some w', by simp [hu6w'.symm]⟩ := by
        intro a; cases ha : a.1 with
        | none =>
          have ha_eq : a = ⟨none, by simp⟩ := Subtype.ext ha
          rw [ha_eq]; exact SimpleGraph.Adj.reachable hadj_wnone.symm
        | some a0 =>
          have ha0_ne : a0 ≠ u6' := fun h => a.2 (ha.trans (congrArg some h))
          rcases Finset.mem_insert.mp a0.2 with hau | ha1
          · exact (ha0_ne (Subtype.ext hau)).elim
          · rcases Finset.mem_insert.mp ha1 with haw | haH
            · have ha_eq : a = ⟨some w', by simp [hu6w'.symm]⟩ := Subtype.ext (ha.trans (congrArg some (Subtype.ext haw)))
              rw [ha_eq]
            · obtain ⟨W, _, hnou⟩ := hH_to_w a0 haH
              have ha_eq : a = ⟨some a0, fun h => ha0_ne (Option.some.inj h)⟩ := Subtype.ext ha
              rw [ha_eq]; exact hlift_avoid W _ _ hnou
      exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
    · by_cases hzw : z0 = w'
      · subst hzw
        haveI : Nonempty ↑({a : Option {v : Fin n // v ∈ T6} | a ≠ some w'}) := ⟨⟨none, by simp⟩⟩
        have hto : ∀ a : {v : Option {v : Fin n // v ∈ T6} // v ≠ some w'},
            (G6e.induce {v | v ≠ some w'}).Reachable a ⟨none, by simp⟩ := by
          intro a; cases ha : a.1 with
          | none => have : a = ⟨none, by simp⟩ := Subtype.ext ha; rw [this]
          | some a0 =>
            rcases Finset.mem_insert.mp a0.2 with hau | ha1
            · have ha_eq : a = ⟨some u6', by simp [hu6w']⟩ := Subtype.ext (ha.trans (congrArg some (Subtype.ext hau)))
              rw [ha_eq]; exact SimpleGraph.Adj.reachable hadj_u6none
            · rcases Finset.mem_insert.mp ha1 with haw | haH
              · exact (a.2 (ha.trans (congrArg some (Subtype.ext haw)))).elim
              · -- `a0 ∈ H`: its component `D` touches `Q1` (in fact has a size-2 matching to `Q1`), so reaches `some u6'` or `none` inside `D`!
                obtain ⟨D, haD, hDH, hDconn, _, _, _, ⟨da, hdaD, _, _, qa, hqaQ1, _, _, _, _, hdaqa, _⟩, _⟩ :=
                  hH_all_good a0.1 haH
                obtain ⟨W⟩ := hDconn.preconnected ⟨a0.1, haD⟩ ⟨da, hdaD⟩
                let homD : G.induce (D : Set (Fin n)) →g G6e.induce {v | v ≠ some w'} :=
                  ⟨fun p => ⟨some ⟨p.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hDH p.2))⟩,
                    fun h => hw_notH (by have hv : p.1 = w := congrArg Subtype.val (Option.some.inj h); rw [← hv]; exact hDH p.2)⟩, fun h => Or.inl h⟩
                have ha_eq : a = homD ⟨a0.1, haD⟩ := Subtype.ext ha
                rw [ha_eq]
                have h1 := (W.map homD).reachable
                by_cases hqau6 : qa = u6
                · have hadj1 : (G6e.induce {v | v ≠ some w'}).Adj (homD ⟨da, hdaD⟩) ⟨some u6', by simp [hu6w']⟩ :=
                    Or.inl (by change G.Adj da u6; rw [← hqau6]; exact hdaqa)
                  exact h1.trans ((SimpleGraph.Adj.reachable hadj1).trans (SimpleGraph.Adj.reachable hadj_u6none))
                · have hqS6 : qa ∈ S6 := Finset.mem_erase.mpr ⟨hqau6, hqaQ1⟩
                  exact h1.trans (SimpleGraph.Adj.reachable (Or.inl ⟨qa, hqS6, hdaqa⟩))
        exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
      · -- `z0 ∈ H`!
        have hzH : z0.1 ∈ H_op := (Finset.mem_insert.mp ((Finset.mem_insert.mp z0.2).resolve_left (fun h => hzu (Subtype.ext h)))).resolve_left
          (fun h => hzw (Subtype.ext h))
        haveI : Nonempty ↑({a : Option {v : Fin n // v ∈ T6} | a ≠ some z0}) := ⟨⟨none, by simp⟩⟩
        have hto : ∀ a : {v : Option {v : Fin n // v ∈ T6} // v ≠ some z0},
            (G6e.induce {v | v ≠ some z0}).Reachable a ⟨none, by simp⟩ := by
          intro a; cases ha : a.1 with
          | none => have : a = ⟨none, by simp⟩ := Subtype.ext ha; rw [this]
          | some a0 =>
            rcases Finset.mem_insert.mp a0.2 with hau | ha1
            · have ha_eq : a = ⟨some u6', fun h => hzu (Option.some.inj h).symm⟩ := Subtype.ext (ha.trans (congrArg some (Subtype.ext hau)))
              rw [ha_eq]; exact SimpleGraph.Adj.reachable hadj_u6none
            · rcases Finset.mem_insert.mp ha1 with haw | haH
              · have ha_eq : a = ⟨some w', fun h => hzw (Option.some.inj h).symm⟩ := Subtype.ext (ha.trans (congrArg some (Subtype.ext haw)))
                rw [ha_eq]; exact SimpleGraph.Adj.reachable hadj_wnone
              · obtain ⟨D, haD, hDH, hDconn, _, hD_deg2, _, hM2, hEB⟩ := hH_all_good a0.1 haH
                by_cases hzD : z0.1 ∈ D
                · have haz : a0.1 ≠ z0.1 := fun h => a.2 (ha.trans (congrArg some (Subtype.ext h)))
                  obtain ⟨d, hdD, hdz, q, hqQ1, hdq, hreach⟩ :=
                    comp_minus_z_reaches_Q1 G D Q1 hDconn hD_deg2 hM2 hEB z0.1 a0.1 hzD haD haz
                  let homZ : ((G.induce (D : Set (Fin n))).induce {v | v ≠ ⟨z0.1, hzD⟩}) →g
                      (G6e.induce {v | v ≠ some z0}) :=
                    ⟨fun p => ⟨some ⟨p.1.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hDH p.1.2))⟩,
                      fun h => p.2 (Subtype.ext (show p.1.1 = z0.1 from congrArg Subtype.val (Option.some.inj h)))⟩, fun h => Or.inl h⟩
                  obtain ⟨W⟩ := hreach
                  have ha_eq : a = homZ ⟨⟨a0.1, haD⟩, fun h => haz (congrArg (fun p : {v : Fin n // v ∈ D} => p.1) h)⟩ :=
                    Subtype.ext (ha.trans (congrArg some (Subtype.ext rfl)))
                  rw [ha_eq]
                  have h1 := (W.map homZ).reachable
                  by_cases hqu6 : q = u6
                  · have hadj1 : (G6e.induce {v | v ≠ some z0}).Adj
                        (homZ ⟨⟨d, hdD⟩, fun h => hdz (congrArg (fun p : {v : Fin n // v ∈ D} => p.1) h)⟩)
                        ⟨some u6', fun h => hzu (Option.some.inj h).symm⟩ :=
                      Or.inl (by change G.Adj d u6; rw [← hqu6]; exact hdq)
                    exact h1.trans ((SimpleGraph.Adj.reachable hadj1).trans (SimpleGraph.Adj.reachable hadj_u6none))
                  · have hqS6 : q ∈ S6 := Finset.mem_erase.mpr ⟨hqu6, hqQ1⟩
                    exact h1.trans (SimpleGraph.Adj.reachable (Or.inl ⟨q, hqS6, hdq⟩))
                · -- `z0 ∉ D`: `D` is completely intact and reaches `Q1`!
                  obtain ⟨da, hdaD, _, _, qa, hqaQ1, _, _, _, _, hdaqa, _⟩ := hM2
                  obtain ⟨W⟩ := hDconn.preconnected ⟨a0.1, haD⟩ ⟨da, hdaD⟩
                  let homD : G.induce (D : Set (Fin n)) →g G6e.induce {v | v ≠ some z0} :=
                    ⟨fun p => ⟨some ⟨p.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hDH p.2))⟩,
                      fun h => hzD (by have hv : p.1 = z0.1 := congrArg Subtype.val (Option.some.inj h); rw [← hv]; exact p.2)⟩, fun h => Or.inl h⟩
                  have ha_eq : a = homD ⟨a0.1, haD⟩ := Subtype.ext ha
                  rw [ha_eq]
                  have h1 := (W.map homD).reachable
                  by_cases hqu6 : qa = u6
                  · have hadj1 : (G6e.induce {v | v ≠ some z0}).Adj (homD ⟨da, hdaD⟩)
                        ⟨some u6', fun h => hzu (Option.some.inj h).symm⟩ :=
                      Or.inl (by change G.Adj da u6; rw [← hqu6]; exact hdaqa)
                    exact h1.trans ((SimpleGraph.Adj.reachable hadj1).trans (SimpleGraph.Adj.reachable hadj_u6none))
                  · have hqS6 : qa ∈ S6 := Finset.mem_erase.mpr ⟨hqu6, hqaQ1⟩
                    exact h1.trans (SimpleGraph.Adj.reachable (Or.inl ⟨qa, hqS6, hdaqa⟩))
        exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm

private lemma step5_s_ge_two {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hn4 : 4 ≤ n)
    (hIH : BipGHLMFin (n + G.edgeFinset.card - 1))
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y : Fin n) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hG2c : G.Connected ∧ ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected)
    (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card)
    (Q1 Q2 : Finset (Fin n)) (hQ : IsMaxCore G col x y Q1 Q2)
    (hNxQ1 : ∀ w, G.Adj x w ↔ w ∈ Q1)
    (hNyQ1 : ∀ w, G.Adj y w ↔ w ∈ Q1)
    (hs_le : Q2.card - 1 ≤ k - 2)
    (hQ1_eq : Q1.card = Q2.card - 1 + 1)
    (hs2 : 2 ≤ Q2.card - 1)
    (hcomp_of : ∀ u ∈ (Finset.univ \ (Q1 ∪ Q2 ∪ {y}) : Finset (Fin n)),
      ∃ D : Finset (Fin n), u ∈ D ∧ D ⊆ (Finset.univ \ (Q1 ∪ Q2 ∪ {y})) ∧
        (G.induce (D : Set (Fin n))).Connected ∧
        (∀ v ∈ D, ∀ w : Fin n, G.Adj v w → w ∈ D ∨ w ∈ Q1 ∨ w ∈ Q2.erase x) ∧
        (∀ v ∈ D, 2 ≤ (D.filter fun w => G.Adj v w).card)) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
  obtain ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ := hQ
  set s := Q2.card - 1
  have hs1 : 1 ≤ s := by omega
  have hk3 : 3 ≤ k := by omega
  let U : Finset (Fin n) := Finset.univ \ (Q1 ∪ Q2 ∪ {y})
  let GU := G.induce (U : Set (Fin n))
  obtain ⟨w, hwQ2e⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxQ2]; omega : 0 < (Q2.erase x).card)
  have hwQ2 : w ∈ Q2 := (Finset.mem_erase.mp hwQ2e).2
  have hwx : w ≠ x := (Finset.mem_erase.mp hwQ2e).1
  have hwy : w ≠ y := fun h => hyQ2 (h ▸ hwQ2)
  have hdw := hdeg w hwx hwy
  -- `w` has at least one neighbor in `U`.
  have hw_U_ex : ∃ u0 ∈ U, G.Adj w u0 := by
    by_contra hnone; push_neg at hnone
    have hsub : (Finset.univ.filter fun z => G.Adj w z) ⊆ Q1 := by
      intro z hz; have hadj := (Finset.mem_filter.mp hz).2
      have hz_in : z ∈ Q1 ∪ Q2 ∪ {y} := by
        by_contra hnot; exact hnone z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩) hadj
      rcases Finset.mem_union.mp hz_in with h12 | hzy
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact h1
        · exact (hcol w z hadj ((hQ2_col w hwQ2).trans (hQ2_col z h2).symm)).elim
      · have hzy' : z = y := Finset.mem_singleton.mp hzy
        exact (Finset.disjoint_left.mp hdisjQ ((hNyQ1 w).mp (hzy' ▸ hadj.symm)) hwQ2).elim
    have hle := Finset.card_le_card hsub; omega
  -- Let `H` be the union of all components of `GU` adjacent to `w`.
  let H : Finset (Fin n) := U.filter fun v => ∃ hv : v ∈ U, ∃ u0 ∈ U, G.Adj w u0 ∧
    ∃ hu0 : u0 ∈ U, GU.Reachable ⟨u0, hu0⟩ ⟨v, hv⟩
  obtain ⟨u0, hu0U, hwu0⟩ := hw_U_ex
  have hu0H : u0 ∈ H := Finset.mem_filter.mpr ⟨hu0U, hu0U, u0, hu0U, hwu0, hu0U, SimpleGraph.Reachable.refl _⟩
  have hHsub : H ⊆ U := Finset.filter_subset _ _
  have hw_adj_H : ∀ z ∈ U, G.Adj w z → z ∈ H := fun z hzU hadj =>
    Finset.mem_filter.mpr ⟨hzU, hzU, z, hzU, hadj, hzU, SimpleGraph.Reachable.refl _⟩
  -- Check whether ANY component `D ⊆ H` already finishes via `comp_properties`.
  by_cases hH_all_good : ∀ u ∈ H,
      ∃ D : Finset (Fin n), u ∈ D ∧ D ⊆ H ∧
        (G.induce (D : Set (Fin n))).Connected ∧
        (∀ v ∈ D, ∀ z : Fin n, G.Adj v z → z ∈ D ∨ z ∈ Q1 ∨ z ∈ Q2.erase x) ∧
        (∀ v ∈ D, 2 ≤ (D.filter fun z => G.Adj v z).card) ∧
        (∃ d ∈ D, G.Adj w d) ∧
        (∃ d1 ∈ D, ∃ d2 ∈ D, ∃ q1 ∈ Q1, ∃ q2 ∈ Q1, d1 ≠ d2 ∧ q1 ≠ q2 ∧ G.Adj d1 q1 ∧ G.Adj d2 q2) ∧
        (∀ (B_int : Finset (Fin n)) (b : Fin n), B_int ⊆ D → b ∈ D → b ∉ B_int → B_int.Nonempty →
          (∀ a ∈ B_int, ∀ z ∈ D, G.Adj a z → z ∈ B_int ∨ z = b) →
          ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).Connected ∧
            ∀ z : {v : Fin n // v ∈ insert b B_int},
              ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {a | a ≠ z}).Connected) →
          ∃ a ∈ B_int, ∃ q ∈ Q1, G.Adj a q)
  · -- All components of `H` have size-2 matchings to `Q1` and good end-blocks -> run `G_6`!
    -- Abstract `H` so `isDefEq`/`whnf` never unfolds `H`'s filter definition.
    revert hu0H hHsub hw_adj_H hH_all_good
    generalize H = H_op
    intro hu0H hHsub hw_adj_H hH_all_good
    obtain ⟨D0, hu0D0, hD0H, _, _, _, _, ⟨d1, hd1D0, d2, hd2D0, u6, hu6Q1, q2, hq2Q1, hd12, hq12, hd1u6, hd2q2⟩, _⟩ :=
      hH_all_good u0 hu0H
    let S6 := Q1.erase u6
    have hS6_card : S6.card = s := by rw [Finset.card_erase_of_mem hu6Q1]; omega
    have hq2S6 : q2 ∈ S6 := Finset.mem_erase.mpr ⟨hq12.symm, hq2Q1⟩
    let T6 := insert u6 (insert w H_op)
    have hH_notQ1 : Disjoint Q1 H_op := by
      rw [Finset.disjoint_left]; intro z hzQ hzH
      exact (Finset.mem_sdiff.mp (hHsub hzH)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hzQ))
    have hH_notQ2 : Disjoint Q2 H_op := by
      rw [Finset.disjoint_left]; intro z hzQ hzH
      exact (Finset.mem_sdiff.mp (hHsub hzH)).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hzQ))
    have hy_notH : y ∉ H_op := fun h => (Finset.mem_sdiff.mp (hHsub h)).2 (Finset.mem_union_right _ (Finset.mem_singleton_self y))
    have hw_notH : w ∉ H_op := Finset.disjoint_left.mp hH_notQ2 hwQ2
    have hu6_not_wH : u6 ∉ insert w H_op := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hdisjQ hu6Q1 (h ▸ hwQ2), Finset.disjoint_left.mp hH_notQ1 hu6Q1⟩
    have hdisj_S6T6 : Disjoint S6 T6 := by
      rw [Finset.disjoint_left]; intro z hzS hzT
      have hzQ1 : z ∈ Q1 := (Finset.mem_erase.mp hzS).2
      rcases Finset.mem_insert.mp hzT with rfl | hz1
      · exact (Finset.mem_erase.mp hzS).1 rfl
      · rcases Finset.mem_insert.mp hz1 with rfl | hzH
        · exact Finset.disjoint_left.mp hdisjQ hzQ1 hwQ2
        · exact Finset.disjoint_left.mp hH_notQ1 hzQ1 hzH
    let G6 := monoContract G S6 T6
    let u6' : {v : Fin n // v ∈ T6} := ⟨u6, Finset.mem_insert_self _ _⟩
    let w' : {v : Fin n // v ∈ T6} := ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hu6w' : u6' ≠ w' := fun h => Finset.disjoint_left.mp hdisjQ hu6Q1 (by have heq : u6 = w := congrArg Subtype.val h; rwa [heq])
    let G6e := G6 ⊔ SimpleGraph.fromEdgeSet {s((none : Option {v : Fin n // v ∈ T6}), some u6')}
    -- Triangle `{some w', some u6', none}` in `G6e`:
    have hadj_wu6 : G6e.Adj (some w') (some u6') := Or.inl (hQ_adj u6 hu6Q1 w hwQ2).symm
    have hadj_wnone : G6e.Adj (some w') none := Or.inl ⟨q2, hq2S6, (hQ_adj q2 hq2Q1 w hwQ2).symm⟩
    have hadj_u6none : G6e.Adj (some u6') none := Or.inr (by simp [SimpleGraph.fromEdgeSet_adj])
    have hG6_2c : G6e.Connected ∧ ∀ z : Option {v : Fin n // v ∈ T6}, (G6e.induce {a | a ≠ z}).Connected :=
      step5_G6_2conn G Q1 Q2 H_op x w u6 q2 hdisjQ hQ_adj hu6Q1 hq2Q1 hwQ2 hq12 hH_notQ1 hw_notH hH_all_good
    have hG6_col := monoContract_bipartite G col hcol S6 T6 (!col x)
      (fun z hz => hQ1_col z (Finset.mem_erase.mp hz).2)
    have hG6_edges := monoContract_edges_le G S6 T6 hdisj_S6T6
    have hG6_deg : ∀ v : Option {a : Fin n // a ∈ T6}, v ≠ none → v ≠ some u6' →
        (k - s + 1) + 1 ≤ (Finset.univ.filter fun a => G6.Adj v a).card := by
      intro v hvn hvu; cases v with
      | none => exact (hvn rfl).elim
      | some v0 =>
        have hv_ne_u6 : v0.1 ≠ u6 := fun h => hvu (congrArg some (Subtype.ext h))
        rcases (Finset.mem_insert.mp v0.2).resolve_left hv_ne_u6 |> Finset.mem_insert.mp with hvw | hvH
        · -- `v0 = w`: every `G`-neighbor of `w` is in `H ∪ Q1 = H ∪ {u6} ∪ S6`, so zero lost outside!
          have hge := monoContract_deg_ge hdisj_S6T6 v0 ∅ s (s - 1)
            (fun z hadj => by
              rw [hvw] at hadj
              by_cases hzU : z ∈ U
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hw_adj_H z hzU hadj)))
              · have hz_in : z ∈ Q1 ∪ Q2 ∪ {y} := by
                  by_contra hnot; exact hzU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
                rcases Finset.mem_union.mp hz_in with h12 | hzy
                · rcases Finset.mem_union.mp h12 with h1 | h2
                  · by_cases hzu : z = u6
                    · exact Or.inl (hzu ▸ Finset.mem_insert_self _ _)
                    · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hzu, h1⟩))
                  · exact (hcol w z hadj ((hQ2_col w hwQ2).trans (hQ2_col z h2).symm)).elim
                · exact (Finset.disjoint_left.mp hdisjQ ((hNyQ1 w).mp (Finset.mem_singleton.mp hzy ▸ hadj.symm)) hwQ2).elim)
            (fun A hA => le_trans (Finset.card_le_card fun z hz => (hA z hz).1) (le_of_eq hS6_card))
            (by simp)
          dsimp only [G6] at hge ⊢; rw [hvw] at hge; omega
        · -- `v0 ∈ H`: its component `D ⊆ H`, so `N_G(v0) ⊆ H ∪ Q1 ∪ (Q2 \ {x})`.
          obtain ⟨D, hvD, hDH, _, hDnbr, _, _, _, _⟩ := hH_all_good v0.1 hvH
          have hvQ1 : v0.1 ∉ Q1 := Finset.disjoint_right.mp hH_notQ1 hvH
          have hvQ2 : v0.1 ∉ Q2 := Finset.disjoint_right.mp hH_notQ2 hvH
          have hvy' : v0.1 ≠ y := fun h => hy_notH (h ▸ hvH)
          have hvx' : v0.1 ≠ x := fun h => hvQ2 (h ▸ hxQ2)
          have hdv := hdeg v0.1 hvx' hvy'
          by_cases hcv : col v0.1 = col x
          · have hge := monoContract_deg_ge hdisj_S6T6 v0 ∅ s (s - 1)
              (fun z hadj => by
                rcases hDnbr v0.1 hvD z hadj with hD | h1 | h2
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hDH hD)))
                · by_cases hzu : z = u6
                  · exact Or.inl (hzu ▸ Finset.mem_insert_self _ _)
                  · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hzu, h1⟩))
                · exact (hcol v0.1 z hadj (hcv.trans (hQ2_col z (Finset.mem_erase.mp h2).2).symm)).elim)
              (fun A hA => le_trans (Finset.card_le_card fun z hz => (hA z hz).1) (le_of_eq hS6_card))
              (by simp)
            dsimp only [G6] at hge ⊢; omega
          · have hcol_v : col v0.1 = !col x := by cases hc : col x <;> cases hv' : col v0.1 <;> simp [hc, hv'] at hcv ⊢
            have hge := monoContract_deg_ge hdisj_S6T6 v0 ((Q2.erase x).erase w) 0 (s - 1)
              (fun z hadj => by
                rcases hDnbr v0.1 hvD z hadj with hD | h1 | h2
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hDH hD)))
                · exact (hcol v0.1 z hadj (hcol_v.trans (hQ1_col z h1).symm)).elim
                · by_cases hzw' : z = w
                  · exact Or.inl (hzw' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hzw', h2⟩)))
              (fun A hA => by
                have h0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
                  hcol v0.1 z (hA z hz).2 (hcol_v.trans (hQ1_col z (Finset.mem_erase.mp (hA z hz).1).2).symm)
                rw [h0]; simp)
              (by rw [Finset.card_erase_of_mem hwQ2e, Finset.card_erase_of_mem hxQ2]; omega)
            dsimp only [G6] at hge ⊢; omega
    have hcardG6 : Fintype.card (Option {v : Fin n // v ∈ T6}) = H_op.card + 3 := by
      rw [Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hu6_not_wH,
        Finset.card_insert_of_notMem hw_notH]
    have hH_lt : H_op.card + 3 < n := by
      have hQ12y : (Q1 ∪ Q2 ∪ {y}).card = Q1.card + Q2.card + 1 := by
        have hdisj1 : Disjoint (Q1 ∪ Q2) {y} := by rw [Finset.disjoint_singleton_right]; simp [hyQ1, hyQ2]
        rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisjQ, Finset.card_singleton]
      have hdiff : U.card = n - (Q1.card + Q2.card + 1) := by
        dsimp only [U]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hQ12y]
      have hle := Finset.card_le_card hHsub; omega
    obtain ⟨ℓ6, hℓ6, hP6⟩ := bipGHLM_of_fintype hIH G6 (fun | none => !col x | some a => col a.1)
      (by rw [hcardG6]; omega)
      (by rw [hcardG6]; exact le_trans (Nat.add_le_add (show H_op.card + 3 ≤ n - 1 by omega) hG6_edges) (by omega))
      hG6_col none (some u6') (by simp)
      hG6_2c (k - s + 1) (by omega) hG6_deg
    refine concat_consecutive k (k - s + 1) s (ℓ6 + 1) 1 (by omega) (by omega) (by omega) (by omega) ?_
    intro i hi
    obtain ⟨P, hPp, hPl⟩ := hP6 i hi
    obtain ⟨p, hpS6, Qp, hQpp, hQpl, hQps⟩ := lift_monoContract_path hdisj_S6T6 P hPp
    have hpQ1 : p ∈ Q1 := (Finset.mem_erase.mp hpS6).2
    have hpu6 : p ≠ u6 := (Finset.mem_erase.mp hpS6).1
    have hy_notQ : y ∉ Qp.support := by
      intro hm; rcases hQps y hm with rfl | hT6
      · exact hyQ1 hpQ1
      · rcases Finset.mem_insert.mp hT6 with h | h1
        · exact hyQ1 (h ▸ hu6Q1)
        · rcases Finset.mem_insert.mp h1 with h | hH
          · exact hwy h.symm
          · exact hy_notH hH
    let Tail : G.Walk u6 y := SimpleGraph.Walk.cons ((hNyQ1 u6).mpr hu6Q1).symm SimpleGraph.Walk.nil
    have hu6y : u6 ≠ y := fun h => hyQ1 (h ▸ hu6Q1)
    have hTail_p : Tail.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hu6y])
    have hdisj_QT : ∀ z ∈ Qp.support, z ∈ Tail.support → z = u6 := by
      intro z hzQ hzT
      simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hzT
      rcases hzT with h | h
      · exact h
      · exact (hy_notQ (h ▸ hzQ)).elim
    refine ⟨p, Qp.append Tail, append_isPath_of_disj Qp Tail hQpp hTail_p hdisj_QT,
      by simp [Tail, SimpleGraph.Walk.length_append, hQpl, hPl]; omega, fun j hj => ?_⟩
    have hQ1e : j + 1 ≤ (Q1.erase u6).card := by rw [Finset.card_erase_of_mem hu6Q1]; omega
    have hQ2e : j + 1 ≤ (Q2.erase w).card := by rw [Finset.card_erase_of_mem hwQ2]; omega
    obtain ⟨R, hRp, hRl, hRs⟩ := complete_bip_paths_odd G (Q1.erase u6) (Q2.erase w)
      (Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisjQ)
      (fun a ha b hb => hQ_adj a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2)
      x p (Finset.mem_erase.mpr ⟨hwx.symm, hxQ2⟩) (Finset.mem_erase.mpr ⟨hpu6, hpQ1⟩)
      (j + 1) (by omega) hQ1e hQ2e
    refine ⟨R, hRp, by omega, fun z hzR hzP => ?_⟩
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qp Tail ▸ hzP) with hQ | hT
    · rcases hQps z hQ with rfl | hT6
      · rfl
      · exfalso; rcases hRs z hzR with h1 | h2
        · rcases Finset.mem_insert.mp hT6 with rfl | hT6'
          · exact (Finset.mem_erase.mp h1).1 rfl
          · rcases Finset.mem_insert.mp hT6' with rfl | hH
            · exact Finset.disjoint_left.mp hdisjQ (Finset.mem_erase.mp h1).2 hwQ2
            · exact Finset.disjoint_left.mp hH_notQ1 (Finset.mem_erase.mp h1).2 hH
        · rcases Finset.mem_insert.mp hT6 with rfl | hT6'
          · exact Finset.disjoint_left.mp hdisjQ hu6Q1 (Finset.mem_erase.mp h2).2
          · rcases Finset.mem_insert.mp hT6' with rfl | hH
            · exact (Finset.mem_erase.mp h2).1 rfl
            · exact Finset.disjoint_left.mp hH_notQ2 (Finset.mem_erase.mp h2).2 hH
    · exfalso
      have hzT : z ∈ Tail.support := List.mem_of_mem_tail hT
      simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hzT
      rcases hzT with h | h
      · rw [h] at hzR; rcases hRs u6 hzR with h1 | h2
        · exact (Finset.mem_erase.mp h1).1 rfl
        · exact Finset.disjoint_left.mp hdisjQ hu6Q1 (Finset.mem_erase.mp h2).2
      · rw [h] at hzR; rcases hRs y hzR with h1 | h2
        · exact hyQ1 (Finset.mem_erase.mp h1).2
        · exact hyQ2 (Finset.mem_erase.mp h2).2
  · -- Some vertex `u ∈ H` has a component `D` that ALREADY produces `k` consecutive `(x, y)`-paths!
    push_neg at hH_all_good
    obtain ⟨u, huH, hbad⟩ := hH_all_good
    obtain ⟨huU, _, u1, hu1U, hwu1, _, hru1⟩ := Finset.mem_filter.mp huH
    obtain ⟨D, huD, hDsub, hDconn, hDnbr, hD_deg2⟩ := hcomp_of u huU
    have hDH : D ⊆ H := by
      intro v hvD; have hvU := hDsub hvD
      obtain ⟨W⟩ := hDconn.preconnected ⟨u, huD⟩ ⟨v, hvD⟩
      let homU : G.induce (D : Set (Fin n)) →g GU := ⟨fun z => ⟨z.1, hDsub z.2⟩, fun h => h⟩
      exact Finset.mem_filter.mpr ⟨hvU, hvU, u1, hu1U, hwu1, hu1U, hru1.trans (W.map homU).reachable⟩
    have hu1D : u1 ∈ D := by
      obtain ⟨W⟩ := hru1.symm
      have hwalk : ∀ {p q : {v : Fin n // v ∈ U}} (P : GU.Walk p q), p.1 ∈ D → q.1 ∈ D := by
        intro p q P; induction P with
        | nil => exact id
        | @cons p1 p2 _ h12 _ ih =>
          intro hp1; apply ih
          rcases hDnbr p1.1 hp1 p2.1 h12 with hD | h1 | h2
          · exact hD
          · exact ((Finset.mem_sdiff.mp p2.2).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h1))).elim
          · exact ((Finset.mem_sdiff.mp p2.2).2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mp h2).2))).elim
      exact hwalk W huD
    rcases comp_properties G col hn4 hIH hcol x y hxy hnadj hG2c k hk hdeg Q1 Q2
        ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩
        hNxQ1 hNyQ1 hs_le D ⟨u, huD⟩ hDsub hDconn hDnbr with hdone | ⟨_, _, hM2, hEB⟩
    · exact hdone
    · obtain ⟨B_int, b, h1, h2, h3, h4, h5, h6, h7⟩ :=
        hbad D huD hDH hDconn hDnbr hD_deg2 ⟨u1, hu1D, hwu1⟩ hM2
      obtain ⟨a, ha, q, hq, hadj⟩ := hEB B_int b h1 h2 h3 h4 h5 h6
      exact (h7 a ha q hq hadj).elim

end Erdos556BipGHLMH2

open SimpleGraph Finset Erdos556BipGHLMH2 in
open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro n G col hn4 hIH hcol x y hxy hnadj hdxdy hG2c k hk hdeg Q1 Q2 hQ hyQ
  obtain ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ := hQ
  set s := Q2.card - 1
  have hs1 : 1 ≤ s := by omega
  -- Step 1: `N_G(x) = N_G(y) = Q1`.
  have hQ1_sub_Nx : Q1 ⊆ Finset.univ.filter fun w => G.Adj x w := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_adj w hw x hxQ2).symm⟩
  have hQ1_le_dx : Q1.card ≤ (Finset.univ.filter fun w => G.Adj x w).card := Finset.card_le_card hQ1_sub_Nx
  have hNy_sub_Q1 : (Finset.univ.filter fun w => G.Adj y w) ⊆ Q1 := by
    by_cases hy_touch_Q2 : ∃ w ∈ Q2, G.Adj y w
    · exfalso
      obtain ⟨w0, hw0Q2, hyw0⟩ := hy_touch_Q2
      have hcol_y : col y = !col x := by
        have h := hcol y w0 hyw0; rw [hQ2_col w0 hw0Q2] at h
        cases hc : col x <;> cases hyc : col y <;> simp [hc, hyc] at h ⊢
      have hsub : (Finset.univ.filter fun w => G.Adj y w) ⊆ Q2.erase x := by
        intro w hw; have hadj := (Finset.mem_filter.mp hw).2
        rcases hyQ w hadj with h1 | h2
        · exact (hcol y w hadj (hcol_y.trans (hQ1_col w h1).symm)).elim
        · exact Finset.mem_erase.mpr ⟨fun h => hnadj (h ▸ hadj.symm), h2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxQ2] at hle; omega
    · push_neg at hy_touch_Q2
      intro w hw; have hadj := (Finset.mem_filter.mp hw).2
      exact (hyQ w hadj).resolve_right (fun h => hy_touch_Q2 w h hadj)
  have hdy_le_Q1 : (Finset.univ.filter fun w => G.Adj y w).card ≤ Q1.card := Finset.card_le_card hNy_sub_Q1
  have hNx_eq : Finset.univ.filter (fun w => G.Adj x w) = Q1 :=
    (Finset.eq_of_subset_of_card_le hQ1_sub_Nx (by omega)).symm
  have hNy_eq : Finset.univ.filter (fun w => G.Adj y w) = Q1 :=
    Finset.eq_of_subset_of_card_le hNy_sub_Q1 (by omega)
  have hNxQ1 : ∀ w, G.Adj x w ↔ w ∈ Q1 := fun w => by
    rw [← hNx_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hNyQ1 : ∀ w, G.Adj y w ↔ w ∈ Q1 := fun w => by
    rw [← hNy_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- Step 2: If `s >= k - 1`, `G[Q1 ∪ Q2 ∪ {y}]` directly yields `k` paths of lengths `2, 4, ..., 2*k`.
  by_cases hs_big : k - 1 ≤ s
  · refine ⟨2, le_refl 2, fun j hj => ?_⟩
    have hdisj_y : Disjoint Q1 (insert y Q2) := by
      rw [Finset.disjoint_insert_right]; exact ⟨hyQ1, hdisjQ⟩
    have hcard_y : (insert y Q2).card = Q2.card + 1 := Finset.card_insert_of_notMem hyQ2
    obtain ⟨P, hPp, hPl, _⟩ := complete_bip_paths_even G Q1 (insert y Q2) hdisj_y
      (fun a ha b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hbQ2
        · exact ((hNyQ1 a).mpr ha).symm
        · exact hQ_adj a ha b hbQ2)
      x y (Finset.mem_insert_of_mem hxQ2) (Finset.mem_insert_self _ _) hxy
      (j + 1) (by omega) (by omega) (by rw [hcard_y]; omega)
    exact ⟨P, hPp, by omega⟩
  -- Now `s <= k - 2`, hence `k >= 3`!
  have hs_le : s ≤ k - 2 := by omega
  have hk3 : 3 ≤ k := by omega
  let U : Finset (Fin n) := Finset.univ \ (Q1 ∪ Q2 ∪ {y})
  have hU_ne : U.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    obtain ⟨q0, hq0Q1⟩ := Finset.card_pos.mp (by omega : 0 < Q1.card)
    have hq0x : q0 ≠ x := fun h => Finset.disjoint_left.mp hdisjQ hq0Q1 (h ▸ hxQ2)
    have hq0y : q0 ≠ y := fun h => hyQ1 (h ▸ hq0Q1)
    have hdq0 := hdeg q0 hq0x hq0y
    have hsub : (Finset.univ.filter fun w => G.Adj q0 w) ⊆ insert y Q2 := by
      intro w hw; have hadj := (Finset.mem_filter.mp hw).2
      have hw_in : w ∈ Q1 ∪ Q2 ∪ {y} := by
        by_contra hnot; have : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [h0] at this; exact Finset.notMem_empty w this
      rcases Finset.mem_union.mp hw_in with h12 | hyw
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (hcol q0 w hadj ((hQ1_col q0 hq0Q1).trans (hQ1_col w h1).symm)).elim
        · exact Finset.mem_insert_of_mem h2
      · exact Finset.mem_singleton.mp hyw ▸ Finset.mem_insert_self _ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hyQ2] at hle; omega
  let GU := G.induce (U : Set (Fin n))
  -- Helper: extract the component `compOf u` of `GU` containing `u ∈ U`, with all `comp_properties`.
  have hcomp_of : ∀ u ∈ U, ∃ D : Finset (Fin n), u ∈ D ∧ D ⊆ U ∧
      (G.induce (D : Set (Fin n))).Connected ∧
      (∀ v ∈ D, ∀ w : Fin n, G.Adj v w → w ∈ D ∨ w ∈ Q1 ∨ w ∈ Q2.erase x) ∧
      (∀ v ∈ D, 2 ≤ (D.filter fun w => G.Adj v w).card) := by
    intro u huU
    let D : Finset (Fin n) := U.filter fun v => ∃ hv : v ∈ U, GU.Reachable ⟨u, huU⟩ ⟨v, hv⟩
    have huD : u ∈ D := Finset.mem_filter.mpr ⟨huU, huU, SimpleGraph.Reachable.refl _⟩
    have hDsub : D ⊆ U := Finset.filter_subset _ _
    have hDnbr : ∀ v ∈ D, ∀ w : Fin n, G.Adj v w → w ∈ D ∨ w ∈ Q1 ∨ w ∈ Q2.erase x := by
      intro v hv w hadj
      by_cases hwU : w ∈ U
      · left; obtain ⟨_, hvU, hrv⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hwU, hwU, hrv.trans (SimpleGraph.Adj.reachable (show GU.Adj ⟨v, hvU⟩ ⟨w, hwU⟩ from hadj))⟩
      · have hw_in : w ∈ Q1 ∪ Q2 ∪ {y} := by
          by_contra hnot; exact hwU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        rcases Finset.mem_union.mp hw_in with h12 | hyw
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Or.inr (Or.inl h1)
          · by_cases hwx : w = x
            · exfalso
              have hvQ1 : v ∈ Q1 := (hNxQ1 v).mp (hwx ▸ hadj.symm)
              exact (Finset.mem_sdiff.mp (hDsub hv)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hvQ1))
            · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hwx, h2⟩))
        · exfalso
          have hwy : w = y := Finset.mem_singleton.mp hyw
          have hvQ1 : v ∈ Q1 := (hNyQ1 v).mp (hwy ▸ hadj.symm)
          exact (Finset.mem_sdiff.mp (hDsub hv)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hvQ1))
    have hDconn : (G.induce (D : Set (Fin n))).Connected := by
      haveI : Nonempty {v : Fin n // v ∈ D} := ⟨⟨u, huD⟩⟩
      have hto : ∀ v : {w : Fin n // w ∈ D}, (G.induce (D : Set (Fin n))).Reachable ⟨u, huD⟩ v := by
        intro v; obtain ⟨_, _, hrv⟩ := Finset.mem_filter.mp v.2
        obtain ⟨W⟩ := hrv
        have hlift : ∀ {p q : {w : Fin n // w ∈ U}} (P : GU.Walk p q) (hp : p.1 ∈ D) (hq : q.1 ∈ D),
            (G.induce (D : Set (Fin n))).Reachable ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
          intro p q P
          induction P with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | @cons p1 p2 _ h12 _ ih =>
            intro hp1 hq
            have hp2D : p2.1 ∈ D := by
              rcases hDnbr p1.1 hp1 p2.1 h12 with hD | h1 | h2
              · exact hD
              · exact ((Finset.mem_sdiff.mp p2.2).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h1))).elim
              · exact ((Finset.mem_sdiff.mp p2.2).2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mp h2).2))).elim
            exact (SimpleGraph.Adj.reachable (show (G.induce (D : Set (Fin n))).Adj
              ⟨p1.1, hp1⟩ ⟨p2.1, hp2D⟩ from h12)).trans (ih hp2D hq)
        exact hlift W huD v.2
      exact SimpleGraph.Connected.mk fun a b => (hto a).symm.trans (hto b)
    have hD_deg2 : ∀ v ∈ D, 2 ≤ (D.filter fun w => G.Adj v w).card := by
      intro v hv
      have hvU := hDsub hv
      have hvQ1 : v ∉ Q1 := fun h => (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hvQ2 : v ∉ Q2 := fun h => (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hvy : v ≠ y := fun h => (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      have hvx : v ≠ x := fun h => hvQ2 (h ▸ hxQ2)
      have hdv := hdeg v hvx hvy
      have hmax := hQ_max v hvQ1 hvQ2 hvy
      by_cases hcv : col v = col x
      · have hsub : (Finset.univ.filter fun w => G.Adj v w) ⊆
            (D.filter fun w => G.Adj v w) ∪ (Q1.filter fun w => G.Adj v w) := by
          intro w hw; have hadj := (Finset.mem_filter.mp hw).2
          rcases hDnbr v hv w hadj with hD | h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, hadj⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, hadj⟩)
          · exact (hcol v w hadj (hcv.trans (hQ2_col w (Finset.mem_erase.mp h2).2).symm)).elim
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _); omega
      · have hsub : (Finset.univ.filter fun w => G.Adj v w) ⊆
            (D.filter fun w => G.Adj v w) ∪ (Q2.filter fun w => G.Adj v w) := by
          intro w hw; have hadj := (Finset.mem_filter.mp hw).2
          rcases hDnbr v hv w hadj with hD | h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, hadj⟩)
          · exfalso; have h1c : col v = !col x := by cases hc : col x <;> cases hv' : col v <;> simp [hc, hv'] at hcv ⊢
            exact hcol v w hadj (h1c.trans (hQ1_col w h1).symm)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp h2).2, hadj⟩)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _); omega
    exact ⟨D, huD, hDsub, hDconn, hDnbr, hD_deg2⟩
  -- Step 3: Claim `|Q1| = s + 1` (if `|Q1| >= s + 2`, apply `G_5` on any component `D` of `GU`).
  by_cases hQ1_big : s + 2 ≤ Q1.card
  · obtain ⟨u0, hu0U⟩ := hU_ne
    obtain ⟨D, hu0D, hDsub, hDconn, hDnbr, hD_deg2⟩ := hcomp_of u0 hu0U
    rcases comp_properties G col hn4 hIH hcol x y hxy hnadj hG2c k hk hdeg Q1 Q2
        ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩
        hNxQ1 hNyQ1 hs_le D ⟨u0, hu0D⟩ hDsub hDconn hDnbr with hdone | ⟨_, _, hM2, hEB⟩
    · exact hdone
    · obtain ⟨d1, hd1D, d2, hd2D, q1, hq1Q1, q2, hq2Q1, hd12, hq12, hd1q1, hd2q2⟩ := hM2
      have hD_notQ1 : Disjoint Q1 D := by
        rw [Finset.disjoint_left]; intro w hwQ hwD
        exact (Finset.mem_sdiff.mp (hDsub hwD)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hwQ))
      have hD_notQ2 : Disjoint Q2 D := by
        rw [Finset.disjoint_left]; intro w hwQ hwD
        exact (Finset.mem_sdiff.mp (hDsub hwD)).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hwQ))
      have hy_notD : y ∉ D := fun h => (Finset.mem_sdiff.mp (hDsub h)).2 (Finset.mem_union_right _ (Finset.mem_singleton_self y))
      let S5 := (Q1.filter fun q => ∃ d ∈ D, G.Adj d q).erase q1
      have hq2S5 : q2 ∈ S5 := Finset.mem_erase.mpr ⟨hq12.symm, Finset.mem_filter.mpr ⟨hq2Q1, d2, hd2D, hd2q2⟩⟩
      let T5 := insert q1 D
      have hq1_notD : q1 ∉ D := Finset.disjoint_left.mp hD_notQ1 hq1Q1
      have hdisj_S5T5 : Disjoint S5 T5 := by
        rw [Finset.disjoint_left]; intro w hwS hwT
        rcases Finset.mem_insert.mp hwT with rfl | hwD
        · exact (Finset.mem_erase.mp hwS).1 rfl
        · exact Finset.disjoint_left.mp hD_notQ1 (Finset.mem_filter.mp (Finset.mem_erase.mp hwS).2).1 hwD
      let G5 := monoContract G S5 T5
      let q1' : {v : Fin n // v ∈ T5} := ⟨q1, Finset.mem_insert_self _ _⟩
      let G5e := G5 ⊔ SimpleGraph.fromEdgeSet {s((none : Option {v : Fin n // v ∈ T5}), some q1')}
      have hG5_2c : G5e.Connected ∧ ∀ z : Option {v : Fin n // v ∈ T5}, (G5e.induce {w | w ≠ z}).Connected := by
        have hD_reach : ∀ a b : {w : Fin n // w ∈ T5}, a.1 ∈ D → b.1 ∈ D →
            ∃ W : G5.Walk (some a) (some b), none ∉ W.support ∧ some q1' ∉ W.support := by
          intro a b ha hb
          obtain ⟨W⟩ := hDconn.preconnected ⟨a.1, ha⟩ ⟨b.1, hb⟩
          have hlift : ∀ {p q : {w : Fin n // w ∈ D}} (P : (G.induce (D : Set (Fin n))).Walk p q),
              ∃ W' : G5.Walk (some ⟨p.1, Finset.mem_insert_of_mem p.2⟩) (some ⟨q.1, Finset.mem_insert_of_mem q.2⟩),
                none ∉ W'.support ∧ some q1' ∉ W'.support := by
            intro p q P
            induction P with
            | @nil u =>
              refine ⟨SimpleGraph.Walk.nil, by simp, ?_⟩
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
              intro heq; exact hq1_notD (by have hv : q1 = u.1 := congrArg Subtype.val (Option.some.inj heq); rw [hv]; exact u.2)
            | @cons p1 p2 _ h12 _ ih =>
              obtain ⟨W', h1, h2⟩ := ih
              have h12G5 : G5.Adj (some ⟨p1.1, Finset.mem_insert_of_mem p1.2⟩) (some ⟨p2.1, Finset.mem_insert_of_mem p2.2⟩) := h12
              refine ⟨SimpleGraph.Walk.cons h12G5 W', ?_, ?_⟩
              · rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg; exact ⟨by simp, h1⟩
              · rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg
                exact ⟨fun heq => hq1_notD (by have hv : q1 = p1.1 := congrArg Subtype.val (Option.some.inj heq); rw [hv]; exact p1.2), h2⟩
          exact hlift W
        have hconn : G5e.Connected := by
          haveI : Nonempty (Option {v : Fin n // v ∈ T5}) := ⟨none⟩
          have hto : ∀ z : Option {v : Fin n // v ∈ T5}, G5e.Reachable z (some q1') := by
            intro z; cases z with
            | none => exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
            | some w =>
              rcases Finset.mem_insert.mp w.2 with hw | hwD
              · exact (congrArg some (Subtype.ext hw) : some w = some q1') ▸ SimpleGraph.Reachable.refl _
              · obtain ⟨W, _, _⟩ := hD_reach w ⟨d1, Finset.mem_insert_of_mem hd1D⟩ hwD hd1D
                exact (W.map (SimpleGraph.Hom.ofLE le_sup_left)).reachable.trans
                  (SimpleGraph.Adj.reachable (Or.inl hd1q1))
          exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
        refine ⟨hconn, fun z => ?_⟩
        cases z with
        | none =>
          haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T5} | w ≠ none}) := ⟨⟨some q1', by simp⟩⟩
          have hto : ∀ a : {w : Option {v : Fin n // v ∈ T5} // w ≠ none},
              (G5e.induce {w | w ≠ none}).Reachable a ⟨some q1', by simp⟩ := by
            intro a; cases ha : a.1 with
            | none => exact (a.2 ha).elim
            | some w =>
              rcases Finset.mem_insert.mp w.2 with hwq | hwD
              · have : a = ⟨some q1', by simp⟩ := Subtype.ext (ha.trans (congrArg some (Subtype.ext hwq)))
                rw [this]
              · obtain ⟨W, hno, _⟩ := hD_reach w ⟨d1, Finset.mem_insert_of_mem hd1D⟩ hwD hd1D
                have haux : ∀ {p q : Option {v : Fin n // v ∈ T5}} (P : G5.Walk p q)
                    (hp : p ≠ none) (hq : q ≠ none), none ∉ P.support →
                    (G5e.induce {w | w ≠ none}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
                  intro p q P
                  induction P with
                  | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
                  | @cons p1 p2 _ h12 rest ih =>
                    intro hp1 hp3 hnoP
                    have hp2 : p2 ≠ none := fun h => hnoP (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support rest))
                    exact (SimpleGraph.Adj.reachable (show (G5e.induce {w | w ≠ none}).Adj ⟨p1, hp1⟩ ⟨p2, hp2⟩ from Or.inl h12)).trans
                      (ih hp2 hp3 (fun hm => hnoP (List.mem_cons_of_mem _ hm)))
                have ha_eq : a = ⟨some w, by simp⟩ := Subtype.ext ha
                rw [ha_eq]
                exact (haux W (by simp) (by simp) hno).trans
                  (SimpleGraph.Adj.reachable (show (G5e.induce {w | w ≠ none}).Adj
                    ⟨some ⟨d1, Finset.mem_insert_of_mem hd1D⟩, by simp⟩ ⟨some q1', by simp⟩ from Or.inl hd1q1))
          exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
        | some z0 =>
          by_cases hzq : z0 = q1'
          · subst hzq
            haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T5} | w ≠ some q1'}) := ⟨⟨none, by simp⟩⟩
            have hto : ∀ a : {w : Option {v : Fin n // v ∈ T5} // w ≠ some q1'},
                (G5e.induce {w | w ≠ some q1'}).Reachable a ⟨none, by simp⟩ := by
              intro a; cases ha : a.1 with
              | none => have : a = ⟨none, by simp⟩ := Subtype.ext ha; rw [this]
              | some w =>
                have hwD : w.1 ∈ D := (Finset.mem_insert.mp w.2).resolve_left
                  (fun h => a.2 (ha.trans (congrArg some (Subtype.ext h))))
                obtain ⟨W, _, hnoq⟩ := hD_reach w ⟨d2, Finset.mem_insert_of_mem hd2D⟩ hwD hd2D
                have haux : ∀ {p q : Option {v : Fin n // v ∈ T5}} (P : G5.Walk p q)
                    (hp : p ≠ some q1') (hq : q ≠ some q1'), some q1' ∉ P.support →
                    (G5e.induce {w | w ≠ some q1'}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
                  intro p q P
                  induction P with
                  | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
                  | @cons p1 p2 _ h12 rest ih =>
                    intro hp1 hp3 hnoP
                    have hp2 : p2 ≠ some q1' := fun h => hnoP (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support rest))
                    exact (SimpleGraph.Adj.reachable (show (G5e.induce {w | w ≠ some q1'}).Adj ⟨p1, hp1⟩ ⟨p2, hp2⟩ from Or.inl h12)).trans
                      (ih hp2 hp3 (fun hm => hnoP (List.mem_cons_of_mem _ hm)))
                have hd2_ne : some ⟨d2, Finset.mem_insert_of_mem hd2D⟩ ≠ some q1' := fun h =>
                  hq1_notD (by have hv : d2 = q1 := congrArg Subtype.val (Option.some.inj h); rwa [← hv])
                have ha_eq : a = ⟨some w, fun h => hq1_notD (by have hv : w.1 = q1 := congrArg Subtype.val (Option.some.inj h); rwa [← hv])⟩ := Subtype.ext ha
                rw [ha_eq]
                exact (haux W _ hd2_ne hnoq).trans
                  (SimpleGraph.Adj.reachable (show (G5e.induce {w | w ≠ some q1'}).Adj
                    ⟨some ⟨d2, Finset.mem_insert_of_mem hd2D⟩, hd2_ne⟩ ⟨none, by simp⟩ from Or.inl ⟨q2, hq2S5, hd2q2⟩))
            exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
          · have hzD : z0.1 ∈ D := (Finset.mem_insert.mp z0.2).resolve_left (fun h => hzq (Subtype.ext h))
            haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T5} | w ≠ some z0}) := ⟨⟨none, by simp⟩⟩
            have hto : ∀ a : {w : Option {v : Fin n // v ∈ T5} // w ≠ some z0},
                (G5e.induce {w | w ≠ some z0}).Reachable a ⟨none, by simp⟩ := by
              intro a; cases ha : a.1 with
              | none => have : a = ⟨none, by simp⟩ := Subtype.ext ha; rw [this]
              | some w =>
                by_cases hwq : w = q1'
                · have ha_eq : a = ⟨some q1', fun h => hzq (Option.some.inj h).symm⟩ := Subtype.ext (ha.trans (congrArg some hwq))
                  rw [ha_eq]
                  exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
                · have hwD : w.1 ∈ D := (Finset.mem_insert.mp w.2).resolve_left (fun h => hwq (Subtype.ext h))
                  have hwz : w.1 ≠ z0.1 := fun h => a.2 (ha.trans (congrArg some (Subtype.ext h)))
                  obtain ⟨d, hdD, hdz, q, hqQ1, hdq, hreach⟩ :=
                    comp_minus_z_reaches_Q1 G D Q1 hDconn hD_deg2 ⟨d1, hd1D, d2, hd2D, q1, hq1Q1, q2, hq2Q1, hd12, hq12, hd1q1, hd2q2⟩
                      hEB z0.1 w.1 hzD hwD hwz
                  let homZ : ((G.induce (D : Set (Fin n))).induce {v | v ≠ ⟨z0.1, hzD⟩}) →g
                      (G5e.induce {v | v ≠ some z0}) :=
                    ⟨fun u => ⟨some ⟨u.1.1, Finset.mem_insert_of_mem u.1.2⟩,
                      fun h => u.2 (Subtype.ext (show u.1.1 = z0.1 from congrArg Subtype.val (Option.some.inj h)))⟩, fun h => Or.inl h⟩
                  obtain ⟨W⟩ := hreach
                  have ha_eq : a = homZ ⟨⟨w.1, hwD⟩, fun h => hwz (congrArg (fun p : {v : Fin n // v ∈ D} => p.1) h)⟩ :=
                    Subtype.ext (ha.trans (congrArg some (Subtype.ext rfl)))
                  rw [ha_eq]
                  have h1 := (W.map homZ).reachable
                  by_cases hqq1 : q = q1
                  · have hadj1 : (G5e.induce {v | v ≠ some z0}).Adj
                        (homZ ⟨⟨d, hdD⟩, fun h => hdz (congrArg (fun p : {v : Fin n // v ∈ D} => p.1) h)⟩)
                        ⟨some q1', fun h => hzq (Option.some.inj h).symm⟩ :=
                      Or.inl (by change G.Adj d q1; rw [← hqq1]; exact hdq)
                    have hadj2 : (G5e.induce {v | v ≠ some z0}).Adj
                        ⟨some q1', fun h => hzq (Option.some.inj h).symm⟩ ⟨none, by simp⟩ :=
                      Or.inr (by simp [SimpleGraph.fromEdgeSet_adj])
                    exact h1.trans ((SimpleGraph.Adj.reachable hadj1).trans (SimpleGraph.Adj.reachable hadj2))
                  · have hqS5 : q ∈ S5 := Finset.mem_erase.mpr ⟨hqq1, Finset.mem_filter.mpr ⟨hqQ1, d, hdD, hdq⟩⟩
                    exact h1.trans (SimpleGraph.Adj.reachable (Or.inl ⟨q, hqS5, hdq⟩))
            exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
      have hG5_col := monoContract_bipartite G col hcol S5 T5 (!col x)
        (fun w hw => hQ1_col w (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1)
      have hG5_edges := monoContract_edges_le G S5 T5 hdisj_S5T5
      have hG5_deg : ∀ v : Option {w : Fin n // w ∈ T5}, v ≠ none → v ≠ some q1' →
          (k - s) + 1 ≤ (Finset.univ.filter fun w => G5.Adj v w).card := by
        intro v hvn hvq; cases v with
        | none => exact (hvn rfl).elim
        | some v0 =>
          have hvD : v0.1 ∈ D := (Finset.mem_insert.mp v0.2).resolve_left (fun h => hvq (congrArg some (Subtype.ext h)))
          have hvQ1 : v0.1 ∉ Q1 := Finset.disjoint_right.mp hD_notQ1 hvD
          have hvQ2 : v0.1 ∉ Q2 := Finset.disjoint_right.mp hD_notQ2 hvD
          have hvy : v0.1 ≠ y := fun h => hy_notD (h ▸ hvD)
          have hvx : v0.1 ≠ x := fun h => hvQ2 (h ▸ hxQ2)
          have hdv := hdeg v0.1 hvx hvy
          have hmax := hQ_max v0.1 hvQ1 hvQ2 hvy
          by_cases hcv : col v0.1 = col x
          · have hge := monoContract_deg_ge hdisj_S5T5 v0 ∅ (s + 1) s
              (fun w hadj => by
                rcases hDnbr v0.1 hvD w hadj with hD | h1 | h2
                · exact Or.inl (Finset.mem_insert_of_mem hD)
                · by_cases hwq : w = q1
                  · exact Or.inl (hwq ▸ Finset.mem_insert_self _ _)
                  · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hwq, Finset.mem_filter.mpr ⟨h1, v0.1, hvD, hadj⟩⟩))
                · exact (hcol v0.1 w hadj (hcv.trans (hQ2_col w (Finset.mem_erase.mp h2).2).symm)).elim)
              (fun A hA => by
                have hsub : A ⊆ Q1.filter fun w => G.Adj v0.1 w := fun w hw =>
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp (hA w hw).1).2).1, (hA w hw).2⟩
                exact le_trans (Finset.card_le_card hsub) (by omega))
              (by simp)
            dsimp only [G5] at hge ⊢; omega
          · have hcol_v : col v0.1 = !col x := by cases hc : col x <;> cases hv' : col v0.1 <;> simp [hc, hv'] at hcv ⊢
            have hge := monoContract_deg_ge hdisj_S5T5 v0 (Q2.filter fun w => G.Adj v0.1 w) 0 s
              (fun w hadj => by
                rcases hDnbr v0.1 hvD w hadj with hD | h1 | h2
                · exact Or.inl (Finset.mem_insert_of_mem hD)
                · exact (hcol v0.1 w hadj (hcol_v.trans (hQ1_col w h1).symm)).elim
                · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp h2).2, hadj⟩)))
              (fun A hA => by
                have h0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
                  hcol v0.1 w (hA w hw).2 (hcol_v.trans (hQ1_col w (Finset.mem_filter.mp (Finset.mem_erase.mp (hA w hw).1).2).1).symm)
                rw [h0]; simp)
              (by have := hmax.2; omega)
            dsimp only [G5] at hge ⊢; omega
      have hD_card_ge3 : 3 ≤ D.card := by
        have h2 := hD_deg2 u0 hu0D
        have hnot : u0 ∉ D.filter fun w => G.Adj u0 w := fun h => G.loopless.irrefl u0 (Finset.mem_filter.mp h).2
        have hsub : insert u0 (D.filter fun w => G.Adj u0 w) ⊆ D := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | h
          · exact hu0D
          · exact (Finset.mem_filter.mp h).1
        have hle := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hnot] at hle; omega
      have hD_lt : D.card + 2 < n := by
        have hQ12y : (Q1 ∪ Q2 ∪ {y}).card = Q1.card + Q2.card + 1 := by
          have hdisj1 : Disjoint (Q1 ∪ Q2) {y} := by rw [Finset.disjoint_singleton_right]; simp [hyQ1, hyQ2]
          rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisjQ, Finset.card_singleton]
        have hdiff : U.card = n - (Q1.card + Q2.card + 1) := by
          dsimp only [U]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hQ12y]
        have hle := Finset.card_le_card hDsub; omega
      have hcardG5 : Fintype.card (Option {v : Fin n // v ∈ T5}) = D.card + 2 := by
        rw [Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hq1_notD]
      obtain ⟨ℓ5, hℓ5, hP5⟩ := bipGHLM_of_fintype hIH G5 (fun | none => !col x | some a => col a.1)
        (by rw [hcardG5]; omega)
        (by rw [hcardG5]; exact le_trans (Nat.add_le_add (show D.card + 2 ≤ n - 1 by omega) hG5_edges) (by omega))
        hG5_col none (some q1') (by simp)
        hG5_2c (k - s) (by omega) hG5_deg
      refine concat_consecutive k (k - s) (s + 1) (ℓ5 + 1) 1 (by omega) (by omega) (by omega) (by omega) ?_
      intro i hi
      obtain ⟨P, hPp, hPl⟩ := hP5 i hi
      obtain ⟨p, hpS5, Qp, hQpp, hQpl, hQps⟩ := lift_monoContract_path hdisj_S5T5 P hPp
      have hpQ1 : p ∈ Q1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hpS5).2).1
      have hpq1 : p ≠ q1 := (Finset.mem_erase.mp hpS5).1
      have hy_notQ : y ∉ Qp.support := by
        intro hm; rcases hQps y hm with rfl | hT5
        · exact hyQ1 hpQ1
        · rcases Finset.mem_insert.mp hT5 with h | hD
          · exact hyQ1 (h ▸ hq1Q1)
          · exact hy_notD hD
      let Tail : G.Walk q1 y := SimpleGraph.Walk.cons ((hNyQ1 q1).mpr hq1Q1).symm SimpleGraph.Walk.nil
      have hq1y : q1 ≠ y := fun h => hyQ1 (h ▸ hq1Q1)
      have hTail_p : Tail.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hq1y])
      have hdisj_QT : ∀ w ∈ Qp.support, w ∈ Tail.support → w = q1 := by
        intro w hwQ hwT
        simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hwT
        rcases hwT with h | h
        · exact h
        · exact (hy_notQ (h ▸ hwQ)).elim
      refine ⟨p, Qp.append Tail, append_isPath_of_disj Qp Tail hQpp hTail_p hdisj_QT,
        by simp [Tail, SimpleGraph.Walk.length_append, hQpl, hPl]; omega, fun j hj => ?_⟩
      have hQ1e : j + 1 ≤ (Q1.erase q1).card := by rw [Finset.card_erase_of_mem hq1Q1]; omega
      obtain ⟨R, hRp, hRl, hRs⟩ := complete_bip_paths_odd G (Q1.erase q1) Q2
        (Disjoint.mono_left (Finset.erase_subset _ _) hdisjQ)
        (fun a ha b hb => hQ_adj a (Finset.mem_erase.mp ha).2 b hb)
        x p hxQ2 (Finset.mem_erase.mpr ⟨hpq1, hpQ1⟩) (j + 1) (by omega) hQ1e (by omega)
      refine ⟨R, hRp, by omega, fun w hwR hwP => ?_⟩
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qp Tail ▸ hwP) with hQ | hT
      · rcases hQps w hQ with rfl | hT5
        · rfl
        · exfalso; rcases hRs w hwR with h1 | h2
          · rcases Finset.mem_insert.mp hT5 with rfl | hD
            · exact (Finset.mem_erase.mp h1).1 rfl
            · exact Finset.disjoint_left.mp hD_notQ1 (Finset.mem_erase.mp h1).2 hD
          · rcases Finset.mem_insert.mp hT5 with rfl | hD
            · exact Finset.disjoint_left.mp hdisjQ hq1Q1 h2
            · exact Finset.disjoint_left.mp hD_notQ2 h2 hD
      · exfalso
        have hwT : w ∈ Tail.support := List.mem_of_mem_tail hT
        simp only [Tail, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hwT
        rcases hwT with h | h
        · rw [h] at hwR; rcases hRs q1 hwR with h1 | h2
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact Finset.disjoint_left.mp hdisjQ hq1Q1 h2
        · rw [h] at hwR; rcases hRs y hwR with h1 | h2
          · exact hyQ1 (Finset.mem_erase.mp h1).2
          · exact hyQ2 h2
  -- Now `|Q1| = s + 1`!
  have hQ1_eq : Q1.card = s + 1 := by omega
  -- Step 4: Handle `s = 1` directly on `G - {x, y}` with endpoints `Q1 = {u, v}`.
  by_cases hs_one : s = 1
  · have hQ1_2 : Q1.card = 2 := by omega
    obtain ⟨u, v, huv, hQ1uv⟩ := Finset.card_eq_two.mp hQ1_2
    have huQ1 : u ∈ Q1 := hQ1uv ▸ Finset.mem_insert_self _ _
    have hvQ1 : v ∈ Q1 := hQ1uv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    let V0 : Finset (Fin n) := (Finset.univ.erase x).erase y
    have hV0_card : V0.card = n - 2 := by
      have hy_in : y ∈ (Finset.univ : Finset (Fin n)).erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩
      dsimp only [V0]
      rw [Finset.card_erase_of_mem hy_in, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hn_ge5 : 5 ≤ n := by
      obtain ⟨z0, hz0U⟩ := hU_ne
      have hQ12y : (Q1 ∪ Q2 ∪ {y}).card = Q1.card + Q2.card + 1 := by
        have hdisj1 : Disjoint (Q1 ∪ Q2) {y} := by rw [Finset.disjoint_singleton_right]; simp [hyQ1, hyQ2]
        rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisjQ, Finset.card_singleton]
      have hdiff : U.card = n - (Q1.card + Q2.card + 1) := by
        dsimp only [U]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hQ12y]
      have hpos : 0 < U.card := Finset.card_pos.mpr ⟨z0, hz0U⟩
      omega
    have huV0 : u ∈ V0 := Finset.mem_erase.mpr ⟨fun h => hyQ1 (h ▸ huQ1),
      Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisjQ huQ1 (h ▸ hxQ2), Finset.mem_univ _⟩⟩
    have hvV0 : v ∈ V0 := Finset.mem_erase.mpr ⟨fun h => hyQ1 (h ▸ hvQ1),
      Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisjQ hvQ1 (h ▸ hxQ2), Finset.mem_univ _⟩⟩
    let G0 := G.induce (V0 : Set (Fin n))
    let u' : {w : Fin n // w ∈ V0} := ⟨u, huV0⟩
    let v' : {w : Fin n // w ∈ V0} := ⟨v, hvV0⟩
    have huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
    let G0e := G0 ⊔ SimpleGraph.fromEdgeSet {s(u', v')}
    -- Any walk in `G - z` (`z ∈ V0`) between vertices of `V0 \ {z}` maps to a walk in `G0e - z`
    -- by shortcutting any visit to `x` or `y` (whose ONLY neighbors are `{u, v}`) via edge `s(u', v')`!
    have hshortcut : ∀ (z : {w : Fin n // w ∈ V0}) (a b : {w : Fin n // w ∈ V0})
        (haz : a ≠ z) (hbz : b ≠ z), (G0e.induce {w | w ≠ z}).Reachable ⟨a, haz⟩ ⟨b, hbz⟩ := by
      intro z a b haz hbz
      have haz' : a.1 ≠ z.1 := fun h => haz (Subtype.ext h)
      have hbz' : b.1 ≠ z.1 := fun h => hbz (Subtype.ext h)
      obtain ⟨W⟩ := (hG2c.2 z.1).preconnected ⟨a.1, haz'⟩ ⟨b.1, hbz'⟩
      have hwalk_len : ∀ m : ℕ, ∀ {p q : {w : Fin n // w ≠ z.1}} (P : (G.induce {w | w ≠ z.1}).Walk p q)
          (hp : p.1 ∈ V0) (hq : q.1 ∈ V0), P.length ≤ m →
          (G0e.induce {w | w ≠ z}).Reachable
            ⟨⟨p.1, hp⟩, fun h => p.2 (congrArg Subtype.val h)⟩
            ⟨⟨q.1, hq⟩, fun h => q.2 (congrArg Subtype.val h)⟩ := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro p q P
          cases P with
          | nil => intro hp hq _; exact SimpleGraph.Reachable.refl _
          | @cons _ p2 _ h12 rest =>
            intro hp1 hq hlen
            by_cases hp2V : p2.1 ∈ V0
            · have hstep : (G0e.induce {w | w ≠ z}).Adj
                  ⟨⟨p.1, hp1⟩, fun h => p.2 (congrArg Subtype.val h)⟩
                  ⟨⟨p2.1, hp2V⟩, fun h => p2.2 (congrArg Subtype.val h)⟩ := Or.inl h12
              exact (SimpleGraph.Adj.reachable hstep).trans
                (ih rest.length (by simp at hlen; omega) rest hp2V hq (le_refl _))
            · -- `p2 ∈ {x, y}`: so `p ∈ Q1 = {u, v}` and `rest` MUST step to `p4 ∈ Q1 = {u, v}`!
              have hp2xy : p2.1 = x ∨ p2.1 = y := by
                by_contra hnot; push_neg at hnot
                exact hp2V (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ _⟩⟩)
              have hp1Q1 : p.1 ∈ Q1 := by
                rcases hp2xy with h | h
                · exact (hNxQ1 p.1).mp (h ▸ h12.symm)
                · exact (hNyQ1 p.1).mp (h ▸ h12.symm)
              cases rest with
              | nil => exact (hp2V hq).elim
              | @cons _ p4 _ h24 rest2 =>
                have hp4Q1 : p4.1 ∈ Q1 := by
                  rcases hp2xy with h | h
                  · exact (hNxQ1 p4.1).mp (h ▸ h24)
                  · exact (hNyQ1 p4.1).mp (h ▸ h24)
                have hp4V : p4.1 ∈ V0 := by
                  rw [hQ1uv, Finset.mem_insert, Finset.mem_singleton] at hp4Q1
                  rcases hp4Q1 with h4 | h4
                  · exact h4 ▸ huV0
                  · exact h4 ▸ hvV0
                have hreach14 : (G0e.induce {w | w ≠ z}).Reachable
                    ⟨⟨p.1, hp1⟩, fun h => p.2 (congrArg Subtype.val h)⟩
                    ⟨⟨p4.1, hp4V⟩, fun h => p4.2 (congrArg Subtype.val h)⟩ := by
                  rw [hQ1uv, Finset.mem_insert, Finset.mem_singleton] at hp1Q1 hp4Q1
                  rcases hp1Q1 with h1 | h1 <;> rcases hp4Q1 with h4 | h4
                  · have : (⟨⟨p.1, hp1⟩, fun h => p.2 (congrArg Subtype.val h)⟩ : {w : {v : Fin n // v ∈ V0} // w ≠ z}) =
                        ⟨⟨p4.1, hp4V⟩, fun h => p4.2 (congrArg Subtype.val h)⟩ := Subtype.ext (Subtype.ext (h1.trans h4.symm))
                    rw [this]
                  · refine SimpleGraph.Adj.reachable (Or.inr ?_)
                    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
                    refine ⟨Or.inl ⟨Subtype.ext h1, Subtype.ext h4⟩, fun h => huv (h1.symm.trans ((congrArg Subtype.val h).trans h4))⟩
                  · refine SimpleGraph.Adj.reachable (Or.inr ?_)
                    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
                    refine ⟨Or.inr ⟨Subtype.ext h1, Subtype.ext h4⟩, fun h => huv.symm (h1.symm.trans ((congrArg Subtype.val h).trans h4))⟩
                  · have : (⟨⟨p.1, hp1⟩, fun h => p.2 (congrArg Subtype.val h)⟩ : {w : {v : Fin n // v ∈ V0} // w ≠ z}) =
                        ⟨⟨p4.1, hp4V⟩, fun h => p4.2 (congrArg Subtype.val h)⟩ := Subtype.ext (Subtype.ext (h1.trans h4.symm))
                    rw [this]
                exact hreach14.trans
                  (ih rest2.length (by simp at hlen; omega) rest2 hp4V hq (le_refl _))
      exact hwalk_len W.length W a.2 b.2 (le_refl _)
    have hG0_2c : G0e.Connected ∧ ∀ z : {w : Fin n // w ∈ V0}, (G0e.induce {w | w ≠ z}).Connected := by
      refine ⟨?_, fun z => ?_⟩
      · haveI : Nonempty {w : Fin n // w ∈ V0} := ⟨u'⟩
        refine SimpleGraph.Connected.mk fun a b => ?_
        obtain ⟨z0, hz0U⟩ := hU_ne
        have hz0V0 : z0 ∈ V0 := Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_sdiff.mp hz0U).2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)),
           Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz0U).2
             (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hxQ2))), Finset.mem_univ _⟩⟩
        let z0' : {w : Fin n // w ∈ V0} := ⟨z0, hz0V0⟩
        have hto_u : ∀ w : {v : Fin n // v ∈ V0}, G0e.Reachable w u' := by
          intro w
          by_cases hwv : w = v'
          · rw [hwv]; exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, huv'.symm]))
          · obtain ⟨W⟩ := hshortcut v' w u' hwv huv'
            exact (W.map ⟨Subtype.val, fun h => h⟩).reachable
        exact (hto_u a).trans (hto_u b).symm
      · haveI : Nonempty ↑({w : {v : Fin n // v ∈ V0} | w ≠ z}) := by
          by_cases hzu : z = u'
          · exact ⟨⟨v', fun h => huv' (h.trans hzu).symm⟩⟩
          · exact ⟨⟨u', fun h => hzu h.symm⟩⟩
        exact SimpleGraph.Connected.mk fun a b => hshortcut z a.1 b.1 a.2 b.2
    have hG0_deg : ∀ w : {v : Fin n // v ∈ V0}, w ≠ u' → w ≠ v' →
        k + 1 ≤ (Finset.univ.filter fun z : {v : Fin n // v ∈ V0} => G0.Adj w z).card := by
      intro w hwu hwv
      have hwx : w.1 ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp w.2).2).1
      have hwy : w.1 ≠ y := (Finset.mem_erase.mp w.2).1
      have hdw := hdeg w.1 hwx hwy
      have hw_notQ1 : w.1 ∉ Q1 := by
        rw [hQ1uv, Finset.mem_insert, Finset.mem_singleton]; push_neg
        exact ⟨fun h => hwu (Subtype.ext h), fun h => hwv (Subtype.ext h)⟩
      have heq : (Finset.univ.filter fun z : Fin n => G.Adj w.1 z).card ≤
          (Finset.univ.filter fun z : {v : Fin n // v ∈ V0} => G0.Adj w z).card := by
        refine Finset.card_le_card_of_injOn (fun z =>
          if hz : z ∈ V0 then ⟨z, hz⟩ else u') ?_ ?_
        · intro z hz
          rw [Finset.mem_coe] at hz ⊢
          have hadj := (Finset.mem_filter.mp hz).2
          have hzx : z ≠ x := fun h => hw_notQ1 ((hNxQ1 w.1).mp (h ▸ hadj.symm))
          have hzy : z ≠ y := fun h => hw_notQ1 ((hNyQ1 w.1).mp (h ▸ hadj.symm))
          have hzV : z ∈ V0 := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ _⟩⟩
          simp only [dif_pos hzV, Finset.mem_filter, Finset.mem_univ, true_and]; exact hadj
        · intro z1 hz1 z2 hz2 heq
          have h1 := (Finset.mem_filter.mp hz1).2
          have h2 := (Finset.mem_filter.mp hz2).2
          have hz1V : z1 ∈ V0 := Finset.mem_erase.mpr ⟨fun h => hw_notQ1 ((hNyQ1 w.1).mp (h ▸ h1.symm)),
            Finset.mem_erase.mpr ⟨fun h => hw_notQ1 ((hNxQ1 w.1).mp (h ▸ h1.symm)), Finset.mem_univ _⟩⟩
          have hz2V : z2 ∈ V0 := Finset.mem_erase.mpr ⟨fun h => hw_notQ1 ((hNyQ1 w.1).mp (h ▸ h2.symm)),
            Finset.mem_erase.mpr ⟨fun h => hw_notQ1 ((hNxQ1 w.1).mp (h ▸ h2.symm)), Finset.mem_univ _⟩⟩
          simp only [dif_pos hz1V, dif_pos hz2V] at heq
          exact congrArg Subtype.val heq
      omega
    have hG0_edges : G0.edgeFinset.card ≤ G.edgeFinset.card := card_edgeFinset_induce_le G (V0 : Set (Fin n))
    have hcardG0 : Fintype.card (V0 : Set (Fin n)) = n - 2 := by
      calc Fintype.card (V0 : Set (Fin n))
          = Fintype.card {w : Fin n // w ∈ V0} :=
            Fintype.card_congr ⟨fun a => ⟨a.1, Finset.mem_coe.mp a.2⟩,
              fun a => ⟨a.1, Finset.mem_coe.mpr a.2⟩, fun _ => rfl, fun _ => rfl⟩
        _ = V0.card := Fintype.card_coe V0
        _ = n - 2 := hV0_card
    obtain ⟨ℓ0, hℓ0, hP0⟩ := bipGHLM_of_fintype hIH G0 (fun w => col w.1)
      (by rw [hcardG0]; omega)
      (by rw [hcardG0]; exact le_trans (Nat.add_le_add (show n - 2 ≤ n - 1 by omega) hG0_edges) (by omega))
      (fun a b h => hcol a.1 b.1 h) u' v' huv' hG0_2c k (by omega) hG0_deg
    refine ⟨ℓ0 + 2, by omega, fun j hj => ?_⟩
    obtain ⟨P, hPp, hPl⟩ := hP0 j hj
    let hom0 : G0 →g G := ⟨Subtype.val, fun h => h⟩
    let Q := P.map hom0
    have hQp : Q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact hPp.support_nodup.map Subtype.val_injective
    have hx_notQ : x ∉ Q.support := by
      intro hm; rw [SimpleGraph.Walk.support_map, List.mem_map] at hm
      obtain ⟨w, _, hwx⟩ := hm; exact (Finset.mem_erase.mp (Finset.mem_erase.mp w.2).2).1 hwx
    have hy_notQ : y ∉ Q.support := by
      intro hm; rw [SimpleGraph.Walk.support_map, List.mem_map] at hm
      obtain ⟨w, _, hwy⟩ := hm; exact (Finset.mem_erase.mp w.2).1 hwy
    let Q1p : G.Walk x v := SimpleGraph.Walk.cons ((hNxQ1 u).mpr huQ1) Q
    have hQ1p : Q1p.IsPath := SimpleGraph.Walk.IsPath.cons hQp hx_notQ
    let Q2p : G.Walk v y := SimpleGraph.Walk.cons ((hNyQ1 v).mpr hvQ1).symm SimpleGraph.Walk.nil
    have hvy_ne : v ≠ y := fun h => hyQ1 (h ▸ hvQ1)
    have hQ2p : Q2p.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hvy_ne])
    have hdisj12 : ∀ w ∈ Q1p.support, w ∈ Q2p.support → w = v := by
      intro w hw1 hw2
      simp only [Q2p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hw2
      rcases hw2 with h | h
      · exact h
      · exfalso; rw [h] at hw1; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw1
        rcases hw1 with h' | h'
        · exact hxy h'.symm
        · exact hy_notQ h'
    exact ⟨Q1p.append Q2p, append_isPath_of_disj Q1p Q2p hQ1p hQ2p hdisj12,
      by simp [Q1p, Q2p, Q, SimpleGraph.Walk.length_append, hPl]; omega⟩
  -- Step 5: `s >= 2` and `|Q1| = s + 1` (`G_6`).
  exact step5_s_ge_two G col hn4 hIH hcol x y hxy hnadj hG2c k hk hdeg Q1 Q2
    ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩
    hNxQ1 hNyQ1 hs_le hQ1_eq (by omega) hcomp_of
