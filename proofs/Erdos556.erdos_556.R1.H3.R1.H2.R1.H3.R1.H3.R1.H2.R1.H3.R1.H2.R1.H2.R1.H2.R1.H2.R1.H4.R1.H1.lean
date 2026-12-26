import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1` (Regime `2A`, ALL 27 odd orders `11 <= n <= 63`, `n + 14 <= L2`)
-/

namespace GraphLib

open SimpleGraph Finset

/- ### Section 1: Two-Connectivity and Induced Edge-Count Helpers -/

/-- A finite simple graph `G` is 2-connected if `|V| >= 3` and deleting any vertex leaves a
connected graph. -/
def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected

/-- `G` induces a 2-connected graph on `S : Finset V`. -/
def IsTwoConnectedOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsTwoConnected (G.induce (S : Set V))

/-- A block of `G`: either a single edge `K_2` or a 2-connected induced subgraph. -/
def IsBlock {V : Type*} (G : SimpleGraph V) (B : Finset V) : Prop :=
  (B.card = 2 ∧ ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ G.Adj u v) ∨ IsTwoConnectedOn G B

theorem card_ge_two_of_isBlock {V : Type*} {G : SimpleGraph V} {B : Finset V}
    (hB : IsBlock G B) : 2 ≤ B.card := by
  rcases hB with ⟨h2, _⟩ | ⟨h3, _⟩
  · omega
  · simp [Fintype.card_coe] at h3; omega

theorem isBlock_map_val {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {B : Finset {v : V // v ∈ (S : Set V)}}
    (hB : IsBlock (G.induce (S : Set V)) B) :
    IsBlock G (B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rcases hB with ⟨h2, u, hu, v, hv, hne, hadj⟩ | ⟨h3, hconn⟩
  · left
    refine ⟨by simpa using h2, u.val, Finset.mem_map.mpr ⟨u, hu, rfl⟩,
      v.val, Finset.mem_map.mpr ⟨v, hv, rfl⟩, fun h => hne (Subtype.ext h), hadj⟩
  · right
    set B' := B.map ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : 3 ≤ Fintype.card ↑(B' : Set V) := by
      have h1 : Fintype.card ↑(B' : Set V) = B.card := by simp [B', Fintype.card_coe]
      have h2 : Fintype.card ↑(B : Set {v : V // v ∈ (S : Set V)}) = B.card := by simp [Fintype.card_coe]
      omega
    refine ⟨hcard, ?_⟩
    intro v
    obtain ⟨v0, hv0B, hv0eq⟩ := Finset.mem_map.mp v.2
    have hcv0 := hconn ⟨v0, hv0B⟩
    have : Nonempty ↑{u : ↑(B' : Set V) | u ≠ v} := by
      obtain ⟨⟨z0, hz0⟩⟩ := hcv0.nonempty
      refine ⟨⟨⟨z0.val.val, Finset.mem_map.mpr ⟨z0.val, z0.2, rfl⟩⟩, ?_⟩⟩
      intro h; apply hz0; apply Subtype.ext; apply Subtype.ext
      have := congrArg Subtype.val h; dsimp at this; rw [← hv0eq] at this; exact this
    refine SimpleGraph.Connected.mk ?_
    intro x y
    obtain ⟨x0, hx0B, hx0eq⟩ := Finset.mem_map.mp x.val.2
    obtain ⟨y0, hy0B, hy0eq⟩ := Finset.mem_map.mp y.val.2
    have hxne : (⟨x0, hx0B⟩ : {w // w ∈ (B : Set _)}) ≠ ⟨v0, hv0B⟩ := by
      intro h; apply x.2; apply Subtype.ext
      have : x0 = v0 := congrArg Subtype.val h
      rw [← hx0eq, ← hv0eq, this]
    have hyne : (⟨y0, hy0B⟩ : {w // w ∈ (B : Set _)}) ≠ ⟨v0, hv0B⟩ := by
      intro h; apply y.2; apply Subtype.ext
      have : y0 = v0 := congrArg Subtype.val h
      rw [← hy0eq, ← hv0eq, this]
    obtain ⟨p⟩ := hcv0.preconnected ⟨⟨x0, hx0B⟩, hxne⟩ ⟨⟨y0, hy0B⟩, hyne⟩
    let φ : ((G.induce (S : Set V)).induce (B : Set _)).induce {u | u ≠ ⟨v0, hv0B⟩} →g
        (G.induce (B' : Set V)).induce {u | u ≠ v} :=
      ⟨fun z => ⟨⟨z.val.val.val, Finset.mem_map.mpr ⟨z.val.val, z.val.2, rfl⟩⟩, by
        intro h; apply z.2; apply Subtype.ext; apply Subtype.ext
        have := congrArg Subtype.val h; dsimp at this; rw [← hv0eq] at this; exact this⟩,
       fun hab => hab⟩
    have hpx : φ ⟨⟨x0, hx0B⟩, hxne⟩ = x := by
      apply Subtype.ext; apply Subtype.ext; exact hx0eq
    have hpy : φ ⟨⟨y0, hy0B⟩, hyne⟩ = y := by
      apply Subtype.ext; apply Subtype.ext; exact hy0eq
    rw [← hpx, ← hpy]
    exact (p.map φ).reachable

/-- Edge count of an induced subgraph is preserved under `B.map Subtype.val`. -/
theorem card_edgeFinset_induce_map {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj]
    (B : Finset {v : V // v ∈ (S : Set V)})
    [DecidableRel ((G.induce (S : Set V)).induce (B : Set _)).Adj]
    [DecidableRel (G.induce ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).Adj] :
    ((G.induce (S : Set V)).induce (B : Set _)).edgeFinset.card =
      (G.induce ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).edgeFinset.card := by
  set B' := B.map ⟨Subtype.val, Subtype.val_injective⟩
  apply Finset.card_bij (fun e _ => e.map (fun z =>
    (⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.2, rfl⟩⟩ : {v : V // v ∈ (B' : Set V)})))
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢
      exact he
  · intro e₁ _ e₂ _ heq
    apply Sym2.map.injective _ heq
    intro x y hxy
    have hval : x.val.val = y.val.val := congrArg (Subtype.val : {v : V // v ∈ (B' : Set V)} → V) hxy
    exact Subtype.ext (Subtype.ext hval)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨x0, hx0, hx0eq⟩ := Finset.mem_map.mp x.2
      obtain ⟨y0, hy0, hy0eq⟩ := Finset.mem_map.mp y.2
      refine ⟨s(⟨x0, hx0⟩, ⟨y0, hy0⟩), ?_, ?_⟩
      · simp only [mem_edgeFinset, mem_edgeSet] at he ⊢
        change G.Adj x0.val y0.val
        dsimp at hx0eq hy0eq
        rw [hx0eq, hy0eq]; exact he
      · simp only [Sym2.map_mk]
        congr 1 <;> exact Subtype.ext (by assumption)

/-- Edge partition across two subsets `A, B` covering `V` with `|A ∩ B| <= 1` and no edges
between `A \ B` and `B \ A`: `e(G) = e(G[A]) + e(G[B])`. -/
theorem card_edgeFinset_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V)
    [DecidableRel (G.induce (A : Set V)).Adj]
    [DecidableRel (G.induce (B : Set V)).Adj]
    (hcover : A ∪ B = Finset.univ)
    (hinter : (A ∩ B).card ≤ 1)
    (hno_cross : ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬ G.Adj x y) :
    G.edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card := by
  let EA : Finset (Sym2 V) := (G.induce (A : Set V)).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let EB : Finset (Sym2 V) := (G.induce (B : Set V)).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hEA : EA.card = (G.induce (A : Set V)).edgeFinset.card := Finset.card_map _
  have hEB : EB.card = (G.induce (B : Set V)).edgeFinset.card := Finset.card_map _
  have hdisj : Disjoint EA EB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨e1, he1, rfl⟩ := Finset.mem_map.mp heA
    obtain ⟨e2, he2, heq⟩ := Finset.mem_map.mp heB
    induction e1 using Sym2.ind with
    | _ x1 y1 =>
      induction e2 using Sym2.ind with
      | _ x2 y2 =>
        simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at heq
        have hne : x1.val ≠ y1.val := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he1)
        have hx1B : x1.val ∈ B := by
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [← h1]; exact x2.2
          · rw [← h2]; exact y2.2
        have hy1B : y1.val ∈ B := by
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2]; exact y2.2
          · rw [← h1]; exact x2.2
        have hsub : ({x1.val, y1.val} : Finset V) ⊆ A ∩ B := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨x1.2, hx1B⟩
          · exact Finset.mem_inter.mpr ⟨y1.2, hy1B⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hc
        omega
  have hunion : G.edgeFinset = EA ∪ EB := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [EA, EB, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        mem_edgeFinset, mem_edgeSet]
      constructor
      · intro hadj
        have hx : x ∈ A ∨ x ∈ B := Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ x)
        have hy : y ∈ A ∨ y ∈ B := Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ y)
        by_cases hxA : x ∈ A
        · by_cases hyA : y ∈ A
          · left; exact ⟨s(⟨x, hxA⟩, ⟨y, hyA⟩), hadj, rfl⟩
          · have hyB : y ∈ B := hy.resolve_left hyA
            by_cases hxB : x ∈ B
            · right; exact ⟨s(⟨x, hxB⟩, ⟨y, hyB⟩), hadj, rfl⟩
            · exact absurd hadj (hno_cross x hxA y hyB hxB hyA)
        · have hxB : x ∈ B := hx.resolve_left hxA
          by_cases hyB : y ∈ B
          · right; exact ⟨s(⟨x, hxB⟩, ⟨y, hyB⟩), hadj, rfl⟩
          · have hyA : y ∈ A := hy.resolve_right hyB
            exact absurd hadj.symm (hno_cross y hyA x hxB hyB hxA)
      · rintro (⟨e1, he1, heq⟩ | ⟨e2, he2, heq⟩)
        · induction e1 using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he1
            · exact he1.symm
        · induction e2 using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he2
            · exact he2.symm
  rw [hunion, Finset.card_union_of_disjoint hdisj, hEA, hEB]

/-- Bipartite inheritance across a split with `|A ∩ B| <= 1` and no cross edges. -/
theorem isBipartite_of_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V)
    (hcover : A ∪ B = Finset.univ)
    (hinter : (A ∩ B).card ≤ 1)
    (hno_cross : ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬ G.Adj x y)
    (hA : (G.induce (A : Set V)).IsBipartite)
    (hB : (G.induce (B : Set V)).IsBipartite) :
    G.IsBipartite := by
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  -- Flip cB on Fin 2 if there is a shared vertex c ∈ A ∩ B where cA c ≠ cB c
  let flip : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
  have hflip_inj : Function.Injective flip := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [flip] at hab ⊢
  let needFlip : Prop := ∃ c : V, ∃ hcA : c ∈ A, ∃ hcB : c ∈ B, cA ⟨c, hcA⟩ ≠ cB ⟨c, hcB⟩
  classical
  let cB' : {v : V // v ∈ (B : Set V)} → Fin 2 :=
    fun x => if needFlip then flip (cB x) else cB x
  have hcB'_valid : ∀ x y : {v : V // v ∈ (B : Set V)}, G.Adj x.val y.val → cB' x ≠ cB' y := by
    intro x y hadj
    dsimp only [cB']
    split_ifs
    · exact fun h => cB.valid hadj (hflip_inj h)
    · exact cB.valid hadj
  have hagree : ∀ (c : V) (hcA : c ∈ A) (hcB : c ∈ B), cA ⟨c, hcA⟩ = cB' ⟨c, hcB⟩ := by
    intro c hcA hcB
    dsimp only [cB']
    split_ifs with hnf
    · obtain ⟨c0, hc0A, hc0B, hne⟩ := hnf
      have hcc0 : c = c0 := by
        by_contra hne_c
        have hsub : ({c, c0} : Finset V) ⊆ A ∩ B := by
          intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hcA, hcB⟩
          · exact Finset.mem_inter.mpr ⟨hc0A, hc0B⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne_c] at hc; omega
      subst hcc0
      generalize cA ⟨c, hcA⟩ = a at hne ⊢
      generalize cB ⟨c, hcB⟩ = b at hne ⊢
      fin_cases a <;> fin_cases b <;> simp [flip] at hne ⊢
    · by_contra hne
      exact hnf ⟨c, hcA, hcB, hne⟩
  let col : V → Fin 2 := fun x =>
    if hxA : x ∈ A then cA ⟨x, hxA⟩
    else cB' ⟨x, (Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ x)).resolve_left hxA⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hadj
  dsimp only [col]
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · simp only [hxA, hyA, ↓reduceDIte]
    exact cA.valid hadj
  · simp only [hxA, hyA, ↓reduceDIte]
    have hyB : y ∈ B := (Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ y)).resolve_left hyA
    have hxB : x ∈ B := by
      by_contra hxnotB; exact hno_cross x hxA y hyB hxnotB hyA hadj
    rw [hagree x hxA hxB]
    exact hcB'_valid ⟨x, hxB⟩ ⟨y, hyB⟩ hadj
  · simp only [hxA, hyA, ↓reduceDIte]
    have hxB : x ∈ B := (Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ x)).resolve_left hxA
    have hyB : y ∈ B := by
      by_contra hynotB; exact hno_cross y hyA x hxB hynotB hxA hadj.symm
    rw [hagree y hyA hyB]
    exact hcB'_valid ⟨x, hxB⟩ ⟨y, hyB⟩ hadj
  · simp only [hxA, hyA, ↓reduceDIte]
    exact hcB'_valid _ _ hadj

/- ### Section 2: Master Cut-or-TwoConnected Dichotomy -/

/-- Every finite simple graph `G` of order `n >= 2` is either:
(1) disconnected (`A ∪ B = univ`, `A ∩ B = ∅`, `1 <= |A|, |B| < n`, no cross edges),
(2) has a cut-vertex split (`A ∪ B = univ`, `A ∩ B = {c}`, `2 <= |A|, |B| < n`, no cross edges),
(3) a single edge `K_2` (`n = 2`), or
(4) 2-connected (`n >= 3` and `IsTwoConnected G`). -/
theorem exists_split_or_twoConn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    (∃ A B : Finset V, A ∪ B = Finset.univ ∧ A ∩ B = ∅ ∧
      1 ≤ A.card ∧ A.card < Fintype.card V ∧ 1 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∨
    (∃ (A B : Finset V) (c : V), A ∪ B = Finset.univ ∧ A ∩ B = {c} ∧
      2 ≤ A.card ∧ A.card < Fintype.card V ∧ 2 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, x ≠ c → y ≠ c → ¬ G.Adj x y) ∨
    (Fintype.card V = 2 ∧ ∀ u v : V, u ≠ v → G.Adj u v) ∨
    IsTwoConnected G := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hconn : G.Connected
  · by_cases hn2 : Fintype.card V = 2
    · right; right; left
      refine ⟨hn2, ?_⟩
      intro u v huv
      obtain ⟨p⟩ := hconn.preconnected u v
      -- A shortest path in a 2-vertex graph between u ≠ v has length 1!
      let q := p.toPath
      have hnd := q.2.support_nodup
      have hlen : q.1.support.length ≤ 2 := by
        have := List.Nodup.length_le_card hnd
        omega
      have hpos : 0 < q.1.length := by
        by_contra h0
        have : q.1.length = 0 := by omega
        exact huv (Walk.eq_of_length_eq_zero this)
      have hlen1 : q.1.length = 1 := by
        have := q.1.length_support; omega
      exact Walk.adj_of_length_eq_one hlen1
    · by_cases h2conn : ∀ v : V, (G.induce {u : V | u ≠ v}).Connected
      · right; right; right; exact ⟨by omega, h2conn⟩
      · push Not at h2conn
        obtain ⟨c, hc⟩ := h2conn
        -- G - c is nonempty (since |V| >= 3) and not connected, so not preconnected!
        have hne_c : Nonempty {u : V // u ≠ c} := by
          have : 1 < (Finset.univ : Finset V).card := by simp; omega
          obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp this
          by_cases hac : a = c
          · exact ⟨⟨b, fun h => hab (hac.trans h.symm)⟩⟩
          · exact ⟨⟨a, hac⟩⟩
        have : Nonempty ↑{u : V | u ≠ c} := hne_c
        have hnotpre : ¬ (G.induce {u : V | u ≠ c}).Preconnected := fun hp => hc (SimpleGraph.Connected.mk hp)
        unfold SimpleGraph.Preconnected at hnotpre
        push Not at hnotpre
        obtain ⟨x0, y0, hxy0⟩ := hnotpre
        let Gc := G.induce {u : V | u ≠ c}
        let C : Finset V := Finset.univ.filter (fun u => ∃ hu : u ≠ c, Gc.Reachable x0 ⟨u, hu⟩)
        let A : Finset V := insert c C
        let B : Finset V := Finset.univ \ C
        have hcnotC : c ∉ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨h, _⟩; exact h rfl
        have hx0C : x0.val ∈ C :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0.2, Reachable.refl x0⟩
        have hy0notC : y0.val ∉ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨hy, hr⟩
          exact hxy0 hr
        have hAB_union : A ∪ B = Finset.univ := by
          ext u; simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_univ, true_and]; tauto
        have hAB_inter : A ∩ B = {c} := by
          ext u; simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | huC, hunotC⟩
            · rfl
            · exact absurd huC hunotC
          · rintro rfl; exact ⟨Or.inl rfl, hcnotC⟩
        have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x0.val, hx0C⟩
        have hAcard : A.card = C.card + 1 := Finset.card_insert_of_notMem hcnotC
        have hBcard : B.card = Fintype.card V - C.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have hA_lt : A.card < Fintype.card V := by
          have : y0.val ∈ Finset.univ \ A := by
            rw [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨Finset.mem_univ _, fun h => h.elim y0.2 hy0notC⟩
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ A, fun h => by rw [h] at this; exact (Finset.mem_sdiff.mp this).2 (Finset.mem_univ _)⟩)
          simpa using hlt
        have hB_ge2 : 2 ≤ B.card := by
          have hsub : ({c, y0.val} : Finset V) ⊆ B := by
            intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnotC⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy0notC⟩
          have hc2 := Finset.card_le_card hsub
          rw [Finset.card_pair y0.2.symm] at hc2
          exact hc2
        right; left
        refine ⟨A, B, c, hAB_union, hAB_inter, by omega, hA_lt, hB_ge2, by omega, ?_⟩
        intro x hxA y hyB hxc hyc hadj
        have hxC : x ∈ C := (Finset.mem_insert.mp hxA).resolve_left hxc
        have hynotC : y ∉ C := (Finset.mem_sdiff.mp hyB).2
        obtain ⟨hx', hrx⟩ := (Finset.mem_filter.mp hxC).2
        have hxy_reach : Gc.Reachable ⟨x, hx'⟩ ⟨y, hyc⟩ := Adj.reachable hadj
        exact hynotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, hrx.trans hxy_reach⟩)
  · -- Disconnected case!
    have : Nonempty V := hneV
    have hnotpre : ¬ G.Preconnected := fun hp => hconn (SimpleGraph.Connected.mk hp)
    unfold SimpleGraph.Preconnected at hnotpre
    push Not at hnotpre
    obtain ⟨x0, y0, hxy0⟩ := hnotpre
    let A : Finset V := Finset.univ.filter (fun u => G.Reachable x0 u)
    let B : Finset V := Finset.univ \ A
    have hx0A : x0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x0⟩
    have hy0B : y0 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => hxy0 (Finset.mem_filter.mp h).2⟩
    left
    refine ⟨A, B, ?_, ?_, Finset.card_pos.mpr ⟨x0, hx0A⟩, ?_,
      Finset.card_pos.mpr ⟨y0, hy0B⟩, ?_, ?_⟩
    · ext u; simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    · ext u; simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; tauto
    · have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y0, hy0B⟩
      have hsum : B.card = Fintype.card V - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    · have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x0, hx0A⟩
      have hsum : B.card = Fintype.card V - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    · intro x hxA y hyB hadj
      have hrx := (Finset.mem_filter.mp hxA).2
      have hynotA := (Finset.mem_sdiff.mp hyB).2
      exact hynotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx.trans hadj.reachable⟩)

/- ### Section 3: Full Block-Cut Decomposition and Generic DP Bound -/

/-- Full Block-Cut Decomposition Theorem: Every finite simple graph `G` on `V` (`|V| >= 1`)
decomposes into a list `Bs : List (Finset V)` of blocks (each `K_2` or 2-connected) with:
- exact edge sum `e(G) = ∑_{B ∈ Bs} e(G[B])`,
- vertex-excess bound `∑_{B ∈ Bs} (|B| - 1) <= |V| - 1`, and
- bipartite inheritance: if every block `G[B]` is bipartite, then `G` is bipartite. -/
theorem block_cut_decomp :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 1 ≤ n →
      ∃ Bs : List (Finset V),
        (∀ B ∈ Bs, IsBlock G B) ∧
        (Bs.map (fun B => B.card - 1)).sum ≤ n - 1 ∧
        G.edgeFinset.card =
          (Bs.map (fun (B : Finset V) => (G.induce (B : Set V)).edgeFinset.card)).sum ∧
        ((∀ B ∈ Bs, (G.induce (B : Set V)).IsBipartite) → G.IsBipartite) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hn
    by_cases hn1 : n = 1
    · -- Single vertex: 0 edges, empty block list, bipartite!
      refine ⟨[], by simp, by simp, ?_, ?_⟩
      · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hempty : G.edgeFinset = ∅ := by
          ext e; induction e using Sym2.ind with
          | _ x y =>
            simp only [mem_edgeFinset, mem_edgeSet, Finset.notMem_empty, iff_false]
            intro h; exact G.ne_of_adj h (Subsingleton.elim x y)
        simp [hempty]
      · intro _
        refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
        intro x y hadj
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact absurd (Subsingleton.elim x y) (G.ne_of_adj hadj)
    -- n >= 2: apply exists_split_or_twoConn!
    have hn2 : 2 ≤ Fintype.card V := by omega
    classical
    rcases exists_split_or_twoConn G hn2 with
      ⟨A, B, hcov, hinter, hA1, hAlt, hB1, hBlt, hno⟩ |
      ⟨A, B, c, hcov, hinter, hA2, hAlt, hB2, hBlt, hno⟩ |
      ⟨h2, hadj_all⟩ | h2conn
    · -- Case 1: Disconnected split A, B (|A| + |B| = n)
      have hcardA : Fintype.card {v : V // v ∈ (A : Set V)} = A.card := by simp [Fintype.card_coe]
      have hcardB : Fintype.card {v : V // v ∈ (B : Set V)} = B.card := by simp [Fintype.card_coe]
      have hsumAB : A.card + B.card = n := by
        have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hinter
        have := Finset.card_union_of_disjoint hdisj
        rw [hcov, Finset.card_univ, hcard] at this; omega
      obtain ⟨BsA, hblkA, hvA, heA, hbipA⟩ := ih A.card (by omega) (G.induce (A : Set V)) hcardA hA1
      obtain ⟨BsB, hblkB, hvB, heB, hbipB⟩ := ih B.card (by omega) (G.induce (B : Set V)) hcardB hB1
      let liftA : Finset {v : V // v ∈ (A : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      let liftB : Finset {v : V // v ∈ (B : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨BsA.map liftA ++ BsB.map liftB, ?_, ?_, ?_, ?_⟩
      · intro S hS
        rw [List.mem_append, List.mem_map, List.mem_map] at hS
        rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S0, hS0, rfl⟩
        · exact isBlock_map_val (hblkA S0 hS0)
        · exact isBlock_map_val (hblkB S0 hS0)
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun B => B.card - 1) ∘ liftA)).sum = (BsA.map (fun B => B.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftA]
        have h2 : (BsB.map ((fun B => B.card - 1) ∘ liftB)).sum = (BsB.map (fun B => B.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftB]
        rw [h1, h2]; omega
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftA)).sum =
            (BsA.map (fun (S : Finset _) => ((G.induce (A : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G A S).symm
        have h2 : (BsB.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftB)).sum =
            (BsB.map (fun (S : Finset _) => ((G.induce (B : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G B S).symm
        rw [h1, h2, ← heA, ← heB]
        exact card_edgeFinset_split G A B hcov (by rw [hinter]; simp) (fun x hx y hy _ _ => hno x hx y hy)
      · intro hall
        apply isBipartite_of_split G A B hcov (by rw [hinter]; simp) (fun x hx y hy _ _ => hno x hx y hy)
        · apply hbipA; intro S hS
          obtain ⟨col⟩ := hall (liftA S) (List.mem_append_left _ (List.mem_map_of_mem hS))
          refine ⟨SimpleGraph.Coloring.mk (fun z => col ⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.2, rfl⟩⟩) ?_⟩
          intro x y hadj; exact col.valid hadj
        · apply hbipB; intro S hS
          obtain ⟨col⟩ := hall (liftB S) (List.mem_append_right _ (List.mem_map_of_mem hS))
          refine ⟨SimpleGraph.Coloring.mk (fun z => col ⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.2, rfl⟩⟩) ?_⟩
          intro x y hadj; exact col.valid hadj
    · -- Case 2: Cut-vertex split A, B with A ∩ B = {c} (|A| + |B| = n + 1)
      have hcardA : Fintype.card {v : V // v ∈ (A : Set V)} = A.card := by simp [Fintype.card_coe]
      have hcardB : Fintype.card {v : V // v ∈ (B : Set V)} = B.card := by simp [Fintype.card_coe]
      have hsumAB : A.card + B.card = n + 1 := by
        have hiu := Finset.card_union_add_card_inter A B
        rw [hcov, hinter, Finset.card_univ, hcard, Finset.card_singleton] at hiu; omega
      have hno' : ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬ G.Adj x y := by
        intro x hxA y hyB hxnotB hynotA
        have hxc : x ≠ c := by
          intro h; apply hxnotB; rw [h]
          exact (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self c)).2
        have hyc : y ≠ c := by
          intro h; apply hynotA; rw [h]
          exact (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self c)).1
        exact hno x hxA y hyB hxc hyc
      obtain ⟨BsA, hblkA, hvA, heA, hbipA⟩ := ih A.card (by omega) (G.induce (A : Set V)) hcardA (by omega)
      obtain ⟨BsB, hblkB, hvB, heB, hbipB⟩ := ih B.card (by omega) (G.induce (B : Set V)) hcardB (by omega)
      let liftA : Finset {v : V // v ∈ (A : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      let liftB : Finset {v : V // v ∈ (B : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨BsA.map liftA ++ BsB.map liftB, ?_, ?_, ?_, ?_⟩
      · intro S hS
        rw [List.mem_append, List.mem_map, List.mem_map] at hS
        rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S0, hS0, rfl⟩
        · exact isBlock_map_val (hblkA S0 hS0)
        · exact isBlock_map_val (hblkB S0 hS0)
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun B => B.card - 1) ∘ liftA)).sum = (BsA.map (fun B => B.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftA]
        have h2 : (BsB.map ((fun B => B.card - 1) ∘ liftB)).sum = (BsB.map (fun B => B.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftB]
        rw [h1, h2]; omega
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftA)).sum =
            (BsA.map (fun (S : Finset _) => ((G.induce (A : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G A S).symm
        have h2 : (BsB.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftB)).sum =
            (BsB.map (fun (S : Finset _) => ((G.induce (B : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G B S).symm
        rw [h1, h2, ← heA, ← heB]
        exact card_edgeFinset_split G A B hcov (by rw [hinter]; simp) hno'
      · intro hall
        apply isBipartite_of_split G A B hcov (by rw [hinter]; simp) hno'
        · apply hbipA; intro S hS
          obtain ⟨col⟩ := hall (liftA S) (List.mem_append_left _ (List.mem_map_of_mem hS))
          refine ⟨SimpleGraph.Coloring.mk (fun z => col ⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.2, rfl⟩⟩) ?_⟩
          intro x y hadj; exact col.valid hadj
        · apply hbipB; intro S hS
          obtain ⟨col⟩ := hall (liftB S) (List.mem_append_right _ (List.mem_map_of_mem hS))
          refine ⟨SimpleGraph.Coloring.mk (fun z => col ⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.2, rfl⟩⟩) ?_⟩
          intro x y hadj; exact col.valid hadj
    · -- Case 3: Single edge K_2
      refine ⟨[Finset.univ], ?_, ?_, ?_, ?_⟩
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        left
        have h1 : 1 < (Finset.univ : Finset V).card := by simp [h2]
        obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp h1
        exact ⟨by simp [h2], u, Finset.mem_univ u, v, Finset.mem_univ v, huv, hadj_all u v huv⟩
      · simp [hcard]
      · simp only [List.map_singleton, List.sum_singleton]
        apply Finset.card_bij (fun e _ => e.map (fun v => (⟨v, Finset.mem_univ v⟩ : ↑((Finset.univ : Finset V) : Set V))))
        · intro e he
          induction e using Sym2.ind with
          | _ x y => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
        · intro e₁ _ e₂ _ heq
          apply Sym2.map.injective (fun a b h => congrArg Subtype.val h) heq
        · intro e he
          induction e using Sym2.ind with
          | _ x y =>
            refine ⟨s(x.val, y.val), ?_, by simp⟩
            simp only [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
      · intro hall
        obtain ⟨col⟩ := hall Finset.univ (List.mem_singleton_self _)
        refine ⟨SimpleGraph.Coloring.mk (fun x => col ⟨x, Finset.mem_univ x⟩) ?_⟩
        intro x y hadj; exact col.valid hadj
    · -- Case 4: 2-connected!
      refine ⟨[Finset.univ], ?_, ?_, ?_, ?_⟩
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        right
        refine ⟨by simp [h2conn.1], ?_⟩
        intro v
        have hcv := h2conn.2 v.val
        let φ : G.induce {u : V | u ≠ v.val} →g
            (G.induce ((Finset.univ : Finset V) : Set V)).induce {u | u ≠ v} :=
          ⟨fun z => ⟨⟨z.val, Finset.mem_univ _⟩, fun h => z.2 (congrArg Subtype.val h)⟩,
           fun hab => hab⟩
        have : Nonempty ↑{u : ↑((Finset.univ : Finset V) : Set V) | u ≠ v} := by
          obtain ⟨z⟩ := hcv.nonempty; exact ⟨φ z⟩
        refine SimpleGraph.Connected.mk ?_
        intro x y
        obtain ⟨p⟩ := hcv.preconnected ⟨x.val.val, fun h => x.2 (Subtype.ext h)⟩
          ⟨y.val.val, fun h => y.2 (Subtype.ext h)⟩
        exact (p.map φ).reachable
      · simp [hcard]
      · simp only [List.map_singleton, List.sum_singleton]
        apply Finset.card_bij (fun e _ => e.map (fun v => (⟨v, Finset.mem_univ v⟩ : ↑((Finset.univ : Finset V) : Set V))))
        · intro e he
          induction e using Sym2.ind with
          | _ x y => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
        · intro e₁ _ e₂ _ heq
          apply Sym2.map.injective (fun a b h => congrArg Subtype.val h) heq
        · intro e he
          induction e using Sym2.ind with
          | _ x y =>
            refine ⟨s(x.val, y.val), ?_, by simp⟩
            simp only [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
      · intro hall
        obtain ⟨col⟩ := hall Finset.univ (List.mem_singleton_self _)
        refine ⟨SimpleGraph.Coloring.mk (fun x => col ⟨x, Finset.mem_univ x⟩) ?_⟩
        intro x y hadj; exact col.valid hadj

/-- Generic Block-Cut DP Upper Bound: if `dp : ℕ -> ℕ` is monotone, superadditive on cut-splits
(`dp a + dp b <= dp (a + b - 1)` for `a, b >= 2`), has `dp 2 >= 1`, and bounds every
2-connected induced subgraph of `G`, then `e(G) <= dp |V|`. -/
theorem block_cut_dp_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V)
    (dp : ℕ → ℕ)
    (hmono : Monotone dp)
    (hdp2 : 1 ≤ dp 2)
    (hcut : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → dp a + dp b ≤ dp (a + b - 1))
    (h2conn : ∀ S : Finset V, IsTwoConnectedOn G S →
      (G.induce (S : Set V)).edgeFinset.card ≤ dp S.card) :
    G.edgeFinset.card ≤ dp (Fintype.card V) := by
  classical
  obtain ⟨Bs, hblks, hvsum, hesum, _⟩ := block_cut_decomp (Fintype.card V) G rfl hn
  rw [hesum]
  -- Prove for any list of blocks Bs: sum of edges <= dp (1 + sum (|B| - 1))
  suffices hlist : ∀ L : List (Finset V), (∀ B ∈ L, IsBlock G B) →
      (L.map (fun (B : Finset V) => (G.induce (B : Set V)).edgeFinset.card)).sum ≤
      dp (1 + (L.map (fun B => B.card - 1)).sum) by
    exact (hlist Bs hblks).trans (hmono (by omega))
  intro L
  induction L with
  | nil => intro _; simp
  | cons B L ih =>
    intro hBL
    have hB := hBL B (List.mem_cons_self)
    have hL : ∀ B' ∈ L, IsBlock G B' := fun B' hB' => hBL B' (List.mem_cons_of_mem B hB')
    have hBe : (G.induce (B : Set V)).edgeFinset.card ≤ dp B.card := by
      rcases hB with ⟨h2, _⟩ | h2c
      · rw [h2]
        have hle1 : (G.induce (B : Set V)).edgeFinset.card ≤ 1 := by
          have hdeg_sum := (G.induce (B : Set V)).sum_degrees_eq_twice_card_edges
          have hcardB : Fintype.card ↑(B : Set V) = 2 := by simp [Fintype.card_coe, h2]
          have hdeg_le : ∀ x : ↑(B : Set V), (G.induce (B : Set V)).degree x ≤ 1 := by
            intro x
            have := (G.induce (B : Set V)).degree_lt_card_verts x
            omega
          have hsum_le : ∑ x : ↑(B : Set V), (G.induce (B : Set V)).degree x ≤ 2 := by
            calc ∑ x : ↑(B : Set V), (G.induce (B : Set V)).degree x ≤ ∑ _ : ↑(B : Set V), 1 :=
                Finset.sum_le_sum (fun x _ => hdeg_le x)
              _ = 2 := by simp [h2]
          omega
        omega
      · exact h2conn B h2c
    have hBge2 : 2 ≤ B.card := card_ge_two_of_isBlock hB
    have hih := ih hL
    simp only [List.map_cons, List.sum_cons]
    by_cases hLsum : (L.map (fun B' => B'.card - 1)).sum = 0
    · have hLnil : L = [] := by
        cases L with
        | nil => rfl
        | cons B' L' =>
          have h2' := card_ge_two_of_isBlock (hL B' List.mem_cons_self)
          simp at hLsum; omega
      subst hLnil
      simp only [List.map_nil, List.sum_nil, add_zero]
      have : 1 + (B.card - 1) = B.card := by omega
      rw [this]; exact hBe
    · have h2L : 2 ≤ 1 + (L.map (fun B' => B'.card - 1)).sum := by omega
      have hc := hcut B.card (1 + (L.map (fun B' => B'.card - 1)).sum) hBge2 h2L
      have heq : B.card + (1 + (L.map (fun B' => B'.card - 1)).sum) - 1 =
          1 + (B.card - 1 + (L.map (fun B' => B'.card - 1)).sum) := by omega
      rw [heq] at hc
      omega

end GraphLib


/-
# Universal `CaseA` Structural Bounds for `C_{>= n}`-Odd-Free Remainders (`OddCaseA.lean`)

Self-contained, Voss-Zuluaga-parameterized block-cut edge bounds for any `C_{>= 2*k+1}`-odd-free
graph `G` on `V` vertices (`k >= 250`, `alpha(G) <= 3*k + 1`), covering ALL regimes of `r_o = 1`
and `r_o = 2`:
1. `c_odd_free_crude_bound`: for `1 <= V <= 6*k`:
     `4 * e(G) <= if 4*k - 1 <= V then V^2 else 4*k*(V - 1)`.
   (Covers `1A`, `2A`, and all `V <= 2*k` regimes immediately.)
2. `c_odd_free_dfly_1B`: for `1 <= V <= 6*k - 14`, either no `(k+1)`-DFLY core (`e(G) <= k*(V-1) + 6*k`)
   or a `(k+1)`-AsymDFLY core `(A, B)` with
     `8 * e(G) <= max(V^2, (a+b)^2 + 8*k*(V - a - b)) + 4*a*b + 4*V`.
3. `c_odd_free_1C_2B_dichotomy`: for `2*k <= V <= 6*k - 2`, EITHER:
   - **(SubB)**: an AsymDFLY core `(A, B)` with `2*k + 1 <= 6*a`, `a <= b <= 3*k + 1`, and
       `8 * e(G) <= max(V^2, (a+b)^2 + 8*k*(V - a - b)) + 4*a*b + 4*V`, OR
   - **(SubA-Will)**: an integer `t` (`3 <= t <= 2*k`) such that
       `4 * e(G) <= 4*k*V - 4*k^2 + t^2 + 8*k`
     AND (if `2*k + 1 <= 6*t`) a Williamson panconnected subset `H0` of size `t`
     (`forall u in H0, (t + 1)/2 + 1 <= deg_{H0}(u)`).
-/


namespace OddCaseAFA

open SimpleGraph Finset

private lemma copy_induce_to_graph {V : Type*} {G : SimpleGraph V} {U : Set V} {L : ℕ}
    (hc : cycleGraph L ⊑ G.induce U) : cycleGraph L ⊑ G :=
  let ⟨c⟩ := hc
  ⟨⟨⟨fun x => (c x).val, fun hadj => c.toHom.map_rel' hadj⟩, fun _ _ h => c.injective (Subtype.ext h)⟩⟩

private lemma copy_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {L : ℕ} (hc : cycleGraph L ⊑ G) : cycleGraph L ⊑ H :=
  let ⟨c⟩ := hc
  ⟨⟨⟨fun x => e (c x), fun hadj => e.map_rel_iff.mpr (c.toHom.map_rel' hadj)⟩,
    fun _ _ h => c.injective (e.injective h)⟩⟩

private lemma bip_edge_sum_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ a ∈ A, (B.filter (G.Adj a)).card = ∑ b ∈ B, (A.filter (G.Adj b)).card := by
  have h1 : ∑ a ∈ A, (B.filter (G.Adj a)).card = ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => by rw [Finset.card_filter])
  have h2 : ∑ b ∈ B, (A.filter (G.Adj b)).card = ((B ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card := by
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

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  by_cases h0 : x.val = 0
  · left; exact Fin.ext h0
  · right; have := x.isLt; exact Fin.ext (by omega)

private lemma bip_card_edgeFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 2)) :
    let X := (Finset.univ : Finset V).filter (fun v => c v = 0)
    let Y := (Finset.univ : Finset V).filter (fun v => c v = 1)
    G.edgeFinset.card = ∑ x ∈ X, (Y.filter (G.Adj x)).card := by
  intro X Y
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro v hvX hvY
    have h0 := (Finset.mem_filter.mp hvX).2; have h1 := (Finset.mem_filter.mp hvY).2
    rw [h0] at h1; exact absurd h1 (by decide)
  have hcov : X ∪ Y = Finset.univ := by
    ext v; simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin2_cases (c v)
  have hdegX : ∀ x ∈ X, G.degree x = (Y.filter (G.Adj x)).card := by
    intro x hx
    rw [← G.card_neighborFinset_eq_degree]
    congr 1; ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Y, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      refine ⟨?_, hadj⟩
      have hne := c.valid hadj
      have hx0 := (Finset.mem_filter.mp hx).2
      rcases fin2_cases (c y) with hy0 | hy1
      · rw [hx0, hy0] at hne; exact absurd rfl hne
      · exact hy1
    · exact fun h => h.2
  have hdegY : ∀ y ∈ Y, G.degree y = (X.filter (G.Adj y)).card := by
    intro y hy
    rw [← G.card_neighborFinset_eq_degree]
    congr 1; ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, X, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      refine ⟨?_, hadj⟩
      have hne := c.valid hadj
      have hy1 := (Finset.mem_filter.mp hy).2
      rcases fin2_cases (c x) with hx0 | hx1
      · exact hx0
      · rw [hy1, hx1] at hne; exact absurd rfl hne
    · exact fun h => h.2
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← hcov, Finset.sum_union hdisj,
      Finset.sum_congr rfl hdegX, Finset.sum_congr rfl hdegY,
      ← bip_edge_sum_symm G X Y] at hsum
  omega

private lemma card_edgeFinset_del_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeFinset.card =
      (G.induce {u : V | u ≠ v}).edgeFinset.card + G.degree v := by
  classical
  let E_in := G.edgeFinset.filter (fun e => v ∈ e)
  let E_out := G.edgeFinset.filter (fun e => v ∉ e)
  have hpart : G.edgeFinset.card = E_out.card + E_in.card := by
    have hcf := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e => v ∈ e)
    dsimp only [E_in, E_out]; omega
  have hIn : G.degree v = E_in.card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v u).mp hu), by simp⟩
    · intro u1 _ u2 _ heq
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      have hadj := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
      have hmem := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr hadj, rfl⟩
        · exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm, Sym2.eq_swap⟩
  have hOut : (G.induce {u : V | u ≠ v}).edgeFinset.card = E_out.card := by
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      have hadj := SimpleGraph.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk]
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by
          simp only [Sym2.mem_iff, not_or]; exact ⟨Ne.symm a.2, Ne.symm b.2⟩⟩
    · intro e1 _ e2 _ heq; exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      have hadj := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
      have hnot := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff, not_or] at hnot
        exact ⟨s(⟨a, Ne.symm hnot.1⟩, ⟨b, Ne.symm hnot.2⟩), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
  omega

/-- Helper: apply a `Fin r` Voss-Zuluaga peeling oracle to any `V` of cardinality `r`. -/
private lemma apply_vz_oracle {k m_max r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hr : Fintype.card V = r) (hr_lo : 2 * k + 1 ≤ r) (hr_hi : r ≤ m_max)
    (h2conn : GraphLib.IsTwoConnected H) (hbip : ¬ H.IsBipartite)
    (hno : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H))
    (hvz : ∀ r' : ℕ, 2 * k + 1 ≤ r' → r' ≤ m_max →
      ∀ (G' : SimpleGraph (Fin r')) [DecidableRel G'.Adj],
        (∀ v : Fin r', (G'.induce {u | u ≠ v}).Connected) → ¬ G'.IsBipartite →
        (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ G')) →
        ∃ v : Fin r', G'.degree v ≤ k) :
    ∃ v : V, H.degree v ≤ k := by
  classical
  let eV : V ≃ Fin r := Fintype.equivFinOfCardEq hr
  let H' : SimpleGraph (Fin r) := SimpleGraph.comap eV.symm H
  let iso : H' ≃g H := { toEquiv := eV.symm, map_rel_iff' := Iff.rfl }
  have h2c' : ∀ v : Fin r, (H'.induce {u | u ≠ v}).Connected := by
    intro v
    have hc := h2conn.2 (eV.symm v)
    have hne_sub : Nonempty ↑({u : Fin r | u ≠ v}) :=
      ⟨⟨eV (Classical.choice hc.nonempty).val, fun h => (Classical.choice hc.nonempty).2 (by
        have := congrArg eV.symm h; simpa using this)⟩⟩
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) hne_sub
    have ha : eV.symm a.val ≠ eV.symm v := fun h => a.2 (eV.symm.injective h)
    have hb : eV.symm b.val ≠ eV.symm v := fun h => b.2 (eV.symm.injective h)
    obtain ⟨p⟩ := hc.preconnected ⟨eV.symm a.val, ha⟩ ⟨eV.symm b.val, hb⟩
    let hom : H.induce {u : V | u ≠ eV.symm v} →g H'.induce {u : Fin r | u ≠ v} :=
      ⟨fun x => ⟨eV x.val, fun h => x.2 (by have := congrArg eV.symm h; simpa using this)⟩,
       fun {x y} hxy => by change H.Adj (eV.symm (eV x.val)) (eV.symm (eV y.val)); simpa using hxy⟩
    have hmap := p.map hom
    have ha' : hom ⟨eV.symm a.val, ha⟩ = a := Subtype.ext (by simp [hom])
    have hb' : hom ⟨eV.symm b.val, hb⟩ = b := Subtype.ext (by simp [hom])
    exact ⟨ha' ▸ hb' ▸ hmap⟩
  have hnb' : ¬ H'.IsBipartite := fun ⟨col⟩ => hbip ⟨col.comp iso.symm.toHom⟩
  have hno' : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H') :=
    fun L hL ho hc => hno L hL ho (copy_iso iso hc)
  obtain ⟨v0, hv0_deg⟩ := hvz r hr_lo hr_hi H' h2c' hnb' hno'
  exact ⟨eV.symm v0, by have hdeq : H'.degree v0 = H.degree (eV.symm v0) := (iso.degree_eq v0).symm; omega⟩

/-! ### Part 1: Universal Crude Edge Bound (`1 <= r <= 6*k`) -/

private lemma crude_combine (k r a b ea eb : ℕ) (hk : 5 ≤ k)
    (h1a : 1 ≤ a) (h1b : 1 ≤ b) (hr : r ≤ 6 * k) (hsum : a + b ≤ r + 1)
    (hea : 4 * ea ≤ if 4 * k - 1 ≤ a then a * a else 4 * k * (a - 1))
    (heb : 4 * eb ≤ if 4 * k - 1 ≤ b then b * b else 4 * k * (b - 1)) :
    4 * (ea + eb) ≤ if 4 * k - 1 ≤ r then r * r else 4 * k * (r - 1) := by
  have h1r : 1 ≤ r := by omega
  have h14k : 1 ≤ 4 * k := by omega
  by_cases hrr : 4 * k - 1 ≤ r <;> by_cases ha : 4 * k - 1 ≤ a <;> by_cases hb : 4 * k - 1 ≤ b <;>
    simp only [hrr, ha, hb, ↓reduceIte] at hea heb ⊢
  · exfalso; omega
  · have hle : a + (b - 1) ≤ r := by omega
    zify [h1a, h1b, h1r, h14k] at hea heb hle ha hb hrr hk hr hsum ⊢
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ b - 1 by omega) (show (0 : ℤ) ≤ 2 * a + b - 1 - 4 * k by omega)]
  · have hle : b + (a - 1) ≤ r := by omega
    zify [h1a, h1b, h1r, h14k] at hea heb hle ha hb hrr hk hr hsum ⊢
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ a - 1 by omega) (show (0 : ℤ) ≤ 2 * b + a - 1 - 4 * k by omega)]
  · zify [h1a, h1b, h1r, h14k] at hea heb ha hb hrr hk hr hsum ⊢
    nlinarith [sq_nonneg ((r : ℤ) - 2 * k)]
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · zify [h1a, h1b, h1r, h14k] at hea heb ha hb hrr hk hr hsum ⊢
    nlinarith

/-- For ANY `C_{>= 2k+1}`-odd-free graph `H` on `1 <= r <= m_max <= 6*k` vertices (`k >= 250`):
`4 * e(H) <= if 4*k - 1 <= r then r^2 else 4*k*(r - 1)`. -/
theorem c_odd_free_crude_bound {k m_max : ℕ} (hk : 5 ≤ k) (hm_max : m_max ≤ 6 * k)
    (hvz : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m_max →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
        ∃ v : Fin r, H.degree v ≤ k) :
    ∀ (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      Fintype.card V = r → 1 ≤ r → r ≤ m_max →
      (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
      4 * H.edgeFinset.card ≤ if 4 * k - 1 ≤ r then r * r else 4 * k * (r - 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro V _ _ H _ hr h1 hrhi hno
    by_cases hr1 : r = 1
    · have he0 : H.edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj := SimpleGraph.mem_edgeFinset.mp he
          have : a = b := Fintype.card_le_one_iff.mp (by omega) a b
          subst this; exact H.loopless.irrefl a hadj
      omega
    · have hr2 : 2 ≤ Fintype.card V := by omega
      have hno_sub : ∀ (U : Set V), ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H.induce U) :=
        fun U L hL ho hc => hno L hL ho (copy_induce_to_graph hc)
      rcases GraphLib.exists_split_or_twoConn H hr2 with
        ⟨A, B, hcov, hinter, hA1, hAlt, hB1, hBlt, hno_cross⟩ |
        ⟨A, B, c, hcov, hinter, hA2, hAlt, hB2, hBlt, hno_cross⟩ |
        ⟨hcard2, _⟩ |
        h2conn
      · -- Disconnected
        have hsum_ab : A.card + B.card = r := by
          have := Finset.card_union_add_card_inter A B
          rw [hcov, hinter, Finset.card_univ, Finset.card_empty] at this; omega
        have heq := GraphLib.card_edgeFinset_split H A B hcov (by rw [hinter]; simp)
          (fun x hx y hy _ _ => hno_cross x hx y hy)
        have hihA := ih A.card (by omega) (H.induce (A : Set V)) (Fintype.card_coe A) hA1 (by omega) (hno_sub _)
        have hihB := ih B.card (by omega) (H.induce (B : Set V)) (Fintype.card_coe B) hB1 (by omega) (hno_sub _)
        rw [heq]; exact crude_combine k r A.card B.card _ _ hk hA1 hB1 (by omega) (by omega) hihA hihB
      · -- Cut-vertex
        have hsum_ab : A.card + B.card = r + 1 := by
          have := Finset.card_union_add_card_inter A B
          rw [hcov, hinter, Finset.card_univ, Finset.card_singleton] at this; omega
        have heq := GraphLib.card_edgeFinset_split H A B hcov (by rw [hinter]; simp)
          (fun x hx y hy hxB hyA => hno_cross x hx y hy
            (fun h => hxB (by have := Finset.mem_singleton.mpr h; rw [← hinter] at this; exact (Finset.mem_inter.mp this).2))
            (fun h => hyA (by have := Finset.mem_singleton.mpr h; rw [← hinter] at this; exact (Finset.mem_inter.mp this).1)))
        have hihA := ih A.card (by omega) (H.induce (A : Set V)) (Fintype.card_coe A) (by omega) (by omega) (hno_sub _)
        have hihB := ih B.card (by omega) (H.induce (B : Set V)) (Fintype.card_coe B) (by omega) (by omega) (hno_sub _)
        rw [heq]; exact crude_combine k r A.card B.card _ _ hk (by omega) (by omega) (by omega) (by omega) hihA hihB
      · -- K_2
        have hr_eq2 : r = 2 := by omega
        have he_le : H.edgeFinset.card ≤ 1 := by
          have hsum := H.sum_degrees_eq_twice_card_edges
          have hle : ∑ v : V, H.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
            Finset.sum_le_sum (fun v _ => by have := H.degree_lt_card_verts v; omega)
          rw [Finset.sum_const, Finset.card_univ, hcard2, smul_eq_mul] at hle; omega
        subst hr_eq2; split_ifs <;> omega
      · -- 2-connected
        by_cases hbip : H.IsBipartite
        · obtain ⟨c⟩ := hbip
          let X := (Finset.univ : Finset V).filter (fun v => c v = 0)
          let Y := (Finset.univ : Finset V).filter (fun v => c v = 1)
          have hdisj : Disjoint X Y := by
            rw [Finset.disjoint_left]; intro v hvX hvY
            have h0 := (Finset.mem_filter.mp hvX).2; have h1 := (Finset.mem_filter.mp hvY).2
            rw [h0] at h1; exact absurd h1 (by decide)
          have hXY_sum : X.card + Y.card = r := by
            have hcov : X ∪ Y = Finset.univ := by
              ext v; simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact fin2_cases (c v)
            rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ, hr]
          have he_eq := bip_card_edgeFinset_eq H c
          have he_le : H.edgeFinset.card ≤ X.card * Y.card := by
            rw [he_eq]
            calc ∑ x ∈ X, (Y.filter (H.Adj x)).card
                ≤ ∑ _x ∈ X, Y.card := Finset.sum_le_sum (fun x _ => Finset.card_filter_le _ _)
              _ = X.card * Y.card := by rw [Finset.sum_const, smul_eq_mul]
          have h4xy : 4 * (X.card * Y.card) ≤ r * r := by
            have : (4 * (X.card * Y.card) : ℤ) ≤ (r : ℤ) * (r : ℤ) := by
              have hsumz : (X.card : ℤ) + (Y.card : ℤ) = (r : ℤ) := by exact_mod_cast hXY_sum
              nlinarith [sq_nonneg ((X.card : ℤ) - (Y.card : ℤ))]
            exact_mod_cast this
          split_ifs with hbig
          · omega
          · have hrr : r * r ≤ 4 * k * (r - 1) := by
              have : (r : ℤ) * (r : ℤ) ≤ 4 * (k : ℤ) * ((r : ℤ) - 1) := by
                have h1 : (2 : ℤ) ≤ (r : ℤ) := by omega
                have h2 : (r : ℤ) ≤ 4 * (k : ℤ) - 2 := by omega
                nlinarith
              have hcast : (4 * k * (r - 1) : ℤ) = 4 * (k : ℤ) * ((r : ℤ) - 1) := by
                ring
              exact_mod_cast (show (r * r : ℤ) ≤ (4 * k * (r - 1) : ℤ) by linarith)
            omega
        · by_cases hr_lo : r ≤ 2 * k
          · have hsum := H.sum_degrees_eq_twice_card_edges
            have hle : ∑ v : V, H.degree v ≤ r * (r - 1) := by
              calc ∑ v : V, H.degree v ≤ ∑ _v : V, (r - 1) :=
                    Finset.sum_le_sum (fun v _ => by have := H.degree_lt_card_verts v; omega)
                _ = r * (r - 1) := by rw [Finset.sum_const, Finset.card_univ, hr, smul_eq_mul]
            rw [if_neg (by omega)]
            have hmul : r * (r - 1) ≤ (2 * k) * (r - 1) := Nat.mul_le_mul_right _ hr_lo
            have h2k : 2 * ((2 * k) * (r - 1)) = 4 * k * (r - 1) := by ring
            omega
          · obtain ⟨v, hv_deg⟩ := apply_vz_oracle H hr (by omega) hrhi h2conn hbip hno hvz
            have hdel := card_edgeFinset_del_vertex H v
            have hcard_sub : Fintype.card {u : V // u ≠ v} = r - 1 := by
              have h1 : Fintype.card {u : V // u ≠ v} = (Finset.univ.erase v).card :=
                Fintype.card_of_subtype (Finset.univ.erase v) (fun u => by simp)
              rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hr]
            have hih_del := ih (r - 1) (by omega) (H.induce {u : V | u ≠ v}) hcard_sub (by omega) (by omega) (hno_sub _)
            rw [hdel]
            have h1rm : 1 ≤ r - 1 := by omega
            have h1r : 1 ≤ r := by omega
            have h14k : 1 ≤ 4 * k := by omega
            split_ifs at hih_del ⊢ <;>
              zify [h1rm, h1r, h14k] at * <;>
              nlinarith

/-! ### Part 2: Bipartite DFLY Peeling Dichotomy (`dfly_bip_peel_dichotomy`) -/


/-- Helper: lift an AsymDFLY core `(A, B)` from `H.induce U` back to `H`. -/
private lemma lift_dfly_core {V : Type*} [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {U : Set V} {A B : Finset ↑U} (hdisj : Disjoint A B)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter ((H.induce U).Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter ((H.induce U).Adj b)).card) :
    let A' := A.map ⟨Subtype.val, Subtype.val_injective⟩
    let B' := B.map ⟨Subtype.val, Subtype.val_injective⟩
    Disjoint A' B' ∧ A'.card = A.card ∧ B'.card = B.card ∧
    (∀ a ∈ A', (B'.card + 1) / 2 + 1 ≤ (B'.filter (H.Adj a)).card) ∧
    (∀ b ∈ B', (A'.card + 1) / 2 + 1 ≤ (A'.filter (H.Adj b)).card) := by
  intro A' B'
  have hdisj' : Disjoint A' B' := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hxB
    exact Finset.disjoint_left.mp hdisj ha ((Subtype.ext hab.symm) ▸ hb)
  refine ⟨hdisj', Finset.card_map _, Finset.card_map _, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    have h1 := hdegA a ha
    have hcard : (B'.filter (H.Adj a.val)).card = (B.filter ((H.induce U).Adj a)).card := by
      refine Finset.card_bij (fun y hy => ⟨y, by
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1; exact b.2⟩) ?_ ?_ ?_
      · intro y hy
        obtain ⟨b, hb, hby⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1
        have hby' : b.val = y := hby
        refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hy).2⟩
        convert hb using 1; exact Subtype.ext hby'.symm
      · intro y1 _ y2 _ heq; exact congrArg Subtype.val heq
      · intro b hb
        exact ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩,
          (Finset.mem_filter.mp hb).2⟩, Subtype.ext rfl⟩
    simpa [B', hcard] using h1
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    have h1 := hdegB b hb
    have hcard : (A'.filter (H.Adj b.val)).card = (A.filter ((H.induce U).Adj b)).card := by
      refine Finset.card_bij (fun x hx => ⟨x, by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hx).1; exact a.2⟩) ?_ ?_ ?_
      · intro x hx
        obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hx).1
        have hax' : a.val = x := hax
        refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hx).2⟩
        convert ha using 1; exact Subtype.ext hax'.symm
      · intro x1 _ x2 _ heq; exact congrArg Subtype.val heq
      · intro a ha
        exact ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩,
          (Finset.mem_filter.mp ha).2⟩, Subtype.ext rfl⟩
    simpa [A', hcard] using h1

/-- Helper: combine a SubB side `A1` (`r1` vertices) with a linear side `A2` (`r2` vertices, `8*e(A2) <= 8*k*(r2 - 1)`)
where `r1 + r2 <= r + 1`. -/
private lemma combine_subB_linear (k r r1 r2 a b e1 e2 : ℕ)
    (hr12 : r1 + r2 ≤ r + 1) (hr1 : a + b ≤ r1) (hr2 : 1 ≤ r2) (_h1r : r1 ≤ r)
    (he1 : 8 * e1 ≤ r1 * r1 + 4 * a * b + 4 * r1 ∨
           8 * e1 ≤ (a + b) * (a + b) + 4 * a * b + 8 * k * (r1 - (a + b)) + 4 * r1)
    (he2 : 8 * e2 ≤ 8 * k * (r2 - 1)) :
    8 * (e1 + e2) ≤ r * r + 4 * a * b + 4 * r ∨
    8 * (e1 + e2) ≤ (a + b) * (a + b) + 4 * a * b + 8 * k * (r - (a + b)) + 4 * r := by
  rcases he1 with hsq | hlin
  · by_cases hr1_ge : 4 * k ≤ r1
    · left
      have hdiff : r1 * r1 + 8 * k * (r2 - 1) ≤ r * r := by
        have hle : r1 + (r2 - 1) ≤ r := by omega
        nlinarith
      omega
    · right
      have hsq_le : r1 * r1 ≤ (a + b) * (a + b) + 8 * k * (r1 - (a + b)) := by
        have : ((r1 : ℤ) * (r1 : ℤ)) ≤ ((a + b : ℤ) * (a + b : ℤ)) + 8 * (k : ℤ) * ((r1 : ℤ) - (a + b : ℤ)) := by
          have : 0 ≤ ((r1 : ℤ) - (a + b : ℤ)) * (8 * (k : ℤ) - (r1 : ℤ) - (a + b : ℤ)) := by
            apply mul_nonneg <;> omega
          nlinarith
        have hcast : ((a + b) * (a + b) + 8 * k * (r1 - (a + b)) : ℤ) =
            (a + b : ℤ) * (a + b : ℤ) + 8 * (k : ℤ) * ((r1 : ℤ) - (a + b : ℤ)) := by
          ring
        exact_mod_cast (show (r1 * r1 : ℤ) ≤ ((a + b) * (a + b) + 8 * k * (r1 - (a + b)) : ℤ) by linarith)
      have hadd : 8 * k * (r1 - (a + b)) + 8 * k * (r2 - 1) ≤ 8 * k * (r - (a + b)) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      omega
  · right
    have hadd : 8 * k * (r1 - (a + b)) + 8 * k * (r2 - 1) ≤ 8 * k * (r - (a + b)) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega



/-! ### Part 3: Generic Finite-DP Bipartite Peeling & Block-Cut Induction (`OddCaseA_FA`) -/

end OddCaseAFA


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

/-- Exact Theorem D1 for general odd `n` (`11 <= n < L`, `L` odd):
when `G[U]` contains no odd cycle of length in `[n, L - 2]`, every even chord gap in `[n - 1, L - 3]`
is forbidden, leaving `M = (n - 5) / 2` active even gaps in `[4, n - 3]`, grouped into `q = M / 3`
triples (`<= L` each) + `r = M % 3` singletons (`<= (L - 1) / 2` each). -/
theorem thm_d1_chord_exact_n {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {n L : ℕ} [NeZero L]
    (hn_odd : Odd n) (hn_ge : 11 ≤ n) (hL_odd : Odd L) (hn_lt : n < L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno_all : ∀ L' : ℕ, Odd L' → n ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U)) :
    ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤
      2 * (L + 2 + ((n - 5) / 2 / 3) * L + ((n - 5) / 2 % 3) * ((L - 1) / 2)) := by
  have hL_ge : 13 ≤ L := by rcases hn_odd with ⟨a, rfl⟩; rcases hL_odd with ⟨b, rfl⟩; omega
  have hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U) := by
    refine hno_all (L - 2) ?_ ?_ (by omega)
    · rcases hL_odd with ⟨b, rfl⟩; exact ⟨b - 1, by omega⟩
    · rcases hn_odd with ⟨a, rfl⟩; rcases hL_odd with ⟨b, rfl⟩; omega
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
  -- Bound Eeven by L (cycle edges) + 2 (gap 2) + sum over M = (n - 5)/2 even gaps in [4, n - 3]
  rcases hL_odd with ⟨m, hmL⟩
  rcases hn_odd with ⟨k, hkn⟩
  let M := (n - 5) / 2
  have hM_eq2 : 2 * M = n - 5 := by dsimp only [M]; omega
  let F : ℕ → ℕ := fun t => ((Finset.univ : Finset (ZMod L)).filter (fun s => hasChZ G fz inv2 s (4 + 2 * t))).card
  have hEeven_le : Eeven.card ≤ L + 2 + ∑ t ∈ Finset.range M, F t := by
    let E_cyc := Eeven.filter (fun p => (p.2 - p.1).val = L - 1)
    let E_g2 := Eeven.filter (fun p => (p.2 - p.1).val = 2)
    let E_mid := Eeven.filter (fun p => 4 ≤ (p.2 - p.1).val ∧ (p.2 - p.1).val ≤ n - 3)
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
      -- Any even gap g in [n - 1, L - 3] yields an odd cycle of length g + 1 in [n, L - 2]!
      have hlt_n1 : (p.2 - p.1).val ≠ L - 1 → (p.2 - p.1).val ≤ n - 3 := by
        intro hneL1
        by_contra hbig
        have hg_lo : n - 1 ≤ (p.2 - p.1).val := by omega
        have hg_hi : (p.2 - p.1).val ≤ L - 3 := by omega
        let g := (p.2 - p.1).val
        have hp2 : p.2 = ⟨(p.1.val + g) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          apply Fin.ext
          have hadd := Fin.val_add p.1 (p.2 - p.1)
          rw [add_sub_cancel] at hadd
          exact hadd
        have hch : G.Adj (f p.1) (f ⟨(p.1.val + g) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
          rwa [← hp2]
        have hcyc := odd_cycle_of_even_chord (by omega) f hmem hadj p.1 g (by omega) (by omega) hch
        exact hno_all (g + 1) ⟨g / 2, by omega⟩ (by omega) (by omega) hcyc
      by_cases hL1 : (p.2 - p.1).val = L - 1
      · left; exact ⟨hp, hL1⟩
      · by_cases h2 : (p.2 - p.1).val = 2
        · right; left; exact ⟨hp, h2⟩
        · right; right; exact ⟨hp, by omega, hlt_n1 hL1⟩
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
  have hsum_M : ∑ t ∈ Finset.range M, F t ≤ q * L + r * ((L - 1) / 2) := by
    have hM_eq : M = 3 * q + r := (Nat.div_add_mod M 3).symm
    have hsingle_half : ∀ t : ℕ, t < M → F t ≤ (L - 1) / 2 := by
      intro t ht; have := hsingle_F t ht; omega
    have hhr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hhr with hr0 | hr1 | hr2
    · rw [show M = 3 * q by omega, hr0]; have := hsum_range q (by omega); omega
    · rw [show M = 3 * q + 1 by omega, hr1, Finset.sum_range_succ]
      have := hsum_range q (by omega); have := hsingle_half (3 * q) (by omega); omega
    · rw [show M = (3 * q + 1) + 1 by omega, hr2, Finset.sum_range_succ, Finset.sum_range_succ]
      have := hsum_range q (by omega); have := hsingle_half (3 * q) (by omega)
      have := hsingle_half (3 * q + 1) (by omega); omega
  change Eord.card ≤ 2 * (L + 2 + q * L + r * ((L - 1) / 2))
  omega

/-- Polynomial Theorem D1 for general odd `n` (`11 <= n < L`, `L` odd):
`3 * |{(x, y) : G.Adj (f x) (f y)}| <= (n + 3) * L + 6` (equivalently `6 * e(O) <= (n + 3) * L + 6`). -/
theorem thm_d1_chord_bound_n {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {n L : ℕ} [NeZero L]
    (hn_odd : Odd n) (hn_ge : 11 ≤ n) (hL_odd : Odd L) (hn_lt : n < L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno_all : ∀ L' : ℕ, Odd L' → n ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U)) :
    3 * ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤
      (n + 3) * L + 6 := by
  have hex := thm_d1_chord_exact_n hn_odd hn_ge hL_odd hn_lt f hmem hadj hno_all
  set M := (n - 5) / 2
  set q := M / 3
  set r := M % 3
  have hqr : 3 * q + r = M := Nat.div_add_mod M 3
  have hr_lt : r < 3 := Nat.mod_lt M (by omega)
  have h2M : 2 * M + 5 = n := by rcases hn_odd with ⟨k, rfl⟩; omega
  have h2half : 2 * ((L - 1) / 2) + 1 = L := by rcases hL_odd with ⟨m, rfl⟩; omega
  have hL13 : 13 ≤ L := by rcases hn_odd with ⟨a, rfl⟩; rcases hL_odd with ⟨b, rfl⟩; omega
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2 <;> nlinarith

/-- Main Theorem D1 (`n = L - 2` specialization): for any odd cycle `O` of odd length `L >= 13` in `G[U]`,
if `¬ (cycleGraph (L - 2) ⊑ G.induce U)`, then
`3 * |{(x, y) : G.Adj (f x) (f y)}| <= L^2 + L + 6` (equivalently `6 * e(O) <= L^2 + L + 6`). -/
theorem thm_d1_chord_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L]
    (hL_odd : Odd L) (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U)) :
    3 * ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤
      L * L + L + 6 := by
  have hn_odd : Odd (L - 2) := by rcases hL_odd with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
  have h1 := thm_d1_chord_bound_n hn_odd (by omega) hL_odd (by omega) f hmem hadj (by
    intro L' hL'_odd hlo hlt
    have hEq : L' = L - 2 := by rcases hL'_odd with ⟨a, rfl⟩; rcases hL_odd with ⟨b, rfl⟩; omega
    rwa [hEq])
  have h2 : (L - 2 + 3) * L + 6 = L * L + L + 6 := by
    have : L - 2 + 3 = L + 1 := by omega
    rw [this]; ring
  omega

end OddCycleLibD1


namespace OddCycleLibC1

open SimpleGraph Finset

/-! ### Section 1: Minimal Cycle-from-List Helpers -/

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

/-! ### Section 2: Single-Vertex Detour & External Degree Bounds (`Lemma 1`) -/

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

/-! ### Section 3: 2-Vertex Non-Crossing (3,3) and Crossing (k1+k2=6) `C_{L-2}` Lemmas -/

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

/-! ### Section 4: Zero-Exhaustion Theorem C1 on `ZMod L` (`8 * min(|A|, |B|) <= 3 * L + 25`) -/

/-- Zero-exhaustion start-block charging on `ZMod L`: if `A' ⊆ ZMod L` (`L >= 13`) avoids `+3` and `+4`,
then for any `q1 ∈ {1, 2}, q2 ∈ {2, 3}` (`q1 ≠ q2`), `5 * |A'| <= 3 * |A' ∪ (A' + q1) ∪ (A' + q2)|`. -/
private lemma start_block_charging_zmod_strong {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A' : Finset (ZMod L))
    (hno3 : ∀ x ∈ A', x + 3 ∉ A') (hno4 : ∀ x ∈ A', x + 4 ∉ A')
    (q1 q2 : ZMod L) (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 2 ∨ q2 = 3) (hq12 : q1 ≠ q2) :
    5 * A'.card + (if q2 = 3 ∧ A'.Nonempty then 1 else 0) ≤
      3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := by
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
  have hlocal : ∀ s ∈ S, 5 * (blk s).card + (if q2 = 3 then 1 else 0) ≤ 3 * (Qblk s).card := by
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
    have hne23 : (2 : ZMod L) ≠ 3 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [show (2 : ZMod L).val = 2 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega),
          show (3 : ZMod L).val = 3 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)] at hv
      omega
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
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ5 : 5 ≤ (Qblk s).card := by simpa using hT
        rw [if_neg hne23]; omega
      · have hT := hcard_from {0, 1, 2, 3, 4, 5} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add s hs_in).2.2 using 1; norm_num
          · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ6 : 6 ≤ (Qblk s).card := by simpa using hT
        rw [if_pos rfl]; omega
      · exact absurd rfl hq12
      · have hT := hcard_from {0, 1, 2, 3, 4, 5} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add s hs_in).2.2 using 1; norm_num
          · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ6 : 6 ≤ (Qblk s).card := by simpa using hT
        rw [if_pos rfl]; omega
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
      split_ifs <;> omega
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
      split_ifs <;> omega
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
      split_ifs <;> omega
  have hQsub : S.biUnion Qblk ⊆ A' ∪ A'.image (· + q1) ∪ A'.image (· + q2) := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨s, _, hzs⟩ := hz
    simp only [Qblk, Finset.mem_union, Finset.mem_image] at hzs ⊢
    rcases hzs with (h0 | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact Or.inl (Or.inl (Finset.mem_filter.mp h0).1)
    · exact Or.inl (Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩)
    · exact Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩
  have hbonus : (if q2 = 3 ∧ A'.Nonempty then 1 else 0) ≤ ∑ _s ∈ S, (if q2 = 3 then 1 else 0) := by
    split_ifs with h1 h2
    · obtain ⟨x, hx⟩ := h1.2
      obtain ⟨s, hs, _⟩ := Finset.mem_biUnion.mp (hcover hx)
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨s, hs⟩
      simpa using hpos
    · exact absurd h1.1 h2
    · simp
    · simp
  calc 5 * A'.card + (if q2 = 3 ∧ A'.Nonempty then 1 else 0)
      ≤ 5 * (S.biUnion blk).card + ∑ _s ∈ S, (if q2 = 3 then 1 else 0) :=
        Nat.add_le_add (Nat.mul_le_mul_left 5 (Finset.card_le_card hcover)) hbonus
    _ ≤ 5 * (∑ s ∈ S, (blk s).card) + ∑ _s ∈ S, (if q2 = 3 then 1 else 0) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 5 Finset.card_biUnion_le) _
    _ = ∑ s ∈ S, (5 * (blk s).card + (if q2 = 3 then 1 else 0)) := by
        rw [Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ∑ s ∈ S, 3 * (Qblk s).card := Finset.sum_le_sum hlocal
    _ = 3 * ∑ s ∈ S, (Qblk s).card := (Finset.mul_sum _ _ _).symm
    _ = 3 * (S.biUnion Qblk).card := by rw [Finset.card_biUnion hQdisj]
    _ ≤ 3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := Nat.mul_le_mul_left 3 (Finset.card_le_card hQsub)

private def inList6 (b0 b3 b4 b7 b8 b10 : Bool) : List ℕ :=
  (if b0 then [0] else []) ++ [2] ++ (if b3 then [3] else []) ++ (if b4 then [4] else []) ++
  [5] ++ (if b7 then [7] else []) ++ (if b8 then [8] else []) ++ (if b10 then [10] else [])

private def ok6 (b0 b3 b4 b7 b8 b10 : Bool) : Bool :=
  let L := inList6 b0 b3 b4 b7 b8 b10
  L.all (fun i =>
    !(L.contains (i + 4)) &&
    (!(L.contains (i + 3)) || i == 2 || i == 4 || i == 5))

private def qCnt6 (b0 b3 b4 b7 b8 b10 : Bool) (q1 q2 : ℕ) : ℕ :=
  let L := inList6 b0 b3 b4 b7 b8 b10
  ((List.range 14).filter (fun j =>
    L.contains j || (q1 ≤ j && L.contains (j - q1)) || (q2 ≤ j && L.contains (j - q2)))).length

private lemma inList6_nodup (b0 b3 b4 b7 b8 b10 : Bool) :
    (inList6 b0 b3 b4 b7 b8 b10).Nodup := by
  cases b0 <;> cases b3 <;> cases b4 <;> cases b7 <;> cases b8 <;> cases b10 <;> decide

private lemma mem_inList6_imp (b0 b3 b4 b7 b8 b10 : Bool) (i : ℕ)
    (h : i ∈ inList6 b0 b3 b4 b7 b8 b10) :
    (b0 = true ∧ i = 0) ∨ i = 2 ∨ (b3 = true ∧ i = 3) ∨ (b4 = true ∧ i = 4) ∨
    i = 5 ∨ (b7 = true ∧ i = 7) ∨ (b8 = true ∧ i = 8) ∨ (b10 = true ∧ i = 10) := by
  revert h
  cases b0 <;> cases b3 <;> cases b4 <;> cases b7 <;> cases b8 <;> cases b10 <;>
    simp [inList6]

private lemma qCnt6_eq_card (b0 b3 b4 b7 b8 b10 : Bool) (Iin : Finset ℕ) (n1 n2 : ℕ)
    (hmem : ∀ i, i ∈ inList6 b0 b3 b4 b7 b8 b10 ↔ i ∈ Iin) :
    qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 =
      ((Finset.range 14).filter (fun j =>
        j ∈ Iin ∨ (n1 ≤ j ∧ j - n1 ∈ Iin) ∨ (n2 ≤ j ∧ j - n2 ∈ Iin))).card := by
  dsimp only [qCnt6]
  let L6 := inList6 b0 b3 b4 b7 b8 b10
  let pred : ℕ → Bool := fun j =>
    L6.contains j || (n1 ≤ j && L6.contains (j - n1)) || (n2 ≤ j && L6.contains (j - n2))
  have hnd : ((List.range 14).filter pred).Nodup := List.Nodup.filter pred List.nodup_range
  change ((List.range 14).filter pred).length = _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext j
  simp only [pred, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem]
  change (j < 14 ∧ ((j ∈ L6 ∨ n1 ≤ j ∧ j - n1 ∈ L6) ∨ n2 ≤ j ∧ j - n2 ∈ L6)) ↔ _
  simp only [L6, hmem]; tauto

private lemma fin6_charging_check :
    ∀ b0 b3 b4 b7 b8 b10 : Bool,
      ok6 b0 b3 b4 b7 b8 b10 = true →
      5 * (inList6 b0 b3 b4 b7 b8 b10).length ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 1 2 + 2 ∧
      5 * (inList6 b0 b3 b4 b7 b8 b10).length + 1 ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 1 3 ∧
      5 * (inList6 b0 b3 b4 b7 b8 b10).length + 1 ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 2 3 := by decide

/-- Full Component Charging Lemma (`THEOREM_C_ALPHA_CROSSING_PROOF.md` Step 3):
for any nonempty dist-4-free `A ⊆ ZMod L` (`L >= 13`) whose `H3(A)` is either empty or contained in
`{y0, y0 + 2, y0 + 3}` for some `y0 ∈ H3(A)`:
- `5 * |A| <= 3 * |A + {0, 1, 2}| + 2`
- `5 * |A| + 1 <= 3 * |A + {0, 1, 3}|` and `5 * |A| + 1 <= 3 * |A + {0, 2, 3}|`. -/
private lemma full_component_charging_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A : Finset (ZMod L)) (hAne : A.Nonempty)
    (hno4 : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ y0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = y0 ∨ x = y0 + 2 ∨ x = y0 + 3)
    (q1 q2 : ZMod L) (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 2 ∨ q2 = 3) (hq12 : q1 ≠ q2) :
    5 * A.card + (if q2 = 3 then 1 else 0) ≤
      3 * (A ∪ A.image (· + q1) ∪ A.image (· + q2)).card + (if q2 = 2 then 2 else 0) := by
  rcases hH3 with hemp | ⟨y0, hy0, hH3_sub⟩
  · have hno3 : ∀ x ∈ A, x + 3 ∉ A := fun x hx hx3 => by
      have hmem : x ∈ A.filter (fun z => z + 3 ∈ A) := Finset.mem_filter.mpr ⟨hx, hx3⟩
      rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty x)
    have h1 := start_block_charging_zmod_strong hL A hno3 hno4 q1 q2 hq1 hq2 hq12
    simp only [hAne, and_true] at h1
    split_ifs at h1 ⊢ <;> omega
  · have hy0A : y0 ∈ A := (Finset.mem_filter.mp hy0).1
    have hy3A : y0 + 3 ∈ A := (Finset.mem_filter.mp hy0).2
    let loI : ℕ := if y0 - 2 ∈ A then 0 else 2
    let hiI : ℕ := if y0 + 6 ∈ A then (if y0 + 8 ∈ A then 10 else 8) else (if y0 + 5 ∈ A then 7 else 5)
    let pos : ℕ → ZMod L := fun i => y0 - 2 + (i : ZMod L)
    have hspan_lt : hiI + 4 - loI ≤ L := by
      by_cases h13 : 14 ≤ L
      · dsimp only [loI, hiI]; split_ifs <;> omega
      · have hL13 : L = 13 := by omega
        by_contra hbig
        have hlo0 : loI = 0 := by dsimp only [loI, hiI] at hbig ⊢; split_ifs at hbig ⊢ <;> omega
        have hhi10 : hiI = 10 := by dsimp only [loI, hiI] at hbig ⊢; split_ifs at hbig ⊢ <;> omega
        have hm2 : y0 - 2 ∈ A := by
          by_contra h; dsimp only [loI] at hlo0; rw [if_neg h] at hlo0; omega
        have hp8 : y0 + 8 ∈ A := by
          by_contra h; dsimp only [hiI] at hhi10; split_ifs at hhi10 <;> omega
        have h8_3 : (y0 + 8) + 3 = y0 - 2 := by
          have h13z : (13 : ZMod L) = 0 := by
            have h1 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
            have h2 : ((13 : ℕ) : ZMod L) = ((L : ℕ) : ZMod L) := congrArg (Nat.cast : ℕ → ZMod L) hL13.symm
            simpa using h2.trans h1
          linear_combination h13z
        have h8H3 : y0 + 8 ∈ A.filter (fun x => x + 3 ∈ A) := Finset.mem_filter.mpr ⟨hp8, h8_3 ▸ hm2⟩
        rcases hH3_sub _ h8H3 with h | h | h
        · have h80 : (8 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h80
          rw [show (8 : ZMod L).val = 8 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 8) (by omega),
              ZMod.val_zero] at hv; omega
        · have h60 : (6 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h60
          rw [show (6 : ZMod L).val = 6 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 6) (by omega),
              ZMod.val_zero] at hv; omega
        · have h50 : (5 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h50
          rw [show (5 : ZMod L).val = 5 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 5) (by omega),
              ZMod.val_zero] at hv; omega
    have hpos_inj : Set.InjOn pos ((Finset.Icc loI (hiI + 3)) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have h0 : (a : ZMod L) = (b : ZMod L) := add_left_cancel hab
      rcases le_total a b with hle | hle
      · have hd : ((b - a : ℕ) : ZMod L) = 0 := by
          rw [Nat.cast_sub hle]; linear_combination -h0
        have hv := congrArg ZMod.val hd
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      · have hd : ((a - b : ℕ) : ZMod L) = 0 := by
          rw [Nat.cast_sub hle]; linear_combination h0
        have hv := congrArg ZMod.val hd
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    let W_in : Finset (ZMod L) := (Finset.Icc loI hiI).image pos
    let A_in : Finset (ZMod L) := A ∩ W_in
    let A_out : Finset (ZMod L) := A \ A_in
    have hdisj_io : Disjoint A_in A_out := disjoint_sdiff_self_right
    have hunion_io : A_in ∪ A_out = A := Finset.union_sdiff_of_subset Finset.inter_subset_left
    have hne_z : ∀ c : ℕ, 1 ≤ c → c < L → (c : ZMod L) ≠ 0 := by
      intro c hc1 hcl h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hcl, ZMod.val_zero] at hv; omega
    have hnot_h3 : ∀ z : ZMod L, z ≠ y0 → z ≠ y0 + 2 → z ≠ y0 + 3 → z + 3 ∈ A → z ∉ A := by
      intro z h0 h2 h3 hz3 hz
      rcases hH3_sub z (Finset.mem_filter.mpr ⟨hz, hz3⟩) with rfl | rfl | rfl
      · exact h0 rfl
      · exact h2 rfl
      · exact h3 rfl
    have hgap_left : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → pos loI - (k : ZMod L) ∉ A := by
      intro k hk1 hk3
      dsimp only [loI, pos]
      split_ifs with hm2
      · have hsimp : y0 - 2 + ((0 : ℕ) : ZMod L) - (k : ZMod L) = y0 - ((k + 2 : ℕ) : ZMod L) := by push_cast; ring
        rw [hsimp]
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · refine hnot_h3 _ (fun h => hne_z 3 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 6 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hy0A using 1; norm_num
        · intro h4; exact hno4 (y0 - 4) (by convert h4 using 1; norm_num) (by convert hy0A using 1; ring)
        · refine hnot_h3 _ (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 7 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 8 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hm2 using 1; norm_num; ring
      · have hsimp : y0 - 2 + ((2 : ℕ) : ZMod L) - (k : ZMod L) = y0 - (k : ZMod L) := by push_cast; ring
        rw [hsimp]
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · intro h1; exact hno4 (y0 - 1) (by simpa using h1) (by convert hy3A using 1; ring)
        · simpa using hm2
        · refine hnot_h3 _ (fun h => hne_z 3 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 6 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hy0A using 1; norm_num
    have hgap_right : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → pos hiI + (k : ZMod L) ∉ A := by
      intro k hk1 hk3
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      dsimp only [hiI, pos]
      split_ifs with h6 h8 h5
      · rcases hk_cases with rfl | rfl | rfl
        · intro h9; exact hnot_h3 (y0 + 6)
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 4 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h9 using 1; norm_num; ring) h6
        · intro h10; exact hno4 (y0 + 6) h6 (by convert h10 using 1; norm_num; ring)
        · intro h11; exact hnot_h3 (y0 + 8)
            (fun h => hne_z 8 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 5 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h11 using 1; norm_num; ring) h8
      · rcases hk_cases with rfl | rfl | rfl
        · intro h7; exact hno4 (y0 + 3) hy3A (by convert h7 using 1; norm_num; ring)
        · intro h8'; exact h8 (by convert h8' using 1; norm_num; ring)
        · intro h9; exact hnot_h3 (y0 + 6)
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 4 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h9 using 1; norm_num; ring) h6
      · rcases hk_cases with rfl | rfl | rfl
        · intro h6'; exact h6 (by convert h6' using 1; norm_num; ring)
        · intro h7; exact hno4 (y0 + 3) hy3A (by convert h7 using 1; norm_num; ring)
        · intro h8'; exact hnot_h3 (y0 + 5)
            (fun h => hne_z 5 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 2 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h8' using 1; norm_num; ring) h5
      · rcases hk_cases with rfl | rfl | rfl
        · intro h4; exact hno4 y0 hy0A (by convert h4 using 1; norm_num; ring)
        · intro h5'; exact h5 (by convert h5' using 1; norm_num; ring)
        · intro h6'; exact h6 (by convert h6' using 1; norm_num; ring)
    have hAout_no3 : ∀ x ∈ A_out, x + 3 ∉ A_out := by
      intro x hx hx3
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have hx3A : x + 3 ∈ A := (Finset.mem_sdiff.mp hx3).1
      have hxnot : x ∉ A_in := (Finset.mem_sdiff.mp hx).2
      have hW_mem : ∀ i : ℕ, loI ≤ i → i ≤ hiI → pos i ∈ W_in := fun i h1 h2 =>
        Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩
      have hlo_le2 : loI ≤ 2 := by dsimp only [loI]; split_ifs <;> omega
      have h5_le_hi : 5 ≤ hiI := by dsimp only [hiI]; split_ifs <;> omega
      rcases hH3_sub x (Finset.mem_filter.mpr ⟨hxA, hx3A⟩) with rfl | rfl | rfl
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 2 hlo_le2 (by omega) using 1; dsimp only [pos]; norm_num⟩)
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 4 (by omega) (by omega) using 1; dsimp only [pos]; norm_num; ring⟩)
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 5 (by omega) h5_le_hi using 1; dsimp only [pos]; norm_num; ring⟩)
    have hAout_no4 : ∀ x ∈ A_out, x + 4 ∉ A_out := fun x hx hx4 =>
      hno4 x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx4).1
    let Qop : Finset (ZMod L) → Finset (ZMod L) := fun X => X ∪ X.image (· + q1) ∪ X.image (· + q2)
    have hQdisj_io : Disjoint (Qop A_in) (Qop A_out) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hmemQ : ∀ X : Finset (ZMod L), z ∈ Qop X → ∃ x ∈ X, ∃ r : ℕ, r ≤ 3 ∧ z = x + (r : ZMod L) := by
        intro X hz
        simp only [Qop, Finset.mem_union, Finset.mem_image] at hz
        rcases hz with (h0 | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
        · exact ⟨z, h0, 0, by omega, by simp⟩
        · rcases hq1 with rfl | rfl
          · exact ⟨x, hx, 1, by omega, by norm_num⟩
          · exact ⟨x, hx, 2, by omega, by norm_num⟩
        · rcases hq2 with rfl | rfl
          · exact ⟨x, hx, 2, by omega, by norm_num⟩
          · exact ⟨x, hx, 3, by omega, by norm_num⟩
      obtain ⟨x1, hx1, r1, hr1, hz_eq1⟩ := hmemQ A_in hz1
      obtain ⟨x2, hx2, r2, hr2, hz_eq2⟩ := hmemQ A_out hz2
      have hx2A : x2 ∈ A := (Finset.mem_sdiff.mp hx2).1
      have hx2not : x2 ∉ W_in := fun hw => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mpr ⟨hx2A, hw⟩)
      obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx1).2
      simp only [Finset.mem_Icc] at hi1
      have hx2_eq : x2 = pos i1 + (r1 : ZMod L) - (r2 : ZMod L) := by linear_combination hz_eq1 - hz_eq2
      by_cases hge : r2 ≤ i1 + r1
      · let j := i1 + r1 - r2
        have hx2_pos : x2 = pos j := by
          rw [hx2_eq]; dsimp only [pos, j]
          rw [Nat.cast_sub hge, Nat.cast_add]; ring
        by_cases hj_lo : j < loI
        · have hk1 : 1 ≤ loI - j := by omega
          have hk3 : loI - j ≤ 3 := by omega
          have hcast : ((loI - j : ℕ) : ZMod L) = (loI : ZMod L) - (j : ZMod L) := Nat.cast_sub (by omega)
          have heq : x2 = pos loI - ((loI - j : ℕ) : ZMod L) := by
            rw [hx2_pos, hcast]; dsimp only [pos]; ring
          exact hgap_left (loI - j) hk1 hk3 (heq ▸ hx2A)
        · by_cases hj_hi : j ≤ hiI
          · exact hx2not (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩, hx2_pos.symm⟩)
          · have hk1 : 1 ≤ j - hiI := by omega
            have hk3 : j - hiI ≤ 3 := by omega
            have hcast : ((j - hiI : ℕ) : ZMod L) = (j : ZMod L) - (hiI : ZMod L) := Nat.cast_sub (by omega)
            have heq : x2 = pos hiI + ((j - hiI : ℕ) : ZMod L) := by
              rw [hx2_pos, hcast]; dsimp only [pos]; ring
            exact hgap_right (j - hiI) hk1 hk3 (heq ▸ hx2A)
      · have hk1 : 1 ≤ loI + r2 - (i1 + r1) := by omega
        have hk3 : loI + r2 - (i1 + r1) ≤ 3 := by omega
        have hcast : ((loI + r2 - (i1 + r1) : ℕ) : ZMod L) = (loI : ZMod L) + (r2 : ZMod L) - ((i1 : ZMod L) + (r1 : ZMod L)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]
        have heq : x2 = pos loI - ((loI + r2 - (i1 + r1) : ℕ) : ZMod L) := by
          rw [hx2_eq, hcast]; dsimp only [pos]; ring
        exact hgap_left (loI + r2 - (i1 + r1)) hk1 hk3 (heq ▸ hx2A)
    have h_out : 5 * A_out.card ≤ 3 * (Qop A_out).card := by
      have h1 := start_block_charging_zmod_strong hL A_out hAout_no3 hAout_no4 q1 q2 hq1 hq2 hq12
      change 5 * A_out.card + _ ≤ 3 * (Qop A_out).card at h1
      omega
    -- Bound A_in via fin6_charging_check (only 6 free booleans)!
    let Iin : Finset ℕ := (Finset.Icc loI hiI).filter (fun i => pos i ∈ A)
    have hAin_card : A_in.card = Iin.card := by
      symm
      refine Finset.card_bij (fun i _ => pos i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩⟩
      · intro a ha b hb hab
        exact hpos_inj
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2; omega⟩)
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2; omega⟩) hab
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, (Finset.mem_inter.mp hz).1⟩, rfl⟩
    have h2in : 2 ∈ Iin := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩,
       by dsimp only [pos]; convert hy0A using 1; norm_num⟩
    have h5in : 5 ∈ Iin := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩,
       by dsimp only [pos]; convert hy3A using 1; norm_num; ring⟩
    have h1out : 1 ∉ Iin := fun h => hno4 (pos 1) (Finset.mem_filter.mp h).2 (by dsimp only [pos]; convert hy3A using 1; norm_num; ring)
    have h6out : 6 ∉ Iin := fun h => hno4 y0 hy0A (by have h' := (Finset.mem_filter.mp h).2; dsimp only [pos] at h'; convert h' using 1; norm_num; ring)
    have h9out : 9 ∉ Iin := fun h => hno4 (y0 + 3) hy3A (by have h' := (Finset.mem_filter.mp h).2; dsimp only [pos] at h'; convert h' using 1; norm_num; ring)
    let b0 := decide (0 ∈ Iin); let b3 := decide (3 ∈ Iin); let b4 := decide (4 ∈ Iin)
    let b7 := decide (7 ∈ Iin); let b8 := decide (8 ∈ Iin); let b10 := decide (10 ∈ Iin)
    let L6 := inList6 b0 b3 b4 b7 b8 b10
    have hL6_nodup : L6.Nodup := inList6_nodup b0 b3 b4 b7 b8 b10
    have hL6_mem : ∀ i : ℕ, i ∈ L6 ↔ i ∈ Iin := by
      intro i
      have hi11 : i ∈ Iin → i ≤ 10 := fun h => by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
        dsimp only [hiI] at this; split_ifs at this <;> omega
      constructor
      · intro h
        have hcases := mem_inList6_imp b0 b3 b4 b7 b8 b10 i h
        rcases hcases with ⟨hb, rfl⟩ | rfl | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | rfl | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩
        · exact of_decide_eq_true hb
        · exact h2in
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
        · exact h5in
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
      · intro hi
        have hle := hi11 hi
        dsimp only [L6, inList6]
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hb : b0 = true := decide_eq_true hi; simp [hb]
        · exact absurd hi h1out
        · simp
        · have hb : b3 = true := decide_eq_true hi; simp [hb]
        · have hb : b4 = true := decide_eq_true hi; simp [hb]
        · simp
        · exact absurd hi h6out
        · have hb : b7 = true := decide_eq_true hi; simp [hb]
        · have hb : b8 = true := decide_eq_true hi; simp [hb]
        · exact absurd hi h9out
        · have hb : b10 = true := decide_eq_true hi; simp [hb]
    have hL6_len : L6.length = Iin.card := by
      rw [← List.toFinset_card_of_nodup hL6_nodup]
      congr 1; ext i; rw [List.mem_toFinset, hL6_mem]
    have hok6 : ok6 b0 b3 b4 b7 b8 b10 = true := by
      dsimp only [ok6]
      rw [List.all_eq_true]
      intro i hi
      have hiIn : i ∈ Iin := (hL6_mem i).mp hi
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.contains_eq_mem,
        decide_eq_false_iff_not, beq_iff_eq]
      constructor
      · intro h4
        have h4I : i + 4 ∈ Iin := (hL6_mem (i + 4)).mp h4
        exact hno4 (pos i) (Finset.mem_filter.mp hiIn).2
          (by have h' := (Finset.mem_filter.mp h4I).2; dsimp only [pos] at h' ⊢; convert h' using 1; push_cast; ring)
      · by_cases h3 : i + 3 ∈ L6
        · have h3I : i + 3 ∈ Iin := (hL6_mem (i + 3)).mp h3
          have hH3i : pos i ∈ A.filter (fun x => x + 3 ∈ A) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiIn).2,
              by have h' := (Finset.mem_filter.mp h3I).2; dsimp only [pos] at h' ⊢; convert h' using 1; push_cast; ring⟩
          have hi_in_icc : i ∈ Finset.Icc loI (hiI + 3) :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hiIn).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiIn).1).2; omega⟩
          rcases hH3_sub (pos i) hH3i with h | h | h
          · left; left; right
            have h2icc : 2 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h2icc (by rw [h]; dsimp only [pos]; norm_num)
          · left; right
            have h4icc : 4 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h4icc (by rw [h]; dsimp only [pos]; norm_num; ring)
          · right
            have h5icc : 5 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h5icc (by rw [h]; dsimp only [pos]; norm_num; ring)
        · left; left; left; exact h3
    have hchk := fin6_charging_check b0 b3 b4 b7 b8 b10 hok6
    have hpopQ_le : ∀ (n1 n2 : ℕ), q1 = (n1 : ZMod L) → q2 = (n2 : ZMod L) → n1 ≤ 3 → n2 ≤ 3 →
        qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 ≤ (Qop A_in).card := by
      intro n1 n2 hn1 hn2 hn1_le hn2_le
      let Jq : Finset ℕ := (Finset.range 14).filter (fun j =>
        j ∈ Iin ∨ (n1 ≤ j ∧ j - n1 ∈ Iin) ∨ (n2 ≤ j ∧ j - n2 ∈ Iin))
      have hJq_eq : qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 = Jq.card :=
        qCnt6_eq_card b0 b3 b4 b7 b8 b10 Iin n1 n2 hL6_mem
      rw [hJq_eq]
      have hJq_icc : ∀ j ∈ Jq, j ∈ Finset.Icc loI (hiI + 3) := by
        intro j hj
        have hor := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_Icc]
        rcases hor with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1; omega
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1; omega
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1; omega
      have hmaps : Set.MapsTo pos (Jq : Set ℕ) (Qop A_in : Set (ZMod L)) := by
        intro j hj
        have hor := (Finset.mem_filter.mp hj).2
        have hmem_Ain : ∀ i ∈ Iin, pos i ∈ A_in := fun i hi =>
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩⟩
        simp only [Finset.mem_coe, Qop, Finset.mem_union, Finset.mem_image]
        rcases hor with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl (hmem_Ain j h0))
        · exact Or.inl (Or.inr ⟨pos (j - n1), hmem_Ain _ h2, by dsimp only [pos]; rw [hn1, Nat.cast_sub h1]; ring⟩)
        · exact Or.inr ⟨pos (j - n2), hmem_Ain _ h2, by dsimp only [pos]; rw [hn2, Nat.cast_sub h1]; ring⟩
      exact Finset.card_le_card_of_injOn pos hmaps (hpos_inj.mono (fun j hj => hJq_icc j hj))
    have h_in : 5 * A_in.card + (if q2 = 3 then 1 else 0) ≤
        3 * (Qop A_in).card + (if q2 = 2 then 2 else 0) := by
      have hlen_eq : A_in.card = (inList6 b0 b3 b4 b7 b8 b10).length := by
        rw [hAin_card, ← hL6_len]
      have hne23 : (2 : ZMod L) ≠ 3 := by
        intro h; have hv := congrArg ZMod.val h
        rw [show (2 : ZMod L).val = 2 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega),
            show (3 : ZMod L).val = 3 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)] at hv; omega
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hq := hpopQ_le 1 2 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_neg hne23, if_pos rfl]; omega
      · have hq := hpopQ_le 1 3 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_pos rfl, if_neg hne23.symm]; omega
      · exact absurd rfl hq12
      · have hq := hpopQ_le 2 3 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_pos rfl, if_neg hne23.symm]; omega
    have hA_card_eq : A.card = A_in.card + A_out.card := by
      rw [← hunion_io, Finset.card_union_of_disjoint hdisj_io]
    have hQsub : Qop A_in ∪ Qop A_out ⊆ Qop A := by
      intro z hz
      have hmono : ∀ X : Finset (ZMod L), X ⊆ A → Qop X ⊆ Qop A := fun X hXA =>
        Finset.union_subset_union (Finset.union_subset_union hXA (Finset.image_subset_image hXA))
          (Finset.image_subset_image hXA)
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact hmono A_in Finset.inter_subset_left h1
      · exact hmono A_out Finset.sdiff_subset h2
    have hQ_card_ge : (Qop A_in).card + (Qop A_out).card ≤ (Qop A).card := by
      rw [← Finset.card_union_of_disjoint hQdisj_io]
      exact Finset.card_le_card hQsub
    change 5 * A.card + (if q2 = 3 then 1 else 0) ≤ 3 * (Qop A).card + (if q2 = 2 then 2 else 0)
    omega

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
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ y0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = y0 ∨ x = y0 + 2 ∨ x = y0 + 3)
    (hcr : ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A →
      ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    5 * A.card + 3 * B.card ≤ 3 * L + 14 := by
  by_cases hAemp : A = ∅
  · subst hAemp
    have hB_le : B.card ≤ L := by simpa [ZMod.card] using Finset.card_le_univ B
    simp; omega
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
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
  -- Combine full_component_charging_zmod on A with (ka, kb)!
  have hfinish : ∀ (ka kb : ℕ), (ka = 1 ∨ ka = 5) → (kb = 2 ∨ kb = 4) →
      3 * ((Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3) +
        (if (ka = 1 ∧ kb = 2) ∨ (ka = 5 ∧ kb = 4) then 2 else 0) ≤
        14 + (if (ka = 1 ∧ kb = 4) ∨ (ka = 5 ∧ kb = 2) then 1 else 0) →
      5 * A.card + 3 * B.card ≤ 3 * L + 14 := by
    intro ka kb hka hkb hbudget
    let AP := A.image (fun x => x - (ka : ZMod L)) ∪
              A.image (fun x => x - (kb : ZMod L)) ∪
              A.image (fun x => x - (3 : ZMod L))
    have hB_AP : (B ∩ AP).card ≤ (Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3 := by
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
        _ ≤ (Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3 := by omega
    have hB_plus_AP : B.card + AP.card ≤ L + ((Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3) := by
      have hu := Finset.card_union_add_card_inter B AP
      have hleL : (B ∪ AP).card ≤ L := by
        have := Finset.card_le_univ (B ∪ AP); simpa [ZMod.card] using this
      omega
    have h5A_le : 5 * A.card + (if (ka = 1 ∧ kb = 4) ∨ (ka = 5 ∧ kb = 2) then 1 else 0) ≤
        3 * AP.card + (if (ka = 1 ∧ kb = 2) ∨ (ka = 5 ∧ kb = 4) then 2 else 0) := by
      have hshift_card : ∀ (m0 q1 q2 : ZMod L),
          (q1 = 1 ∨ q1 = 2) → (q2 = 2 ∨ q2 = 3) → q1 ≠ q2 →
          (∀ x ∈ A, x - m0 ∈ AP ∧ x + q1 - m0 ∈ AP ∧ x + q2 - m0 ∈ AP) →
          5 * A.card + (if q2 = 3 then 1 else 0) ≤ 3 * AP.card + (if q2 = 2 then 2 else 0) := by
        intro m0 q1 q2 hq1 hq2 hq12 hmem_sh
        let Qset := A ∪ A.image (· + q1) ∪ A.image (· + q2)
        have h1 := full_component_charging_zmod hL A hAne hA_no4 hH3 q1 q2 hq1 hq2 hq12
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
        dsimp only [Qset] at hle
        omega
      have hne_z : ∀ a b : ℕ, a < b → b < 5 → (a : ZMod L) ≠ (b : ZMod L) := by
        intro a b hab hb h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      have hne23 : (2 : ZMod L) ≠ 3 := by simpa using hne_z 2 3 (by omega) (by omega)
      rcases hka with rfl | rfl <;> rcases hkb with rfl | rfl
      · have h := hshift_card 3 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_neg hne23, if_pos rfl] at h; simpa using h
      · have h := hshift_card 4 1 3 (Or.inl rfl) (Or.inr rfl) (by simpa using hne_z 1 3 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_pos rfl, if_neg hne23.symm] at h; simpa using h
      · have h := hshift_card 5 2 3 (Or.inr rfl) (Or.inr rfl) (by simpa using hne_z 2 3 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_pos rfl, if_neg hne23.symm] at h; simpa using h
      · have h := hshift_card 5 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)⟩)
        rw [if_neg hne23, if_pos rfl] at h; simpa using h
    omega
  rcases ha15 with (h1e | h5e) | ⟨ha1_le, ha5_le⟩ <;> rcases ha24 with ha2_le | ha4_le
  · exact hfinish 1 2 (Or.inl rfl) (Or.inl rfl) (by simp [h1e]; omega)
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) (by simp [h1e]; omega)
  · exact hfinish 5 2 (Or.inr rfl) (Or.inl rfl) (by simp [h5e]; omega)
  · exact hfinish 5 4 (Or.inr rfl) (Or.inr rfl) (by simp [h5e]; omega)
  · exact hfinish 5 2 (Or.inr rfl) (Or.inl rfl) (by simp; omega)
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) (by simp; omega)

/-- Tight Theorem C1 (`+14`): `8 * min(d(u, O), d(v, O)) <= 3 * L + 14` for all `L >= 13`. -/
theorem thm_c1_pair_bound_14 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    8 * min A.card B.card ≤ 3 * L + 14 := by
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
  -- Either H3(Bz) = ∅ or H3(Az) fits in {x0, x0 + 2, x0 + 3}!
  let H3A := Az.filter (fun x => x + 3 ∈ Az)
  let H3B := Bz.filter (fun x => x + 3 ∈ Bz)
  by_cases hBemp : H3B = ∅
  · have h1 := thm_c1_asym_zmod hL_ge Bz Az (hno4 v hvU hv_out) (hno4 u huU hu_out) (Or.inl hBemp)
      (hcr_gen v u hvU huU huv.symm hv_out hu_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
    have hA_struct : H3A = ∅ ∨
        ∃ x0 ∈ H3A, ∀ x ∈ H3A, x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3 := by
      by_cases hAemp : H3A = ∅
      · exact Or.inl hAemp
      · right
        let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
        have hT_ne : T.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hAemp).image _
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
        let m0 := T.min' hT_ne
        have hm0_mem : m0 ∈ T := Finset.min'_mem T hT_ne
        obtain ⟨x0, hx0, hx0_eq⟩ := Finset.mem_image.mp hm0_mem
        refine ⟨x0, hx0, ?_⟩
        intro x hx
        have htx : (x - y0 + 2).val ∈ T := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hle : m0 ≤ (x - y0 + 2).val := Finset.min'_le T _ htx
        have hlt5 := hT_sub _ htx
        have hm5 := hT_sub _ hm0_mem
        by_cases heq : (x - y0 + 2).val = m0
        · left
          have : x - y0 + 2 = x0 - y0 + 2 := (ZMod.val_injective L) (heq.trans hx0_eq.symm)
          linear_combination this
        · have hno14 := hT_no_adj m0 hm0_mem _ htx (by omega)
          have hdiff : (x - y0 + 2).val - m0 = 2 ∨ (x - y0 + 2).val - m0 = 3 := by omega
          rcases hdiff with hd2 | hd3
          · right; left
            have : x - y0 + 2 = (x0 - y0 + 2) + 2 := (ZMod.val_injective L) (by
              have hz2 : (2 : ZMod L).val = 2 := by simpa using zmod_val_small (L := L) 2 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 2, hx0_eq, hz2, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
          · right; right
            have : x - y0 + 2 = (x0 - y0 + 2) + 3 := (ZMod.val_injective L) (by
              have hz3 : (3 : ZMod L).val = 3 := by simpa using zmod_val_small (L := L) 3 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 3, hx0_eq, hz3, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
    have h1 := thm_c1_asym_zmod hL_ge Az Bz (hno4 u huU hu_out) (hno4 v hvU hv_out) hA_struct
      (hcr_gen u v huU hvU huv hu_out hv_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega

/-- Main Theorem C1 (`+25` compatibility wrapper): `8 * min(d(u, O), d(v, O)) <= 3 * L + 25`. -/
theorem thm_c1_pair_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    8 * min A.card B.card ≤ 3 * L + 25 := by
  have h := thm_c1_pair_bound_14 hL_ge f hmem hadj hno u v huU hvU huv hu_out hv_out
  dsimp only at h ⊢; omega

/-! ### Section 6: `P_2` (`u - w - v`) Pair Bounds (`3 * min <= L + 4` for `d >= 2`, `3 * (|A|+|B|) <= 2 * L` for `d >= 4`) -/

private lemma p2_detour_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v)
    (x : Fin L) (s : ℕ) (hs_lo : 2 ≤ s) (hs_hi : s ≤ L - 1)
    (h1 : G.Adj u (f x))
    (h2 : G.Adj v (f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) :
    cycleGraph (L - s + 4) ⊑ G.induce U := by
  let A := cycArc f (x.val + s) (L - s + 1)
  let vs := u :: w :: v :: A
  have hlen : vs.length = L - s + 4 := by simp [vs, A, cycArc_length]
  have hnotA : ∀ z : V, (∀ j, f j ≠ z) → z ∉ A := by
    intro z hz hmemA
    simp only [A, cycArc, List.mem_map] at hmemA
    obtain ⟨_, _, heq⟩ := hmemA
    exact hz _ heq
  have hnodup : vs.Nodup := by
    simp only [vs, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨huw, huv, hnotA u hu_out⟩, ⟨hwv, hnotA w hw_out⟩, hnotA v hv_out, cycArc_nodup f _ _ (by omega)⟩
  have hvs_mem : ∀ z ∈ vs, z ∈ U := by
    intro z hz
    simp only [vs, List.mem_cons, A, cycArc, List.mem_map] at hz
    rcases hz with rfl | rfl | rfl | ⟨_, _, rfl⟩
    · exact huU
    · exact hwU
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
    have h123 : ([u, w, v] : List V).IsChain G.Adj := by
      simp [hadj_uw, hadj_wv]
    have : vs = [u, w, v] ++ A := rfl
    rw [this]
    apply isChain_append [u, w, v] A h123 (cycArc_chain (by omega) f hadj _ _)
    intro _ _; simp only [List.getLast_cons, List.getLast_singleton, hA_head]; exact h2
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne : vs ≠ [] := List.cons_ne_nil u _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    have hne2 : (v :: A) ≠ [] := List.cons_ne_nil v A
    have hne3 : (w :: v :: A) ≠ [] := List.cons_ne_nil w (v :: A)
    simp only [vs, List.getLast_cons hne3, List.getLast_cons hne2, List.getLast_cons hA_ne, List.head_cons, hA_last]
    exact h1.symm
  have hcyc := cycleGraph_of_nodup_list (U := U) vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma zmod_eq_add_nat_of_val {L : ℕ} [NeZero L] (a b : ZMod L) (k : ℕ) (hk : k < L)
    (h : (a - b).val = k) : a = b + (k : ZMod L) := by
  have hsub : a - b = (k : ZMod L) := (ZMod.val_injective L) (by rw [h, ZMod.val_natCast_of_lt hk])
  linear_combination hsub

private lemma p2_shift_expansion_ge {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A : Finset (ZMod L)) (hno4A : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3)
    (s1 s2 : ℕ) (hs1 : s1 = 1 ∨ s1 = 5) (hs2 : s2 = 2 ∨ s2 = 4) :
    let P := A.image (fun a => a - (s1 : ZMod L)) ∪ A.image (fun a => a - (s2 : ZMod L)) ∪
             A.image (fun a => a - 3) ∪ A.image (fun a => a - 6)
    2 * A.card ≤ P.card + 1 := by
  intro P
  let Q := P.image (fun z => z + 6)
  have hQcard : Q.card = P.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hA0 : A ⊆ Q := by
    intro a ha
    refine Finset.mem_image.mpr ⟨a - 6, ?_, by ring⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hA3 : A.image (fun a => a + 3) ⊆ Q := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨a - 3, ?_, by ring⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  have hAq : ∀ q : ℕ, (q = 6 - s1 ∨ q = 6 - s2) → ∀ a ∈ A, a + (q : ZMod L) ∈ Q := by
    intro q hq a ha
    rcases hq with rfl | rfl
    · refine Finset.mem_image.mpr ⟨a - (s1 : ZMod L), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
      · rcases hs1 with rfl | rfl <;> norm_num <;> ring
    · refine Finset.mem_image.mpr ⟨a - (s2 : ZMod L), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
      · rcases hs2 with rfl | rfl <;> norm_num <;> ring
  let H3 := A.filter (fun x => x + 3 ∈ A)
  let U0 := A ∪ A.image (fun a => a + 3)
  have hU0_sub : U0 ⊆ Q := Finset.union_subset hA0 hA3
  have hU0_card : U0.card + H3.card = 2 * A.card := by
    have h1 := Finset.card_union_add_card_inter A (A.image (fun a => a + 3))
    have h2 : (A.image (fun a => a + 3)).card = A.card :=
      Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have h3 : (A ∩ A.image (fun a => a + 3)).card = H3.card := by
      refine Finset.card_bij (fun z _ => z - 3) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_inter] at hz
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hz.2
        have haz : z - 3 = a := by linear_combination haeq.symm
        rw [haz]; exact Finset.mem_filter.mpr ⟨ha, haeq.symm ▸ hz.1⟩
      · intro a _ b _ h; linear_combination h
      · intro x hx
        have hxf := Finset.mem_filter.mp hx
        exact ⟨x + 3, Finset.mem_inter.mpr ⟨hxf.2, Finset.mem_image.mpr ⟨x, hxf.1, rfl⟩⟩, by ring⟩
    dsimp only [U0]; rw [h2, h3] at h1; omega
  have hU0_le : U0.card ≤ Q.card := Finset.card_le_card hU0_sub
  by_cases hH3_le1 : H3.card ≤ 1
  · omega
  · rcases hH3 with hE | ⟨x0, hx0, hx0_all⟩
    · have hE' : H3 = ∅ := hE
      rw [hE', Finset.card_empty] at hH3_le1; omega
    · have hx0A : x0 ∈ A := (Finset.mem_filter.mp hx0).1
      have hx0_3A : x0 + 3 ∈ A := (Finset.mem_filter.mp hx0).2
      have hnot_both : ¬ (x0 + 2 ∈ H3 ∧ x0 + 3 ∈ H3) := by
        intro ⟨h2, h3⟩
        have ha2 : x0 + 2 ∈ A := (Finset.mem_filter.mp h2).1
        have ha6 : (x0 + 3) + 3 ∈ A := (Finset.mem_filter.mp h3).2
        exact hno4A (x0 + 2) ha2 (by convert ha6 using 1; ring)
      have hH3_le2 : H3.card ≤ 2 := by
        by_cases h2 : x0 + 2 ∈ H3
        · have hsub : H3 ⊆ {x0, x0 + 2} := by
            intro x hx
            rcases hx0_all x hx with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd ⟨h2, hx⟩ hnot_both
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        · have hsub : H3 ⊆ {x0, x0 + 3} := by
            intro x hx
            rcases hx0_all x hx with rfl | rfl | rfl
            · simp
            · exact absurd hx h2
            · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      -- Show there exists a witness z ∈ Q \ U0 so U0.card + 1 ≤ Q.card!
      have hex_wit : ∃ z ∈ Q, z ∉ U0 := by
        have hnotU0 : ∀ z : ZMod L, z ∉ A → z - 3 ∉ A → z ∉ U0 := by
          intro z hz1 hz2 hmem
          rcases Finset.mem_union.mp hmem with hA | hA3'
          · exact hz1 hA
          · obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hA3'
            exact hz2 (by convert ha using 1; linear_combination -haeq)
        by_cases h2 : x0 + 2 ∈ H3
        · have ha2 : x0 + 2 ∈ A := (Finset.mem_filter.mp h2).1
          have ha5 : x0 + 5 ∈ A := by convert (Finset.mem_filter.mp h2).2 using 1; ring
          refine ⟨x0 + 4, ?_, hnotU0 _ (hno4A x0 hx0A) ?_⟩
          · rcases hs2 with rfl | rfl
            · exact hAq 4 (Or.inr rfl) x0 hx0A
            · convert hAq 2 (Or.inr rfl) (x0 + 2) ha2 using 1; norm_num; ring
          · intro h1
            have h1' : x0 + 1 ∈ A := by convert h1 using 1; ring
            exact hno4A (x0 + 1) h1' (by convert ha5 using 1; ring)
        · have h3 : x0 + 3 ∈ H3 := by
            by_contra h3
            have hsub : H3 ⊆ {x0} := by
              intro x hx
              rcases hx0_all x hx with rfl | rfl | rfl
              · simp
              · exact absurd hx h2
              · exact absurd hx h3
            have := Finset.card_le_card hsub; simp at this; omega
          have ha6 : x0 + 6 ∈ A := by convert (Finset.mem_filter.mp h3).2 using 1; ring
          have hno2 : x0 + 2 ∉ A := fun hm => hno4A (x0 + 2) hm (by convert ha6 using 1; ring)
          have hno4 : x0 + 4 ∉ A := hno4A x0 hx0A
          have hno7 : x0 + 7 ∉ A := fun hm => hno4A (x0 + 3) hx0_3A (by convert hm using 1; ring)
          rcases hs1 with rfl | rfl
          · rcases hs2 with rfl | rfl
            · -- Q has 4, 5
              by_cases h1 : x0 + 1 ∈ A
              · refine ⟨x0 + 5, ?_, hnotU0 _ (fun hm => hno4A (x0 + 1) h1 (by convert hm using 1; ring)) (by convert hno2 using 1; ring)⟩
                exact hAq 5 (Or.inl rfl) x0 hx0A
              · refine ⟨x0 + 4, ?_, hnotU0 _ hno4 (by convert h1 using 1; ring)⟩
                exact hAq 4 (Or.inr rfl) x0 hx0A
            · -- Q has 2, 5
              by_cases h5 : x0 + 5 ∈ A
              · refine ⟨x0 + 7, ?_, hnotU0 _ hno7 (by convert hno4 using 1; ring)⟩
                convert hAq 2 (Or.inr rfl) (x0 + 5) h5 using 1; norm_num; ring
              · refine ⟨x0 + 5, ?_, hnotU0 _ h5 (by convert hno2 using 1; ring)⟩
                exact hAq 5 (Or.inl rfl) x0 hx0A
          · -- Q has 1 (and 2 or 4)
            by_cases h1 : x0 + 1 ∈ A
            · refine ⟨x0 + 5, ?_, hnotU0 _ (fun hm => hno4A (x0 + 1) h1 (by convert hm using 1; ring)) (by convert hno2 using 1; ring)⟩
              rcases hs2 with rfl | rfl
              · convert hAq 4 (Or.inr rfl) (x0 + 1) h1 using 1; norm_num; ring
              · convert hAq 2 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring
            · refine ⟨x0 + 4, ?_, hnotU0 _ hno4 (by convert h1 using 1; ring)⟩
              convert hAq 1 (Or.inl rfl) (x0 + 3) hx0_3A using 1; norm_num; ring
      obtain ⟨z, hzQ, hzU0⟩ := hex_wit
      have hss : insert z U0 ⊆ Q := Finset.insert_subset_iff.mpr ⟨hzQ, hU0_sub⟩
      have hcard := Finset.card_le_card hss
      rw [Finset.card_insert_of_notMem hzU0] at hcard
      omega

private lemma p2_cr_window {L : ℕ} [NeZero L] (hL : 13 ≤ L) (k1 k2 : ℕ)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hks : k1 + k2 = 6)
    (y1 y2 : ZMod L) (hncr : ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    (y2 - y1 + ((k2 - 1 : ℕ) : ZMod L)).val < 5 := by
  have hlt := ZMod.val_lt (y2 - y1)
  have hk2_val : (((k2 - 1 : ℕ) : ZMod L)).val = k2 - 1 := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.val_add, hk2_val]
  by_cases h1 : (y2 - y1).val < k1
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have h2 : L - k2 < (y2 - y1).val := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma p2_min_P4_inter_le_3 {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hno6 : ∀ y ∈ B, y + 6 ∉ A ∧ y - 6 ∉ A)
    (hcr : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    ∃ s1 s2 : ℕ, (s1 = 1 ∨ s1 = 5) ∧ (s2 = 2 ∨ s2 = 4) ∧
      (B.filter (fun y => y + (s1 : ZMod L) ∈ A) ∪
       B.filter (fun y => y + (s2 : ZMod L) ∈ A) ∪
       B.filter (fun y => y + 3 ∈ A)).card ≤ 3 := by
  let S : ℕ → Finset (ZMod L) := fun k => B.filter (fun y => y + (k : ZMod L) ∈ A)
  have hS_mem : ∀ k y, y ∈ S k ↔ y ∈ B ∧ y + (k : ZMod L) ∈ A := fun k y => Finset.mem_filter
  have hS_win : ∀ k1 k2, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ S k1, ∀ y2 ∈ S k2, (y2 - y1 + ((k2 - 1 : ℕ) : ZMod L)).val < 5 := by
    intro k1 k2 hk1 hk2 hks y1 hy1 y2 hy2
    exact p2_cr_window hL k1 k2 hk1 hk2 hks y1 y2
      (hcr k1 k2 hk1 hk2 hks y1 (hS_mem k1 y1 |>.mp hy1).1 (hS_mem k1 y1 |>.mp hy1).2
        y2 (hS_mem k2 y2 |>.mp hy2).1 (hS_mem k2 y2 |>.mp hy2).2)
  have hS3_sub : ∀ z ∈ S 3, ∀ w ∈ S 3, (w - z + 2).val < 5 := fun z hz w hw => by
    simpa using hS_win 3 3 (by omega) (by omega) rfl z hz w hw
  have hS3_le3 : (S 3).card ≤ 3 := by
    by_cases hE : S 3 = ∅
    · simp [hE]
    · obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      -- Take min of (w - z0 + 2).val over w ∈ S 3
      let T := (S 3).image (fun w => (w - z0 + 2).val)
      have hTne : T.Nonempty := ⟨_, Finset.mem_image.mpr ⟨z0, hz0, rfl⟩⟩
      let m0 := T.min' hTne
      obtain ⟨w0, hw0, hw0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
      have hsub : S 3 ⊆ {w0, w0 + 1, w0 + 2} := by
        intro w hw
        have hlt := hS3_sub w0 hw0 w hw
        have hle : m0 ≤ (w - z0 + 2).val := Finset.min'_le T _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
        have hm5 : m0 < 5 := by dsimp only [m0]; rw [← hw0_eq]; exact hS3_sub z0 hz0 w0 hw0
        have hw5 : (w - z0 + 2).val < 5 := hS3_sub z0 hz0 w hw
        have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
        have hdiff : (w - w0).val = (w - z0 + 2).val - m0 := by
          have heq : w - w0 = (w - z0 + 2) - (w0 - z0 + 2) := by ring
          rw [heq]
          have hadd : ((w - z0 + 2) - (w0 - z0 + 2) + (w0 - z0 + 2)).val = (w - z0 + 2).val := by
            congr 1; ring
          rw [ZMod.val_add, hw0_eq] at hadd
          have hlt1 := ZMod.val_lt ((w - z0 + 2) - (w0 - z0 + 2))
          by_cases hsm : ((w - z0 + 2) - (w0 - z0 + 2)).val + m0 < L
          · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
            -- Impossible because (w - w0 + 2).val < 5!
            have hlt' : (w - w0 + 2).val < 5 := hlt
            rw [heq] at hlt'
            rw [ZMod.val_add, h2v] at hlt'
            by_cases hsm2 : ((w - z0 + 2) - (w0 - z0 + 2)).val + 2 < L
            · rw [Nat.mod_eq_of_lt hsm2] at hlt'; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hlt'; omega
        have hval_le2 : (w - w0).val ≤ 2 := by
          rw [ZMod.val_add, h2v, Nat.mod_eq_of_lt (by omega)] at hlt; omega
        have : (w - w0).val = 0 ∨ (w - w0).val = 1 ∨ (w - w0).val = 2 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases this with h0 | h1 | h2
        · left; simpa using zmod_eq_add_nat_of_val w w0 0 (by omega) h0
        · right; left; simpa using zmod_eq_add_nat_of_val w w0 1 (by omega) h1
        · right; right; simpa using zmod_eq_add_nat_of_val w w0 2 (by omega) h2
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
  -- Fact B: For any y1 ∈ S 1 and y5 ∈ S 5, (y1 - y5).val ∈ {1, 2, 3}!
  have h15_diff : ∀ y1 ∈ S 1, ∀ y5 ∈ S 5, (y1 - y5).val = 1 ∨ (y1 - y5).val = 2 ∨ (y1 - y5).val = 3 := by
    intro y1 hy1 y5 hy5
    have hw := hS_win 5 1 (by omega) (by omega) rfl y5 hy5 y1 hy1
    simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hw
    have h1B := (hS_mem 1 y1).mp hy1; have h5B := (hS_mem 5 y5).mp hy5
    have hne0 : (y1 - y5).val ≠ 0 := by
      intro h0
      have heq : y1 = y5 := by simpa using zmod_eq_add_nat_of_val y1 y5 0 (by omega) h0
      rw [heq] at h1B
      exact hno4A (y5 + 1) (by simpa using h1B.2) (by convert h5B.2 using 1; norm_num; ring)
    have hne4 : (y1 - y5).val ≠ 4 := by
      intro h4
      have heq : y1 = y5 + 4 := by simpa using zmod_eq_add_nat_of_val y1 y5 4 (by omega) h4
      exact hno4B y5 h5B.1 (heq ▸ h1B.1)
    omega
  -- Fact B2: min(|S 1|, |S 5|) ≤ 1!
  have h15_min : (S 1).card ≤ 1 ∨ (S 5).card ≤ 1 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨y5a, hy5a⟩ := Finset.card_pos.mp (by omega : 0 < (S 5).card)
    obtain ⟨y5b, hy5b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy5a]; omega : 0 < ((S 5).erase y5a).card)
    have hne5 : y5b ≠ y5a := (Finset.mem_erase.mp hy5b).1
    have hy5b' : y5b ∈ S 5 := (Finset.mem_erase.mp hy5b).2
    obtain ⟨y1a, hy1a⟩ := Finset.card_pos.mp (by omega : 0 < (S 1).card)
    obtain ⟨y1b, hy1b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy1a]; omega : 0 < ((S 1).erase y1a).card)
    have hne1 : y1b ≠ y1a := (Finset.mem_erase.mp hy1b).1
    have hy1b' : y1b ∈ S 1 := (Finset.mem_erase.mp hy1b).2
    have hno_step1 : ∀ u ∈ S 5, u + 1 ∉ S 5 := by
      intro u hu hu1
      exact (hno6 u ((hS_mem 5 u).mp hu).1).1 (by convert ((hS_mem 5 (u + 1)).mp hu1).2 using 1; norm_num; ring)
    have hdiff_ab : (y1a - y5a).val = 1 ∨ (y1a - y5a).val = 2 ∨ (y1a - y5a).val = 3 := h15_diff y1a hy1a y5a hy5a
    have hdiff_bb : (y1a - y5b).val = 1 ∨ (y1a - y5b).val = 2 ∨ (y1a - y5b).val = 3 := h15_diff y1a hy1a y5b hy5b'
    -- So y5b = y5a + 2 or y5a = y5b + 2!
    have hcase5 : y5b = y5a + 2 ∨ y5a = y5b + 2 := by
      rcases hdiff_ab with ha | ha | ha <;> rcases hdiff_bb with hb | hb | hb
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
          linear_combination e1 - e2) hne5
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          have : y5a = y5b + 1 := by linear_combination e2 - e1
          rw [this] at hy5a; exact hy5a) (hno_step1 y5b hy5b')
      · right
        have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
        have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
        norm_num at e1 e2; linear_combination e2 - e1
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
          have : y5b = y5a + 1 := by linear_combination e1 - e2
          rw [this] at hy5b'; exact hy5b') (hno_step1 y5a hy5a)
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          linear_combination e1 - e2) hne5
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
          have : y5a = y5b + 1 := by linear_combination e2 - e1
          rw [this] at hy5a; exact hy5a) (hno_step1 y5b hy5b')
      · left
        have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
        have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
        norm_num at e1 e2; linear_combination e1 - e2
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          have : y5b = y5a + 1 := by linear_combination e1 - e2
          rw [this] at hy5b'; exact hy5b') (hno_step1 y5a hy5a)
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
          linear_combination e1 - e2) hne5
    have huniq1 : ∀ u ∈ S 5, u + 2 ∈ S 5 → ∀ z ∈ S 1, z = u + 3 := by
      intro u hu hu2 z hz
      have h1 := h15_diff z hz u hu
      have h2 := h15_diff z hz (u + 2) hu2
      have hsub : (z - (u + 2)).val + 2 = (z - u).val ∨ (z - u).val + L = (z - (u + 2)).val + 2 := by
        have hadd : ((z - (u + 2)) + 2).val = (z - u).val := by congr 1; ring
        have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
        rw [ZMod.val_add, h2v] at hadd
        by_cases hsm : (z - (u + 2)).val + 2 < L
        · left; rw [Nat.mod_eq_of_lt hsm] at hadd; exact hadd
        · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
      have h3 : (z - u).val = 3 := by omega
      simpa using zmod_eq_add_nat_of_val z u 3 (by omega) h3
    rcases hcase5 with h | h
    · exact hne1 ((huniq1 y5a hy5a (h ▸ hy5b') y1b hy1b').trans (huniq1 y5a hy5a (h ▸ hy5b') y1a hy1a).symm)
    · exact hne1 ((huniq1 y5b hy5b' (h ▸ hy5a) y1b hy1b').trans (huniq1 y5b hy5b' (h ▸ hy5a) y1a hy1a).symm)
  -- Now split on min(|S 2|, |S 4|) == 0, == 1, or >= 2!
  by_cases h24_0 : (S 2).card = 0 ∨ (S 4).card = 0
  · -- Subcase 1: S 2 = ∅ or S 4 = ∅!
    have hex2 : ∃ s2, (s2 = 2 ∨ s2 = 4) ∧ S s2 = ∅ := by
      rcases h24_0 with h | h
      · exact ⟨2, Or.inl rfl, Finset.card_eq_zero.mp h⟩
      · exact ⟨4, Or.inr rfl, Finset.card_eq_zero.mp h⟩
    obtain ⟨s2, hs2, hSs2⟩ := hex2
    by_cases h15_0 : (S 1).card = 0 ∨ (S 5).card = 0
    · rcases h15_0 with h | h
      · refine ⟨1, s2, Or.inl rfl, hs2, ?_⟩
        change (S 1 ∪ S s2 ∪ S 3).card ≤ 3
        rw [Finset.card_eq_zero.mp h, hSs2]; simp; exact hS3_le3
      · refine ⟨5, s2, Or.inr rfl, hs2, ?_⟩
        change (S 5 ∪ S s2 ∪ S 3).card ≤ 3
        rw [Finset.card_eq_zero.mp h, hSs2]; simp; exact hS3_le3
    · push Not at h15_0
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (S 1).card)
      obtain ⟨y5, hy5⟩ := Finset.card_pos.mp (by omega : 0 < (S 5).card)
      have hd := h15_diff y1 hy1 y5 hy5
      -- d = 1 => y5 ∈ S 2 and y1 ∈ S 4; d = 3 => y1 ∈ S 2 and y5 ∈ S 4; both contradict S s2 = ∅!
      have hd2 : (y1 - y5).val = 2 := by
        rcases hd with h1 | h2 | h3
        · exfalso
          have heq : y1 = y5 + 1 := by simpa using zmod_eq_add_nat_of_val y1 y5 1 (by omega) h1
          have hy5_S2 : y5 ∈ S 2 := (hS_mem 2 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
            by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
          have hy1_S4 : y1 ∈ S 4 := (hS_mem 4 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
            by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
          rcases hs2 with rfl | rfl
          · exact Finset.notMem_empty _ (hSs2 ▸ hy5_S2)
          · exact Finset.notMem_empty _ (hSs2 ▸ hy1_S4)
        · exact h2
        · exfalso
          have heq : y1 = y5 + 3 := by simpa using zmod_eq_add_nat_of_val y1 y5 3 (by omega) h3
          have hy1_S2 : y1 ∈ S 2 := (hS_mem 2 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
            by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
          have hy5_S4 : y5 ∈ S 4 := (hS_mem 4 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
            by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
          rcases hs2 with rfl | rfl
          · exact Finset.notMem_empty _ (hSs2 ▸ hy1_S2)
          · exact Finset.notMem_empty _ (hSs2 ▸ hy5_S4)
      have heq : y1 = y5 + 2 := by simpa using zmod_eq_add_nat_of_val y1 y5 2 (by omega) hd2
      have hy1_S3 : y1 ∈ S 3 := (hS_mem 3 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
        by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
      have hy5_S3 : y5 ∈ S 3 := (hS_mem 3 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
        by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
      rcases h15_min with h1le | h5le
      · have hS1_eq : S 1 = {y1} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (S 1).card = 1)
          have : y1 = a := Finset.mem_singleton.mp (ha ▸ hy1); rwa [← this] at ha
        refine ⟨1, s2, Or.inl rfl, hs2, ?_⟩
        change (S 1 ∪ S s2 ∪ S 3).card ≤ 3
        rw [hS1_eq, hSs2, Finset.union_empty]
        have : ({y1} ∪ S 3) = S 3 := Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hy1_S3)
        rw [this]; exact hS3_le3
      · have hS5_eq : S 5 = {y5} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (S 5).card = 1)
          have : y5 = a := Finset.mem_singleton.mp (ha ▸ hy5); rwa [← this] at ha
        refine ⟨5, s2, Or.inr rfl, hs2, ?_⟩
        change (S 5 ∪ S s2 ∪ S 3).card ≤ 3
        rw [hS5_eq, hSs2, Finset.union_empty]
        have : ({y5} ∪ S 3) = S 3 := Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hy5_S3)
        rw [this]; exact hS3_le3
  · -- Both S 2 and S 4 are nonempty!
    push Not at h24_0
    by_cases h24_1 : (S 2).card ≤ 1 ∨ (S 4).card ≤ 1
    · -- Subcase 2: min(|S 2|, |S 4|) = 1!
      have hex1 : ∃ s1, (s1 = 1 ∨ s1 = 5) ∧ (S s1).card ≤ 1 := by
        rcases h15_min with h | h
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨5, Or.inr rfl, h⟩
      have hex2 : ∃ s2, (s2 = 2 ∨ s2 = 4) ∧ (S s2).card = 1 := by
        rcases h24_1 with h | h
        · exact ⟨2, Or.inl rfl, by omega⟩
        · exact ⟨4, Or.inr rfl, by omega⟩
      obtain ⟨s1, hs1, hcs1⟩ := hex1
      obtain ⟨s2, hs2, hcs2⟩ := hex2
      by_cases hS3_1 : (S 3).card ≤ 1
      · refine ⟨s1, s2, hs1, hs2, ?_⟩
        change (S s1 ∪ S s2 ∪ S 3).card ≤ 3
        have h1 := Finset.card_union_le (S s1 ∪ S s2) (S 3)
        have h2 := Finset.card_union_le (S s1) (S s2)
        omega
      · -- |S 3| >= 2! Pick two distinct elements z1, z2 ∈ S 3 with z2 = z1 + 1 or z2 = z1 + 2!
        obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (S 3).card)
        obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz1]; omega : 0 < ((S 3).erase z1).card)
        have hz_ne : z2 ≠ z1 := (Finset.mem_erase.mp hz2).1
        have hz2' : z2 ∈ S 3 := (Finset.mem_erase.mp hz2).2
        have hwin := hS3_sub z1 hz1 z2 hz2'
        have hstep : z2 = z1 + 1 ∨ z2 = z1 + 2 ∨ z1 = z2 + 1 ∨ z1 = z2 + 2 := by
          have hv := hwin
          have : (z2 - z1 + 2).val = 0 ∨ (z2 - z1 + 2).val = 1 ∨ (z2 - z1 + 2).val = 2 ∨
                 (z2 - z1 + 2).val = 3 ∨ (z2 - z1 + 2).val = 4 := by omega
          rcases this with h0 | h1 | h2 | h3 | h4
          · right; right; right
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 0 (by omega) (by convert h0 using 2; ring)
            norm_num at e; linear_combination -e
          · right; right; left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 1 (by omega) (by convert h1 using 2; ring)
            norm_num at e; linear_combination -e
          · exfalso
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 2 (by omega) (by convert h2 using 2; ring)
            norm_num at e; exact hz_ne (by linear_combination e)
          · left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
          · right; left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 4 (by omega) (by convert h4 using 2; ring)
            norm_num at e; linear_combination e
        have hS3_ne3 : (S 3).card = 2 := by
          by_contra hne2
          have h3 : (S 3).card = 3 := by omega
          -- If |S 3| = 3, then S 3 = {w0, w0 + 1, w0 + 2}, forcing w0+1, w0+2 ∈ S 2 AND w0, w0+1 ∈ S 4!
          let T := (S 3).image (fun w => (w - z1 + 2).val)
          have hTne : T.Nonempty := ⟨_, Finset.mem_image.mpr ⟨z1, hz1, rfl⟩⟩
          let m0 := T.min' hTne
          obtain ⟨w0, hw0, hw0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
          have hsub3 : S 3 ⊆ {w0, w0 + 1, w0 + 2} := by
            intro w hw
            have hlt := hS3_sub w0 hw0 w hw
            have hle : m0 ≤ (w - z1 + 2).val := Finset.min'_le T _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
            have hm5 : m0 < 5 := by dsimp only [m0]; rw [← hw0_eq]; exact hS3_sub z1 hz1 w0 hw0
            have hw5 : (w - z1 + 2).val < 5 := hS3_sub z1 hz1 w hw
            have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
            have hdiff : (w - w0).val = (w - z1 + 2).val - m0 := by
              have heq : w - w0 = (w - z1 + 2) - (w0 - z1 + 2) := by ring
              rw [heq]
              have hadd : ((w - z1 + 2) - (w0 - z1 + 2) + (w0 - z1 + 2)).val = (w - z1 + 2).val := by congr 1; ring
              rw [ZMod.val_add, hw0_eq] at hadd
              have hlt1 := ZMod.val_lt ((w - z1 + 2) - (w0 - z1 + 2))
              by_cases hsm : ((w - z1 + 2) - (w0 - z1 + 2)).val + m0 < L
              · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
                have hlt' : (w - w0 + 2).val < 5 := hlt; rw [heq] at hlt'
                rw [ZMod.val_add, h2v] at hlt'
                by_cases hsm2 : ((w - z1 + 2) - (w0 - z1 + 2)).val + 2 < L
                · rw [Nat.mod_eq_of_lt hsm2] at hlt'; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hlt'; omega
            have hval_le2 : (w - w0).val ≤ 2 := by
              rw [ZMod.val_add, h2v, Nat.mod_eq_of_lt (by omega)] at hlt; omega
            have : (w - w0).val = 0 ∨ (w - w0).val = 1 ∨ (w - w0).val = 2 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with h0 | h1 | h2
            · left; simpa using zmod_eq_add_nat_of_val w w0 0 (by omega) h0
            · right; left; simpa using zmod_eq_add_nat_of_val w w0 1 (by omega) h1
            · right; right; simpa using zmod_eq_add_nat_of_val w w0 2 (by omega) h2
          have hcard_tri : ({w0, w0 + 1, w0 + 2} : Finset (ZMod L)).card = 3 := by
            have h01 : w0 ≠ w0 + 1 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have h02 : w0 ≠ w0 + 2 := fun h => by
              have : (2 : ZMod L) = 0 := by linear_combination -h
              have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
              have := congrArg ZMod.val this; rw [h2v, ZMod.val_zero] at this; omega
            have h12 : w0 + 1 ≠ w0 + 2 := fun h => h01 (by linear_combination h)
            simp [h01, h02, h12]
          have hS3_eq : S 3 = {w0, w0 + 1, w0 + 2} := Finset.eq_of_subset_of_card_le hsub3 (by omega)
          have hw0_1 : w0 + 1 ∈ S 3 := hS3_eq ▸ by simp
          have hw0_2 : w0 + 2 ∈ S 3 := hS3_eq ▸ by simp
          have hS2_ge2 : 2 ≤ (S 2).card := by
            have h1 : w0 + 1 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp hw0_1).1,
              by convert ((hS_mem 3 _).mp hw0).2 using 1; norm_num; ring⟩
            have h2 : w0 + 2 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp hw0_2).1,
              by convert ((hS_mem 3 _).mp hw0_1).2 using 1; norm_num; ring⟩
            have hne : w0 + 1 ≠ w0 + 2 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have hsub : {w0 + 1, w0 + 2} ⊆ S 2 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
          have hS4_ge2 : 2 ≤ (S 4).card := by
            have h1 : w0 ∈ S 4 := (hS_mem 4 _).mpr ⟨((hS_mem 3 _).mp hw0).1,
              by convert ((hS_mem 3 _).mp hw0_1).2 using 1; norm_num; ring⟩
            have h2 : w0 + 1 ∈ S 4 := (hS_mem 4 _).mpr ⟨((hS_mem 3 _).mp hw0_1).1,
              by convert ((hS_mem 3 _).mp hw0_2).2 using 1; norm_num; ring⟩
            have hne : w0 ≠ w0 + 1 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have hsub : {w0, w0 + 1} ⊆ S 4 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
          rcases hs2 with rfl | rfl <;> omega
        -- Now |S 3| = 2, and either adj (diff 1 => S s2 ⊆ S 3!) or gap 2 (diff 2 => S s1 ⊆ S 3!)
        have hstep1_ok : ∀ a ∈ S 3, a + 1 ∈ S 3 →
            (S s1 ∪ S s2 ∪ S 3).card ≤ 3 := by
          intro a ha ha1
          have ha_S4 : a ∈ S 4 := (hS_mem 4 a).mpr ⟨((hS_mem 3 a).mp ha).1,
            by convert ((hS_mem 3 _).mp ha1).2 using 1; norm_num; ring⟩
          have ha1_S2 : a + 1 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp ha1).1,
            by convert ((hS_mem 3 a).mp ha).2 using 1; norm_num; ring⟩
          have hSs2_sub : S s2 ⊆ S 3 := by
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcs2
            rcases hs2 with rfl | rfl
            · have : a + 1 = u := Finset.mem_singleton.mp (hu ▸ ha1_S2)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha1
            · have : a = u := Finset.mem_singleton.mp (hu ▸ ha_S4)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha
          have hu_eq : S s1 ∪ S s2 ∪ S 3 = S s1 ∪ S 3 := by
            ext x; simp only [Finset.mem_union]; constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · exact Or.inr (hSs2_sub h)
              · exact Or.inr h
            · rintro (h | h); exact Or.inl (Or.inl h); exact Or.inr h
          rw [hu_eq]
          have := Finset.card_union_le (S s1) (S 3); omega
        have hstep2_ok : ∀ a ∈ S 3, a + 2 ∈ S 3 →
            (S s1 ∪ S s2 ∪ S 3).card ≤ 3 := by
          intro a ha ha2
          have ha_S5 : a ∈ S 5 := (hS_mem 5 a).mpr ⟨((hS_mem 3 a).mp ha).1,
            by convert ((hS_mem 3 _).mp ha2).2 using 1; norm_num; ring⟩
          have ha2_S1 : a + 2 ∈ S 1 := (hS_mem 1 _).mpr ⟨((hS_mem 3 _).mp ha2).1,
            by convert ((hS_mem 3 a).mp ha).2 using 1; norm_num; ring⟩
          have hSs1_sub : S s1 ⊆ S 3 := by
            have hpos : 0 < (S s1).card := by
              rcases hs1 with rfl | rfl
              · exact Finset.card_pos.mpr ⟨_, ha2_S1⟩
              · exact Finset.card_pos.mpr ⟨_, ha_S5⟩
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : (S s1).card = 1)
            rcases hs1 with rfl | rfl
            · have : a + 2 = u := Finset.mem_singleton.mp (hu ▸ ha2_S1)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha2
            · have : a = u := Finset.mem_singleton.mp (hu ▸ ha_S5)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha
          have hu_eq : S s1 ∪ S s2 ∪ S 3 = S s2 ∪ S 3 := by
            ext x; simp only [Finset.mem_union]; constructor
            · rintro ((h | h) | h)
              · exact Or.inr (hSs1_sub h)
              · exact Or.inl h
              · exact Or.inr h
            · rintro (h | h); exact Or.inl (Or.inr h); exact Or.inr h
          rw [hu_eq]
          have := Finset.card_union_le (S s2) (S 3); omega
        refine ⟨s1, s2, hs1, hs2, ?_⟩
        rcases hstep with rfl | rfl | rfl | rfl
        · exact hstep1_ok z1 hz1 hz2'
        · exact hstep2_ok z1 hz1 hz2'
        · exact hstep1_ok z2 hz2' hz1
        · exact hstep2_ok z2 hz2' hz1
    · -- Subcase 3: |S 2| >= 2 AND |S 4| >= 2!
      push Not at h24_1
      obtain ⟨y4a, hy4a⟩ := Finset.card_pos.mp (by omega : 0 < (S 4).card)
      obtain ⟨y4b, hy4b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy4a]; omega : 0 < ((S 4).erase y4a).card)
      have hne4 : y4b ≠ y4a := (Finset.mem_erase.mp hy4b).1
      have hy4b' : y4b ∈ S 4 := (Finset.mem_erase.mp hy4b).2
      obtain ⟨x2a, hx2a⟩ := Finset.card_pos.mp (by omega : 0 < (S 2).card)
      -- Every y ∈ S 4 satisfies (y - x2a + 3).val < 5, and diff of any two in S 4 cannot be 2 (hno6) or 4 (hno4B)!
      have h4_no2 : ∀ u ∈ S 4, u + 2 ∉ S 4 := fun u hu hu2 =>
        (hno6 u ((hS_mem 4 u).mp hu).1).1 (by convert ((hS_mem 4 _).mp hu2).2 using 1; norm_num; ring)
      have h4_no4 : ∀ u ∈ S 4, u + 4 ∉ S 4 := fun u hu hu4 =>
        hno4B u ((hS_mem 4 u).mp hu).1 ((hS_mem 4 _).mp hu4).1
      -- Pick min of (y - x2a + 3).val in S 4 -> y0!
      let T4 := (S 4).image (fun y => (y - x2a + 3).val)
      have hT4ne : T4.Nonempty := ⟨_, Finset.mem_image.mpr ⟨y4a, hy4a, rfl⟩⟩
      let m4 := T4.min' hT4ne
      obtain ⟨y0, hy0, hy0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T4 hT4ne)
      have hS4_diff : ∀ y ∈ S 4, y = y0 ∨ y = y0 + 1 ∨ y = y0 + 3 := by
        intro y hy
        have hlt_y : (y - x2a + 3).val < 5 := by simpa using hS_win 2 4 (by omega) (by omega) rfl x2a hx2a y hy
        have hlt_0 : m4 < 5 := by dsimp only [m4]; rw [← hy0_eq]; simpa using hS_win 2 4 (by omega) (by omega) rfl x2a hx2a y0 hy0
        have hle : m4 ≤ (y - x2a + 3).val := Finset.min'_le T4 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
        have hsub : (y - y0).val = (y - x2a + 3).val - m4 := by
          have heq : y - y0 = (y - x2a + 3) - (y0 - x2a + 3) := by ring
          rw [heq]
          have hadd : ((y - x2a + 3) - (y0 - x2a + 3) + (y0 - x2a + 3)).val = (y - x2a + 3).val := by congr 1; ring
          rw [ZMod.val_add, hy0_eq] at hadd
          by_cases hsm : ((y - x2a + 3) - (y0 - x2a + 3)).val + m4 < L
          · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
          · have hlt_v := ZMod.val_lt ((y - x2a + 3) - (y0 - x2a + 3))
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
        have : (y - y0).val = 0 ∨ (y - y0).val = 1 ∨ (y - y0).val = 2 ∨ (y - y0).val = 3 ∨ (y - y0).val = 4 := by omega
        rcases this with h0 | h1 | h2 | h3 | h4
        · left; simpa using zmod_eq_add_nat_of_val y y0 0 (by omega) h0
        · right; left; simpa using zmod_eq_add_nat_of_val y y0 1 (by omega) h1
        · exact absurd (by simpa [zmod_eq_add_nat_of_val y y0 2 (by omega) h2] using hy) (h4_no2 y0 hy0)
        · right; right; simpa using zmod_eq_add_nat_of_val y y0 3 (by omega) h3
        · exact absurd (by simpa [zmod_eq_add_nat_of_val y y0 4 (by omega) h4] using hy) (h4_no4 y0 hy0)
      have hS4_not13 : ¬ (y0 + 1 ∈ S 4 ∧ y0 + 3 ∈ S 4) := fun ⟨h1, h3⟩ =>
        h4_no2 (y0 + 1) h1 (by convert h3 using 1; ring)
      by_cases hy01 : y0 + 1 ∈ S 4
      · -- Case 3a: S 4 = {y0, y0 + 1}! Pick P = {5, 4, 3, 6} -> S 5 = {y0} ⊆ S 4, and S 3 \ {y0, y0+1} has size ≤ 1!
        have hS4_eq : S 4 ⊆ {y0, y0 + 1} := by
          intro y hy; rcases hS4_diff y hy with rfl | rfl | rfl
          · simp
          · simp
          · exact absurd ⟨hy01, hy⟩ hS4_not13
        have hy0B : y0 ∈ B := ((hS_mem 4 y0).mp hy0).1
        have hy01B : y0 + 1 ∈ B := ((hS_mem 4 _).mp hy01).1
        have hy04A : y0 + 4 ∈ A := ((hS_mem 4 y0).mp hy0).2
        have hy05A : y0 + 5 ∈ A := by convert ((hS_mem 4 _).mp hy01).2 using 1; norm_num; ring
        have hy0_S5 : y0 ∈ S 5 := (hS_mem 5 y0).mpr ⟨hy0B, hy05A⟩
        have hy01_S3 : y0 + 1 ∈ S 3 := (hS_mem 3 _).mpr ⟨hy01B, by convert hy04A using 1; norm_num; ring⟩
        -- Every x ∈ S 2 satisfies (x - y0).val ∈ {0, 1, 2, 3}!
        have hS2_in : ∀ x ∈ S 2, x = y0 ∨ x = y0 + 1 ∨ x = y0 + 2 ∨ x = y0 + 3 := by
          intro x hx
          have h1 := hS_win 4 2 (by omega) (by omega) rfl y0 hy0 x hx
          have h2 := hS_win 4 2 (by omega) (by omega) rfl (y0 + 1) hy01 x hx
          simp only [show (2 - 1 : ℕ) = 1 by omega, Nat.cast_one] at h1 h2
          -- h1: (x - y0 + 1).val < 5; h2: (x - (y0 + 1) + 1).val = (x - y0).val < 5!
          have h2' : (x - y0).val < 5 := by convert h2 using 2; ring
          have h1' : (x - y0).val ≠ 4 := by
            intro h4
            rw [ZMod.val_add, h4, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          have : (x - y0).val = 0 ∨ (x - y0).val = 1 ∨ (x - y0).val = 2 ∨ (x - y0).val = 3 := by omega
          rcases this with h0 | h1 | h2 | h3
          · left; simpa using zmod_eq_add_nat_of_val x y0 0 (by omega) h0
          · right; left; simpa using zmod_eq_add_nat_of_val x y0 1 (by omega) h1
          · right; right; left; simpa using zmod_eq_add_nat_of_val x y0 2 (by omega) h2
          · right; right; right; simpa using zmod_eq_add_nat_of_val x y0 3 (by omega) h3
        -- Show S 5 ⊆ {y0} using |S 2| >= 2 (forces an element of S 1 in {y0+1, y0+2, y0+3})!
        have hS5_sub : S 5 ⊆ {y0} := by
          -- First find some x1 ∈ S 2 with x1 ≠ y0, so x1 ∈ {y0+1, y0+2, y0+3}!
          obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by
            have h1 := Finset.card_erase_le (s := S 2) (a := y0)
            by_cases hm : y0 ∈ S 2
            · rw [Finset.card_erase_of_mem hm]; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega : 0 < ((S 2).erase y0).card)
          have hx1_ne : x1 ≠ y0 := (Finset.mem_erase.mp hx1).1
          have hx1' : x1 ∈ S 2 := (Finset.mem_erase.mp hx1).2
          have hno5_m1 : y0 - 1 ∉ S 5 := fun h =>
            (hno6 (y0 - 1) ((hS_mem 5 _).mp h).1).1 (by convert hy05A using 1; ring)
          have hno5_p1 : y0 + 1 ∉ S 5 := fun h =>
            (hno6 y0 hy0B).1 (by convert ((hS_mem 5 _).mp h).2 using 1; norm_num; ring)
          have hno5_p2 : y0 + 2 ∉ S 5 := fun h =>
            (hno6 (y0 + 1) hy01B).1 (by convert ((hS_mem 5 _).mp h).2 using 1; norm_num; ring)
          have hno5_m3 : y0 - 3 ∉ S 5 := fun h =>
            hno4B (y0 - 3) ((hS_mem 5 _).mp h).1 (by convert hy01B using 1; ring)
          -- Helper: if u ∈ S 1 and u = y0 + 3, every z ∈ S 5 has z = y0 (since z ∈ {y0, y0+1, y0+2}!)
          -- If u ∈ S 1 and u = y0 + 2 (and y0+2 ∈ B), z ∈ {y0-1, y0, y0+1} -> z = y0!
          -- If u ∈ S 1 and u = y0 + 1 (and y0+2 ∈ B), z ∈ {y0-2, y0-1, y0} and y0-2 ∉ B (dist 4 from y0+2)!
          have hS5_of_S1 : ∀ u ∈ S 1, (u = y0 + 3 ∨ (u = y0 + 2 ∧ y0 + 2 ∈ B) ∨ (u = y0 + 1 ∧ y0 + 2 ∈ B)) →
              S 5 ⊆ {y0} := by
            intro u hu hcase z hz
            rw [Finset.mem_singleton]
            have hd := h15_diff u hu z hz
            rcases hcase with rfl | ⟨rfl, hB2⟩ | ⟨rfl, hB2⟩
            · rcases hd with h1 | h2 | h3
              · exfalso; exact hno5_p2 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 3) z 1 (by omega) h1
                  have : z = y0 + 2 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso; exact hno5_p1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 3) z 2 (by omega) h2
                  have : z = y0 + 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · have e := zmod_eq_add_nat_of_val (y0 + 3) z 3 (by omega) h3
                norm_num at e; linear_combination -e
            · rcases hd with h1 | h2 | h3
              · exfalso; exact hno5_p1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 2) z 1 (by omega) h1
                  have : z = y0 + 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · have e := zmod_eq_add_nat_of_val (y0 + 2) z 2 (by omega) h2
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 2) z 3 (by omega) h3
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
            · rcases hd with h1 | h2 | h3
              · have e := zmod_eq_add_nat_of_val (y0 + 1) z 1 (by omega) h1
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 1) z 2 (by omega) h2
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso
                have e := zmod_eq_add_nat_of_val (y0 + 1) z 3 (by omega) h3
                have hz2 : z + 4 = y0 + 2 := by norm_num at e; linear_combination -e
                exact hno4B z ((hS_mem 5 z).mp hz).1 (hz2 ▸ hB2)
          by_cases h3 : y0 + 3 ∈ S 2
          · exact hS5_of_S1 (y0 + 3) ((hS_mem 1 _).mpr ⟨((hS_mem 2 _).mp h3).1, by convert hy04A using 1; norm_num; ring⟩) (Or.inl rfl)
          · by_cases h2 : y0 + 2 ∈ S 2
            · have hB2 : y0 + 2 ∈ B := ((hS_mem 2 _).mp h2).1
              -- Other element of S 2 must be y0 or y0 + 1!
              obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h2]; omega : 0 < ((S 2).erase (y0 + 2)).card)
              have hx2_ne : x2 ≠ y0 + 2 := (Finset.mem_erase.mp hx2).1
              have hx2' : x2 ∈ S 2 := (Finset.mem_erase.mp hx2).2
              rcases hS2_in x2 hx2' with hx2_eq | hx2_eq | hx2_eq | hx2_eq
              · exact hS5_of_S1 (y0 + 1) ((hS_mem 1 _).mpr ⟨hy01B, by convert ((hS_mem 2 _).mp hx2').2 using 1; rw [hx2_eq]; norm_num; ring⟩)
                  (Or.inr (Or.inr ⟨rfl, hB2⟩))
              · exact hS5_of_S1 (y0 + 2) ((hS_mem 1 _).mpr ⟨hB2, by convert ((hS_mem 2 _).mp hx2').2 using 1; rw [hx2_eq]; norm_num; ring⟩)
                  (Or.inr (Or.inl ⟨rfl, hB2⟩))
              · exact absurd hx2_eq hx2_ne
              · exact absurd (hx2_eq ▸ hx2') h3
            · -- Neither y0+2 nor y0+3 in S 2, so S 2 = {y0, y0 + 1}!
              have h0_in : y0 ∈ S 2 := by
                by_contra h0
                have hsub : S 2 ⊆ {y0 + 1} := by
                  intro x hx; rcases hS2_in x hx with rfl | rfl | rfl | rfl
                  · exact absurd hx h0
                  · simp
                  · exact absurd hx h2
                  · exact absurd hx h3
                have := Finset.card_le_card hsub; simp at this; omega
              have h1_in : y0 + 1 ∈ S 2 := by
                rcases hS2_in x1 hx1' with rfl | rfl | rfl | rfl
                · exact absurd rfl hx1_ne
                · exact hx1'
                · exact absurd hx1' h2
                · exact absurd hx1' h3
              -- Here y0+2 ∈ A (from y0 ∈ S 2) and y0+3 ∈ A (from y0+1 ∈ S 2)!
              -- So y0+1 ∈ S 1! Every z ∈ S 5 satisfies (y0+1 - z).val ∈ {1,2,3} => z ∈ {y0, y0-1, y0-2}.
              -- y0-1 ∉ S 5 (hno5_m1), and y0-2 ∉ S 5 because (y0-2)+5 = y0+3 ∈ A AND y0-2 ∈ B, wait: (y0-2)+6 = y0+4 ∈ A (hno6)!!
              intro z hz; rw [Finset.mem_singleton]
              have hy01_S1 : y0 + 1 ∈ S 1 := (hS_mem 1 _).mpr ⟨hy01B, by convert ((hS_mem 2 _).mp h0_in).2 using 1; norm_num; ring⟩
              rcases h15_diff (y0 + 1) hy01_S1 z hz with h1 | h2' | h3'
              · have e := zmod_eq_add_nat_of_val (y0 + 1) z 1 (by omega) h1
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 1) z 2 (by omega) h2'
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso
                have e := zmod_eq_add_nat_of_val (y0 + 1) z 3 (by omega) h3'
                have hz6 : z + 6 = y0 + 4 := by norm_num at e; linear_combination -e
                exact (hno6 z ((hS_mem 5 z).mp hz).1).1 (hz6 ▸ hy04A)
        -- Every z ∈ S 3 satisfies z ∈ {y0-1, y0, y0+1, y0+2}, and ¬ (y0-1 ∈ S 3 ∧ y0+2 ∈ S 3)!
        have hS3_in : ∀ z ∈ S 3, z = y0 - 1 ∨ z = y0 ∨ z = y0 + 1 ∨ z = y0 + 2 := by
          intro z hz
          have hw := hS3_sub (y0 + 1) hy01_S3 z hz
          have hw' : (z - y0 + 1).val < 5 := by convert hw using 2; ring
          have hne4 : (z - y0 + 1).val ≠ 4 := by
            intro h4
            have ez : z = y0 + 3 := by
              have e := zmod_eq_add_nat_of_val (z + 1) y0 4 (by omega) (by convert h4 using 2; ring)
              norm_num at e; linear_combination e
            exact (hno6 y0 hy0B).1 (by convert ((hS_mem 3 z).mp hz).2 using 1; rw [ez]; norm_num; ring)
          have : (z - y0 + 1).val = 0 ∨ (z - y0 + 1).val = 1 ∨ (z - y0 + 1).val = 2 ∨ (z - y0 + 1).val = 3 := by omega
          rcases this with h0 | h1 | h2 | h3
          · left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 0 (by omega) (by convert h0 using 2; ring)
            norm_num at e; linear_combination e
          · right; left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 1 (by omega) (by convert h1 using 2; ring)
            norm_num at e; linear_combination e
          · right; right; left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 2 (by omega) (by convert h2 using 2; ring)
            norm_num at e; linear_combination e
          · right; right; right
            have e := zmod_eq_add_nat_of_val (z + 1) y0 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
        have hS3_notm1p2 : ¬ (y0 - 1 ∈ S 3 ∧ y0 + 2 ∈ S 3) := by
          intro ⟨hm1, hp2⟩
          have hw := hS3_sub (y0 - 1) hm1 (y0 + 2) hp2
          have h5 : ((y0 + 2) - (y0 - 1) + 2 : ZMod L) = (5 : ZMod L) := by ring
          have h5v : (5 : ZMod L).val = 5 := by simpa using ZMod.val_natCast_of_lt (by omega : 5 < L)
          rw [h5, h5v] at hw; omega
        refine ⟨5, 4, Or.inr rfl, Or.inr rfl, ?_⟩
        by_cases hm1 : y0 - 1 ∈ S 3
        · have hsub : S 5 ∪ S 4 ∪ S 3 ⊆ {y0 - 1, y0, y0 + 1} := by
            intro z hz
            rcases Finset.mem_union.mp hz with h54 | h3
            · rcases Finset.mem_union.mp h54 with h5 | h4
              · have := hS5_sub h5; simp at this; simp [this]
              · have := hS4_eq h4; simp at this ⊢; rcases this with rfl | rfl <;> simp
            · rcases hS3_in z h3 with rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd ⟨hm1, h3⟩ hS3_notm1p2
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
        · have hsub : S 5 ∪ S 4 ∪ S 3 ⊆ {y0, y0 + 1, y0 + 2} := by
            intro z hz
            rcases Finset.mem_union.mp hz with h54 | h3
            · rcases Finset.mem_union.mp h54 with h5 | h4
              · have := hS5_sub h5; simp at this; simp [this]
              · have := hS4_eq h4; simp at this ⊢; rcases this with rfl | rfl <;> simp
            · rcases hS3_in z h3 with rfl | rfl | rfl | rfl
              · exact absurd h3 hm1
              · simp
              · simp
              · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
      · -- Case 3b: S 4 = {y0, y0 + 3}! Pick P = {1, 2, 3, 6} -> S 1 ∪ S 2 ∪ S 3 ⊆ {y0+1, y0+2, y0+3}!
        have hy03 : y0 + 3 ∈ S 4 := by
          by_contra h3
          have hsub : S 4 ⊆ {y0} := by
            intro y hy; rcases hS4_diff y hy with rfl | rfl | rfl
            · simp
            · exact absurd hy hy01
            · exact absurd hy h3
          have := Finset.card_le_card hsub; simp at this; omega
        have hy0B : y0 ∈ B := ((hS_mem 4 y0).mp hy0).1
        have hy03B : y0 + 3 ∈ B := ((hS_mem 4 _).mp hy03).1
        have hy04A : y0 + 4 ∈ A := ((hS_mem 4 y0).mp hy0).2
        have hy07A : y0 + 7 ∈ A := by convert ((hS_mem 4 _).mp hy03).2 using 1; norm_num; ring
        have hS2_sub : S 2 ⊆ {y0 + 2, y0 + 3} := by
          intro x hx
          have h1 := hS_win 4 2 (by omega) (by omega) rfl y0 hy0 x hx
          have h2 := hS_win 4 2 (by omega) (by omega) rfl (y0 + 3) hy03 x hx
          simp only [show (2 - 1 : ℕ) = 1 by omega, Nat.cast_one] at h1 h2
          -- h1: (x - y0 + 1).val < 5; h2: (x - y0 - 2).val < 5!
          have hsub : (x - y0 + 1).val = (x - (y0 + 3) + 1).val + 3 ∨
              (x - (y0 + 3) + 1).val + 3 = (x - y0 + 1).val + L := by
            have hadd : ((x - (y0 + 3) + 1) + 3).val = (x - y0 + 1).val := by congr 1; ring
            have h3v : (3 : ZMod L).val = 3 := by simpa using ZMod.val_natCast_of_lt (by omega : 3 < L)
            rw [ZMod.val_add, h3v] at hadd
            by_cases hsm : (x - (y0 + 3) + 1).val + 3 < L
            · left; rw [Nat.mod_eq_of_lt hsm] at hadd; exact hadd.symm
            · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
          have hv : (x - y0 + 1).val = 3 ∨ (x - y0 + 1).val = 4 := by omega
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hv with h3 | h4
          · left
            have e := zmod_eq_add_nat_of_val (x + 1) y0 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
          · right
            have e := zmod_eq_add_nat_of_val (x + 1) y0 4 (by omega) (by convert h4 using 2; ring)
            norm_num at e; linear_combination e
        have hy02_S2 : y0 + 2 ∈ S 2 := by
          by_contra h2
          have hsub : S 2 ⊆ {y0 + 3} := by
            intro x hx; have := hS2_sub hx; simp at this ⊢; rcases this with rfl | rfl
            · exact absurd hx h2
            · rfl
          have := Finset.card_le_card hsub; simp at this; omega
        have hy03_S2 : y0 + 3 ∈ S 2 := by
          by_contra h3
          have hsub : S 2 ⊆ {y0 + 2} := by
            intro x hx; have := hS2_sub hx; simp at this ⊢; rcases this with rfl | rfl
            · rfl
            · exact absurd hx h3
          have := Finset.card_le_card hsub; simp at this; omega
        have hy05A : y0 + 5 ∈ A := by convert ((hS_mem 2 _).mp hy03_S2).2 using 1; norm_num; ring
        have hy0_S5 : y0 ∈ S 5 := (hS_mem 5 y0).mpr ⟨hy0B, hy05A⟩
        have hy02_S3 : y0 + 2 ∈ S 3 := (hS_mem 3 _).mpr ⟨((hS_mem 2 _).mp hy02_S2).1, by convert hy05A using 1; norm_num; ring⟩
        refine ⟨1, 2, Or.inl rfl, Or.inl rfl, ?_⟩
        have hsub : S 1 ∪ S 2 ∪ S 3 ⊆ {y0 + 1, y0 + 2, y0 + 3} := by
          intro z hz
          rcases Finset.mem_union.mp hz with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · -- z ∈ S 1: by h15_diff with y0 ∈ S 5, z ∈ {y0+1, y0+2, y0+3}!
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases h15_diff z h1 y0 hy0_S5 with d1 | d2 | d3
              · left; simpa using zmod_eq_add_nat_of_val z y0 1 (by omega) d1
              · right; left; simpa using zmod_eq_add_nat_of_val z y0 2 (by omega) d2
              · right; right; simpa using zmod_eq_add_nat_of_val z y0 3 (by omega) d3
            · have := hS2_sub h2; simp at this ⊢; rcases this with rfl | rfl <;> simp
          · -- z ∈ S 3: by hS3_sub with y0+2 ∈ S 3, (z - y0).val < 5; z=y0 forbidden (y0+3, y0+7 ∈ A), z=y0+4 forbidden (y0, y0+4 ∈ B)!
            have hw := hS3_sub (y0 + 2) hy02_S3 z h3
            have hw' : (z - y0).val < 5 := by convert hw using 2; ring
            have hne0 : (z - y0).val ≠ 0 := fun h0 => by
              have ez : z = y0 := by simpa using zmod_eq_add_nat_of_val z y0 0 (by omega) h0
              exact hno4A (y0 + 3) (by convert ((hS_mem 3 z).mp h3).2 using 1; rw [ez]; norm_num) (by convert hy07A using 1; ring)
            have hne4 : (z - y0).val ≠ 4 := fun h4 => by
              have ez : z = y0 + 4 := by simpa using zmod_eq_add_nat_of_val z y0 4 (by omega) h4
              exact hno4B y0 hy0B (ez ▸ ((hS_mem 3 z).mp h3).1)
            have : (z - y0).val = 1 ∨ (z - y0).val = 2 ∨ (z - y0).val = 3 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with d1 | d2 | d3
            · left; simpa using zmod_eq_add_nat_of_val z y0 1 (by omega) d1
            · right; left; simpa using zmod_eq_add_nat_of_val z y0 2 (by omega) d2
            · right; right; simpa using zmod_eq_add_nat_of_val z y0 3 (by omega) d3
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_three

/-- **Theorem P2 (`d >= 2`):** If `u ≠ v` outside `O` (`L >= 13`) share a common neighbor `w`
outside `O` (`u ~ w ~ v`, a `P_2` in `S`) and `G[U]` has no `C_{L-2}`, then
`3 * min(d(u, O), d(v, O)) <= L + 4`. -/
theorem thm_p2_pair_bound_4 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    3 * min A.card B.card ≤ L + 4 := by
  intro Afin Bfin
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  let Az := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u (f (toFin z)))
  let Bz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v (f (toFin z)))
  have hcard_eq : ∀ (z0 : V), ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card =
      ((Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))).card := by
    intro z0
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
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have htoFin_sub : ∀ (z1 z2 : ZMod L), (toFin z1 - toFin z2).val = (z1 - z2).val := by
    intro z1 z2
    have h1 : toFin z1 = toFin z2 + ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by
      apply Fin.ext; dsimp only [toFin]; rw [Fin.val_add, ← ZMod.val_add]; congr 1; ring
    have h2 : toFin z1 - toFin z2 = ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by rw [h1]; abel
    rw [h2]
  have hno4 : ∀ (z0 : V), z0 ∈ U → (∀ j, f j ≠ z0) →
      let Wz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro z0 hzU hz_out Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx4).2
    have h4 : toFin (x + 4) = ⟨((toFin x).val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simpa using htoFin_add x 4
    rw [h4] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hz_out (toFin x) 4 (by omega) (by omega) h1 h2
    rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno hcyc
  have hno6_dir : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → u0 ≠ w → w ≠ v0 →
      (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) → G.Adj u0 w → G.Adj w v0 →
      let Au := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au := by
    intro u0 v0 hu0 hv0 huv0 hu0w hwv0 hu0o hv0o h1w h2w Au Bv y hy
    have hv_y := (Finset.mem_filter.mp hy).2
    refine ⟨fun h6 => ?_, fun hm6 => ?_⟩
    · have hu_y6 := (Finset.mem_filter.mp h6).2
      have hadd6 : toFin (y + 6) = ⟨((toFin y).val + 6) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simpa using htoFin_add y 6
      rw [hadd6] at hu_y6
      have hcyc := p2_detour_cycle (by omega) f hmem hadj v0 w u0 hv0 hwU hu0 huv0.symm hwv0.symm hu0w.symm
        hv0o hw_out hu0o h2w.symm h1w.symm (toFin y) 6 (by omega) (by omega) hv_y hu_y6
      rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno hcyc
    · have hu_ym6 := (Finset.mem_filter.mp hm6).2
      have hadd6 : toFin y = ⟨((toFin (y - 6)).val + 6) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
        have := htoFin_add (y - 6) 6; simp only [Nat.cast_ofNat, sub_add_cancel] at this; exact this
      rw [hadd6] at hv_y
      have hcyc := p2_detour_cycle (by omega) f hmem hadj u0 w v0 hu0 hwU hv0 huv0 hu0w hwv0
        hu0o hw_out hv0o h1w h2w (toFin (y - 6)) 6 (by omega) (by omega) hu_ym6 hv_y
      rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno hcyc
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
  -- Helper combining expansion + intersection bound on any oriented pair (Au, Bv)
  have hfinish : ∀ (Au Bv : Finset (ZMod L)),
      (∀ x ∈ Au, x + 4 ∉ Au) → (∀ y ∈ Bv, y + 4 ∉ Bv) →
      (∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au) →
      (Au.filter (fun x => x + 3 ∈ Au) = ∅ ∨
        ∃ x0 ∈ Au.filter (fun x => x + 3 ∈ Au),
          ∀ x ∈ Au.filter (fun x => x + 3 ∈ Au), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) →
      2 * Au.card + Bv.card ≤ L + 4 := by
    intro Au Bv h4A h4B h6 hH3 hcr
    obtain ⟨s1, s2, hs1, hs2, hinter⟩ := p2_min_P4_inter_le_3 hL_ge Au Bv h4A h4B h6 hcr
    have hexp := p2_shift_expansion_ge hL_ge Au h4A hH3 s1 s2 hs1 hs2
    let P := Au.image (fun a => a - (s1 : ZMod L)) ∪ Au.image (fun a => a - (s2 : ZMod L)) ∪
             Au.image (fun a => a - 3) ∪ Au.image (fun a => a - 6)
    have hBI_sub : Bv ∩ P ⊆
        Bv.filter (fun y => y + (s1 : ZMod L) ∈ Au) ∪
        Bv.filter (fun y => y + (s2 : ZMod L) ∈ Au) ∪
        Bv.filter (fun y => y + 3 ∈ Au) := by
      intro y hy
      obtain ⟨hyB, hyP⟩ := Finset.mem_inter.mp hy
      rcases Finset.mem_union.mp hyP with h123 | h6m
      · rcases Finset.mem_union.mp h123 with h12 | h3m
        · rcases Finset.mem_union.mp h12 with h1m | h2m
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h1m
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩))
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2m
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩))
        · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h3m
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩)
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h6m
        exact absurd (by convert ha using 1; linear_combination -hae) (h6 y hyB).1
    have hBI_le : (Bv ∩ P).card ≤ 3 := le_trans (Finset.card_le_card hBI_sub) hinter
    have hu := Finset.card_union_add_card_inter Bv P
    have hleL : (Bv ∪ P).card ≤ L := by have := Finset.card_le_univ (Bv ∪ P); rwa [ZMod.card] at this
    change 2 * Au.card ≤ P.card + 1 at hexp
    omega
  let H3A := Az.filter (fun x => x + 3 ∈ Az)
  let H3B := Bz.filter (fun x => x + 3 ∈ Bz)
  have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
    ⟨min_le_left _ _, min_le_right _ _⟩
  by_cases hBemp : H3B = ∅
  · have h1 := hfinish Bz Az (hno4 v hvU hv_out) (hno4 u huU hu_out)
      (hno6_dir v u hvU huU huv.symm hwv.symm huw.symm hv_out hu_out hadj_wv.symm hadj_uw.symm)
      (Or.inl hBemp) (hcr_gen v u hvU huU huv.symm hv_out hu_out)
    omega
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
    have hA_struct : H3A = ∅ ∨
        ∃ x0 ∈ H3A, ∀ x ∈ H3A, x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3 := by
      by_cases hAemp : H3A = ∅
      · exact Or.inl hAemp
      · right
        let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
        have hT_ne : T.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hAemp).image _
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
        let m0 := T.min' hT_ne
        have hm0_mem : m0 ∈ T := Finset.min'_mem T hT_ne
        obtain ⟨x0, hx0, hx0_eq⟩ := Finset.mem_image.mp hm0_mem
        refine ⟨x0, hx0, ?_⟩
        intro x hx
        have htx : (x - y0 + 2).val ∈ T := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hle : m0 ≤ (x - y0 + 2).val := Finset.min'_le T _ htx
        have hlt5 := hT_sub _ htx
        have hm5 := hT_sub _ hm0_mem
        by_cases heq : (x - y0 + 2).val = m0
        · left
          have : x - y0 + 2 = x0 - y0 + 2 := (ZMod.val_injective L) (heq.trans hx0_eq.symm)
          linear_combination this
        · have hno14 := hT_no_adj m0 hm0_mem _ htx (by omega)
          have hdiff : (x - y0 + 2).val - m0 = 2 ∨ (x - y0 + 2).val - m0 = 3 := by omega
          rcases hdiff with hd2 | hd3
          · right; left
            have : x - y0 + 2 = (x0 - y0 + 2) + 2 := (ZMod.val_injective L) (by
              have hz2 : (2 : ZMod L).val = 2 := by simpa using zmod_val_small (L := L) 2 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 2, hx0_eq, hz2, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
          · right; right
            have : x - y0 + 2 = (x0 - y0 + 2) + 3 := (ZMod.val_injective L) (by
              have hz3 : (3 : ZMod L).val = 3 := by simpa using zmod_val_small (L := L) 3 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 3, hx0_eq, hz3, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
    have h1 := hfinish Az Bz (hno4 u huU hu_out) (hno4 v hvU hv_out)
      (hno6_dir u v huU hvU huv huw hwv hu_out hv_out hadj_uw hadj_wv)
      hA_struct (hcr_gen u v huU hvU huv hu_out hv_out)
    omega

/-- Compact Bellman-Ford potential on 8-bit sliding window `(a0,a1,a2,a3,b0,b1,b2,b3)` for `d >= 4` `P_2`. -/
private def p2d4Phi (s : ℕ) : ℤ :=
  match s with
  | 8 => 1 | 12 => 2 | 17 => 2 | 19 => 2 | 22 => 1 | 35 => 1 | 38 => 3 | 40 => 1
  | 44 => 3 | 49 => 2 | 50 => 1 | 51 => 4 | 52 => 1 | 54 => 4 | 67 => 1 | 68 => 2
  | 70 => 3 | 72 => 2 | 76 => 5 | 97 => 1 | 98 => 3 | 99 => 4 | 100 => 3 | 102 => 6
  | 104 => 3 | 108 => 6 | 128 => 1 | 130 => 1 | 132 => 2 | 134 => 3 | 136 => 4 | 140 => 5
  | 192 => 2 | 194 => 3 | 196 => 5 | 198 => 6 | 200 => 5 | 204 => 8
  | _ => 0

private def b2n (b : Bool) : ℕ := if b then 1 else 0

private def p2d4State (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) : ℕ :=
  b2n a0 + 2 * b2n a1 + 4 * b2n a2 + 8 * b2n a3 +
  16 * b2n b0 + 32 * b2n b1 + 64 * b2n b2 + 128 * b2n b3

private lemma p2d4_step_check :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 a4 b4 : Bool,
      (!(a0 && a2) && !(a1 && a3) && !(a0 && a3) && !(a2 && a4) && !(a1 && a4) &&
       !(b0 && b2) && !(b1 && b3) && !(b0 && b3) && !(b2 && b4) && !(b1 && b4) &&
       !(a0 && b3) && !(b0 && a3) && !(a1 && b4) && !(a0 && b4) && !(b1 && a4) && !(b0 && a4)) = true →
      3 * ((b2n a4 : ℤ) + (b2n b4 : ℤ)) - 2 ≤
        p2d4Phi (p2d4State a1 a2 a3 a4 b1 b2 b3 b4) - p2d4Phi (p2d4State a0 a1 a2 a3 b0 b1 b2 b3) := by
  decide

/-- **Theorem P2 (`d >= 4`, zero error term!):** If `u ≠ v` outside `O` (`L >= 11` odd) share a common
neighbor `w` outside `O` and `G[U]` has neither `C_{L-2}` nor `C_{L-4}`, then
`3 * (d(u, O) + d(v, O)) <= 2 * L` (hence `3 * min(d(u, O), d(v, O)) <= L`). -/
theorem thm_p2_d4_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 11 ≤ L) (hL_odd : Odd L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hno4c : ¬ (cycleGraph (L - 4) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    3 * (A.card + B.card) ≤ 2 * L := by
  intro Afin Bfin
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  -- Doubling map t ↦ 2 * t on ZMod L is a bijection because L is odd!
  have h2_inv : ∃ inv2 : ZMod L, 2 * inv2 = 1 := by
    rcases hL_odd with ⟨m, rfl⟩
    refine ⟨((m + 1 : ℕ) : ZMod (2 * m + 1)), ?_⟩
    have h1 : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
        (((2 * m + 1) + 1 : ℕ) : ZMod (2 * m + 1)) := by push_cast; ring
    rw [h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  obtain ⟨inv2, hinv2⟩ := h2_inv
  let dbl : ZMod L ≃ ZMod L :=
    { toFun := fun t => 2 * t
      invFun := fun t => inv2 * t
      left_inv := fun t => by calc inv2 * (2 * t) = (2 * inv2) * t := by ring
        _ = 1 * t := by rw [hinv2]
        _ = t := one_mul t
      right_inv := fun t => by calc 2 * (inv2 * t) = (2 * inv2) * t := by ring
        _ = 1 * t := by rw [hinv2]
        _ = t := one_mul t }
  let aB : ZMod L → Bool := fun t => decide (G.Adj u (f (toFin (2 * t))))
  let bB : ZMod L → Bool := fun t => decide (G.Adj v (f (toFin (2 * t))))
  have hno_self : ∀ (z0 : V) (hzU : z0 ∈ U) (hzo : ∀ j, f j ≠ z0) (s : ℕ),
      (s = 4 ∨ s = 6) → ∀ z : ZMod L, ¬ (G.Adj z0 (f (toFin z)) ∧ G.Adj z0 (f (toFin (z + (s : ZMod L))))) := by
    intro z0 hzU hzo s hs z ⟨h1, h2⟩
    rw [htoFin_add] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hzo (toFin z) s (by omega) (by omega) h1 h2
    rcases hs with rfl | rfl
    · rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno2 hcyc
    · rw [show L - 6 + 2 = L - 4 by omega] at hcyc; exact hno4c hcyc
  have hno_cross : ∀ (s : ℕ), (s = 6 ∨ s = 8) → ∀ z : ZMod L,
      ¬ (G.Adj u (f (toFin z)) ∧ G.Adj v (f (toFin (z + (s : ZMod L))))) ∧
      ¬ (G.Adj v (f (toFin z)) ∧ G.Adj u (f (toFin (z + (s : ZMod L))))) := by
    intro s hs z
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj u w v huU hwU hvU huv huw hwv
        hu_out hw_out hv_out hadj_uw hadj_wv (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4c hcyc
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj v w u hvU hwU huU huv.symm hwv.symm huw.symm
        hv_out hw_out hu_out hadj_wv.symm hadj_uw.symm (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4c hcyc
  have hstep : ∀ t : ZMod L,
      3 * ((b2n (aB (t + 4)) : ℤ) + (b2n (bB (t + 4)) : ℤ)) - 2 ≤
        p2d4Phi (p2d4State (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4))
                           (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4))) -
        p2d4Phi (p2d4State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3))
                           (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3))) := by
    intro t
    apply p2d4_step_check
    have ha_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3) → !(aB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [aB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj u (f (toFin (2 * x))) := by
        by_contra hn; simp [hn] at h
      have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by
        by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl
      · exact hno_self u huU hu_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self u huU hu_out 6 (Or.inr rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hb_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3) → !(bB x && bB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [bB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
      have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl
      · exact hno_self v hvU hv_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self v hvU hv_out 6 (Or.inr rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hab_step : ∀ (x : ZMod L) (d : ℕ), (d = 3 ∨ d = 4) →
        !(aB x && bB (x + (d : ZMod L))) = true ∧ !(bB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      constructor
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj u (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr rfl) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr rfl) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have c1 : !(aB t && aB (t + 2)) = true := by simpa using ha_step t 2 (Or.inl rfl)
    have c2 : !(aB (t + 1) && aB (t + 3)) = true := by
      have h := ha_step (t + 1) 2 (Or.inl rfl)
      rwa [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h
    have c3 : !(aB t && aB (t + 3)) = true := by simpa using ha_step t 3 (Or.inr rfl)
    have c4 : !(aB (t + 2) && aB (t + 4)) = true := by
      have h := ha_step (t + 2) 2 (Or.inl rfl)
      rwa [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c5 : !(aB (t + 1) && aB (t + 4)) = true := by
      have h := ha_step (t + 1) 3 (Or.inr rfl)
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c6 : !(bB t && bB (t + 2)) = true := by simpa using hb_step t 2 (Or.inl rfl)
    have c7 : !(bB (t + 1) && bB (t + 3)) = true := by
      have h := hb_step (t + 1) 2 (Or.inl rfl)
      rwa [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h
    have c8 : !(bB t && bB (t + 3)) = true := by simpa using hb_step t 3 (Or.inr rfl)
    have c9 : !(bB (t + 2) && bB (t + 4)) = true := by
      have h := hb_step (t + 2) 2 (Or.inl rfl)
      rwa [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c10 : !(bB (t + 1) && bB (t + 4)) = true := by
      have h := hb_step (t + 1) 3 (Or.inr rfl)
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c11 : !(aB t && bB (t + 3)) = true := by simpa using (hab_step t 3 (Or.inl rfl)).1
    have c12 : !(bB t && aB (t + 3)) = true := by simpa using (hab_step t 3 (Or.inl rfl)).2
    have c13 : !(aB (t + 1) && bB (t + 4)) = true := by
      have h := (hab_step (t + 1) 3 (Or.inl rfl)).1
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c14 : !(aB t && bB (t + 4)) = true := by simpa using (hab_step t 4 (Or.inr rfl)).1
    have c15 : !(bB (t + 1) && aB (t + 4)) = true := by
      have h := (hab_step (t + 1) 3 (Or.inl rfl)).2
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c16 : !(bB t && aB (t + 4)) = true := by simpa using (hab_step t 4 (Or.inr rfl)).2
    simp only [Bool.decide_eq_true] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]; rfl
  let Φ : ZMod L → ℤ := fun t =>
    p2d4Phi (p2d4State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3))
                       (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)))
  have hsum_le : ∑ t : ZMod L, (3 * ((b2n (aB (t + 4)) : ℤ) + (b2n (bB (t + 4)) : ℤ)) - 2) ≤
      ∑ t : ZMod L, (Φ (t + 1) - Φ t) := by
    refine Finset.sum_le_sum (fun t _ => ?_)
    have h := hstep t
    dsimp only [Φ]
    have e1 : t + 1 + 1 = t + 2 := by ring
    have e2 : t + 1 + 2 = t + 3 := by ring
    have e3 : t + 1 + 3 = t + 4 := by ring
    rw [e1, e2, e3]; exact h
  have htele : ∑ t : ZMod L, (Φ (t + 1) - Φ t) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ t : ZMod L, Φ (t + 1) = ∑ t : ZMod L, Φ t :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)
    rw [hshift, sub_self]
  have hsum_card : ∀ (z0 : V), (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 4)))))) : ℤ)) =
      (((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card : ℤ) := by
    intro z0
    have hshift : (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 4)))))) : ℤ)) =
        ∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * t))))) : ℤ) :=
      Fintype.sum_equiv (Equiv.addRight (4 : ZMod L)) _ _ (fun _ => rfl)
    rw [hshift]
    have hdbl : (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * t))))) : ℤ)) =
        ∑ z : ZMod L, (b2n (decide (G.Adj z0 (f (toFin z)))) : ℤ) :=
      Fintype.sum_equiv dbl _ _ (fun _ => rfl)
    rw [hdbl]
    let toFinEquiv : ZMod L ≃ Fin L :=
      { toFun := toFin
        invFun := fun x => (x.val : ZMod L)
        left_inv := fun z => ZMod.natCast_zmod_val z
        right_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt) }
    have hfin : (∑ z : ZMod L, (b2n (decide (G.Adj z0 (f (toFin z)))) : ℤ)) =
        ∑ x : Fin L, (b2n (decide (G.Adj z0 (f x))) : ℤ) :=
      Fintype.sum_equiv toFinEquiv _ _ (fun _ => rfl)
    rw [hfin]
    have hite : ∀ x : Fin L, (b2n (decide (G.Adj z0 (f x))) : ℤ) = if G.Adj z0 (f x) then 1 else 0 := by
      intro x; by_cases h : G.Adj z0 (f x) <;> simp [b2n, h]
    simp_rw [hite, Finset.sum_boole]
  rw [htele, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card] at hsum_le
  have hAeq := hsum_card u
  have hBeq := hsum_card v
  dsimp only [aB, bB] at hsum_le
  rw [hAeq, hBeq] at hsum_le
  simp only [nsmul_eq_mul] at hsum_le
  zify; linarith


private lemma pair_zmod_setup {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
    let Az := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u (f (toFin z)))
    let Bz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v (f (toFin z)))
    ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card = Az.card ∧
    ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card = Bz.card ∧
    (∀ x ∈ Az, x + 4 ∉ Az) ∧ (∀ y ∈ Bz, y + 4 ∉ Bz) ∧
    (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bz, y1 + (k1 : ZMod L) ∈ Az → ∀ y2 ∈ Bz, y2 + (k2 : ZMod L) ∈ Az →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) ∧
    (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Az, y1 + (k1 : ZMod L) ∈ Bz → ∀ y2 ∈ Az, y2 + (k2 : ZMod L) ∈ Bz →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) ∧
    (∀ x ∈ Az, x + 3 ∈ Az → ∀ y ∈ Bz, y + 3 ∈ Bz → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3)) := by
  intro toFin Az Bz
  have hcard_eq : ∀ (z0 : V), ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card =
      ((Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))).card := by
    intro z0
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
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have htoFin_sub : ∀ (z1 z2 : ZMod L), (toFin z1 - toFin z2).val = (z1 - z2).val := by
    intro z1 z2
    have h1 : toFin z1 = toFin z2 + ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by
      apply Fin.ext; dsimp only [toFin]; rw [Fin.val_add, ← ZMod.val_add]; congr 1; ring
    have h2 : toFin z1 - toFin z2 = ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by rw [h1]; abel
    rw [h2]
  have hno4 : ∀ (z0 : V), z0 ∈ U → (∀ j, f j ≠ z0) →
      let Wz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro z0 hzU hz_out Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx4).2
    have h4 : toFin (x + 4) = ⟨((toFin x).val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simpa using htoFin_add x 4
    rw [h4] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hz_out (toFin x) 4 (by omega) (by omega) h1 h2
    rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno hcyc
  have hcr : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) →
      let Au := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
    intro u0 v0 hu0 hv0 huv0 hu0o hv0o Au Bv k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A ⟨hlo, hhi⟩
    have hv1 := (Finset.mem_filter.mp hy1).2
    have hu1 := (Finset.mem_filter.mp hy1A).2
    have hv2 := (Finset.mem_filter.mp hy2).2
    have hu2 := (Finset.mem_filter.mp hy2A).2
    rw [htoFin_add] at hu1 hu2
    rw [← htoFin_sub] at hlo hhi
    exact hno (crossing_6_cycle (by omega) f hmem hadj u0 v0 hu0 hv0 huv0 hu0o hv0o
      k1 k2 hk1 hk2 hks (toFin y1) (toFin y2) hlo hhi hv1 hu1 hv2 hu2)
  refine ⟨hcard_eq u, hcard_eq v, hno4 u huU hu_out, hno4 v hvU hv_out,
    hcr u v huU hvU huv hu_out hv_out, hcr v u hvU huU huv.symm hv_out hu_out, ?_⟩
  intro x hx hx3 y hy hy3 ⟨hlo, hhi⟩
  have hu1 := (Finset.mem_filter.mp hx).2
  have hu2 := (Finset.mem_filter.mp hx3).2
  have hv1 := (Finset.mem_filter.mp hy).2
  have hv2 := (Finset.mem_filter.mp hy3).2
  have h3a : toFin (x + 3) = toFin x + 3 := by
    have h := htoFin_add x 3
    rw [show ((3 : ℕ) : ZMod L) = 3 by norm_num] at h
    rw [h]; apply Fin.ext; dsimp only [toFin]
    rw [Fin.val_add, show (3 : Fin L).val = 3 from by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 3 < L)]]
  have h3b : toFin (y + 3) = toFin y + 3 := by
    have h := htoFin_add y 3
    rw [show ((3 : ℕ) : ZMod L) = 3 by norm_num] at h
    rw [h]; apply Fin.ext; dsimp only [toFin]
    rw [Fin.val_add, show (3 : Fin L).val = 3 from by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 3 < L)]]
  rw [h3a] at hu2; rw [h3b] at hv2
  rw [← htoFin_sub] at hlo hhi
  exact hno (non_crossing_33_cycle (by omega) f hmem hadj u v huU hvU huv hu_out hv_out
    (toFin x) (toFin y) hlo hhi hu1 hu2 hv1 hv2)


private lemma h3_struct_of_nonempty_other {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hno4A : ∀ x ∈ A, x + 4 ∉ A)
    (hnc33 : ∀ x ∈ A, x + 3 ∈ A → ∀ y ∈ B, y + 3 ∈ B → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (hBne : (B.filter (fun y => y + 3 ∈ B)).Nonempty) :
    A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3 := by
  let H3A := A.filter (fun x => x + 3 ∈ A)
  by_cases hAemp : H3A = ∅
  · exact Or.inl hAemp
  · right
    obtain ⟨y0, hy0⟩ := hBne
    have hy0B := (Finset.mem_filter.mp hy0).1
    have hy0_3B := (Finset.mem_filter.mp hy0).2
    have hwin : ∀ x ∈ H3A, (x - y0 + 2).val < 5 := by
      intro x hx
      have hxA := (Finset.mem_filter.mp hx).1
      have hx3A := (Finset.mem_filter.mp hx).2
      have hnc := hnc33 x hxA hx3A y0 hy0B hy0_3B
      have hlt_yx := ZMod.val_lt (y0 - x)
      by_cases h1 : (y0 - x).val < 3
      · have hxy_eq : x - y0 + 2 = ((2 - (y0 - x).val : ℕ) : ZMod L) := by
          have hsub : y0 - x = ((y0 - x).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
          have hadd : ((2 - (y0 - x).val : ℕ) : ZMod L) + ((y0 - x).val : ZMod L) = 2 := by
            rw [← Nat.cast_add, show 2 - (y0 - x).val + (y0 - x).val = 2 by omega]; norm_num
          linear_combination -hsub - hadd
        rw [hxy_eq, ZMod.val_natCast_of_lt (by omega)]; omega
      · have h2 : L - 3 < (y0 - x).val := by omega
        have hxy_eq : x - y0 + 2 = ((L + 2 - (y0 - x).val : ℕ) : ZMod L) := by
          have hsub : y0 - x = ((y0 - x).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
          have hadd : ((L + 2 - (y0 - x).val : ℕ) : ZMod L) + ((y0 - x).val : ZMod L) = 2 := by
            rw [← Nat.cast_add, show L + 2 - (y0 - x).val + (y0 - x).val = L + 2 by omega,
              Nat.cast_add, ZMod.natCast_self, zero_add]; norm_num
          linear_combination -hsub - hadd
        rw [hxy_eq, ZMod.val_natCast_of_lt (by omega)]; omega
    have hAne : H3A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
    let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
    have hTne : T.Nonempty := hAne.image _
    obtain ⟨m, hmT, hm_min⟩ := Finset.exists_min_image T id hTne
    obtain ⟨x0, hx0H, hx0_eq⟩ := Finset.mem_image.mp hmT
    refine ⟨x0, hx0H, fun x hx => ?_⟩
    have hmx_le : m ≤ (x - y0 + 2).val := hm_min _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hx_lt5 := hwin x hx
    have hx0_lt5 := hwin x0 hx0H
    have hdiff_eq : x - x0 = (((x - y0 + 2).val - m : ℕ) : ZMod L) := by
      have ha : x - y0 + 2 = ((x - y0 + 2).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
      have hb : x0 - y0 + 2 = (m : ZMod L) := by rw [← hx0_eq]; exact (ZMod.natCast_zmod_val _).symm
      have hc : (((x - y0 + 2).val - m : ℕ) : ZMod L) + (m : ZMod L) = ((x - y0 + 2).val : ZMod L) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hmx_le]
      linear_combination ha - hb - hc
    have hd_lt5 : (x - y0 + 2).val - m < 5 := by omega
    have hx0A := (Finset.mem_filter.mp hx0H).1
    have hx0_3A := (Finset.mem_filter.mp hx0H).2
    have hxA := (Finset.mem_filter.mp hx).1
    have hx3A := (Finset.mem_filter.mp hx).2
    have hcases : (x - y0 + 2).val - m = 0 ∨ (x - y0 + 2).val - m = 1 ∨
        (x - y0 + 2).val - m = 2 ∨ (x - y0 + 2).val - m = 3 ∨ (x - y0 + 2).val - m = 4 := by omega
    rcases hcases with hd | hd | hd | hd | hd
    · left; rw [hd] at hdiff_eq; simp at hdiff_eq; linear_combination hdiff_eq
    · exfalso; rw [hd] at hdiff_eq; simp at hdiff_eq
      have : x + 3 = x0 + 4 := by linear_combination hdiff_eq
      exact hno4A x0 hx0A (this ▸ hx3A)
    · right; left; rw [hd] at hdiff_eq; simp at hdiff_eq; linear_combination hdiff_eq
    · right; right; rw [hd] at hdiff_eq; simp at hdiff_eq; linear_combination hdiff_eq
    · exfalso; rw [hd] at hdiff_eq; simp at hdiff_eq
      have : x = x0 + 4 := by linear_combination hdiff_eq
      exact hno4A x0 hx0A (this ▸ hxA)


private def cr6OkList (L : Nat) (Au Bv : List Nat) : Bool :=
  ([1, 2, 3, 4, 5] : List Nat).all fun k1 =>
    let k2 := 6 - k1
    Bv.all fun y1 =>
      if !Au.contains ((y1 + k1) % L) then true
      else Bv.all fun y2 =>
        if !Au.contains ((y2 + k2) % L) then true
        else
          let d := (y2 + L - y1) % L
          !(k1 <= d && d <= L - k2)


private def nc33OkList (L : Nat) (A B : List Nat) : Bool :=
  A.all fun x =>
    if !A.contains ((x + 3) % L) then true
    else B.all fun y =>
      if !B.contains ((y + 3) % L) then true
      else
        let d := (y + L - x) % L
        !(3 <= d && d <= L - 3)


private lemma card_no_consec_le (S : Finset ℕ) (a len : ℕ) (last : Bool)
    (hsub : ∀ x ∈ S, a ≤ x ∧ x < a + len)
    (hlast : last = true → a ∉ S)
    (hnc : ∀ x ∈ S, x + 1 ∉ S) :
    S.card ≤ (len + (if last then 0 else 1)) / 2 := by
  induction len using Nat.strong_induction_on generalizing a S last with
  | h len ih =>
    by_cases h0 : len = 0
    · have : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by have := hsub x hx; omega)
      rw [this, Finset.card_empty]; omega
    · by_cases ha : a ∈ S
      · have hlastf : last = false := by cases last; rfl; exact absurd ha (hlast rfl)
        let S' := S.erase a
        have h1 := ih (len - 1) (by omega) S' (a + 1) true
          (fun x hx => by
            have hx' := hsub x (Finset.mem_erase.mp hx).2
            have hne := (Finset.mem_erase.mp hx).1; omega)
          (fun _ hmem => hnc a ha (Finset.mem_erase.mp hmem).2)
          (fun x hx h1 => hnc x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp h1).2)
        have hce : S.card = S'.card + 1 := (Finset.card_erase_add_one ha).symm
        simp only [hlastf, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        omega
      · have h1 := ih (len - 1) (by omega) S (a + 1) false
          (fun x hx => by
            have hx' := hsub x hx
            have hne : x ≠ a := fun h => ha (h ▸ hx); omega)
          (fun h => Bool.noConfusion h) hnc
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega


private lemma cr6OkList_of_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hcr : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (LA LB : List ℕ)
    (hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A)
    (hLB : ∀ y ∈ LB, y < L ∧ (y : ZMod L) ∈ B)
    (hLA_cov : ∀ x < L, (x : ZMod L) ∈ A → x ∈ LA) :
    cr6OkList L LA LB = true := by
  unfold cr6OkList
  rw [List.all_eq_true]; intro k1 hk1
  have hk1_r : 1 ≤ k1 ∧ k1 ≤ 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk1; omega
  rw [List.all_eq_true]; intro y1 hy1
  by_cases h1 : LA.contains ((y1 + k1) % L)
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.all_eq_true]; intro y2 hy2
    by_cases h2 : LA.contains ((y2 + (6 - k1)) % L)
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      have hy1B := (hLB y1 hy1).2; have hy1lt := (hLB y1 hy1).1
      have hy2B := (hLB y2 hy2).2; have hy2lt := (hLB y2 hy2).1
      have ha1 := (hLA _ (List.contains_iff_mem.mp h1)).2
      have ha2 := (hLA _ (List.contains_iff_mem.mp h2)).2
      rw [ZMod.natCast_mod, Nat.cast_add] at ha1 ha2
      have hbad := hcr k1 (6 - k1) (by omega) (by omega) (by omega) _ hy1B ha1 _ hy2B ha2
      have hdeq : ((y2 : ZMod L) - (y1 : ZMod L)).val = (y2 + L - y1) % L := by
        have hz : ((y2 : ZMod L) - (y1 : ZMod L)) = (((y2 + L - y1) % L : ℕ) : ZMod L) := by
          rw [ZMod.natCast_mod]
          have h1' : (((y2 + L - y1 : ℕ) : ZMod L)) + (y1 : ZMod L) = (y2 : ZMod L) := by
            rw [← Nat.cast_add, show y2 + L - y1 + y1 = y2 + L by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
          linear_combination -h1'
        rw [hz, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
      rw [hdeq] at hbad
      by_cases hlo : k1 ≤ (y2 + L - y1) % L
      · exact Or.inr (fun hhi => hbad ⟨hlo, hhi⟩)
      · exact Or.inl hlo
    · have h2f : LA.contains ((y2 + (6 - k1)) % L) = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.not_false, ↓reduceIte]
  · have h1f : LA.contains ((y1 + k1) % L) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.not_false, ↓reduceIte]


private def h3StructOkAux (L : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | [x, y] => let d := (y + L - x) % L; d == 2 || d == 3 || d == L - 2 || d == L - 3
  | _ => false

private def h3StructOkList (L : Nat) (A : List Nat) : Bool :=
  h3StructOkAux L (A.filter (fun x => A.contains ((x + 3) % L)))

private def btSmallB_av (L sz : Nat) (A : List Nat) : List Nat → List Nat → Bool
  | [], B =>
    if B.length < sz then true
    else !(cr6OkList L A B && nc33OkList L A B)
  | y :: ys, B =>
    if B.length + (ys.length + 1) < sz then true
    else
      let okSkip := btSmallB_av L sz A ys B
      let okTake :=
        if B.contains ((y + L - 4) % L) || B.contains ((y + 4) % L) then true
        else btSmallB_av L sz A ys (y :: B)
      okSkip && okTake

private def btSmallB4 (L sz : Nat) (A : List Nat) : Nat → Bool → List Nat → Bool
  | 0, _, B =>
    if B.length < sz then true
    else !(cr6OkList L A B && cr6OkList L B A && nc33OkList L A B)
  | rem + 1, last, B =>
    let idx := L - (rem + 1)
    let maxMore := (rem + 1 + (if last then 0 else 1)) / 2
    if B.length + maxMore < sz then true
    else
      let okSkip := btSmallB4 L sz A rem false B
      let v := (4 * idx) % L
      let okTake :=
        if last || (idx == L - 1 && B.contains 0) then true
        else btSmallB4 L sz A rem true (v :: B)
      okSkip && okTake

private def btSmallA4 (L sz : Nat) (isP2 : Bool) : Nat → Bool → List Nat → Bool
  | 0, _, A =>
    if A.length < sz then true
    else if !h3StructOkList L A then true
    else if isP2 then
      let av := (List.range L).filter (fun y => !(A.contains ((y + 6) % L)) && !(A.contains ((y + L - 6) % L)))
      btSmallB_av L sz A av []
    else
      btSmallB4 L sz A L false []
  | rem + 1, last, A =>
    let idx := L - (rem + 1)
    let maxMore := (rem + 1 + (if last then 0 else 1)) / 2
    if A.length + maxMore < sz then true
    else
      let okSkip := btSmallA4 L sz isP2 rem false A
      let v := (4 * idx) % L
      let okTake :=
        if last || idx == L - 1 then true
        else btSmallA4 L sz isP2 rem true (v :: A)
      okSkip && okTake

private lemma bt17_check : btSmallA4 17 6 true 16 true [0] = true := by decide

private lemma nc33OkList_of_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hnc : ∀ x ∈ A, x + 3 ∈ A → ∀ y ∈ B, y + 3 ∈ B → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (LA LB : List ℕ)
    (hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A)
    (hLB : ∀ y ∈ LB, y < L ∧ (y : ZMod L) ∈ B) :
    nc33OkList L LA LB = true := by
  unfold nc33OkList
  rw [List.all_eq_true]; intro x hx
  by_cases h1 : LA.contains ((x + 3) % L)
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.all_eq_true]; intro y hy
    by_cases h2 : LB.contains ((y + 3) % L)
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      have hxA := (hLA x hx).2; have hxlt := (hLA x hx).1
      have hx3 := (hLA _ (List.contains_iff_mem.mp h1)).2
      have hyB := (hLB y hy).2; have hylt := (hLB y hy).1
      have hy3 := (hLB _ (List.contains_iff_mem.mp h2)).2
      rw [ZMod.natCast_mod, Nat.cast_add] at hx3 hy3
      have hbad := hnc _ hxA hx3 _ hyB hy3
      have hdeq : ((y : ZMod L) - (x : ZMod L)).val = (y + L - x) % L := by
        have hz : ((y : ZMod L) - (x : ZMod L)) = (((y + L - x) % L : ℕ) : ZMod L) := by
          rw [ZMod.natCast_mod]
          have h1' : (((y + L - x : ℕ) : ZMod L)) + (x : ZMod L) = (y : ZMod L) := by
            rw [← Nat.cast_add, show y + L - x + x = y + L by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
          linear_combination -h1'
        rw [hz, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
      rw [hdeq] at hbad
      by_cases hlo : 3 ≤ (y + L - x) % L
      · exact Or.inr (fun hhi => hbad ⟨hlo, hhi⟩)
      · exact Or.inl hlo
    · have h2f : LB.contains ((y + 3) % L) = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.not_false, ↓reduceIte]
  · have h1f : LA.contains ((x + 3) % L) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.not_false, ↓reduceIte]

private lemma h3StructOkList_of_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A : Finset (ZMod L)) (hno4A : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3)
    (LA : List ℕ) (hnd : LA.Nodup)
    (hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A) :
    h3StructOkList L LA = true := by
  let H3L := LA.filter (fun x => LA.contains ((x + 3) % L))
  have hH3_mem : ∀ x ∈ H3L, x < L ∧ (x : ZMod L) ∈ A.filter (fun z => z + 3 ∈ A) := by
    intro x hx
    have hxf := List.mem_filter.mp hx
    have hx1 := hLA x hxf.1
    have hx3 := (hLA _ (List.contains_iff_mem.mp hxf.2)).2
    rw [ZMod.natCast_mod, Nat.cast_add] at hx3
    exact ⟨hx1.1, Finset.mem_filter.mpr ⟨hx1.2, hx3⟩⟩
  have hH3_nd : H3L.Nodup := List.Nodup.filter _ hnd
  rcases hH3 with hemp | ⟨x0, hx0, hx0_all⟩
  · have hnil : H3L = [] := by
      cases h : H3L with
      | nil => rfl
      | cons a _ =>
        have ha := (hH3_mem a (h ▸ List.mem_cons_self)).2
        rw [hemp] at ha; exact absurd ha (Finset.notMem_empty _)
    change h3StructOkAux L H3L = true
    rw [hnil]; rfl
  · have hH3_le2 : H3L.length ≤ 2 := by
      have hnot_both : ¬ (x0 + 2 ∈ A.filter (fun z => z + 3 ∈ A) ∧ x0 + 3 ∈ A.filter (fun z => z + 3 ∈ A)) := by
        intro ⟨h2, h3⟩
        exact hno4A (x0 + 2) (Finset.mem_filter.mp h2).1 (by convert (Finset.mem_filter.mp h3).2 using 1; ring)
      have hfin_le2 : (A.filter (fun z => z + 3 ∈ A)).card ≤ 2 := by
        by_cases h2 : x0 + 2 ∈ A.filter (fun z => z + 3 ∈ A)
        · have hsub : A.filter (fun z => z + 3 ∈ A) ⊆ {x0, x0 + 2} := by
            intro z hz; rcases hx0_all z hz with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd ⟨h2, hz⟩ hnot_both
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        · have hsub : A.filter (fun z => z + 3 ∈ A) ⊆ {x0, x0 + 3} := by
            intro z hz; rcases hx0_all z hz with rfl | rfl | rfl
            · simp
            · exact absurd hz h2
            · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      rw [← List.toFinset_card_of_nodup hH3_nd]
      calc H3L.toFinset.card ≤ (A.filter (fun z => z + 3 ∈ A)).card := by
            refine Finset.card_le_card_of_injOn (fun x => (x : ZMod L)) ?_ ?_
            · intro x hx; exact (hH3_mem x (List.mem_toFinset.mp hx)).2
            · intro a ha b hb h
              have ha' := (hH3_mem a (List.mem_toFinset.mp ha)).1
              have hb' := (hH3_mem b (List.mem_toFinset.mp hb)).1
              have hv := congrArg ZMod.val h
              rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
        _ ≤ 2 := hfin_le2
    change h3StructOkAux L H3L = true
    rcases h : H3L with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · rfl
    · rfl
    · have ha := hH3_mem a (h ▸ List.mem_cons_self)
      have hb := hH3_mem b (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have hne : a ≠ b := by
        have hnd2 : [a, b].Nodup := h ▸ hH3_nd
        simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd2
        exact hnd2.1
      have hzne : (a : ZMod L) ≠ (b : ZMod L) := fun hz => by
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hv
        exact hne hv
      have hnot_both : ¬ (x0 + 2 ∈ A.filter (fun z => z + 3 ∈ A) ∧ x0 + 3 ∈ A.filter (fun z => z + 3 ∈ A)) := by
        intro ⟨h2, h3⟩
        exact hno4A (x0 + 2) (Finset.mem_filter.mp h2).1 (by convert (Finset.mem_filter.mp h3).2 using 1; ring)
      have hdiff_z : (b : ZMod L) - (a : ZMod L) = 2 ∨ (b : ZMod L) - (a : ZMod L) = 3 ∨
          (b : ZMod L) - (a : ZMod L) = -2 ∨ (b : ZMod L) - (a : ZMod L) = -3 := by
        rcases hx0_all _ ha.2 with h1 | h1 | h1 <;> rcases hx0_all _ hb.2 with h2 | h2 | h2
        · exact absurd (h1.trans h2.symm) hzne
        · left; linear_combination h2 - h1
        · right; left; linear_combination h2 - h1
        · right; right; left; linear_combination h2 - h1
        · exact absurd (h1.trans h2.symm) hzne
        · exact absurd ⟨h1 ▸ ha.2, h2 ▸ hb.2⟩ hnot_both
        · right; right; right; linear_combination h2 - h1
        · exact absurd ⟨h2 ▸ hb.2, h1 ▸ ha.2⟩ hnot_both
        · exact absurd (h1.trans h2.symm) hzne
      have hdeq : ((b : ZMod L) - (a : ZMod L)).val = (b + L - a) % L := by
        have hz : ((b : ZMod L) - (a : ZMod L)) = (((b + L - a) % L : ℕ) : ZMod L) := by
          rw [ZMod.natCast_mod]
          have h1' : (((b + L - a : ℕ) : ZMod L)) + (a : ZMod L) = (b : ZMod L) := by
            rw [← Nat.cast_add, show b + L - a + a = b + L by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
          linear_combination -h1'
        rw [hz, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
      dsimp only [h3StructOkAux]
      simp only [Bool.or_eq_true, beq_iff_eq]
      rcases hdiff_z with hd | hd | hd | hd
      · left; left; left; rw [← hdeq, hd]; simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega)
      · left; left; right; rw [← hdeq, hd]; simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)
      · left; right; rw [← hdeq, hd]
        have hneg : (-2 : ZMod L) = ((L - 2 : ℕ) : ZMod L) := by
          have : ((L - 2 : ℕ) : ZMod L) + 2 = 0 := by
            rw [show (2 : ZMod L) = ((2 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
              show L - 2 + 2 = L by omega, ZMod.natCast_self]
          linear_combination -this
        rw [hneg, ZMod.val_natCast_of_lt (by omega)]
      · right; rw [← hdeq, hd]
        have hneg : (-3 : ZMod L) = ((L - 3 : ℕ) : ZMod L) := by
          have : ((L - 3 : ℕ) : ZMod L) + 3 = 0 := by
            rw [show (3 : ZMod L) = ((3 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
              show L - 3 + 3 = L by omega, ZMod.natCast_self]
          linear_combination -this
        rw [hneg, ZMod.val_natCast_of_lt (by omega)]
    · rw [h] at hH3_le2; simp at hH3_le2

private lemma btSmallB_av_sound {L : ℕ} [NeZero L] (hL : 13 ≤ L) (sz : ℕ)
    (A B : Finset (ZMod L)) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hBcard : sz ≤ B.card)
    (hcrAB : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hnc : ∀ x ∈ A, x + 3 ∈ A → ∀ y ∈ B, y + 3 ∈ B → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (LA : List ℕ)
    (hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A)
    (hLA_cov : ∀ x < L, (x : ZMod L) ∈ A → x ∈ LA)
    (av : List ℕ) (hav_nd : av.Nodup) (hav_lt : ∀ y ∈ av, y < L)
    (hav_cov : ∀ y < L, (y : ZMod L) ∈ B → y ∈ av)
    (hbt : btSmallB_av L sz LA av [] = true) : False := by
  let SB : Finset ℕ := (Finset.range L).filter (fun y => (y : ZMod L) ∈ B)
  have hSBcard : SB.card = B.card := by
    refine Finset.card_bij (fun y _ => (y : ZMod L)) (fun y hy => (Finset.mem_filter.mp hy).2)
      (fun a ha b hb h => by
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
             ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] at this)
      (fun z hz => ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), by simpa using hz⟩, ZMod.natCast_zmod_val z⟩)
  have hmain : ∀ (rem : List ℕ) (LB : List ℕ), rem.Nodup → LB.Nodup →
      (∀ y ∈ rem, y < L) →
      (∀ y ∈ LB, y ∈ SB) →
      (∀ y ∈ SB, y ∈ LB ∨ y ∈ rem) →
      (∀ y ∈ LB, y ∉ rem) →
      btSmallB_av L sz LA rem LB = true → False := by
    intro rem; induction rem with
    | nil =>
      intro LB _ hLBnd _ hLB_in hcov _ hbt'
      have hlen : LB.length = SB.card := by
        rw [← List.toFinset_card_of_nodup hLBnd]
        congr 1; ext y; rw [List.mem_toFinset]
        exact ⟨fun h => hLB_in y h, fun h => (hcov y h).resolve_right (by simp)⟩
      simp only [btSmallB_av, show ¬ (LB.length < sz) by omega, ↓reduceIte, Bool.not_eq_true'] at hbt'
      have h1 := cr6OkList_of_zmod hL A B hcrAB LA LB hLA
        (fun y hy => ⟨Finset.mem_range.mp (Finset.mem_filter.mp (hLB_in y hy)).1, (Finset.mem_filter.mp (hLB_in y hy)).2⟩)
        hLA_cov
      have h2 := nc33OkList_of_zmod hL A B hnc LA LB hLA
        (fun y hy => ⟨Finset.mem_range.mp (Finset.mem_filter.mp (hLB_in y hy)).1, (Finset.mem_filter.mp (hLB_in y hy)).2⟩)
      rw [h1, h2] at hbt'; exact Bool.noConfusion hbt'
    | cons y ys ih =>
      intro LB hnd_r hLBnd hlt_r hLB_in hcov hdisj hbt'
      have hy_lt : y < L := hlt_r y List.mem_cons_self
      have hsub_tot : SB ⊆ LB.toFinset ∪ (y :: ys).toFinset := by
        intro z hz; rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]; exact hcov z hz
      have hcard_le : SB.card ≤ LB.length + (ys.length + 1) := by
        calc SB.card ≤ (LB.toFinset ∪ (y :: ys).toFinset).card := Finset.card_le_card hsub_tot
          _ ≤ LB.toFinset.card + (y :: ys).toFinset.card := Finset.card_union_le _ _
          _ = LB.length + (ys.length + 1) := by rw [List.toFinset_card_of_nodup hLBnd, List.toFinset_card_of_nodup hnd_r]; simp
      have hnot_pr : ¬ (LB.length + (ys.length + 1) < sz) := by omega
      simp only [btSmallB_av, hnot_pr, ↓reduceIte, Bool.and_eq_true] at hbt'
      have hy_notin_ys : y ∉ ys := (List.nodup_cons.mp hnd_r).1
      have hys_nd : ys.Nodup := (List.nodup_cons.mp hnd_r).2
      by_cases hyS : y ∈ SB
      · have hyB : (y : ZMod L) ∈ B := (Finset.mem_filter.mp hyS).2
        have hnot4 : (LB.contains ((y + L - 4) % L) || LB.contains ((y + 4) % L)) = false := by
          rw [Bool.or_eq_false_iff]
          simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
          constructor
          · intro hm
            have hmB := (Finset.mem_filter.mp (hLB_in _ hm)).2
            have hz : ((((y + L - 4) % L : ℕ) : ZMod L)) + 4 = (y : ZMod L) := by
              rw [ZMod.natCast_mod, show (4 : ZMod L) = ((4 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
                show y + L - 4 + 4 = y + L by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
            exact hno4B _ hmB (hz ▸ hyB)
          · intro hm
            have hmB := (Finset.mem_filter.mp (hLB_in _ hm)).2
            rw [ZMod.natCast_mod, Nat.cast_add] at hmB
            exact hno4B _ hyB hmB
        have hbt2 := hbt'.2
        change (if LB.contains ((y + L - 4) % L) || LB.contains ((y + 4) % L) then true
          else btSmallB_av L sz LA ys (y :: LB)) = true at hbt2
        simp only [hnot4, Bool.false_eq_true, ↓reduceIte] at hbt2
        have hy_notin_LB : y ∉ LB := fun hm => hdisj y hm List.mem_cons_self
        exact ih (y :: LB) hys_nd (List.nodup_cons.mpr ⟨hy_notin_LB, hLBnd⟩)
          (fun z hz => hlt_r z (List.mem_cons_of_mem _ hz))
          (fun z hz => by rcases List.mem_cons.mp hz with rfl | h; exact hyS; exact hLB_in z h)
          (fun z hz => by
            rcases hcov z hz with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.mp h with rfl | h2
              · exact Or.inl List.mem_cons_self
              · exact Or.inr h2)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | h
            · exact hy_notin_ys
            · intro h2; exact hdisj z h (List.mem_cons_of_mem _ h2)) hbt2
      · exact ih LB hys_nd hLBnd (fun z hz => hlt_r z (List.mem_cons_of_mem _ hz)) hLB_in
          (fun z hz => by
            rcases hcov z hz with h | h
            · exact Or.inl h
            · rcases List.mem_cons.mp h with rfl | h2
              · exact absurd hz hyS
              · exact Or.inr h2)
          (fun z hz h2 => hdisj z hz (List.mem_cons_of_mem _ h2)) hbt'.1
  exact hmain av [] hav_nd (by simp) hav_lt (fun _ h => by simp at h)
    (fun y hy => Or.inr (hav_cov y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2))
    (fun _ h => by simp at h) hbt

private lemma btSmallB4_sound {L : ℕ} [NeZero L] (hL : 13 ≤ L) (inv4 : ℕ)
    (h4inv : (inv4 : ZMod L) * 4 = 1) (sz : ℕ)
    (A B : Finset (ZMod L)) (hno4B : ∀ y ∈ B, y + 4 ∉ B) (hBcard : sz ≤ B.card)
    (hcrAB : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hcrBA : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ A, y1 + (k1 : ZMod L) ∈ B → ∀ y2 ∈ A, y2 + (k2 : ZMod L) ∈ B →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hnc : ∀ x ∈ A, x + 3 ∈ A → ∀ y ∈ B, y + 3 ∈ B → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (LA : List ℕ)
    (hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A)
    (hLA_cov : ∀ x < L, (x : ZMod L) ∈ A → x ∈ LA)
    (hbt : btSmallB4 L sz LA L false [] = true) : False := by
  have hinv4' : (4 : ZMod L) * (inv4 : ZMod L) = 1 := by rw [mul_comm]; exact h4inv
  let S : Finset ℕ := (Finset.range L).filter (fun i => ((4 * i : ℕ) : ZMod L) ∈ B)
  have hScard : S.card = B.card := by
    refine Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod L)) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a ha b hb h => by
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h' : (4 : ZMod L) * (a : ZMod L) = (4 : ZMod L) * (b : ZMod L) := by simpa [Nat.cast_mul] using h
        have hz : (a : ZMod L) = (b : ZMod L) := by
          calc (a : ZMod L) = ((inv4 : ZMod L) * 4) * (a : ZMod L) := by rw [h4inv, one_mul]
            _ = (inv4 : ZMod L) * (4 * (a : ZMod L)) := by ring
            _ = (inv4 : ZMod L) * (4 * (b : ZMod L)) := by rw [h']
            _ = ((inv4 : ZMod L) * 4) * (b : ZMod L) := by ring
            _ = (b : ZMod L) := by rw [h4inv, one_mul]
        have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv)
      (fun z hz => by
        let i := ((inv4 : ZMod L) * z).val
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ?_⟩
        · have hzi : ((4 * i : ℕ) : ZMod L) = z := by
            rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod L) * ((inv4 : ZMod L) * z) = (4 * (inv4 : ZMod L)) * z by ring, hinv4', one_mul]
          rwa [hzi]
        · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod L) * ((inv4 : ZMod L) * z) = (4 * (inv4 : ZMod L)) * z by ring, hinv4', one_mul])
  have hSnc : ∀ i ∈ S, i + 1 ∉ S := by
    intro i hi h1
    have ha1 := (Finset.mem_filter.mp hi).2; have ha2 := (Finset.mem_filter.mp h1).2
    have heq : ((4 * (i + 1) : ℕ) : ZMod L) = ((4 * i : ℕ) : ZMod L) + 4 := by push_cast; ring
    rw [heq] at ha2; exact hno4B _ ha1 ha2
  have h0_last : ¬ (0 ∈ S ∧ L - 1 ∈ S) := by
    intro ⟨h0, hl⟩
    have ha0 := (Finset.mem_filter.mp h0).2; have hal := (Finset.mem_filter.mp hl).2
    have heq : ((4 * (L - 1) : ℕ) : ZMod L) + 4 = ((4 * 0 : ℕ) : ZMod L) := by
      rw [show (4 : ZMod L) = ((4 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
        show 4 * (L - 1) + 4 = 4 * L by omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]; simp
    exact hno4B _ hal (heq.symm ▸ ha0)
  have hinv_id : ∀ i < L, ((inv4 : ZMod L) * (((4 * i) % L : ℕ) : ZMod L)).val = i := fun i hi => by
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
        show (inv4 : ZMod L) * (4 * (i : ZMod L)) = ((inv4 : ZMod L) * 4) * (i : ZMod L) by ring,
        h4inv, one_mul, ZMod.val_natCast_of_lt hi]
  have hmain : ∀ (rem : ℕ) (last : Bool) (LB : List ℕ), rem ≤ L → LB.Nodup →
      (last = true → L - rem ∉ S) →
      (∀ v, v ∈ LB ↔ ∃ i ∈ S, i < L - rem ∧ v = (4 * i) % L) →
      btSmallB4 L sz LA rem last LB = true → False := by
    intro rem; induction rem with
    | zero =>
      intro last LB _ hnd _ hmem hbt'
      have hlen : LB.length = S.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((inv4 : ZMod L) * (v : ZMod L)).val) ?_ ?_ ?_
        · intro v hv; obtain ⟨i, hiS, hiL, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv); rwa [hinv_id i hiL]
        · intro a ha b hb heq
          obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          rw [hinv_id ia hia, hinv_id ib hib] at heq; rw [heq]
        · intro i hiS; have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
          exact ⟨(4 * i) % L, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hiL, rfl⟩), hinv_id i hiL⟩
      simp only [btSmallB4, show ¬ (LB.length < sz) by omega, ↓reduceIte, Bool.not_eq_true'] at hbt'
      have hLB : ∀ y ∈ LB, y < L ∧ (y : ZMod L) ∈ B := fun y hy => by
        obtain ⟨i, hiS, _, rfl⟩ := (hmem y).mp hy
        exact ⟨Nat.mod_lt _ (by omega), by rw [ZMod.natCast_mod]; exact (Finset.mem_filter.mp hiS).2⟩
      have hLB_cov : ∀ y < L, (y : ZMod L) ∈ B → y ∈ LB := fun y hy hyB => by
        let i := ((inv4 : ZMod L) * (y : ZMod L)).val
        refine (hmem y).mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ZMod.val_lt _, ?_⟩
        · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod L) * ((inv4 : ZMod L) * (y : ZMod L)) = (4 * (inv4 : ZMod L)) * (y : ZMod L) by ring, hinv4', one_mul]
          exact hyB
        · have hz : (((4 * i) % L : ℕ) : ZMod L) = (y : ZMod L) := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod L) * ((inv4 : ZMod L) * (y : ZMod L)) = (4 * (inv4 : ZMod L)) * (y : ZMod L) by ring, hinv4', one_mul]
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hy] at hv; exact hv.symm
      have h1 := cr6OkList_of_zmod hL A B hcrAB LA LB hLA hLB hLA_cov
      have h2 := cr6OkList_of_zmod hL B A hcrBA LB LA hLB hLA hLB_cov
      have h3 := nc33OkList_of_zmod hL A B hnc LA LB hLA hLB
      rw [h1, h2, h3] at hbt'; exact Bool.noConfusion hbt'
    | succ rem ih =>
      intro last LB hrem hnd hlast hmem hbt'
      let idx := L - (rem + 1)
      have hlen_lt : LB.length = (S.filter (fun i => i < idx)).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((inv4 : ZMod L) * (v : ZMod L)).val) ?_ ?_ ?_
        · intro v hv; obtain ⟨i, hiS, hiidx, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv)
          rw [hinv_id i (by omega)]; exact Finset.mem_filter.mpr ⟨hiS, hiidx⟩
        · intro a ha b hb heq
          obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          rw [hinv_id ia (by omega), hinv_id ib (by omega)] at heq; rw [heq]
        · intro i hi; have hiS := (Finset.mem_filter.mp hi).1; have hiidx := (Finset.mem_filter.mp hi).2
          exact ⟨(4 * i) % L, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hiidx, rfl⟩), hinv_id i (by omega)⟩
      have hrem_card : (S.filter (fun i => ¬ i < idx)).card ≤ (rem + 1 + (if last then 0 else 1)) / 2 :=
        card_no_consec_le (S.filter (fun i => ¬ i < idx)) idx (rem + 1) last
          (fun i hi => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            have := (Finset.mem_filter.mp hi).2; omega)
          (fun hl hmem => hlast hl (Finset.mem_filter.mp hmem).1)
          (fun i hi h1 => hSnc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp h1).1)
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i < idx)
      have hnot_pr : ¬ (LB.length + (rem + 1 + (if last then 0 else 1)) / 2 < sz) := by omega
      simp only [btSmallB4, hnot_pr, ↓reduceIte, Bool.and_eq_true] at hbt'
      by_cases hidx : idx ∈ S
      · have hlastf : last = false := by cases last; rfl; exact absurd hidx (hlast rfl)
        have hnotL : (last || (idx == L - 1 && LB.contains 0)) = false := by
          rw [hlastf, Bool.false_or, Bool.and_eq_false_iff]
          simp only [Bool.eq_false_iff, ne_eq, beq_iff_eq, List.contains_iff_mem]
          by_cases hlasti : idx = L - 1
          · right; intro h0
            obtain ⟨i0, hi0S, hi0lt, h4i0⟩ := (hmem 0).mp h0
            have hi0z : i0 = 0 := by
              have := hinv_id i0 (by omega); rw [← h4i0] at this; simpa using this.symm
            rw [hi0z] at hi0S; exact h0_last ⟨hi0S, hlasti ▸ hidx⟩
          · exact Or.inl hlasti
        have hbt2 := hbt'.2
        change (if last || (idx == L - 1 && LB.contains 0) then true else btSmallB4 L sz LA rem true (((4 * idx) % L) :: LB)) = true at hbt2
        simp only [hnotL, Bool.false_eq_true, ↓reduceIte] at hbt2
        have hnot_in : (4 * idx) % L ∉ LB := by
          intro hm; obtain ⟨i, _, hilt, heq⟩ := (hmem _).mp hm
          have h1 := hinv_id i (by omega); have h2 := hinv_id idx (by omega); rw [← heq] at h1; omega
        exact ih true (((4 * idx) % L) :: LB) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
          (fun _ => by rw [show L - rem = idx + 1 by omega]; exact hSnc idx hidx)
          (fun v => by
            simp only [List.mem_cons, hmem]
            constructor
            · rintro (rfl | ⟨i, hiS, hilt, rfl⟩); exact ⟨idx, hidx, by omega, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              by_cases hie : i = idx; exact Or.inl (by rw [hie]); exact Or.inr ⟨i, hiS, by omega, rfl⟩) hbt2
      · exact ih false LB (by omega) hnd (fun h => Bool.noConfusion h)
          (fun v => by
            rw [hmem]; constructor
            · rintro ⟨i, hiS, hilt, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              refine ⟨i, hiS, ?_, rfl⟩
              by_contra hge; have : idx = i := (by omega); exact hidx (this ▸ hiS)) hbt'.1
  exact hmain L false [] (le_refl L) (by simp) (fun h => Bool.noConfusion h) (fun _ => by simp) hbt

private lemma btSmallA4_sound {L : ℕ} [NeZero L] (hL : 13 ≤ L) (inv4 : ℕ)
    (h4inv : (inv4 : ZMod L) * 4 = 1) (sz : ℕ) (isP2 : Bool)
    (A B : Finset (ZMod L)) (h0A : (0 : ZMod L) ∈ A)
    (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hAcard : sz ≤ A.card) (hBcard : sz ≤ B.card)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3)
    (hno6 : isP2 = true → ∀ y ∈ B, y + 6 ∉ A ∧ y - 6 ∉ A)
    (hcrAB : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hcrBA : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ A, y1 + (k1 : ZMod L) ∈ B → ∀ y2 ∈ A, y2 + (k2 : ZMod L) ∈ B →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hnc : ∀ x ∈ A, x + 3 ∈ A → ∀ y ∈ B, y + 3 ∈ B → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (hbt : btSmallA4 L sz isP2 (L - 1) true [0] = true) : False := by
  have hinv4' : (4 : ZMod L) * (inv4 : ZMod L) = 1 := by rw [mul_comm]; exact h4inv
  let S : Finset ℕ := (Finset.range L).filter (fun i => ((4 * i : ℕ) : ZMod L) ∈ A)
  have hScard : S.card = A.card := by
    refine Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod L)) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a ha b hb h => by
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h' : (4 : ZMod L) * (a : ZMod L) = (4 : ZMod L) * (b : ZMod L) := by simpa [Nat.cast_mul] using h
        have hz : (a : ZMod L) = (b : ZMod L) := by
          calc (a : ZMod L) = ((inv4 : ZMod L) * 4) * (a : ZMod L) := by rw [h4inv, one_mul]
            _ = (inv4 : ZMod L) * (4 * (a : ZMod L)) := by ring
            _ = (inv4 : ZMod L) * (4 * (b : ZMod L)) := by rw [h']
            _ = ((inv4 : ZMod L) * 4) * (b : ZMod L) := by ring
            _ = (b : ZMod L) := by rw [h4inv, one_mul]
        have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv)
      (fun z hz => by
        let i := ((inv4 : ZMod L) * z).val
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ?_⟩
        · have hzi : ((4 * i : ℕ) : ZMod L) = z := by
            rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod L) * ((inv4 : ZMod L) * z) = (4 * (inv4 : ZMod L)) * z by ring, hinv4', one_mul]
          rwa [hzi]
        · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod L) * ((inv4 : ZMod L) * z) = (4 * (inv4 : ZMod L)) * z by ring, hinv4', one_mul])
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using h0A⟩
  have hSnc : ∀ i ∈ S, i + 1 ∉ S := by
    intro i hi h1
    have ha1 := (Finset.mem_filter.mp hi).2; have ha2 := (Finset.mem_filter.mp h1).2
    have heq : ((4 * (i + 1) : ℕ) : ZMod L) = ((4 * i : ℕ) : ZMod L) + 4 := by push_cast; ring
    rw [heq] at ha2; exact hno4A _ ha1 ha2
  have hlast_out : L - 1 ∉ S := by
    intro hl
    have hal := (Finset.mem_filter.mp hl).2
    have heq : ((4 * (L - 1) : ℕ) : ZMod L) + 4 = (0 : ZMod L) := by
      rw [show (4 : ZMod L) = ((4 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
        show 4 * (L - 1) + 4 = 4 * L by omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    exact hno4A _ hal (heq.symm ▸ h0A)
  have hinv_id : ∀ i < L, ((inv4 : ZMod L) * (((4 * i) % L : ℕ) : ZMod L)).val = i := fun i hi => by
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
        show (inv4 : ZMod L) * (4 * (i : ZMod L)) = ((inv4 : ZMod L) * 4) * (i : ZMod L) by ring,
        h4inv, one_mul, ZMod.val_natCast_of_lt hi]
  have hmain : ∀ (rem : ℕ) (last : Bool) (LA : List ℕ), rem ≤ L - 1 → LA.Nodup →
      (last = true → L - rem ∉ S) →
      (∀ v, v ∈ LA ↔ ∃ i ∈ S, i < L - rem ∧ v = (4 * i) % L) →
      btSmallA4 L sz isP2 rem last LA = true → False := by
    intro rem; induction rem with
    | zero =>
      intro last LA _ hnd _ hmem hbt'
      have hlen : LA.length = S.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((inv4 : ZMod L) * (v : ZMod L)).val) ?_ ?_ ?_
        · intro v hv; obtain ⟨i, hiS, hiL, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv); rwa [hinv_id i hiL]
        · intro a ha b hb heq
          obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          rw [hinv_id ia hia, hinv_id ib hib] at heq; rw [heq]
        · intro i hiS; have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
          exact ⟨(4 * i) % L, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hiL, rfl⟩), hinv_id i hiL⟩
      have hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A := fun x hx => by
        obtain ⟨i, hiS, _, rfl⟩ := (hmem x).mp hx
        exact ⟨Nat.mod_lt _ (by omega), by rw [ZMod.natCast_mod]; exact (Finset.mem_filter.mp hiS).2⟩
      have hLA_cov : ∀ x < L, (x : ZMod L) ∈ A → x ∈ LA := fun x hx hxA => by
        let i := ((inv4 : ZMod L) * (x : ZMod L)).val
        refine (hmem x).mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ZMod.val_lt _, ?_⟩
        · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod L) * ((inv4 : ZMod L) * (x : ZMod L)) = (4 * (inv4 : ZMod L)) * (x : ZMod L) by ring, hinv4', one_mul]
          exact hxA
        · have hz : (((4 * i) % L : ℕ) : ZMod L) = (x : ZMod L) := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod L) * ((inv4 : ZMod L) * (x : ZMod L)) = (4 * (inv4 : ZMod L)) * (x : ZMod L) by ring, hinv4', one_mul]
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hx] at hv; exact hv.symm
      have h3ok := h3StructOkList_of_zmod hL A hno4A hH3 LA hnd hLA
      simp only [btSmallA4, show ¬ (LA.length < sz) by omega, h3ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbt'
      cases isP2 with
      | true =>
        simp only [↓reduceIte] at hbt'
        let av := (List.range L).filter (fun y => !(LA.contains ((y + 6) % L)) && !(LA.contains ((y + L - 6) % L)))
        refine btSmallB_av_sound hL sz A B hno4B hBcard hcrAB hnc LA hLA hLA_cov av
          (List.Nodup.filter _ List.nodup_range)
          (fun y hy => List.mem_range.mp (List.mem_filter.mp hy).1) ?_ hbt'
        intro y hy hyB
        refine List.mem_filter.mpr ⟨List.mem_range.mpr hy, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
        have h6 := hno6 rfl (y : ZMod L) hyB
        constructor
        · intro hm
          have ha := (hLA _ hm).2; rw [ZMod.natCast_mod, Nat.cast_add] at ha; exact h6.1 ha
        · intro hm
          have ha := (hLA _ hm).2
          have hz : (((y + L - 6) % L : ℕ) : ZMod L) = (y : ZMod L) - 6 := by
            rw [ZMod.natCast_mod]
            have h1' : (((y + L - 6 : ℕ) : ZMod L)) + 6 = (y : ZMod L) := by
              rw [show (6 : ZMod L) = ((6 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
                show y + L - 6 + 6 = y + L by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
            linear_combination h1'
          rw [hz] at ha; exact h6.2 ha
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbt'
        exact btSmallB4_sound hL inv4 h4inv sz A B hno4B hBcard hcrAB hcrBA hnc LA hLA hLA_cov hbt'
    | succ rem ih =>
      intro last LA hrem hnd hlast hmem hbt'
      let idx := L - (rem + 1)
      have hlen_lt : LA.length = (S.filter (fun i => i < idx)).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((inv4 : ZMod L) * (v : ZMod L)).val) ?_ ?_ ?_
        · intro v hv; obtain ⟨i, hiS, hiidx, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv)
          rw [hinv_id i (by omega)]; exact Finset.mem_filter.mpr ⟨hiS, hiidx⟩
        · intro a ha b hb heq
          obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          rw [hinv_id ia (by omega), hinv_id ib (by omega)] at heq; rw [heq]
        · intro i hi; have hiS := (Finset.mem_filter.mp hi).1; have hiidx := (Finset.mem_filter.mp hi).2
          exact ⟨(4 * i) % L, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hiidx, rfl⟩), hinv_id i (by omega)⟩
      have hrem_card : (S.filter (fun i => ¬ i < idx)).card ≤ (rem + 1 + (if last then 0 else 1)) / 2 :=
        card_no_consec_le (S.filter (fun i => ¬ i < idx)) idx (rem + 1) last
          (fun i hi => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            have := (Finset.mem_filter.mp hi).2; omega)
          (fun hl hmem => hlast hl (Finset.mem_filter.mp hmem).1)
          (fun i hi h1 => hSnc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp h1).1)
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i < idx)
      have hnot_pr : ¬ (LA.length + (rem + 1 + (if last then 0 else 1)) / 2 < sz) := by omega
      simp only [btSmallA4, hnot_pr, ↓reduceIte, Bool.and_eq_true] at hbt'
      by_cases hidx : idx ∈ S
      · have hlastf : last = false := by cases last; rfl; exact absurd hidx (hlast rfl)
        have hnotL : idx ≠ L - 1 := fun h => hlast_out (h ▸ hidx)
        have hbt2 := hbt'.2
        change (if last || idx == L - 1 then true else btSmallA4 L sz isP2 rem true (((4 * idx) % L) :: LA)) = true at hbt2
        simp only [hlastf, Bool.false_or, beq_iff_eq, hnotL, ↓reduceIte] at hbt2
        have hnot_in : (4 * idx) % L ∉ LA := by
          intro hm; obtain ⟨i, _, hilt, heq⟩ := (hmem _).mp hm
          have h1 := hinv_id i (by omega); have h2 := hinv_id idx (by omega); rw [← heq] at h1; omega
        exact ih true (((4 * idx) % L) :: LA) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
          (fun _ => by rw [show L - rem = idx + 1 by omega]; exact hSnc idx hidx)
          (fun v => by
            simp only [List.mem_cons, hmem]
            constructor
            · rintro (rfl | ⟨i, hiS, hilt, rfl⟩); exact ⟨idx, hidx, by omega, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              by_cases hie : i = idx; exact Or.inl (by rw [hie]); exact Or.inr ⟨i, hiS, by omega, rfl⟩) hbt2
      · exact ih false LA (by omega) hnd (fun h => Bool.noConfusion h)
          (fun v => by
            rw [hmem]; constructor
            · rintro ⟨i, hiS, hilt, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              refine ⟨i, hiS, ?_, rfl⟩
              by_contra hge; have : idx = i := (by omega); exact hidx (this ▸ hiS)) hbt'.1
  exact hmain (L - 1) true [0] (le_refl _) (by simp)
    (fun _ => by rw [show L - (L - 1) = 1 by omega]; exact hSnc 0 h0S)
    (fun v => by
      simp only [List.mem_singleton, show L - (L - 1) = 1 by omega]
      constructor
      · rintro rfl; exact ⟨0, h0S, by omega, by simp⟩
      · rintro ⟨i, _, hi1, rfl⟩; have : i = 0 := (by omega); subst this; simp) hbt

private lemma small_pair_dispatch {L : ℕ} [NeZero L] (hL : 13 ≤ L) (inv4 : ℕ)
    (h4inv : (inv4 : ZMod L) * 4 = 1) (sz : ℕ) (hsz : 1 ≤ sz) (isP2 : Bool)
    (hbt : btSmallA4 L sz isP2 (L - 1) true [0] = true)
    (Az Bz : Finset (ZMod L))
    (hno4A : ∀ x ∈ Az, x + 4 ∉ Az) (hno4B : ∀ y ∈ Bz, y + 4 ∉ Bz)
    (hno6AB : isP2 = true → ∀ y ∈ Bz, y + 6 ∉ Az ∧ y - 6 ∉ Az)
    (hno6BA : isP2 = true → ∀ x ∈ Az, x + 6 ∉ Bz ∧ x - 6 ∉ Bz)
    (hcrAB : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bz, y1 + (k1 : ZMod L) ∈ Az → ∀ y2 ∈ Bz, y2 + (k2 : ZMod L) ∈ Az →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hcrBA : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Az, y1 + (k1 : ZMod L) ∈ Bz → ∀ y2 ∈ Az, y2 + (k2 : ZMod L) ∈ Bz →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hnc : ∀ x ∈ Az, x + 3 ∈ Az → ∀ y ∈ Bz, y + 3 ∈ Bz → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3)) :
    min Az.card Bz.card ≤ sz - 1 := by
  by_contra hgt; push Not at hgt
  have hA : sz ≤ Az.card := by omega
  have hB : sz ≤ Bz.card := by omega
  have hrun : ∀ (Au Bv : Finset (ZMod L)),
      (∀ x ∈ Au, x + 4 ∉ Au) → (∀ y ∈ Bv, y + 4 ∉ Bv) →
      sz ≤ Au.card → sz ≤ Bv.card →
      (Au.filter (fun x => x + 3 ∈ Au) = ∅ ∨
        ∃ x0 ∈ Au.filter (fun x => x + 3 ∈ Au),
          ∀ x ∈ Au.filter (fun x => x + 3 ∈ Au), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3) →
      (isP2 = true → ∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Au, y1 + (k1 : ZMod L) ∈ Bv → ∀ y2 ∈ Au, y2 + (k2 : ZMod L) ∈ Bv →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) →
      (∀ x ∈ Au, x + 3 ∈ Au → ∀ y ∈ Bv, y + 3 ∈ Bv → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3)) →
      False := by
    intro Au Bv h4A h4B hAc hBc hH3 hn6 hc1 hc2 hnc'
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < Au.card)
    let As := Au.image (fun x => x - a0)
    let Bs := Bv.image (fun y => y - a0)
    have h0As : (0 : ZMod L) ∈ As := Finset.mem_image.mpr ⟨a0, ha0, sub_self a0⟩
    have hAsc : As.card = Au.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hBsc : Bs.card = Bv.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hAs4 : ∀ x ∈ As, x + 4 ∉ As := fun x hx h4 => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
      exact h4A a ha (by convert hb using 1; linear_combination -hbe)
    have hBs4 : ∀ y ∈ Bs, y + 4 ∉ Bs := fun y hy h4 => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
      exact h4B a ha (by convert hb using 1; linear_combination -hbe)
    have hH3s : As.filter (fun x => x + 3 ∈ As) = ∅ ∨
        ∃ x0 ∈ As.filter (fun x => x + 3 ∈ As),
          ∀ x ∈ As.filter (fun x => x + 3 ∈ As), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3 := by
      rcases hH3 with hemp | ⟨x0, hx0, hx0a⟩
      · left; rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        have hx1 := (Finset.mem_filter.mp hx).1; have hx2 := (Finset.mem_filter.mp hx).2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hx2
        have hmem : a ∈ Au.filter (fun z => z + 3 ∈ Au) :=
          Finset.mem_filter.mpr ⟨ha, by convert hb using 1; linear_combination -hbe⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      · right; refine ⟨x0 - a0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x0, (Finset.mem_filter.mp hx0).1, rfl⟩,
          Finset.mem_image.mpr ⟨x0 + 3, (Finset.mem_filter.mp hx0).2, by ring⟩⟩, ?_⟩
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
        have hmem : a ∈ Au.filter (fun z => z + 3 ∈ Au) :=
          Finset.mem_filter.mpr ⟨ha, by convert hb using 1; linear_combination -hbe⟩
        rcases hx0a a hmem with rfl | rfl | rfl
        · left; rfl
        · right; left; ring
        · right; right; ring
    have hn6s : isP2 = true → ∀ y ∈ Bs, y + 6 ∉ As ∧ y - 6 ∉ As := fun hp y hy => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have h6 := hn6 hp b hb
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
        exact h6.1 (by convert ha using 1; linear_combination -hae)
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
        exact h6.2 (by convert ha using 1; linear_combination -hae)
    have hcrS1 : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bs, y1 + (k1 : ZMod L) ∈ As → ∀ y2 ∈ Bs, y2 + (k2 : ZMod L) ∈ As →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
      intro k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A hw
      obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy1; obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.mp hy2
      obtain ⟨a1, ha1, h1e⟩ := Finset.mem_image.mp hy1A; obtain ⟨a2, ha2, h2e⟩ := Finset.mem_image.mp hy2A
      rw [show b2 - a0 - (b1 - a0) = b2 - b1 by ring] at hw
      exact hc1 k1 k2 hk1 hk2 hks b1 hb1 (by convert ha1 using 1; linear_combination -h1e)
        b2 hb2 (by convert ha2 using 1; linear_combination -h2e) hw
    have hcrS2 : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ As, y1 + (k1 : ZMod L) ∈ Bs → ∀ y2 ∈ As, y2 + (k2 : ZMod L) ∈ Bs →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
      intro k1 k2 hk1 hk2 hks y1 hy1 hy1B y2 hy2 hy2B hw
      obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hy1; obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hy2
      obtain ⟨b1, hb1, h1e⟩ := Finset.mem_image.mp hy1B; obtain ⟨b2, hb2, h2e⟩ := Finset.mem_image.mp hy2B
      rw [show a2 - a0 - (a1 - a0) = a2 - a1 by ring] at hw
      exact hc2 k1 k2 hk1 hk2 hks a1 ha1 (by convert hb1 using 1; linear_combination -h1e)
        a2 ha2 (by convert hb2 using 1; linear_combination -h2e) hw
    have hncs : ∀ x ∈ As, x + 3 ∈ As → ∀ y ∈ Bs, y + 3 ∈ Bs → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3) := by
      intro x hx hx3 y hy hy3 hw
      obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨a2, ha2, ha2e⟩ := Finset.mem_image.mp hx3
      obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b2, hb2, hb2e⟩ := Finset.mem_image.mp hy3
      rw [show b1 - a0 - (a1 - a0) = b1 - a1 by ring] at hw
      exact hnc' a1 ha1 (by convert ha2 using 1; linear_combination -ha2e)
        b1 hb1 (by convert hb2 using 1; linear_combination -hb2e) hw
    exact btSmallA4_sound hL inv4 h4inv sz isP2 As Bs h0As hAs4 hBs4 (by omega) (by omega)
      hH3s hn6s hcrS1 hcrS2 hncs hbt
  have hnc_sym : ∀ x ∈ Bz, x + 3 ∈ Bz → ∀ y ∈ Az, y + 3 ∈ Az → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3) := by
    intro x hx hx3 y hy hy3 ⟨hlo, hhi⟩
    have hlt := ZMod.val_lt (y - x); have hlt2 := ZMod.val_lt (x - y)
    have hxy : (x - y).val = L - (y - x).val := by
      have hv : ((x - y).val + (y - x).val) % L = 0 := by rw [← ZMod.val_add, show (x - y) + (y - x) = 0 by ring, ZMod.val_zero]
      by_cases hltL : (x - y).val + (y - x).val < L
      · rw [Nat.mod_eq_of_lt hltL] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    exact hnc y hy hy3 x hx hx3 (by omega)
  by_cases hBemp : Bz.filter (fun y => y + 3 ∈ Bz) = ∅
  · exact hrun Bz Az hno4B hno4A hB hA (Or.inl hBemp) hno6BA hcrBA hcrAB hnc_sym
  · exact hrun Az Bz hno4A hno4B hA hB
      (h3_struct_of_nonempty_other hL Az Bz hno4A hnc (Finset.nonempty_iff_ne_empty.mpr hBemp))
      hno6AB hcrAB hcrBA hnc

/-- **Sharp `L = 13` C1 Bound:** `min(d(u, O), d(v, O)) ≤ 4`. -/

theorem thm_p2_L17 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V}
    (f : Fin 17 ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph 15 ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin 17)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin 17)).filter (fun x => G.Adj v (f x))
    min A.card B.card ≤ 5 := by
  intro Afin Bfin
  rcases pair_zmod_setup (by omega) f hmem hadj hno u v huU hvU huv hu_out hv_out with
    ⟨hAeq, hBeq, hno4A, hno4B, hcrAB, hcrBA, hnc33⟩
  let toFin : ZMod 17 → Fin 17 := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod 17) (k : ℕ), toFin (z + (k : ZMod 17)) =
      ⟨(z.val + k) % 17, Nat.mod_lt _ (by omega)⟩ := fun z k => by
    apply Fin.ext; dsimp only [toFin]; rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hno6_dir : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → u0 ≠ w → w ≠ v0 →
      (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) → G.Adj u0 w → G.Adj w v0 →
      let Au := (Finset.univ : Finset (ZMod 17)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod 17)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au := by
    intro u0 v0 hu0 hv0 huv0 hu0w hwv0 hu0o hv0o h1w h2w Au Bv y hy
    have hv_y := (Finset.mem_filter.mp hy).2
    refine ⟨fun h6 => ?_, fun hm6 => ?_⟩
    · have hu_y6 := (Finset.mem_filter.mp h6).2
      have hadd6 : toFin (y + 6) = ⟨((toFin y).val + 6) % 17, Nat.mod_lt _ (by omega)⟩ := by simpa using htoFin_add y 6
      rw [hadd6] at hu_y6
      exact hno (p2_detour_cycle (by omega) f hmem hadj v0 w u0 hv0 hwU hu0 huv0.symm hwv0.symm hu0w.symm
        hv0o hw_out hu0o h2w.symm h1w.symm (toFin y) 6 (by omega) (by omega) hv_y hu_y6)
    · have hu_ym6 := (Finset.mem_filter.mp hm6).2
      have hadd6 : toFin y = ⟨((toFin (y - 6)).val + 6) % 17, Nat.mod_lt _ (by omega)⟩ := by
        have := htoFin_add (y - 6) 6; simp only [Nat.cast_ofNat, sub_add_cancel] at this; exact this
      rw [hadd6] at hv_y
      exact hno (p2_detour_cycle (by omega) f hmem hadj u0 w v0 hu0 hwU hv0 huv0 hu0w hwv0
        hu0o hw_out hv0o h1w h2w (toFin (y - 6)) 6 (by omega) (by omega) hu_ym6 hv_y)
  rw [hAeq, hBeq]
  exact small_pair_dispatch (by omega) 13 (by decide) 6 (by omega) true bt17_check _ _
    hno4A hno4B
    (fun _ => hno6_dir u v huU hvU huv huw hwv hu_out hv_out hadj_uw hadj_wv)
    (fun _ => hno6_dir v u hvU huU huv.symm hwv.symm huw.symm hv_out hu_out hadj_wv.symm hadj_uw.symm)
    hcrAB hcrBA hnc33


end OddCycleLibC1



/-!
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

/-- Tight Theorem C1 (`+14`) sum bound: `8 * ∑ u ∈ W, d(u) ≤ W.card * (3 * L + 14) + L`. -/
lemma cross_sum_of_c1_pair_14 {V : Type*} [DecidableEq V] (W : Finset V) (d : V → ℕ) (L : ℕ)
    (hcap : ∀ u ∈ W, 2 * d u ≤ L - 1)
    (hpair : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → 8 * min (d u) (d v) ≤ 3 * L + 14) :
    8 * (∑ u ∈ W, d u) ≤ W.card * (3 * L + 14) + L := by
  by_cases hall : ∀ u ∈ W, 8 * d u ≤ 3 * L + 14
  · have h1 : 8 * (∑ u ∈ W, d u) = ∑ u ∈ W, (8 * d u) := Finset.mul_sum _ _ _
    have h2 : ∑ u ∈ W, (8 * d u) ≤ ∑ _u ∈ W, (3 * L + 14) := Finset.sum_le_sum hall
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  · push Not at hall
    obtain ⟨u0, hu0, hbig⟩ := hall
    have hrest : ∀ v ∈ W.erase u0, 8 * d v ≤ 3 * L + 14 := by
      intro v hv
      have hne : u0 ≠ v := (Finset.mem_erase.mp hv).1.symm
      have hvW : v ∈ W := Finset.mem_of_mem_erase hv
      have hp := hpair u0 hu0 v hvW hne
      have : min (d u0) (d v) = d v := min_eq_right (by omega)
      rw [this] at hp; exact hp
    have hsplit : ∑ u ∈ W, d u = d u0 + ∑ v ∈ W.erase u0, d v :=
      (Finset.add_sum_erase W d hu0).symm
    have hsum_rest : 8 * (∑ v ∈ W.erase u0, d v) ≤ (W.erase u0).card * (3 * L + 14) := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ W.erase u0, (8 * d v)
          ≤ ∑ _v ∈ W.erase u0, (3 * L + 14) := Finset.sum_le_sum hrest
        _ = (W.erase u0).card * (3 * L + 14) := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_e : (W.erase u0).card + 1 = W.card := by
      rw [Finset.card_erase_of_mem hu0]; have := Finset.card_pos.mpr ⟨u0, hu0⟩; omega
    have hu0_cap := hcap u0 hu0
    rw [hsplit]
    have hmul : (W.erase u0).card * (3 * L + 14) + (3 * L + 14) = W.card * (3 * L + 14) := by
      rw [← hcard_e]; ring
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

/-- **`P_2` `H_big` Edge Split:** If `H ⊆ S` has no `P_2` inside `S` (no two distinct vertices of `H`
share a common neighbor in `S`), then every `w ∈ S` has at most `1` neighbor in `H`, hence
`2 * e(G[S]) ≤ 2 * e(G[S \ H]) + 2 * (S \ H).card + H.card`. -/
lemma p2_Hbig_edge_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S H : Finset V) (hsub : H ⊆ S)
    (hnoP2 : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ∀ w ∈ S, ¬ (G.Adj u w ∧ G.Adj w v)) :
    2 * (G.induce (S : Set V)).edgeFinset.card ≤
      2 * (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card +
        2 * (S \ H).card + H.card := by
  have hdisj : Disjoint (S \ H) H := Finset.sdiff_disjoint
  have hunion : (S \ H) ∪ H = S := Finset.sdiff_union_of_subset hsub
  have hsplit : (G.induce (S : Set V)).edgeFinset.card =
      (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card +
      (G.induce (H : Set V)).edgeFinset.card + crossEdges G (S \ H) H := by
    let A := S \ H
    have hdisjA : Disjoint A H := hdisj
    have hunionA : A ∪ H = S := hunion
    have hsum := sum_induce_degrees_eq_twice_edges G S
    have hdeg_split : ∀ x ∈ S, (S.filter (G.Adj x)).card =
        (A.filter (G.Adj x)).card + (H.filter (G.Adj x)).card := by
      intro x _
      conv_lhs => rw [← hunionA]
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisjA))]
    rw [Finset.sum_congr rfl hdeg_split] at hsum
    conv_lhs at hsum => rw [← hunionA]
    rw [Finset.sum_union hdisjA, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_induce_degrees_eq_twice_edges G A,
        sum_induce_degrees_eq_twice_edges G H] at hsum
    have hcr1 : ∑ x ∈ A, (H.filter (G.Adj x)).card = crossEdges G A H := rfl
    have hcr2 : ∑ x ∈ H, (A.filter (G.Adj x)).card = crossEdges G H A := rfl
    rw [hcr1, hcr2, crossEdges_symm G H A] at hsum
    dsimp only [A] at hsum
    omega
  have hdeg1 : ∀ w ∈ S, (H.filter (fun u => G.Adj w u)).card ≤ 1 := by
    intro w hw
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    by_contra hne
    have huH := (Finset.mem_filter.mp hu).1
    have hwu := (Finset.mem_filter.mp hu).2
    have hvH := (Finset.mem_filter.mp hv).1
    have hwv := (Finset.mem_filter.mp hv).2
    exact hnoP2 u huH v hvH hne w hw ⟨hwu.symm, hwv⟩
  have hcr : crossEdges G (S \ H) H ≤ (S \ H).card := by
    unfold crossEdges
    calc ∑ w ∈ S \ H, (H.filter (fun u => G.Adj w u)).card
        ≤ ∑ _w ∈ S \ H, 1 := Finset.sum_le_sum (fun w hw => hdeg1 w (Finset.sdiff_subset hw))
      _ = (S \ H).card := by simp
  have hH_edges : 2 * (G.induce (H : Set V)).edgeFinset.card ≤ H.card := by
    rw [← sum_induce_degrees_eq_twice_edges G H]
    calc ∑ w ∈ H, (H.filter (fun u => G.Adj w u)).card
        ≤ ∑ _w ∈ H, 1 := Finset.sum_le_sum (fun w hw => hdeg1 w (hsub hw))
      _ = H.card := by simp
  omega

/-- Split a degree sum on `W` into vertices with `d(u) ≤ ap` and `H = W.filter (ap < d ·)`. -/
lemma sum_split_le_thresh {V : Type*} [DecidableEq V] (W : Finset V) (d : V → ℕ) (ap : ℕ) :
    let H := W.filter (fun u => ap < d u)
    ∑ u ∈ W, d u ≤ (W.card - H.card) * ap + ∑ u ∈ H, d u := by
  intro H
  have hpart := (Finset.sum_filter_add_sum_filter_not W (fun u => ap < d u) d).symm
  have hlow : ∑ u ∈ W.filter (fun u => ¬ ap < d u), d u ≤
      (W.filter (fun u => ¬ ap < d u)).card * ap := by
    calc ∑ u ∈ W.filter (fun u => ¬ ap < d u), d u
        ≤ ∑ _u ∈ W.filter (fun u => ¬ ap < d u), ap :=
          Finset.sum_le_sum (fun u hu => by have := (Finset.mem_filter.mp hu).2; omega)
      _ = (W.filter (fun u => ¬ ap < d u)).card * ap := by simp
  have hcard : H.card + (W.filter (fun u => ¬ ap < d u)).card = W.card :=
    Finset.card_filter_add_card_filter_not (s := W) (p := fun u => ap < d u)
  have hsub : (W.filter (fun u => ¬ ap < d u)).card = W.card - H.card := by omega
  rw [hsub] at hlow
  change ∑ u ∈ W, d u = ∑ u ∈ H, d u + ∑ u ∈ W.filter (fun u => ¬ ap < d u), d u at hpart
  omega

/-- If every pair of distinct vertices in `W` satisfies `min(d u, d v) ≤ ap` and every `u ∈ W`
satisfies `d u ≤ cap`, then `∑ u ∈ W, d u ≤ (W.card - 1) * ap + cap` (when `W` is nonempty),
and unconditionally `∑ u ∈ W, d u ≤ W.card * ap + (cap - ap)`. -/
lemma sum_pair_min_le {V : Type*} [DecidableEq V] (W : Finset V) (d : V → ℕ) (ap cap : ℕ)
    (hcap : ∀ u ∈ W, d u ≤ cap)
    (hpair : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → min (d u) (d v) ≤ ap) :
    (W.Nonempty → ∑ u ∈ W, d u ≤ (W.card - 1) * ap + cap) ∧
    ∑ u ∈ W, d u ≤ W.card * ap + (cap - ap) := by
  have hmain : W.Nonempty → ∑ u ∈ W, d u ≤ (W.card - 1) * ap + cap := by
    intro hne
    by_cases hall : ∀ u ∈ W, d u ≤ ap
    · have h1 : ∑ u ∈ W, d u ≤ W.card * ap := by
        calc ∑ u ∈ W, d u ≤ ∑ _u ∈ W, ap := Finset.sum_le_sum hall
          _ = W.card * ap := by simp
      obtain ⟨u0, hu0⟩ := hne
      have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨u0, hu0⟩
      have hcap0 := hcap u0 hu0
      by_cases hle : ap ≤ cap
      · have : W.card * ap = (W.card - 1) * ap + ap := by
          cases hW : W.card with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        omega
      · have hle2 : ∑ u ∈ W, d u ≤ ∑ _u ∈ W, cap := Finset.sum_le_sum hcap
        simp at hle2
        have : (W.card - 1) * cap ≤ (W.card - 1) * ap := Nat.mul_le_mul_left _ (by omega)
        have hWcap : W.card * cap = (W.card - 1) * cap + cap := by
          cases hW : W.card with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        omega
    · push Not at hall
      obtain ⟨u0, hu0, hbig⟩ := hall
      have hrest : ∀ v ∈ W.erase u0, d v ≤ ap := by
        intro v hv
        have hp := hpair u0 hu0 v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1.symm
        have : min (d u0) (d v) = d v := min_eq_right (by omega)
        rwa [this] at hp
      have hsplit : ∑ u ∈ W, d u = d u0 + ∑ v ∈ W.erase u0, d v :=
        (Finset.add_sum_erase W d hu0).symm
      have hsum_rest : ∑ v ∈ W.erase u0, d v ≤ (W.erase u0).card * ap := by
        calc ∑ v ∈ W.erase u0, d v ≤ ∑ _v ∈ W.erase u0, ap := Finset.sum_le_sum hrest
          _ = (W.erase u0).card * ap := by simp
      rw [Finset.card_erase_of_mem hu0] at hsum_rest
      have := hcap u0 hu0
      omega
  refine ⟨hmain, ?_⟩
  by_cases hne : W.Nonempty
  · have h1 := hmain hne
    have hpos : 1 ≤ W.card := Finset.card_pos.mpr hne
    have hmul : W.card * ap = (W.card - 1) * ap + ap := by
      cases hW : W.card with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    by_cases hle : ap ≤ cap
    · omega
    · have : ∑ u ∈ W, d u ≤ W.card * cap := by
        calc ∑ u ∈ W, d u ≤ ∑ _u ∈ W, cap := Finset.sum_le_sum hcap
          _ = W.card * cap := by simp
      have : W.card * cap ≤ W.card * ap := Nat.mul_le_mul_left _ (by omega)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

end OddEdgeSplit

namespace OddP2SplitV2

open SimpleGraph Finset

private lemma p2_split_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Set V} (S W : Finset V) (hWS : W ⊆ S) (hSU : ∀ v ∈ S, v ∈ U)
    {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L) (c : ℕ)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hdisj : ∀ v ∈ S, ∀ j : Fin L, f j ≠ v)
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hsingle : ∀ v ∈ W, 2 * ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj v (f j))).card ≤ L - 1)
    (hp2_bound : ∀ u w v : V, u ∈ W → w ∈ S → v ∈ W →
      u ≠ v → u ≠ w → w ≠ v → G.Adj u w → G.Adj w v →
      3 * min ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj u (f j))).card
              ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj v (f j))).card ≤ L + c) :
    ∃ H : Finset V, H ⊆ W ∧
      (∀ x ∈ S, (H.filter (G.Adj x)).card ≤ 1) ∧
      2 * (G.induce (S : Set V)).edgeFinset.card ≤
        2 * (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card + 2 * (S.card - H.card) + H.card ∧
      24 * OddEdgeSplit.crossEdges G W (Finset.univ.image f) + 8 * H.card * c ≤
        8 * W.card * (L + c) + H.card * (L + 42) + 3 * L := by
  let d : V → ℕ := fun v => ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj v (f j))).card
  let H : Finset V := W.filter (fun v => L + c < 3 * d v)
  have hHW : H ⊆ W := Finset.filter_subset _ _
  have hHS : H ⊆ S := Finset.Subset.trans hHW hWS
  have hdegH : ∀ x ∈ S, (H.filter (G.Adj x)).card ≤ 1 := by
    intro x hxS
    by_contra hgt
    push Not at hgt
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp hgt
    have hu1H : u1 ∈ H := (Finset.mem_filter.mp hu1).1
    have hu2H : u2 ∈ H := (Finset.mem_filter.mp hu2).1
    have hxu1 : G.Adj x u1 := (Finset.mem_filter.mp hu1).2
    have hxu2 : G.Adj x u2 := (Finset.mem_filter.mp hu2).2
    have hd1 : L + c < 3 * d u1 := (Finset.mem_filter.mp hu1H).2
    have hd2 : L + c < 3 * d u2 := (Finset.mem_filter.mp hu2H).2
    have hp2 : 3 * min (d u1) (d u2) ≤ L + c :=
      hp2_bound u1 x u2 (hHW hu1H) hxS (hHW hu2H) hne
        (G.ne_of_adj hxu1).symm (G.ne_of_adj hxu2) hxu1.symm hxu2
    have hle : min (d u1) (d u2) = d u1 ∨ min (d u1) (d u2) = d u2 := min_choice (d u1) (d u2)
    omega
  let S' : Finset V := S \ H
  have hdisj_SH : Disjoint S' H := Finset.sdiff_disjoint
  have hunion_SH : S' ∪ H = S := Finset.sdiff_union_of_subset hHS
  have hcard_S' : S'.card = S.card - H.card := Finset.card_sdiff_of_subset hHS
  have hdeg_split : ∀ v : V, (S.filter (G.Adj v)).card =
      (S'.filter (G.Adj v)).card + (H.filter (G.Adj v)).card := by
    intro v
    rw [← hunion_SH, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_SH))]
  have hedge : 2 * (G.induce (S : Set V)).edgeFinset.card ≤
      2 * (G.induce (S' : Set V)).edgeFinset.card + 2 * (S.card - H.card) + H.card := by
    have hsumS : ∑ v ∈ S', (S.filter (G.Adj v)).card + ∑ v ∈ H, (S.filter (G.Adj v)).card =
        2 * (G.induce (S : Set V)).edgeFinset.card := by
      rw [← Finset.sum_union hdisj_SH, hunion_SH, OddEdgeSplit.sum_induce_degrees_eq_twice_edges G S]
    have hsumS' : ∑ v ∈ S', (S.filter (G.Adj v)).card =
        2 * (G.induce (S' : Set V)).edgeFinset.card + OddEdgeSplit.crossEdges G S' H := by
      rw [Finset.sum_congr rfl (fun v _ => hdeg_split v), Finset.sum_add_distrib,
          OddEdgeSplit.sum_induce_degrees_eq_twice_edges G S']
      rfl
    have hsumH : ∑ v ∈ H, (S.filter (G.Adj v)).card =
        OddEdgeSplit.crossEdges G H S' + ∑ v ∈ H, (H.filter (G.Adj v)).card := by
      rw [Finset.sum_congr rfl (fun v _ => hdeg_split v), Finset.sum_add_distrib]
      rfl
    have hcr_le : OddEdgeSplit.crossEdges G S' H ≤ S'.card := by
      calc OddEdgeSplit.crossEdges G S' H = ∑ v ∈ S', (H.filter (G.Adj v)).card := rfl
        _ ≤ ∑ _v ∈ S', 1 := Finset.sum_le_sum (fun v hv => hdegH v (Finset.sdiff_subset hv))
        _ = S'.card := by simp
    have hHH_le : ∑ v ∈ H, (H.filter (G.Adj v)).card ≤ H.card := by
      calc ∑ v ∈ H, (H.filter (G.Adj v)).card
          ≤ ∑ _v ∈ H, 1 := Finset.sum_le_sum (fun v hv => hdegH v (hHS hv))
        _ = H.card := by simp
    rw [hsumS', hsumH, OddEdgeSplit.crossEdges_symm G H S'] at hsumS
    omega
  let W0 : Finset V := W \ H
  have hdisj_WH : Disjoint W0 H := Finset.sdiff_disjoint
  have hunion_WH : W0 ∪ H = W := Finset.sdiff_union_of_subset hHW
  have hcard_WH : W0.card + H.card = W.card := by
    rw [← Finset.card_union_of_disjoint hdisj_WH, hunion_WH]
  have hcr_eq : OddEdgeSplit.crossEdges G W (Finset.univ.image f) =
      (∑ v ∈ W0, d v) + (∑ v ∈ H, d v) := by
    rw [OddEdgeSplit.crossEdges_image_eq_sum G W f, ← hunion_WH, Finset.sum_union hdisj_WH]
  have hW0_sum : 3 * ∑ v ∈ W0, d v ≤ W0.card * (L + c) := by
    rw [Finset.mul_sum]
    calc ∑ v ∈ W0, 3 * d v
        ≤ ∑ _v ∈ W0, (L + c) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hvW : v ∈ W := (Finset.mem_sdiff.mp hv).1
          have hvH : v ∉ H := (Finset.mem_sdiff.mp hv).2
          have hnot : ¬ (L + c < 3 * d v) := fun hlt => hvH (Finset.mem_filter.mpr ⟨hvW, hlt⟩)
          omega
      _ = W0.card * (L + c) := by simp
  have hH_sum : 8 * ∑ v ∈ H, d v ≤ H.card * (3 * L + 14) + L := by
    refine OddEdgeSplit.cross_sum_of_c1_pair_14 H d L ?_ ?_
    · intro u hu; exact hsingle u (hHW hu)
    · intro u hu v hv huv
      exact OddCycleLibC1.thm_c1_pair_bound_14 hL_ge f hmem hadj hno
        u v (hSU u (hHS hu)) (hSU v (hHS hv)) huv (hdisj u (hHS hu)) (hdisj v (hHS hv))
  have hcross : 24 * OddEdgeSplit.crossEdges G W (Finset.univ.image f) + 8 * H.card * c ≤
      8 * W.card * (L + c) + H.card * (L + 42) + 3 * L := by
    rw [hcr_eq]
    have hmul : 24 * ((∑ v ∈ W0, d v) + ∑ v ∈ H, d v) ≤
        8 * (W0.card * (L + c)) + 3 * (H.card * (3 * L + 14) + L) := by
      have h1 := Nat.mul_le_mul_left 8 hW0_sum
      have h2 := Nat.mul_le_mul_left 3 hH_sum
      linarith
    have hrew : 8 * (W0.card * (L + c)) + 3 * (H.card * (3 * L + 14) + L) + 8 * H.card * c =
        8 * (W0.card + H.card) * (L + c) + H.card * (L + 42) + 3 * L := by ring
    rw [← hcard_WH]; linarith
  exact ⟨H, hHW, hdegH, hedge, hcross⟩

/-- Linearized P_2 (+4) split for `d >= 2` (`L >= 13`):
    `24 * cr <= 8 * W * (L + 4) + H * (L + 10) + 3 * L`. -/
theorem p2_edge_cross_split_4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Set V} (S W : Finset V) (hWS : W ⊆ S) (hSU : ∀ v ∈ S, v ∈ U)
    {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hdisj : ∀ v ∈ S, ∀ j : Fin L, f j ≠ v)
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hsingle : ∀ v ∈ W, 2 * ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj v (f j))).card ≤ L - 1) :
    ∃ H : Finset V, H ⊆ W ∧
      (∀ x ∈ S, (H.filter (G.Adj x)).card ≤ 1) ∧
      2 * (G.induce (S : Set V)).edgeFinset.card ≤
        2 * (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card + 2 * (S.card - H.card) + H.card ∧
      24 * OddEdgeSplit.crossEdges G W (Finset.univ.image f) ≤
        8 * W.card * (L + 4) + H.card * (L + 10) + 3 * L := by
  obtain ⟨H, hHW, hdegH, hedge, hcr⟩ := p2_split_core G S W hWS hSU hL_ge 4 f hmem hadj hdisj hno hsingle
    (fun u w v huW hwS hvW huv huw hwv huwA hwvA =>
      OddCycleLibC1.thm_p2_pair_bound_4 hL_ge f hmem hadj hno
        u w v (hSU u (hWS huW)) (hSU w hwS) (hSU v (hWS hvW))
        huv huw hwv (hdisj u (hWS huW)) (hdisj w hwS) (hdisj v (hWS hvW)) huwA hwvA)
  refine ⟨H, hHW, hdegH, hedge, ?_⟩
  linarith

/-- Linearized P_2 (+0, exact!) split for `d >= 4` (`L >= 13`, `Odd L`):
    `24 * cr <= 8 * W * L + H * (L + 42) + 3 * L`. -/
theorem p2_edge_cross_split_d4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Set V} (S W : Finset V) (hWS : W ⊆ S) (hSU : ∀ v ∈ S, v ∈ U)
    {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L) (hL_odd : Odd L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hdisj : ∀ v ∈ S, ∀ j : Fin L, f j ≠ v)
    (hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hno4 : ¬ (cycleGraph (L - 4) ⊑ G.induce U))
    (hsingle : ∀ v ∈ W, 2 * ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj v (f j))).card ≤ L - 1) :
    ∃ H : Finset V, H ⊆ W ∧
      (∀ x ∈ S, (H.filter (G.Adj x)).card ≤ 1) ∧
      2 * (G.induce (S : Set V)).edgeFinset.card ≤
        2 * (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card + 2 * (S.card - H.card) + H.card ∧
      24 * OddEdgeSplit.crossEdges G W (Finset.univ.image f) ≤
        8 * W.card * L + H.card * (L + 42) + 3 * L := by
  obtain ⟨H, hHW, hdegH, hedge, hcr⟩ := p2_split_core G S W hWS hSU hL_ge 0 f hmem hadj hdisj hno2 hsingle
    (fun u w v huW hwS hvW huv huw hwv huwA hwvA => by
      have hsum := OddCycleLibC1.thm_p2_d4_bound (by omega : 11 ≤ L) hL_odd f hmem hadj hno2 hno4
        u w v (hSU u (hWS huW)) (hSU w hwS) (hSU v (hWS hvW))
        huv huw hwv (hdisj u (hWS huW)) (hdisj w hwS) (hdisj v (hWS hvW)) huwA hwvA
      have hmin1 : min ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj u (f j))).card
                       ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj v (f j))).card ≤
          ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj u (f j))).card := min_le_left _ _
      have hmin2 : min ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj u (f j))).card
                       ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj v (f j))).card ≤
          ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj v (f j))).card := min_le_right _ _
      omega)
  refine ⟨H, hHW, hdegH, hedge, ?_⟩
  linarith

end OddP2SplitV2


namespace OddSharpOO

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

private lemma cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V}
    (vs : List V) (hlen : 3 ≤ vs.length) (hnodup : vs.Nodup)
    (hchain : vs.IsChain G.Adj)
    (hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega))) :
    cycleGraph vs.length ⊑ G := by
  have hne : NeZero vs.length := ⟨by omega⟩
  apply cycleGraph_of_fin_adj hlen (fun i : Fin vs.length => vs[i.val])
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  · intro i
    have hi := i.isLt
    by_cases hlt : i.val + 1 < vs.length
    · have hadd : (i + 1).val = i.val + 1 := by
        rw [fin_val_add_one (by omega), if_pos hlt]
      simp only [hadd]
      exact (List.isChain_iff_getElem.mp hchain) i.val hlt
    · have hadd : (i + 1).val = 0 := by
        rw [fin_val_add_one (by omega), if_neg hlt]
      have heq : i.val = vs.length - 1 := by omega
      simp only [hadd, heq]; exact hwrap

private lemma isChain_append {V : Type*} {R : V → V → Prop} :
    ∀ (l1 l2 : List V), l1.IsChain R → l2.IsChain R →
      (∀ (h1 : l1 ≠ []) (h2 : l2 ≠ []), R (l1.getLast h1) (l2.head h2)) →
      (l1 ++ l2).IsChain R := by
  intro l1 l2 h1 h2 hlink
  rw [List.isChain_iff_getElem]; intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l1.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact (List.isChain_iff_getElem.mp h1) i hlt
  · by_cases hi1 : i < l1.length
    · have hne1 : l1 ≠ [] := by intro h; simp [h] at hi1
      have hne2 : l2 ≠ [] := by intro h; simp [h] at hi; omega
      rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
      have hlast : l1[i] = l1.getLast hne1 := by
        rw [List.getLast_eq_getElem hne1]; congr 1; omega
      have hhead : l2[i + 1 - l1.length] = l2.head hne2 := by
        rw [List.head_eq_getElem_zero hne2]; congr 1; omega
      rw [hlast, hhead]; exact hlink hne1 hne2
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep := (List.isChain_iff_getElem.mp h2) (i - l1.length) (by omega)
      convert hstep using 2; omega

private lemma isChain_reverse_symm {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 := hl (l.length - 1 - (i + 1)) (by omega)
  have h2 := h1.symm
  convert h2 using 2; omega

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℕ) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  omega

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α)
    (I : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ P.biUnion I, f x ≤ ∑ p ∈ P, ∑ x ∈ I p, f x := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_nat _ _ _) (Nat.add_le_add_left ih _)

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

/- ### Part 1: Universal 2-Cross-Edge Cycle & 4-Clique Bound (`4 * e(O1, O2) <= L1 * L2`) -/

private def fwdArc {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ) : List V :=
  (List.range len).map (fun s => f ⟨(a + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩)

private lemma fwdArc_len {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ) :
    (fwdArc f a len).length = len := by simp [fwdArc]

private lemma fwdArc_nodup {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V)
    (hf : Function.Injective f) (a len : ℕ) (hlen : len ≤ L) :
    (fwdArc f a len).Nodup := by
  rw [fwdArc, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  have hv : (a + i) % L = (a + j) % L := congrArg Fin.val (hf heq)
  have hme : i ≡ j [MOD L] := Nat.ModEq.add_left_cancel' a hv
  have hmod : i % L = j % L := hme
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod

private lemma fwdArc_chain {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : Fin L → V) (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) (a len : ℕ) :
    (fwdArc f a len).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]; intro i hi
  simp only [fwdArc, List.length_map, List.length_range] at hi
  simp only [fwdArc, List.getElem_map, List.getElem_range]
  have hnext : (⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) + 1 =
      ⟨(a + (i + 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_add_mod, Nat.add_assoc]
  rw [← hnext]; exact hcyc _

private lemma fwdArc_head {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ)
    (hne : fwdArc f a len ≠ []) :
    (fwdArc f a len).head hne = f ⟨a % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  rw [List.head_eq_getElem_zero]; simp [fwdArc]

private lemma fwdArc_last {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ)
    (hne : fwdArc f a len ≠ []) :
    (fwdArc f a len).getLast hne = f ⟨(a + (len - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  rw [List.getLast_eq_getElem]; simp [fwdArc]

/-- Two cross-edges `(a1, b1)` and `(a2, b2)` with `a1 ≠ a2`, `b1 ≠ b2` form a cycle of length
`s1 + s2 + 2` for ANY choice of `s1 ∈ {(a2 - a1).val, (a1 - a2).val}` and
`s2 ∈ {(b2 - b1).val, (b1 - b2).val}`. -/
private lemma two_cross_edge_cycle {V : Type*} {G : SimpleGraph V}
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 3 ≤ L1) (hL2 : 3 ≤ L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    {a1 a2 : Fin L1} {b1 b2 : Fin L2}
    (ha : a1 ≠ a2) (hb : b1 ≠ b2)
    (he1 : G.Adj (f1 a1) (f2 b1)) (he2 : G.Adj (f1 a2) (f2 b2))
    {s1 s2 : ℕ} (hs1 : s1 = (a2 - a1).val ∨ s1 = (a1 - a2).val)
    (hs2 : s2 = (b2 - b1).val ∨ s2 = (b1 - b2).val) :
    cycleGraph (s1 + s2 + 2) ⊑ G := by
  have h1_pos : 0 < (a2 - a1).val ∧ 0 < (a1 - a2).val := by
    constructor
    · by_contra h0; exact ha (sub_eq_zero.mp (Fin.ext (by change (a2 - a1).val = 0; omega))).symm
    · by_contra h0; exact ha (sub_eq_zero.mp (Fin.ext (by change (a1 - a2).val = 0; omega)))
  have h2_pos : 0 < (b2 - b1).val ∧ 0 < (b1 - b2).val := by
    constructor
    · by_contra h0; exact hb (sub_eq_zero.mp (Fin.ext (by change (b2 - b1).val = 0; omega))).symm
    · by_contra h0; exact hb (sub_eq_zero.mp (Fin.ext (by change (b1 - b2).val = 0; omega)))
  have hA1 : ∃ A1 : List V, A1.length = s1 + 1 ∧ A1.Nodup ∧ A1.IsChain G.Adj ∧
      (∀ hne : A1 ≠ [], A1.head hne = f1 a1 ∧ A1.getLast hne = f1 a2) ∧
      (∀ w ∈ A1, ∃ i : Fin L1, w = f1 i) := by
    rcases hs1 with rfl | rfl
    · refine ⟨fwdArc f1 a1.val ((a2 - a1).val + 1), fwdArc_len _ _ _,
        fwdArc_nodup f1 hf1 _ _ (by have := (a2 - a1).isLt; omega),
        fwdArc_chain (by omega) f1 hcyc1 _ _, ?_, ?_⟩
      · intro hne; rw [fwdArc_head _ _ _ hne, fwdArc_last _ _ _ hne]
        refine ⟨congrArg f1 (Fin.ext (Nat.mod_eq_of_lt a1.isLt)), congrArg f1 (Fin.ext ?_)⟩
        have hadd := Fin.val_add a1 (a2 - a1)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [fwdArc, List.mem_map] at hw; obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
    · refine ⟨(fwdArc f1 a2.val ((a1 - a2).val + 1)).reverse, by simp [fwdArc_len],
        List.nodup_reverse.mpr (fwdArc_nodup f1 hf1 _ _ (by have := (a1 - a2).isLt; omega)),
        isChain_reverse_symm (fwdArc_chain (by omega) f1 hcyc1 _ _), ?_, ?_⟩
      · intro hne
        have hne' : fwdArc f1 a2.val ((a1 - a2).val + 1) ≠ [] := by intro h; simp [h] at hne
        rw [List.head_reverse, List.getLast_reverse, fwdArc_last _ _ _ hne', fwdArc_head _ _ _ hne']
        refine ⟨congrArg f1 (Fin.ext ?_), congrArg f1 (Fin.ext (Nat.mod_eq_of_lt a2.isLt))⟩
        have hadd := Fin.val_add a2 (a1 - a2)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [List.mem_reverse, fwdArc, List.mem_map] at hw
        obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
  have hA2 : ∃ A2 : List V, A2.length = s2 + 1 ∧ A2.Nodup ∧ A2.IsChain G.Adj ∧
      (∀ hne : A2 ≠ [], A2.head hne = f2 b2 ∧ A2.getLast hne = f2 b1) ∧
      (∀ w ∈ A2, ∃ j : Fin L2, w = f2 j) := by
    rcases hs2 with rfl | rfl
    · refine ⟨(fwdArc f2 b1.val ((b2 - b1).val + 1)).reverse, by simp [fwdArc_len],
        List.nodup_reverse.mpr (fwdArc_nodup f2 hf2 _ _ (by have := (b2 - b1).isLt; omega)),
        isChain_reverse_symm (fwdArc_chain (by omega) f2 hcyc2 _ _), ?_, ?_⟩
      · intro hne
        have hne' : fwdArc f2 b1.val ((b2 - b1).val + 1) ≠ [] := by intro h; simp [h] at hne
        rw [List.head_reverse, List.getLast_reverse, fwdArc_last _ _ _ hne', fwdArc_head _ _ _ hne']
        refine ⟨congrArg f2 (Fin.ext ?_), congrArg f2 (Fin.ext (Nat.mod_eq_of_lt b1.isLt))⟩
        have hadd := Fin.val_add b1 (b2 - b1)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [List.mem_reverse, fwdArc, List.mem_map] at hw
        obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
    · refine ⟨fwdArc f2 b2.val ((b1 - b2).val + 1), fwdArc_len _ _ _,
        fwdArc_nodup f2 hf2 _ _ (by have := (b1 - b2).isLt; omega),
        fwdArc_chain (by omega) f2 hcyc2 _ _, ?_, ?_⟩
      · intro hne; rw [fwdArc_head _ _ _ hne, fwdArc_last _ _ _ hne]
        refine ⟨congrArg f2 (Fin.ext (Nat.mod_eq_of_lt b2.isLt)), congrArg f2 (Fin.ext ?_)⟩
        have hadd := Fin.val_add b2 (b1 - b2)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [fwdArc, List.mem_map] at hw; obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
  obtain ⟨A1, hA1_len, hA1_nd, hA1_ch, hA1_end, hA1_mem⟩ := hA1
  obtain ⟨A2, hA2_len, hA2_nd, hA2_ch, hA2_end, hA2_mem⟩ := hA2
  have hne1 : A1 ≠ [] := by intro h; simp [h] at hA1_len
  have hne2 : A2 ≠ [] := by intro h; simp [h] at hA2_len
  let vs := A1 ++ A2
  have hlen : vs.length = s1 + s2 + 2 := by simp [vs, hA1_len, hA2_len]; omega
  have hnd : vs.Nodup := by
    rw [List.nodup_append]; refine ⟨hA1_nd, hA2_nd, ?_⟩
    intro x hx y hy heq; subst heq
    obtain ⟨i, rfl⟩ := hA1_mem x hx; obtain ⟨j, h2⟩ := hA2_mem _ hy
    exact hdisj i j h2
  have hch : vs.IsChain G.Adj := by
    apply isChain_append A1 A2 hA1_ch hA2_ch
    intro h1 h2; rw [(hA1_end h1).2, (hA2_end h2).1]; exact he2
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne]
    simp only [vs, List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1]
    rw [(hA2_end hne2).2, (hA1_end hne1).1]; exact he1.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rwa [hlen] at hcyc

/-- Universal 4-clique O-O bound: for all odd `13 <= L1 <= L2 <= 2 * L1 - 7` in a `C_{L1 - 2}`-free
graph `G`, `4 * e(O1, O2) <= L1 * L2`. -/
theorem four_clique_oo_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (hL1_lo : 13 ≤ L1) (hL12 : L1 ≤ L2) (hL2_hi : L2 ≤ 2 * L1 - 7)
    (hodd1 : Odd L1) (hodd2 : Odd L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    4 * (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤
      L1 * L2 := by
  have hDelta_ev : (L2 - L1) % 2 = 0 := by
    rcases hodd1 with ⟨m1, rfl⟩; rcases hodd2 with ⟨m2, rfl⟩; omega
  let e : ℕ := (L2 - L1) / 2 + 2
  have he_lo : 2 ≤ e := by dsimp only [e]; omega
  have he_hi : e + 4 ≤ L1 - 1 := by dsimp only [e]; omega
  let E : Finset (Fin L1 × Fin L2) := Finset.univ.filter (fun p => G.Adj (f1 p.1) (f2 p.2))
  let v0 : Fin L1 × Fin L2 := (0, 0)
  let v1 : Fin L1 × Fin L2 := (⟨2, by omega⟩, ⟨L1 - 6, by omega⟩)
  let v2 : Fin L1 × Fin L2 := (⟨L1 - 4 - e, by omega⟩, ⟨L2 - e, by omega⟩)
  let v3 : Fin L1 × Fin L2 := (⟨L1 - 2 - e, by omega⟩, ⟨L1 - 6 - e, by omega⟩)
  let shift : (Fin L1 × Fin L2) → (Fin L1 × Fin L2) → (Fin L1 × Fin L2) :=
    fun v p => (p.1 + v.1, p.2 + v.2)
  have hshift_inj : ∀ v, Function.Injective (shift v) := by
    intro v p q h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))
  -- Helper: if (da, db) has nonzero coords and one of the 4 arc sums equals L1 - 4, then shift v1, v2 disjoint on E.
  have hconf : ∀ (a1 a2 : Fin L1) (b1 b2 : Fin L2),
      a1 ≠ a2 → b1 ≠ b2 →
      ((a2 - a1).val + (b2 - b1).val = L1 - 4 ∨
       (a2 - a1).val + (b1 - b2).val = L1 - 4 ∨
       (a1 - a2).val + (b2 - b1).val = L1 - 4 ∨
       (a1 - a2).val + (b1 - b2).val = L1 - 4) →
      ¬ (G.Adj (f1 a1) (f2 b1) ∧ G.Adj (f1 a2) (f2 b2)) := by
    intro a1 a2 b1 b2 ha hb hsum ⟨he1, he2⟩
    rcases hsum with h | h | h | h
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inl rfl) (Or.inl rfl)
      rw [show (a2 - a1).val + (b2 - b1).val + 2 = L1 - 2 by omega] at hc; exact hno hc
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inl rfl) (Or.inr rfl)
      rw [show (a2 - a1).val + (b1 - b2).val + 2 = L1 - 2 by omega] at hc; exact hno hc
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inr rfl) (Or.inl rfl)
      rw [show (a1 - a2).val + (b2 - b1).val + 2 = L1 - 2 by omega] at hc; exact hno hc
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inr rfl) (Or.inr rfl)
      rw [show (a1 - a2).val + (b1 - b2).val + 2 = L1 - 2 by omega] at hc; exact hno hc
  have hfin_sub_val : ∀ {L : ℕ} [NeZero L] (x y : Fin L),
      (x - y).val = if y.val ≤ x.val then x.val - y.val else L + x.val - y.val := by
    intro L _ x y
    rw [Fin.val_sub]; have hx := x.isLt; have hy := y.isLt
    split_ifs with h
    · rw [show L - y.val + x.val = L + (x.val - y.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [show L - y.val + x.val = L + x.val - y.val by omega, Nat.mod_eq_of_lt (by omega)]
  have hdisj_pair : ∀ (u w : Fin L1 × Fin L2),
      u.1 ≠ w.1 → u.2 ≠ w.2 →
      ((w.1 - u.1).val + (w.2 - u.2).val = L1 - 4 ∨
       (w.1 - u.1).val + (u.2 - w.2).val = L1 - 4 ∨
       (u.1 - w.1).val + (w.2 - u.2).val = L1 - 4 ∨
       (u.1 - w.1).val + (u.2 - w.2).val = L1 - 4) →
      Disjoint (E.image (shift u)) (E.image (shift w)) := by
    intro u w h1 h2 hsum
    rw [Finset.disjoint_left]
    intro z hzu hzw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hzu
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hzw
    have hpE := (Finset.mem_filter.mp hp).2
    have hqE := (Finset.mem_filter.mp hq).2
    have h1_eq : p.1 - q.1 = w.1 - u.1 := by
      have := congrArg Prod.fst hqp; dsimp only [shift] at this
      calc p.1 - q.1 = (p.1 + u.1) - (q.1 + u.1) := by abel
        _ = (q.1 + w.1) - (q.1 + u.1) := by rw [← this]
        _ = w.1 - u.1 := by abel
    have h2_eq : p.2 - q.2 = w.2 - u.2 := by
      have := congrArg Prod.snd hqp; dsimp only [shift] at this
      calc p.2 - q.2 = (p.2 + u.2) - (q.2 + u.2) := by abel
        _ = (q.2 + w.2) - (q.2 + u.2) := by rw [← this]
        _ = w.2 - u.2 := by abel
    have h1'_eq : q.1 - p.1 = u.1 - w.1 := by rw [← neg_sub p.1 q.1, h1_eq, neg_sub]
    have h2'_eq : q.2 - p.2 = u.2 - w.2 := by rw [← neg_sub p.2 q.2, h2_eq, neg_sub]
    have hne1 : q.1 ≠ p.1 := fun h => h1 (sub_eq_zero.mp (by rw [← h1'_eq, h, sub_self]))
    have hne2 : q.2 ≠ p.2 := fun h => h2 (sub_eq_zero.mp (by rw [← h2'_eq, h, sub_self]))
    rw [← h1_eq, ← h2_eq, ← h1'_eq, ← h2'_eq] at hsum
    exact hconf q.1 p.1 q.2 p.2 hne1 hne2 hsum ⟨hqE, hpE⟩
  -- Check all 6 pairs among {v0, v1, v2, v3}!
  have hd01 : Disjoint (E.image (shift v0)) (E.image (shift v1)) := by
    apply hdisj_pair v0 v1
    · intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    · intro h; have := congrArg Fin.val h; simp [v0, v1] at this; omega
    · left; rw [hfin_sub_val, hfin_sub_val]; simp [v0, v1]; omega
  have hd02 : Disjoint (E.image (shift v0)) (E.image (shift v2)) := by
    apply hdisj_pair v0 v2
    · intro h; have := congrArg Fin.val h; simp [v0, v2, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v0, v2, e] at this; omega
    · right; left; rw [hfin_sub_val, hfin_sub_val]; simp [v0, v2, e]; split_ifs <;> omega
  have hd03 : Disjoint (E.image (shift v0)) (E.image (shift v3)) := by
    apply hdisj_pair v0 v3
    · intro h; have := congrArg Fin.val h; simp [v0, v3, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v0, v3, e] at this; omega
    · right; right; left; rw [hfin_sub_val, hfin_sub_val]; simp [v0, v3, e]; split_ifs <;> omega
  have hd12 : Disjoint (E.image (shift v1)) (E.image (shift v2)) := by
    apply hdisj_pair v1 v2
    · intro h; have := congrArg Fin.val h; simp [v1, v2, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v1, v2, e] at this; omega
    · left; rw [hfin_sub_val, hfin_sub_val]; simp [v1, v2, e]; split_ifs <;> omega
  have hd13 : Disjoint (E.image (shift v1)) (E.image (shift v3)) := by
    apply hdisj_pair v1 v3
    · intro h; have := congrArg Fin.val h; simp [v1, v3, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v1, v3, e] at this; omega
    · right; left; rw [hfin_sub_val, hfin_sub_val]; simp [v1, v3, e]; split_ifs <;> omega
  have hd23 : Disjoint (E.image (shift v2)) (E.image (shift v3)) := by
    apply hdisj_pair v2 v3
    · intro h; have := congrArg Fin.val h; simp [v2, v3, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v2, v3, e] at this; omega
    · left; rw [hfin_sub_val, hfin_sub_val]; simp [v2, v3, e]; split_ifs <;> omega
  have hu := Finset.card_le_univ
    (((E.image (shift v0)) ∪ (E.image (shift v1))) ∪ ((E.image (shift v2)) ∪ (E.image (shift v3))))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hd02, hd03⟩, Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩⟩),
      Finset.card_union_of_disjoint hd01, Finset.card_union_of_disjoint hd23,
      Finset.card_image_of_injective _ (hshift_inj v0),
      Finset.card_image_of_injective _ (hshift_inj v1),
      Finset.card_image_of_injective _ (hshift_inj v2),
      Finset.card_image_of_injective _ (hshift_inj v3),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hu
  change 4 * E.card ≤ L1 * L2
  omega

end OddSharpOO



namespace OddProof2A11

open SimpleGraph Finset

private lemma copy_univ_iff_local {V : Type*} {G : SimpleGraph V} {L : ℕ} :
    SimpleGraph.cycleGraph L ⊑ G.induce (Set.univ : Set V) ↔ SimpleGraph.cycleGraph L ⊑ G := by
  constructor
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => (c x).val, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (Subtype.ext h)⟩⟩
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => ⟨c x, Set.mem_univ _⟩, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (congrArg Subtype.val h)⟩⟩

private lemma p2_oo_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 13 ≤ L1) (hL2 : 5 ≤ L2)
    (f1 : Fin L1 ↪ V) (f2 : Fin L2 ↪ V)
    (hd : ∀ i j, f1 i ≠ f2 j)
    (hf1 : ∀ j, G.Adj (f1 j) (f1 (j + 1))) (hf2 : ∀ j, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G.induce (Set.univ : Set V)))
    (hsingle : ∀ j : Fin L2, 2 * ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj (f2 j) (f1 i))).card ≤ L1 - 1) :
    48 * OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) ≤
      L2 * (17 * L1 + 74) + 6 * L1 := by
  let d : Fin L2 → ℕ := fun j => ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj (f2 j) (f1 i))).card
  have hcr_eq : OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) = ∑ j : Fin L2, d j := by
    rw [OddEdgeSplit.crossEdges_symm, OddEdgeSplit.crossEdges_image_eq_sum G (Finset.univ.image f2) f1,
        Finset.sum_image (fun a _ b _ h => f2.injective h)]
  let H : Finset (Fin L2) := Finset.univ.filter (fun j => L1 + 4 < 3 * d j)
  let W0 : Finset (Fin L2) := Finset.univ \ H
  have hno_step2 : ∀ j ∈ H, j + 2 ∉ H := by
    intro j hj hj2
    have hdj : L1 + 4 < 3 * d j := (Finset.mem_filter.mp hj).2
    have hdj2 : L1 + 4 < 3 * d (j + 2) := (Finset.mem_filter.mp hj2).2
    have h11 : j + 1 + 1 = j + 2 := by
      rw [add_assoc]; congr 1
      apply Fin.ext; change (1 % L2 + 1 % L2) % L2 = 2 % L2
      rw [Nat.mod_eq_of_lt (by omega : 1 < L2), Nat.mod_eq_of_lt (by omega : 2 < L2)]
    have hne1 : j ≠ j + 1 := by
      intro h; have h1 : (0 : Fin L2) = 1 := add_left_cancel (a := j) (by simpa using h)
      have hv := congrArg Fin.val h1.symm; change 1 % L2 = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hne2 : j + 1 ≠ j + 2 := by
      intro h; rw [← h11] at h; have h1 : (0 : Fin L2) = 1 := add_left_cancel (a := j + 1) (by simpa using h)
      have hv := congrArg Fin.val h1.symm; change 1 % L2 = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hne02 : j ≠ j + 2 := by
      intro h; have h2 : (0 : Fin L2) = 2 := add_left_cancel (a := j) (by simpa using h)
      have hv := congrArg Fin.val h2.symm; change 2 % L2 = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hadj2 : G.Adj (f2 (j + 1)) (f2 (j + 2)) := by rw [← h11]; exact hf2 (j + 1)
    have hp2 : 3 * min (d j) (d (j + 2)) ≤ L1 + 4 :=
      OddCycleLibC1.thm_p2_pair_bound_4 hL1 f1 (fun _ => Set.mem_univ _) hf1 hno
        (f2 j) (f2 (j + 1)) (f2 (j + 2)) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
        (fun h => hne02 (f2.injective h)) (fun h => hne1 (f2.injective h)) (fun h => hne2 (f2.injective h))
        (fun i => hd i j) (fun i => hd i (j + 1)) (fun i => hd i (j + 2)) (hf2 j) hadj2
    have hle := min_choice (d j) (d (j + 2)); omega
  have h2H : 2 * H.card ≤ L2 := by
    let H2 := H.image (fun j : Fin L2 => j + 2)
    have hdisj : Disjoint H H2 := by
      rw [Finset.disjoint_left]; intro x hx hx2
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx2; exact hno_step2 j hj hx
    have hcard2 : H2.card = H.card := Finset.card_image_of_injOn (fun a _ b _ h => add_right_cancel h)
    have hu := Finset.card_union_of_disjoint hdisj
    have hle : (H ∪ H2).card ≤ L2 := by simpa [Fintype.card_fin] using Finset.card_le_univ (H ∪ H2)
    omega
  have hcard_WH : W0.card + H.card = L2 := by
    simpa [W0, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
  have hsum_split : ∑ j : Fin L2, d j = (∑ j ∈ W0, d j) + (∑ j ∈ H, d j) :=
    (Finset.sum_sdiff (Finset.subset_univ H)).symm
  have hW0_sum : 3 * ∑ j ∈ W0, d j ≤ W0.card * (L1 + 4) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ W0, 3 * d j ≤ ∑ _j ∈ W0, (L1 + 4) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hjH : j ∉ H := (Finset.mem_sdiff.mp hj).2
          have hnot : ¬ (L1 + 4 < 3 * d j) := fun hlt => hjH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          omega
      _ = W0.card * (L1 + 4) := by simp
  have hH_sum : 8 * ∑ j ∈ H, d j ≤ H.card * (3 * L1 + 14) + L1 := by
    refine OddEdgeSplit.cross_sum_of_c1_pair_14 H d L1 (fun j _ => hsingle j) ?_
    intro j1 _ j2 _ hne
    exact OddCycleLibC1.thm_c1_pair_bound_14 hL1 f1 (fun _ => Set.mem_univ _) hf1 hno
      (f2 j1) (f2 j2) (Set.mem_univ _) (Set.mem_univ _) (fun h => hne (f2.injective h))
      (fun i => hd i j1) (fun i => hd i j2)
  rw [hcr_eq, hsum_split]
  have h24 : 24 * ((∑ j ∈ W0, d j) + ∑ j ∈ H, d j) ≤ 8 * L2 * (L1 + 4) + H.card * (L1 + 10) + 3 * L1 := by
    calc 24 * ((∑ j ∈ W0, d j) + ∑ j ∈ H, d j)
        = 8 * (3 * ∑ j ∈ W0, d j) + 3 * (8 * ∑ j ∈ H, d j) := by ring
      _ ≤ 8 * (W0.card * (L1 + 4)) + 3 * (H.card * (3 * L1 + 14) + L1) :=
          Nat.add_le_add (Nat.mul_le_mul_left 8 hW0_sum) (Nat.mul_le_mul_left 3 hH_sum)
      _ = 8 * (W0.card + H.card) * (L1 + 4) + H.card * (L1 + 10) + 3 * L1 := by ring
      _ = 8 * L2 * (L1 + 4) + H.card * (L1 + 10) + 3 * L1 := by rw [hcard_WH]
  calc 48 * ((∑ j ∈ W0, d j) + ∑ j ∈ H, d j)
      = 2 * (24 * ((∑ j ∈ W0, d j) + ∑ j ∈ H, d j)) := by ring
    _ ≤ 2 * (8 * L2 * (L1 + 4) + H.card * (L1 + 10) + 3 * L1) := Nat.mul_le_mul_left 2 h24
    _ = 16 * L2 * (L1 + 4) + (2 * H.card) * (L1 + 10) + 6 * L1 := by ring
    _ ≤ 16 * L2 * (L1 + 4) + L2 * (L1 + 10) + 6 * L1 :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ h2H) _) _
    _ = L2 * (17 * L1 + 74) + 6 * L1 := by ring

private lemma p2_oo_bound_T {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL2 : 5 ≤ L2)
    (f1 : Fin L1 ↪ V) (f2 : Fin L2 ↪ V) (T a1 : ℕ)
    (hcap : ∀ j : Fin L2, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj (f2 j) (f1 i))).card ≤ a1)
    (hp2 : ∀ j : Fin L2,
      min ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj (f2 j) (f1 i))).card
          ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj (f2 (j + 2)) (f1 i))).card ≤ T) :
    OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) ≤
      L2 * T + (L2 / 2) * (a1 - T) := by
  let d : Fin L2 → ℕ := fun j => ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj (f2 j) (f1 i))).card
  have hcr_eq : OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) = ∑ j : Fin L2, d j := by
    rw [OddEdgeSplit.crossEdges_symm, OddEdgeSplit.crossEdges_image_eq_sum G (Finset.univ.image f2) f1,
        Finset.sum_image (fun a _ b _ h => f2.injective h)]
  let H : Finset (Fin L2) := Finset.univ.filter (fun j => T < d j)
  let W0 : Finset (Fin L2) := Finset.univ \ H
  have h2H : 2 * H.card ≤ L2 := by
    let H2 := H.image (fun j : Fin L2 => j + 2)
    have hdisj : Disjoint H H2 := by
      rw [Finset.disjoint_left]; intro x hx hx2
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx2
      have h1 := (Finset.mem_filter.mp hj).2
      have h2 := (Finset.mem_filter.mp hx).2
      have hm : min (d j) (d (j + 2)) ≤ T := hp2 j
      have hc := min_choice (d j) (d (j + 2)); omega
    have hcard2 : H2.card = H.card := Finset.card_image_of_injOn (fun a _ b _ h => add_right_cancel h)
    have hu := Finset.card_union_of_disjoint hdisj
    have hle : (H ∪ H2).card ≤ L2 := by simpa [Fintype.card_fin] using Finset.card_le_univ (H ∪ H2)
    omega
  have hH_le : H.card ≤ L2 / 2 := by omega
  have hcard_WH : W0.card + H.card = L2 := by
    simpa [W0, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
  have hsum_split : ∑ j : Fin L2, d j = (∑ j ∈ W0, d j) + (∑ j ∈ H, d j) :=
    (Finset.sum_sdiff (Finset.subset_univ H)).symm
  have hW0 : ∑ j ∈ W0, d j ≤ W0.card * T := by
    calc ∑ j ∈ W0, d j ≤ ∑ _j ∈ W0, T := Finset.sum_le_sum (fun j hj => by
          have hjH : j ∉ H := (Finset.mem_sdiff.mp hj).2
          have : ¬ (T < d j) := fun h => hjH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega)
      _ = W0.card * T := by simp
  have hH : ∑ j ∈ H, d j ≤ H.card * a1 := by
    calc ∑ j ∈ H, d j ≤ ∑ _j ∈ H, a1 := Finset.sum_le_sum (fun j _ => hcap j)
      _ = H.card * a1 := by simp
  rw [hcr_eq, hsum_split]
  by_cases hTa : T ≤ a1
  · have hmul : H.card * a1 = H.card * T + H.card * (a1 - T) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hTa]
    have h1 : H.card * (a1 - T) ≤ (L2 / 2) * (a1 - T) := Nat.mul_le_mul_right _ hH_le
    have h2 : W0.card * T + H.card * T = L2 * T := by rw [← Nat.add_mul, hcard_WH]
    omega
  · have hH0 : H.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; have h1 := (Finset.mem_filter.mp hj).2; dsimp only [d] at h1; have h2 := hcap j; omega
    have hW0e : W0.card = L2 := by omega
    rw [hW0e] at hW0; rw [hH0] at hH; simp only [zero_mul] at hH; omega

private lemma p2_oo_d4_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 13 ≤ L1) (hL1o : Odd L1) (hL2 : 5 ≤ L2)
    (f1 : Fin L1 ↪ V) (f2 : Fin L2 ↪ V) (hd : ∀ i j, f1 i ≠ f2 j)
    (hf1 : ∀ j, G.Adj (f1 j) (f1 (j + 1))) (hf2 : ∀ j, G.Adj (f2 j) (f2 (j + 1)))
    (hno2 : ¬ (cycleGraph (L1 - 2) ⊑ G.induce (Set.univ : Set V)))
    (hno4 : ¬ (cycleGraph (L1 - 4) ⊑ G.induce (Set.univ : Set V))) :
    3 * OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) ≤ L1 * L2 := by
  let d : Fin L2 → ℕ := fun j => ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj (f2 j) (f1 i))).card
  have hcr_eq : OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) = ∑ j : Fin L2, d j := by
    rw [OddEdgeSplit.crossEdges_symm, OddEdgeSplit.crossEdges_image_eq_sum G (Finset.univ.image f2) f1,
        Finset.sum_image (fun a _ b _ h => f2.injective h)]
  have hpair : ∀ j : Fin L2, 3 * (d j + d (j + 2)) ≤ 2 * L1 := by
    intro j
    have h11 : j + 1 + 1 = j + 2 := by
      rw [add_assoc]; congr 1; apply Fin.ext; change (1 % L2 + 1 % L2) % L2 = 2 % L2
      rw [Nat.mod_eq_of_lt (by omega : 1 < L2), Nat.mod_eq_of_lt (by omega : 2 < L2)]
    have hne1 : j ≠ j + 1 := by
      intro h; have h1 : (0 : Fin L2) = 1 := add_left_cancel (a := j) (by simpa using h)
      have hv := congrArg Fin.val h1.symm; change 1 % L2 = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hne2 : j + 1 ≠ j + 2 := by
      intro h; rw [← h11] at h; have h1 : (0 : Fin L2) = 1 := add_left_cancel (a := j + 1) (by simpa using h)
      have hv := congrArg Fin.val h1.symm; change 1 % L2 = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hne02 : j ≠ j + 2 := by
      intro h; have h2 : (0 : Fin L2) = 2 := add_left_cancel (a := j) (by simpa using h)
      have hv := congrArg Fin.val h2.symm; change 2 % L2 = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hadj2 : G.Adj (f2 (j + 1)) (f2 (j + 2)) := by rw [← h11]; exact hf2 (j + 1)
    exact OddCycleLibC1.thm_p2_d4_bound (by omega) hL1o f1 (fun _ => Set.mem_univ _) hf1 hno2 hno4
      (f2 j) (f2 (j + 1)) (f2 (j + 2)) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      (fun h => hne02 (f2.injective h)) (fun h => hne1 (f2.injective h)) (fun h => hne2 (f2.injective h))
      (fun i => hd i j) (fun i => hd i (j + 1)) (fun i => hd i (j + 2)) (hf2 j) hadj2
  have hshift : ∑ j : Fin L2, d (j + 2) = ∑ j : Fin L2, d j :=
    Fintype.sum_bijective (fun j : Fin L2 => j + 2) (Equiv.addRight (2 : Fin L2)).bijective _ _ (fun _ => rfl)
  have hsum : 3 * (2 * ∑ j : Fin L2, d j) ≤ L2 * (2 * L1) := by
    calc 3 * (2 * ∑ j : Fin L2, d j)
        = 3 * (∑ j : Fin L2, d j + ∑ j : Fin L2, d (j + 2)) := by rw [two_mul, hshift]
      _ = ∑ j : Fin L2, 3 * (d j + d (j + 2)) := by rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ _j : Fin L2, (2 * L1) := Finset.sum_le_sum (fun j _ => hpair j)
      _ = L2 * (2 * L1) := by simp
  have hmul : L2 * (2 * L1) = 2 * (L1 * L2) := by ring
  rw [hcr_eq]; omega

private def eOVal (k L : ℕ) : ℕ :=
  let M := k - 2
  L + 2 + (M / 3) * L + (M % 3) * ((L - 1) / 2)

private def a0Val (L d : ℕ) : ℕ := min ((L - 1) / 2) ((4 * L) / (d + 6))

private def cr12Val2A (L1 L2 d1 : ℕ) : ℕ :=
  let a1 := a0Val L1 d1
  let T1 := if L1 == 17 then 5 else if d1 == 2 then (L1 + 4) / 3 else L1 / 3
  let b0 := min (L2 * a1) (min ((L2 * (17 * L1 + 74) + 6 * L1) / 48) (L2 * T1 + (L2 / 2) * (a1 - T1)))
  let b1 := if L2 ≤ 2 * L1 - 7 then min b0 ((L1 * L2) / 4) else b0
  if 4 ≤ d1 then min b1 ((L1 * L2) / 3) else b1

private def check2ATuple (k L1 L2 : ℕ) : Bool :=
  let n := 2 * k + 1
  let d1 := L1 - n
  let d2 := L2 - n
  let Vmax := 8 * k + 1 - L1 - L2
  let e1 := eOVal k L1
  let e2 := eOVal k L2
  let cr12 := cr12Val2A L1 L2 d1
  let a1 := a0Val L1 d1
  let a2 := a0Val L2 d2
  let ok0 := decide (6 * (e1 + e2 + cr12) < 16 * k * k + 2 * k + 6 * k * (L1 + L2))
  let okSmall :=
    if Vmax == 0 then true
    else
      let Vhi := min (2 * k) Vmax
      let c1s := if 8 * a1 ≤ 3 * L1 + 14 then 8 * a1 else 3 * L1 + 14
      let c1o := if 8 * a1 ≤ 3 * L1 + 14 then 0 else L1
      let chkA (V : ℕ) : Bool :=
        decide (24 * (e1 + e2 + cr12 + V * a2) + 12 * V * (V - 1) + 3 * (c1s * V + c1o) <
          4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + V)))
      let okA := chkA 1 && chkA Vhi
      let c := if d1 == 2 then 4 else 0
      let c2 := if d1 == 2 then 10 else 42
      let chkB1 (V : ℕ) : Bool :=
        let rhs24 := 4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + V))
        let base24 := 24 * (e1 + e2 + cr12 + V * a2)
        decide (base24 + 12 * V * (V - 1) + 8 * V * (L1 + c) + 2 * (L1 + c2) + 3 * L1 < rhs24 ∧
                base24 + 12 * V + 8 * V * (L1 + c) + V * (L1 + c2) + 3 * L1 < rhs24)
      let chkB3 (V : ℕ) : Bool :=
        let rhs24 := 4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + V))
        let base24 := 24 * (e1 + e2 + cr12 + V * a2)
        decide (base24 + 12 * (V - 3) * (V - 4) + 24 * V + 8 * V * (L1 + c) + 3 * (L1 + c2) + 3 * L1 < rhs24 + 36)
      let okB := chkB1 1 && chkB1 Vhi && (Vhi < 3 || (chkB3 3 && chkB3 Vhi))
      okA || okB
  let okLarge :=
    if Vmax < 2 * k then true
    else
      let chkL (V : ℕ) : Bool :=
        let rhs24 : ℤ := 4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ))
        let base24 : ℤ := 24 * ((e1 + e2 + cr12 + V * a2 : ℕ) : ℤ)
        if d1 ≤ 6 then
          let c : ℤ := if d1 == 2 then 4 else 0
          let c2 : ℤ := if d1 == 2 then 10 else 42
          let u_lo : ℤ := base24 + 24 * (k : ℤ) * (V : ℤ) + 8 * (V : ℤ) * ((L1 : ℤ) + c) + 4 * ((L1 : ℤ) + c2) + 3 * (L1 : ℤ)
          let u_hi : ℤ := base24 + 24 * (k : ℤ) * (V : ℤ) + 24 * (V : ℤ) + 8 * (V : ℤ) * ((L1 : ℤ) + c) +
            5 * (((L1 : ℤ) + c2) - 12 * (2 * (k : ℤ) + 1)) + 3 * (L1 : ℤ)
          decide (u_lo < rhs24 ∧ u_hi < rhs24)
        else
          decide (base24 + 24 * (k : ℤ) * (V : ℤ) + 24 * (V : ℤ) * (a1 : ℤ) < rhs24)
      chkL (2 * k) && chkL Vmax
  ok0 && okSmall && okLarge

private def check2AK (k : ℕ) : Bool :=
  let n := 2 * k + 1
  let maxI := (8 * k + 1 - (n + 2)) / 2 + 1
  (List.range maxI).all fun i =>
    let L1 := n + 2 + 2 * i
    let L2min := max L1 (n + 14)
    if 8 * k + 1 < L1 + L2min then true
    else
      let maxJ := (8 * k + 1 - L1 - L2min) / 2 + 1
      (List.range maxJ).all fun j =>
        let L2 := L2min + 2 * j
        check2ATuple k L1 L2

private def check2ARange (k0 len : ℕ) : Bool :=
  (List.range len).all fun i => check2AK (k0 + i)

set_option maxHeartbeats 800000 in
private lemma check2A_lo : check2ARange 5 10 = true := by decide
set_option maxHeartbeats 800000 in
private lemma check2A_mid : check2ARange 15 9 = true := by decide
set_option maxHeartbeats 800000 in
private lemma check2A_hi : check2ARange 24 8 = true := by decide

private lemma check2ATuple_of_all {k L1 L2 : ℕ} (hk1 : 5 ≤ k) (hk2 : k ≤ 31)
    (hL1 : 2 * k + 3 ≤ L1) (hL12 : L1 ≤ L2) (hL2_14 : 2 * k + 15 ≤ L2)
    (hsum : L1 + L2 ≤ 8 * k + 1) (ho1 : Odd L1) (ho2 : Odd L2) :
    check2ATuple k L1 L2 = true := by
  have hk_all : check2AK k = true := by
    by_cases h1 : k < 15
    · have := List.all_eq_true.mp check2A_lo (k - 5) (List.mem_range.mpr (by omega))
      rwa [show 5 + (k - 5) = k by omega] at this
    · by_cases h2 : k < 24
      · have := List.all_eq_true.mp check2A_mid (k - 15) (List.mem_range.mpr (by omega))
        rwa [show 15 + (k - 15) = k by omega] at this
      · have := List.all_eq_true.mp check2A_hi (k - 24) (List.mem_range.mpr (by omega))
        rwa [show 24 + (k - 24) = k by omega] at this
  unfold check2AK at hk_all
  dsimp only at hk_all
  have hi_eq : 2 * k + 1 + 2 + 2 * ((L1 - (2 * k + 3)) / 2) = L1 := by
    rcases ho1 with ⟨m, rfl⟩; omega
  have hstep1 := List.all_eq_true.mp hk_all ((L1 - (2 * k + 3)) / 2) (List.mem_range.mpr (by omega))
  rw [hi_eq] at hstep1
  have hnot_lt : ¬ (8 * k + 1 < L1 + max L1 (2 * k + 1 + 14)) := by omega
  rw [if_neg hnot_lt] at hstep1
  have hj_eq : max L1 (2 * k + 1 + 14) + 2 * ((L2 - max L1 (2 * k + 1 + 14)) / 2) = L2 := by
    rcases ho1 with ⟨m1, rfl⟩; rcases ho2 with ⟨m2, rfl⟩; omega
  have hstep2 := List.all_eq_true.mp hstep1 ((L2 - max L1 (2 * k + 1 + 14)) / 2) (List.mem_range.mpr (by omega))
  rwa [hj_eq] at hstep2

private lemma convex_quad_lt {A B C x0 x1 x : ℤ} (hA : 0 ≤ A) (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (h0 : A * x0 * x0 + B * x0 + C < 0) (h1 : A * x1 * x1 + B * x1 + C < 0) :
    A * x * x + B * x + C < 0 := by
  by_cases heq : x0 = x1
  · have : x = x0 := by omega
    subst this; exact h0
  · have hpos : 0 < x1 - x0 := by omega
    have hnn : 0 ≤ A * (x1 - x0) * (x1 - x) * (x - x0) :=
      mul_nonneg (mul_nonneg (mul_nonneg hA (by omega)) (by omega)) (by omega)
    have hcomb : (x1 - x0) * (A * x * x + B * x + C) =
        (x1 - x) * (A * x0 * x0 + B * x0 + C) + (x - x0) * (A * x1 * x1 + B * x1 + C) -
        A * (x1 - x0) * (x1 - x) * (x - x0) := by ring
    have hneg1 : (x1 - x) * (A * x0 * x0 + B * x0 + C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (le_of_lt h0)
    have hneg2 : (x - x0) * (A * x1 * x1 + B * x1 + C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (le_of_lt h1)
    have hstrict : (x1 - x) * (A * x0 * x0 + B * x0 + C) + (x - x0) * (A * x1 * x1 + B * x1 + C) < 0 := by
      by_cases hx : x = x0
      · subst hx; simp only [sub_self, zero_mul, add_zero]; exact mul_neg_of_pos_of_neg hpos h0
      · exact add_lt_of_le_of_neg hneg1 (mul_neg_of_pos_of_neg (by omega) h1)
    have hprod_neg : (x1 - x0) * (A * x * x + B * x + C) < 0 := by linarith only [hcomb, hstrict, hnn]
    exact neg_of_mul_neg_right hprod_neg (le_of_lt hpos)

private lemma linear_lt_2A {B C x0 x1 x : ℤ} (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (h0 : B * x0 + C < 0) (h1 : B * x1 + C < 0) : B * x + C < 0 := by
  have := convex_quad_lt (A := 0) (B := B) (C := C) (x0 := x0) (x1 := x1) (x := x)
    (le_refl 0) hx0 hx1 (by simpa using h0) (by simpa using h1)
  simpa using this

set_option maxHeartbeats 800000 in
lemma solve_2A_11_63 : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n m hn hn63 hodd hm_lo hm_hi hvz G _ _ hno L1 L2 hne1 hne2 f1 f2
    hL1_lo hL12 hL2_14 ho1 ho2 hd hf1 hf2 hm1 hm2 hrem
  classical
  rcases hodd with ⟨k, rfl⟩
  have hk_lo : 5 ≤ k := by omega
  have hk_hi : k ≤ 31 := by omega
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv]
  obtain ⟨d1, hd1_def⟩ : ∃ d : ℕ, d = L1 - (2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨d2, hd2_def⟩ : ∃ d : ℕ, d = L2 - (2 * k + 1) := ⟨_, rfl⟩
  have hd1_lo : 2 ≤ d1 := by omega
  have hd2_lo : 14 ≤ d2 := by omega
  have hd1e : d1 % 2 = 0 := by rcases ho1 with ⟨j, hj⟩; omega
  have hd2e : d2 % 2 = 0 := by rcases ho2 with ⟨j, hj⟩; omega
  have hL1_eq : L1 = 2 * k + 1 + d1 := by omega
  have hL2_eq : L2 = 2 * k + 1 + d2 := by omega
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
  have hC1c : C1.card = L1 := by rw [Finset.card_image_of_injective _ f1.injective, Finset.card_univ, Fintype.card_fin]
  have hC2c : C2.card = L2 := by rw [Finset.card_image_of_injective _ f2.injective, Finset.card_univ, Fintype.card_fin]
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
    clear hvz hrem hd1e hd2e
    have h1 : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by omega
    have h2 : 4 * (2 * k + 1) - 4 = 8 * k := by omega
    have h3 : L1 + L2 + V = m := by omega
    rw [h1, h2, hpart]
    zify [show m ≤ 8 * k + 1 by omega] at hgoal ⊢
    have h3z : (L1 : ℤ) + (L2 : ℤ) + (V : ℤ) = (m : ℤ) := by exact_mod_cast h3
    nlinarith
  have hno_univ : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L1 → ¬ (cycleGraph L' ⊑ G.induce (Set.univ : Set (Fin m))) :=
    fun L' ho hlo hlt hc => hm1 L' hlo hlt ho (copy_univ_iff_local.mp hc)
  have hno_pred1 : ¬ (cycleGraph (L1 - 2) ⊑ G.induce (Set.univ : Set (Fin m))) := by
    refine hno_univ (L1 - 2) ?_ (by omega) (by omega)
    rcases ho1 with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩
  let U1 : Set (Fin m) := {v | v ∉ Set.range f1}
  have hf2_mem : ∀ j : Fin L2, f2 j ∈ U1 := fun j ⟨i, hi⟩ => hd i j hi
  have hSU1 : ∀ v ∈ S, v ∈ U1 := fun v hv => (Finset.mem_filter.mp hv).2.1
  have hno_U1 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L2 → ¬ (cycleGraph L' ⊑ G.induce U1) :=
    fun L' ho hlo hlt hc => hm2 L' hlo hlt ho hc
  have hdisj_S1 : ∀ v ∈ S, ∀ i : Fin L1, f1 i ≠ v := fun v hv i h => (Finset.mem_filter.mp hv).2.1 ⟨i, h⟩
  have hdisj_S2 : ∀ v ∈ S, ∀ j : Fin L2, f2 j ≠ v := fun v hv j h => (Finset.mem_filter.mp hv).2.2 ⟨j, h⟩
  -- Exact eC1, eC2 bounds via thm_d1_chord_exact_n
  have heC1 : eC1 ≤ eOVal k L1 := by
    have h1 := @OddCycleLibD1.thm_d1_chord_exact_n _ G _ Set.univ (2 * k + 1) L1 hne1 ⟨k, rfl⟩ (by omega)
      ho1 (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_univ
    have h2 := OddEdgeSplit.twice_induce_image_edges_eq_pairs G f1
    have hM : (2 * k + 1 - 5) / 2 = k - 2 := by omega
    rw [hM] at h1; change 2 * eC1 = _ at h2; unfold eOVal; dsimp only; omega
  have heC2 : eC2 ≤ eOVal k L2 := by
    have h1 := @OddCycleLibD1.thm_d1_chord_exact_n _ G _ U1 (2 * k + 1) L2 hne2 ⟨k, rfl⟩ (by omega)
      ho2 (by omega) f2 hf2_mem hf2 hno_U1
    have h2 := OddEdgeSplit.twice_induce_image_edges_eq_pairs G f2
    have hM : (2 * k + 1 - 5) / 2 = k - 2 := by omega
    rw [hM] at h1; change 2 * eC2 = _ at h2; unfold eOVal; dsimp only; omega
  -- Single-vertex external degree caps on C1 and C2
  have hdeg1_out : ∀ v : Fin m, (∀ i : Fin L1, f1 i ≠ v) →
      2 * ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card ≤ L1 - 1 ∧
      ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card ≤ a0Val L1 d1 := by
    intro v hv
    have h12 := OddCycleLibC1.external_deg_bound (by omega) hd1e hd1_lo hL1_eq
      f1 (fun _ => Set.mem_univ _) hf1 hno_univ v (Set.mem_univ _) hv
    refine ⟨h12.1, ?_⟩
    unfold a0Val
    exact le_min (by omega) (Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact h12.2))
  have hdeg2_S : ∀ v ∈ S, ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card ≤ a0Val L2 d2 := by
    intro v hv
    have h12 := OddCycleLibC1.external_deg_bound (by omega) hd2e (by omega) hL2_eq
      f2 hf2_mem hf2 hno_U1 v (hSU1 v hv) (hdisj_S2 v hv)
    unfold a0Val
    exact le_min (by omega) (Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact h12.2))
  have hcr2_le : cr2 ≤ V * a0Val L2 d2 := by
    change OddEdgeSplit.crossEdges G S (Finset.univ.image f2) ≤ _
    rw [OddEdgeSplit.crossEdges_image_eq_sum G S f2]
    calc ∑ v ∈ S, ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card
        ≤ ∑ _v ∈ S, a0Val L2 d2 := Finset.sum_le_sum (fun v hv => hdeg2_S v hv)
      _ = V * a0Val L2 d2 := by simp [V]
  -- Combined cr12 <= cr12Val2A L1 L2 d1
  have hcr12_le : cr12 ≤ cr12Val2A L1 L2 d1 := by
    have hcr12_a1 : cr12 ≤ L2 * a0Val L1 d1 := by
      change OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) ≤ _
      rw [OddEdgeSplit.crossEdges_symm, OddEdgeSplit.crossEdges_image_eq_sum G (Finset.univ.image f2) f1,
          Finset.sum_image (fun a _ b _ h => f2.injective h)]
      calc ∑ j : Fin L2, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj (f2 j) (f1 i))).card
          ≤ ∑ _j : Fin L2, a0Val L1 d1 := Finset.sum_le_sum (fun j _ => (hdeg1_out (f2 j) (fun i => hd i j)).2)
        _ = L2 * a0Val L1 d1 := by simp
    have hcr12_p2 : cr12 ≤ (L2 * (17 * L1 + 74) + 6 * L1) / 48 := by
      have h48 := p2_oo_bound G (by omega) (by omega) f1 f2 hd hf1 hf2 hno_pred1
        (fun j => (hdeg1_out (f2 j) (fun i => hd i j)).1)
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 48)).mpr (by rw [mul_comm]; exact h48)
    have hcr12_T : cr12 ≤ L2 * (if L1 == 17 then 5 else if d1 == 2 then (L1 + 4) / 3 else L1 / 3) +
        (L2 / 2) * (a0Val L1 d1 - (if L1 == 17 then 5 else if d1 == 2 then (L1 + 4) / 3 else L1 / 3)) := by
      refine p2_oo_bound_T G (by omega) f1 f2 _ (a0Val L1 d1) (fun j => (hdeg1_out (f2 j) (fun i => hd i j)).2) ?_
      intro j
      have h11 : j + 1 + 1 = j + 2 := by
        rw [add_assoc]; congr 1; apply Fin.ext; change (1 % L2 + 1 % L2) % L2 = 2 % L2
        rw [Nat.mod_eq_of_lt (by omega : 1 < L2), Nat.mod_eq_of_lt (by omega : 2 < L2)]
      have hne01 : j ≠ j + 1 := by
        intro h; have h1 : (0 : Fin L2) = 1 := add_left_cancel (a := j) (by simpa using h)
        have hv := congrArg Fin.val h1.symm; change 1 % L2 = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hne12 : j + 1 ≠ j + 2 := by
        intro h; rw [← h11] at h; have h1 : (0 : Fin L2) = 1 := add_left_cancel (a := j + 1) (by simpa using h)
        have hv := congrArg Fin.val h1.symm; change 1 % L2 = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hne02 : j ≠ j + 2 := by
        intro h; have h2 : (0 : Fin L2) = 2 := add_left_cancel (a := j) (by simpa using h)
        have hv := congrArg Fin.val h2.symm; change 2 % L2 = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hadj2 : G.Adj (f2 (j + 1)) (f2 (j + 2)) := by rw [← h11]; exact hf2 (j + 1)
      by_cases h17 : L1 = 17
      · simp only [h17, beq_self_eq_true, ↓reduceIte]
        subst h17
        exact OddCycleLibC1.thm_p2_L17 f1 (fun _ => Set.mem_univ _) hf1 (by simpa using hno_pred1)
          (f2 j) (f2 (j + 1)) (f2 (j + 2)) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
          (fun h => hne02 (f2.injective h)) (fun h => hne01 (f2.injective h)) (fun h => hne12 (f2.injective h))
          (fun i => hd i j) (fun i => hd i (j + 1)) (fun i => hd i (j + 2)) (hf2 j) hadj2
      · have h17b : (L1 == 17) = false := beq_false_of_ne h17
        rw [h17b]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hd2 : d1 = 2
        · simp only [hd2, beq_self_eq_true, ↓reduceIte]
          have hp := OddCycleLibC1.thm_p2_pair_bound_4 (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_pred1
            (f2 j) (f2 (j + 1)) (f2 (j + 2)) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
            (fun h => hne02 (f2.injective h)) (fun h => hne01 (f2.injective h)) (fun h => hne12 (f2.injective h))
            (fun i => hd i j) (fun i => hd i (j + 1)) (fun i => hd i (j + 2)) (hf2 j) hadj2
          omega
        · have hd2b : (d1 == 2) = false := beq_false_of_ne hd2
          rw [hd2b]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hno4 : ¬ (cycleGraph (L1 - 4) ⊑ G.induce (Set.univ : Set (Fin m))) :=
            hno_univ (L1 - 4) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩) (by omega) (by omega)
          have hp := OddCycleLibC1.thm_p2_d4_bound (by omega) ho1 f1 (fun _ => Set.mem_univ _) hf1 hno_pred1 hno4
            (f2 j) (f2 (j + 1)) (f2 (j + 2)) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
            (fun h => hne02 (f2.injective h)) (fun h => hne01 (f2.injective h)) (fun h => hne12 (f2.injective h))
            (fun i => hd i j) (fun i => hd i (j + 1)) (fun i => hd i (j + 2)) (hf2 j) hadj2
          have hmc := min_choice ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj (f2 j) (f1 i))).card
            ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj (f2 (j + 2)) (f1 i))).card
          omega
    have hcr12_b0 : cr12 ≤ min (L2 * a0Val L1 d1) (min ((L2 * (17 * L1 + 74) + 6 * L1) / 48)
        (L2 * (if L1 == 17 then 5 else if d1 == 2 then (L1 + 4) / 3 else L1 / 3) +
         (L2 / 2) * (a0Val L1 d1 - (if L1 == 17 then 5 else if d1 == 2 then (L1 + 4) / 3 else L1 / 3)))) :=
      le_min hcr12_a1 (le_min hcr12_p2 hcr12_T)
    have hcr12_b1 : cr12 ≤ if L2 ≤ 2 * L1 - 7 then min (min (L2 * a0Val L1 d1) (min ((L2 * (17 * L1 + 74) + 6 * L1) / 48)
        (L2 * (if L1 == 17 then 5 else if d1 == 2 then (L1 + 4) / 3 else L1 / 3) +
         (L2 / 2) * (a0Val L1 d1 - (if L1 == 17 then 5 else if d1 == 2 then (L1 + 4) / 3 else L1 / 3))))) ((L1 * L2) / 4)
        else min (L2 * a0Val L1 d1) (min ((L2 * (17 * L1 + 74) + 6 * L1) / 48)
        (L2 * (if L1 == 17 then 5 else if d1 == 2 then (L1 + 4) / 3 else L1 / 3) +
         (L2 / 2) * (a0Val L1 d1 - (if L1 == 17 then 5 else if d1 == 2 then (L1 + 4) / 3 else L1 / 3)))) := by
      by_cases h4c : L2 ≤ 2 * L1 - 7
      · rw [if_pos h4c]
        refine le_min hcr12_b0 ?_
        have hcr12_eq : cr12 = (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card := by
          change OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) = _
          rw [OddEdgeSplit.crossEdges_image_eq_sum G (Finset.univ.image f1) f2, Finset.sum_image (fun _ _ _ _ h => f1.injective h)]
          rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
          exact Finset.sum_congr rfl (fun i _ => Finset.card_filter _ _)
        have h4 := OddSharpOO.four_clique_oo_bound (by omega) hL12 h4c ho1 ho2 f1.injective f2.injective
          hd hf1 hf2 (fun hc => hno_pred1 (copy_univ_iff_local.mpr hc))
        rw [← hcr12_eq] at h4
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rw [mul_comm]; exact h4)
      · rw [if_neg h4c]; exact hcr12_b0
    unfold cr12Val2A; dsimp only
    by_cases hd4 : 4 ≤ d1
    · rw [if_pos hd4]
      refine le_min hcr12_b1 ?_
      have hno4 : ¬ (cycleGraph (L1 - 4) ⊑ G.induce (Set.univ : Set (Fin m))) :=
        hno_univ (L1 - 4) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩) (by omega) (by omega)
      have h3 := p2_oo_d4_bound G (by omega) ho1 (by omega) f1 f2 hd hf1 hf2 hno_pred1 hno4
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by rw [mul_comm]; exact h3)
    · rw [if_neg hd4]; exact hcr12_b1
  -- Crude bound e(G[R]) <= k * |R| for any subset R ⊆ S via OddCaseAFA.c_odd_free_crude_bound
  have hvz' : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m → ∀ (H' : SimpleGraph (Fin r)) [DecidableRel H'.Adj],
      (∀ v : Fin r, (H'.induce {u | u ≠ v}).Connected) → ¬ H'.IsBipartite →
      (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (SimpleGraph.cycleGraph L).IsContained H') → ∃ v : Fin r, H'.degree v ≤ k := by
    intro r hr1 hr2 H' _ hc hnb hno'; simpa [hdiv] using hvz r hr1 hr2 H' hc hnb hno'
  have he_sub : ∀ R : Finset (Fin m), R ⊆ S → (G.induce (R : Set (Fin m))).edgeFinset.card ≤ k * R.card := by
    intro R hRS
    by_cases hR0 : R.card = 0
    · have hRe : R = ∅ := Finset.card_eq_zero.mp hR0
      have : (G.induce (R : Set (Fin m))).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _; induction e using Sym2.ind with
        | _ a _ => have : a.val ∈ (∅ : Finset (Fin m)) := hRe ▸ a.2; exact Finset.notMem_empty _ this
      omega
    · have hRm : R.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ R
      have hnoR : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (SimpleGraph.cycleGraph L).IsContained (G.induce (R : Set (Fin m))) := by
        intro L hL ho ⟨c⟩
        exact hrem L hL ho ⟨⟨⟨fun i => ⟨(c i).val, by
          have hv := Finset.mem_filter.mp (hRS (c i).2); exact hv.2⟩,
          fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (Subtype.ext (by
            have hv := congrArg Subtype.val h; exact hv))⟩⟩
      have hR_le_S : R.card ≤ S.card := Finset.card_le_card hRS
      have hvzS : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ S.card → ∀ (H' : SimpleGraph (Fin r)) [DecidableRel H'.Adj],
          (∀ v : Fin r, (H'.induce {u | u ≠ v}).Connected) → ¬ H'.IsBipartite →
          (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (SimpleGraph.cycleGraph L).IsContained H') → ∃ v : Fin r, H'.degree v ≤ k :=
        fun r hr1 hr2 H' _ hc hnb hno' => hvz' r hr1 (by omega) H' hc hnb hno'
      have hcb := OddCaseAFA.c_odd_free_crude_bound hk_lo (by omega : S.card ≤ 6 * k) hvzS R.card
        (G.induce (R : Set (Fin m))) (Fintype.card_coe R) (by omega) hR_le_S hnoR
      rw [if_neg (by omega)] at hcb
      have hmul : k * (R.card - 1) ≤ k * R.card := Nat.mul_le_mul_left k (Nat.sub_le _ 1)
      have h4k : 4 * k * (R.card - 1) = 4 * (k * (R.card - 1)) := by ring
      omega
  -- Also e(G[R]) <= R.card * (R.card - 1) / 2 (complete graph bound)
  have he_complete : ∀ R : Finset (Fin m), 2 * (G.induce (R : Set (Fin m))).edgeFinset.card ≤ R.card * (R.card - 1) := by
    intro R
    rw [← OddEdgeSplit.sum_induce_degrees_eq_twice_edges G R]
    calc ∑ v ∈ R, (R.filter (G.Adj v)).card
        ≤ ∑ _v ∈ R, (R.card - 1) := Finset.sum_le_sum (fun v hv => by
          have hsub : R.filter (G.Adj v) ⊆ R.erase v := fun u hu =>
            Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hu).2).symm, (Finset.mem_filter.mp hu).1⟩
          exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem hv]))
      _ = R.card * (R.card - 1) := by simp
  -- Consult decide oracle check2ATuple k L1 L2 = true!
  have hchk := check2ATuple_of_all hk_lo hk_hi (by omega) hL12 (by omega) (by omega) ho1 ho2
  unfold check2ATuple at hchk
  dsimp only at hchk
  have hd1_rw : L1 - (2 * k + 1) = d1 := hd1_def.symm
  have hd2_rw : L2 - (2 * k + 1) = d2 := hd2_def.symm
  simp only [hd1_rw, hd2_rw, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hok0, hokSmall⟩, hokLarge⟩ := hchk
  set Vmax := 8 * k + 1 - L1 - L2
  have hV_le_max : V ≤ Vmax := by omega
  by_cases hV0 : V = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hV0
    have heS0 : eS = 0 := by
      have := he_sub S (Finset.Subset.refl S); rw [show S.card = 0 from hV0] at this; omega
    have hcr10 : cr1 = 0 := by change OddEdgeSplit.crossEdges G S C1 = 0; simp [OddEdgeSplit.crossEdges, hSe]
    have hcr20 : cr2 = 0 := by change OddEdgeSplit.crossEdges G S C2 = 0; simp [OddEdgeSplit.crossEdges, hSe]
    rw [hV0, heS0, hcr10, hcr20]; simp only [add_zero] at *; omega
  · have hVpos : 1 ≤ V := by omega
    have hVmax_ne0 : (Vmax == 0) = false := beq_false_of_ne (by omega)
    rw [hVmax_ne0] at hokSmall; simp only [Bool.false_eq_true, ↓reduceIte] at hokSmall
    by_cases hV_le2k : V ≤ 2 * k
    · set Vhi := min (2 * k) Vmax
      have hV_le_Vhi : V ≤ Vhi := le_min hV_le2k hV_le_max
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hokSmall
      rcases hokSmall with ⟨hA1, hAhi⟩ | ⟨⟨hB1, hBhi⟩, hB3⟩
      · -- Option A: convex quadratic in V on [1, Vhi]
        have hcr1_lin : 8 * cr1 ≤ (if 8 * a0Val L1 d1 ≤ 3 * L1 + 14 then 8 * a0Val L1 d1 else 3 * L1 + 14) * V +
            (if 8 * a0Val L1 d1 ≤ 3 * L1 + 14 then 0 else L1) := by
          split_ifs with ha
          · have h1 : cr1 ≤ V * a0Val L1 d1 := by
              change OddEdgeSplit.crossEdges G S (Finset.univ.image f1) ≤ _
              rw [OddEdgeSplit.crossEdges_image_eq_sum G S f1]
              calc ∑ v ∈ S, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card
                  ≤ ∑ _v ∈ S, a0Val L1 d1 := Finset.sum_le_sum (fun v hv => (hdeg1_out v (hdisj_S1 v hv)).2)
                _ = V * a0Val L1 d1 := by simp [V]
            have := Nat.mul_le_mul_left 8 h1; linarith
          · rw [show cr1 = ∑ v ∈ S, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card from
              OddEdgeSplit.crossEdges_image_eq_sum G S f1]
            have h1 := OddEdgeSplit.cross_sum_of_c1_pair_14 S _ L1
              (fun v hv => (hdeg1_out v (hdisj_S1 v hv)).1)
              (fun u hu v hv huv => OddCycleLibC1.thm_c1_pair_bound_14 (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_pred1
                u v (Set.mem_univ _) (Set.mem_univ _) huv (hdisj_S1 u hu) (hdisj_S1 v hv))
            linarith
        have heS_c := he_complete S
        set c1s := if 8 * a0Val L1 d1 ≤ 3 * L1 + 14 then 8 * a0Val L1 d1 else 3 * L1 + 14
        set c1o := if 8 * a0Val L1 d1 ≤ 3 * L1 + 14 then 0 else L1
        have hV_ok : 24 * (eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 + V * a0Val L2 d2) + 12 * V * (V - 1) +
            3 * (c1s * V + c1o) < 4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + V)) := by
          zify [hVpos] at hA1 hAhi ⊢
          have hq := convex_quad_lt (A := 12)
            (B := 24 * (a0Val L2 d2 : ℤ) - 12 + 3 * (c1s : ℤ) - 24 * (k : ℤ))
            (C := 24 * ((eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 : ℕ) : ℤ) + 3 * (c1o : ℤ) -
                  4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ)))
            (x0 := 1) (x1 := (Vhi : ℤ)) (x := (V : ℤ))
            (by omega) (by exact_mod_cast hVpos) (by exact_mod_cast hV_le_Vhi)
            (by push_cast at hA1 ⊢; linarith only [hA1])
            (by have h1z : (1 : ℤ) ≤ (Vhi : ℤ) := by exact_mod_cast (show 1 ≤ Vhi by omega)
                zify [show 1 ≤ Vhi by omega] at hAhi; push_cast at hAhi ⊢; linarith only [hAhi])
          push_cast at hq ⊢; linarith only [hq]
        rw [mul_assoc 12 V (V - 1)] at hV_ok
        change 2 * eS ≤ V * (V - 1) at heS_c
        omega
      · -- Option B: OddP2SplitV2 on S for 1 <= V <= Vhi
        have hsplit : ∃ H : Finset (Fin m), H ⊆ S ∧
            2 * eS ≤ 2 * (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + 2 * (V - H.card) + H.card ∧
            24 * cr1 ≤ 8 * V * (L1 + if d1 == 2 then 4 else 0) + H.card * (L1 + if d1 == 2 then 10 else 42) + 3 * L1 := by
          by_cases hd2 : d1 = 2
          · simp only [hd2, beq_self_eq_true, ↓reduceIte]
            obtain ⟨H, hHS, _, hedge, hcr⟩ := OddP2SplitV2.p2_edge_cross_split_4 G S S (Finset.Subset.refl S)
              (fun _ _ => Set.mem_univ _) (by omega) f1 (fun _ => Set.mem_univ _) hf1 hdisj_S1 hno_pred1
              (fun v hv => (hdeg1_out v (hdisj_S1 v hv)).1)
            exact ⟨H, hHS, hedge, hcr⟩
          · have hd2b : (d1 == 2) = false := beq_false_of_ne hd2
            rw [hd2b]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hno4 : ¬ (cycleGraph (L1 - 4) ⊑ G.induce (Set.univ : Set (Fin m))) :=
              hno_univ (L1 - 4) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩) (by omega) (by omega)
            obtain ⟨H, hHS, _, hedge, hcr⟩ := OddP2SplitV2.p2_edge_cross_split_d4 G S S (Finset.Subset.refl S)
              (fun _ _ => Set.mem_univ _) (by omega) ho1 f1 (fun _ => Set.mem_univ _) hf1 hdisj_S1 hno_pred1 hno4
              (fun v hv => (hdeg1_out v (hdisj_S1 v hv)).1)
            exact ⟨H, hHS, hedge, hcr⟩
        obtain ⟨H, hHS, hedge, hcr1_sp⟩ := hsplit
        set h := H.card
        have hhV : h ≤ V := Finset.card_le_card hHS
        set c := if d1 == 2 then 4 else 0
        set c2 := if d1 == 2 then 10 else 42
        by_cases hh2 : h ≤ 2
        · have heS_c := he_complete S
          have h1 : h * (L1 + c2) ≤ 2 * (L1 + c2) := Nat.mul_le_mul_right _ hh2
          have hV_ok : 24 * (eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 + V * a0Val L2 d2) + 12 * V * (V - 1) +
              8 * V * (L1 + c) + 2 * (L1 + c2) + 3 * L1 < 4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + V)) := by
            have h0 := hB1.1; have hhi := hBhi.1
            zify [hVpos, show 1 ≤ Vhi by omega] at h0 hhi ⊢
            have hq := convex_quad_lt (A := 12)
              (B := 24 * (a0Val L2 d2 : ℤ) - 12 + 8 * ((L1 + c : ℕ) : ℤ) - 24 * (k : ℤ))
              (C := 24 * ((eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 : ℕ) : ℤ) + 2 * ((L1 + c2 : ℕ) : ℤ) + 3 * (L1 : ℤ) -
                    4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ)))
              (x0 := 1) (x1 := (Vhi : ℤ)) (x := (V : ℤ))
              (by omega) (by exact_mod_cast hVpos) (by exact_mod_cast hV_le_Vhi)
              (by push_cast at h0 ⊢; linarith only [h0])
              (by push_cast at hhi ⊢; linarith only [hhi])
            push_cast at hq ⊢; linarith only [hq]
          rw [mul_assoc 12 V (V - 1)] at hV_ok
          change 2 * eS ≤ V * (V - 1) at heS_c
          omega
        · have hh3 : 3 ≤ h := by omega
          have hV3 : 3 ≤ V := by omega
          have hVhi3 : 3 ≤ Vhi := by omega
          have hB3_ok : (24 * (eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 + 3 * a0Val L2 d2) + 12 * (3 - 3) * (3 - 4) +
              24 * 3 + 8 * 3 * (L1 + c) + 3 * (L1 + c2) + 3 * L1 < 4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + 3)) + 36) ∧
              (24 * (eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 + Vhi * a0Val L2 d2) + 12 * (Vhi - 3) * (Vhi - 4) +
              24 * Vhi + 8 * Vhi * (L1 + c) + 3 * (L1 + c2) + 3 * L1 < 4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + Vhi)) + 36) := by
            rcases hB3 with hlt3 | ⟨h3, hhi3⟩
            · omega
            · exact ⟨h3, hhi3⟩
          -- For fixed V >= 3, f(h) = 12*(V-h)*(V-h-1) + 24*V - 12*h + h*(L1+c2) is convex quadratic in h on [3, V]!
          have heS_h : 2 * eS ≤ (V - h) * (V - h - 1) + 2 * (V - h) + h := by
            have hc := he_complete (S \ H)
            rw [Finset.card_sdiff_of_subset hHS] at hc; dsimp only [V, h]; omega
          have hV_h3 : 24 * (eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 + V * a0Val L2 d2) + 12 * (V - 3) * (V - 4) +
              24 * V + 8 * V * (L1 + c) + 3 * (L1 + c2) + 3 * L1 < 4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + V)) + 36 := by
            have h0 := hB3_ok.1; have hhi := hB3_ok.2
            have hq : ∀ v : ℕ, 3 ≤ v → ((v - 3 : ℕ) : ℤ) * ((v - 4 : ℕ) : ℤ) = ((v : ℤ) - 3) * ((v : ℤ) - 4) := by
              intro v hv; by_cases hv3 : v = 3
              · rw [hv3]; norm_num
              · zify [hv, show 4 ≤ v by omega]
            zify at h0 hhi ⊢
            rw [mul_assoc 12, hq V hV3]; rw [mul_assoc 12, hq Vhi hVhi3] at hhi; rw [mul_assoc 12, hq 3 (le_refl 3)] at h0
            have hqv := convex_quad_lt (A := 12)
              (B := 24 * (a0Val L2 d2 : ℤ) - 84 + 24 + 8 * ((L1 + c : ℕ) : ℤ) - 24 * (k : ℤ))
              (C := 24 * ((eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 : ℕ) : ℤ) + 144 + 3 * ((L1 + c2 : ℕ) : ℤ) + 3 * (L1 : ℤ) -
                    4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ)) - 36)
              (x0 := 3) (x1 := (Vhi : ℤ)) (x := (V : ℤ))
              (by omega) (by exact_mod_cast hV3) (by exact_mod_cast hV_le_Vhi)
              (by push_cast at h0 ⊢; linarith only [h0])
              (by push_cast at hhi ⊢; linarith only [hhi])
            push_cast at hqv ⊢; linarith only [hqv]
          have hV_hV : 24 * (eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 + V * a0Val L2 d2) + 12 * V +
              8 * V * (L1 + c) + V * (L1 + c2) + 3 * L1 < 4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + V)) := by
            have h0 := hB1.2; have hhi := hBhi.2
            zify at h0 hhi ⊢
            have hlin := linear_lt_2A
              (B := 24 * (a0Val L2 d2 : ℤ) + 12 + 8 * ((L1 + c : ℕ) : ℤ) + ((L1 + c2 : ℕ) : ℤ) - 24 * (k : ℤ))
              (C := 24 * ((eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 : ℕ) : ℤ) + 3 * (L1 : ℤ) -
                    4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ)))
              (x0 := 1) (x1 := (Vhi : ℤ)) (x := (V : ℤ))
              (by exact_mod_cast hVpos) (by exact_mod_cast hV_le_Vhi)
              (by push_cast at h0 ⊢; linarith only [h0])
              (by push_cast at hhi ⊢; linarith only [hhi])
            push_cast at hlin ⊢; linarith only [hlin]
          have hquad_h : 24 * (eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 + V * a0Val L2 d2) +
              12 * (V - h) * (V - h - 1) + 24 * (V - h) + 12 * h + 8 * V * (L1 + c) + h * (L1 + c2) + 3 * L1 <
              4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + V)) := by
            have hq : ∀ u : ℕ, u ≤ V → ((V - u : ℕ) : ℤ) * ((V - u - 1 : ℕ) : ℤ) = ((V : ℤ) - (u : ℤ)) * ((V : ℤ) - (u : ℤ) - 1) := by
              intro u hu; by_cases huv : u = V
              · subst huv; simp
              · zify [hu, show 1 ≤ V - u by omega]
            have hq_h : (12 : ℤ) * ((V - h : ℕ) : ℤ) * ((V - h - 1 : ℕ) : ℤ) =
                12 * ((V : ℤ) - (h : ℤ)) * ((V : ℤ) - (h : ℤ) - 1) := by
              rw [mul_assoc, hq h hhV, mul_assoc]
            zify at hV_h3 hV_hV ⊢
            rw [hq_h, Nat.cast_sub hhV]
            have hq3 := hq 3 hV3
            have hqh := convex_quad_lt (A := 12)
              (B := -24 * (V : ℤ) + ((L1 + c2 : ℕ) : ℤ))
              (C := 24 * ((eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 + V * a0Val L2 d2 : ℕ) : ℤ) +
                    12 * (V : ℤ) * (V : ℤ) + 12 * (V : ℤ) + 8 * (V : ℤ) * ((L1 + c : ℕ) : ℤ) + 3 * (L1 : ℤ) -
                    4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ)))
              (x0 := 3) (x1 := (V : ℤ)) (x := (h : ℤ))
              (by omega) (by exact_mod_cast hh3) (by exact_mod_cast hhV)
              (by have h34 : ((V - 3 : ℕ) : ℤ) * ((V - 4 : ℕ) : ℤ) = ((V : ℤ) - 3) * ((V : ℤ) - 4) := by
                    by_cases hv3 : V = 3
                    · rw [hv3]; norm_num
                    · zify [hV3, show 4 ≤ V by omega]
                  rw [mul_assoc 12, h34] at hV_h3; push_cast at hV_h3 ⊢; linarith only [hV_h3])
              (by push_cast at hV_hV ⊢; linarith only [hV_hV])
            push_cast at hqh ⊢; linarith only [hqh]
          rw [mul_assoc 12 (V - h) (V - h - 1)] at hquad_h
          change 2 * eS ≤ (V - h) * (V - h - 1) + 2 * (V - h) + h at heS_h
          omega
    · -- 2 * k <= V <= Vmax: LINEAR in V!
      have hV_ge2k : 2 * k ≤ V := by omega
      have hnot_lt2k : ¬ (Vmax < 2 * k) := by omega
      rw [if_neg hnot_lt2k] at hokLarge
      simp only [Bool.and_eq_true] at hokLarge
      obtain ⟨hL0, hL1⟩ := hokLarge
      by_cases hd6 : d1 ≤ 6
      · rw [if_pos hd6] at hL0 hL1
        simp only [decide_eq_true_eq] at hL0 hL1
        have hsplit : ∃ H : Finset (Fin m), H ⊆ S ∧
            2 * eS ≤ 2 * (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + 2 * (V - H.card) + H.card ∧
            24 * cr1 ≤ 8 * V * (L1 + if d1 == 2 then 4 else 0) + H.card * (L1 + if d1 == 2 then 10 else 42) + 3 * L1 := by
          by_cases hd2 : d1 = 2
          · simp only [hd2, beq_self_eq_true, ↓reduceIte]
            obtain ⟨H, hHS, _, hedge, hcr⟩ := OddP2SplitV2.p2_edge_cross_split_4 G S S (Finset.Subset.refl S)
              (fun _ _ => Set.mem_univ _) (by omega) f1 (fun _ => Set.mem_univ _) hf1 hdisj_S1 hno_pred1
              (fun v hv => (hdeg1_out v (hdisj_S1 v hv)).1)
            exact ⟨H, hHS, hedge, hcr⟩
          · have hd2b : (d1 == 2) = false := beq_false_of_ne hd2
            rw [hd2b]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hno4 : ¬ (cycleGraph (L1 - 4) ⊑ G.induce (Set.univ : Set (Fin m))) :=
              hno_univ (L1 - 4) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩) (by omega) (by omega)
            obtain ⟨H, hHS, _, hedge, hcr⟩ := OddP2SplitV2.p2_edge_cross_split_d4 G S S (Finset.Subset.refl S)
              (fun _ _ => Set.mem_univ _) (by omega) ho1 f1 (fun _ => Set.mem_univ _) hf1 hdisj_S1 hno_pred1 hno4
              (fun v hv => (hdeg1_out v (hdisj_S1 v hv)).1)
            exact ⟨H, hHS, hedge, hcr⟩
        obtain ⟨H, hHS, hedge, hcr1_sp⟩ := hsplit
        set h := H.card
        have hhV : h ≤ V := Finset.card_le_card hHS
        set cN := if d1 == 2 then 4 else 0
        set c2N := if d1 == 2 then 10 else 42
        have hc_eq : (if d1 == 2 then (4 : ℤ) else 0) = (cN : ℤ) := by dsimp only [cN]; split_ifs <;> rfl
        have hc2_eq : (if d1 == 2 then (10 : ℤ) else 42) = (c2N : ℤ) := by dsimp only [c2N]; split_ifs <;> rfl
        rw [hc_eq, hc2_eq] at hL0 hL1
        by_cases hh4 : h ≤ 4
        · have heS_k := he_sub S (Finset.Subset.refl S)
          have h1 : h * (L1 + c2N) ≤ 4 * (L1 + c2N) := Nat.mul_le_mul_right _ hh4
          have hV_ok := linear_lt_2A
            (B := 24 * (a0Val L2 d2 : ℤ) + 24 * (k : ℤ) + 8 * ((L1 : ℤ) + (cN : ℤ)) - 24 * (k : ℤ))
            (C := 24 * ((eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 : ℕ) : ℤ) +
                  4 * ((L1 : ℤ) + (c2N : ℤ)) + 3 * (L1 : ℤ) -
                  4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ)))
            (x0 := ((2 * k : ℕ) : ℤ)) (x1 := (Vmax : ℤ)) (x := (V : ℤ))
            (by exact_mod_cast hV_ge2k) (by exact_mod_cast hV_le_max)
            (by have h0 := hL0.1; push_cast at h0 ⊢; linarith only [h0])
            (by have h1' := hL1.1; push_cast at h1' ⊢; linarith only [h1'])
          zify at heC1 heC2 hcr12_le hcr2_le heS_k hcr1_sp h1 ⊢
          push_cast at hV_ok ⊢; linarith only [heC1, heC2, hcr12_le, hcr2_le, heS_k, hcr1_sp, h1, hV_ok]
        · have hh5 : 5 ≤ h := by omega
          have heSH := he_sub (S \ H) Finset.sdiff_subset
          rw [Finset.card_sdiff_of_subset hHS] at heSH
          change (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ k * (V - h) at heSH
          have hslope : ((L1 : ℤ) + (c2N : ℤ)) - 12 * (2 * (k : ℤ) + 1) ≤ 0 := by
            have : c2N ≤ 42 := by dsimp only [c2N]; split_ifs <;> omega
            omega
          have hmul5 : (h : ℤ) * (((L1 : ℤ) + (c2N : ℤ)) - 12 * (2 * (k : ℤ) + 1)) ≤
              5 * (((L1 : ℤ) + (c2N : ℤ)) - 12 * (2 * (k : ℤ) + 1)) := by
            have h5z : (5 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh5
            nlinarith only [h5z, hslope]
          have hV_ok := linear_lt_2A
            (B := 24 * (a0Val L2 d2 : ℤ) + 24 * (k : ℤ) + 24 + 8 * ((L1 : ℤ) + (cN : ℤ)) - 24 * (k : ℤ))
            (C := 24 * ((eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 : ℕ) : ℤ) +
                  5 * (((L1 : ℤ) + (c2N : ℤ)) - 12 * (2 * (k : ℤ) + 1)) + 3 * (L1 : ℤ) -
                  4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ)))
            (x0 := ((2 * k : ℕ) : ℤ)) (x1 := (Vmax : ℤ)) (x := (V : ℤ))
            (by exact_mod_cast hV_ge2k) (by exact_mod_cast hV_le_max)
            (by have h0 := hL0.2; push_cast at h0 ⊢; linarith only [h0])
            (by have h1' := hL1.2; push_cast at h1' ⊢; linarith only [h1'])
          zify [hhV] at heC1 heC2 hcr12_le hcr2_le hedge heSH hcr1_sp ⊢
          have heS_z : 24 * (eS : ℤ) ≤ 24 * (k : ℤ) * (V : ℤ) + 24 * (V : ℤ) - 12 * (2 * (k : ℤ) + 1) * (h : ℤ) := by
            nlinarith only [hedge, heSH]
          push_cast at hV_ok ⊢; linarith only [heC1, heC2, hcr12_le, hcr2_le, heS_z, hcr1_sp, hmul5, hV_ok]
      · rw [if_neg hd6] at hL0 hL1
        simp only [decide_eq_true_eq] at hL0 hL1
        have heS_k := he_sub S (Finset.Subset.refl S)
        have hcr1_le : cr1 ≤ V * a0Val L1 d1 := by
          change OddEdgeSplit.crossEdges G S (Finset.univ.image f1) ≤ _
          rw [OddEdgeSplit.crossEdges_image_eq_sum G S f1]
          calc ∑ v ∈ S, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card
              ≤ ∑ _v ∈ S, a0Val L1 d1 := Finset.sum_le_sum (fun v hv => (hdeg1_out v (hdisj_S1 v hv)).2)
            _ = V * a0Val L1 d1 := by simp [V]
        have hV_ok := linear_lt_2A
          (B := 24 * (a0Val L2 d2 : ℤ) + 24 * (k : ℤ) + 24 * (a0Val L1 d1 : ℤ) - 24 * (k : ℤ))
          (C := 24 * ((eOVal k L1 + eOVal k L2 + cr12Val2A L1 L2 d1 : ℕ) : ℤ) -
                4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ)))
          (x0 := ((2 * k : ℕ) : ℤ)) (x1 := (Vmax : ℤ)) (x := (V : ℤ))
          (by exact_mod_cast hV_ge2k) (by exact_mod_cast hV_le_max)
          (by push_cast at hL0 ⊢; linarith only [hL0])
          (by push_cast at hL1 ⊢; linarith only [hL1])
        zify at heC1 heC2 hcr12_le hcr2_le heS_k hcr1_le ⊢
        push_cast at hV_ok ⊢; linarith only [heC1, heC2, hcr12_le, hcr2_le, heS_k, hcr1_le, hV_ok]

end OddProof2A11

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := OddProof2A11.solve_2A_11_63
