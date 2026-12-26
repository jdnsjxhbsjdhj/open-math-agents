import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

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



/-!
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

namespace OddCaseAR2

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
                push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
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

/-- Peeling any disjoint pair `(X, Y)` at threshold `t >= 1` produces EITHER:
- a `t`-AsymDFLY core `(A, B) ⊆ (X, Y)` (with `a <= b`) and `2*e(X,Y) <= |X||Y| + a*b + |X| + |Y|`, OR
- no `t`-core and `2*e(X,Y) <= min(|X|,|Y|)*max(|X|,|Y|) + (t - 1)*max(|X|,|Y|) + |X| + |Y|`. -/
private lemma dfly_bip_peel_dichotomy {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) :
    ∀ (s : ℕ) (X Y : Finset V), X.card + Y.card ≤ s → Disjoint X Y →
      (2 * (∑ x ∈ X, (Y.filter (G.Adj x)).card) ≤
        min X.card Y.card * max X.card Y.card + (t - 1) * max X.card Y.card + X.card + Y.card) ∨
      (∃ A B : Finset V, ((A ⊆ X ∧ B ⊆ Y) ∨ (A ⊆ Y ∧ B ⊆ X)) ∧
        Disjoint A B ∧ t ≤ A.card ∧ A.card ≤ B.card ∧
        (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) ∧
        (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) ∧
        2 * (∑ x ∈ X, (Y.filter (G.Adj x)).card) ≤ X.card * Y.card + A.card * B.card + X.card + Y.card) := by
  intro s
  induction s with
  | zero =>
    intro X Y hs _
    left; have hX : X = ∅ := Finset.card_eq_zero.mp (by omega); subst hX; simp
  | succ s ih =>
    intro X Y hs hdisj
    suffices hle : ∀ (P Q : Finset V), P.card + Q.card ≤ s + 1 → Disjoint P Q → P.card ≤ Q.card →
        (2 * (∑ x ∈ P, (Q.filter (G.Adj x)).card) ≤
          P.card * Q.card + (t - 1) * Q.card + P.card + Q.card) ∨
        (∃ A B : Finset V, ((A ⊆ P ∧ B ⊆ Q) ∨ (A ⊆ Q ∧ B ⊆ P)) ∧
          Disjoint A B ∧ t ≤ A.card ∧ A.card ≤ B.card ∧
          (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) ∧
          (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) ∧
          2 * (∑ x ∈ P, (Q.filter (G.Adj x)).card) ≤ P.card * Q.card + A.card * B.card + P.card + Q.card) by
      by_cases hXY : X.card ≤ Y.card
      · rcases hle X Y hs hdisj hXY with h1 | h2
        · left; rw [min_eq_left hXY, max_eq_right hXY]; exact h1
        · right; exact h2
      · rcases hle Y X (by omega) hdisj.symm (by omega) with h1 | ⟨A, B, hsub, hd, hA, hAB, hdA, hdB, hbd⟩
        · left; rw [min_eq_right (by omega), max_eq_left (by omega), bip_edge_sum_symm]; omega
        · right
          refine ⟨A, B, hsub.symm, hd, hA, hAB, hdA, hdB, ?_⟩
          rw [bip_edge_sum_symm, mul_comm X.card Y.card]; omega
    intro P Q hsPQ hdisjPQ hPQ
    by_cases hPt : P.card < t
    · left
      have htriv : ∑ x ∈ P, (Q.filter (G.Adj x)).card ≤ P.card * Q.card := by
        calc ∑ x ∈ P, (Q.filter (G.Adj x)).card
            ≤ ∑ _x ∈ P, Q.card := Finset.sum_le_sum (fun x _ => Finset.card_filter_le _ _)
          _ = P.card * Q.card := by rw [Finset.sum_const, smul_eq_mul]
      have hmul : P.card * Q.card ≤ (t - 1) * Q.card := Nat.mul_le_mul_right _ (by omega)
      omega
    · by_cases hcore : (∀ x ∈ P, (Q.card + 1) / 2 + 1 ≤ (Q.filter (G.Adj x)).card) ∧
                       (∀ y ∈ Q, (P.card + 1) / 2 + 1 ≤ (P.filter (G.Adj y)).card)
      · right
        have htriv : ∑ x ∈ P, (Q.filter (G.Adj x)).card ≤ P.card * Q.card := by
          calc ∑ x ∈ P, (Q.filter (G.Adj x)).card
              ≤ ∑ _x ∈ P, Q.card := Finset.sum_le_sum (fun x _ => Finset.card_filter_le _ _)
            _ = P.card * Q.card := by rw [Finset.sum_const, smul_eq_mul]
        exact ⟨P, Q, Or.inl ⟨Subset.rfl, Subset.rfl⟩, hdisjPQ, by omega, hPQ, hcore.1, hcore.2, by omega⟩
      · have hfail : (∃ x ∈ P, (Q.filter (G.Adj x)).card ≤ (Q.card + 1) / 2) ∨
            (∃ y ∈ Q, (P.filter (G.Adj y)).card ≤ (P.card + 1) / 2) := by
          by_contra hboth; push Not at hboth
          exact hcore ⟨fun x hx => by have := hboth.1 x hx; omega,
                       fun y hy => by have := hboth.2 y hy; omega⟩
        rcases hfail with ⟨x, hxP, hdegx⟩ | ⟨y, hyQ, hdegy⟩
        · let P' := P.erase x
          have hP'c : P'.card = P.card - 1 := Finset.card_erase_of_mem hxP
          have hdisj' : Disjoint P' Q := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisjPQ
          have hsplit : ∑ u ∈ P, (Q.filter (G.Adj u)).card =
              (Q.filter (G.Adj x)).card + ∑ u ∈ P', (Q.filter (G.Adj u)).card :=
            (Finset.add_sum_erase P (fun u => (Q.filter (G.Adj u)).card) hxP).symm
          have hmul : (P.card - 1) * Q.card + Q.card = P.card * Q.card := by
            cases hPc : P.card with
            | zero => omega
            | succ m => simp [Nat.succ_mul]
          rcases ih P' Q (by omega) hdisj' with hno | ⟨A, B, hsub, hd, hA, hAB, hdA, hdB, hbd⟩
          · left
            rw [min_eq_left (by omega), max_eq_right (by omega), hP'c] at hno
            rw [hsplit]; omega
          · right
            refine ⟨A, B, ?_, hd, hA, hAB, hdA, hdB, ?_⟩
            · rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1.trans (Finset.erase_subset _ _), h2⟩
              · exact Or.inr ⟨h1, h2.trans (Finset.erase_subset _ _)⟩
            · rw [hP'c] at hbd; rw [hsplit]; omega
        · let Q' := Q.erase y
          have hQ'c : Q'.card = Q.card - 1 := Finset.card_erase_of_mem hyQ
          have hdisj' : Disjoint P Q' := Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdisjPQ
          have hsplit : ∑ u ∈ P, (Q.filter (G.Adj u)).card =
              (P.filter (G.Adj y)).card + ∑ u ∈ P, (Q'.filter (G.Adj u)).card := by
            rw [bip_edge_sum_symm G P Q, bip_edge_sum_symm G P Q']
            exact (Finset.add_sum_erase Q (fun v => (P.filter (G.Adj v)).card) hyQ).symm
          rcases ih P Q' (by omega) hdisj' with hno | ⟨A, B, hsub, hd, hA, hAB, hdA, hdB, hbd⟩
          · left
            rw [hsplit]
            by_cases hlt : P.card < Q.card
            · rw [min_eq_left (by omega), max_eq_right (by omega), hQ'c] at hno
              have h1 : P.card * (Q.card - 1) + P.card = P.card * Q.card := by
                cases hQc : Q.card with
                | zero => omega
                | succ m => simp [Nat.mul_succ]
              have h2 : (t - 1) * (Q.card - 1) ≤ (t - 1) * Q.card := Nat.mul_le_mul_left _ (by omega)
              omega
            · have heq : P.card = Q.card := by omega
              rw [min_eq_right (by omega), max_eq_left (by omega), hQ'c] at hno
              rw [heq] at hno hdegy ⊢
              have h1 : (Q.card - 1) * Q.card + Q.card = Q.card * Q.card := by
                cases hQc : Q.card with
                | zero => omega
                | succ m => simp [Nat.succ_mul]
              omega
          · right
            refine ⟨A, B, ?_, hd, hA, hAB, hdA, hdB, ?_⟩
            · rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2.trans (Finset.erase_subset _ _)⟩
              · exact Or.inr ⟨h1.trans (Finset.erase_subset _ _), h2⟩
            · rw [hQ'c] at hbd; rw [hsplit]
              have h1 : P.card * (Q.card - 1) + P.card = P.card * Q.card := by
                cases hQc : Q.card with
                | zero => omega
                | succ m => simp [Nat.mul_succ]
              omega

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
    (hr12 : r1 + r2 ≤ r + 1) (hr1 : a + b ≤ r1) (hr2 : 1 ≤ r2) (h1r : r1 ≤ r)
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
          push_cast [Nat.cast_sub hr1]; ring
        exact_mod_cast (show (r1 * r1 : ℤ) ≤ ((a + b) * (a + b) + 8 * k * (r1 - (a + b)) : ℤ) by linarith)
      have hadd : 8 * k * (r1 - (a + b)) + 8 * k * (r2 - 1) ≤ 8 * k * (r - (a + b)) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      omega
  · right
    have hadd : 8 * k * (r1 - (a + b)) + 8 * k * (r2 - 1) ≤ 8 * k * (r - (a + b)) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega

/-! ### Part 3: Regime `1B` Dichotomy (`t_core = k + 1`, `1 <= r <= 6*k - 14`) -/

private lemma r1B_bip_alg_lo (k a b : ℤ) (hk : 5 ≤ k)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * k + 1) (hsum : a + b ≤ 4 * k + 1) :
    a * b + k * b + a + b ≤ 2 * k * (a + b - 1) := by
  have h1 : 0 ≤ (b - a) * (4 * k + 1 - (a + b)) := by nlinarith
  have h2 : 0 ≤ (a - 1) * (3 * k + 1 - b) := by nlinarith
  nlinarith [sq_nonneg (a - 2 * k), sq_nonneg (b - a)]

private lemma r1B_bip_alg_hi (k a b : ℤ) (hk : 5 ≤ k)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * k + 1) :
    a * b + k * b + a + b ≤ 2 * k * (a + b - 1) + 12 * k := by
  have h1 : 0 ≤ (3 * k + 1 - b) * (3 * k + 1 - a) := by nlinarith
  have h2 : 0 ≤ (a - 1) * (b - a) := by nlinarith
  nlinarith [sq_nonneg (b - a)]

/-- Regime `1B` Dichotomy (`1 <= r <= 6*k - 14`, `k >= 250`):
Either `e(H) <= k*(r - 1) + (if 4*k + 2 <= r then 6*k else 0)`, OR `H` contains a `(k+1)`-AsymDFLY
core `(A, B)` (`k+1 <= a <= b <= 3*k+1`) with
`8*e(H) <= r^2 + 4*a*b + 4*r` OR `8*e(H) <= (a+b)^2 + 4*a*b + 8*k*(r - a - b) + 4*r`. -/
theorem c_odd_free_dfly_1B {k m_max : ℕ} (hk : 5 ≤ k) (hm_max : m_max ≤ 6 * k - 14)
    (hvz : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m_max →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
        ∃ v : Fin r, H.degree v ≤ k) :
    ∀ (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      Fintype.card V = r → 1 ≤ r → r ≤ m_max →
      (∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ 3 * k + 1) →
      (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
      (H.edgeFinset.card ≤ k * (r - 1) + if 4 * k + 2 ≤ r then 6 * k else 0) ∨
      (∃ A B : Finset V, Disjoint A B ∧ k + 1 ≤ A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
        (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
        (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
        (8 * H.edgeFinset.card ≤ r * r + 4 * A.card * B.card + 4 * r ∨
         8 * H.edgeFinset.card ≤ (A.card + B.card) * (A.card + B.card) + 4 * A.card * B.card +
           8 * k * (r - (A.card + B.card)) + 4 * r)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro V _ _ H _ hr h1 hrhi hind hno
    by_cases hr1 : r = 1
    · left
      have he0 : H.edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he; induction e using Sym2.ind with
        | _ a b =>
          have hadj := SimpleGraph.mem_edgeFinset.mp he
          have : a = b := Fintype.card_le_one_iff.mp (by omega) a b
          subst this; exact H.loopless.irrefl a hadj
      omega
    · have hr2 : 2 ≤ Fintype.card V := by omega
      have hind_sub : ∀ (U : Set V),
          (∀ S : Finset ↑U, (∀ u ∈ S, ∀ v ∈ S, ¬ (H.induce U).Adj u v) → S.card ≤ 3 * k + 1) ∧
          (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H.induce U)) := by
        intro U; refine ⟨fun S hS => ?_, fun L hL ho hc => hno L hL ho (copy_induce_to_graph hc)⟩
        simpa using hind (S.map ⟨Subtype.val, Subtype.val_injective⟩) (by
          intro u hu v hv
          obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
          exact hS u' hu' v' hv')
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
        have hsA := hind_sub (A : Set V); have hsB := hind_sub (B : Set V)
        have hihA := ih A.card (by omega) (H.induce (A : Set V)) (Fintype.card_coe A) hA1 (by omega) hsA.1 hsA.2
        have hihB := ih B.card (by omega) (H.induce (B : Set V)) (Fintype.card_coe B) hB1 (by omega) hsB.1 hsB.2
        rcases hihA with hA_ok | ⟨A0, B0, hd0, hA0, hAB0, hB0hi, hdA0, hdB0, hbd0⟩
        · rcases hihB with hB_ok | ⟨A0, B0, hd0, hA0, hAB0, hB0hi, hdA0, hdB0, hbd0⟩
          · left
            have hmul : k * (A.card - 1) + k * (B.card - 1) ≤ k * (r - 1) := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k (by omega)
            split_ifs at hA_ok hB_ok ⊢ <;> omega
          · right
            have hAB0_le : A0.card + B0.card ≤ B.card := by
              have h1 := Finset.card_union_of_disjoint hd0
              have hle : (A0 ∪ B0).card ≤ B.card := by simpa using Finset.card_le_univ (A0 ∪ B0)
              omega
            have hA_small : A.card ≤ 4 * k - 2 := by omega
            have hcrA := c_odd_free_crude_bound hk (by omega : m_max ≤ 6 * k) hvz A.card
              (H.induce (A : Set V)) (Fintype.card_coe A) hA1 (by omega) hsA.2
            rw [if_neg (by omega)] at hcrA
            obtain ⟨hd', hcA', hcB', hdA', hdB'⟩ := lift_dfly_core hd0 hdA0 hdB0
            have hcomb := combine_subB_linear k r B.card A.card A0.card B0.card
              (H.induce (B : Set V)).edgeFinset.card (H.induce (A : Set V)).edgeFinset.card
              (by omega) hAB0_le hA1 (by omega) hbd0 (by nlinarith)
            refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
            rw [hcA', hcB', heq, add_comm]; exact hcomb
        · right
          clear hihB
          have hAB0_le : A0.card + B0.card ≤ A.card := by
            have h1 := Finset.card_union_of_disjoint hd0
            have hle : (A0 ∪ B0).card ≤ A.card := by simpa using Finset.card_le_univ (A0 ∪ B0)
            omega
          have hB_small : B.card ≤ 4 * k - 2 := by omega
          have hcrB := c_odd_free_crude_bound hk (by omega : m_max ≤ 6 * k) hvz B.card
            (H.induce (B : Set V)) (Fintype.card_coe B) hB1 (by omega) hsB.2
          rw [if_neg (by omega)] at hcrB
          obtain ⟨hd', hcA', hcB', hdA', hdB'⟩ := lift_dfly_core hd0 hdA0 hdB0
          have hcomb := combine_subB_linear k r A.card B.card A0.card B0.card
            (H.induce (A : Set V)).edgeFinset.card (H.induce (B : Set V)).edgeFinset.card
            (by omega) hAB0_le hB1 (by omega) hbd0 (by nlinarith)
          refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
          rw [hcA', hcB', heq]; exact hcomb
      · -- Cut-vertex
        have hsum_ab : A.card + B.card = r + 1 := by
          have := Finset.card_union_add_card_inter A B
          rw [hcov, hinter, Finset.card_univ, Finset.card_singleton] at this; omega
        have heq := GraphLib.card_edgeFinset_split H A B hcov (by rw [hinter]; simp)
          (fun x hx y hy hxB hyA => hno_cross x hx y hy
            (fun h => hxB (by have := Finset.mem_singleton.mpr h; rw [← hinter] at this; exact (Finset.mem_inter.mp this).2))
            (fun h => hyA (by have := Finset.mem_singleton.mpr h; rw [← hinter] at this; exact (Finset.mem_inter.mp this).1)))
        have hsA := hind_sub (A : Set V); have hsB := hind_sub (B : Set V)
        have hihA := ih A.card (by omega) (H.induce (A : Set V)) (Fintype.card_coe A) (by omega) (by omega) hsA.1 hsA.2
        have hihB := ih B.card (by omega) (H.induce (B : Set V)) (Fintype.card_coe B) (by omega) (by omega) hsB.1 hsB.2
        rcases hihA with hA_ok | ⟨A0, B0, hd0, hA0, hAB0, hB0hi, hdA0, hdB0, hbd0⟩
        · rcases hihB with hB_ok | ⟨A0, B0, hd0, hA0, hAB0, hB0hi, hdA0, hdB0, hbd0⟩
          · left
            have hmul : k * (A.card - 1) + k * (B.card - 1) = k * (r - 1) := by
              rw [← Nat.mul_add]; congr 1; omega
            split_ifs at hA_ok hB_ok ⊢ <;> omega
          · right
            have hAB0_le : A0.card + B0.card ≤ B.card := by
              have h1 := Finset.card_union_of_disjoint hd0
              have hle : (A0 ∪ B0).card ≤ B.card := by simpa using Finset.card_le_univ (A0 ∪ B0)
              omega
            have hA_small : A.card ≤ 4 * k - 2 := by omega
            have hcrA := c_odd_free_crude_bound hk (by omega : m_max ≤ 6 * k) hvz A.card
              (H.induce (A : Set V)) (Fintype.card_coe A) (by omega) (by omega) hsA.2
            rw [if_neg (by omega)] at hcrA
            obtain ⟨hd', hcA', hcB', hdA', hdB'⟩ := lift_dfly_core hd0 hdA0 hdB0
            have hcomb := combine_subB_linear k r B.card A.card A0.card B0.card
              (H.induce (B : Set V)).edgeFinset.card (H.induce (A : Set V)).edgeFinset.card
              (by omega) hAB0_le (by omega) (by omega) hbd0 (by nlinarith)
            refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
            rw [hcA', hcB', heq, add_comm]; exact hcomb
        · right
          clear hihB
          have hAB0_le : A0.card + B0.card ≤ A.card := by
            have h1 := Finset.card_union_of_disjoint hd0
            have hle : (A0 ∪ B0).card ≤ A.card := by simpa using Finset.card_le_univ (A0 ∪ B0)
            omega
          have hB_small : B.card ≤ 4 * k - 2 := by omega
          have hcrB := c_odd_free_crude_bound hk (by omega : m_max ≤ 6 * k) hvz B.card
            (H.induce (B : Set V)) (Fintype.card_coe B) (by omega) (by omega) hsB.2
          rw [if_neg (by omega)] at hcrB
          obtain ⟨hd', hcA', hcB', hdA', hdB'⟩ := lift_dfly_core hd0 hdA0 hdB0
          have hcomb := combine_subB_linear k r A.card B.card A0.card B0.card
            (H.induce (A : Set V)).edgeFinset.card (H.induce (B : Set V)).edgeFinset.card
            (by omega) hAB0_le (by omega) (by omega) hbd0 (by nlinarith)
          refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
          rw [hcA', hcB', heq]; exact hcomb
      · -- K_2
        left
        have hr_eq2 : r = 2 := by omega
        have he_le : H.edgeFinset.card ≤ 1 := by
          have hsum := H.sum_degrees_eq_twice_card_edges
          have hle : ∑ v : V, H.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
            Finset.sum_le_sum (fun v _ => by have := H.degree_lt_card_verts v; omega)
          rw [Finset.sum_const, Finset.card_univ, hcard2, smul_eq_mul] at hle; omega
        subst hr_eq2; simp only [show (2 : ℕ) - 1 = 1 by omega, mul_one]; omega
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
          have hX_ind : X.card ≤ 3 * k + 1 := hind X (fun u hu v hv hadj => by
            have hne := c.valid hadj
            rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2] at hne; exact hne rfl)
          have hY_ind : Y.card ≤ 3 * k + 1 := hind Y (fun u hu v hv hadj => by
            have hne := c.valid hadj
            rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2] at hne; exact hne rfl)
          have he_eq : H.edgeFinset.card = ∑ x ∈ X, (Y.filter (H.Adj x)).card := bip_card_edgeFinset_eq H c
          rcases dfly_bip_peel_dichotomy H (by omega : 1 ≤ k + 1) (X.card + Y.card) X Y (le_refl _) hdisj with
            hno_core | ⟨A0, B0, hsub0, hd0, hA0, hAB0, hdA0, hdB0, hbd0⟩
          · left
            rw [← he_eq] at hno_core
            let a := min X.card Y.card
            let b := max X.card Y.card
            have hab : a ≤ b := min_le_max
            have hab_sum : a + b = r := by dsimp only [a, b]; omega
            have hb_hi : b ≤ 3 * k + 1 := by dsimp only [b]; omega
            by_cases ha0 : a = 0
            · have he0 : H.edgeFinset.card = 0 := by
                rw [he_eq]
                rcases le_total X.card Y.card with hXY | hYX
                · have hX0 : X = ∅ := Finset.card_eq_zero.mp (by dsimp only [a] at ha0; omega)
                  rw [hX0]; simp
                · have hY0 : Y = ∅ := Finset.card_eq_zero.mp (by dsimp only [a] at ha0; omega)
                  rw [hY0]; simp
              omega
            · have hdfly' : 2 * H.edgeFinset.card ≤ a * b + k * b + a + b := by
                have h1 : k + 1 - 1 = k := by omega
                rw [h1] at hno_core
                dsimp only [a, b] at hab_sum ⊢
                have : min X.card Y.card + max X.card Y.card = X.card + Y.card := by omega
                omega
              split_ifs with hbig
              · have halg := r1B_bip_alg_hi (k : ℤ) (a : ℤ) (b : ℤ) (by omega) (by omega) (by omega) (by omega)
                have hcast_nat : 2 * H.edgeFinset.card ≤ 2 * k * (r - 1) + 12 * k := by
                  have h1 : (2 * H.edgeFinset.card : ℤ) ≤ (a : ℤ) * (b : ℤ) + (k : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) := by
                    exact_mod_cast hdfly'
                  have h2 : (a : ℤ) + (b : ℤ) = (r : ℤ) := by exact_mod_cast hab_sum
                  rw [h2] at halg
                  have h4 : (2 * k * (r - 1) + 12 * k : ℤ) = 2 * (k : ℤ) * ((r : ℤ) - 1) + 12 * (k : ℤ) := by
                    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
                  exact_mod_cast (show (2 * H.edgeFinset.card : ℤ) ≤ (2 * k * (r - 1) + 12 * k : ℤ) by linarith)
                have h2kr : 2 * k * (r - 1) = 2 * (k * (r - 1)) := by ring
                omega
              · have halg := r1B_bip_alg_lo (k : ℤ) (a : ℤ) (b : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
                have hcast_nat : 2 * H.edgeFinset.card ≤ 2 * k * (r - 1) := by
                  have h1 : (2 * H.edgeFinset.card : ℤ) ≤ (a : ℤ) * (b : ℤ) + (k : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) := by
                    exact_mod_cast hdfly'
                  have h2 : (a : ℤ) + (b : ℤ) = (r : ℤ) := by exact_mod_cast hab_sum
                  rw [h2] at halg
                  have h4 : (2 * k * (r - 1) : ℤ) = 2 * (k : ℤ) * ((r : ℤ) - 1) := by
                    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
                  exact_mod_cast (show (2 * H.edgeFinset.card : ℤ) ≤ (2 * k * (r - 1) : ℤ) by linarith)
                have h2kr : 2 * k * (r - 1) = 2 * (k * (r - 1)) := by ring
                omega
          · right
            rw [← he_eq] at hbd0
            have hB0hi : B0.card ≤ 3 * k + 1 := by
              rcases hsub0 with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact (Finset.card_le_card h2).trans hY_ind
              · exact (Finset.card_le_card h2).trans hX_ind
            have h4xy : 4 * (X.card * Y.card) ≤ r * r := by
              have : (4 * (X.card * Y.card) : ℤ) ≤ (r : ℤ) * (r : ℤ) := by
                have hsumz : (X.card : ℤ) + (Y.card : ℤ) = (r : ℤ) := by exact_mod_cast hXY_sum
                nlinarith [sq_nonneg ((X.card : ℤ) - (Y.card : ℤ))]
              exact_mod_cast this
            have h4ab : 4 * A0.card * B0.card = 4 * (A0.card * B0.card) := by ring
            refine ⟨A0, B0, hd0, hA0, hAB0, hB0hi, hdA0, hdB0, Or.inl (by omega)⟩
        · -- Non-bipartite 2-connected
          by_cases hr_lo : r ≤ 2 * k
          · left
            have hsum := H.sum_degrees_eq_twice_card_edges
            have hle : ∑ v : V, H.degree v ≤ r * (r - 1) := by
              calc ∑ v : V, H.degree v ≤ ∑ _v : V, (r - 1) :=
                    Finset.sum_le_sum (fun v _ => by have := H.degree_lt_card_verts v; omega)
                _ = r * (r - 1) := by rw [Finset.sum_const, Finset.card_univ, hr, smul_eq_mul]
            have hmul : r * (r - 1) ≤ (2 * k) * (r - 1) := Nat.mul_le_mul_right _ hr_lo
            have h2k : (2 * k) * (r - 1) = 2 * (k * (r - 1)) := by ring
            omega
          · obtain ⟨v, hv_deg⟩ := apply_vz_oracle H hr (by omega) hrhi h2conn hbip hno hvz
            have hdel := card_edgeFinset_del_vertex H v
            have hcard_sub : Fintype.card {u : V // u ≠ v} = r - 1 := by
              have h1 : Fintype.card {u : V // u ≠ v} = (Finset.univ.erase v).card :=
                Fintype.card_of_subtype (Finset.univ.erase v) (fun u => by simp)
              rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hr]
            have hsub := hind_sub {u : V | u ≠ v}
            rcases ih (r - 1) (by omega) (H.induce {u : V | u ≠ v}) hcard_sub (by omega) (by omega) hsub.1 hsub.2 with
              hdel_ok | ⟨A0, B0, hd0, hA0, hAB0, hB0hi, hdA0, hdB0, hbd0⟩
            · left
              have hmul : k * (r - 1 - 1) + k = k * (r - 1) := by
                have : 1 ≤ r - 1 := by omega
                cases hm : r - 1 with
                | zero => omega
                | succ m => simp [Nat.mul_succ]
              split_ifs at hdel_ok ⊢ <;> omega
            · right
              have hAB0_le : A0.card + B0.card ≤ r - 1 := by
                have h1 := Finset.card_union_of_disjoint hd0
                have hle : (A0 ∪ B0).card ≤ Fintype.card {u : V // u ≠ v} := Finset.card_le_univ (A0 ∪ B0)
                rw [hcard_sub] at hle
                omega
              obtain ⟨hd', hcA', hcB', hdA', hdB'⟩ := lift_dfly_core hd0 hdA0 hdB0
              have hdeg8 : 8 * H.degree v ≤ 8 * k * (2 - 1) := by
                have : 8 * k * (2 - 1) = 8 * k := by ring
                omega
              have hcomb := combine_subB_linear k r (r - 1) 2 A0.card B0.card
                (H.induce {u : V | u ≠ v}).edgeFinset.card (H.degree v)
                (by omega) hAB0_le (by omega) (by omega) hbd0 hdeg8
              refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
              rw [hcA', hcB', hdel]; exact hcomb

/-! ### Part 4: Regimes `1C` & `2B` Unified Dichotomy (`SubB` AsymDFLY OR `SubA` Williamson) -/

/-- Williamson peeling on any subset `S`: if no `H0 ⊆ S` of size `t > t_max` has min-degree `>= (t+1)/2 + 1`,
then `4 * e(H[S]) <= if |S| <= t_max then 2*|S|*(|S|-1) else |S|^2 + t_max^2 + 3*|S| - 5*t_max`. -/
private lemma will_peel_bound {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {t_max : ℕ} (ht : 2 ≤ t_max)
    (hnowill : ∀ H0 : Finset V, t_max < H0.card →
      (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card) → False) :
    ∀ (m : ℕ) (S : Finset V), S.card = m → 1 ≤ m →
      4 * (H.induce (S : Set V)).edgeFinset.card ≤
        if m ≤ t_max then 2 * m * (m - 1) else m * m + t_max * t_max + 3 * m - 5 * t_max := by
  intro m
  induction m with
  | zero => intro _ _ h1; omega
  | succ m ih =>
    intro S hSc _
    by_cases hle : m + 1 ≤ t_max
    · rw [if_pos hle]
      have hsum := (H.induce (S : Set V)).sum_degrees_eq_twice_card_edges
      have hcardS : Fintype.card (S : Set V) = m + 1 := by simpa [Fintype.card_coe] using hSc
      have hdeg : ∑ v : (S : Set V), (H.induce (S : Set V)).degree v ≤ (m + 1) * m := by
        calc ∑ v : (S : Set V), (H.induce (S : Set V)).degree v
            ≤ ∑ _v : (S : Set V), m := Finset.sum_le_sum (fun v _ => by
              have := (H.induce (S : Set V)).degree_lt_card_verts v
              rw [hcardS] at this; omega)
          _ = (m + 1) * m := by rw [Finset.sum_const, Finset.card_univ, hcardS, smul_eq_mul]
      have h2m : 2 * (m + 1) * m = 2 * ((m + 1) * m) := by ring
      have hsub1 : m + 1 - 1 = m := by omega
      rw [hsub1, h2m]; omega
    · rw [if_neg hle]
      have hlow : ∃ v ∈ S, (S.filter (H.Adj v)).card ≤ (m + 2) / 2 := by
        by_contra hall; push Not at hall
        exact hnowill S (by omega) (fun u hu => by have := hall u hu; omega)
      obtain ⟨v, hvS, hvdeg⟩ := hlow
      let S' := S.erase v
      have hS'c : S'.card = m := by rw [Finset.card_erase_of_mem hvS, hSc]; omega
      have hih := ih S' hS'c (by omega)
      have hdel_eq : (H.induce (S : Set V)).edgeFinset.card =
          (H.induce (S' : Set V)).edgeFinset.card + (S.filter (H.Adj v)).card := by
        have hdel := card_edgeFinset_del_vertex (H.induce (S : Set V)) ⟨v, hvS⟩
        have hdeg_eq : (H.induce (S : Set V)).degree ⟨v, hvS⟩ = (S.filter (H.Adj v)).card := by
          rw [← (H.induce (S : Set V)).card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
          · intro u hu
            have hadj : H.Adj v u.val := (SimpleGraph.mem_neighborFinset (H.induce (S : Set V)) ⟨v, hvS⟩ u).mp hu
            exact Finset.mem_filter.mpr ⟨u.2, hadj⟩
          · intro u1 _ u2 _ h; exact Subtype.ext h
          · intro u hu
            exact ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
              (SimpleGraph.mem_neighborFinset (H.induce (S : Set V)) ⟨v, hvS⟩ ⟨u, (Finset.mem_filter.mp hu).1⟩).mpr (Finset.mem_filter.mp hu).2, rfl⟩
        have hind_eq : ((H.induce (S : Set V)).induce {u : ↑S | u ≠ ⟨v, hvS⟩}).edgeFinset.card =
            (H.induce (S' : Set V)).edgeFinset.card := by
          let e : ↑({u : ↑S | u ≠ ⟨v, hvS⟩}) ≃ ↑S' :=
            { toFun := fun x => ⟨x.1.val, Finset.mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
              invFun := fun y => ⟨⟨y.val, Finset.mem_of_mem_erase y.2⟩, fun h => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          refine Finset.card_bij (fun ed _ => Sym2.map e ed) ?_ ?_ ?_
          · intro ed hed
            induction ed using Sym2.ind with
            | _ a b =>
              rw [Sym2.map_mk]
              have hadj : H.Adj a.1.val b.1.val := SimpleGraph.mem_edgeFinset.mp hed
              exact SimpleGraph.mem_edgeFinset.mpr hadj
          · intro e1 _ e2 _ h; exact Sym2.map.injective e.injective h
          · intro ed hed
            induction ed using Sym2.ind with
            | _ a b =>
              have hadj : H.Adj a.val b.val := SimpleGraph.mem_edgeFinset.mp hed
              refine ⟨s(e.symm a, e.symm b), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
              rw [Sym2.map_mk, e.apply_symm_apply, e.apply_symm_apply]
        rw [hdel, hdeg_eq]; exact congrArg (· + (S.filter (H.Adj v)).card) hind_eq
      split_ifs at hih with hmt
      · have hm_eq : m = t_max := by omega
        subst hm_eq
        have hstep : 4 * (S.filter (H.Adj v)).card ≤ 2 * (m + 2) := by omega
        have halg : 2 * m * (m - 1) + 2 * (m + 2) ≤ (m + 1) * (m + 1) + m * m + 3 * (m + 1) - 5 * m := by
          have h5 : 5 * m ≤ (m + 1) * (m + 1) + m * m + 3 * (m + 1) := by nlinarith
          zify [show 1 ≤ m by omega, h5]
          nlinarith
        omega
      · have hstep : 4 * (S.filter (H.Adj v)).card ≤ 2 * (m + 2) := by omega
        have h5a : 5 * t_max ≤ m * m + t_max * t_max + 3 * m := by nlinarith
        have h5b : 5 * t_max ≤ (m + 1) * (m + 1) + t_max * t_max + 3 * (m + 1) := by nlinarith
        have halg : (m * m + t_max * t_max + 3 * m - 5 * t_max) + 2 * (m + 2) =
            (m + 1) * (m + 1) + t_max * t_max + 3 * (m + 1) - 5 * t_max := by
          zify [h5a, h5b]; ring
        omega

/-- Pure algebraic helper: non-DFLY bipartite block bound for `t_core = (2*k + 6)/6` (`6*(t_core - 1) <= 2*k`). -/
private lemma non_dfly_small_bip_lo_mul (k ts t a b : ℤ) (hk : 5 ≤ k)
    (hts : 5 * ts ≤ 4 * k) (ht : 3 ≤ t) (ha1 : 1 ≤ a) (hab : a ≤ b) (hsum : a + b ≤ 2 * k) :
    2 * (a * b + ts * b + a + b) * (2 * k - 1) ≤ (4 * k * k + t * t + 10 * k) * (a + b - 1) := by
  have htsb : 5 * (ts * b) ≤ 4 * k * b := by nlinarith
  have h2ab : 5 * (2 * (a * b + ts * b + a + b)) ≤ (10 * k + 25) * (a + b - 1) := by
    have h0' : 0 ≤ (2 * k - (a + b)) * (a + b - 2) := mul_nonneg (by omega) (by omega)
    have h1' : 0 ≤ (b - a) * (2 * k - (a + b)) := mul_nonneg (by omega) (by omega)
    have h2' : 0 ≤ (a - 1) * (2 * k - (a + b)) := mul_nonneg (by omega) (by omega)
    have h3' : 0 ≤ (b - 1) * (2 * k - (a + b)) := mul_nonneg (by omega) (by omega)
    have h4' : 0 ≤ (a - 1) * (b - a) := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg (b - a), sq_nonneg (a + b - 2 * k), sq_nonneg (5 * a - 3 * k),
               sq_nonneg (5 * b - 7 * k)]
  have hfac : (10 * k + 25) * (2 * k - 1) ≤ 5 * (4 * k * k + t * t + 10 * k) := by nlinarith
  have hr1 : 0 ≤ a + b - 1 := by omega
  nlinarith

private lemma non_dfly_small_bip_lo (k ts a b : ℤ) (hk : 5 ≤ k)
    (hts : 5 * ts ≤ 4 * k) (ha1 : 1 ≤ a) (hab : a ≤ b) (hsum : a + b ≤ 2 * k) :
    a * b + ts * b + a + b ≤ 2 * k * (a + b - 1) := by
  have htsb : 5 * (ts * b) ≤ 4 * k * b := by nlinarith
  nlinarith [sq_nonneg (b - a), sq_nonneg (a + b - 2 * k)]

private lemma non_dfly_small_bip_hi (k ts a b : ℤ) (hk : 5 ≤ k)
    (hts : 5 * ts ≤ 4 * k) (ha1 : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * k + 1)
    (hlo : 2 * k ≤ a + b) (hhi : a + b ≤ 4 * k - 5) :
    2 * (a * b + ts * b + a + b) ≤ 4 * k * (a + b - 1) - (4 * k * k - 14 * k) := by
  have htsb : 5 * (ts * b) ≤ 4 * k * b := by nlinarith
  have h1 : 0 ≤ (3 * k + 1 - b) * (3 * k + 1 - a) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (4 * k - 5 - (a + b)) * (a + b - 2 * k) := mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (b - a) * (3 * k + 1 - b) := mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (b - a) * (4 * k - 5 - (a + b)) := mul_nonneg (by omega) (by omega)
  nlinarith [sq_nonneg (5 * a - 5 * b + 4 * k), sq_nonneg (b - a), sq_nonneg (a + b - 4 * k + 5)]

private lemma non_dfly_small_bip_km1 (k ts a b : ℤ) (hk : 5 ≤ k)
    (hts : 5 * ts ≤ 4 * k) (ha1 : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * k + 1)
    (hhi : a + b ≤ 4 * k - 5) :
    a * b + ts * b + a + b ≤ 2 * k * (a + b - 1) := by
  have htsb : 5 * (ts * b) ≤ 4 * k * b := by nlinarith
  have h1 : 0 ≤ (3 * k + 1 - b) * b := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (4 * k - 5 - (a + b)) * b := mul_nonneg (by omega) (by omega)
  nlinarith [sq_nonneg (b - a), sq_nonneg (5 * a - 5 * b + 4 * k)]

private lemma will_block_le_C (k t r : ℤ) (hk : 5 ≤ k)
    (ht_lo : 3 ≤ t) (ht_hi : t ≤ 2 * k) (hr_lo : 2 ≤ r) (hr_hi : r ≤ 2 * k) :
    (if r ≤ t then 2 * r * (r - 1) else r * r + t * t + 3 * r - 5 * t) * (2 * k - 1) ≤
      (4 * k * k + t * t + 10 * k) * (r - 1) := by
  split_ifs with hrt
  · have h2 : 2 * r * (2 * k - 1) ≤ 4 * k * k + t * t + 10 * k := by
      nlinarith [sq_nonneg (2 * k - t), mul_nonneg (by omega : 0 ≤ t - r) (by omega : 0 ≤ 2 * k - 1)]
    nlinarith
  · have hrt_lt : t < r := by omega
    have h2kt : 0 < 2 * k - t := by omega
    have hid : (2 * k - t) * ((4 * k * k + t * t + 10 * k) * (r - 1) -
          (r * r + t * t + 3 * r - 5 * t) * (2 * k - 1)) =
        (2 * k - t) * (2 * k - 1) * (2 * k - r) * (r - t) +
        (2 * k - r) * ((t - 1) * ((2 * k - t) * (2 * k - t) + 10 * k + 2 * t)) +
        (r - t) * ((2 * k - 1) * (4 * k + 5 * t)) := by ring
    have h1 : 0 ≤ (2 * k - t) * (2 * k - 1) * (2 * k - r) * (r - t) := by
      have ha : 0 ≤ (2 * k - t) * (2 * k - 1) := by nlinarith
      have hb : 0 ≤ (2 * k - r) * (r - t) := by nlinarith
      nlinarith
    have h2 : 0 ≤ (2 * k - r) * ((t - 1) * ((2 * k - t) * (2 * k - t) + 10 * k + 2 * t)) := by
      have ha : 0 ≤ (t - 1) * ((2 * k - t) * (2 * k - t) + 10 * k + 2 * t) := by nlinarith [sq_nonneg (2 * k - t)]
      nlinarith
    have h3 : 0 ≤ (r - t) * ((2 * k - 1) * (4 * k + 5 * t)) := by
      have ha : 0 ≤ (2 * k - 1) * (4 * k + 5 * t) := by nlinarith
      nlinarith
    nlinarith

private lemma subA_D_le (k t x : ℕ) (hx : 2 * k < x) :
    (4 * k * k - t * t - 14 * k) * (2 * k - 1) ≤ 4 * k * (2 * k - 1) * (x - 1) := by
  have h1 : 4 * k * k - t * t - 14 * k ≤ 4 * k * k := by omega
  have h2 : 4 * k * k ≤ 4 * k * (x - 1) := Nat.mul_le_mul_left _ (by omega)
  calc (4 * k * k - t * t - 14 * k) * (2 * k - 1)
      ≤ (4 * k * (x - 1)) * (2 * k - 1) := Nat.mul_le_mul_right _ (h1.trans h2)
    _ = 4 * k * (2 * k - 1) * (x - 1) := by ring

private lemma subA_combine (k t r a b ea eb : ℕ) (hk : 5 ≤ k)
    (h1a : 1 ≤ a) (h1b : 1 ≤ b) (hsum : a + b ≤ r + 1)
    (hDpos : t * t + 14 * k < 4 * k * k)
    (hea : 4 * (2 * k - 1) * ea ≤ if a ≤ 2 * k then (4 * k * k + t * t + 10 * k) * (a - 1)
      else 4 * k * (2 * k - 1) * (a - 1) - (4 * k * k - t * t - 14 * k) * (2 * k - 1))
    (heb : 4 * (2 * k - 1) * eb ≤ if b ≤ 2 * k then (4 * k * k + t * t + 10 * k) * (b - 1)
      else 4 * k * (2 * k - 1) * (b - 1) - (4 * k * k - t * t - 14 * k) * (2 * k - 1)) :
    4 * (2 * k - 1) * (ea + eb) ≤ if r ≤ 2 * k then (4 * k * k + t * t + 10 * k) * (r - 1)
      else 4 * k * (2 * k - 1) * (r - 1) - (4 * k * k - t * t - 14 * k) * (2 * k - 1) := by
  have h1r : 1 ≤ r := by omega
  have h12k : 1 ≤ 2 * k := by omega
  have ht2 : t * t ≤ 4 * k * k := by omega
  have h14 : 14 * k ≤ 4 * k * k - t * t := by omega
  split_ifs at hea heb ⊢ with hr' ha hb
  · zify [h1a, h1b, h1r, h12k] at *
    have hmul : (4 * (k : ℤ) * (k : ℤ) + (t : ℤ) * (t : ℤ) + 10 * (k : ℤ)) * (((a : ℤ) - 1) + ((b : ℤ) - 1)) ≤
        (4 * (k : ℤ) * (k : ℤ) + (t : ℤ) * (t : ℤ) + 10 * (k : ℤ)) * ((r : ℤ) - 1) := by nlinarith
    linarith
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · have hD_le_r := subA_D_le k t r (by omega)
    zify [h1a, h1b, h1r, h12k, ht2, h14, hD_le_r] at *
    have hC_le : 4 * (k : ℤ) * (k : ℤ) + (t : ℤ) * (t : ℤ) + 10 * (k : ℤ) ≤ 4 * (k : ℤ) * (2 * (k : ℤ) - 1) := by nlinarith
    have hdiff : ((4 * (k : ℤ) * (2 * (k : ℤ) - 1)) - (4 * (k : ℤ) * (k : ℤ) + (t : ℤ) * (t : ℤ) + 10 * (k : ℤ))) *
        ((r : ℤ) - 1) ≥ ((4 * (k : ℤ) * (2 * (k : ℤ) - 1)) - (4 * (k : ℤ) * (k : ℤ) + (t : ℤ) * (t : ℤ) + 10 * (k : ℤ))) *
        (2 * (k : ℤ) - 1) := by nlinarith
    have hsum' : ((a : ℤ) - 1) + ((b : ℤ) - 1) ≤ (r : ℤ) - 1 := by omega
    nlinarith
  · have hD_le_b := subA_D_le k t b (by omega)
    have hD_le_r := subA_D_le k t r (by omega)
    have ha1z : (1 : ℤ) ≤ a := by exact_mod_cast h1a
    zify [h1a, h1b, h1r, h12k, ht2, h14, hD_le_b, hD_le_r] at *
    have hC_le : (4 * (k : ℤ) * (k : ℤ) + (t : ℤ) * (t : ℤ) + 10 * (k : ℤ)) * ((a : ℤ) - 1) ≤
        4 * (k : ℤ) * (2 * (k : ℤ) - 1) * ((a : ℤ) - 1) := by nlinarith
    have hsum' : ((a : ℤ) - 1) + ((b : ℤ) - 1) ≤ (r : ℤ) - 1 := by omega
    nlinarith
  · have hD_le_a := subA_D_le k t a (by omega)
    have hD_le_r := subA_D_le k t r (by omega)
    have hb1z : (1 : ℤ) ≤ b := by exact_mod_cast h1b
    zify [h1a, h1b, h1r, h12k, ht2, h14, hD_le_a, hD_le_r] at *
    have hC_le : (4 * (k : ℤ) * (k : ℤ) + (t : ℤ) * (t : ℤ) + 10 * (k : ℤ)) * ((b : ℤ) - 1) ≤
        4 * (k : ℤ) * (2 * (k : ℤ) - 1) * ((b : ℤ) - 1) := by nlinarith
    have hsum' : ((a : ℤ) - 1) + ((b : ℤ) - 1) ≤ (r : ℤ) - 1 := by omega
    nlinarith
  · have hD_le_a := subA_D_le k t a (by omega)
    have hD_le_b := subA_D_le k t b (by omega)
    have hD_le_r := subA_D_le k t r (by omega)
    zify [h1a, h1b, h1r, h12k, ht2, h14, hD_le_a, hD_le_b, hD_le_r] at *
    have hD0 : 0 ≤ (4 * (k : ℤ) * (k : ℤ) - (t : ℤ) * (t : ℤ) - 14 * (k : ℤ)) * (2 * (k : ℤ) - 1) := by nlinarith
    have hsum' : ((a : ℤ) - 1) + ((b : ℤ) - 1) ≤ (r : ℤ) - 1 := by omega
    nlinarith

private lemma merged_split_step {k m_max t_max r : ℕ} (hk : 5 ≤ k) (hm_max : m_max ≤ 4 * k - 5)
    (hvz : ∀ r' : ℕ, 2 * k + 1 ≤ r' → r' ≤ m_max →
      ∀ (H : SimpleGraph (Fin r')) [DecidableRel H.Adj],
        (∀ v : Fin r', (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
        ∃ v : Fin r', H.degree v ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B : Finset V) (hr_hi : r ≤ m_max) (hA1 : 1 ≤ A.card) (hB1 : 1 ≤ B.card)
    (hsum : A.card + B.card ≤ r + 1) (hAle : A.card ≤ r) (hBle : B.card ≤ r)
    (heq : H.edgeFinset.card = (H.induce (A : Set V)).edgeFinset.card + (H.induce (B : Set V)).edgeFinset.card)
    (hnoA : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H.induce (A : Set V)))
    (hnoB : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H.induce (B : Set V)))
    (hihA : ((H.induce (A : Set V)).edgeFinset.card ≤ k * (A.card - 1) ∧
       (t_max * t_max + 14 * k < 4 * k * k →
         4 * (2 * k - 1) * (H.induce (A : Set V)).edgeFinset.card ≤
           if A.card ≤ 2 * k then (4 * k * k + t_max * t_max + 10 * k) * (A.card - 1)
           else 4 * k * (2 * k - 1) * (A.card - 1) - (4 * k * k - t_max * t_max - 14 * k) * (2 * k - 1))) ∨
      (∃ A0 B0 : Finset ↑(A : Set V), Disjoint A0 B0 ∧ (4 * k + 5) / 5 ≤ A0.card ∧ A0.card ≤ B0.card ∧ B0.card ≤ 3 * k + 1 ∧
        (∀ a ∈ A0, (B0.card + 1) / 2 + 1 ≤ (B0.filter ((H.induce (A : Set V)).Adj a)).card) ∧
        (∀ b ∈ B0, (A0.card + 1) / 2 + 1 ≤ (A0.filter ((H.induce (A : Set V)).Adj b)).card) ∧
        (8 * (H.induce (A : Set V)).edgeFinset.card ≤ A.card * A.card + 4 * A0.card * B0.card + 4 * A.card ∨
         8 * (H.induce (A : Set V)).edgeFinset.card ≤ (A0.card + B0.card) * (A0.card + B0.card) + 4 * A0.card * B0.card +
           8 * k * (A.card - (A0.card + B0.card)) + 4 * A.card)))
    (hihB : ((H.induce (B : Set V)).edgeFinset.card ≤ k * (B.card - 1) ∧
       (t_max * t_max + 14 * k < 4 * k * k →
         4 * (2 * k - 1) * (H.induce (B : Set V)).edgeFinset.card ≤
           if B.card ≤ 2 * k then (4 * k * k + t_max * t_max + 10 * k) * (B.card - 1)
           else 4 * k * (2 * k - 1) * (B.card - 1) - (4 * k * k - t_max * t_max - 14 * k) * (2 * k - 1))) ∨
      (∃ A0 B0 : Finset ↑(B : Set V), Disjoint A0 B0 ∧ (4 * k + 5) / 5 ≤ A0.card ∧ A0.card ≤ B0.card ∧ B0.card ≤ 3 * k + 1 ∧
        (∀ a ∈ A0, (B0.card + 1) / 2 + 1 ≤ (B0.filter ((H.induce (B : Set V)).Adj a)).card) ∧
        (∀ b ∈ B0, (A0.card + 1) / 2 + 1 ≤ (A0.filter ((H.induce (B : Set V)).Adj b)).card) ∧
        (8 * (H.induce (B : Set V)).edgeFinset.card ≤ B.card * B.card + 4 * A0.card * B0.card + 4 * B.card ∨
         8 * (H.induce (B : Set V)).edgeFinset.card ≤ (A0.card + B0.card) * (A0.card + B0.card) + 4 * A0.card * B0.card +
           8 * k * (B.card - (A0.card + B0.card)) + 4 * B.card))) :
    (H.edgeFinset.card ≤ k * (r - 1) ∧
       (t_max * t_max + 14 * k < 4 * k * k →
         4 * (2 * k - 1) * H.edgeFinset.card ≤
           if r ≤ 2 * k then (4 * k * k + t_max * t_max + 10 * k) * (r - 1)
           else 4 * k * (2 * k - 1) * (r - 1) - (4 * k * k - t_max * t_max - 14 * k) * (2 * k - 1))) ∨
      (∃ A0 B0 : Finset V, Disjoint A0 B0 ∧ (4 * k + 5) / 5 ≤ A0.card ∧ A0.card ≤ B0.card ∧ B0.card ≤ 3 * k + 1 ∧
        (∀ a ∈ A0, (B0.card + 1) / 2 + 1 ≤ (B0.filter (H.Adj a)).card) ∧
        (∀ b ∈ B0, (A0.card + 1) / 2 + 1 ≤ (A0.filter (H.Adj b)).card) ∧
        (8 * H.edgeFinset.card ≤ r * r + 4 * A0.card * B0.card + 4 * r ∨
         8 * H.edgeFinset.card ≤ (A0.card + B0.card) * (A0.card + B0.card) + 4 * A0.card * B0.card +
           8 * k * (r - (A0.card + B0.card)) + 4 * r)) := by
  rcases hihA with hA_ok | ⟨A0, B0, hd0, hA0, hAB0, hB0hi, hdA0, hdB0, hbd0⟩
  · rcases hihB with hB_ok | ⟨A0, B0, hd0, hA0, hAB0, hB0hi, hdA0, hdB0, hbd0⟩
    · left
      refine ⟨?_, fun hDpos => ?_⟩
      · have : k * (A.card - 1) + k * (B.card - 1) ≤ k * (r - 1) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k (by omega)
        omega
      · rw [heq]
        exact subA_combine k t_max r A.card B.card _ _ hk hA1 hB1 hsum hDpos (hA_ok.2 hDpos) (hB_ok.2 hDpos)
    · right
      have hAB0_le : A0.card + B0.card ≤ B.card := by
        have h1 := Finset.card_union_of_disjoint hd0
        have hle : (A0 ∪ B0).card ≤ B.card := by simpa using Finset.card_le_univ (A0 ∪ B0)
        omega
      obtain ⟨hd', hcA', hcB', hdA', hdB'⟩ := lift_dfly_core hd0 hdA0 hdB0
      have hcomb := combine_subB_linear k r B.card A.card A0.card B0.card
        (H.induce (B : Set V)).edgeFinset.card (H.induce (A : Set V)).edgeFinset.card
        (by omega) hAB0_le hA1 hBle hbd0 (by have := hA_ok.1; nlinarith)
      refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
      rw [hcA', hcB', heq, add_comm]; exact hcomb
  · rcases hihB with hB_ok | ⟨A1, B1, hd1, hA1', hAB1, hB1hi, hdA1, hdB1, hbd1⟩
    · right
      have hAB0_le : A0.card + B0.card ≤ A.card := by
        have h1 := Finset.card_union_of_disjoint hd0
        have hle : (A0 ∪ B0).card ≤ A.card := by simpa using Finset.card_le_univ (A0 ∪ B0)
        omega
      obtain ⟨hd', hcA', hcB', hdA', hdB'⟩ := lift_dfly_core hd0 hdA0 hdB0
      have hcomb := combine_subB_linear k r A.card B.card A0.card B0.card
        (H.induce (A : Set V)).edgeFinset.card (H.induce (B : Set V)).edgeFinset.card
        hsum hAB0_le hB1 hAle hbd0 (by have := hB_ok.1; nlinarith)
      refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
      rw [hcA', hcB', heq]; exact hcomb
    · right
      by_cases hB_small : B.card ≤ 4 * k - 2
      · have hAB0_le : A0.card + B0.card ≤ A.card := by
          have h1 := Finset.card_union_of_disjoint hd0
          have hle : (A0 ∪ B0).card ≤ A.card := by simpa using Finset.card_le_univ (A0 ∪ B0)
          omega
        have hcrB := c_odd_free_crude_bound hk (by omega : m_max ≤ 6 * k) hvz B.card
          (H.induce (B : Set V)) (Fintype.card_coe B) hB1 (by omega) hnoB
        rw [if_neg (by omega)] at hcrB
        obtain ⟨hd', hcA', hcB', hdA', hdB'⟩ := lift_dfly_core hd0 hdA0 hdB0
        have hcomb := combine_subB_linear k r A.card B.card A0.card B0.card
          (H.induce (A : Set V)).edgeFinset.card (H.induce (B : Set V)).edgeFinset.card
          hsum hAB0_le hB1 hAle hbd0 (by nlinarith)
        refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
        rw [hcA', hcB', heq]; exact hcomb
      · have hAB1_le : A1.card + B1.card ≤ B.card := by
          have h1 := Finset.card_union_of_disjoint hd1
          have hle : (A1 ∪ B1).card ≤ B.card := by simpa using Finset.card_le_univ (A1 ∪ B1)
          omega
        have hcrA := c_odd_free_crude_bound hk (by omega : m_max ≤ 6 * k) hvz A.card
          (H.induce (A : Set V)) (Fintype.card_coe A) hA1 (by omega) hnoA
        rw [if_neg (by omega)] at hcrA
        obtain ⟨hd', hcA', hcB', hdA', hdB'⟩ := lift_dfly_core hd1 hdA1 hdB1
        have hcomb := combine_subB_linear k r B.card A.card A1.card B1.card
          (H.induce (B : Set V)).edgeFinset.card (H.induce (A : Set V)).edgeFinset.card
          (by omega) hAB1_le hA1 hBle hbd1 (by nlinarith)
        refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
        rw [hcA', hcB', heq, add_comm]; exact hcomb

private lemma merged_bip_step {k m_max t_max r : ℕ} (hk : 5 ≤ k) (hm_max : m_max ≤ 4 * k - 5)
    (ht_lo : 3 ≤ t_max) (ht_hi : t_max ≤ 2 * k)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hr : Fintype.card V = r) (h1 : 1 ≤ r) (hrhi : r ≤ m_max) (hr2 : 2 ≤ Fintype.card V)
    (hind : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ 3 * k + 1)
    (hbip : H.IsBipartite) :
    (H.edgeFinset.card ≤ k * (r - 1) ∧
       (t_max * t_max + 14 * k < 4 * k * k →
         4 * (2 * k - 1) * H.edgeFinset.card ≤
           if r ≤ 2 * k then (4 * k * k + t_max * t_max + 10 * k) * (r - 1)
           else 4 * k * (2 * k - 1) * (r - 1) - (4 * k * k - t_max * t_max - 14 * k) * (2 * k - 1))) ∨
      (∃ A B : Finset V, Disjoint A B ∧ (4 * k + 5) / 5 ≤ A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
        (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
        (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
        (8 * H.edgeFinset.card ≤ r * r + 4 * A.card * B.card + 4 * r ∨
         8 * H.edgeFinset.card ≤ (A.card + B.card) * (A.card + B.card) + 4 * A.card * B.card +
           8 * k * (r - (A.card + B.card)) + 4 * r)) := by
  obtain ⟨c⟩ := hbip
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
  have hX_ind : X.card ≤ 3 * k + 1 := hind X (fun u hu v hv hadj => by
    have hne := c.valid hadj
    rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2] at hne; exact hne rfl)
  have hY_ind : Y.card ≤ 3 * k + 1 := hind Y (fun u hu v hv hadj => by
    have hne := c.valid hadj
    rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2] at hne; exact hne rfl)
  have he_eq : H.edgeFinset.card = ∑ x ∈ X, (Y.filter (H.Adj x)).card := bip_card_edgeFinset_eq H c
  let tc := (4 * k + 5) / 5
  have htc1 : 1 ≤ tc := by dsimp only [tc]; omega
  have hts : 5 * (tc - 1) ≤ 4 * k := by dsimp only [tc]; omega
  rcases dfly_bip_peel_dichotomy H htc1 (X.card + Y.card) X Y (le_refl _) hdisj with
    hno_core | ⟨A0, B0, hsub0, hd0, hA0, hAB0, hdA0, hdB0, hbd0⟩
  · left
    rw [← he_eq] at hno_core
    let a := min X.card Y.card
    let b := max X.card Y.card
    have hab : a ≤ b := min_le_max
    have hab_sum : a + b = r := by dsimp only [a, b]; omega
    have hb_hi : b ≤ 3 * k + 1 := by dsimp only [b]; omega
    by_cases ha0 : a = 0
    · have he0 : H.edgeFinset.card = 0 := by
        rw [he_eq]
        rcases le_total X.card Y.card with hXY | hYX
        · have hX0 : X = ∅ := Finset.card_eq_zero.mp (by dsimp only [a] at ha0; omega)
          rw [hX0]; simp
        · have hY0 : Y = ∅ := Finset.card_eq_zero.mp (by dsimp only [a] at ha0; omega)
          rw [hY0]; simp
      rw [he0]; refine ⟨by omega, fun _ => by split_ifs <;> omega⟩
    · have hdfly' : 2 * H.edgeFinset.card ≤ a * b + (tc - 1) * b + a + b := by
        dsimp only [a, b] at hab_sum ⊢
        have : min X.card Y.card + max X.card Y.card = X.card + Y.card := by omega
        omega
      have hkm1 : H.edgeFinset.card ≤ k * (r - 1) := by
        have halg := non_dfly_small_bip_km1 (k : ℤ) ((tc - 1 : ℕ) : ℤ) (a : ℤ) (b : ℤ)
          (by omega) (by exact_mod_cast hts) (by omega) (by omega) (by omega) (by omega)
        have h1 : (2 * H.edgeFinset.card : ℤ) ≤ (a : ℤ) * (b : ℤ) + ((tc - 1 : ℕ) : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) := by
          exact_mod_cast hdfly'
        have h2 : (a : ℤ) + (b : ℤ) = (r : ℤ) := by exact_mod_cast hab_sum
        rw [h2] at halg
        have h4 : (2 * k * (r - 1) : ℤ) = 2 * (k : ℤ) * ((r : ℤ) - 1) := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
        have hnat : 2 * H.edgeFinset.card ≤ 2 * k * (r - 1) := by
          exact_mod_cast (show (2 * H.edgeFinset.card : ℤ) ≤ (2 * k * (r - 1) : ℤ) by linarith)
        have : 2 * k * (r - 1) = 2 * (k * (r - 1)) := by ring
        omega
      refine ⟨hkm1, fun hDpos => ?_⟩
      split_ifs with hrlo
      · have h4e : 4 * H.edgeFinset.card ≤ 2 * (a * b + (tc - 1) * b + a + b) := by omega
        have h2k1 : 1 ≤ 2 * k := by omega
        have h1r : 1 ≤ r := by omega
        have hlo := non_dfly_small_bip_lo_mul (k : ℤ) ((tc - 1 : ℕ) : ℤ) (t_max : ℤ) (a : ℤ) (b : ℤ)
          (by omega) (by exact_mod_cast hts) (by omega) (by omega) (by omega) (by omega)
        have h2 : (a : ℤ) + (b : ℤ) = (r : ℤ) := by exact_mod_cast hab_sum
        rw [h2] at hlo
        zify [h2k1, h1r, htc1] at h4e ⊢
        nlinarith
      · have hhi_alg := non_dfly_small_bip_hi (k : ℤ) ((tc - 1 : ℕ) : ℤ) (a : ℤ) (b : ℤ)
          (by omega) (by exact_mod_cast hts) (by omega) (by omega) (by omega) (by omega) (by omega)
        have h4e_raw : 4 * H.edgeFinset.card ≤ 2 * (a * b + (tc - 1) * b + a + b) := by omega
        have h2 : (a : ℤ) + (b : ℤ) = (r : ℤ) := by exact_mod_cast hab_sum
        rw [h2] at hhi_alg
        have h4e : 4 * H.edgeFinset.card ≤ 4 * k * (r - 1) - (4 * k * k - t_max * t_max - 14 * k) := by
          have hDle : 4 * k * k - t_max * t_max - 14 * k ≤ 4 * k * (r - 1) := by
            have h1' : 4 * k * k - t_max * t_max - 14 * k ≤ 4 * k * k := by omega
            have h2' : 4 * k * k ≤ 4 * k * (r - 1) := Nat.mul_le_mul_left _ (by omega)
            omega
          zify [hDle, show 1 ≤ r by omega, show t_max * t_max ≤ 4 * k * k by omega,
                show 14 * k ≤ 4 * k * k - t_max * t_max by omega, htc1] at h4e_raw ⊢
          nlinarith
        have hmul := Nat.mul_le_mul_right (2 * k - 1) h4e
        rw [Nat.sub_mul] at hmul
        have hcomm : 4 * (2 * k - 1) * H.edgeFinset.card = 4 * H.edgeFinset.card * (2 * k - 1) := by ring
        have hcomm2 : 4 * k * (2 * k - 1) * (r - 1) = 4 * k * (r - 1) * (2 * k - 1) := by ring
        omega
  · right
    rw [← he_eq] at hbd0
    have hB0hi : B0.card ≤ 3 * k + 1 := by
      rcases hsub0 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact (Finset.card_le_card h2).trans hY_ind
      · exact (Finset.card_le_card h2).trans hX_ind
    have h4xy : 4 * (X.card * Y.card) ≤ r * r := by
      have : (4 * (X.card * Y.card) : ℤ) ≤ (r : ℤ) * (r : ℤ) := by
        have hsumz : (X.card : ℤ) + (Y.card : ℤ) = (r : ℤ) := by exact_mod_cast hXY_sum
        nlinarith [sq_nonneg ((X.card : ℤ) - (Y.card : ℤ))]
      exact_mod_cast this
    have h4ab : 4 * (A0.card * B0.card) = 4 * A0.card * B0.card := by ring
    refine ⟨A0, B0, hd0, hA0, hAB0, hB0hi, hdA0, hdB0, Or.inl (by omega)⟩

/-- Unified `1C/2B` strong induction given max Williamson core size `t_max` (`3 <= t_max <= 2*k`):
returns EITHER the `SubA` Williamson-peeled edge bound OR a `SubB` `(2k+6)/6`-AsymDFLY core! -/
private lemma merged_1C_2B_ind {k m_max t_max : ℕ} (hk : 5 ≤ k) (hm_max : m_max ≤ 4 * k - 5)
    (ht_lo : 3 ≤ t_max) (ht_hi : t_max ≤ 2 * k)
    (hvz : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m_max →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
        ∃ v : Fin r, H.degree v ≤ k) :
    ∀ (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      Fintype.card V = r → 1 ≤ r → r ≤ m_max →
      (∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ 3 * k + 1) →
      (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
      (∀ H0 : Finset V, t_max < H0.card → H0.card ≤ 2 * k →
        (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card) → False) →
      (H.edgeFinset.card ≤ k * (r - 1) ∧
       (t_max * t_max + 14 * k < 4 * k * k →
         4 * (2 * k - 1) * H.edgeFinset.card ≤
           if r ≤ 2 * k then (4 * k * k + t_max * t_max + 10 * k) * (r - 1)
           else 4 * k * (2 * k - 1) * (r - 1) - (4 * k * k - t_max * t_max - 14 * k) * (2 * k - 1))) ∨
      (∃ A B : Finset V, Disjoint A B ∧ (4 * k + 5) / 5 ≤ A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
        (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
        (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
        (8 * H.edgeFinset.card ≤ r * r + 4 * A.card * B.card + 4 * r ∨
         8 * H.edgeFinset.card ≤ (A.card + B.card) * (A.card + B.card) + 4 * A.card * B.card +
           8 * k * (r - (A.card + B.card)) + 4 * r)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro V _ _ H _ hr h1 hrhi hind hno hnowill
    by_cases hr1 : r = 1
    · left
      have he0 : H.edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he; induction e using Sym2.ind with
        | _ a b =>
          have hadj := SimpleGraph.mem_edgeFinset.mp he
          have : a = b := Fintype.card_le_one_iff.mp (by omega) a b
          subst this; exact H.loopless.irrefl a hadj
      rw [he0]; refine ⟨by omega, fun _ => by split_ifs <;> omega⟩
    · have hr2 : 2 ≤ Fintype.card V := by omega
      have hsub_all : ∀ (U : Set V),
          (∀ S : Finset ↑U, (∀ u ∈ S, ∀ v ∈ S, ¬ (H.induce U).Adj u v) → S.card ≤ 3 * k + 1) ∧
          (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H.induce U)) ∧
          (∀ H0 : Finset ↑U, t_max < H0.card → H0.card ≤ 2 * k →
            (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter ((H.induce U).Adj u)).card) → False) := by
        intro U
        refine ⟨?_, fun L hL ho hc => hno L hL ho (copy_induce_to_graph hc), ?_⟩
        · intro S hS
          simpa using hind (S.map ⟨Subtype.val, Subtype.val_injective⟩) (by
            intro u hu v hv
            obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
            exact hS u' hu' v' hv')
        · intro H0 hlo hhi hdeg
          let H0' := H0.map ⟨Subtype.val, Subtype.val_injective⟩
          have hc' : H0'.card = H0.card := Finset.card_map _
          refine hnowill H0' (by omega) (by omega) (fun x hx => ?_)
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
          have h1 := hdeg u hu
          have hcard : (H0'.filter (H.Adj u.val)).card = (H0.filter ((H.induce U).Adj u)).card := by
            refine Finset.card_bij (fun y hy => ⟨y, by
              obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1; exact w.2⟩) ?_ ?_ ?_
            · intro y hy
              obtain ⟨w, hw, hwy⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1
              have hwy' : w.val = y := hwy
              refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hy).2⟩
              convert hw using 1; exact Subtype.ext hwy'.symm
            · intro y1 _ y2 _ heq; exact congrArg Subtype.val heq
            · intro w hw
              exact ⟨w.val, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨w, (Finset.mem_filter.mp hw).1, rfl⟩,
                (Finset.mem_filter.mp hw).2⟩, Subtype.ext rfl⟩
          simpa [H0', hc', hcard] using h1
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
        have hsA := hsub_all (A : Set V); have hsB := hsub_all (B : Set V)
        have hihA := ih A.card (by omega) (H.induce (A : Set V)) (Fintype.card_coe A) hA1 (by omega) hsA.1 hsA.2.1 hsA.2.2
        have hihB := ih B.card (by omega) (H.induce (B : Set V)) (Fintype.card_coe B) hB1 (by omega) hsB.1 hsB.2.1 hsB.2.2
        exact merged_split_step hk hm_max hvz H A B hrhi hA1 hB1 (by omega) (by omega) (by omega) heq hsA.2.1 hsB.2.1 hihA hihB
      · -- Cut-vertex
        have hsum_ab : A.card + B.card = r + 1 := by
          have := Finset.card_union_add_card_inter A B
          rw [hcov, hinter, Finset.card_univ, Finset.card_singleton] at this; omega
        have heq := GraphLib.card_edgeFinset_split H A B hcov (by rw [hinter]; simp)
          (fun x hx y hy hxB hyA => hno_cross x hx y hy
            (fun h => hxB (by have := Finset.mem_singleton.mpr h; rw [← hinter] at this; exact (Finset.mem_inter.mp this).2))
            (fun h => hyA (by have := Finset.mem_singleton.mpr h; rw [← hinter] at this; exact (Finset.mem_inter.mp this).1)))
        have hsA := hsub_all (A : Set V); have hsB := hsub_all (B : Set V)
        have hihA := ih A.card (by omega) (H.induce (A : Set V)) (Fintype.card_coe A) (by omega) (by omega) hsA.1 hsA.2.1 hsA.2.2
        have hihB := ih B.card (by omega) (H.induce (B : Set V)) (Fintype.card_coe B) (by omega) (by omega) hsB.1 hsB.2.1 hsB.2.2
        exact merged_split_step hk hm_max hvz H A B hrhi (by omega) (by omega) (by omega) (by omega) (by omega) heq hsA.2.1 hsB.2.1 hihA hihB
      · -- K_2
        left
        have hr_eq2 : r = 2 := by omega
        have he_le : H.edgeFinset.card ≤ 1 := by
          have hsum := H.sum_degrees_eq_twice_card_edges
          have hle : ∑ v : V, H.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
            Finset.sum_le_sum (fun v _ => by have := H.degree_lt_card_verts v; omega)
          rw [Finset.sum_const, Finset.card_univ, hcard2, smul_eq_mul] at hle; omega
        subst hr_eq2
        refine ⟨by omega, fun _ => ?_⟩
        rw [if_pos (by omega)]
        have hmul : 4 * (2 * k - 1) * H.edgeFinset.card ≤ 4 * (2 * k - 1) * 1 := Nat.mul_le_mul_left _ he_le
        simp only [Nat.reduceSub, mul_one] at hmul ⊢
        omega
      · -- 2-connected
        by_cases hbip : H.IsBipartite
        · exact merged_bip_step hk hm_max ht_lo ht_hi H hr h1 hrhi hr2 hind hbip
        · -- Non-bipartite 2-connected
          by_cases hr_lo : r ≤ 2 * k
          · left
            have hkm1 : H.edgeFinset.card ≤ k * (r - 1) := by
              have hsum := H.sum_degrees_eq_twice_card_edges
              have hle : ∑ v : V, H.degree v ≤ r * (r - 1) := by
                calc ∑ v : V, H.degree v ≤ ∑ _v : V, (r - 1) :=
                      Finset.sum_le_sum (fun v _ => by have := H.degree_lt_card_verts v; omega)
                  _ = r * (r - 1) := by rw [Finset.sum_const, Finset.card_univ, hr, smul_eq_mul]
              have hmul : r * (r - 1) ≤ (2 * k) * (r - 1) := Nat.mul_le_mul_right _ hr_lo
              have h2k : (2 * k) * (r - 1) = 2 * (k * (r - 1)) := by ring
              omega
            refine ⟨hkm1, fun _ => ?_⟩
            rw [if_pos hr_lo]
            have hnowill' : ∀ H0 : Finset V, t_max < H0.card →
                (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card) → False := by
              intro H0 hlo hdeg
              have hle_r : H0.card ≤ r := by rw [← hr]; exact Finset.card_le_univ H0
              exact hnowill H0 hlo (by omega) hdeg
            have hwp := will_peel_bound H (by omega : 2 ≤ t_max) hnowill' r Finset.univ
              (by rw [Finset.card_univ, hr]) h1
            have huniv_eq : (H.induce (Finset.univ : Finset V)).edgeFinset.card = H.edgeFinset.card := by
              let e : (Finset.univ : Finset V) ≃ V :=
                { toFun := Subtype.val, invFun := fun v => ⟨v, Finset.mem_univ v⟩,
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl }
              refine Finset.card_bij (fun ed _ => Sym2.map e ed) ?_ ?_ ?_
              · intro ed hed; induction ed using Sym2.ind with
                | _ a b =>
                  rw [Sym2.map_mk]
                  have hadj : H.Adj a.val b.val := SimpleGraph.mem_edgeFinset.mp hed
                  exact SimpleGraph.mem_edgeFinset.mpr hadj
              · intro e1 _ e2 _ h; exact Sym2.map.injective e.injective h
              · intro ed hed; induction ed using Sym2.ind with
                | _ a b =>
                  have hadj : H.Adj a b := SimpleGraph.mem_edgeFinset.mp hed
                  refine ⟨s(e.symm a, e.symm b), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
                  rw [Sym2.map_mk, e.apply_symm_apply, e.apply_symm_apply]
            rw [huniv_eq] at hwp
            have halg := will_block_le_C (k : ℤ) (t_max : ℤ) (r : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
            have hcast_wp : (4 * H.edgeFinset.card : ℤ) ≤
                if (r : ℤ) ≤ (t_max : ℤ) then 2 * (r : ℤ) * ((r : ℤ) - 1)
                else (r : ℤ) * (r : ℤ) + (t_max : ℤ) * (t_max : ℤ) + 3 * (r : ℤ) - 5 * (t_max : ℤ) := by
              split_ifs at hwp with hrt
              · rw [if_pos (by exact_mod_cast hrt)]
                have : (2 * r * (r - 1) : ℤ) = 2 * (r : ℤ) * ((r : ℤ) - 1) := by
                  push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
                have hwpz : (4 * H.edgeFinset.card : ℤ) ≤ (2 * r * (r - 1) : ℤ) := by exact_mod_cast hwp
                linarith
              · rw [if_neg (by omega)]
                have h5 : 5 * t_max ≤ r * r + t_max * t_max + 3 * r := by nlinarith
                have hwpz : (4 * H.edgeFinset.card : ℤ) ≤ ((r * r + t_max * t_max + 3 * r - 5 * t_max : ℕ) : ℤ) := by
                  exact_mod_cast hwp
                have hsub : ((r * r + t_max * t_max + 3 * r - 5 * t_max : ℕ) : ℤ) =
                    (r : ℤ) * (r : ℤ) + (t_max : ℤ) * (t_max : ℤ) + 3 * (r : ℤ) - 5 * (t_max : ℤ) := by
                  push_cast [Nat.cast_sub h5]; ring
                linarith
            have h2k1 : 1 ≤ 2 * k := by omega
            have h1r : 1 ≤ r := by omega
            zify [h2k1, h1r]
            nlinarith
          · obtain ⟨v, hv_deg⟩ := apply_vz_oracle H hr (by omega) hrhi h2conn hbip hno hvz
            have hdel := card_edgeFinset_del_vertex H v
            have hcard_sub : Fintype.card {u : V // u ≠ v} = r - 1 := by
              have h1 : Fintype.card {u : V // u ≠ v} = (Finset.univ.erase v).card :=
                Fintype.card_of_subtype (Finset.univ.erase v) (fun u => by simp)
              rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hr]
            have hs := hsub_all {u : V | u ≠ v}
            rcases ih (r - 1) (by omega) (H.induce {u : V | u ≠ v}) hcard_sub (by omega) (by omega) hs.1 hs.2.1 hs.2.2 with
              hdel_ok | ⟨A0, B0, hd0, hA0, hAB0, hB0hi, hdA0, hdB0, hbd0⟩
            · left
              refine ⟨?_, fun hDpos => ?_⟩
              · have hmul : k * (r - 1 - 1) + k = k * (r - 1) := by
                  have : 1 ≤ r - 1 := by omega
                  cases hm : r - 1 with
                  | zero => omega
                  | succ m => simp [Nat.mul_succ]
                omega
              · have hd2 := hdel_ok.2 hDpos
                rw [if_neg hr_lo]
                split_ifs at hd2 with hrm1
                · have hreq : r = 2 * k + 1 := by omega
                  subst hreq
                  have h2k : 2 * k + 1 - 1 = 2 * k := by omega
                  rw [h2k] at hd2 ⊢
                  have hDle : (4 * k * k - t_max * t_max - 14 * k) * (2 * k - 1) ≤ 4 * k * (2 * k - 1) * (2 * k) := by
                    have h1' : 4 * k * k - t_max * t_max - 14 * k ≤ 4 * k * (2 * k) := by
                      have : 4 * k * k - t_max * t_max - 14 * k ≤ 4 * k * k := by omega
                      have : 4 * k * k ≤ 4 * k * (2 * k) := Nat.mul_le_mul_left _ (by omega)
                      omega
                    calc (4 * k * k - t_max * t_max - 14 * k) * (2 * k - 1)
                        ≤ (4 * k * (2 * k)) * (2 * k - 1) := Nat.mul_le_mul_right _ h1'
                      _ = 4 * k * (2 * k - 1) * (2 * k) := by ring
                  zify [show 1 ≤ 2 * k by omega, show t_max * t_max + 14 * k ≤ 4 * k * k by omega,
                        show t_max * t_max ≤ 4 * k * k by omega,
                        show 14 * k ≤ 4 * k * k - t_max * t_max by omega, hDle] at hd2 ⊢
                  nlinarith
                · have hle_sub : (4 * k * k - t_max * t_max - 14 * k) * (2 * k - 1) ≤ 4 * k * (2 * k - 1) * (r - 1 - 1) := by
                    have : 4 * k * k - t_max * t_max - 14 * k ≤ 4 * k * (r - 1 - 1) := by
                      have h1' : 4 * k * k - t_max * t_max - 14 * k ≤ 4 * k * k := by omega
                      have h2' : 4 * k * k ≤ 4 * k * (r - 1 - 1) := Nat.mul_le_mul_left _ (by omega)
                      omega
                    calc (4 * k * k - t_max * t_max - 14 * k) * (2 * k - 1)
                        ≤ (4 * k * (r - 1 - 1)) * (2 * k - 1) := Nat.mul_le_mul_right _ this
                      _ = 4 * k * (2 * k - 1) * (r - 1 - 1) := by ring
                  have hle_sub2 : (4 * k * k - t_max * t_max - 14 * k) * (2 * k - 1) ≤ 4 * k * (2 * k - 1) * (r - 1) :=
                    hle_sub.trans (Nat.mul_le_mul_left _ (by omega))
                  have hadd : 4 * k * (2 * k - 1) * (r - 1 - 1) + 4 * k * (2 * k - 1) = 4 * k * (2 * k - 1) * (r - 1) := by
                    have : 1 ≤ r - 1 := by omega
                    cases hm : r - 1 with
                    | zero => omega
                    | succ m => simp [Nat.mul_succ]
                  have hdeg_mul : 4 * (2 * k - 1) * H.degree v ≤ 4 * k * (2 * k - 1) := by
                    have : 4 * (2 * k - 1) * H.degree v ≤ 4 * (2 * k - 1) * k := Nat.mul_le_mul_left _ hv_deg
                    have : 4 * (2 * k - 1) * k = 4 * k * (2 * k - 1) := by ring
                    omega
                  rw [hdel, Nat.mul_add]
                  omega
            · right
              have hAB0_le : A0.card + B0.card ≤ r - 1 := by
                have h1 := Finset.card_union_of_disjoint hd0
                have hle : (A0 ∪ B0).card ≤ Fintype.card {u : V // u ≠ v} := Finset.card_le_univ (A0 ∪ B0)
                rw [hcard_sub] at hle
                omega
              obtain ⟨hd', hcA', hcB', hdA', hdB'⟩ := lift_dfly_core hd0 hdA0 hdB0
              have hcomb := combine_subB_linear k r (r - 1) 2 A0.card B0.card
                (H.induce {u : V | u ≠ v}).edgeFinset.card (H.degree v)
                (by omega) hAB0_le (by omega) (by omega) hbd0 (by nlinarith)
              refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
              rw [hcA', hcB', hdel]; exact hcomb

/-- **MASTER `CaseA` DICHOTOMY** for `2*k <= V <= 6*k - 2` (`k >= 250`):
Either `H` has an AsymDFLY core (`SubB`, `2*k + 1 <= 6*a`), OR `H` has a Williamson-peeled
bound `4*e(H) + 4*k^2 <= 4*k*V + t^2 + 8*k` (`3 <= t <= 2*k`) with a Williamson panconnected
subset `H0` of size `t` whenever `2*k + 1 <= 6*t`! -/
theorem c_odd_free_1C_2B_dichotomy {k m_max : ℕ} (hk : 5 ≤ k) (hm_max : m_max ≤ 4 * k - 5)
    (hvz : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m_max →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
        ∃ v : Fin r, H.degree v ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {m : ℕ} (hm : Fintype.card V = m) (hm_lo : 2 * k ≤ m) (hm_hi : m ≤ m_max)
    (hind : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ 3 * k + 1)
    (hno : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) :
    (∃ A B : Finset V, Disjoint A B ∧ 4 * k + 1 ≤ 5 * A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
      (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
      (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
      (8 * H.edgeFinset.card ≤ m * m + 4 * A.card * B.card + 4 * m ∨
       8 * H.edgeFinset.card ≤ (A.card + B.card) * (A.card + B.card) + 4 * A.card * B.card +
         8 * k * (m - (A.card + B.card)) + 4 * m)) ∨
    (∃ t : ℕ, 3 ≤ t ∧ t ≤ 2 * k ∧
      4 * H.edgeFinset.card + 4 * k * k ≤ 4 * k * m + t * t + 10 * k ∧
      (4 ≤ t →
        ∃ H0 : Finset V, H0.card = t ∧ ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card)) := by
  classical
  let WillSizes : Finset ℕ := (Finset.Icc 3 (2 * k)).filter (fun s =>
    ∃ H0 : Finset V, H0.card = s ∧ ∀ u ∈ H0, (s + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card)
  let Tset := insert 3 WillSizes
  have hTne : Tset.Nonempty := Finset.insert_nonempty 3 WillSizes
  let t := Tset.max' hTne
  have ht_lo : 3 ≤ t := Finset.le_max' Tset 3 (Finset.mem_insert_self 3 WillSizes)
  have ht_hi : t ≤ 2 * k := by
    have hmem := Finset.max'_mem Tset hTne
    rcases Finset.mem_insert.mp hmem with h3 | hW
    · omega
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hW).1).2
  have hnowill : ∀ H0 : Finset V, t < H0.card → H0.card ≤ 2 * k →
      (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card) → False := by
    intro H0 hgt hle hdeg
    have hmem : H0.card ∈ Tset := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, ⟨H0, rfl, hdeg⟩⟩)
    have := Finset.le_max' Tset H0.card hmem
    omega
  rcases merged_1C_2B_ind hk hm_max ht_lo ht_hi hvz m H hm (by omega) hm_hi hind hno hnowill with
    hbd | ⟨A, B, hd, hA, hAB, hBhi, hdA, hdB, hbd⟩
  · right
    refine ⟨t, ht_lo, ht_hi, ?_, ?_⟩
    · by_cases hD : t * t + 14 * k < 4 * k * k
      · have h2 := hbd.2 hD
        by_cases hm2k : m = 2 * k
        · rw [if_pos (by omega)] at h2
          rw [hm2k] at h2 ⊢
          have hdiv : 4 * H.edgeFinset.card ≤ 4 * k * k + t * t + 10 * k := by
            have : (4 * H.edgeFinset.card) * (2 * k - 1) ≤ (4 * k * k + t * t + 10 * k) * (2 * k - 1) := by
              have : 4 * (2 * k - 1) * H.edgeFinset.card = 4 * H.edgeFinset.card * (2 * k - 1) := by ring
              omega
            exact Nat.le_of_mul_le_mul_right this (by omega)
          nlinarith
        · rw [if_neg (by omega)] at h2
          have hdiv : 4 * H.edgeFinset.card ≤ 4 * k * (m - 1) - (4 * k * k - t * t - 14 * k) := by
            have : (4 * H.edgeFinset.card) * (2 * k - 1) ≤
                (4 * k * (m - 1) - (4 * k * k - t * t - 14 * k)) * (2 * k - 1) := by
              rw [Nat.sub_mul]
              have h1 : 4 * (2 * k - 1) * H.edgeFinset.card = 4 * H.edgeFinset.card * (2 * k - 1) := by ring
              have h2' : 4 * k * (2 * k - 1) * (m - 1) = 4 * k * (m - 1) * (2 * k - 1) := by ring
              omega
            exact Nat.le_of_mul_le_mul_right this (by omega)
          have hDle : 4 * k * k - t * t - 14 * k ≤ 4 * k * (m - 1) := by
            have h1' : 4 * k * k - t * t - 14 * k ≤ 4 * k * k := by omega
            have h2' : 4 * k * k ≤ 4 * k * (m - 1) := Nat.mul_le_mul_left _ (by omega)
            omega
          zify [show 1 ≤ m by omega, show t * t + 14 * k ≤ 4 * k * k by omega,
                show t * t ≤ 4 * k * k by omega, show 14 * k ≤ 4 * k * k - t * t by omega, hDle] at hdiv ⊢
          nlinarith
      · have h1 := hbd.1
        have hkm : 4 * H.edgeFinset.card ≤ 4 * k * (m - 1) := by
          have : 4 * (k * (m - 1)) = 4 * k * (m - 1) := by ring
          omega
        zify [show 1 ≤ m by omega] at hkm ⊢
        nlinarith
    · intro hbig
      have hmem := Finset.max'_mem Tset hTne
      rcases Finset.mem_insert.mp hmem with h3 | hW
      · omega
      · exact (Finset.mem_filter.mp hW).2
  · left
    exact ⟨A, B, hd, by omega, hAB, hBhi, hdA, hdB, hbd⟩

end OddCaseAR2

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro n m hn hodd hm1 hm_hi hvz H _ hind hno
  rcases hodd with ⟨k, rfl⟩
  have hk : 40 ≤ k := by omega
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  have hvz' : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m → ∀ (G' : SimpleGraph (Fin r)) [DecidableRel G'.Adj],
      (∀ v : Fin r, (G'.induce {u | u ≠ v}).Connected) → ¬ G'.IsBipartite →
      (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (SimpleGraph.cycleGraph L).IsContained G') → ∃ v : Fin r, G'.degree v ≤ k := by
    intro r hr1 hr2 G' _ hc hnb hno'
    simpa [hdiv] using hvz r hr1 hr2 G' hc hnb hno'
  constructor
  · intro T
    classical
    rw [hdiv]
    by_cases hT0 : T.card = 0
    · have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
      have he0 : (H.induce (T : Set (Fin m))).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _; induction e using Sym2.ind with
        | _ a _ =>
          have ha : a.val ∈ (∅ : Finset (Fin m)) := hTe ▸ a.2
          exact Finset.notMem_empty _ ha
      omega
    · have hTm : T.card ≤ m := by
        have := Finset.card_le_univ T; simpa only [Fintype.card_fin] using this
      have hnoT : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (SimpleGraph.cycleGraph L).IsContained (H.induce (T : Set (Fin m))) := by
        intro L hL ho ⟨c⟩
        exact hno L hL ho ⟨⟨⟨fun i => (c i).val, fun h => c.toHom.map_rel' h⟩,
          fun _ _ h => c.injective (Subtype.ext h)⟩⟩
      have hcb := OddCaseAR2.c_odd_free_crude_bound (by omega) (by omega : m ≤ 6 * k) hvz'
        T.card (H.induce (T : Set (Fin m))) (by simp) (by omega) hTm hnoT
      rw [if_neg (by omega)] at hcb
      have hmul : k * (T.card - 1) ≤ k * T.card := Nat.mul_le_mul_left k (Nat.sub_le T.card 1)
      have h4k : 4 * k * (T.card - 1) = 4 * (k * (T.card - 1)) := by ring
      omega
  · by_cases hle : m ≤ 2 * k
    · left
      have hcb := OddCaseAR2.c_odd_free_crude_bound (by omega) (by omega : m ≤ 6 * k) hvz' m H (Fintype.card_fin m) hm1 (le_refl m) hno
      rw [if_neg (by omega)] at hcb
      have hmul : k * (m - 1) ≤ k * m := Nat.mul_le_mul_left k (Nat.sub_le m 1)
      have h4k : (4 * k) * (m - 1) = 4 * (k * (m - 1)) := by ring
      rw [hdiv]; exact ⟨by omega, by omega⟩
    · right
      have hind' : ∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ 3 * k + 1 :=
        fun S hS => by have := hind S hS; omega
      have hdic := OddCaseAR2.c_odd_free_1C_2B_dichotomy (by omega) (by omega : m ≤ 4 * k - 5) hvz' H
        (Fintype.card_fin m) (by omega) (le_refl m) hind' hno
      refine ⟨by omega, ?_⟩
      rcases hdic with ⟨A, B, hd, hA5, hAB, hBhi, hdA, hdB, hbd⟩ | ⟨t, ht3, hthi, hbd, hwill⟩
      · left
        refine ⟨A, B, hd, by omega, hAB, by omega, hdA, hdB, ?_⟩
        rcases hbd with hsq | hlin
        · left; simpa [sq] using hsq
        · right
          have h4n : 4 * (2 * k + 1 - 1) = 8 * k := by omega
          rw [h4n]; simpa [sq] using hlin
      · right
        refine ⟨t, ht3, by omega, ?_, hwill⟩
        have h1 : 2 * k + 1 - 1 = 2 * k := by omega
        rw [h1]
        have h2 : (2 * k) ^ 2 = 4 * k * k := by ring
        have h3 : 2 * (2 * k) * m = 4 * k * m := by ring
        have h4 : t ^ 2 = t * t := by ring
        have h5 : 5 * (2 * k) = 10 * k := by ring
        omega
