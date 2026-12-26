import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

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

private lemma bip_peel_dp_dichotomy {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ts : ℕ} (hts : 1 ≤ ts)
    (bdp : ℕ → ℕ → ℕ)
    (hbase : ∀ a b, a < ts → a ≤ b → a * b ≤ bdp a b)
    (hstep : ∀ a b, ts ≤ a → a ≤ b →
      bdp (a - 1) b + (b + 1) / 2 ≤ bdp a b ∧
      bdp (min a (b - 1)) (max a (b - 1)) + (a + 1) / 2 ≤ bdp a b) :
    ∀ (s : ℕ) (X Y : Finset V), X.card + Y.card ≤ s → Disjoint X Y →
      (∑ x ∈ X, (Y.filter (G.Adj x)).card ≤ bdp (min X.card Y.card) (max X.card Y.card)) ∨
      (∃ A B : Finset V, ((A ⊆ X ∧ B ⊆ Y) ∨ (A ⊆ Y ∧ B ⊆ X)) ∧
        Disjoint A B ∧ ts ≤ A.card ∧ A.card ≤ B.card ∧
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
        (∑ x ∈ P, (Q.filter (G.Adj x)).card ≤ bdp P.card Q.card) ∨
        (∃ A B : Finset V, ((A ⊆ P ∧ B ⊆ Q) ∨ (A ⊆ Q ∧ B ⊆ P)) ∧
          Disjoint A B ∧ ts ≤ A.card ∧ A.card ≤ B.card ∧
          (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) ∧
          (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) ∧
          2 * (∑ x ∈ P, (Q.filter (G.Adj x)).card) ≤ P.card * Q.card + A.card * B.card + P.card + Q.card) by
      by_cases hXY : X.card ≤ Y.card
      · rcases hle X Y hs hdisj hXY with h1 | h2
        · left; rw [min_eq_left hXY, max_eq_right hXY]; exact h1
        · right; exact h2
      · rcases hle Y X (by omega) hdisj.symm (by omega) with h1 | ⟨A, B, hsub, hd, hA, hAB, hdA, hdB, hbd⟩
        · left; rw [min_eq_right (by omega), max_eq_left (by omega), bip_edge_sum_symm]; exact h1
        · right
          refine ⟨A, B, hsub.symm, hd, hA, hAB, hdA, hdB, ?_⟩
          rw [bip_edge_sum_symm, mul_comm X.card Y.card]; omega
    intro P Q hsPQ hdisjPQ hPQ
    by_cases hPt : P.card < ts
    · left
      have htriv : ∑ x ∈ P, (Q.filter (G.Adj x)).card ≤ P.card * Q.card := by
        calc ∑ x ∈ P, (Q.filter (G.Adj x)).card
            ≤ ∑ _x ∈ P, Q.card := Finset.sum_le_sum (fun x _ => Finset.card_filter_le _ _)
          _ = P.card * Q.card := by rw [Finset.sum_const, smul_eq_mul]
      exact le_trans htriv (hbase P.card Q.card hPt hPQ)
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
          have hP'sub : P' ⊆ P := Finset.erase_subset x P
          have hdisj' : Disjoint P' Q := Finset.disjoint_of_subset_left hP'sub hdisjPQ
          have hsum_eq : ∑ u ∈ P, (Q.filter (G.Adj u)).card =
              ∑ u ∈ P', (Q.filter (G.Adj u)).card + (Q.filter (G.Adj x)).card := by
            dsimp only [P']; rw [← Finset.add_sum_erase P _ hxP]; omega
          rcases ih P' Q (by omega) hdisj' with h1 | ⟨A, B, hsub, hd, hA, hAB, hdA, hdB, hbd⟩
          · left
            have hmin : min P'.card Q.card = P.card - 1 := by rw [hP'c]; exact min_eq_left (by omega)
            have hmax : max P'.card Q.card = Q.card := by rw [hP'c]; exact max_eq_right (by omega)
            rw [hmin, hmax] at h1
            have hs1 := (hstep P.card Q.card (by omega) hPQ).1
            omega
          · right
            have hsub' : (A ⊆ P ∧ B ⊆ Q) ∨ (A ⊆ Q ∧ B ⊆ P) := by
              rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subset.trans h1 hP'sub, h2⟩
              · exact Or.inr ⟨h1, Subset.trans h2 hP'sub⟩
            refine ⟨A, B, hsub', hd, hA, hAB, hdA, hdB, ?_⟩
            have hmul : P'.card * Q.card + Q.card = P.card * Q.card := by
              rw [hP'c]; have hp1 : 1 ≤ P.card := by omega
              zify [hp1]; ring
            omega
        · let Q' := Q.erase y
          have hQ'c : Q'.card = Q.card - 1 := Finset.card_erase_of_mem hyQ
          have hQ'sub : Q' ⊆ Q := Finset.erase_subset y Q
          have hdisj' : Disjoint P Q' := Finset.disjoint_of_subset_right hQ'sub hdisjPQ
          have hsum_eq : ∑ u ∈ P, (Q.filter (G.Adj u)).card =
              ∑ u ∈ P, (Q'.filter (G.Adj u)).card + (P.filter (G.Adj y)).card := by
            dsimp only [Q']; rw [bip_edge_sum_symm G P Q, bip_edge_sum_symm G P (Q.erase y), ← Finset.add_sum_erase Q _ hyQ]; omega
          rcases ih P Q' (by omega) hdisj' with h1 | ⟨A, B, hsub, hd, hA, hAB, hdA, hdB, hbd⟩
          · left
            rw [hQ'c] at h1
            have hs2 := (hstep P.card Q.card (by omega) hPQ).2
            omega
          · right
            have hsub' : (A ⊆ P ∧ B ⊆ Q) ∨ (A ⊆ Q ∧ B ⊆ P) := by
              rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1, Subset.trans h2 hQ'sub⟩
              · exact Or.inr ⟨Subset.trans h1 hQ'sub, h2⟩
            refine ⟨A, B, hsub', hd, hA, hAB, hdA, hdB, ?_⟩
            have hmul : P.card * Q'.card + P.card = P.card * Q.card := by
              rw [hQ'c]; have hq1 : 1 ≤ Q.card := by omega
              zify [hq1]; ring
            omega

theorem fa_dp_ind {k m_max ts t_max : ℕ} (hk : 5 ≤ k) (hm_max : m_max ≤ 4 * k - 5)
    (hts : 1 ≤ ts) (_ht_lo : 3 ≤ t_max) (_ht_hi : t_max ≤ 2 * k)
    (bdp : ℕ → ℕ → ℕ) (dp : ℕ → ℕ)
    (hbdp_base : ∀ a b, a < ts → a ≤ b → a * b ≤ bdp a b)
    (hbdp_step : ∀ a b, ts ≤ a → a ≤ b →
      bdp (a - 1) b + (b + 1) / 2 ≤ bdp a b ∧
      bdp (min a (b - 1)) (max a (b - 1)) + (a + 1) / 2 ≤ bdp a b)
    (hdp_2 : 1 ≤ dp 2)
    (hdp_mono : ∀ a b, a ≤ b → b ≤ m_max → dp a ≤ dp b)
    (hdp_cut : ∀ a b, 2 ≤ a → 2 ≤ b → a + b - 1 ≤ m_max → dp a + dp b ≤ dp (a + b - 1))
    (hdp_bip : ∀ a b, a ≤ b → b ≤ 3 * k + 1 → a + b ≤ m_max → bdp a b ≤ dp (a + b))
    (hdp_will_base : ∀ r, 1 ≤ r → r ≤ t_max → r * (r - 1) / 2 ≤ dp r)
    (hdp_will_step : ∀ r, t_max < r → r ≤ 2 * k → dp (r - 1) + (r + 1) / 2 ≤ dp r)
    (hdp_vz : ∀ r, 2 * k + 1 ≤ r → r ≤ m_max → dp (r - 1) + k ≤ dp r)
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
      (H.edgeFinset.card ≤ dp r) ∨
      (∃ A B : Finset V, Disjoint A B ∧ ts ≤ A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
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
      omega
    · have hr2 : 2 ≤ Fintype.card V := by omega
      have hsub_props : ∀ (U : Set V),
          (∀ S : Finset ↑U, (∀ u ∈ S, ∀ v ∈ S, ¬ (H.induce U).Adj u v) → S.card ≤ 3 * k + 1) ∧
          (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H.induce U)) ∧
          (∀ H0 : Finset ↑U, t_max < H0.card → H0.card ≤ 2 * k →
            (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter ((H.induce U).Adj u)).card) → False) := by
        intro U
        refine ⟨fun S hS => ?_, fun L hL ho hc => hno L hL ho (copy_induce_to_graph hc),
          fun H0 hgt hle hdeg => ?_⟩
        · simpa using hind (S.map ⟨Subtype.val, Subtype.val_injective⟩) (by
            intro u hu v hv
            obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
            exact hS u' hu' v' hv')
        · refine hnowill (H0.map ⟨Subtype.val, Subtype.val_injective⟩) (by simpa using hgt)
            (by simpa using hle) (fun x hx => ?_)
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
          have h1' := hdeg u hu
          have hcard : ((H0.map ⟨Subtype.val, Subtype.val_injective⟩).filter (H.Adj u.val)).card =
              (H0.filter ((H.induce U).Adj u)).card := by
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
          simpa [hcard] using h1'
      have hcrude_sub : ∀ (U : Set V) [Fintype ↑U], 1 ≤ Fintype.card ↑U → Fintype.card ↑U ≤ r →
          (H.induce U).edgeFinset.card ≤ k * (Fintype.card ↑U - 1) := by
        intro U _ h1U hleU
        have hc := c_odd_free_crude_bound hk (by omega : m_max ≤ 6 * k) hvz (Fintype.card ↑U)
          (H.induce U) rfl h1U (by omega) (hsub_props U).2.1
        rw [if_neg (by omega)] at hc
        have h4k : 4 * k * (Fintype.card ↑U - 1) = 4 * (k * (Fintype.card ↑U - 1)) := by ring
        omega
      rcases GraphLib.exists_split_or_twoConn H hr2 with
        ⟨A, B, hcov, hinter, hA1, hAlt, hB1, hBlt, hno_cross⟩ |
        ⟨A, B, c, hcov, hinter, hA2, hAlt, hB2, hBlt, hno_cross⟩ |
        ⟨hcard2, _⟩ |
        h2conn
      · -- Case 1: Disconnected split A ⊔ B = V
        have hsum : A.card + B.card = r := by
          have := Finset.card_union_add_card_inter A B; rw [hcov, hinter] at this; simp at this; omega
        have he_split : H.edgeFinset.card =
            (H.induce (A : Set V)).edgeFinset.card + (H.induce (B : Set V)).edgeFinset.card :=
          GraphLib.card_edgeFinset_split H A B hcov (by rw [hinter]; simp)
            (fun x hx y hy _ _ => hno_cross x hx y hy)
        have hAc : Fintype.card ↑(A : Set V) = A.card := Fintype.card_coe A
        have hBc : Fintype.card ↑(B : Set V) = B.card := Fintype.card_coe B
        rcases ih A.card (by omega) (H.induce (A : Set V)) hAc (by omega) (by omega)
            (hsub_props _).1 (hsub_props _).2.1 (hsub_props _).2.2 with hA_ok | ⟨A1, B1, hd1, hA1l, hAB1, hB1h, hdA1, hdB1, hbd1⟩
        · rcases ih B.card (by omega) (H.induce (B : Set V)) hBc (by omega) (by omega)
              (hsub_props _).1 (hsub_props _).2.1 (hsub_props _).2.2 with hB_ok | ⟨A2, B2, hd2, hA2l, hAB2, hB2h, hdA2, hdB2, hbd2⟩
          · left
            by_cases hA_eq1 : A.card = 1
            · have heA0 : (H.induce (A : Set V)).edgeFinset.card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro e he; induction e using Sym2.ind with
                | _ x y =>
                  have hadj := SimpleGraph.mem_edgeFinset.mp he
                  have : x = y := Fintype.card_le_one_iff.mp (by omega) x y
                  subst this; exact (H.induce _).loopless.irrefl x hadj
              have := hdp_mono B.card r (by omega) hrhi; omega
            · by_cases hB_eq1 : B.card = 1
              · have heB0 : (H.induce (B : Set V)).edgeFinset.card = 0 := by
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro e he; induction e using Sym2.ind with
                  | _ x y =>
                    have hadj := SimpleGraph.mem_edgeFinset.mp he
                    have : x = y := Fintype.card_le_one_iff.mp (by omega) x y
                    subst this; exact (H.induce _).loopless.irrefl x hadj
                have := hdp_mono A.card r (by omega) hrhi; omega
              · have hc1 := hdp_cut A.card B.card (by omega) (by omega) (by omega)
                have hc2 := hdp_mono (A.card + B.card - 1) r (by omega) hrhi
                omega
          · right
            have hle_ab : A2.card + B2.card ≤ B.card := by
              rw [← Finset.card_union_of_disjoint hd2]; simpa [hBc] using Finset.card_le_univ (A2 ∪ B2)
            have heA := hcrude_sub (A : Set V) (by omega) (by omega)
            rw [hAc] at heA
            have h8k : 8 * k * (A.card - 1) = 8 * (k * (A.card - 1)) := by ring
            have hcomb := combine_subB_linear k r B.card A.card A2.card B2.card
              (H.induce (B : Set V)).edgeFinset.card (H.induce (A : Set V)).edgeFinset.card
              (by omega) hle_ab (by omega) (by omega) hbd2 (by omega)
            obtain ⟨hd', hA', hB', hdA', hdB'⟩ := lift_dfly_core hd2 hdA2 hdB2
            refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
            rcases hcomb with hsq | hlin
            · left; rw [hA', hB']; omega
            · right; rw [hA', hB']; omega
        · right
          have hle_ab : A1.card + B1.card ≤ A.card := by
            rw [← Finset.card_union_of_disjoint hd1]; simpa [hAc] using Finset.card_le_univ (A1 ∪ B1)
          have heB := hcrude_sub (B : Set V) (by omega) (by omega)
          rw [hBc] at heB
          have h8k : 8 * k * (B.card - 1) = 8 * (k * (B.card - 1)) := by ring
          have hcomb := combine_subB_linear k r A.card B.card A1.card B1.card
            (H.induce (A : Set V)).edgeFinset.card (H.induce (B : Set V)).edgeFinset.card
            (by omega) hle_ab (by omega) (by omega) hbd1 (by omega)
          obtain ⟨hd', hA', hB', hdA', hdB'⟩ := lift_dfly_core hd1 hdA1 hdB1
          refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
          rcases hcomb with hsq | hlin
          · left; rw [hA', hB']; omega
          · right; rw [hA', hB']; omega
      · -- Case 2: Cut-vertex split A ∪ B = V, A ∩ B = {c}
        have hsum : A.card + B.card = r + 1 := by
          have := Finset.card_union_add_card_inter A B; rw [hcov, hinter] at this; simp at this; omega
        have he_split : H.edgeFinset.card =
            (H.induce (A : Set V)).edgeFinset.card + (H.induce (B : Set V)).edgeFinset.card :=
          GraphLib.card_edgeFinset_split H A B hcov (by rw [hinter]; simp)
            (fun x hx y hy hxc hyc => hno_cross x hx y hy
              (fun h => hxc (by rw [h]; exact (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self c)).2))
              (fun h => hyc (by rw [h]; exact (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self c)).1)))
        have hAc : Fintype.card ↑(A : Set V) = A.card := Fintype.card_coe A
        have hBc : Fintype.card ↑(B : Set V) = B.card := Fintype.card_coe B
        rcases ih A.card (by omega) (H.induce (A : Set V)) hAc (by omega) (by omega)
            (hsub_props _).1 (hsub_props _).2.1 (hsub_props _).2.2 with hA_ok | ⟨A1, B1, hd1, hA1l, hAB1, hB1h, hdA1, hdB1, hbd1⟩
        · rcases ih B.card (by omega) (H.induce (B : Set V)) hBc (by omega) (by omega)
              (hsub_props _).1 (hsub_props _).2.1 (hsub_props _).2.2 with hB_ok | ⟨A2, B2, hd2, hA2l, hAB2, hB2h, hdA2, hdB2, hbd2⟩
          · left
            have hc := hdp_cut A.card B.card (by omega) (by omega) (by omega)
            rw [show A.card + B.card - 1 = r by omega] at hc; omega
          · right
            have hle_ab : A2.card + B2.card ≤ B.card := by
              rw [← Finset.card_union_of_disjoint hd2]; simpa [hBc] using Finset.card_le_univ (A2 ∪ B2)
            have heA := hcrude_sub (A : Set V) (by omega) (by omega)
            rw [hAc] at heA
            have h8k : 8 * k * (A.card - 1) = 8 * (k * (A.card - 1)) := by ring
            have hcomb := combine_subB_linear k r B.card A.card A2.card B2.card
              (H.induce (B : Set V)).edgeFinset.card (H.induce (A : Set V)).edgeFinset.card
              (by omega) hle_ab (by omega) (by omega) hbd2 (by omega)
            obtain ⟨hd', hA', hB', hdA', hdB'⟩ := lift_dfly_core hd2 hdA2 hdB2
            refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
            rcases hcomb with hsq | hlin
            · left; rw [hA', hB']; omega
            · right; rw [hA', hB']; omega
        · right
          have hle_ab : A1.card + B1.card ≤ A.card := by
            rw [← Finset.card_union_of_disjoint hd1]; simpa [hAc] using Finset.card_le_univ (A1 ∪ B1)
          have heB := hcrude_sub (B : Set V) (by omega) (by omega)
          rw [hBc] at heB
          have h8k : 8 * k * (B.card - 1) = 8 * (k * (B.card - 1)) := by ring
          have hcomb := combine_subB_linear k r A.card B.card A1.card B1.card
            (H.induce (A : Set V)).edgeFinset.card (H.induce (B : Set V)).edgeFinset.card
            (by omega) hle_ab (by omega) (by omega) hbd1 (by omega)
          obtain ⟨hd', hA', hB', hdA', hdB'⟩ := lift_dfly_core hd1 hdA1 hdB1
          refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
          rcases hcomb with hsq | hlin
          · left; rw [hA', hB']; omega
          · right; rw [hA', hB']; omega
      · -- Case 3: |V| = 2
        left
        have hr_eq2 : r = 2 := by omega
        subst hr_eq2
        have hsum := H.sum_degrees_eq_twice_card_edges
        have hdeg : ∑ v : V, H.degree v ≤ 2 := by
          calc ∑ v : V, H.degree v ≤ ∑ _v : V, 1 := Finset.sum_le_sum (fun v _ => by
                have := H.degree_lt_card_verts v; omega)
            _ = 2 := by simp [hr]
        omega
      · -- Case 4: 2-connected (`r >= 3`)
        by_cases hbip : H.IsBipartite
        · obtain ⟨col⟩ := hbip
          let X : Finset V := Finset.univ.filter (fun v => col v = 0)
          let Y : Finset V := Finset.univ.filter (fun v => col v = 1)
          have hXY_disj : Disjoint X Y := by
            rw [Finset.disjoint_left]; intro v hvX hvY
            have h0 := (Finset.mem_filter.mp hvX).2
            have h1' := (Finset.mem_filter.mp hvY).2
            rw [h0] at h1'; exact absurd h1' (by decide)
          have hXY_card : X.card + Y.card = r := by
            have hu : X ∪ Y = Finset.univ := by
              ext v; simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact fin2_cases (col v)
            rw [← Finset.card_union_of_disjoint hXY_disj, hu, Finset.card_univ, hr]
          have hX_ind : X.card ≤ 3 * k + 1 := hind X (fun u hu v hv hadj => by
            have h0 := (Finset.mem_filter.mp hu).2; have h1' := (Finset.mem_filter.mp hv).2
            exact col.valid hadj (h0.trans h1'.symm))
          have hY_ind : Y.card ≤ 3 * k + 1 := hind Y (fun u hu v hv hadj => by
            have h0 := (Finset.mem_filter.mp hu).2; have h1' := (Finset.mem_filter.mp hv).2
            exact col.valid hadj (h0.trans h1'.symm))
          have hedge_eq := bip_card_edgeFinset_eq H col
          rcases bip_peel_dp_dichotomy H hts bdp hbdp_base hbdp_step r X Y (by omega) hXY_disj with
            hdp_ok | ⟨A, B, hsub, hd, hA, hAB, hdA, hdB, hbd⟩
          · left
            have hsum_mm : min X.card Y.card + max X.card Y.card = r := by
              have := min_add_max X.card Y.card; omega
            have hdp_b := hdp_bip (min X.card Y.card) (max X.card Y.card) (min_le_max)
              (max_le hX_ind hY_ind) (by omega)
            rw [hsum_mm] at hdp_b
            change H.edgeFinset.card ≤ dp r; rw [hedge_eq]; exact le_trans hdp_ok hdp_b
          · right
            have hB_le : B.card ≤ 3 * k + 1 := by
              rcases hsub with ⟨_, hBY⟩ | ⟨_, hBX⟩
              · exact le_trans (Finset.card_le_card hBY) hY_ind
              · exact le_trans (Finset.card_le_card hBX) hX_ind
            refine ⟨A, B, hd, hA, hAB, hB_le, hdA, hdB, Or.inl ?_⟩
            rw [← hedge_eq] at hbd
            have h4xy : 4 * (X.card * Y.card) ≤ r * r := by
              have : (4 * (X.card * Y.card) : ℤ) ≤ (r : ℤ) * (r : ℤ) := by
                have hsumz : (X.card : ℤ) + (Y.card : ℤ) = (r : ℤ) := by exact_mod_cast hXY_card
                nlinarith [sq_nonneg ((X.card : ℤ) - (Y.card : ℤ))]
              exact_mod_cast this
            have h4ab : 4 * A.card * B.card = 4 * (A.card * B.card) := by ring
            omega
        · -- Non-bipartite 2-connected!
          by_cases hr_t : r ≤ t_max
          · left
            have hsum := H.sum_degrees_eq_twice_card_edges
            have hdeg : ∑ v : V, H.degree v ≤ r * (r - 1) := by
              calc ∑ v : V, H.degree v ≤ ∑ _v : V, (r - 1) := Finset.sum_le_sum (fun v _ => by
                    have := H.degree_lt_card_verts v; omega)
                _ = r * (r - 1) := by simp [hr]
            have hle : H.edgeFinset.card ≤ r * (r - 1) / 2 := by omega
            exact le_trans hle (hdp_will_base r h1 hr_t)
          · by_cases hr_2k : r ≤ 2 * k
            · have hlow : ∃ v : V, H.degree v ≤ (r + 1) / 2 := by
                by_contra hall; push Not at hall
                refine hnowill Finset.univ (by simp [hr]; omega) (by simp [hr]; omega) (fun u _ => ?_)
                have hu := hall u
                have hfeq : (Finset.univ.filter (H.Adj u)).card = H.degree u := by
                  rw [← H.card_neighborFinset_eq_degree]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
                rw [hfeq]; simp [hr]; omega
              obtain ⟨v, hvdeg⟩ := hlow
              have hdel := card_edgeFinset_del_vertex H v
              have hcard_del : Fintype.card {u : V // u ≠ v} = r - 1 := by
                have h1' : Fintype.card {u : V // u ≠ v} = (Finset.univ.erase v).card :=
                  Fintype.card_of_subtype (Finset.univ.erase v) (fun u => by simp)
                rw [h1', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hr]
              rcases ih (r - 1) (by omega) (H.induce {u | u ≠ v}) hcard_del (by omega) (by omega)
                  (hsub_props _).1 (hsub_props _).2.1 (hsub_props _).2.2 with hok | ⟨A1, B1, hd1, hA1l, hAB1, hB1h, hdA1, hdB1, hbd1⟩
              · left
                have hst := hdp_will_step r (by omega) hr_2k
                omega
              · right
                have hle_ab : A1.card + B1.card ≤ r - 1 := by
                  rw [← Finset.card_union_of_disjoint hd1, ← hcard_del]; exact Finset.card_le_univ (A1 ∪ B1)
                have hcomb := combine_subB_linear k r (r - 1) 2 A1.card B1.card
                  (H.induce {u | u ≠ v}).edgeFinset.card (H.degree v)
                  (by omega) hle_ab (by omega) (by omega) hbd1 (by omega)
                obtain ⟨hd', hA', hB', hdA', hdB'⟩ := lift_dfly_core hd1 hdA1 hdB1
                refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
                rcases hcomb with hsq | hlin
                · left; rw [hA', hB']; omega
                · right; rw [hA', hB']; omega
            · obtain ⟨v, hvdeg⟩ := apply_vz_oracle H hr (by omega) hrhi h2conn hbip hno hvz
              have hdel := card_edgeFinset_del_vertex H v
              have hcard_del : Fintype.card {u : V // u ≠ v} = r - 1 := by
                have h1' : Fintype.card {u : V // u ≠ v} = (Finset.univ.erase v).card :=
                  Fintype.card_of_subtype (Finset.univ.erase v) (fun u => by simp)
                rw [h1', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hr]
              rcases ih (r - 1) (by omega) (H.induce {u | u ≠ v}) hcard_del (by omega) (by omega)
                  (hsub_props _).1 (hsub_props _).2.1 (hsub_props _).2.2 with hok | ⟨A1, B1, hd1, hA1l, hAB1, hB1h, hdA1, hdB1, hbd1⟩
              · left
                have hst := hdp_vz r (by omega) hrhi
                omega
              · right
                have hle_ab : A1.card + B1.card ≤ r - 1 := by
                  rw [← Finset.card_union_of_disjoint hd1, ← hcard_del]; exact Finset.card_le_univ (A1 ∪ B1)
                have hcomb := combine_subB_linear k r (r - 1) 2 A1.card B1.card
                  (H.induce {u | u ≠ v}).edgeFinset.card (H.degree v)
                  (by omega) hle_ab (by omega) (by omega) hbd1 (by omega)
                obtain ⟨hd', hA', hB', hdA', hdB'⟩ := lift_dfly_core hd1 hdA1 hdB1
                refine ⟨_, _, hd', by omega, by omega, by omega, hdA', hdB', ?_⟩
                rcases hcomb with hsq | hlin
                · left; rw [hA', hB']; omega
                · right; rw [hA', hB']; omega

theorem c_odd_free_FA_dichotomy {k m_max ts : ℕ} (hk : 5 ≤ k) (hm_max : m_max ≤ 4 * k - 5)
    (hts : 1 ≤ ts)
    (bdp : ℕ → ℕ → ℕ) (dp : ℕ → ℕ → ℕ)
    (hbdp_base : ∀ a b, a < ts → a ≤ b → a * b ≤ bdp a b)
    (hbdp_step : ∀ a b, ts ≤ a → a ≤ b →
      bdp (a - 1) b + (b + 1) / 2 ≤ bdp a b ∧
      bdp (min a (b - 1)) (max a (b - 1)) + (a + 1) / 2 ≤ bdp a b)
    (hdp_2 : ∀ t, 3 ≤ t → t ≤ 2 * k → 1 ≤ dp t 2)
    (hdp_mono : ∀ t, 3 ≤ t → t ≤ 2 * k → ∀ a b, a ≤ b → b ≤ m_max → dp t a ≤ dp t b)
    (hdp_cut : ∀ t, 3 ≤ t → t ≤ 2 * k → ∀ a b, 2 ≤ a → 2 ≤ b → a + b - 1 ≤ m_max → dp t a + dp t b ≤ dp t (a + b - 1))
    (hdp_bip : ∀ t, 3 ≤ t → t ≤ 2 * k → ∀ a b, a ≤ b → b ≤ 3 * k + 1 → a + b ≤ m_max → bdp a b ≤ dp t (a + b))
    (hdp_will_base : ∀ t, 3 ≤ t → t ≤ 2 * k → ∀ r, 1 ≤ r → r ≤ t → r * (r - 1) / 2 ≤ dp t r)
    (hdp_will_step : ∀ t, 3 ≤ t → t ≤ 2 * k → ∀ r, t < r → r ≤ 2 * k → dp t (r - 1) + (r + 1) / 2 ≤ dp t r)
    (hdp_vz : ∀ t, 3 ≤ t → t ≤ 2 * k → ∀ r, 2 * k + 1 ≤ r → r ≤ m_max → dp t (r - 1) + k ≤ dp t r)
    (hvz : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m_max →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
        ∃ v : Fin r, H.degree v ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {m : ℕ} (hm : Fintype.card V = m) (hm_lo : 1 ≤ m) (hm_hi : m ≤ m_max)
    (hind : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ 3 * k + 1)
    (hno : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) :
    (∃ A B : Finset V, Disjoint A B ∧ ts ≤ A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
      (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
      (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
      (8 * H.edgeFinset.card ≤ m * m + 4 * A.card * B.card + 4 * m ∨
       8 * H.edgeFinset.card ≤ (A.card + B.card) * (A.card + B.card) + 4 * A.card * B.card +
         8 * k * (m - (A.card + B.card)) + 4 * m)) ∨
    (∃ t : ℕ, 3 ≤ t ∧ t ≤ 2 * k ∧
      H.edgeFinset.card ≤ dp t m ∧
      (∀ H0 : Finset V, t < H0.card → H0.card ≤ 2 * k →
        (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card) → False) ∧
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
  rcases fa_dp_ind hk hm_max hts ht_lo ht_hi bdp (dp t) hbdp_base hbdp_step
      (hdp_2 t ht_lo ht_hi) (hdp_mono t ht_lo ht_hi) (hdp_cut t ht_lo ht_hi)
      (hdp_bip t ht_lo ht_hi) (hdp_will_base t ht_lo ht_hi) (hdp_will_step t ht_lo ht_hi)
      (hdp_vz t ht_lo ht_hi) hvz m H hm hm_lo hm_hi hind hno hnowill with hok | hcore
  · right
    refine ⟨t, ht_lo, ht_hi, hok, hnowill, fun hbig => ?_⟩
    have hmem := Finset.max'_mem Tset hTne
    rcases Finset.mem_insert.mp hmem with h3 | hW
    · omega
    · exact (Finset.mem_filter.mp hW).2
  · left; exact hcore


/-- Closed-form bipartite peeling DP bound (`a <= b`). -/
def bdpClosed (ts a b : ℕ) : ℕ :=
  if a < ts then a * b else (a * b + (ts - 1) * b + a + b) / 2

/-- Closed-form exact `FA` DP bound (matches `FA_all[t][m]` identically for ALL `k >= 5`!). -/
def faClosed (k t m : ℕ) : ℕ :=
  if m ≤ t then m * (m - 1) / 2
  else if m ≤ 2 * k then
    t * (t - 1) / 2 + ((m + 1) / 2) * ((m + 2) / 2) - ((t + 1) / 2) * ((t + 2) / 2)
  else
    t * (t - 1) / 2 + k * (k + 1) - ((t + 1) / 2) * ((t + 2) / 2) + k * (m - 2 * k)

private lemma nat_pred_mul_add (a b : ℕ) (ha : 1 ≤ a) : (a - 1) * b + b = a * b := by
  cases a with
  | zero => omega
  | succ a' => simp [Nat.succ_mul]

private lemma two_mul_tri_int (x : ℕ) : (2 : ℤ) * ((x * (x - 1) / 2 : ℕ) : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  have h : 2 * (x * (x - 1) / 2) = x * (x - 1) := by
    rcases Nat.even_or_odd x with ⟨r, hr⟩ | ⟨r, hr⟩
    · have h1 : x * (x - 1) = 2 * (r * (x - 1)) := by rw [hr]; ring
      omega
    · have h1 : x - 1 = 2 * r := by omega
      have h2 : x * (x - 1) = 2 * (x * r) := by rw [h1]; ring
      omega
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 : (2 : ℤ) * ((x * (x - 1) / 2 : ℕ) : ℤ) = ((x * (x - 1) : ℕ) : ℤ) := by exact_mod_cast h
    rw [h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]

private lemma four_mul_hp_int (x : ℕ) :
    (4 : ℤ) * ((((x + 1) / 2) * ((x + 2) / 2) : ℕ) : ℤ) = (x : ℤ) * (x : ℤ) + 2 * (x : ℤ) + (x % 2 : ℕ) := by
  rcases Nat.even_or_odd x with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h1 : (x + 1) / 2 = r := by omega
    have h2 : (x + 2) / 2 = r + 1 := by omega
    have h3 : x % 2 = 0 := by omega
    rw [h1, h2, h3, hr]; push_cast; ring
  · have h1 : (x + 1) / 2 = r + 1 := by omega
    have h2 : (x + 2) / 2 = r + 1 := by omega
    have h3 : x % 2 = 1 := by omega
    rw [h1, h2, h3, hr]; push_cast; ring

private lemma faClosed_mul4_eq (k t m : ℕ) (_hk : 5 ≤ k) (ht : 3 ≤ t) (ht2k : t ≤ 2 * k) :
    (m ≤ t → (4 : ℤ) * (faClosed k t m : ℤ) = 2 * (m : ℤ) * ((m : ℤ) - 1)) ∧
    (t ≤ m → m ≤ 2 * k → (4 : ℤ) * (faClosed k t m : ℤ) =
      (m : ℤ) * (m : ℤ) + (t : ℤ) * (t : ℤ) + 2 * (m : ℤ) - 4 * (t : ℤ) + ((m % 2 : ℕ) : ℤ) - ((t % 2 : ℕ) : ℤ)) ∧
    (2 * k ≤ m → (4 : ℤ) * (faClosed k t m : ℤ) =
      4 * (k : ℤ) * (m : ℤ) - 4 * (k : ℤ) * (k : ℤ) + (t : ℤ) * (t : ℤ) + 4 * (k : ℤ) - 4 * (t : ℤ) - ((t % 2 : ℕ) : ℤ)) := by
  have htri_t := two_mul_tri_int t
  have hhp_t := four_mul_hp_int t
  have hhp_m := four_mul_hp_int m
  refine ⟨fun hm => ?_, fun htm hm2k => ?_, fun h2km => ?_⟩
  · unfold faClosed; rw [if_pos hm]; have := two_mul_tri_int m; linarith
  · unfold faClosed
    by_cases hmt : m ≤ t
    · have hmeq : m = t := by omega
      subst hmeq; rw [if_pos (le_refl _)]; linarith
    · rw [if_neg hmt, if_pos hm2k]
      have hle : ((t + 1) / 2) * ((t + 2) / 2) ≤ t * (t - 1) / 2 + ((m + 1) / 2) * ((m + 2) / 2) := by
        have h1 : ((t + 1) / 2) * ((t + 2) / 2) ≤ ((m + 1) / 2) * ((m + 2) / 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [Nat.cast_sub hle, Nat.cast_add]; linarith
  · unfold faClosed
    by_cases hmt : m ≤ t
    · have hmeq : m = 2 * k := by omega
      have hteq : t = 2 * k := by omega
      subst m; subst t; rw [if_pos (le_refl _)]
      have hmod : ((2 * k) % 2 : ℕ) = 0 := by omega
      have h2kz : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; ring
      rw [hmod] at hhp_t ⊢
      have htri2k := two_mul_tri_int (2 * k)
      rw [h2kz] at htri2k ⊢; simp only [Nat.cast_zero]; linarith
    · by_cases hm2k : m ≤ 2 * k
      · have hmeq : m = 2 * k := by omega
        subst m; rw [if_neg hmt, if_pos (le_refl _)]
        have hle : ((t + 1) / 2) * ((t + 2) / 2) ≤ t * (t - 1) / 2 + ((2 * k + 1) / 2) * ((2 * k + 2) / 2) := by
          have h1 : ((t + 1) / 2) * ((t + 2) / 2) ≤ ((2 * k + 1) / 2) * ((2 * k + 2) / 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        have hmod : ((2 * k) % 2 : ℕ) = 0 := by omega
        have h2kz : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; ring
        rw [hmod] at hhp_m
        rw [Nat.cast_sub hle, Nat.cast_add]; rw [h2kz] at hhp_m ⊢; simp only [Nat.cast_zero] at hhp_m; linarith
      · rw [if_neg hmt, if_neg hm2k]
        have hle : ((t + 1) / 2) * ((t + 2) / 2) ≤ t * (t - 1) / 2 + k * (k + 1) := by
          have h1 : ((t + 1) / 2) * ((t + 2) / 2) ≤ k * (k + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        have hmk : ((k * (m - 2 * k) : ℕ) : ℤ) = (k : ℤ) * ((m : ℤ) - 2 * (k : ℤ)) := by
          rw [Nat.cast_mul, Nat.cast_sub h2km, Nat.cast_mul, Nat.cast_ofNat]
        have hkk : ((k * (k + 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by push_cast; ring
        rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_add, hmk, hkk]; linarith

private lemma faClosed_mono (k t : ℕ) (hk : 5 ≤ k) (ht_lo : 3 ≤ t) (ht_hi : t ≤ 2 * k)
    {a b : ℕ} (hab : a ≤ b) : faClosed k t a ≤ faClosed k t b := by
  have ha := faClosed_mul4_eq k t a hk ht_lo ht_hi
  have hb := faClosed_mul4_eq k t b hk ht_lo ht_hi
  suffices h4 : (4 : ℤ) * (faClosed k t a : ℤ) ≤ (4 : ℤ) * (faClosed k t b : ℤ) by
    exact_mod_cast (by linarith : (faClosed k t a : ℤ) ≤ (faClosed k t b : ℤ))
  have hma : ((a % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show a % 2 ≤ 1 by omega)
  have hmb : ((b % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show b % 2 ≤ 1 by omega)
  have hmt : ((t % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show t % 2 ≤ 1 by omega)
  have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
  have habz : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
  have hkz : (5 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have htz : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht_lo
  have ht2kz : (t : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast ht_hi
  by_cases ha_t : a ≤ t
  · have hatz : (a : ℤ) ≤ (t : ℤ) := by exact_mod_cast ha_t
    rw [ha.1 ha_t]
    by_cases hb_t : b ≤ t
    · rw [hb.1 hb_t]
      by_cases heq : a = b
      · subst heq; linarith
      · have hlt : (a : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast (show a + 1 ≤ b by omega)
        nlinarith
    · have hbtz : (t : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast (show t + 1 ≤ b by omega)
      by_cases hb_2k : b ≤ 2 * k
      · have hb2kz : (b : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast hb_2k
        rw [hb.2.1 (by omega) hb_2k]; nlinarith [sq_nonneg ((b : ℤ) - (t : ℤ))]
      · have hb2kz : 2 * (k : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast (show 2 * k + 1 ≤ b by omega)
        rw [hb.2.2 (by omega)]; nlinarith [sq_nonneg (2 * (k : ℤ) - (t : ℤ))]
  · have hatz : (t : ℤ) + 1 ≤ (a : ℤ) := by exact_mod_cast (show t + 1 ≤ a by omega)
    by_cases ha_2k : a ≤ 2 * k
    · have ha2kz : (a : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast ha_2k
      rw [ha.2.1 (by omega) ha_2k]
      by_cases hb_2k : b ≤ 2 * k
      · rw [hb.2.1 (by omega) hb_2k]
        by_cases heq : a = b
        · subst heq; linarith
        · have hlt : (a : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast (show a + 1 ≤ b by omega)
          nlinarith
      · have hb2kz : 2 * (k : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast (show 2 * k + 1 ≤ b by omega)
        rw [hb.2.2 (by omega)]; nlinarith [sq_nonneg (2 * (k : ℤ) - (a : ℤ))]
    · have ha2kz : 2 * (k : ℤ) + 1 ≤ (a : ℤ) := by exact_mod_cast (show 2 * k + 1 ≤ a by omega)
      rw [ha.2.2 (by omega), hb.2.2 (by omega)]; nlinarith

private lemma faClosed_t_mono (k : ℕ) (hk : 5 ≤ k) {t1 t2 : ℕ}
    (ht1 : 3 ≤ t1) (ht12 : t1 ≤ t2) (ht2 : t2 ≤ 2 * k) (m : ℕ) :
    faClosed k t1 m ≤ faClosed k t2 m := by
  have h1 := faClosed_mul4_eq k t1 m hk ht1 (by omega)
  have h2 := faClosed_mul4_eq k t2 m hk (by omega) ht2
  suffices h4 : (4 : ℤ) * (faClosed k t1 m : ℤ) ≤ (4 : ℤ) * (faClosed k t2 m : ℤ) by
    exact_mod_cast (by linarith : (faClosed k t1 m : ℤ) ≤ (faClosed k t2 m : ℤ))
  have hm_mod : ((m % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show m % 2 ≤ 1 by omega)
  have ht1_mod : ((t1 % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show t1 % 2 ≤ 1 by omega)
  have ht2_mod : ((t2 % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show t2 % 2 ≤ 1 by omega)
  have ht1z : (3 : ℤ) ≤ (t1 : ℤ) := by exact_mod_cast ht1
  have ht12z : (t1 : ℤ) ≤ (t2 : ℤ) := by exact_mod_cast ht12
  by_cases hm1 : m ≤ t1
  · rw [h1.1 hm1, h2.1 (by omega)]
  · have hm1z : (t1 : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast (show t1 + 1 ≤ m by omega)
    by_cases hm2 : m ≤ t2
    · rw [h1.2.1 (by omega) (by omega), h2.1 hm2]; nlinarith
    · by_cases hm2k : m ≤ 2 * k
      · rw [h1.2.1 (by omega) hm2k, h2.2.1 (by omega) hm2k]
        by_cases heq : t1 = t2
        · subst heq; linarith
        · have hlt : (t1 : ℤ) + 1 ≤ (t2 : ℤ) := by exact_mod_cast (show t1 + 1 ≤ t2 by omega)
          nlinarith
      · rw [h1.2.2 (by omega), h2.2.2 (by omega)]
        by_cases heq : t1 = t2
        · subst heq; linarith
        · have hlt : (t1 : ℤ) + 1 ≤ (t2 : ℤ) := by exact_mod_cast (show t1 + 1 ≤ t2 by omega)
          nlinarith

private lemma faClosed_cut (k t a b : ℕ) (hk : 5 ≤ k) (ht_lo : 3 ≤ t) (ht_hi : t ≤ 2 * k)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (_hab : a + b - 1 ≤ 4 * k - 5) :
    faClosed k t a + faClosed k t b ≤ faClosed k t (a + b - 1) := by
  wlog hle : a ≤ b generalizing a b
  · rw [add_comm (faClosed k t a), show a + b - 1 = b + a - 1 by omega]
    exact this b a hb ha (by omega) (by omega)
  have hfa := faClosed_mul4_eq k t a hk ht_lo ht_hi
  have hfb := faClosed_mul4_eq k t b hk ht_lo ht_hi
  have hfc := faClosed_mul4_eq k t (a + b - 1) hk ht_lo ht_hi
  suffices h4 : (4 : ℤ) * (faClosed k t a : ℤ) + (4 : ℤ) * (faClosed k t b : ℤ) ≤
      (4 : ℤ) * (faClosed k t (a + b - 1) : ℤ) + 3 by
    have : (faClosed k t a : ℤ) + (faClosed k t b : ℤ) ≤ (faClosed k t (a + b - 1) : ℤ) := by omega
    exact_mod_cast this
  have hma : ((a % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show a % 2 ≤ 1 by omega)
  have hmb : ((b % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show b % 2 ≤ 1 by omega)
  have hmc : (((a + b - 1) % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show (a + b - 1) % 2 ≤ 1 by omega)
  have hmt : ((t % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (show t % 2 ≤ 1 by omega)
  have hcz : ((a + b - 1 : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a + b), Nat.cast_add, Nat.cast_one]
  have haz : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  have hbz : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hlez : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hle
  have hkz : (5 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have htz : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht_lo
  have ht2kz : (t : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast ht_hi
  by_cases ha_t : a ≤ t
  · have hatz : (a : ℤ) ≤ (t : ℤ) := by exact_mod_cast ha_t
    by_cases hb_t : b ≤ t
    · have hbtz : (b : ℤ) ≤ (t : ℤ) := by exact_mod_cast hb_t
      by_cases hc_t : a + b - 1 ≤ t
      · rw [hfa.1 ha_t, hfb.1 hb_t, hfc.1 hc_t, hcz]; nlinarith
      · have hctz : (t : ℤ) + 1 ≤ (a : ℤ) + (b : ℤ) - 1 := by omega
        by_cases hc_2k : a + b - 1 ≤ 2 * k
        · rw [hfa.1 ha_t, hfb.1 hb_t, hfc.2.1 (by omega) hc_2k, hcz]
          clear hfa hfb hfc
          have h1 : 0 ≤ ((t : ℤ) - (a : ℤ)) * ((t : ℤ) - (b : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          have h2 : 0 ≤ ((a : ℤ) + (b : ℤ) - 2 - (t : ℤ)) * (3 * (t : ℤ) - (a : ℤ) - (b : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          linarith
        · have hc2kz : 2 * (k : ℤ) + 1 ≤ (a : ℤ) + (b : ℤ) - 1 := by omega
          rw [hfa.1 ha_t, hfb.1 hb_t, hfc.2.2 (by omega), hcz]
          clear hfa hfb hfc
          have h1 : 0 ≤ ((a : ℤ) + (b : ℤ) - 2 - 2 * (k : ℤ)) * (2 * (k : ℤ) + (t : ℤ) - (a : ℤ) - (b : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          have h2 : 0 ≤ ((t : ℤ) - (a : ℤ)) * ((t : ℤ) - (b : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          have h3 : 0 ≤ (2 * (k : ℤ) - (t : ℤ)) * (2 * (t : ℤ) - (a : ℤ) - (b : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          have h4 : 0 ≤ (2 * (k : ℤ) - (t : ℤ)) * (2 * (k : ℤ) - (t : ℤ)) := mul_self_nonneg _
          linarith
    · have hbtz : (t : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast (show t + 1 ≤ b by omega)
      by_cases hb_2k : b ≤ 2 * k
      · have hb2kz : (b : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast hb_2k
        by_cases hc_2k : a + b - 1 ≤ 2 * k
        · rw [hfa.1 ha_t, hfb.2.1 (by omega) hb_2k, hfc.2.1 (by omega) hc_2k, hcz]
          clear hfa hfb hfc
          have h1 : 0 ≤ ((a : ℤ) - 1) * (2 * (b : ℤ) - (a : ℤ) - 2) := mul_nonneg (by omega) (by omega)
          linarith
        · have hc2kz : 2 * (k : ℤ) + 1 ≤ (a : ℤ) + (b : ℤ) - 1 := by omega
          rw [hfa.1 ha_t, hfb.2.1 (by omega) hb_2k, hfc.2.2 (by omega), hcz]
          clear hfa hfb hfc
          have h1 : 0 ≤ ((a : ℤ) - 1) * ((b : ℤ) - (a : ℤ)) := mul_nonneg (by omega) (by omega)
          have h2 : 0 ≤ (2 * (k : ℤ) - (b : ℤ)) * (2 * (a : ℤ) + (b : ℤ) - 2 * (k : ℤ) - 2) :=
            mul_nonneg (by omega) (by omega)
          linarith
      · have hb2kz : 2 * (k : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast (show 2 * k + 1 ≤ b by omega)
        rw [hfa.1 ha_t, hfb.2.2 (by omega), hfc.2.2 (by omega), hcz]
        clear hfa hfb hfc
        have h1 : 0 ≤ ((a : ℤ) - 1) * (2 * (k : ℤ) - (a : ℤ)) := mul_nonneg (by omega) (by omega)
        linarith
  · have hatz : (t : ℤ) + 1 ≤ (a : ℤ) := by exact_mod_cast (show t + 1 ≤ a by omega)
    by_cases hb_2k : b ≤ 2 * k
    · have hb2kz : (b : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast hb_2k
      by_cases hc_2k : a + b - 1 ≤ 2 * k
      · rw [hfa.2.1 (by omega) (by omega), hfb.2.1 (by omega) hb_2k, hfc.2.1 (by omega) hc_2k, hcz]
        clear hfa hfb hfc
        have h1 : 0 ≤ ((a : ℤ) - (t : ℤ)) * ((b : ℤ) - (t : ℤ)) := mul_nonneg (by omega) (by omega)
        have h2 : 0 ≤ ((t : ℤ) - 1) * ((a : ℤ) + (b : ℤ) - 2 * (t : ℤ)) := mul_nonneg (by omega) (by omega)
        have h3 : 0 ≤ (t : ℤ) * (t : ℤ) := mul_self_nonneg _
        linarith
      · have hc2kz : 2 * (k : ℤ) + 1 ≤ (a : ℤ) + (b : ℤ) - 1 := by omega
        rw [hfa.2.1 (by omega) (by omega), hfb.2.1 (by omega) hb_2k, hfc.2.2 (by omega), hcz]
        clear hfa hfb hfc
        have h1 : 0 ≤ (2 * (k : ℤ) - (a : ℤ)) * ((a : ℤ) - (t : ℤ)) := mul_nonneg (by omega) (by omega)
        have h2 : 0 ≤ (2 * (k : ℤ) - (b : ℤ)) * ((b : ℤ) - (t : ℤ)) := mul_nonneg (by omega) (by omega)
        have h3 : 0 ≤ (2 * (k : ℤ) - (t : ℤ)) * ((a : ℤ) + (b : ℤ) - 2 * (k : ℤ) - 2) :=
          mul_nonneg (by omega) (by omega)
        have h4 : 0 ≤ ((t : ℤ) - 2) * (2 * (k : ℤ) - (t : ℤ)) := mul_nonneg (by omega) (by omega)
        linarith
    · have hb2kz : 2 * (k : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast (show 2 * k + 1 ≤ b by omega)
      have ha2kz : (a : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast (show a ≤ 2 * k by omega)
      rw [hfa.2.1 (by omega) (by omega), hfb.2.2 (by omega), hfc.2.2 (by omega), hcz]
      clear hfa hfb hfc
      have h1 : 0 ≤ ((a : ℤ) - (t : ℤ)) * ((a : ℤ) + (t : ℤ) - 4) := mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ ((a : ℤ) - 1) * (2 * (k : ℤ) - (a : ℤ)) := mul_nonneg (by omega) (by omega)
      linarith

private lemma bdpClosed_le_faClosed (k t a b : ℕ) (hk : 5 ≤ k) (ht_lo : 3 ≤ t) (ht_hi : t ≤ 2 * k)
    (hab : a ≤ b) (hb : b ≤ 3 * k + 1) (hsum : a + b ≤ 4 * k - 5) :
    bdpClosed ((4 * k) / 5 + 1) a b ≤ faClosed k t (a + b) := by
  refine le_trans ?_ (faClosed_t_mono k hk (by omega) ht_lo ht_hi (a + b))
  set ts := (4 * k) / 5 + 1
  have hts_hi : 5 * (ts - 1) ≤ 4 * k := by dsimp only [ts]; omega
  by_cases hm3 : a + b ≤ 3
  · have ha1 : a ≤ 1 := by omega
    have hb3 : b ≤ 3 := by omega
    unfold bdpClosed faClosed
    rw [if_pos (by dsimp only [ts]; omega), if_pos hm3]
    interval_cases a <;> interval_cases b <;> omega
  · have hfa := faClosed_mul4_eq k 3 (a + b) hk (le_refl 3) (by omega)
    have hmod_ab0 : (0 : ℤ) ≤ (((a + b) % 2 : ℕ) : ℤ) := Nat.cast_nonneg _
    have h3z : ((3 : ℕ) : ℤ) = 3 := rfl
    have h3m : ((3 % 2 : ℕ) : ℤ) = 1 := rfl
    have hab_cast : ((a + b : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) := Nat.cast_add a b
    have hkz : (5 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
    have habz : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
    have hbz : (b : ℤ) ≤ 3 * (k : ℤ) + 1 := by exact_mod_cast hb
    have hsumz : (a : ℤ) + (b : ℤ) ≤ 4 * (k : ℤ) - 5 := by omega
    have hm4z : (4 : ℤ) ≤ (a : ℤ) + (b : ℤ) := by omega
    suffices h4 : (4 : ℤ) * (bdpClosed ts a b : ℤ) ≤ (4 : ℤ) * (faClosed k 3 (a + b) : ℤ) + 3 by
      have : (bdpClosed ts a b : ℤ) ≤ (faClosed k 3 (a + b) : ℤ) := by omega
      exact_mod_cast this
    unfold bdpClosed
    split_ifs with ha_ts
    · have h5a : (5 : ℤ) * (a : ℤ) ≤ 4 * (k : ℤ) := by exact_mod_cast (show 5 * a ≤ 4 * k by omega)
      have hab_mul : ((a * b : ℕ) : ℤ) = (a : ℤ) * (b : ℤ) := Nat.cast_mul a b
      by_cases hm2k : a + b ≤ 2 * k
      · rw [hfa.2.1 (by omega) hm2k, hab_cast, h3z, h3m, hab_mul]
        have hsq : 0 ≤ ((a : ℤ) - (b : ℤ)) * ((a : ℤ) - (b : ℤ)) := mul_self_nonneg _
        linarith
      · have hgt2k : 2 * (k : ℤ) + 1 ≤ (a : ℤ) + (b : ℤ) := by omega
        rw [hfa.2.2 (by omega), hab_cast, h3z, h3m, hab_mul]
        clear hfa
        have h1 : 0 ≤ (4 * (k : ℤ) - 5 * (a : ℤ)) * ((a : ℤ) + (b : ℤ) - 2 * (k : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        have h2 : 0 ≤ (3 * (k : ℤ) + 1 - (b : ℤ)) * ((k : ℤ) - (a : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        have hsq := sq_nonneg ((a : ℤ) - (b : ℤ))
        have h3 : 0 ≤ ((k : ℤ) - 5) * ((k : ℤ) - 5) := mul_self_nonneg _
        nlinarith
    · have hdiv : (2 : ℤ) * (((a * b + (ts - 1) * b + a + b) / 2 : ℕ) : ℤ) ≤
          (a : ℤ) * (b : ℤ) + ((ts : ℤ) - 1) * (b : ℤ) + (a : ℤ) + (b : ℤ) := by
        have h1 : 2 * ((a * b + (ts - 1) * b + a + b) / 2) ≤ a * b + (ts - 1) * b + a + b := Nat.mul_div_le _ 2
        have h2 : (2 : ℤ) * (((a * b + (ts - 1) * b + a + b) / 2 : ℕ) : ℤ) ≤
            ((a * b + (ts - 1) * b + a + b : ℕ) : ℤ) := by exact_mod_cast h1
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_sub (by dsimp only [ts]; omega : 1 ≤ ts), Nat.cast_one] at h2
        exact h2
      have hts_z : (5 : ℤ) * ((ts : ℤ) - 1) ≤ 4 * (k : ℤ) := by
        have : ((5 * (ts - 1) : ℕ) : ℤ) ≤ ((4 * k : ℕ) : ℤ) := by exact_mod_cast hts_hi
        rw [Nat.cast_mul, Nat.cast_sub (by dsimp only [ts]; omega : 1 ≤ ts), Nat.cast_one] at this
        push_cast at this; linarith
      have hatsz : (ts : ℤ) ≤ (a : ℤ) := by exact_mod_cast (show ts ≤ a by omega)
      have h5a_lo : 4 * (k : ℤ) + 1 ≤ 5 * (a : ℤ) := by
        exact_mod_cast (show 4 * k + 1 ≤ 5 * a by dsimp only [ts] at ha_ts; omega)
      by_cases hm2k : a + b ≤ 2 * k
      · rw [hfa.2.1 (by omega) hm2k, hab_cast, h3z, h3m]
        clear hfa
        have h1 : 0 ≤ ((a : ℤ) - (ts : ℤ)) * (b : ℤ) :=
          mul_nonneg (by omega) (Nat.cast_nonneg b)
        have hsq : 0 ≤ ((a : ℤ) - (b : ℤ)) * ((a : ℤ) - (b : ℤ)) := mul_self_nonneg _
        linarith
      · have hgt2k : 2 * (k : ℤ) + 1 ≤ (a : ℤ) + (b : ℤ) := by omega
        rw [hfa.2.2 (by omega), hab_cast, h3z, h3m]
        clear hfa
        have hts_b : 0 ≤ (4 * (k : ℤ) - 5 * ((ts : ℤ) - 1)) * (b : ℤ) :=
          mul_nonneg (by omega) (Nat.cast_nonneg b)
        by_cases hb2k : (b : ℤ) ≤ 2 * (k : ℤ)
        · have hbk : (k : ℤ) + 1 ≤ (b : ℤ) := by omega
          have h1 : 0 ≤ ((k : ℤ) - 5) * ((b : ℤ) - (k : ℤ)) := mul_nonneg (by omega) (by omega)
          by_cases hab_eq : (a : ℤ) = (b : ℤ)
          · have h2kb : (3 : ℤ) ≤ 2 * (k : ℤ) - (b : ℤ) := by omega
            have h2 : 0 ≤ (5 * (a : ℤ) - 4 * (k : ℤ) - 1) * (2 * (k : ℤ) - (b : ℤ)) :=
              mul_nonneg (by omega) (by omega)
            linarith
          · have h2 : 0 ≤ (5 * (a : ℤ) - 4 * (k : ℤ)) * (2 * (k : ℤ) - (b : ℤ)) :=
              mul_nonneg (by omega) (by omega)
            have hba : (1 : ℤ) ≤ (b : ℤ) - (a : ℤ) := by omega
            linarith
        · by_cases h5a6k : 5 * (a : ℤ) ≤ 6 * (k : ℤ)
          · have h1 : 0 ≤ (6 * (k : ℤ) - 5 * (a : ℤ)) * ((b : ℤ) - 2 * (k : ℤ)) :=
              mul_nonneg (by omega) (by omega)
            have h2 : 0 ≤ ((k : ℤ) - 5) * (k : ℤ) := mul_nonneg (by omega) (by omega)
            linarith
          · have h1 : 0 ≤ (5 * (a : ℤ) - 6 * (k : ℤ)) * (4 * (k : ℤ) - (a : ℤ) - (b : ℤ)) :=
              mul_nonneg (by omega) (by omega)
            have h2 : 0 ≤ (5 * (a : ℤ) - 8 * (k : ℤ)) * (5 * (a : ℤ) - 8 * (k : ℤ)) := mul_self_nonneg _
            have h3 : 0 ≤ ((k : ℤ) - 5) * ((k : ℤ) - 5) := mul_self_nonneg _
            linarith

private lemma bdpClosed_step_all (ts a b : ℕ) (hts1 : 1 ≤ ts) (ha : ts ≤ a) (hab : a ≤ b) :
    bdpClosed ts (a - 1) b + (b + 1) / 2 ≤ bdpClosed ts a b ∧
    bdpClosed ts (min a (b - 1)) (max a (b - 1)) + (a + 1) / 2 ≤ bdpClosed ts a b := by
  constructor
  · unfold bdpClosed
    by_cases h1 : a - 1 < ts
    · rw [if_pos h1, if_neg (by omega)]
      have haeq : a = ts := by omega
      subst a; have hmul := nat_pred_mul_add ts b hts1; omega
    · rw [if_neg h1, if_neg (by omega)]
      have hmul := nat_pred_mul_add a b (by omega); omega
  · unfold bdpClosed
    by_cases hab_eq : a = b
    · subst hab_eq; rw [min_eq_right (by omega), max_eq_left (by omega)]
      by_cases h1 : a - 1 < ts
      · rw [if_pos h1, if_neg (by omega)]
        have haeq : a = ts := by omega
        subst a; have hmul := nat_pred_mul_add ts ts hts1; omega
      · rw [if_neg h1, if_neg (by omega)]
        have hmul := nat_pred_mul_add a a (by omega); omega
    · rw [min_eq_left (by omega), max_eq_right (by omega), if_neg (by omega), if_neg (by omega)]
      have h1 : a * (b - 1) + a = a * b := by rw [mul_comm a (b - 1), mul_comm a b]; exact nat_pred_mul_add b a (by omega)
      have h2 : (ts - 1) * (b - 1) + (ts - 1) = (ts - 1) * b := by
        rw [mul_comm (ts - 1) (b - 1), mul_comm (ts - 1) b]; exact nat_pred_mul_add b (ts - 1) (by omega)
      omega

private lemma faClosed_will_step (k t r : ℕ) (hk : 5 ≤ k) (ht_lo : 3 ≤ t) (ht_hi : t ≤ 2 * k)
    (htr : t < r) (hr2k : r ≤ 2 * k) :
    faClosed k t (r - 1) + (r + 1) / 2 ≤ faClosed k t r := by
  have h1 := faClosed_mul4_eq k t (r - 1) hk ht_lo ht_hi
  have h2 := faClosed_mul4_eq k t r hk ht_lo ht_hi
  suffices h4 : (4 : ℤ) * (faClosed k t (r - 1) : ℤ) + 4 * (((r + 1) / 2 : ℕ) : ℤ) ≤
      (4 : ℤ) * (faClosed k t r : ℤ) by
    exact_mod_cast (by linarith : (faClosed k t (r - 1) : ℤ) + (((r + 1) / 2 : ℕ) : ℤ) ≤ (faClosed k t r : ℤ))
  have hr1z : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hdiv : (2 : ℤ) * (((r + 1) / 2 : ℕ) : ℤ) = (r : ℤ) + ((r % 2 : ℕ) : ℤ) := by
    have : 2 * ((r + 1) / 2) = r + r % 2 := by omega
    exact_mod_cast this
  rw [h2.2.1 (by omega) hr2k, h1.2.1 (by omega) (by omega), hr1z]
  have hmod : (r - 1) % 2 + r % 2 = 1 := by omega
  have hmodz : (((r - 1) % 2 : ℕ) : ℤ) + ((r % 2 : ℕ) : ℤ) = 1 := by exact_mod_cast hmod
  linarith

private lemma faClosed_vz_step (k t r : ℕ) (hk : 5 ≤ k) (ht_lo : 3 ≤ t) (ht_hi : t ≤ 2 * k)
    (hr1 : 2 * k + 1 ≤ r) :
    faClosed k t (r - 1) + k ≤ faClosed k t r := by
  have h1 := faClosed_mul4_eq k t (r - 1) hk ht_lo ht_hi
  have h2 := faClosed_mul4_eq k t r hk ht_lo ht_hi
  suffices h4 : (4 : ℤ) * (faClosed k t (r - 1) : ℤ) + 4 * (k : ℤ) ≤ (4 : ℤ) * (faClosed k t r : ℤ) by
    exact_mod_cast (by linarith : (faClosed k t (r - 1) : ℤ) + (k : ℤ) ≤ (faClosed k t r : ℤ))
  have hr1z : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  rw [h2.2.2 (by omega), h1.2.2 (by omega), hr1z]; linarith

/-- **Universal Closed-Form `FA` Dichotomy (`k >= 5`, `m <= 4*k - 5`, `ts = (4*k)/5 + 1`):** -/
theorem c_odd_free_FA_closed {k m_max : ℕ} (hk : 5 ≤ k) (hm_max : m_max ≤ 4 * k - 5)
    (hvz : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m_max →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
        ∃ v : Fin r, H.degree v ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {m : ℕ} (hm : Fintype.card V = m) (hm_lo : 1 ≤ m) (hm_hi : m ≤ m_max)
    (hind : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ 3 * k + 1)
    (hno : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) :
    (∃ A B : Finset V, Disjoint A B ∧ 4 * k + 1 ≤ 5 * A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
      (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
      (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
      (8 * H.edgeFinset.card ≤ m * m + 4 * A.card * B.card + 4 * m ∨
       8 * H.edgeFinset.card ≤ (A.card + B.card) * (A.card + B.card) + 4 * A.card * B.card +
         8 * k * (m - (A.card + B.card)) + 4 * m)) ∨
    (∃ t : ℕ, 3 ≤ t ∧ t ≤ 2 * k ∧
      H.edgeFinset.card ≤ faClosed k t m ∧
      (∀ H0 : Finset V, t < H0.card → H0.card ≤ 2 * k →
        (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card) → False) ∧
      (4 ≤ t →
        ∃ H0 : Finset V, H0.card = t ∧ ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card)) := by
  let ts := (4 * k) / 5 + 1
  have hts1 : 1 ≤ ts := by dsimp only [ts]; omega
  rcases c_odd_free_FA_dichotomy hk hm_max hts1 (bdpClosed ts) (faClosed k)
      (fun a b ha _ => by unfold bdpClosed; rw [if_pos ha])
      (fun a b ha hab => bdpClosed_step_all ts a b hts1 ha hab)
      (fun t ht_lo _ => by unfold faClosed; rw [if_pos (by omega)])
      (fun t ht_lo ht_hi a b hab _ => faClosed_mono k t hk ht_lo ht_hi hab)
      (fun t ht_lo ht_hi a b ha hb hab => faClosed_cut k t a b hk ht_lo ht_hi ha hb (by omega))
      (fun t ht_lo ht_hi a b hab hb hsum => bdpClosed_le_faClosed k t a b hk ht_lo ht_hi hab hb (by omega))
      (fun t _ _ r _ hrt => by unfold faClosed; rw [if_pos hrt])
      (fun t ht_lo ht_hi r htr hr2k => faClosed_will_step k t r hk ht_lo ht_hi htr hr2k)
      (fun t ht_lo ht_hi r hr1 _ => faClosed_vz_step k t r hk ht_lo ht_hi hr1)
      hvz H hm hm_lo hm_hi hind hno with ⟨A, B, hd, hA, hAB, hBhi, hdA, hdB, hbd⟩ | hsubA
  · left; exact ⟨A, B, hd, by dsimp only [ts] at hA; omega, hAB, hBhi, hdA, hdB, hbd⟩
  · right; exact hsubA

/-- Helper to apply `fa_dp_ind` directly to any induced subgraph `S \ H` with the same `t` and `hnowill`! -/
theorem faClosed_sub_dichotomy {k m_max t : ℕ} (hk : 5 ≤ k) (hm_max : m_max ≤ 4 * k - 5)
    (ht_lo : 3 ≤ t) (ht_hi : t ≤ 2 * k)
    (hvz : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m_max →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
        ∃ v : Fin r, H.degree v ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {m : ℕ} (hm : Fintype.card V = m) (hm_lo : 1 ≤ m) (hm_hi : m ≤ m_max)
    (hind : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ 3 * k + 1)
    (hno : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H))
    (hnowill : ∀ H0 : Finset V, t < H0.card → H0.card ≤ 2 * k →
      (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (H.Adj u)).card) → False) :
    (H.edgeFinset.card ≤ faClosed k t m) ∨
    (∃ A B : Finset V, Disjoint A B ∧ 4 * k + 1 ≤ 5 * A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
      (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
      (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
      (8 * H.edgeFinset.card ≤ m * m + 4 * A.card * B.card + 4 * m ∨
       8 * H.edgeFinset.card ≤ (A.card + B.card) * (A.card + B.card) + 4 * A.card * B.card +
         8 * k * (m - (A.card + B.card)) + 4 * m)) := by
  let ts := (4 * k) / 5 + 1
  have hts1 : 1 ≤ ts := by dsimp only [ts]; omega
  rcases fa_dp_ind hk hm_max hts1 ht_lo ht_hi (bdpClosed ts) (faClosed k t)
      (fun a b ha _ => by unfold bdpClosed; rw [if_pos ha])
      (fun a b ha hab => bdpClosed_step_all ts a b hts1 ha hab)
      (by unfold faClosed; rw [if_pos (by omega)])
      (fun a b hab _ => faClosed_mono k t hk ht_lo ht_hi hab)
      (fun a b ha hb hab => faClosed_cut k t a b hk ht_lo ht_hi ha hb (by omega))
      (fun a b hab hb hsum => bdpClosed_le_faClosed k t a b hk ht_lo ht_hi hab hb (by omega))
      (fun r _ hrt => by unfold faClosed; rw [if_pos hrt])
      (fun r htr hr2k => faClosed_will_step k t r hk ht_lo ht_hi htr hr2k)
      (fun r hr1 _ => faClosed_vz_step k t r hk ht_lo ht_hi hr1)
      hvz m H hm hm_lo hm_hi hind hno hnowill with hok | ⟨A, B, hd, hA, hAB, hBhi, hdA, hdB, hbd⟩
  · left; exact hok
  · right; exact ⟨A, B, hd, by dsimp only [ts] at hA; omega, hAB, hBhi, hdA, hdB, hbd⟩

end OddCaseAFA

private lemma arith_8eH (eH eR ca cb cu m k : ℕ)
    (hUm : cu ≤ m) (hUpos : 1 ≤ cu) (hABU : ca + cb + cu ≤ m)
    (hsplit : 2 * eH ≤ 2 * eR + 2 * (m - cu) + cu)
    (h8eR : 8 * eR ≤ (ca + cb) ^ 2 + 4 * ca * cb + 8 * k * (m - cu - (ca + cb)) + 4 * (m - cu)) :
    8 * eH + 8 * k ≤ (ca + cb) ^ 2 + 4 * ca * cb + 8 * k * (m - (ca + cb)) + 12 * m := by
  have hmulU : 8 * k ≤ 8 * k * cu := Nat.le_mul_of_pos_right (8 * k) hUpos
  have hsub_eq : m - (ca + cb) = (m - cu - (ca + cb)) + cu := by omega
  have hdist : 8 * k * (m - (ca + cb)) = 8 * k * (m - cu - (ca + cb)) + 8 * k * cu := by
    rw [hsub_eq, Nat.mul_add]
  have h8m : 4 * (m - cu) + 8 * (m - cu) + 4 * cu ≤ 12 * m := by omega
  omega

set_option maxHeartbeats 600000 in
private lemma solve_H1 : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n m hn hodd hm1 hm_hi hvz H _ hind hno
  classical
  rcases hodd with ⟨k, rfl⟩
  have hk : 20 ≤ k := by omega
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  dsimp only
  rw [hdiv]
  have hvz' : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m → ∀ (G' : SimpleGraph (Fin r)) [DecidableRel G'.Adj],
      (∀ v : Fin r, (G'.induce {u | u ≠ v}).Connected) → ¬ G'.IsBipartite →
      (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (SimpleGraph.cycleGraph L).IsContained G') → ∃ v : Fin r, G'.degree v ≤ k := by
    intro r hr1 hr2 G' _ hc hnb hno'
    simpa [hdiv] using hvz r hr1 hr2 G' hc hnb hno'
  by_cases hle : m ≤ 2 * k
  · left
    have hcb := OddCaseAFA.c_odd_free_crude_bound (by omega) (by omega : m ≤ 6 * k) hvz' m H (Fintype.card_fin m) hm1 (le_refl m) hno
    rw [if_neg (by omega)] at hcb
    have hmul : k * (m - 1) ≤ k * m := Nat.mul_le_mul_left k (Nat.sub_le m 1)
    have h4k : (4 * k) * (m - 1) = 4 * (k * (m - 1)) := by ring
    exact ⟨hle, by omega⟩
  · right
    have hm2k : 2 * k ≤ m := by omega
    have hind' : ∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ 3 * k + 1 :=
      fun S hS => by have := hind S hS; omega
    have hdic := OddCaseAFA.c_odd_free_FA_closed (by omega : 5 ≤ k) (by omega : m ≤ 4 * k - 5) hvz' H
      (Fintype.card_fin m) hm1 (le_refl m) hind' hno
    refine ⟨hm2k, ?_⟩
    rcases hdic with ⟨A, B, hd, hA5, hAB, hBhi, hdA, hdB, hbd⟩ | ⟨t, ht3, ht2k, hfaS, hnowill, hH0⟩
    · left
      have hABm : A.card + B.card ≤ m := by
        have := Finset.card_le_univ (A ∪ B)
        rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at this; exact this
      have hbd' : 8 * H.edgeFinset.card + 8 * k ≤
          (A.card + B.card) ^ 2 + 4 * A.card * B.card + 8 * k * (m - (A.card + B.card)) + 12 * m := by
        rcases hbd with hsq | hlin
        · have hdiff : m * m ≤ (A.card + B.card) * (A.card + B.card) + 8 * k * (m - (A.card + B.card)) := by
            have h1z : (A.card : ℤ) + (B.card : ℤ) ≤ (m : ℤ) := by exact_mod_cast hABm
            have hm4kz : (m : ℤ) ≤ 4 * (k : ℤ) := by exact_mod_cast (show m ≤ 4 * k by omega)
            zify [hABm]
            have h1 : 0 ≤ ((m : ℤ) - ((A.card : ℤ) + (B.card : ℤ))) * (8 * (k : ℤ) - ((m : ℤ) + ((A.card : ℤ) + (B.card : ℤ)))) :=
              mul_nonneg (by linarith only [h1z]) (by linarith only [h1z, hm4kz])
            have h1exp : ((m : ℤ) - ((A.card : ℤ) + (B.card : ℤ))) * (8 * (k : ℤ) - ((m : ℤ) + ((A.card : ℤ) + (B.card : ℤ)))) =
                ((A.card : ℤ) + (B.card : ℤ)) * ((A.card : ℤ) + (B.card : ℤ)) + 8 * (k : ℤ) * ((m : ℤ) - ((A.card : ℤ) + (B.card : ℤ))) - (m : ℤ) * (m : ℤ) := by ring
            linarith only [h1, h1exp]
          have hsq2 : (A.card + B.card) ^ 2 = (A.card + B.card) * (A.card + B.card) := by ring
          omega
        · have hsq2 : (A.card + B.card) ^ 2 = (A.card + B.card) * (A.card + B.card) := by ring
          omega
      exact ⟨A, B, hd, hA5, hAB, hBhi, hdA, hdB, hbd'⟩
    · by_cases hbad : ∃ U : Finset (Fin m),
          2 * H.edgeFinset.card ≤ 2 * (H.induce ((Finset.univ \ U : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + 2 * (m - U.card) + U.card ∧
          ¬ ((H.induce ((Finset.univ \ U : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ OddCaseAFA.faClosed k t (m - U.card))
      · left
        obtain ⟨U, hsplit, hnotfa⟩ := hbad
        let R : Finset (Fin m) := Finset.univ \ U
        have hRc : R.card = m - U.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hUm : U.card ≤ m := by
          have := Finset.card_le_univ U; simpa [Fintype.card_fin] using this
        have hUpos : 1 ≤ U.card := by
          by_contra h0
          have hUe : U = ∅ := Finset.card_eq_zero.mp (by omega)
          have hRe : R = Finset.univ := by simp [R, hUe]
          have heq : (H.induce (R : Set (Fin m))).edgeFinset.card = H.edgeFinset.card := by
            refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
            · intro e he; induction e using Sym2.ind with
              | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (by simpa using SimpleGraph.mem_edgeFinset.mp he)
            · intro e1 _ e2 _ h; exact Sym2.map.injective Subtype.val_injective h
            · intro e he; induction e using Sym2.ind with
              | _ a b =>
                refine ⟨s(⟨a, hRe ▸ Finset.mem_univ a⟩, ⟨b, hRe ▸ Finset.mem_univ b⟩),
                  SimpleGraph.mem_edgeFinset.mpr (by simpa using SimpleGraph.mem_edgeFinset.mp he), rfl⟩
          apply hnotfa
          change (H.induce (R : Set (Fin m))).edgeFinset.card ≤ OddCaseAFA.faClosed k t (m - U.card)
          rw [heq, show U.card = 0 by omega, Nat.sub_zero]; exact hfaS
        have hRpos : 1 ≤ R.card := by
          by_contra h0
          have hRe : R = ∅ := Finset.card_eq_zero.mp (by omega)
          have he0 : (H.induce (R : Set (Fin m))).edgeFinset.card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e _; induction e using Sym2.ind with
            | _ a _ => have ha : a.val ∈ (∅ : Finset (Fin m)) := hRe ▸ a.2; exact Finset.notMem_empty _ ha
          apply hnotfa
          change (H.induce (R : Set (Fin m))).edgeFinset.card ≤ _
          omega
        have hindR : ∀ I : Finset (↑R), (∀ u ∈ I, ∀ v ∈ I, ¬ (H.induce (R : Set (Fin m))).Adj u v) → I.card ≤ 3 * k + 1 := by
          intro I hI
          have := hind' (I.image Subtype.val) (by
            intro u hu v hv
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
            exact hI a ha b hb)
          rwa [Finset.card_image_of_injective _ Subtype.val_injective] at this
        have hnoR : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (SimpleGraph.cycleGraph L).IsContained (H.induce (R : Set (Fin m))) := by
          intro L hL ho ⟨c⟩
          exact hno L hL ho ⟨⟨⟨fun i => (c i).val, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (Subtype.ext h)⟩⟩
        have hnowillR : ∀ H0 : Finset (↑R), t < H0.card → H0.card ≤ 2 * k →
            (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter ((H.induce (R : Set (Fin m))).Adj u)).card) → False := by
          intro H0 htlt h2k hdeg
          let H0' := H0.image Subtype.val
          have hc' : H0'.card = H0.card := Finset.card_image_of_injective _ Subtype.val_injective
          refine hnowill H0' (by omega) (by omega) ?_
          intro u hu
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
          have hfeq_c : (H0'.filter (H.Adj a.val)).card = (H0.filter ((H.induce (R : Set (Fin m))).Adj a)).card := by
            refine Finset.card_bij (fun x hx => ⟨x, by
              obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
              exact b.2⟩) ?_ ?_ ?_
            · intro x hx
              obtain ⟨hxH, hxA⟩ := Finset.mem_filter.mp hx
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxH
              exact Finset.mem_filter.mpr ⟨hb, hxA⟩
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro b hb
              obtain ⟨hbH, hbA⟩ := Finset.mem_filter.mp hb
              exact ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, hbH, rfl⟩, hbA⟩, Subtype.ext rfl⟩
          rw [hfeq_c, hc']
          exact hdeg a ha
        have hcardR : Fintype.card (↑(R : Set (Fin m))) = R.card := Fintype.card_coe R
        have hsub := OddCaseAFA.faClosed_sub_dichotomy (by omega : 5 ≤ k) (by omega : m ≤ 4 * k - 5) ht3 ht2k hvz'
          (H.induce (R : Set (Fin m))) hcardR (by omega) (by omega) hindR hnoR hnowillR
        rcases hsub with hok | ⟨A0, B0, hd0, hA5, hAB, hBhi, hdA, hdB, hbd⟩
        · rw [hRc] at hok; exact False.elim (hnotfa hok)
        · let emb : (↑R) ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
          let A := A0.map emb
          let B := B0.map emb
          have hdisjAB : Disjoint A B := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx1
            obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hx2
            exact Finset.disjoint_left.mp hd0 ha (emb.injective hab.symm ▸ hb)
          have hAc : A.card = A0.card := Finset.card_map emb
          have hBc : B.card = B0.card := Finset.card_map emb
          have hAB_R : A0.card + B0.card ≤ m - U.card := by
            have hle := Finset.card_le_univ (A0 ∪ B0)
            rw [Finset.card_union_of_disjoint hd0] at hle
            change A0.card + B0.card ≤ Fintype.card ↑R at hle
            rw [Fintype.card_coe, hRc] at hle; exact hle
          have hdegA' : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card := by
            intro a ha; obtain ⟨a0, ha0, rfl⟩ := Finset.mem_map.mp ha
            have hfeq : B.filter (H.Adj a0.val) = (B0.filter ((H.induce (R : Set (Fin m))).Adj a0)).map emb := by
              ext x; simp only [B, Finset.mem_filter, Finset.mem_map]
              constructor
              · rintro ⟨⟨b0, hb0, rfl⟩, hadj⟩; exact ⟨b0, ⟨hb0, hadj⟩, rfl⟩
              · rintro ⟨b0, ⟨hb0, hadj⟩, rfl⟩; exact ⟨⟨b0, hb0, rfl⟩, hadj⟩
            rw [hBc]; change (B0.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a0.val)).card
            rw [hfeq, Finset.card_map]; exact hdA a0 ha0
          have hdegB' : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card := by
            intro b hb; obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp hb
            have hfeq : A.filter (H.Adj b0.val) = (A0.filter ((H.induce (R : Set (Fin m))).Adj b0)).map emb := by
              ext x; simp only [A, Finset.mem_filter, Finset.mem_map]
              constructor
              · rintro ⟨⟨a0, ha0, rfl⟩, hadj⟩; exact ⟨a0, ⟨ha0, hadj⟩, rfl⟩
              · rintro ⟨a0, ⟨ha0, hadj⟩, rfl⟩; exact ⟨⟨a0, ha0, rfl⟩, hadj⟩
            rw [hAc]; change (A0.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b0.val)).card
            rw [hfeq, Finset.card_map]; exact hdB b0 hb0
          have h8eR : 8 * (H.induce (R : Set (Fin m))).edgeFinset.card ≤
              (A.card + B.card) ^ 2 + 4 * A.card * B.card + 8 * k * ((m - U.card) - (A.card + B.card)) + 4 * (m - U.card) := by
            rw [hAc, hBc]
            rw [hRc] at hbd
            rcases hbd with hsq | hlin
            · have hdiff : (m - U.card) * (m - U.card) ≤
                  (A0.card + B0.card) * (A0.card + B0.card) + 8 * k * ((m - U.card) - (A0.card + B0.card)) := by
                have h1z : (A0.card : ℤ) + (B0.card : ℤ) + (U.card : ℤ) ≤ (m : ℤ) := by
                  exact_mod_cast (show A0.card + B0.card + U.card ≤ m by omega)
                have hm4kz : (m : ℤ) ≤ 4 * (k : ℤ) := by
                  exact_mod_cast (show m ≤ 4 * k by omega)
                zify [hUm, hAB_R]
                have h1 : 0 ≤ (((m : ℤ) - (U.card : ℤ)) - ((A0.card : ℤ) + (B0.card : ℤ))) *
                    (8 * (k : ℤ) - (((m : ℤ) - (U.card : ℤ)) + ((A0.card : ℤ) + (B0.card : ℤ)))) :=
                  mul_nonneg (by linarith only [h1z]) (by linarith only [h1z, hm4kz])
                have h1exp : (((m : ℤ) - (U.card : ℤ)) - ((A0.card : ℤ) + (B0.card : ℤ))) *
                    (8 * (k : ℤ) - (((m : ℤ) - (U.card : ℤ)) + ((A0.card : ℤ) + (B0.card : ℤ)))) =
                    ((A0.card : ℤ) + (B0.card : ℤ)) * ((A0.card : ℤ) + (B0.card : ℤ)) +
                    8 * (k : ℤ) * (((m : ℤ) - (U.card : ℤ)) - ((A0.card : ℤ) + (B0.card : ℤ))) -
                    ((m : ℤ) - (U.card : ℤ)) * ((m : ℤ) - (U.card : ℤ)) := by ring
                linarith only [h1, h1exp]
              have hsq2 : (A0.card + B0.card) ^ 2 = (A0.card + B0.card) * (A0.card + B0.card) := by ring
              rw [hsq2]; linarith only [hsq, hdiff]
            · have hsq2 : (A0.card + B0.card) ^ 2 = (A0.card + B0.card) * (A0.card + B0.card) := by ring
              rw [hsq2]; linarith only [hlin]
          have h8eH : 8 * H.edgeFinset.card + 8 * k ≤
              (A.card + B.card) ^ 2 + 4 * A.card * B.card + 8 * k * (m - (A.card + B.card)) + 12 * m := by
            have hABU : A.card + B.card + U.card ≤ m := by rw [hAc, hBc]; exact Nat.add_le_of_le_sub hUm hAB_R
            exact arith_8eH _ _ _ _ _ _ _ hUm hUpos hABU hsplit h8eR
          exact ⟨A, B, hdisjAB, by rw [hAc]; exact hA5, by rw [hAc, hBc]; exact hAB, by rw [hBc]; exact hBhi, hdegA', hdegB', h8eH⟩
      · right
        refine ⟨t, ht3, ht2k, hfaS, ?_, hH0⟩
        intro U hleU
        have hok : (H.induce ((Finset.univ \ U : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ OddCaseAFA.faClosed k t (m - U.card) := by
          by_contra hnot
          exact hbad ⟨U, hleU, hnot⟩
        change 2 * H.edgeFinset.card ≤ 2 * OddCaseAFA.faClosed k t (m - U.card) + 2 * (m - U.card) + U.card
        exact le_trans hleU (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hok) _) _)

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := solve_H1
