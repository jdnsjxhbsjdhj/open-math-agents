import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3` (Regime `1B`, `n + 14 <= L1 <= n + 50`)
-/


/-
# Shared Classical Extremal Cycle Backbone — Part 3: Block-Cut Decomposition

Self-contained, lint.py-compliant Lean 4.33.1 formalization of:
1. `IsTwoConnected G` and `IsTwoConnectedOn G S`: `3 <= |S|` and removing any vertex keeps `G[S]` connected
2. `exists_split_or_twoConn`: every finite graph of order `>= 2` is either disconnected,
   has a cut-vertex split `A ∪ B = univ`, `A ∩ B = {c}` with `e(G) = e(G[A]) + e(G[B])` and
   `2 <= |A| <= (|V| + 1) / 2`, is a single edge `K_2`, or is 2-connected
3. `block_cut_decomp`: every finite graph `G` decomposes into a list `Bs : List (Finset V)` of
   blocks (each either an edge `K_2` or 2-connected) with exact edge sum
   `e(G) = ∑_{B ∈ Bs} e(G[B])`, vertex excess `∑_{B ∈ Bs} (|B| - 1) <= |V| - 1`,
   and bipartite inheritance (`(∀ B ∈ Bs, (G.induce B).IsBipartite) -> G.IsBipartite`)
4. `block_cut_dp_bound`: generic superadditive block-cut DP upper bound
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

namespace OddCaseA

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

/- ### Part 1: Universal Crude Edge Bound (`1 <= r <= 6*k`) -/

private lemma crude_combine (k r a b ea eb : ℕ) (hk : 30 ≤ k)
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
theorem c_odd_free_crude_bound {k m_max : ℕ} (hk : 30 ≤ k) (hm_max : m_max ≤ 6 * k)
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

/- ### Part 2: Bipartite DFLY Peeling Dichotomy (`dfly_bip_peel_dichotomy`) -/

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

/- ### Part 3: Regime `1B` Dichotomy (`t_core = k + 1`, `1 <= r <= 6*k - 14`) -/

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
theorem c_odd_free_dfly_1B {k m_max : ℕ} (hk : 30 ≤ k) (hm_max : m_max ≤ 6 * k - 14)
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

/- ### Part 4: Regimes `1C` & `2B` Unified Dichotomy (`SubB` AsymDFLY OR `SubA` Williamson) -/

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
private lemma non_dfly_small_bip_lo_mul (k ts t a b : ℤ) (hk : 30 ≤ k)
    (hts : 6 * ts ≤ 2 * k) (ht : 3 ≤ t) (ha1 : 1 ≤ a) (hab : a ≤ b) (hsum : a + b ≤ 2 * k) :
    2 * (a * b + ts * b + a + b) * (2 * k - 1) ≤ (4 * k * k + t * t + 10 * k) * (a + b - 1) := by
  have htsb : 6 * (ts * b) ≤ 2 * k * b := by nlinarith
  have h2ab : 2 * (a * b + ts * b + a + b) ≤ (2 * k + 4) * (a + b - 1) := by
    have h0' : 0 ≤ (2 * k - (a + b)) * (a + b - 2) := by nlinarith
    nlinarith [sq_nonneg (b - a)]
  have hfac : (2 * k + 4) * (2 * k - 1) ≤ 4 * k * k + t * t + 10 * k := by nlinarith
  have hr1 : 0 ≤ a + b - 1 := by omega
  nlinarith

private lemma non_dfly_small_bip_lo (k ts a b : ℤ) (hk : 30 ≤ k)
    (hts : 6 * ts ≤ 2 * k) (ha1 : 1 ≤ a) (hab : a ≤ b) (hsum : a + b ≤ 2 * k) :
    a * b + ts * b + a + b ≤ 2 * k * (a + b - 1) := by
  nlinarith [sq_nonneg (b - a), sq_nonneg (a + b - 2 * k)]

private lemma non_dfly_small_bip_hi (k ts a b : ℤ) (hk : 30 ≤ k)
    (hts : 6 * ts ≤ 2 * k) (ha1 : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * k + 1)
    (hlo : 2 * k ≤ a + b) (hhi : a + b ≤ 6 * k - 2) :
    2 * (a * b + ts * b + a + b) ≤ 4 * k * (a + b - 1) - (4 * k * k - 14 * k) := by
  have htsb : 6 * (ts * b) ≤ 2 * k * b := by nlinarith
  have h1 : 0 ≤ (3 * k + 1 - b) * (3 * k + 1 - a) := by nlinarith
  have h2 : 0 ≤ (6 * k - 2 - (a + b)) * (a + b - 2 * k) := by nlinarith
  have h3 : 0 ≤ (b - a) * (3 * k + 1 - b) := by nlinarith
  nlinarith [sq_nonneg (3 * a - 3 * b + k), sq_nonneg (b - a), sq_nonneg (a + b - 6 * k + 2)]

private lemma non_dfly_small_bip_km1 (k ts a b : ℤ) (hk : 30 ≤ k)
    (hts : 6 * ts ≤ 2 * k) (ha1 : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * k + 1) :
    a * b + ts * b + a + b ≤ 2 * k * (a + b - 1) := by
  have htsb : 6 * (ts * b) ≤ 2 * k * b := by nlinarith
  have h1 : 0 ≤ (3 * k + 1 - b) * b := by nlinarith
  nlinarith [sq_nonneg (b - a)]

private lemma will_block_le_C (k t r : ℤ) (hk : 30 ≤ k)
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

private lemma subA_combine (k t r a b ea eb : ℕ) (hk : 30 ≤ k)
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

private lemma merged_split_step {k m_max t_max r : ℕ} (hk : 30 ≤ k) (hm_max : m_max ≤ 6 * k - 2)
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
      (∃ A0 B0 : Finset ↑(A : Set V), Disjoint A0 B0 ∧ (2 * k + 6) / 6 ≤ A0.card ∧ A0.card ≤ B0.card ∧ B0.card ≤ 3 * k + 1 ∧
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
      (∃ A0 B0 : Finset ↑(B : Set V), Disjoint A0 B0 ∧ (2 * k + 6) / 6 ≤ A0.card ∧ A0.card ≤ B0.card ∧ B0.card ≤ 3 * k + 1 ∧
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
      (∃ A0 B0 : Finset V, Disjoint A0 B0 ∧ (2 * k + 6) / 6 ≤ A0.card ∧ A0.card ≤ B0.card ∧ B0.card ≤ 3 * k + 1 ∧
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

private lemma merged_bip_step {k m_max t_max r : ℕ} (hk : 30 ≤ k) (hm_max : m_max ≤ 6 * k - 2)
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
      (∃ A B : Finset V, Disjoint A B ∧ (2 * k + 6) / 6 ≤ A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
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
  let tc := (2 * k + 6) / 6
  have htc1 : 1 ≤ tc := by dsimp only [tc]; omega
  have hts : 6 * (tc - 1) ≤ 2 * k := by dsimp only [tc]; omega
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
          (by omega) (by exact_mod_cast hts) (by omega) (by omega) (by omega)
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
private lemma merged_1C_2B_ind {k m_max t_max : ℕ} (hk : 30 ≤ k) (hm_max : m_max ≤ 6 * k - 2)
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
      (∃ A B : Finset V, Disjoint A B ∧ (2 * k + 6) / 6 ≤ A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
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
theorem c_odd_free_1C_2B_dichotomy {k m_max : ℕ} (hk : 30 ≤ k) (hm_max : m_max ≤ 6 * k - 2)
    (hvz : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m_max →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
        ∃ v : Fin r, H.degree v ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {m : ℕ} (hm : Fintype.card V = m) (hm_lo : 2 * k ≤ m) (hm_hi : m ≤ m_max)
    (hind : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ 3 * k + 1)
    (hno : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) :
    (∃ A B : Finset V, Disjoint A B ∧ 2 * k + 1 ≤ 6 * A.card ∧ A.card ≤ B.card ∧ B.card ≤ 3 * k + 1 ∧
      (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) ∧
      (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) ∧
      (8 * H.edgeFinset.card ≤ m * m + 4 * A.card * B.card + 4 * m ∨
       8 * H.edgeFinset.card ≤ (A.card + B.card) * (A.card + B.card) + 4 * A.card * B.card +
         8 * k * (m - (A.card + B.card)) + 4 * m)) ∨
    (∃ t : ℕ, 3 ≤ t ∧ t ≤ 2 * k ∧
      4 * H.edgeFinset.card + 4 * k * k ≤ 4 * k * m + t * t + 10 * k ∧
      (2 * k + 1 ≤ 6 * t →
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

end OddCaseA


/-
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

end OddEdgeSplit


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

/-- Main Theorem D1: for any odd cycle `O` of odd length `L >= 13` in `G[U]`,
if `¬ (cycleGraph (L - 2) ⊑ G.induce U)`, then
`3 * |{(x, y) : G.Adj (f x) (f y)}| <= L^2 + 6 * L` (equivalently `6 * e(O) <= L^2 + 6 * L`). -/
theorem thm_d1_chord_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L]
    (hL_odd : Odd L) (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U)) :
    3 * ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤
      L * L + L + 6 := by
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
  -- Bound Eeven by L (cycle edges) + 2 (gap 2) + sum over M = (L - 7)/2 even gaps in [4, L - 5]
  rcases hL_odd with ⟨m, hmL⟩
  let M := m - 3
  let F : ℕ → ℕ := fun t => ((Finset.univ : Finset (ZMod L)).filter (fun s => hasChZ G fz inv2 s (4 + 2 * t))).card
  have hEeven_le : Eeven.card ≤ L + 2 + ∑ t ∈ Finset.range M, F t := by
    let E_cyc := Eeven.filter (fun p => (p.2 - p.1).val = L - 1)
    let E_g2 := Eeven.filter (fun p => (p.2 - p.1).val = 2)
    let E_mid := Eeven.filter (fun p => 4 ≤ (p.2 - p.1).val ∧ (p.2 - p.1).val ≤ L - 5)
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
      -- Gap L - 3 is impossible (single chord yields C_{L - 2}!)
      have hneL3 : (p.2 - p.1).val ≠ L - 3 := by
        intro hL3
        have hp2 : p.2 = ⟨(p.1.val + (L - 3)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          apply Fin.ext
          have hadd := Fin.val_add p.1 (p.2 - p.1)
          rw [add_sub_cancel, hL3] at hadd
          exact hadd
        have hch : G.Adj (f p.1) (f ⟨(p.1.val + (L - 3)) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
          rwa [← hp2]
        have hcyc := odd_cycle_of_even_chord (by omega) f hmem hadj p.1 (L - 3) (by omega) (le_refl _) hch
        rw [show L - 3 + 1 = L - 2 by omega] at hcyc; exact hno hcyc
      by_cases hL1 : (p.2 - p.1).val = L - 1
      · left; exact ⟨hp, hL1⟩
      · by_cases h2 : (p.2 - p.1).val = 2
        · right; left; exact ⟨hp, h2⟩
        · right; right; exact ⟨hp, by omega, by omega⟩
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
  have hsum_M : 2 * (∑ t ∈ Finset.range M, F t) ≤ 2 * (q * L) + r * (L - 1) := by
    have hM_eq : M = 3 * q + r := (Nat.div_add_mod M 3).symm
    have hhr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hhr with hr0 | hr1 | hr2
    · rw [show M = 3 * q by omega, hr0]; have := hsum_range q (by omega); omega
    · rw [show M = 3 * q + 1 by omega, hr1, Finset.sum_range_succ]
      have := hsum_range q (by omega); have := hsingle_F (3 * q) (by omega); omega
    · rw [show M = (3 * q + 1) + 1 by omega, hr2, Finset.sum_range_succ, Finset.sum_range_succ]
      have := hsum_range q (by omega); have := hsingle_F (3 * q) (by omega)
      have := hsingle_F (3 * q + 1) (by omega); omega
  have hqr : 3 * q + r = M := Nat.div_add_mod M 3
  have hr_lt : r < 3 := Nat.mod_lt M (by omega)
  have h6M : 6 * q + 2 * r + 7 = L := by omega
  have hrL : r * (L - 1) + r = r * L := by
    calc r * (L - 1) + r = r * (L - 1 + 1) := by ring
      _ = r * L := by rw [show L - 1 + 1 = L by omega]
  change 3 * Eord.card ≤ L * L + L + 6
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2 <;> nlinarith

end OddCycleLibD1


namespace OddCycleLibC1

open SimpleGraph Finset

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

/- ### Section 2: Single-Vertex Detour & External Degree Bounds (`Lemma 1`) -/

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

/- ### Section 3: 2-Vertex Non-Crossing (3,3) and Crossing (k1+k2=6) `C_{L-2}` Lemmas -/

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

/- ### Section 4: Zero-Exhaustion Theorem C1 on `ZMod L` (`8 * min(|A|, |B|) <= 3 * L + 25`) -/

/-- Zero-exhaustion start-block charging on `ZMod L`: if `A' ⊆ ZMod L` (`L >= 13`) avoids `+3` and `+4`,
then for any `q1 ∈ {1, 2}, q2 ∈ {2, 3}` (`q1 ≠ q2`), `5 * |A'| <= 3 * |A' ∪ (A' + q1) ∪ (A' + q2)|`. -/
private lemma start_block_charging_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A' : Finset (ZMod L))
    (hno3 : ∀ x ∈ A', x + 3 ∉ A') (hno4 : ∀ x ∈ A', x + 4 ∉ A')
    (q1 q2 : ZMod L) (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 2 ∨ q2 = 3) (hq12 : q1 ≠ q2) :
    5 * A'.card ≤ 3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := by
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
  have hlocal : ∀ s ∈ S, 5 * (blk s).card ≤ 3 * (Qblk s).card := by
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
      have hQ5 : 5 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring
            · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
          simpa using hT
        · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
      omega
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
      omega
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
      omega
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
      omega
  have hQsub : S.biUnion Qblk ⊆ A' ∪ A'.image (· + q1) ∪ A'.image (· + q2) := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨s, _, hzs⟩ := hz
    simp only [Qblk, Finset.mem_union, Finset.mem_image] at hzs ⊢
    rcases hzs with (h0 | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact Or.inl (Or.inl (Finset.mem_filter.mp h0).1)
    · exact Or.inl (Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩)
    · exact Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩
  calc 5 * A'.card ≤ 5 * (S.biUnion blk).card := Nat.mul_le_mul_left 5 (Finset.card_le_card hcover)
    _ ≤ 5 * ∑ s ∈ S, (blk s).card := Nat.mul_le_mul_left 5 Finset.card_biUnion_le
    _ = ∑ s ∈ S, 5 * (blk s).card := Finset.mul_sum _ _ _
    _ ≤ ∑ s ∈ S, 3 * (Qblk s).card := Finset.sum_le_sum hlocal
    _ = 3 * ∑ s ∈ S, (Qblk s).card := (Finset.mul_sum _ _ _).symm
    _ = 3 * (S.biUnion Qblk).card := by rw [Finset.card_biUnion hQdisj]
    _ ≤ 3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := Nat.mul_le_mul_left 3 (Finset.card_le_card hQsub)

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
    (hH3 : (A.filter (fun x => x + 3 ∈ A)).card ≤ 2)
    (hcr : ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A →
      ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    5 * A.card + 3 * B.card ≤ 3 * L + 25 := by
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
  -- Combine start_block_charging_zmod on A' = A \ H3(A) with (ka, kb)!
  let A' := A.filter (fun x => x + 3 ∉ A)
  have hA'_card : A.card ≤ A'.card + 2 := by
    have hsp := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x + 3 ∈ A)
    dsimp only [A']
    omega
  have hA'_no3 : ∀ x ∈ A', x + 3 ∉ A' := fun x hx hx3 =>
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx3).1
  have hA'_no4 : ∀ x ∈ A', x + 4 ∉ A' := fun x hx hx4 =>
    hA_no4 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx4).1
  have hfinish : ∀ (ka kb : ℕ), (ka = 1 ∨ ka = 5) → (kb = 2 ∨ kb = 4) →
      (Sk ka \ Sk 3).card ≤ 1 → (Sk kb \ Sk 3).card ≤ 1 →
      5 * A.card + 3 * B.card ≤ 3 * L + 25 := by
    intro ka kb hka hkb haka hakb
    let AP := A.image (fun x => x - (ka : ZMod L)) ∪
              A.image (fun x => x - (kb : ZMod L)) ∪
              A.image (fun x => x - (3 : ZMod L))
    have hB_AP : (B ∩ AP).card ≤ 5 := by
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
        _ ≤ 5 := by omega
    have hB_plus_AP : B.card + AP.card ≤ L + 5 := by
      have hu := Finset.card_union_add_card_inter B AP
      have hleL : (B ∪ AP).card ≤ L := by
        have := Finset.card_le_univ (B ∪ AP); simpa [ZMod.card] using this
      omega
    have h5A'_le : 5 * A'.card ≤ 3 * AP.card := by
      have hshift_card : ∀ (m0 q1 q2 : ZMod L),
          (q1 = 1 ∨ q1 = 2) → (q2 = 2 ∨ q2 = 3) → q1 ≠ q2 →
          (∀ x ∈ A', x - m0 ∈ AP ∧ x + q1 - m0 ∈ AP ∧ x + q2 - m0 ∈ AP) →
          5 * A'.card ≤ 3 * AP.card := by
        intro m0 q1 q2 hq1 hq2 hq12 hmem_sh
        let Qset := A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)
        have h1 : 5 * A'.card ≤ 3 * Qset.card := start_block_charging_zmod hL A' hA'_no3 hA'_no4 q1 q2 hq1 hq2 hq12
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
        omega
      have hne_z : ∀ a b : ℕ, a < b → b < 5 → (a : ZMod L) ≠ (b : ZMod L) := by
        intro a b hab hb h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      have hA'_sub : ∀ x ∈ A', x ∈ A := fun x hx => (Finset.mem_filter.mp hx).1
      rcases hka with rfl | rfl <;> rcases hkb with rfl | rfl
      · apply hshift_card 3 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩),
                Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩
      · apply hshift_card 4 1 3 (Or.inl rfl) (Or.inr rfl) (by simpa using hne_z 1 3 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩
      · apply hshift_card 5 2 3 (Or.inr rfl) (Or.inr rfl) (by simpa using hne_z 2 3 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩
      · apply hshift_card 5 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)⟩
    omega
  rcases ha15 with (h1e | h5e) | ⟨ha1_le, _⟩ <;> rcases ha24 with ha2_le | ha4_le
  · exact hfinish 1 2 (Or.inl rfl) (Or.inl rfl) (by simp [h1e]) ha2_le
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) (by simp [h1e]) ha4_le
  · exact hfinish 5 2 (Or.inr rfl) (Or.inl rfl) (by simp [h5e]) ha2_le
  · exact hfinish 5 4 (Or.inr rfl) (Or.inr rfl) (by simp [h5e]) ha4_le
  · exact hfinish 1 2 (Or.inl rfl) (Or.inl rfl) ha1_le ha2_le
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) ha1_le ha4_le

/-- Main Theorem C1 (zero-exhaustion): `8 * min(d(u, O), d(v, O)) <= 3 * L + 25` for all `L >= 13`. -/
theorem thm_c1_pair_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    8 * min A.card B.card ≤ 3 * L + 25 := by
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
  -- Either |H3(Az)| <= 2 or |H3(Bz)| <= 2!
  let H3A := Az.filter (fun x => x + 3 ∈ Az)
  let H3B := Bz.filter (fun x => x + 3 ∈ Bz)
  by_cases hBemp : H3B = ∅
  · have hB0 : H3B.card ≤ 2 := by simp [hBemp]
    have h1 := thm_c1_asym_zmod hL_ge Bz Az (hno4 v hvU hv_out) (hno4 u huU hu_out) hB0
      (hcr_gen v u hvU huU huv.symm hv_out hu_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
    have hA2 : H3A.card ≤ 2 := by
      let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
      have hT_card : T.card = H3A.card := by
        apply Finset.card_image_of_injOn
        intro a _ b _ hab; have := (ZMod.val_injective L) hab; linear_combination this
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
      by_contra hgt2
      push Not at hgt2
      let e := T.orderEmbOfFin rfl
      have m0 : e ⟨0, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨0, by omega⟩
      have m1 : e ⟨1, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨1, by omega⟩
      have m2 : e ⟨2, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨2, by omega⟩
      have s01 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ := e.strictMono (by show 0 < 1; omega)
      have s12 : e ⟨1, by omega⟩ < e ⟨2, by omega⟩ := e.strictMono (by show 1 < 2; omega)
      have h05 := hT_sub _ m0; have h15 := hT_sub _ m1; have h25 := hT_sub _ m2
      have n01 := hT_no_adj _ m0 _ m1 s01
      have n12 := hT_no_adj _ m1 _ m2 s12
      have n02 := hT_no_adj _ m0 _ m2 (lt_trans s01 s12)
      omega
    have h1 := thm_c1_asym_zmod hL_ge Az Bz (hno4 u huU hu_out) (hno4 v hvU hv_out) hA2
      (hcr_gen u v huU hvU huv hu_out hv_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega

end OddCycleLibC1

namespace GraphLib

open SimpleGraph Finset

/- ### Section 1: Fin Arithmetic, Cycle and Path Bridges -/

theorem fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

theorem fin_mk_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a : ℕ} (ha : a + 1 < n) :
    (⟨a, by omega⟩ : Fin n) + 1 = ⟨a + 1, ha⟩ := by
  apply Fin.ext
  rw [fin_val_add_one hn]
  simp [ha]

/-- A simple path of length `L` between `u` and `v` in `G`. -/
def HasPath {V : Type*} (G : SimpleGraph V) (u v : V) (L : ℕ) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ p.length = L

/-- An injective map `f : Fin L -> V` with cyclic adjacency gives `cycleGraph L ⊑ G` for `L >= 3`. -/
theorem cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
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

/-- Conversely, `cycleGraph L ⊑ G` for `L >= 3` yields an injective cyclic map `Fin L -> V`. -/
theorem exists_fin_adj_of_cycleGraph {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (hc : cycleGraph L ⊑ G) :
    ∃ f : Fin L → V, Function.Injective f ∧ ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨c⟩ := hc
  refine ⟨c.toHom, c.injective, ?_⟩
  intro i
  apply c.toHom.map_rel
  rw [SimpleGraph.cycleGraph_adj']
  right
  have hsub : i + 1 - i = (1 : Fin L) := add_sub_cancel_left i 1
  rw [hsub]
  simp [Nat.mod_eq_of_lt (by omega : 1 < L)]

/-- A walk built from a function `f : Fin (L + 1) -> V` with consecutive adjacency. -/
def walkOfFin {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V),
      (∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) →
      G.Walk (f 0) (f (Fin.last L))
  | 0, _, _ => Walk.nil
  | _ + 1, f, hadj =>
      Walk.cons (hadj 0)
        (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))

theorem walkOfFin_length {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFin f hadj).length = L
  | 0, _, _ => rfl
  | L + 1, f, hadj => by
      change (Walk.cons (hadj 0) (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))).length = L + 1
      rw [Walk.length_cons, walkOfFin_length]

theorem walkOfFin_support {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFin f hadj).support = List.ofFn f
  | 0, f, _ => by
      simp [walkOfFin, List.ofFn_succ]
  | _ + 1, f, hadj => by
      change (Walk.cons (hadj 0) (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))).support =
        List.ofFn f
      rw [Walk.support_cons, walkOfFin_support, Fin.castSucc_zero]; symm; exact List.ofFn_succ

theorem hasPath_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) :
    HasPath G (f 0) (f (Fin.last L)) L := by
  refine ⟨walkOfFin f hadj, ?_, walkOfFin_length f hadj⟩
  rw [Walk.isPath_def, walkOfFin_support]
  exact List.nodup_ofFn.mpr hinj

/-- Extract a `Fin (L + 1) -> V` representation from `HasPath G u v L`. -/
theorem exists_fin_of_hasPath {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (hp : HasPath G u v L) :
    ∃ f : Fin (L + 1) → V, Function.Injective f ∧ f 0 = u ∧ f (Fin.last L) = v ∧
      ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ) := by
  obtain ⟨p, hpath, hlen⟩ := hp
  let f : Fin (L + 1) → V := fun i => p.getVert i.val
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hsup_len : p.support.length = L + 1 := by rw [Walk.length_support, hlen]
    have hnd := hpath.support_nodup
    have hget : p.support[i.val]'(by omega) = p.support[j.val]'(by omega) := by
      rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
      exact hij
    have h1 := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i.val, by omega⟩)
      (a₂ := ⟨j.val, by omega⟩) hget
    exact Fin.ext (Fin.mk.inj h1)
  · simp [f]
  · simp [f, Fin.last, ← hlen]
  · intro i
    have hi_lt := i.isLt
    exact p.adj_getVert_succ (by simp [Fin.castSucc]; omega)

/-- Helper: adding a single edge `u ~ v` to `G`. -/
def addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

theorem le_addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v :=
  le_sup_left

theorem adj_addEdge {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y := by
  simp only [addEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]

end GraphLib


/-
# Shared Classical Extremal Cycle Backbone — Part 6: Asymmetric DFLY Bipanconnectivity

Complete, self-contained, lint.py-compliant Lean 4.33.1 formalization of the
Asymmetric DFLY Bipanconnectivity Theorem (`ASYM_DFLY_PROOF.md`, accepted `#10`):

Let `G` be a bipartite graph with bipartition `(X, Y)` of sizes `2 <= |X| = a <= |Y| = b`
satisfying `deg(x) >= (b + 1) / 2 + 1` for all `x ∈ X` and `deg(y) >= (a + 1) / 2 + 1`
for all `y ∈ Y`. Then for every pair of distinct vertices `u, v`:
1. (Case `XX`) `u, v ∈ X`: `HasPath G u v l` for every even `l ∈ [2, 2 * a - 2]`.
2. (Case `XY`/`YX`) `u ∈ X, v ∈ Y` (or `u ∈ Y, v ∈ X`): `HasPath G u v l` for every odd
   `l ∈ [3, 2 * a - 1]`.
3. (Case `YY`) `u, v ∈ Y`: `HasPath G u v l` for every even `l ∈ [2, min (2 * a) (2 * b - 2)]`.
-/

namespace GraphLib

open SimpleGraph Finset

/-- Wrapper around `hasPath_of_fin_adj` with explicit endpoint equalities. -/
theorem hasPath_of_fin_adj_ends {V : Type*} {G : SimpleGraph V} {u v : V} {l : ℕ}
    (q : Fin (l + 1) → V) (hqinj : Function.Injective q)
    (h0 : q 0 = u) (hl : q (Fin.last l) = v)
    (hqadj : ∀ i : Fin l, G.Adj (q i.castSucc) (q i.succ)) :
    HasPath G u v l := by
  rw [← h0, ← hl]
  exact hasPath_of_fin_adj q hqinj hqadj


/- ### Section 1: Four Elementary Path-Lengthening Surgeries (`l -> l + 2`) -/

/-- Surgery 1: replace a single edge `(z i, z (i + 1))` of a path `z : Fin (l + 1) -> V`
by a 3-path `z i - w1 - w2 - z (i + 1)` using two distinct external vertices `w1, w2 ∉ Im(z)`. -/
theorem hasPath_replace_1_by_3 {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {i : ℕ} (hi : i + 1 ≤ l) {w1 w2 : V} (hw12 : w1 ≠ w2)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k) (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (h1 : G.Adj (z ⟨i, by omega⟩) w1) (h2 : G.Adj w1 w2)
    (h3 : G.Adj w2 (z ⟨i + 1, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  let q : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val ≤ i then z ⟨k.val, by omega⟩
    else if h2 : k.val = i + 1 then w1
    else if h3 : k.val = i + 2 then w2
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact Fin.ext (Fin.mk.inj (hzinj hab))
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [q]; rw [dif_pos (by simp)]; rfl
  · dsimp only [q]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [q]
    by_cases hk1 : k.val + 1 ≤ i
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val = i
      · rw [dif_pos (by simp [hk2]), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ, hk2])]
        have : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp [hk2])
        rw [this]; exact h1
      · by_cases hk3 : k.val = i + 1
        · rw [dif_neg (by simp; omega), dif_pos (by simp [hk3]),
            dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
            dif_pos (by simp [Fin.succ, hk3])]
          exact h2
        · by_cases hk4 : k.val = i + 2
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk4]),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_neg (by simp [Fin.succ]; omega)]
            have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨i + 1, by omega⟩ :=
              Fin.ext (by simp [Fin.succ, hk4])
            rw [this]; exact h3
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_neg (by simp [Fin.succ]; omega)]
            have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
            have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
            rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/-- Surgery 2: replace a 2-path `(z i, z (i + 1), z (i + 2))` of `z : Fin (l + 1) -> V`
by a 4-path `z i - w1 - w2 - w3 - z (i + 2)` using three pairwise distinct external vertices. -/
theorem hasPath_replace_2_by_4 {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {i : ℕ} (hi : i + 2 ≤ l) {w1 w2 w3 : V}
    (hw12 : w1 ≠ w2) (hw13 : w1 ≠ w3) (hw23 : w2 ≠ w3)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k)
    (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (hw3 : ∀ k : Fin (l + 1), w3 ≠ z k)
    (h1 : G.Adj (z ⟨i, by omega⟩) w1) (h2 : G.Adj w1 w2)
    (h3 : G.Adj w2 w3) (h4 : G.Adj w3 (z ⟨i + 2, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  let q : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val ≤ i then z ⟨k.val, by omega⟩
    else if h2 : k.val = i + 1 then w1
    else if h3 : k.val = i + 2 then w2
    else if h4 : k.val = i + 3 then w3
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab.symm (hw3 _)
    all_goals try exact absurd hab (hw3 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals try exact absurd hab hw13
    all_goals try exact absurd hab.symm hw13
    all_goals try exact absurd hab hw23
    all_goals try exact absurd hab.symm hw23
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [q]; rw [dif_pos (by simp)]; rfl
  · dsimp only [q]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [q]
    by_cases hk1 : k.val + 1 ≤ i
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val = i
      · rw [dif_pos (by simp [hk2]), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ, hk2])]
        have : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp [hk2])
        rw [this]; exact h1
      · by_cases hk3 : k.val = i + 1
        · rw [dif_neg (by simp; omega), dif_pos (by simp [hk3]),
            dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
            dif_pos (by simp [Fin.succ, hk3])]
          exact h2
        · by_cases hk4 : k.val = i + 2
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk4]),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ, hk4])]
            exact h3
          · by_cases hk5 : k.val = i + 3
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                dif_pos (by simp [hk5]),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
              have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨i + 2, by omega⟩ :=
                Fin.ext (by simp [Fin.succ, hk5])
              rw [this]; exact h4
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                dif_neg (by simp; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
              have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                  (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
              have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                  (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
              rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/-- Surgery 3 (Case 1): `z_0 .. z_i - w1 - z_j .. z_{i+1} - w2 - z_{j+1} .. z_l` (`i + 2 <= j < l`). -/
theorem hasPath_surgery_case1 {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < l)
    {w1 w2 : V} (hw12 : w1 ≠ w2)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k) (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (h1 : G.Adj (z ⟨i, by omega⟩) w1) (h2 : G.Adj w1 (z ⟨j, by omega⟩))
    (h3 : G.Adj (z ⟨i + 1, by omega⟩) w2) (h4 : G.Adj w2 (z ⟨j + 1, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  -- Segments: [0..i] -> z k; i+1 -> w1; [i+2..j+1] -> z (i + j + 2 - k); j+2 -> w2; [j+3..l+2] -> z (k - 2)
  let q : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val ≤ i then z ⟨k.val, by omega⟩
    else if h2 : k.val = i + 1 then w1
    else if h3 : k.val ≤ j + 1 then z ⟨i + j + 2 - k.val, by omega⟩
    else if h4 : k.val = j + 2 then w2
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [q]; rw [dif_pos (by simp)]; rfl
  · dsimp only [q]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [q]
    by_cases hk1 : k.val + 1 ≤ i
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val = i
      · rw [dif_pos (by simp [hk2]), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ, hk2])]
        have : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp [hk2])
        rw [this]; exact h1
      · by_cases hk3 : k.val = i + 1
        · rw [dif_neg (by simp; omega), dif_pos (by simp [hk3]),
            dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
            dif_pos (by simp [Fin.succ]; omega)]
          have : (⟨i + j + 2 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨j, by omega⟩ :=
            Fin.ext (by simp [Fin.succ, hk3])
          rw [this]; exact h2
        · by_cases hk4 : k.val + 1 ≤ j + 1
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_pos (by simp [Fin.succ]; omega)]
            set p := i + j + 1 - k.val
            have heq1 : (⟨i + j + 2 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) =
                (⟨p, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ, p]; omega)
            have heq2 : (⟨i + j + 2 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                (⟨p, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [Fin.succ, p])
            rw [heq1, heq2]; exact (hzadj ⟨p, by omega⟩).symm
          · by_cases hk5 : k.val = j + 1
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk5]),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ, hk5])]
              have : (⟨i + j + 2 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i + 1, by omega⟩ :=
                Fin.ext (by simp [hk5]; omega)
              rw [this]; exact h3
            · by_cases hk6 : k.val = j + 2
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_pos (by simp [hk6]),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨j + 1, by omega⟩ :=
                  Fin.ext (by simp [Fin.succ, hk6])
                rw [this]; exact h4
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_neg (by simp; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
                have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
                rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/-- Surgery 4 (Subcase 2c): `z_0 .. z_{p-1} - z_{q-1} .. z_p - w1 - w2 - z_q .. z_l` (`1 <= p`, `p + 2 <= q <= l`). -/
theorem hasPath_surgery_sub2c {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p + 2 ≤ q) (hq : q ≤ l)
    {w1 w2 : V} (hw12 : w1 ≠ w2)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k) (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (h1 : G.Adj (z ⟨p - 1, by omega⟩) (z ⟨q - 1, by omega⟩))
    (h2 : G.Adj (z ⟨p, by omega⟩) w1) (h3 : G.Adj w1 w2)
    (h4 : G.Adj w2 (z ⟨q, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  -- Segments: [0..p-1] -> z k; [p..q-1] -> z (p + q - 1 - k); q -> w1; q+1 -> w2; [q+2..l+2] -> z (k - 2)
  let r : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val < p then z ⟨k.val, by omega⟩
    else if h2 : k.val < q then z ⟨p + q - 1 - k.val, by omega⟩
    else if h3 : k.val = q then w1
    else if h4 : k.val = q + 1 then w2
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends r
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [r] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [r]; rw [dif_pos (by simp; omega)]; rfl
  · dsimp only [r]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [r]
    by_cases hk1 : k.val + 1 < p
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val + 1 = p
      · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ]; omega)]
        have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨p - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        have heq2 : (⟨p + q - 1 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨q - 1, by omega⟩ :=
          Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]; exact h1
      · by_cases hk3 : k.val + 1 < q
        · rw [dif_neg (by simp; omega), dif_pos (by simp; omega),
            dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ]; omega)]
          set s := p + q - 2 - k.val
          have heq1 : (⟨p + q - 1 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) =
              (⟨s, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ, s]; omega)
          have heq2 : (⟨p + q - 1 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
              (⟨s, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [Fin.succ, s]; omega)
          rw [heq1, heq2]; exact (hzadj ⟨s, by omega⟩).symm
        · by_cases hk4 : k.val + 1 = q
          · rw [dif_neg (by simp; omega), dif_pos (by simp; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_pos (by simp [Fin.succ]; omega)]
            have : (⟨p + q - 1 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨p, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [this]; exact h2
          · by_cases hk5 : k.val = q
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk5]),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ, hk5])]
              exact h3
            · by_cases hk6 : k.val = q + 1
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_pos (by simp [hk6]),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨q, by omega⟩ :=
                  Fin.ext (by simp [Fin.succ, hk6])
                rw [this]; exact h4
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_neg (by simp; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
                have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
                rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/- ### Section 2: Bipartite Parity & Common-Neighbor Helpers -/

/-- A bipartite partition of `G` into disjoint finsets `X, Y` covering all vertices. -/
structure Bipartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  X : Finset V
  Y : Finset V
  hdisj : Disjoint X Y
  hcover : X ∪ Y = Finset.univ
  hedge : ∀ u v, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)

theorem Bipartition.mem_Y_of_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (B : Bipartition G) {x y : V} (hx : x ∈ B.X) (h : G.Adj x y) : y ∈ B.Y := by
  rcases B.hedge x y h with ⟨_, hy⟩ | ⟨hy, _⟩
  · exact hy
  · exact absurd hx (Finset.disjoint_right.mp B.hdisj hy)

theorem Bipartition.mem_X_of_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (B : Bipartition G) {y x : V} (hy : y ∈ B.Y) (h : G.Adj y x) : x ∈ B.X := by
  rcases B.hedge y x h with ⟨hx, _⟩ | ⟨_, hx⟩
  · exact absurd hy (Finset.disjoint_left.mp B.hdisj hx)
  · exact hx

theorem Bipartition.neighborFinset_subset_Y {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G) {x : V} (hx : x ∈ B.X) :
    G.neighborFinset x ⊆ B.Y := fun _ hy =>
  B.mem_Y_of_adj hx ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)

theorem Bipartition.neighborFinset_subset_X {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G) {y : V} (hy : y ∈ B.Y) :
    G.neighborFinset y ⊆ B.X := fun _ hx =>
  B.mem_X_of_adj hy ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)

/-- Parity alternation along a path in a bipartite graph. -/
theorem bip_path_parity {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (B : Bipartition G)
    {l : ℕ} (z : Fin (l + 1) → V) (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ)) :
    (z 0 ∈ B.X → ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.X) ∧ (k.val % 2 = 1 → z k ∈ B.Y)) ∧
    (z 0 ∈ B.Y → ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.Y) ∧ (k.val % 2 = 1 → z k ∈ B.X)) := by
  have aux : ∀ (k : ℕ) (hk : k ≤ l),
      (z 0 ∈ B.X → (k % 2 = 0 → z ⟨k, by omega⟩ ∈ B.X) ∧ (k % 2 = 1 → z ⟨k, by omega⟩ ∈ B.Y)) ∧
      (z 0 ∈ B.Y → (k % 2 = 0 → z ⟨k, by omega⟩ ∈ B.Y) ∧ (k % 2 = 1 → z ⟨k, by omega⟩ ∈ B.X)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun h0 => ⟨fun _ => h0, fun h => by omega⟩, fun h0 => ⟨fun _ => h0, fun h => by omega⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihX, ihY⟩ := ih (by omega)
      have hadj : G.Adj (z ⟨k, by omega⟩) (z ⟨k + 1, by omega⟩) := hzadj ⟨k, by omega⟩
      constructor
      · intro h0
        obtain ⟨hX, hY⟩ := ihX h0
        exact ⟨fun hm => B.mem_X_of_adj (hY (by omega)) hadj,
               fun hm => B.mem_Y_of_adj (hX (by omega)) hadj⟩
      · intro h0
        obtain ⟨hY, hX⟩ := ihY h0
        exact ⟨fun hm => B.mem_Y_of_adj (hX (by omega)) hadj,
               fun hm => B.mem_X_of_adj (hY (by omega)) hadj⟩
  exact ⟨fun h0 k => (aux k.val (by have := k.isLt; omega)).1 h0,
         fun h0 k => (aux k.val (by have := k.isLt; omega)).2 h0⟩

/-- Common-neighbor lower bound: two subsets of `S` with sum of sizes `>= |S| + 2` share `>= 2` elements. -/
theorem card_inter_ge_two {V : Type*} [DecidableEq V] {A B S : Finset V}
    (hA : A ⊆ S) (hB : B ⊆ S) (hsum : S.card + 2 ≤ A.card + B.card) :
    2 ≤ (A ∩ B).card := by
  have hu := Finset.card_union_add_card_inter A B
  have hle : (A ∪ B).card ≤ S.card := Finset.card_le_card (Finset.union_subset hA hB)
  omega

/-- Complete bipartite path builder (`K_{a, b}` handles Step 0: `a ∈ {2, 3}`!). -/
theorem hasPath_complete_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (B : Bipartition G)
    (hcomp : ∀ x ∈ B.X, ∀ y ∈ B.Y, G.Adj x y)
    {u v : V} (huv : u ≠ v) {l : ℕ} (hl2 : 2 ≤ l)
    (hspec :
      (u ∈ B.X ∧ v ∈ B.X ∧ l % 2 = 0 ∧ l / 2 + 1 ≤ B.X.card ∧ l / 2 ≤ B.Y.card) ∨
      (u ∈ B.X ∧ v ∈ B.Y ∧ l % 2 = 1 ∧ (l + 1) / 2 ≤ B.X.card ∧ (l + 1) / 2 ≤ B.Y.card) ∨
      (u ∈ B.Y ∧ v ∈ B.Y ∧ l % 2 = 0 ∧ l / 2 ≤ B.X.card ∧ l / 2 + 1 ≤ B.Y.card)) :
    HasPath G u v l := by
  classical
  rcases hspec with ⟨huX, hvX, hpar, hXsz, hYsz⟩ | ⟨huX, hvY, hpar, hXsz, hYsz⟩ | ⟨huY, hvY, hpar, hXsz, hYsz⟩
  · -- Case XX
    let Xr := (B.X.erase u).erase v
    have hXr : Xr.card = B.X.card - 2 := by
      have hv_in : v ∈ B.X.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvX⟩
      dsimp only [Xr]; rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem huX]; omega
    have eX := Xr.equivFin
    have eY := B.Y.equivFin
    let z : Fin (l + 1) → V := fun k =>
      if h0 : k.val = 0 then u
      else if hl : k.val = l then v
      else if hp : k.val % 2 = 0 then (eX.symm ⟨k.val / 2 - 1, by have := k.isLt; omega⟩).1
      else (eY.symm ⟨k.val / 2, by have := k.isLt; omega⟩).1
    have hz_mem : ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.X) ∧ (k.val % 2 = 1 → z k ∈ B.Y) := by
      intro k; dsimp only [z]
      split_ifs with h0 hl hp
      · exact ⟨fun _ => huX, fun h => by omega⟩
      · exact ⟨fun _ => hvX, fun h => by omega⟩
      · exact ⟨fun _ => Finset.erase_subset _ _ (Finset.erase_subset _ _ (eX.symm _).2), fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => (eY.symm _).2⟩
    apply hasPath_of_fin_adj_ends z
    · intro a b hab; have ha := a.isLt; have hb := b.isLt
      have hsame_par : a.val % 2 = b.val % 2 := by
        by_contra hne
        by_cases hap : a.val % 2 = 0
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem a).1 hap) (hab ▸ (hz_mem b).2 (by omega))
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem b).1 (by omega)) (hab.symm ▸ (hz_mem a).2 (by omega))
      dsimp only [z] at hab
      by_cases hap : a.val % 2 = 0
      · have hbp : b.val % 2 = 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try exact absurd hab huv
        all_goals try exact absurd hab.symm huv
        all_goals try (have hm := (eX.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eX.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eX.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eX.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eX.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
      · have hbp : b.val % 2 ≠ 0 := by omega
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg hap,
          dif_neg (by omega), dif_neg (by omega), dif_neg hbp] at hab
        have h1 := Fin.mk.inj (eY.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega)
    · dsimp only [z]; rw [dif_pos (by simp)]
    · dsimp only [z]; rw [dif_neg (by simp [Fin.last]; omega), dif_pos (by simp [Fin.last])]
    · intro k
      by_cases hp : k.val % 2 = 0
      · exact hcomp _ ((hz_mem k.castSucc).1 (by simpa using hp)) _ ((hz_mem k.succ).2 (by simp [Fin.succ]; omega))
      · exact (hcomp _ ((hz_mem k.succ).1 (by simp [Fin.succ]; omega)) _ ((hz_mem k.castSucc).2 (by simp; omega))).symm
  · -- Case XY
    let Xr := B.X.erase u
    let Yr := B.Y.erase v
    have hXr : Xr.card = B.X.card - 1 := Finset.card_erase_of_mem huX
    have hYr : Yr.card = B.Y.card - 1 := Finset.card_erase_of_mem hvY
    have eX := Xr.equivFin
    have eY := Yr.equivFin
    let z : Fin (l + 1) → V := fun k =>
      if h0 : k.val = 0 then u
      else if hl : k.val = l then v
      else if hp : k.val % 2 = 0 then (eX.symm ⟨k.val / 2 - 1, by have := k.isLt; omega⟩).1
      else (eY.symm ⟨k.val / 2, by have := k.isLt; omega⟩).1
    have hz_mem : ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.X) ∧ (k.val % 2 = 1 → z k ∈ B.Y) := by
      intro k; dsimp only [z]
      split_ifs with h0 hl hp
      · exact ⟨fun _ => huX, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => hvY⟩
      · exact ⟨fun _ => Finset.erase_subset _ _ (eX.symm _).2, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => Finset.erase_subset _ _ (eY.symm _).2⟩
    apply hasPath_of_fin_adj_ends z
    · intro a b hab; have ha := a.isLt; have hb := b.isLt
      have hsame_par : a.val % 2 = b.val % 2 := by
        by_contra hne
        by_cases hap : a.val % 2 = 0
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem a).1 hap) (hab ▸ (hz_mem b).2 (by omega))
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem b).1 (by omega)) (hab.symm ▸ (hz_mem a).2 (by omega))
      dsimp only [z] at hab
      by_cases hap : a.val % 2 = 0
      · have hbp : b.val % 2 = 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try (have hm := (eX.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eX.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eX.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
      · have hbp : b.val % 2 ≠ 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try (have hm := (eY.symm ⟨b.val / 2, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eY.symm ⟨a.val / 2, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eY.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
    · dsimp only [z]; rw [dif_pos (by simp)]
    · dsimp only [z]; rw [dif_neg (by simp [Fin.last]; omega), dif_pos (by simp [Fin.last])]
    · intro k
      by_cases hp : k.val % 2 = 0
      · exact hcomp _ ((hz_mem k.castSucc).1 (by simpa using hp)) _ ((hz_mem k.succ).2 (by simp [Fin.succ]; omega))
      · exact (hcomp _ ((hz_mem k.succ).1 (by simp [Fin.succ]; omega)) _ ((hz_mem k.castSucc).2 (by simp; omega))).symm
  · -- Case YY
    let Yr := (B.Y.erase u).erase v
    have hYr : Yr.card = B.Y.card - 2 := by
      have hv_in : v ∈ B.Y.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvY⟩
      dsimp only [Yr]; rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem huY]; omega
    have eX := B.X.equivFin
    have eY := Yr.equivFin
    let z : Fin (l + 1) → V := fun k =>
      if h0 : k.val = 0 then u
      else if hl : k.val = l then v
      else if hp : k.val % 2 = 0 then (eY.symm ⟨k.val / 2 - 1, by have := k.isLt; omega⟩).1
      else (eX.symm ⟨k.val / 2, by have := k.isLt; omega⟩).1
    have hz_mem : ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.Y) ∧ (k.val % 2 = 1 → z k ∈ B.X) := by
      intro k; dsimp only [z]
      split_ifs with h0 hl hp
      · exact ⟨fun _ => huY, fun h => by omega⟩
      · exact ⟨fun _ => hvY, fun h => by omega⟩
      · exact ⟨fun _ => Finset.erase_subset _ _ (Finset.erase_subset _ _ (eY.symm _).2), fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => (eX.symm _).2⟩
    apply hasPath_of_fin_adj_ends z
    · intro a b hab; have ha := a.isLt; have hb := b.isLt
      have hsame_par : a.val % 2 = b.val % 2 := by
        by_contra hne
        by_cases hap : a.val % 2 = 0
        · exact Finset.disjoint_right.mp B.hdisj ((hz_mem a).1 hap) (hab ▸ (hz_mem b).2 (by omega))
        · exact Finset.disjoint_right.mp B.hdisj ((hz_mem b).1 (by omega)) (hab.symm ▸ (hz_mem a).2 (by omega))
      dsimp only [z] at hab
      by_cases hap : a.val % 2 = 0
      · have hbp : b.val % 2 = 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try exact absurd hab huv
        all_goals try exact absurd hab.symm huv
        all_goals try (have hm := (eY.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eY.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eY.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eY.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eY.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
      · have hbp : b.val % 2 ≠ 0 := by omega
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg hap,
          dif_neg (by omega), dif_neg (by omega), dif_neg hbp] at hab
        have h1 := Fin.mk.inj (eX.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega)
    · dsimp only [z]; rw [dif_pos (by simp)]
    · dsimp only [z]; rw [dif_neg (by simp [Fin.last]; omega), dif_pos (by simp [Fin.last])]
    · intro k
      by_cases hp : k.val % 2 = 0
      · exact (hcomp _ ((hz_mem k.succ).2 (by simp [Fin.succ]; omega)) _ ((hz_mem k.castSucc).1 (by simpa using hp))).symm
      · exact hcomp _ ((hz_mem k.castSucc).2 (by simp; omega)) _ ((hz_mem k.succ).1 (by simp [Fin.succ]; omega))

/- ### Section 3: Step 1 (Base Lengths 2, 3, 4) & Step 2 (Inductive Lengthening `l -> l + 2`) -/

/-- Base lengths `l ∈ {2, 4}` for same-side pairs (`XX` or `YY`) when `a, b >= 4`. -/
theorem asym_dfly_base_same {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y)
    (ha4 : 4 ≤ B.X.card) (hb4 : 4 ≤ B.Y.card)
    {u v : V} (hu : u ∈ B.X) (hv : v ∈ B.X) (huv : u ≠ v) :
    HasPath G u v 2 ∧ HasPath G u v 4 := by
  have hcnX : ∀ x1 ∈ B.X, ∀ x2 ∈ B.X, 2 ≤ (G.neighborFinset x1 ∩ G.neighborFinset x2).card := by
    intro x1 hx1 x2 hx2
    apply card_inter_ge_two (B.neighborFinset_subset_Y hx1) (B.neighborFinset_subset_Y hx2)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := hdegX x1 hx1; have h2 := hdegX x2 hx2; omega
  have hcnY : ∀ y1 ∈ B.Y, ∀ y2 ∈ B.Y, 2 ≤ (G.neighborFinset y1 ∩ G.neighborFinset y2).card := by
    intro y1 hy1 y2 hy2
    apply card_inter_ge_two (B.neighborFinset_subset_X hy1) (B.neighborFinset_subset_X hy2)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := hdegY y1 hy1; have h2 := hdegY y2 hy2; omega
  have hXY_ne : ∀ x ∈ B.X, ∀ y ∈ B.Y, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp B.hdisj hx (h ▸ hy)
  constructor
  · -- l = 2
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u ∩ G.neighborFinset v).card by have := hcnX u hu v hv; omega)
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy
    have hyY : y ∈ B.Y := B.mem_Y_of_adj hu hy.1
    let q : Fin 3 → V := ![u, y, v]
    apply hasPath_of_fin_adj_ends q
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp [q] at hab ⊢
      · exact absurd hab (hXY_ne u hu y hyY)
      · exact absurd hab huv
      · exact absurd hab.symm (hXY_ne u hu y hyY)
      · exact absurd hab.symm (hXY_ne v hv y hyY)
      · exact absurd hab.symm huv
      · exact absurd hab (hXY_ne v hv y hyY)
    · rfl
    · rfl
    · intro i; fin_cases i
      · exact hy.1
      · exact hy.2.symm
  · -- l = 4
    have build4 : ∀ {y1 x1 y2 : V}, y1 ∈ B.Y → x1 ∈ B.X → y2 ∈ B.Y →
        y1 ≠ y2 → x1 ≠ u → x1 ≠ v →
        G.Adj u y1 → G.Adj y1 x1 → G.Adj x1 y2 → G.Adj y2 v → HasPath G u v 4 := by
      intro y1 x1 y2 hy1 hx1 hy2 hy12 hx1u hx1v h1 h2 h3 h4
      let q : Fin 5 → V := ![u, y1, x1, y2, v]
      apply hasPath_of_fin_adj_ends q
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [q] at hab ⊢
        all_goals try exact absurd hab (hXY_ne _ hu _ hy1)
        all_goals try exact absurd hab.symm (hXY_ne _ hu _ hy1)
        all_goals try exact absurd hab (hXY_ne _ hu _ hy2)
        all_goals try exact absurd hab.symm (hXY_ne _ hu _ hy2)
        all_goals try exact absurd hab (hXY_ne _ hv _ hy1)
        all_goals try exact absurd hab.symm (hXY_ne _ hv _ hy1)
        all_goals try exact absurd hab (hXY_ne _ hv _ hy2)
        all_goals try exact absurd hab.symm (hXY_ne _ hv _ hy2)
        all_goals try exact absurd hab (hXY_ne _ hx1 _ hy1)
        all_goals try exact absurd hab.symm (hXY_ne _ hx1 _ hy1)
        all_goals try exact absurd hab (hXY_ne _ hx1 _ hy2)
        all_goals try exact absurd hab.symm (hXY_ne _ hx1 _ hy2)
        all_goals try exact absurd hab huv
        all_goals try exact absurd hab.symm huv
        all_goals try exact absurd hab hx1u.symm
        all_goals try exact absurd hab hx1u
        all_goals try exact absurd hab hx1v
        all_goals try exact absurd hab hx1v.symm
        all_goals try exact absurd hab hy12
        all_goals exact absurd hab.symm hy12
      · rfl
      · rfl
      · intro i; fin_cases i
        · exact h1
        · exact h2
        · exact h3
        · exact h4
    by_cases hNeq : G.neighborFinset u = G.neighborFinset v
    · -- Subcase B: N(u) = N(v)
      have hdu : 3 ≤ (G.neighborFinset u).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX u hu; omega
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
      have huy1 : G.Adj u y1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1
      have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hu huy1
      have hdy1 : 3 ≤ (G.neighborFinset y1).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegY y1 hy1Y; omega
      have hcard_x1 : 1 ≤ ((G.neighborFinset y1).erase u |>.erase v).card := by
        have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset y1) (a := u)
        have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset y1).erase u) (a := v)
        omega
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < (((G.neighborFinset y1).erase u).erase v).card by omega)
      rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx1
      have hx1X : x1 ∈ B.X := B.mem_X_of_adj hy1Y hx1.2.2
      have hcn := hcnX x1 hx1X v hv
      have hcard_y2 : 1 ≤ ((G.neighborFinset x1 ∩ G.neighborFinset v).erase y1).card := by
        have := Finset.pred_card_le_card_erase (s := G.neighborFinset x1 ∩ G.neighborFinset v) (a := y1)
        omega
      obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset x1 ∩ G.neighborFinset v).erase y1).card by omega)
      rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy2
      exact build4 hy1Y hx1X (B.mem_Y_of_adj hv hy2.2.2) hy2.1.symm hx1.2.1 hx1.1
        huy1 hx1.2.2 hy2.2.1 hy2.2.2.symm
    · -- Subcase A: N(u) != N(v) -> wlog pick y1 in N(u) \ N(v) or N(v) \ N(u)
      have hdiff : (∃ y1 ∈ G.neighborFinset u, y1 ∉ G.neighborFinset v) ∨
          (∃ y1 ∈ G.neighborFinset v, y1 ∉ G.neighborFinset u) := by
        by_contra hnone; push Not at hnone
        exact hNeq (Finset.Subset.antisymm hnone.1 hnone.2)
      rcases hdiff with ⟨y1, hy1u, hy1nv⟩ | ⟨y1, hy1v, hy1nu⟩
      · have huy1 : G.Adj u y1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1u
        have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hu huy1
        have hdv : 3 ≤ (G.neighborFinset v).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX v hv; omega
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset v).erase y1).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := y1); omega)
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy2
        have hy2Y : y2 ∈ B.Y := B.mem_Y_of_adj hv hy2.2
        have hcn := hcnY y1 hy1Y y2 hy2Y
        have hv_notin : v ∉ G.neighborFinset y1 ∩ G.neighborFinset y2 := by
          intro h; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at h
          exact hy1nv ((SimpleGraph.mem_neighborFinset _ _ _).mpr h.1.symm)
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset y1 ∩ G.neighborFinset y2).erase u).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset y1 ∩ G.neighborFinset y2) (a := u); omega)
        rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx1
        have hx1v : x1 ≠ v := fun h => hv_notin (h ▸ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.2⟩)
        exact build4 hy1Y (B.mem_X_of_adj hy1Y hx1.2.1) hy2Y hy2.1.symm hx1.1 hx1v
          huy1 hx1.2.1 hx1.2.2.symm hy2.2.symm
      · have hvy1 : G.Adj v y1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1v
        have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hv hvy1
        have hdu : 3 ≤ (G.neighborFinset u).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX u hu; omega
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset u).erase y1).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset u) (a := y1); omega)
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy2
        have hy2Y : y2 ∈ B.Y := B.mem_Y_of_adj hu hy2.2
        have hcn := hcnY y2 hy2Y y1 hy1Y
        have hu_notin : u ∉ G.neighborFinset y2 ∩ G.neighborFinset y1 := by
          intro h; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at h
          exact hy1nu ((SimpleGraph.mem_neighborFinset _ _ _).mpr h.2.symm)
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset y2 ∩ G.neighborFinset y1).erase v).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset y2 ∩ G.neighborFinset y1) (a := v); omega)
        rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx1
        have hx1u : x1 ≠ u := fun h => hu_notin (h ▸ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.2⟩)
        exact build4 hy2Y (B.mem_X_of_adj hy2Y hx1.2.1) hy1Y hy2.1 hx1u hx1.1
          hy2.2 hx1.2.1 hx1.2.2.symm hvy1.symm

/-- Base length `l = 3` for cross-side pairs (`XY`) when `a, b >= 4`. -/
theorem asym_dfly_base_cross {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y)
    (_ha4 : 4 ≤ B.X.card) (hb4 : 4 ≤ B.Y.card)
    {u v : V} (hu : u ∈ B.X) (hv : v ∈ B.Y) :
    HasPath G u v 3 := by
  have hdu : 3 ≤ (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX u hu; omega
  obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset u).erase v).card by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset u) (a := v); omega)
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy1
  have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hu hy1.2
  have hcnY : 2 ≤ (G.neighborFinset y1 ∩ G.neighborFinset v).card := by
    apply card_inter_ge_two (B.neighborFinset_subset_X hy1Y) (B.neighborFinset_subset_X hv)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := hdegY y1 hy1Y; have h2 := hdegY v hv; omega
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset y1 ∩ G.neighborFinset v).erase u).card by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset y1 ∩ G.neighborFinset v) (a := u); omega)
  rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx1
  have hx1X : x1 ∈ B.X := B.mem_X_of_adj hy1Y hx1.2.1
  have hXY_ne : ∀ x ∈ B.X, ∀ y ∈ B.Y, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp B.hdisj hx (h ▸ hy)
  let q : Fin 4 → V := ![u, y1, x1, v]
  apply hasPath_of_fin_adj_ends q
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp [q] at hab ⊢
    all_goals try exact absurd hab (hXY_ne _ hu _ hy1Y)
    all_goals try exact absurd hab.symm (hXY_ne _ hu _ hy1Y)
    all_goals try exact absurd hab (hXY_ne _ hu _ hv)
    all_goals try exact absurd hab.symm (hXY_ne _ hu _ hv)
    all_goals try exact absurd hab (hXY_ne _ hx1X _ hy1Y)
    all_goals try exact absurd hab.symm (hXY_ne _ hx1X _ hy1Y)
    all_goals try exact absurd hab (hXY_ne _ hx1X _ hv)
    all_goals try exact absurd hab.symm (hXY_ne _ hx1X _ hv)
    all_goals try exact absurd hab hx1.1.symm
    all_goals try exact absurd hab hx1.1
    all_goals try exact absurd hab hy1.1
    all_goals exact absurd hab.symm hy1.1
  · rfl
  · rfl
  · intro i; fin_cases i
    · exact hy1.2
    · exact hx1.2.1
    · exact hx1.2.2.symm

/-- Inductive lengthening step (`l -> l + 2`) of Asymmetric DFLY (`ASYM_DFLY_PROOF.md` Step 2). -/
theorem asym_dfly_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (hab : B.X.card ≤ B.Y.card)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y)
    {u v : V} {l : ℕ}
    (hcase :
      (u ∈ B.X ∧ v ∈ B.X ∧ 4 ≤ l ∧ l % 2 = 0 ∧ l + 4 ≤ 2 * B.X.card) ∨
      (u ∈ B.X ∧ v ∈ B.Y ∧ 3 ≤ l ∧ l % 2 = 1 ∧ l + 3 ≤ 2 * B.X.card) ∨
      (u ∈ B.Y ∧ v ∈ B.Y ∧ 4 ≤ l ∧ l % 2 = 0 ∧ l + 2 ≤ min (2 * B.X.card) (2 * B.Y.card - 2)))
    (hp : HasPath G u v l) :
    HasPath G u v (l + 2) := by
  classical
  set a := B.X.card
  set b := B.Y.card
  have hXY_ne : ∀ x ∈ B.X, ∀ y ∈ B.Y, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp B.hdisj hx (h ▸ hy)
  obtain ⟨z, hzinj, hz0, hzl, hzadj⟩ := exists_fin_of_hasPath hp
  -- Vertex sets on and off the path P
  let VP : Finset V := Finset.univ.image z
  let X1 : Finset V := B.X ∩ VP
  let Y1 : Finset V := B.Y ∩ VP
  let X0 : Finset V := B.X \ VP
  let Y0 : Finset V := B.Y \ VP
  have hX_split : X1.card + X0.card = a := by
    have h1 := Finset.card_sdiff_add_card_inter B.X VP
    dsimp only [X1, X0, a]; omega
  have hY_split : Y1.card + Y0.card = b := by
    have h1 := Finset.card_sdiff_add_card_inter B.Y VP
    dsimp only [Y1, Y0, b]; omega
  have hnot_on : ∀ w, w ∉ VP → ∀ k : Fin (l + 1), w ≠ z k := fun w hw k h =>
    hw (h ▸ Finset.mem_image_of_mem z (Finset.mem_univ k))
  have hpar := bip_path_parity B z hzadj
  -- Compute exact sizes of X1, Y1 and check: a1 <= a - 1, a0 >= 1, b0 >= 1, l >= 3,
  -- plus existence of 2-paths on X1 and Y1!
  have hVP_card : VP.card = l + 1 := by
    rw [Finset.card_image_of_injective _ hzinj, Finset.card_univ, Fintype.card_fin]
  have hXY_VP : X1.card + Y1.card = l + 1 := by
    have hu : X1 ∪ Y1 = VP := by
      ext w; simp only [X1, Y1, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hw
        have hcov : w ∈ B.X ∪ B.Y := by rw [B.hcover]; exact Finset.mem_univ w
        rcases Finset.mem_union.mp hcov with hX | hY
        · exact Or.inl ⟨hX, hw⟩
        · exact Or.inr ⟨hY, hw⟩
    have hdisj1 : Disjoint X1 Y1 :=
      B.hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hdisj1, hu, hVP_card]
  have hX1_eq : ∀ (h0X : z 0 ∈ B.X), X1.card = l / 2 + 1 := by
    intro h0X
    have hbij : X1.card = ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card := by
      refine (Finset.card_bij (fun k _ => z k) ?_ ?_ ?_).symm
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_inter.mpr ⟨(hpar.1 h0X k).1 hk.2, Finset.mem_image_of_mem z (Finset.mem_univ k)⟩
      · intro k1 _ k2 _ h; exact hzinj h
      · intro w hw
        rw [Finset.mem_inter, Finset.mem_image] at hw
        obtain ⟨hwX, k, _, rfl⟩ := hw
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, rfl⟩
        by_contra hodd
        have hY := (hpar.1 h0X k).2 (by omega)
        exact Finset.disjoint_left.mp B.hdisj hwX hY
    rw [hbij]
    have hcard_ev : ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card = l / 2 + 1 := by
      have hbij2 : ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card =
          (Finset.range (l / 2 + 1)).card := by
        refine Finset.card_bij (fun k _ => k.val / 2) ?_ ?_ ?_
        · intro k hk; have := k.isLt; rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 heq
          rw [Finset.mem_filter] at hk1 hk2
          exact Fin.ext (by omega)
        · intro m hm; rw [Finset.mem_range] at hm
          refine ⟨⟨2 * m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      rw [hbij2, Finset.card_range]
    exact hcard_ev
  have hY1_eq : ∀ (h0Y : z 0 ∈ B.Y), Y1.card = l / 2 + 1 := by
    intro h0Y
    have hbij : Y1.card = ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card := by
      refine (Finset.card_bij (fun k _ => z k) ?_ ?_ ?_).symm
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_inter.mpr ⟨(hpar.2 h0Y k).1 hk.2, Finset.mem_image_of_mem z (Finset.mem_univ k)⟩
      · intro k1 _ k2 _ h; exact hzinj h
      · intro w hw
        rw [Finset.mem_inter, Finset.mem_image] at hw
        obtain ⟨hwY, k, _, rfl⟩ := hw
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, rfl⟩
        by_contra hodd
        have hX := (hpar.2 h0Y k).2 (by omega)
        exact Finset.disjoint_right.mp B.hdisj hwY hX
    rw [hbij]
    have hbij2 : ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card =
        (Finset.range (l / 2 + 1)).card := by
      refine Finset.card_bij (fun k _ => k.val / 2) ?_ ?_ ?_
      · intro k hk; have := k.isLt; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq
        rw [Finset.mem_filter] at hk1 hk2; exact Fin.ext (by omega)
      · intro m hm; rw [Finset.mem_range] at hm
        refine ⟨⟨2 * m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    rw [hbij2, Finset.card_range]
  have hbounds : 3 ≤ l ∧ X1.card ≤ a - 1 ∧ 1 ≤ X0.card ∧ 1 ≤ Y0.card := by
    rcases hcase with ⟨huX, _, hl4, hpar_l, hlmax⟩ | ⟨huX, _, hl3, hpar_l, hlmax⟩ | ⟨huY, _, hl4, hpar_l, hlmax⟩
    · have := hX1_eq (hz0.symm ▸ huX); omega
    · have := hX1_eq (hz0.symm ▸ huX); omega
    · have := hY1_eq (hz0.symm ▸ huY); omega
  obtain ⟨hl3, ha1_le, ha0_pos, hb0_pos⟩ := hbounds
  -- Both a 2-path in X1 and a 2-path in Y1 exist along P (using indices 0,1,2 and 1,2,3)!
  have h2pathX : ∃ (i : ℕ) (hi : i + 2 ≤ l), z ⟨i, by omega⟩ ∈ B.X ∧ z ⟨i + 2, by omega⟩ ∈ B.X := by
    rcases hcase with ⟨huX, _, hl4, _, _⟩ | ⟨huX, _, hl3', _, _⟩ | ⟨huY, _, hl4, _, _⟩
    · exact ⟨0, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨0, by omega⟩).1 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨2, by omega⟩).1 (by dsimp)⟩
    · exact ⟨0, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨0, by omega⟩).1 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨2, by omega⟩).1 (by dsimp)⟩
    · exact ⟨1, by omega, (hpar.2 (hz0.symm ▸ huY) ⟨1, by omega⟩).2 rfl,
        (hpar.2 (hz0.symm ▸ huY) ⟨3, by omega⟩).2 (by dsimp)⟩
  have h2pathY : ∃ (j : ℕ) (hj : j + 2 ≤ l), z ⟨j, by omega⟩ ∈ B.Y ∧ z ⟨j + 2, by omega⟩ ∈ B.Y := by
    rcases hcase with ⟨huX, _, hl4, _, _⟩ | ⟨huX, _, hl3', _, _⟩ | ⟨huY, _, hl4, _, _⟩
    · exact ⟨1, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨1, by omega⟩).2 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨3, by omega⟩).2 (by dsimp)⟩
    · exact ⟨1, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨1, by omega⟩).2 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨3, by omega⟩).2 (by dsimp)⟩
    · exact ⟨0, by omega, (hpar.2 (hz0.symm ▸ huY) ⟨0, by omega⟩).1 rfl,
        (hpar.2 (hz0.symm ▸ huY) ⟨2, by omega⟩).1 (by dsimp)⟩
  -- Assume for contradiction no (u, v)-path of length l + 2 exists!
  by_contra hno
  have hno_z : ¬ HasPath G (z 0) (z (Fin.last l)) (l + 2) := by rwa [hz0, hzl]
  -- Split into Case 1 (E(X0, Y0) = ∅) vs Case 2 (∃ x0 ∈ X0, y0 ∈ Y0, x0 ~ y0)!
  by_cases hcross : ∃ x0 ∈ X0, ∃ y0 ∈ Y0, G.Adj x0 y0
  · -- Case 2: E(X0, Y0) != ∅
    obtain ⟨x0, hx0, y0, hy0, hx0y0⟩ := hcross
    have hx0X : x0 ∈ B.X := (Finset.mem_sdiff.mp hx0).1
    have hx0nP : x0 ∉ VP := (Finset.mem_sdiff.mp hx0).2
    have hy0Y : y0 ∈ B.Y := (Finset.mem_sdiff.mp hy0).1
    have hy0nP : y0 ∉ VP := (Finset.mem_sdiff.mp hy0).2
    let S := G.neighborFinset x0 ∩ Y1
    let T := G.neighborFinset y0 ∩ X1
    have hx0_split : (G.neighborFinset x0 ∩ Y0).card + S.card = G.degree x0 := by
      have hu : (G.neighborFinset x0 ∩ Y0) ∪ S = G.neighborFinset x0 := by
        ext w; simp only [S, Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hw
          have hwY : w ∈ B.Y := B.neighborFinset_subset_Y hx0X hw
          by_cases hP : w ∈ VP
          · exact Or.inr ⟨hw, hwY, hP⟩
          · exact Or.inl ⟨hw, hwY, hP⟩
      have hd : Disjoint (G.neighborFinset x0 ∩ Y0) S := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
      rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
    have hy0_split : (G.neighborFinset y0 ∩ X0).card + T.card = G.degree y0 := by
      have hu : (G.neighborFinset y0 ∩ X0) ∪ T = G.neighborFinset y0 := by
        ext w; simp only [T, X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hw
          have hwX : w ∈ B.X := B.neighborFinset_subset_X hy0Y hw
          by_cases hP : w ∈ VP
          · exact Or.inr ⟨hw, hwX, hP⟩
          · exact Or.inl ⟨hw, hwX, hP⟩
      have hd : Disjoint (G.neighborFinset y0 ∩ X0) T := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
      rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hs0 : S.card = 0
    · -- Subcase 2a: s = 0
      obtain ⟨i, hi, hziX, hzi2X⟩ := h2pathX
      have hcn_Y0 : ∀ x ∈ B.X, 2 ≤ ((G.neighborFinset x ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)).card := by
        intro x hxX
        have hx_split : (G.neighborFinset x ∩ Y0).card + (G.neighborFinset x ∩ Y1).card = G.degree x := by
          have hu : (G.neighborFinset x ∩ Y0) ∪ (G.neighborFinset x ∩ Y1) = G.neighborFinset x := by
            ext w; simp only [Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hw
              have hwY := B.neighborFinset_subset_Y hxX hw
              by_cases hP : w ∈ VP
              · exact Or.inr ⟨hw, hwY, hP⟩
              · exact Or.inl ⟨hw, hwY, hP⟩
          have hd : Disjoint (G.neighborFinset x ∩ Y0) (G.neighborFinset x ∩ Y1) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
          rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
        have hY1_le : (G.neighborFinset x ∩ Y1).card ≤ Y1.card := Finset.card_le_card Finset.inter_subset_right
        apply card_inter_ge_two Finset.inter_subset_right Finset.inter_subset_right
        have hdx := hdegX x hxX; have hdx0 := hdegX x0 hx0X; omega
      obtain ⟨y', hy'⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset (z ⟨i, by omega⟩) ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)).card by have := hcn_Y0 _ hziX; omega)
      obtain ⟨y'', hy''⟩ := Finset.card_pos.mp (show 0 < (((G.neighborFinset (z ⟨i + 2, by omega⟩) ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)).erase y').card by
        have h1 := hcn_Y0 _ hzi2X
        have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset (z ⟨i + 2, by omega⟩) ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)) (a := y')
        omega)
      rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy'
      rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy''
      have hy'Y : y' ∈ B.Y := (Finset.mem_sdiff.mp hy'.1.2).1
      have hy''Y : y'' ∈ B.Y := (Finset.mem_sdiff.mp hy''.2.1.2).1
      exact hno_z (hasPath_replace_2_by_4 z hzinj hzadj hi
        (hXY_ne x0 hx0X y' hy'Y).symm hy''.1.symm (hXY_ne x0 hx0X y'' hy''Y)
        (hnot_on y' (Finset.mem_sdiff.mp hy'.1.2).2) (hnot_on x0 hx0nP)
        (hnot_on y'' (Finset.mem_sdiff.mp hy''.2.1.2).2)
        hy'.1.1 hy'.2.1.symm hy''.2.2.1 hy''.2.1.1.symm)
    · by_cases ht0 : T.card = 0
      · -- Subcase 2b: t = 0
        obtain ⟨j, hj, hzjY, hzj2Y⟩ := h2pathY
        have hcn_X0 : ∀ y ∈ B.Y, 2 ≤ ((G.neighborFinset y ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)).card := by
          intro y hyY
          have hy_split : (G.neighborFinset y ∩ X0).card + (G.neighborFinset y ∩ X1).card = G.degree y := by
            have hu : (G.neighborFinset y ∩ X0) ∪ (G.neighborFinset y ∩ X1) = G.neighborFinset y := by
              ext w; simp only [X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hw
                have hwX := B.neighborFinset_subset_X hyY hw
                by_cases hP : w ∈ VP
                · exact Or.inr ⟨hw, hwX, hP⟩
                · exact Or.inl ⟨hw, hwX, hP⟩
            have hd : Disjoint (G.neighborFinset y ∩ X0) (G.neighborFinset y ∩ X1) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
            rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
          have hX1_le : (G.neighborFinset y ∩ X1).card ≤ X1.card := Finset.card_le_card Finset.inter_subset_right
          apply card_inter_ge_two Finset.inter_subset_right Finset.inter_subset_right
          have hdy := hdegY y hyY; have hdy0 := hdegY y0 hy0Y; omega
        obtain ⟨x', hx'⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset (z ⟨j, by omega⟩) ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)).card by have := hcn_X0 _ hzjY; omega)
        obtain ⟨x'', hx''⟩ := Finset.card_pos.mp (show 0 < (((G.neighborFinset (z ⟨j + 2, by omega⟩) ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)).erase x').card by
          have h1 := hcn_X0 _ hzj2Y
          have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset (z ⟨j + 2, by omega⟩) ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)) (a := x')
          omega)
        rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx'
        rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx''
        have hx'X : x' ∈ B.X := (Finset.mem_sdiff.mp hx'.1.2).1
        have hx''X : x'' ∈ B.X := (Finset.mem_sdiff.mp hx''.2.1.2).1
        exact hno_z (hasPath_replace_2_by_4 z hzinj hzadj hj
          (hXY_ne x' hx'X y0 hy0Y) hx''.1.symm (hXY_ne x'' hx''X y0 hy0Y).symm
          (hnot_on x' (Finset.mem_sdiff.mp hx'.1.2).2) (hnot_on y0 hy0nP)
          (hnot_on x'' (Finset.mem_sdiff.mp hx''.2.1.2).2)
          hx'.1.1 hx'.2.1.symm hx''.2.2.1 hx''.2.1.1.symm)
      · -- Subcase 2c: s >= 1 and t >= 1
        have hs1 : 1 ≤ S.card := by omega
        have ht1 : 1 ≤ T.card := by omega
        -- (1) For any z_p ∈ S and path-neighbor z_k of z_p, N_{Y0}(z_k) ∩ N_{Y0}(x0) = ∅!
        have hdisj_x : ∀ (p : Fin (l + 1)), z p ∈ S → ∀ (k : Fin (l + 1)),
            (p.val = k.val + 1 ∨ k.val = p.val + 1) →
            Disjoint (G.neighborFinset (z k) ∩ Y0) (G.neighborFinset x0 ∩ Y0) := by
          intro p hp k hpk
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy1 hy2
          have hyY : y ∈ B.Y := (Finset.mem_sdiff.mp hy1.2).1
          have hynP : y ∉ VP := (Finset.mem_sdiff.mp hy1.2).2
          have hx0zp : G.Adj x0 (z p) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hp).1
          have hpk_lt := p.isLt; have hk_lt := k.isLt
          rcases hpk with h1 | h1
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := k.val) (by omega)
              (hXY_ne x0 hx0X y hyY).symm (hnot_on y hynP) (hnot_on x0 hx0nP)
              (by convert hy1.1 using 2) hy2.1.symm
              (by convert hx0zp using 2; exact Fin.ext (by dsimp; omega)))
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := p.val) (by omega)
              (hXY_ne x0 hx0X y hyY) (hnot_on x0 hx0nP) (hnot_on y hynP)
              (by convert hx0zp.symm using 2) hy2.1
              (by convert hy1.1.symm using 2; exact Fin.ext (by dsimp; omega)))
        have hdisj_y : ∀ (q : Fin (l + 1)), z q ∈ T → ∀ (k : Fin (l + 1)),
            (q.val = k.val + 1 ∨ k.val = q.val + 1) →
            Disjoint (G.neighborFinset (z k) ∩ X0) (G.neighborFinset y0 ∩ X0) := by
          intro q hq k hqk
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx1 hx2
          have hxX : x ∈ B.X := (Finset.mem_sdiff.mp hx1.2).1
          have hxnP : x ∉ VP := (Finset.mem_sdiff.mp hx1.2).2
          have hy0zq : G.Adj y0 (z q) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hq).1
          have hq_lt := q.isLt; have hk_lt := k.isLt
          rcases hqk with h1 | h1
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := k.val) (by omega)
              (hXY_ne x hxX y0 hy0Y) (hnot_on x hxnP) (hnot_on y0 hy0nP)
              (by convert hx1.1 using 2) hx2.1.symm
              (by convert hy0zq using 2; exact Fin.ext (by dsimp; omega)))
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := q.val) (by omega)
              (hXY_ne x hxX y0 hy0Y).symm (hnot_on y0 hy0nP) (hnot_on x hxnP)
              (by convert hy0zq.symm using 2) hx2.1
              (by convert hx1.1.symm using 2; exact Fin.ext (by dsimp; omega)))
        -- Deduce s >= 2 and t >= 2!
        have hs2 : 2 ≤ S.card := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).2
          rw [Finset.mem_image] at hwP
          obtain ⟨p, _, rfl⟩ := hwP
          have hp_lt := p.isLt
          have hex_k : ∃ k : Fin (l + 1), (p.val = k.val + 1 ∨ k.val = p.val + 1) ∧ G.Adj (z k) (z p) := by
            by_cases hp0 : p.val = 0
            · refine ⟨⟨1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
              have heq : p = (⟨0, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [hp0])
              rw [heq]; exact (hzadj ⟨0, by omega⟩).symm
            · refine ⟨⟨p.val - 1, by omega⟩, Or.inl (by dsimp; omega), ?_⟩
              convert hzadj ⟨p.val - 1, by omega⟩ using 2
              · rfl
              · exact Fin.ext (by simp [Fin.succ]; omega)
          obtain ⟨k, hpk, hadj_kp⟩ := hex_k
          have hzkX : z k ∈ B.X := B.mem_X_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).1 hadj_kp.symm
          have hd := hdisj_x p hw k hpk
          have hu_le : (G.neighborFinset (z k) ∩ Y0).card + (G.neighborFinset x0 ∩ Y0).card ≤ Y0.card := by
            rw [← Finset.card_union_of_disjoint hd]
            exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          have hzk_split : (G.neighborFinset (z k) ∩ Y0).card + (G.neighborFinset (z k) ∩ Y1).card = G.degree (z k) := by
            have hu : (G.neighborFinset (z k) ∩ Y0) ∪ (G.neighborFinset (z k) ∩ Y1) = G.neighborFinset (z k) := by
              ext y; simp only [Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hy
                have hyY := B.neighborFinset_subset_Y hzkX hy
                by_cases hP : y ∈ VP
                · exact Or.inr ⟨hy, hyY, hP⟩
                · exact Or.inl ⟨hy, hyY, hP⟩
            have hd2 : Disjoint (G.neighborFinset (z k) ∩ Y0) (G.neighborFinset (z k) ∩ Y1) := by
              rw [Finset.disjoint_left]; intro y h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
            rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
          have hY1_le : (G.neighborFinset (z k) ∩ Y1).card ≤ Y1.card := Finset.card_le_card Finset.inter_subset_right
          have hdxk := hdegX (z k) hzkX; have hdx0 := hdegX x0 hx0X; omega
        have ht2 : 2 ≤ T.card := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).2
          rw [Finset.mem_image] at hwP
          obtain ⟨q, _, rfl⟩ := hwP
          have hq_lt := q.isLt
          have hex_k : ∃ k : Fin (l + 1), (q.val = k.val + 1 ∨ k.val = q.val + 1) ∧ G.Adj (z k) (z q) := by
            by_cases hq0 : q.val = 0
            · refine ⟨⟨1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
              have heq : q = (⟨0, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [hq0])
              rw [heq]; exact (hzadj ⟨0, by omega⟩).symm
            · refine ⟨⟨q.val - 1, by omega⟩, Or.inl (by dsimp; omega), ?_⟩
              convert hzadj ⟨q.val - 1, by omega⟩ using 2
              · rfl
              · exact Fin.ext (by simp [Fin.succ]; omega)
          obtain ⟨k, hqk, hadj_kq⟩ := hex_k
          have hzkY : z k ∈ B.Y := B.mem_Y_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).1 hadj_kq.symm
          have hd := hdisj_y q hw k hqk
          have hu_le : (G.neighborFinset (z k) ∩ X0).card + (G.neighborFinset y0 ∩ X0).card ≤ X0.card := by
            rw [← Finset.card_union_of_disjoint hd]
            exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          have hzk_split : (G.neighborFinset (z k) ∩ X0).card + (G.neighborFinset (z k) ∩ X1).card = G.degree (z k) := by
            have hu : (G.neighborFinset (z k) ∩ X0) ∪ (G.neighborFinset (z k) ∩ X1) = G.neighborFinset (z k) := by
              ext x; simp only [X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hx
                have hxX := B.neighborFinset_subset_X hzkY hx
                by_cases hP : x ∈ VP
                · exact Or.inr ⟨hx, hxX, hP⟩
                · exact Or.inl ⟨hx, hxX, hP⟩
            have hd2 : Disjoint (G.neighborFinset (z k) ∩ X0) (G.neighborFinset (z k) ∩ X1) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
            rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
          have hX1_le : (G.neighborFinset (z k) ∩ X1).card ≤ X1.card := Finset.card_le_card Finset.inter_subset_right
          have hdyk := hdegY (z k) hzkY; have hdy0 := hdegY y0 hy0Y; omega
        -- (2) Left-shifts S^- and T^- have no edges between them!
        let Sidx : Finset (Fin (l + 1)) := Finset.univ.filter (fun p => 0 < p.val ∧ z p ∈ S)
        let Tidx : Finset (Fin (l + 1)) := Finset.univ.filter (fun q => 0 < q.val ∧ z q ∈ T)
        let Sminus : Finset V := Sidx.image (fun p => z ⟨p.val - 1, by have := p.isLt; omega⟩)
        let Tminus : Finset V := Tidx.image (fun q => z ⟨q.val - 1, by have := q.isLt; omega⟩)
        have hSidx_card : S.card - 1 ≤ Sidx.card := by
          have hsub : S.erase (z 0) ⊆ Sidx.image z := by
            intro w hw
            rw [Finset.mem_erase] at hw
            have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw.2).2).2
            rw [Finset.mem_image] at hwP
            obtain ⟨p, _, rfl⟩ := hwP
            refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, hw.2⟩, rfl⟩
            by_contra h0; apply hw.1; congr 1; exact Fin.ext (by dsimp; omega)
          have hle : (S.erase (z 0)).card ≤ Sidx.card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have h1 := Finset.pred_card_le_card_erase (s := S) (a := z 0)
          omega
        have hTidx_card : T.card - 1 ≤ Tidx.card := by
          have hsub : T.erase (z 0) ⊆ Tidx.image z := by
            intro w hw
            rw [Finset.mem_erase] at hw
            have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw.2).2).2
            rw [Finset.mem_image] at hwP
            obtain ⟨q, _, rfl⟩ := hwP
            refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_, hw.2⟩, rfl⟩
            by_contra h0; apply hw.1; congr 1; exact Fin.ext (by dsimp; omega)
          have hle : (T.erase (z 0)).card ≤ Tidx.card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have h1 := Finset.pred_card_le_card_erase (s := T) (a := z 0)
          omega
        have hSm_card : Sminus.card = Sidx.card := by
          refine Finset.card_image_of_injOn (fun p1 hp1 p2 hp2 heq => ?_)
          rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
          have := Fin.mk.inj (hzinj heq); exact Fin.ext (by omega)
        have hTm_card : Tminus.card = Tidx.card := by
          refine Finset.card_image_of_injOn (fun q1 hq1 q2 hq2 heq => ?_)
          rw [Finset.mem_coe, Finset.mem_filter] at hq1 hq2
          have := Fin.mk.inj (hzinj heq); exact Fin.ext (by omega)
        have hSm_sub : Sminus ⊆ X1 := by
          intro x hx; rw [Finset.mem_image] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          rw [Finset.mem_filter] at hp
          have hp_lt := p.isLt
          have hadj_p : G.Adj (z ⟨p.val - 1, by omega⟩) (z p) := by
            convert hzadj ⟨p.val - 1, by omega⟩ using 2
            · rfl
            · exact Fin.ext (by simp [Fin.succ]; omega)
          exact Finset.mem_inter.mpr ⟨B.mem_X_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hp.2.2).2).1 hadj_p.symm,
            Finset.mem_image_of_mem z (Finset.mem_univ _)⟩
        have hTm_sub : Tminus ⊆ Y1 := by
          intro y hy; rw [Finset.mem_image] at hy
          obtain ⟨q, hq, rfl⟩ := hy
          rw [Finset.mem_filter] at hq
          have hq_lt := q.isLt
          have hadj_q : G.Adj (z ⟨q.val - 1, by omega⟩) (z q) := by
            convert hzadj ⟨q.val - 1, by omega⟩ using 2
            · rfl
            · exact Fin.ext (by simp [Fin.succ]; omega)
          exact Finset.mem_inter.mpr ⟨B.mem_Y_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hq.2.2).2).1 hadj_q.symm,
            Finset.mem_image_of_mem z (Finset.mem_univ _)⟩
        -- No edge between Sminus and Tminus!
        have hno_ST : ∀ p ∈ Sidx, ∀ q ∈ Tidx,
            ¬ G.Adj (z ⟨p.val - 1, by have := p.isLt; omega⟩) (z ⟨q.val - 1, by have := q.isLt; omega⟩) := by
          intro p hp q hq hadj_pq
          rw [Finset.mem_filter] at hp hq
          have hp_lt := p.isLt; have hq_lt := q.isLt
          have hzpY : z p ∈ B.Y := (Finset.mem_inter.mp (Finset.mem_inter.mp hp.2.2).2).1
          have hzqX : z q ∈ B.X := (Finset.mem_inter.mp (Finset.mem_inter.mp hq.2.2).2).1
          have hx0zp : G.Adj x0 (z p) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hp.2.2).1
          have hy0zq : G.Adj y0 (z q) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hq.2.2).1
          have hpq_ne : p.val ≠ q.val := fun h =>
            hXY_ne (z q) hzqX (z p) hzpY (congrArg z (Fin.ext h.symm))
          by_cases h1 : p.val + 1 = q.val
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := p.val) (by omega)
              (hXY_ne x0 hx0X y0 hy0Y) (hnot_on x0 hx0nP) (hnot_on y0 hy0nP)
              (by convert hx0zp.symm using 2) hx0y0
              (by convert hy0zq using 2; exact Fin.ext (by dsimp; omega)))
          · by_cases h2 : q.val + 1 = p.val
            · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := q.val) (by omega)
                (hXY_ne x0 hx0X y0 hy0Y).symm (hnot_on y0 hy0nP) (hnot_on x0 hx0nP)
                (by convert hy0zq.symm using 2) hx0y0.symm
                (by convert hx0zp using 2; exact Fin.ext (by dsimp; omega)))
            · by_cases hlt : p.val < q.val
              · exact hno_z (hasPath_surgery_sub2c z hzinj hzadj (p := p.val) (q := q.val)
                  hp.2.1 (by omega) (by omega) (hXY_ne x0 hx0X y0 hy0Y)
                  (hnot_on x0 hx0nP) (hnot_on y0 hy0nP) hadj_pq
                  (by convert hx0zp.symm using 2) hx0y0 (by convert hy0zq using 2))
              · exact hno_z (hasPath_surgery_sub2c z hzinj hzadj (p := q.val) (q := p.val)
                  hq.2.1 (by omega) (by omega) (hXY_ne x0 hx0X y0 hy0Y).symm
                  (hnot_on y0 hy0nP) (hnot_on x0 hx0nP) hadj_pq.symm
                  (by convert hy0zq.symm using 2) hx0y0.symm (by convert hx0zp using 2))
        -- (3) Two-sided degree contradiction: t <= s - 1 AND s <= t - 1!
        obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < Sidx.card)
        have hp0_f := Finset.mem_filter.mp hp0
        have hp0_lt := p0.isLt
        let xStar := z ⟨p0.val - 1, by omega⟩
        have hxStar_mem : xStar ∈ Sminus := Finset.mem_image_of_mem _ hp0
        have hxStarX : xStar ∈ B.X := (Finset.mem_inter.mp (hSm_sub hxStar_mem)).1
        have hxStar_disj_Y0 : Disjoint (G.neighborFinset xStar ∩ Y0) (G.neighborFinset x0 ∩ Y0) :=
          hdisj_x p0 hp0_f.2.2 ⟨p0.val - 1, by omega⟩ (Or.inl (by dsimp; omega))
        have hxStar_disj_Tm : Disjoint (G.neighborFinset xStar ∩ Y1) Tminus := by
          rw [Finset.disjoint_right]
          intro y hyTm hyN
          rw [Finset.mem_image] at hyTm; obtain ⟨q, hq, rfl⟩ := hyTm
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hyN
          exact hno_ST p0 hp0 q hq hyN.1
        have hxStar_Y1_le : (G.neighborFinset xStar ∩ Y1).card + Tminus.card ≤ Y1.card := by
          rw [← Finset.card_union_of_disjoint hxStar_disj_Tm]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hTm_sub)
        have hxStar_Y0_le : (G.neighborFinset xStar ∩ Y0).card + (G.neighborFinset x0 ∩ Y0).card ≤ Y0.card := by
          rw [← Finset.card_union_of_disjoint hxStar_disj_Y0]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        have hxStar_split : (G.neighborFinset xStar ∩ Y0).card + (G.neighborFinset xStar ∩ Y1).card = G.degree xStar := by
          have hu : (G.neighborFinset xStar ∩ Y0) ∪ (G.neighborFinset xStar ∩ Y1) = G.neighborFinset xStar := by
            ext y; simp only [Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hy; have hyY := B.neighborFinset_subset_Y hxStarX hy
              by_cases hP : y ∈ VP
              · exact Or.inr ⟨hy, hyY, hP⟩
              · exact Or.inl ⟨hy, hyY, hP⟩
          have hd2 : Disjoint (G.neighborFinset xStar ∩ Y0) (G.neighborFinset xStar ∩ Y1) := by
            rw [Finset.disjoint_left]; intro y h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
          rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
        have h_t_le : T.card + 1 ≤ S.card := by
          have h1 := hdegX xStar hxStarX; have h2 := hdegX x0 hx0X; omega
        -- Symmetrically pick q0 ∈ Tidx to get S.card + 1 <= T.card!
        obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (by omega : 0 < Tidx.card)
        have hq0_f := Finset.mem_filter.mp hq0
        have hq0_lt := q0.isLt
        let yStar := z ⟨q0.val - 1, by omega⟩
        have hyStar_mem : yStar ∈ Tminus := Finset.mem_image_of_mem _ hq0
        have hyStarY : yStar ∈ B.Y := (Finset.mem_inter.mp (hTm_sub hyStar_mem)).1
        have hyStar_disj_X0 : Disjoint (G.neighborFinset yStar ∩ X0) (G.neighborFinset y0 ∩ X0) :=
          hdisj_y q0 hq0_f.2.2 ⟨q0.val - 1, by omega⟩ (Or.inl (by dsimp; omega))
        have hyStar_disj_Sm : Disjoint (G.neighborFinset yStar ∩ X1) Sminus := by
          rw [Finset.disjoint_right]
          intro x hxSm hxN
          rw [Finset.mem_image] at hxSm; obtain ⟨p, hp, rfl⟩ := hxSm
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hxN
          exact hno_ST p hp q0 hq0 hxN.1.symm
        have hyStar_X1_le : (G.neighborFinset yStar ∩ X1).card + Sminus.card ≤ X1.card := by
          rw [← Finset.card_union_of_disjoint hyStar_disj_Sm]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hSm_sub)
        have hyStar_X0_le : (G.neighborFinset yStar ∩ X0).card + (G.neighborFinset y0 ∩ X0).card ≤ X0.card := by
          rw [← Finset.card_union_of_disjoint hyStar_disj_X0]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        have hyStar_split : (G.neighborFinset yStar ∩ X0).card + (G.neighborFinset yStar ∩ X1).card = G.degree yStar := by
          have hu : (G.neighborFinset yStar ∩ X0) ∪ (G.neighborFinset yStar ∩ X1) = G.neighborFinset yStar := by
            ext x; simp only [X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hx; have hxX := B.neighborFinset_subset_X hyStarY hx
              by_cases hP : x ∈ VP
              · exact Or.inr ⟨hx, hxX, hP⟩
              · exact Or.inl ⟨hx, hxX, hP⟩
          have hd2 : Disjoint (G.neighborFinset yStar ∩ X0) (G.neighborFinset yStar ∩ X1) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
          rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
        have h1 := hdegY yStar hyStarY; have h2 := hdegY y0 hy0Y; omega
  · -- Case 1: E(X0, Y0) = ∅
    push Not at hcross
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X0.card)
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < Y0.card)
    have hx0X : x0 ∈ B.X := (Finset.mem_sdiff.mp hx0).1
    have hx0nP : x0 ∉ VP := (Finset.mem_sdiff.mp hx0).2
    have hy0Y : y0 ∈ B.Y := (Finset.mem_sdiff.mp hy0).1
    have hy0nP : y0 ∉ VP := (Finset.mem_sdiff.mp hy0).2
    have hx0_sub : G.neighborFinset x0 ⊆ Y1 := by
      intro w hw
      have hwY := B.neighborFinset_subset_Y hx0X hw
      refine Finset.mem_inter.mpr ⟨hwY, ?_⟩
      by_contra hnotP
      exact hcross x0 hx0 w (Finset.mem_sdiff.mpr ⟨hwY, hnotP⟩) ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    have hy0_sub : G.neighborFinset y0 ⊆ X1 := by
      intro w hw
      have hwX := B.neighborFinset_subset_X hy0Y hw
      refine Finset.mem_inter.mpr ⟨hwX, ?_⟩
      by_contra hnotP
      exact hcross w (Finset.mem_sdiff.mpr ⟨hwX, hnotP⟩) y0 hy0 ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).symm
    let MXY : Finset (Fin l) := Finset.univ.filter (fun k => z k.castSucc ∈ B.X ∧ z k.succ ∈ B.Y)
    let Aset : Finset (Fin l) := MXY.filter (fun k => G.Adj y0 (z k.castSucc))
    let Bset : Finset (Fin l) := MXY.filter (fun k => G.Adj x0 (z k.succ))
    have hM_le : MXY.card ≤ X1.card := by
      refine Finset.card_le_card_of_injOn (fun k => z k.castSucc) ?_ ?_
      · intro k hk; rw [Finset.mem_coe, Finset.mem_filter] at hk
        exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hk.2.1, Finset.mem_image_of_mem z (Finset.mem_univ _)⟩)
      · intro k1 _ k2 _ heq; exact Fin.ext (Fin.mk.inj (hzinj heq))
    -- Lower bound |(N(y0).erase (z (last l)))| <= |Aset| and |(N(x0).erase (z 0))| <= |Bset|!
    have hA_er : ((G.neighborFinset y0).erase (z (Fin.last l))).card ≤ Aset.card := by
      refine Finset.card_le_card_of_injOn
        (fun w => if h : ∃ k : Fin l, z k.castSucc = w then h.choose else ⟨0, by omega⟩) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        have hwX1 := hy0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2)
        rw [Finset.mem_inter, Finset.mem_image] at hwX1
        obtain ⟨hwX, k0, _, rfl⟩ := hwX1
        have hk0_lt : k0.val < l := by
          have hlt := k0.isLt
          by_contra hge; apply hw.1; congr 1; exact Fin.ext (by simp [Fin.last]; omega)
        have hex : ∃ k : Fin l, z k.castSucc = z k0 := ⟨⟨k0.val, hk0_lt⟩, rfl⟩
        simp only [dif_pos hex, Finset.mem_coe, Aset, MXY, Finset.mem_filter, Finset.mem_univ, true_and]
        set k := hex.choose
        have hk_eq : z k.castSucc = z k0 := hex.choose_spec
        have hzkY : z k.succ ∈ B.Y := B.mem_Y_of_adj (hk_eq.symm ▸ hwX) (hzadj k)
        exact ⟨⟨hk_eq.symm ▸ hwX, hzkY⟩, hk_eq.symm ▸ hw.2⟩
      · intro w1 hw1 w2 hw2 heq
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw1 hw2
        have h1 := hy0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw1.2)
        have h2 := hy0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw2.2)
        rw [Finset.mem_inter, Finset.mem_image] at h1 h2
        obtain ⟨_, k1, _, hk1⟩ := h1; obtain ⟨_, k2, _, hk2⟩ := h2
        have hex1 : ∃ k : Fin l, z k.castSucc = w1 := by
          have hlt : k1.val < l := by have := k1.isLt; by_contra hge; apply hw1.1; rw [← hk1]; congr 1; exact Fin.ext (by simp [Fin.last]; omega)
          exact ⟨⟨k1.val, hlt⟩, hk1⟩
        have hex2 : ∃ k : Fin l, z k.castSucc = w2 := by
          have hlt : k2.val < l := by have := k2.isLt; by_contra hge; apply hw2.1; rw [← hk2]; congr 1; exact Fin.ext (by simp [Fin.last]; omega)
          exact ⟨⟨k2.val, hlt⟩, hk2⟩
        simp only [dif_pos hex1, dif_pos hex2] at heq
        rw [← hex1.choose_spec, ← hex2.choose_spec, heq]
    have hA_ge : G.degree y0 - 1 ≤ Aset.card := by
      have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset y0) (a := z (Fin.last l))
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
    have hB_er : ((G.neighborFinset x0).erase (z 0)).card ≤ Bset.card := by
      refine Finset.card_le_card_of_injOn
        (fun w => if h : ∃ k : Fin l, z k.succ = w then h.choose else ⟨0, by omega⟩) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        have hwY1 := hx0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2)
        rw [Finset.mem_inter, Finset.mem_image] at hwY1
        obtain ⟨hwY, k0, _, rfl⟩ := hwY1
        have hk0_pos : 0 < k0.val := by
          by_contra h0; apply hw.1; congr 1; exact Fin.ext (by dsimp; omega)
        have hk0_lt := k0.isLt
        have hex : ∃ k : Fin l, z k.succ = z k0 :=
          ⟨⟨k0.val - 1, by omega⟩, by congr 1; exact Fin.ext (by simp [Fin.succ]; omega)⟩
        simp only [dif_pos hex, Finset.mem_coe, Bset, MXY, Finset.mem_filter, Finset.mem_univ, true_and]
        set k := hex.choose
        have hk_eq : z k.succ = z k0 := hex.choose_spec
        have hzkX : z k.castSucc ∈ B.X := B.mem_X_of_adj (hk_eq.symm ▸ hwY) (hzadj k).symm
        exact ⟨⟨hzkX, hk_eq.symm ▸ hwY⟩, hk_eq.symm ▸ hw.2⟩
      · intro w1 hw1 w2 hw2 heq
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw1 hw2
        have h1 := hx0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw1.2)
        have h2 := hx0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw2.2)
        rw [Finset.mem_inter, Finset.mem_image] at h1 h2
        obtain ⟨_, k1, _, hk1⟩ := h1; obtain ⟨_, k2, _, hk2⟩ := h2
        have hex1 : ∃ k : Fin l, z k.succ = w1 := by
          have h0 : 0 < k1.val := by by_contra h; apply hw1.1; rw [← hk1]; congr 1; exact Fin.ext (by dsimp; omega)
          have := k1.isLt
          exact ⟨⟨k1.val - 1, by omega⟩, by rw [← hk1]; congr 1; exact Fin.ext (by simp [Fin.succ]; omega)⟩
        have hex2 : ∃ k : Fin l, z k.succ = w2 := by
          have h0 : 0 < k2.val := by by_contra h; apply hw2.1; rw [← hk2]; congr 1; exact Fin.ext (by dsimp; omega)
          have := k2.isLt
          exact ⟨⟨k2.val - 1, by omega⟩, by rw [← hk2]; congr 1; exact Fin.ext (by simp [Fin.succ]; omega)⟩
        simp only [dif_pos hex1, dif_pos hex2] at heq
        rw [← hex1.choose_spec, ← hex2.choose_spec, heq]
    have hB_ge : G.degree x0 - 1 ≤ Bset.card := by
      have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset x0) (a := z 0)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
    have hAB_sum : G.degree y0 + G.degree x0 - 1 ≤ Aset.card + Bset.card := by
      rcases hcase with ⟨huX, _, _, _, _⟩ | ⟨huX, _, _, _, _⟩ | ⟨_, hvY, _, _, _⟩
      · have hz0_not : z 0 ∉ G.neighborFinset x0 := fun h =>
          Finset.disjoint_left.mp B.hdisj (hz0.symm ▸ huX) (B.neighborFinset_subset_Y hx0X h)
        rw [Finset.erase_eq_of_notMem hz0_not, SimpleGraph.card_neighborFinset_eq_degree] at hB_er
        omega
      · have hz0_not : z 0 ∉ G.neighborFinset x0 := fun h =>
          Finset.disjoint_left.mp B.hdisj (hz0.symm ▸ huX) (B.neighborFinset_subset_Y hx0X h)
        rw [Finset.erase_eq_of_notMem hz0_not, SimpleGraph.card_neighborFinset_eq_degree] at hB_er
        omega
      · have hzl_not : z (Fin.last l) ∉ G.neighborFinset y0 := fun h =>
          Finset.disjoint_right.mp B.hdisj (hzl.symm ▸ hvY) (B.neighborFinset_subset_X hy0Y h)
        rw [Finset.erase_eq_of_notMem hzl_not, SimpleGraph.card_neighborFinset_eq_degree] at hA_er
        omega
    have hAB_inter : 2 ≤ (Aset ∩ Bset).card := by
      apply card_inter_ge_two (show Aset ⊆ MXY from Finset.filter_subset _ _) (show Bset ⊆ MXY from Finset.filter_subset _ _)
      have hdy0 := hdegY y0 hy0Y; have hdx0 := hdegX x0 hx0X; omega
    obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Aset ∩ Bset).card)
    have hord : ∃ i j : Fin l, i ∈ Aset ∩ Bset ∧ j ∈ Aset ∩ Bset ∧ i.val < j.val := by
      rcases lt_or_gt_of_ne (fun h => hk12 (Fin.ext h)) with h | h
      · exact ⟨k1, k2, hk1, hk2, h⟩
      · exact ⟨k2, k1, hk2, hk1, h⟩
    obtain ⟨i, j, hiAB, hjAB, hij_lt⟩ := hord
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hiAB hjAB
    have hi_lt := i.isLt; have hj_lt := j.isLt
    -- Since z i.castSucc ∈ X and z j.castSucc ∈ X, they cannot be adjacent on P, so i + 2 <= j!
    have hij2 : i.val + 2 ≤ j.val := by
      by_contra hlt
      have heq : j.val = i.val + 1 := by omega
      have hsame : z i.succ = z j.castSucc := by congr 1; exact Fin.ext (by simp [Fin.succ, heq])
      exact Finset.disjoint_left.mp B.hdisj hjAB.1.1.2.1 (hsame ▸ hiAB.1.1.2.2)
    exact hno_z (hasPath_surgery_case1 z hzinj hzadj (i := i.val) (j := j.val) hij2 hj_lt
      (hXY_ne x0 hx0X y0 hy0Y).symm (hnot_on y0 hy0nP) (hnot_on x0 hx0nP)
      hiAB.1.2.symm hjAB.1.2
      (by convert hiAB.2.2.symm using 2; exact Fin.ext (by simp [Fin.succ]))
      (by convert hjAB.2.2 using 2; exact Fin.ext (by simp [Fin.succ])))

/- ### Section 4: Main Asymmetric DFLY Bipanconnectivity Theorem -/

/-- Asymmetric DFLY Bipanconnectivity Theorem (`ASYM_DFLY_PROOF.md`, accepted `#10`):
In a bipartite graph `G` with bipartition `(X, Y)` of sizes `2 <= |X| = a <= |Y| = b`
and minimum degrees `deg(x) >= (b + 1) / 2 + 1` (`x ∈ X`), `deg(y) >= (a + 1) / 2 + 1` (`y ∈ Y`):
1. Every distinct `u, v ∈ X` are joined by paths of all even lengths `l ∈ [2, 2 * a - 2]`.
2. Every `u ∈ X, v ∈ Y` (or `u ∈ Y, v ∈ X`) are joined by paths of all odd lengths `l ∈ [3, 2 * a - 1]`.
3. Every distinct `u, v ∈ Y` are joined by paths of all even lengths `l ∈ [2, min (2 * a) (2 * b - 2)]`. -/
theorem asym_dfly_bipanconnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (ha2 : 2 ≤ B.X.card) (hab : B.X.card ≤ B.Y.card)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y) :
    (∀ u ∈ B.X, ∀ v ∈ B.X, u ≠ v → ∀ l, 2 ≤ l → l ≤ 2 * B.X.card - 2 → l % 2 = 0 → HasPath G u v l) ∧
    (∀ u ∈ B.X, ∀ v ∈ B.Y, ∀ l, 3 ≤ l → l ≤ 2 * B.X.card - 1 → l % 2 = 1 → HasPath G u v l) ∧
    (∀ u ∈ B.Y, ∀ v ∈ B.X, ∀ l, 3 ≤ l → l ≤ 2 * B.X.card - 1 → l % 2 = 1 → HasPath G u v l) ∧
    (∀ u ∈ B.Y, ∀ v ∈ B.Y, u ≠ v → ∀ l, 2 ≤ l → l ≤ min (2 * B.X.card) (2 * B.Y.card - 2) → l % 2 = 0 → HasPath G u v l) := by
  have hrev : ∀ {u v : V} {l : ℕ}, HasPath G u v l → HasPath G v u l := by
    intro u v l ⟨p, hp, hlen⟩
    exact ⟨p.reverse, hp.reverse, by simp [hlen]⟩
  by_cases ha3 : B.X.card ≤ 3
  · -- Step 0: a ∈ {2, 3} -> G = K_{a, b}!
    have hcomp : ∀ x ∈ B.X, ∀ y ∈ B.Y, G.Adj x y := by
      intro x hx y hy
      have hdy : B.X.card ≤ (G.neighborFinset y).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegY y hy; omega
      have hsub := B.neighborFinset_subset_X hy
      have heq : G.neighborFinset y = B.X := Finset.eq_of_subset_of_card_le hsub hdy
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp (heq.symm ▸ hx) |>.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv l hl2 hlmax hpar
      exact hasPath_complete_bipartite B hcomp huv hl2 (Or.inl ⟨hu, hv, hpar, by omega, by omega⟩)
    · intro u hu v hv l hl3 hlmax hpar
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp B.hdisj hu (h ▸ hv)
      exact hasPath_complete_bipartite B hcomp huv (by omega) (Or.inr (Or.inl ⟨hu, hv, hpar, by omega, by omega⟩))
    · intro u hu v hv l hl3 hlmax hpar
      have hvu : v ≠ u := fun h => Finset.disjoint_left.mp B.hdisj hv (h ▸ hu)
      exact hrev (hasPath_complete_bipartite B hcomp hvu (by omega) (Or.inr (Or.inl ⟨hv, hu, hpar, by omega, by omega⟩)))
    · intro u hu v hv huv l hl2 hlmax hpar
      exact hasPath_complete_bipartite B hcomp huv hl2 (Or.inr (Or.inr ⟨hu, hv, hpar, by omega, by omega⟩))
  · -- Main case: a >= 4 (so b >= 4)
    have ha4 : 4 ≤ B.X.card := by omega
    have hb4 : 4 ≤ B.Y.card := by omega
    -- Swap bipartition helper for YY base case!
    let Bswap : Bipartition G :=
      ⟨B.Y, B.X, B.hdisj.symm, by rw [Finset.union_comm, B.hcover],
        fun u v h => (B.hedge u v h).symm⟩
    have hXX : ∀ u ∈ B.X, ∀ v ∈ B.X, u ≠ v → ∀ l, 2 ≤ l → l ≤ 2 * B.X.card - 2 → l % 2 = 0 → HasPath G u v l := by
      intro u hu v hv huv l hl2 hlmax hpar
      have hbase := asym_dfly_base_same B hdegX hdegY ha4 hb4 hu hv huv
      by_cases hl2_eq : l = 2
      · exact hl2_eq ▸ hbase.1
      · suffices ∀ m : ℕ, 4 + 2 * m ≤ 2 * B.X.card - 2 → HasPath G u v (4 + 2 * m) by
          have hm : l = 4 + 2 * ((l - 4) / 2) := by omega
          rw [hm]; exact this ((l - 4) / 2) (by omega)
        intro m
        induction m with
        | zero => intro _; exact hbase.2
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hstep : 4 + 2 * (m + 1) = (4 + 2 * m) + 2 := by omega
          rw [hstep]
          exact asym_dfly_step B hab hdegX hdegY (Or.inl ⟨hu, hv, by omega, by omega, by omega⟩) hprev
    have hXY : ∀ u ∈ B.X, ∀ v ∈ B.Y, ∀ l, 3 ≤ l → l ≤ 2 * B.X.card - 1 → l % 2 = 1 → HasPath G u v l := by
      intro u hu v hv l hl3 hlmax hpar
      have hbase := asym_dfly_base_cross B hdegX hdegY ha4 hb4 hu hv
      suffices ∀ m : ℕ, 3 + 2 * m ≤ 2 * B.X.card - 1 → HasPath G u v (3 + 2 * m) by
        have hm : l = 3 + 2 * ((l - 3) / 2) := by omega
        rw [hm]; exact this ((l - 3) / 2) (by omega)
      intro m
      induction m with
      | zero => intro _; exact hbase
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hstep : 3 + 2 * (m + 1) = (3 + 2 * m) + 2 := by omega
        rw [hstep]
        exact asym_dfly_step B hab hdegX hdegY (Or.inr (Or.inl ⟨hu, hv, by omega, by omega, by omega⟩)) hprev
    have hYY : ∀ u ∈ B.Y, ∀ v ∈ B.Y, u ≠ v → ∀ l, 2 ≤ l → l ≤ min (2 * B.X.card) (2 * B.Y.card - 2) → l % 2 = 0 → HasPath G u v l := by
      intro u hu v hv huv l hl2 hlmax hpar
      have hbase := asym_dfly_base_same Bswap hdegY hdegX hb4 ha4 hu hv huv
      by_cases hl2_eq : l = 2
      · exact hl2_eq ▸ hbase.1
      · suffices ∀ m : ℕ, 4 + 2 * m ≤ min (2 * B.X.card) (2 * B.Y.card - 2) → HasPath G u v (4 + 2 * m) by
          have hm : l = 4 + 2 * ((l - 4) / 2) := by omega
          rw [hm]; exact this ((l - 4) / 2) (by omega)
        intro m
        induction m with
        | zero => intro _; exact hbase.2
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hstep : 4 + 2 * (m + 1) = (4 + 2 * m) + 2 := by omega
          rw [hstep]
          exact asym_dfly_step B hab hdegX hdegY (Or.inr (Or.inr ⟨hu, hv, by omega, by omega, by omega⟩)) hprev
    exact ⟨hXX, hXY, fun u hu v hv l hl3 hlmax hpar => hrev (hXY v hv u hu l hl3 hlmax hpar), hYY⟩

end GraphLib

namespace GraphLib

open SimpleGraph Finset

/- ### Section 1: Cyclic Shift Helpers on `Fin L` -/

/-- For any nonempty subset `B ⊆ Fin L` and `t >= 1`, the union of `t` consecutive shifts
`{x + s | x ∈ B, 0 <= s < t}` has cardinality at least `min L (B.card + t - 1)`. -/
theorem card_shift_union_ge {L : ℕ} [NeZero L] (hL : 2 ≤ L) (B : Finset (Fin L)) (hBne : B.Nonempty) :
    ∀ t : ℕ, 1 ≤ t →
      min L (B.card + t - 1) ≤
        ((Finset.univ : Finset (Fin L)).filter (fun y => ∃ s : ℕ, s < t ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)).card := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _
    by_cases ht0 : t = 0
    · subst ht0
      have hsub : B ⊆ (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < 0 + 1 ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B) := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, 0, Nat.zero_lt_one, ?_⟩
        have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
        rw [h0, sub_zero]; exact hy
      have hcard_le := Finset.card_le_card hsub
      omega
    · set S := (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < t ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
      set S' := (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < t + 1 ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
      have hSS' : S ⊆ S' := by
        intro y hy; rw [Finset.mem_filter] at hy ⊢
        obtain ⟨_, s, hs, hB⟩ := hy
        exact ⟨Finset.mem_univ y, s, by omega, hB⟩
      have hih := ih (by omega)
      by_cases hfull : S.card = L
      · have hle := Finset.card_le_card hSS'; omega
      · -- Since S is nonempty and S != univ, there exists x ∈ S with x + 1 ∉ S!
        have hSne : S.Nonempty := by
          obtain ⟨b, hb⟩ := hBne
          refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, 0, by omega, ?_⟩⟩
          have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
          rw [h0, sub_zero]; exact hb
        have hex_step : ∃ x ∈ S, x + 1 ∉ S := by
          by_contra hall; push Not at hall
          obtain ⟨x0, hx0⟩ := hSne
          have hreach : ∀ k : ℕ, x0 + ⟨k % L, Nat.mod_lt k (by omega)⟩ ∈ S := by
            intro k
            induction k with
            | zero =>
              have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
              rw [h0, add_zero]; exact hx0
            | succ k ihk =>
              have hstep : x0 + ⟨(k + 1) % L, Nat.mod_lt (k + 1) (by omega)⟩ =
                  (x0 + ⟨k % L, Nat.mod_lt k (by omega)⟩) + 1 := by
                rw [add_assoc]; congr 1
                have hmod := fin_val_add_one hL ⟨k % L, Nat.mod_lt k (by omega)⟩
                apply Fin.ext
                by_cases hlt : k % L + 1 < L
                · rw [hmod, if_pos hlt]; dsimp
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
                  exact Nat.mod_eq_of_lt hlt
                · rw [hmod, if_neg hlt]; dsimp
                  have heq : k % L + 1 = L := by have := Nat.mod_lt k (by omega : 0 < L); omega
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), heq, Nat.mod_self]
              rw [hstep]; exact hall _ ihk
          have hall_in : (Finset.univ : Finset (Fin L)) ⊆ S := by
            intro y _
            have hmk : (⟨(y - x0).val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = y - x0 :=
              Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (y - x0).isLt)
            have hy : y = x0 + ⟨(y - x0).val % L, Nat.mod_lt _ (by omega)⟩ := by
              rw [hmk, add_sub_cancel]
            rw [hy]; exact hreach (y - x0).val
          have hcard := Finset.card_le_card hall_in
          have hle_L := Finset.card_le_card (Finset.subset_univ S)
          rw [Finset.card_univ, Fintype.card_fin] at hcard hle_L; omega
        obtain ⟨x, hxS, hx1nS⟩ := hex_step
        -- Show x + 1 ∈ S'!
        have hx1S' : x + 1 ∈ S' := by
          rw [Finset.mem_filter] at hxS
          obtain ⟨_, s, hs, hB⟩ := hxS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s + 1, by omega, ?_⟩
          have heq : (x + 1) - ⟨(s + 1) % L, Nat.mod_lt (s + 1) (by omega)⟩ =
              x - ⟨s % L, Nat.mod_lt s (by omega)⟩ := by
            have hstep : (⟨(s + 1) % L, Nat.mod_lt (s + 1) (by omega)⟩ : Fin L) =
                ⟨s % L, Nat.mod_lt s (by omega)⟩ + 1 := by
              have hmod := fin_val_add_one hL ⟨s % L, Nat.mod_lt s (by omega)⟩
              apply Fin.ext
              by_cases hlt : s % L + 1 < L
              · rw [hmod, if_pos hlt]; dsimp
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
                exact Nat.mod_eq_of_lt hlt
              · rw [hmod, if_neg hlt]; dsimp
                have heq' : s % L + 1 = L := by have := Nat.mod_lt s (by omega : 0 < L); omega
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), heq', Nat.mod_self]
            rw [hstep]; abel
          rw [heq]; exact hB
        have hlt : S.card < S'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hSS', fun h => hx1nS (h ▸ hx1S')⟩)
        omega

end GraphLib


/-
# Lemma 6: 6-Line Shift-Union AsymDFLY Cross-Edge Bound (`OddShiftDFLY.lean`)

Proves BOTH regimes of the AsymDFLY cross-edge bound against an odd cycle `O` of length
`L = 2*k + 1 + d` (`k >= 250`, `2 <= d <= 50`, `Even d`) in a `C_{2k+1}`-free graph `G`:
1. `asym_dfly_cross_lo_a` (`d + 4 <= a <= k`):
   `4 * (e(A, O) + e(B, O)) <= (a + b) * (L - a + d + 4) + 8 * L`.
2. `asym_dfly_cross_hi_a` (`k + 1 <= a`):
   `2 * (e(A, O) + e(B, O)) <= 2 * b * (d + 4) + L`.
-/

namespace OddShiftDFLY

open SimpleGraph Finset

private lemma cycle_of_path_and_arc {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L n l r : ℕ} [NeZero L] [NeZero n]
    (hL3 : 3 ≤ L) (hn3 : 3 ≤ n) (hr_lo : 1 ≤ r) (hr_hi : r ≤ L - 1)
    (hn_eq : l + 2 + (L - r) = n)
    {f : Fin L → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    {S : Finset V} (hdisj : ∀ u ∈ S, ∀ i : Fin L, u ≠ f i)
    {u v : ↑S} (hp : GraphLib.HasPath (G.induce (S : Set V)) u v l)
    {x y : Fin L} (hy_eq : y = x + ⟨r, by omega⟩)
    (hux : G.Adj u.val (f x)) (hvy : G.Adj v.val (f y)) :
    cycleGraph n ⊑ G := by
  obtain ⟨p, hpath, hplen⟩ := hp
  have hsup_len : p.support.length = l + 1 := by rw [SimpleGraph.Walk.length_support, hplen]
  let g : Fin n → V := fun i =>
    if h : i.val < l + 1 then
      (p.support[i.val]'(by omega)).val
    else
      f (y + ⟨i.val - (l + 1), by omega⟩)
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < l + 1 <;> by_cases hb : b.val < l + 1
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have hsub : p.support[a.val]'(by omega) = p.support[b.val]'(by omega) := Subtype.ext hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hpath.support_nodup).mp hsub)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab (hdisj _ (p.support[a.val]'(by omega)).2 _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab.symm (hdisj _ (p.support[b.val]'(by omega)).2 _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have heq := add_left_cancel (hfinj hab)
      have hv := congrArg Fin.val heq
      simp only at hv
      exact Fin.ext (by omega)
  have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := by
    intro i
    have hi := i.isLt
    have hsucc : (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 :=
      GraphLib.fin_val_add_one (by omega) i
    by_cases h1 : i.val < l
    · have h1' : i.val < l + 1 := by omega
      have h2' : (i + 1).val < l + 1 := by rw [hsucc]; split_ifs <;> omega
      have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc]; split_ifs <;> omega
      simp only [g, h1', h2', ↓reduceDIte]
      have hstep := (List.isChain_iff_getElem.mp p.isChain_adj_support) i.val (by omega)
      have heq2 : p.support[(i + 1).val]'(by omega) = p.support[i.val + 1]'(by omega) := by
        simp only [hval2]
      rw [heq2]; exact hstep
    · by_cases h2 : i.val = l
      · have h1' : i.val < l + 1 := by omega
        have h2' : ¬ (i + 1).val < l + 1 := by rw [hsucc]; split_ifs <;> omega
        have hval2 : (i + 1).val = l + 1 := by rw [hsucc]; split_ifs <;> omega
        simp only [g, h1', h2', ↓reduceDIte]
        have hlast : p.support[i.val]'(by omega) = v := by
          have := SimpleGraph.Walk.getLast_support p
          rw [List.getLast_eq_getElem] at this
          convert this using 2; omega
        have hzero : (⟨(i + 1).val - (l + 1), by omega⟩ : Fin L) = 0 := Fin.ext (by simp [hval2])
        rw [hlast, hzero, add_zero]
        exact hvy
      · by_cases h3 : i.val + 1 < n
        · have h1' : ¬ i.val < l + 1 := by omega
          have h2' : ¬ (i + 1).val < l + 1 := by rw [hsucc, if_pos h3]; omega
          have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos h3]
          simp only [g, h1', h2', ↓reduceDIte]
          have hstep : y + ⟨(i + 1).val - (l + 1), by omega⟩ =
              (y + ⟨i.val - (l + 1), by omega⟩) + 1 := by
            rw [add_assoc]; congr 1
            apply Fin.ext; symm
            rw [GraphLib.fin_val_add_one (by omega)]
            change (if i.val - (l + 1) + 1 < L then i.val - (l + 1) + 1 else 0) = (i + 1).val - (l + 1)
            split_ifs <;> omega
          rw [hstep]
          exact hcyc _
        · have hi_last : i.val = n - 1 := by omega
          have h1' : ¬ i.val < l + 1 := by omega
          have hval2 : (i + 1).val = 0 := by rw [hsucc, if_neg h3]
          have h2' : (i + 1).val < l + 1 := by omega
          simp only [g, h1', h2', ↓reduceDIte]
          have hhead : p.support[(i + 1).val]'(by omega) = u := by
            have := SimpleGraph.Walk.head_support p
            rw [List.head_eq_getElem_zero] at this
            convert this using 2
          have hil : i.val - (l + 1) < L := by omega
          have hwrap : y + ⟨i.val - (l + 1), hil⟩ = x := by
            rw [hy_eq, add_assoc]
            have hz : (⟨r, by omega⟩ : Fin L) + ⟨i.val - (l + 1), hil⟩ = 0 := by
              apply Fin.ext
              rw [Fin.val_add]
              simp only [Fin.val_zero]
              have hsum : r + (i.val - (l + 1)) = L := by omega
              rw [hsum, Nat.mod_self]
            rw [hz, add_zero]
          rw [hhead, hwrap]
          exact hux.symm
  exact GraphLib.cycleGraph_of_fin_adj hn3 g hg_inj hg_adj

private lemma single_no_gap_d2 {V : Type*} {G : SimpleGraph V}
    {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    {u : V} (hdisj : ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    {x : Fin (2 * k + 1 + d)}
    (h1 : G.Adj u (f x)) (h2 : G.Adj u (f (x + ⟨d + 2, by omega⟩))) :
    False := by
  let n := 2 * k + 1
  let L := 2 * k + 1 + d
  have : NeZero n := ⟨by omega⟩
  have : NeZero L := ⟨by omega⟩
  let y : Fin L := x + ⟨d + 2, by omega⟩
  let g : Fin n → V := fun i =>
    if h : i.val = 0 then u
    else f (y + ⟨i.val - 1, by omega⟩)
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd hab (hdisj _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd hab.symm (hdisj _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have heq := add_left_cancel (hfinj hab)
      have hv := congrArg Fin.val heq
      simp only at hv; exact Fin.ext (by omega)
  have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := by
    intro i
    have hi := i.isLt
    have hsucc : (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 :=
      GraphLib.fin_val_add_one (by omega) i
    by_cases h0 : i.val = 0
    · have hval2 : (i + 1).val = 1 := by rw [hsucc]; split_ifs <;> omega
      have h2' : ¬ (i + 1).val = 0 := by omega
      simp only [g, h0, h2', ↓reduceDIte]
      have hz : (⟨(i + 1).val - 1, by omega⟩ : Fin L) = 0 := Fin.ext (by simp [hval2])
      rw [hz, add_zero]; exact h2
    · by_cases hlt : i.val + 1 < n
      · have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos hlt]
        have h2' : ¬ (i + 1).val = 0 := by omega
        simp only [g, h0, h2', ↓reduceDIte]
        have hstep : y + ⟨(i + 1).val - 1, by omega⟩ = (y + ⟨i.val - 1, by omega⟩) + 1 := by
          have ha : (⟨(i + 1).val - 1, by omega⟩ : Fin L) = ⟨i.val - 1, by omega⟩ + 1 := by
            apply Fin.ext; symm
            rw [GraphLib.fin_val_add_one (by omega)]
            change (if i.val - 1 + 1 < L then i.val - 1 + 1 else 0) = (i + 1).val - 1
            split_ifs <;> omega
          rw [ha, ← add_assoc]
        rw [hstep]; exact hcyc _
      · have hval2 : (i + 1).val = 0 := by rw [hsucc, if_neg hlt]
        have hi1 : i.val - 1 < 2 * k + 1 + d := by omega
        simp only [g, h0, hval2, ↓reduceDIte]
        have hwrap : y + ⟨i.val - 1, hi1⟩ = x := by
          apply Fin.ext
          change (y.val + (i.val - 1)) % L = x.val
          have hyval : y.val = (x.val + (d + 2)) % L := Fin.val_add _ _
          rw [hyval, Nat.mod_add_mod, add_assoc]
          have hsum : (d + 2) + (i.val - 1) = L := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        rw [hwrap]; exact h1.symm
  exact hno (GraphLib.cycleGraph_of_fin_adj (by omega) g hg_inj hg_adj)

/-- Extract `HasPath` inside `G.induce (A ∪ B)` from an AsymDFLY bipartite core `(A, B)`. -/
private lemma asym_dfly_induce_paths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA3 : 3 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    let S := A ∪ B
    (∀ u v : ↑S, u.val ∈ A → v.val ∈ A → u ≠ v →
      ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ B → v.val ∈ B → u ≠ v →
      ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ A → v.val ∈ B →
      ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ B → v.val ∈ A →
      ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) := by
  intro S
  let H : SimpleGraph (↑S) :=
    { Adj := fun x y => G.Adj x.val y.val ∧ ((x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A))
      symm := ⟨fun _ _ ⟨hadj, hside⟩ => ⟨hadj.symm, hside.symm.imp (fun ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl _ hadj⟩ }
  let Xh : Finset (↑S) := (Finset.univ : Finset (↑S)).filter (fun x => x.val ∈ A)
  let Yh : Finset (↑S) := (Finset.univ : Finset (↑S)).filter (fun x => x.val ∈ B)
  have hXh_card : Xh.card = A.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro a _ b _ h; exact Subtype.ext h
    · intro a ha; exact ⟨⟨a, Finset.mem_union_left B ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hYh_card : Yh.card = B.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro a _ b _ h; exact Subtype.ext h
    · intro b hb; exact ⟨⟨b, Finset.mem_union_right A hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  let Bip : GraphLib.Bipartition H :=
    { X := Xh, Y := Yh
      hdisj := Finset.disjoint_left.mpr (fun x hx hy =>
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
      hcover := by
        ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Xh, Yh, Finset.mem_filter, true_and]
        exact Finset.mem_union.mp x.2
      hedge := fun u v ⟨_, hside⟩ => by
        rcases hside with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩⟩ }
  have hdegX : ∀ x ∈ Bip.X, (Bip.Y.card + 1) / 2 + 1 ≤ H.degree x := by
    intro x hx
    have hxA : x.val ∈ A := (Finset.mem_filter.mp hx).2
    rw [← H.card_neighborFinset_eq_degree, show Bip.Y.card = B.card from hYh_card]
    have hcard_nb : (B.filter (G.Adj x.val)).card ≤ (H.neighborFinset x).card := by
      refine Finset.card_le_card_of_injOn (fun b => if hb : b ∈ B then ⟨b, Finset.mem_union_right A hb⟩ else x) ?_ ?_
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter] at hb
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hb.1, ↓reduceDIte]
        exact ⟨hb.2, Or.inl ⟨hxA, hb.1⟩⟩
      · intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
        simp only [hb1.1, hb2.1, ↓reduceDIte] at heq
        exact congrArg Subtype.val heq
    exact le_trans (hdegA x.val hxA) hcard_nb
  have hdegY : ∀ y ∈ Bip.Y, (Bip.X.card + 1) / 2 + 1 ≤ H.degree y := by
    intro y hy
    have hyB : y.val ∈ B := (Finset.mem_filter.mp hy).2
    rw [← H.card_neighborFinset_eq_degree, show Bip.X.card = A.card from hXh_card]
    have hcard_nb : (A.filter (G.Adj y.val)).card ≤ (H.neighborFinset y).card := by
      refine Finset.card_le_card_of_injOn (fun a => if ha : a ∈ A then ⟨a, Finset.mem_union_left B ha⟩ else y) ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter] at ha
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ha.1, ↓reduceDIte]
        exact ⟨ha.2, Or.inr ⟨hyB, ha.1⟩⟩
      · intro a1 ha1 a2 ha2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at ha1 ha2
        simp only [ha1.1, ha2.1, ↓reduceDIte] at heq
        exact congrArg Subtype.val heq
    exact le_trans (hdegB y.val hyB) hcard_nb
  have hdfly := GraphLib.asym_dfly_bipanconnected Bip (by rw [show Bip.X.card = A.card from hXh_card]; omega)
    (by rw [show Bip.X.card = A.card from hXh_card, show Bip.Y.card = B.card from hYh_card]; exact hAB)
    hdegX hdegY
  have hlift : ∀ {u v : ↑S} {l : ℕ}, GraphLib.HasPath H u v l → GraphLib.HasPath (G.induce (S : Set V)) u v l := by
    intro u v l ⟨p, hp, hlen⟩
    let hom : H →g G.induce (S : Set V) := ⟨id, fun h => h.1⟩
    refine ⟨p.map hom, SimpleGraph.Walk.IsPath.mk' (by rw [SimpleGraph.Walk.support_map]; exact hp.support_nodup.map (fun _ _ h => h)), by simp [hlen]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu hv hne l hl1 hl2 hpar
    exact hlift (hdfly.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hne l hl1
      (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar)
  · intro u v hu hv hne l hl1 hl2 hpar
    exact hlift (hdfly.2.2.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hne l hl1
      (by rw [show Bip.X.card = A.card from hXh_card, show Bip.Y.card = B.card from hYh_card]; omega) hpar)
  · intro u v hu hv l hl1 hl2 hpar
    exact hlift (hdfly.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) l hl1
      (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar)
  · intro u v hu hv l hl1 hl2 hpar
    exact hlift (hdfly.2.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) l hl1
      (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar)

/-- Doubling bijection `phi : Fin L → Fin L`, `x ↦ 2 * x` for odd `L`. -/
private lemma doubling_bijective {L : ℕ} [NeZero L] (hodd : Odd L) :
    Function.Bijective (fun x : Fin L => x + x) := by
  have hfin : Fintype.card (Fin L) = Fintype.card (Fin L) := rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  rcases hodd with ⟨m, hL⟩
  intro a b hab
  have hv := congrArg Fin.val hab
  rw [Fin.val_add, Fin.val_add] at hv
  have ha := a.isLt; have hb := b.isLt
  have hcase : ∀ x : ℕ, x < L → (x + x) % L = if x + x < L then x + x else x + x - L := by
    intro x hx
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hcase a.val ha, hcase b.val hb] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

private lemma doubling_add_mk {L : ℕ} [NeZero L] (x : Fin L) (t : ℕ) (ht : 2 * t < L) :
    (x + ⟨t, by omega⟩) + (x + ⟨t, by omega⟩) = (x + x) + ⟨2 * t, ht⟩ := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1; omega

/-- **Lemma 6, Regime 1 (`d + 4 <= a <= k`):**
`4 * (e(A, O) + e(B, O)) <= (a + b) * (L - a + d + 4) + 8 * L`. -/
theorem asym_dfly_cross_lo_a {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 30 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 50) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA_lo : d + 4 ≤ A.card) (hA_hi : A.card ≤ k) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    4 * (∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card +
         ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj v (f x))).card) ≤
      (A.card + B.card) * ((2 * k + 1 + d) - A.card + d + 4) + 8 * (2 * k + 1 + d) := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  rcases hd_ev with ⟨d2, hd_eq⟩
  have hLodd : Odd L := ⟨k + d2, by omega⟩
  let g : ℕ := d2 + 1
  have h2g : 2 * g = d + 2 := by omega
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let NZ : V → Finset (Fin L) := fun u => Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
  have hNZ_card : ∀ u, (NZ u).card = degO u := by
    intro u
    refine Finset.card_bij (fun z _ => dbl z) ?_ ?_ ?_
    · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · intro a _ b _ h; exact hdbl_bij.1 h
    · intro x hx
      obtain ⟨z, rfl⟩ := hdbl_bij.2 x
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  have hdegO_le : ∀ u, degO u ≤ L := fun u => by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun x => G.Adj u (f x))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  -- Helper: bound 4 * sum over a same-side set W ⊆ S whose pairs have all even paths 2..2a-2!
  have hside_bound : ∀ (W : Finset V), W ⊆ S → 2 ≤ W.card →
      (∀ u v : ↑S, u.val ∈ W → v.val ∈ W → u ≠ v →
        ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      4 * ∑ u ∈ W, degO u ≤ W.card * (L - A.card + d + 4) + 4 * L := by
    intro W hWS hW2 hWpaths
    have hpair : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (NZ u).Nonempty → (NZ v).Nonempty →
        2 * (degO u + degO v) ≤ L - A.card + d + 4 := by
      intro u huW v hvW huv hXne hYne
      have huS : u ∈ S := hWS huW
      have hvS : v ∈ S := hWS hvW
      let gf : Fin L := ⟨g, by omega⟩
      have hno_g : ∀ w ∈ S, Disjoint (NZ w) ((NZ w).image (· + gf)) := by
        intro w hwS
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz2
        have h1 : G.Adj w (f (dbl z0)) := (Finset.mem_filter.mp hz0).2
        have h2 : G.Adj w (f (dbl (z0 + gf))) := (Finset.mem_filter.mp hz1).2
        have hdbl_g : dbl (z0 + gf) = dbl z0 + ⟨d + 2, by omega⟩ := by
          have h := doubling_add_mk z0 g (by omega : 2 * g < L)
          have hfg : (⟨d + 2, by omega⟩ : Fin L) = ⟨2 * g, by omega⟩ := Fin.ext (by simp [h2g])
          rw [hfg]; exact h
        rw [hdbl_g] at h2
        exact single_no_gap_d2 (by omega) hd_lo hno hfinj hcyc (hdisjO w hwS) h1 h2
      let Au := NZ u ∪ (NZ u).image (· + gf)
      let Bv := NZ v ∪ (NZ v).image (· + gf)
      have hAu_card : Au.card = 2 * degO u := by
        rw [Finset.card_union_of_disjoint (hno_g u huS),
            Finset.card_image_of_injective _ (add_left_injective gf), hNZ_card]; omega
      have hBv_card : Bv.card = 2 * degO v := by
        rw [Finset.card_union_of_disjoint (hno_g v hvS),
            Finset.card_image_of_injective _ (add_left_injective gf), hNZ_card]; omega
      let s0 : Fin L := ⟨2 * g + 1, by omega⟩
      let B0 := Au.image (· + s0)
      have hB0_card : B0.card = 2 * degO u := by
        rw [Finset.card_image_of_injective _ (add_left_injective s0), hAu_card]
      have hB0ne : B0.Nonempty := by
        obtain ⟨x, hx⟩ := hXne
        exact ⟨x + s0, Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, rfl⟩⟩
      let T : ℕ := A.card - d - 3
      have hT_pos : 1 ≤ T := by omega
      let U := (Finset.univ : Finset (Fin L)).filter
        (fun z => ∃ s : ℕ, s < T ∧ z - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B0)
      have hU_ge : min L (B0.card + T - 1) ≤ U.card :=
        GraphLib.card_shift_union_ge (by omega : 2 ≤ L) B0 hB0ne T hT_pos
      have hforbid_j : ∀ z1 ∈ NZ u, ∀ z2 ∈ NZ v, ∀ j : ℕ, 1 ≤ j → (hj2 : j ≤ A.card - 1) →
          z2 ≠ z1 + ⟨g + j, by dsimp only [L, g]; omega⟩ := by
        intro z1 hz1 z2 hz2 j hj1 hj2 heq
        have h1 : G.Adj u (f (dbl z1)) := (Finset.mem_filter.mp hz1).2
        have h2 : G.Adj v (f (dbl z2)) := (Finset.mem_filter.mp hz2).2
        have hjk : j ≤ k - 1 := by omega
        have h2gj : 2 * (g + j) < L := by dsimp only [L, g]; omega
        have hdbl_eq : dbl z2 = dbl z1 + ⟨2 * (g + j), h2gj⟩ := by
          rw [heq]; exact doubling_add_mk z1 (g + j) h2gj
        have hpath := hWpaths ⟨u, huS⟩ ⟨v, hvS⟩ huW hvW (fun h => huv (congrArg Subtype.val h))
          (2 * j) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq h1 h2)
      have hUBv_disj : Disjoint U Bv := by
        rw [Finset.disjoint_left]
        intro z hzU hzBv
        obtain ⟨s, hsT, hzsB0⟩ := (Finset.mem_filter.mp hzU).2
        obtain ⟨w, hwAu, hw_eq⟩ := Finset.mem_image.mp hzsB0
        have hs_lt : s < L := by omega
        have hzs : z = w + s0 + ⟨s, hs_lt⟩ := by
          have hmod : (⟨s % L, Nat.mod_lt s (by omega)⟩ : Fin L) = ⟨s, hs_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hs_lt)
          rw [hmod] at hw_eq; exact eq_add_of_sub_eq hw_eq.symm
        have hs_bound : s < A.card - d - 3 := hsT
        rcases Finset.mem_union.mp hwAu with hwu | hwu' <;>
        rcases Finset.mem_union.mp hzBv with hzv | hzv'
        · -- z = w + (2g + 1 + s) => j = g + 1 + s
          have heq : z = w + ⟨g + (g + 1 + s), by omega⟩ := by
            rw [hzs, add_assoc]; congr 1; apply Fin.ext
            change ((2 * g + 1) + s) % L = g + (g + 1 + s)
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact hforbid_j w hwu z hzv (g + 1 + s) (by omega) (by omega) heq
        · -- y + g = w + (2g + 1 + s) => y = w + (g + 1 + s), j = 1 + s
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzv'
          have heq : y = w + ⟨g + (1 + s), by omega⟩ := by
            apply add_right_cancel (b := gf)
            rw [hzs, add_assoc, add_assoc]; congr 1; apply Fin.ext
            change ((2 * g + 1) + s) % L = ((g + (1 + s)) + g) % L
            congr 1; omega
          exact hforbid_j w hwu y hy (1 + s) (by omega) (by omega) heq
        · -- z = x + g + (2g + 1 + s) => j = 2g + 1 + s
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwu'
          have hs1 : (2 * g + 1) + s < L := by dsimp only [L, g]; omega
          have hs2 : g + ((2 * g + 1) + s) < L := by dsimp only [L, g]; omega
          have heq : z = x + ⟨g + (2 * g + 1 + s), by omega⟩ := by
            rw [hzs, add_assoc, add_assoc]; congr 1; apply Fin.ext
            change (g + ((2 * g + 1) + s) % L) % L = g + (2 * g + 1 + s)
            rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2]
          exact hforbid_j x hx z hzv (2 * g + 1 + s) (by omega) (by omega) heq
        · -- y + g = x + g + (2g + 1 + s) => y = x + (2g + 1 + s), j = g + 1 + s
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwu'
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzv'
          have hs1 : (2 * g + 1) + s < L := by dsimp only [L, g]; omega
          have heq : y = x + ⟨g + (g + 1 + s), by omega⟩ := by
            apply add_right_cancel (b := gf)
            have h1 : s0 + ⟨s, hs_lt⟩ = ⟨g + (g + 1 + s), by omega⟩ := by
              apply Fin.ext; change ((2 * g + 1) + s) % L = g + (g + 1 + s)
              rw [Nat.mod_eq_of_lt hs1]; omega
            rw [hzs, show x + gf + s0 + ⟨s, hs_lt⟩ = (x + (s0 + ⟨s, hs_lt⟩)) + gf by abel, h1]
          exact hforbid_j x hx y hy (g + 1 + s) (by omega) (by omega) heq
      have hsum_le : U.card + Bv.card ≤ L := by
        have := Finset.card_le_univ (U ∪ Bv)
        rw [Finset.card_union_of_disjoint hUBv_disj, Fintype.card_fin] at this
        exact this
      have hBv_pos : 1 ≤ Bv.card := by
        rw [hBv_card]; have := Finset.card_pos.mpr hYne; rw [hNZ_card] at this; omega
      have hmin_eq : min L (B0.card + T - 1) = B0.card + T - 1 := by
        by_cases h : L ≤ B0.card + T - 1
        · rw [min_eq_left h] at hU_ge; omega
        · exact min_eq_right (by omega)
      rw [hmin_eq, hB0_card] at hU_ge
      rw [hBv_card] at hsum_le
      omega
    -- Sum over W using max u0 and second-max v0!
    have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u0, hu0W, hu0_max⟩ := Finset.exists_max_image W degO hWne
    let W1 := W.erase u0
    have hW1_card : W1.card = W.card - 1 := Finset.card_erase_of_mem hu0W
    have hW1_ne : W1.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v0, hv0W1, hv0_max⟩ := Finset.exists_max_image W1 degO hW1_ne
    have hv0W : v0 ∈ W := (Finset.mem_erase.mp hv0W1).2
    have hv0_ne : v0 ≠ u0 := (Finset.mem_erase.mp hv0W1).1
    have hsplit : ∑ u ∈ W, degO u = degO u0 + ∑ u ∈ W1, degO u := by
      rw [← Finset.add_sum_erase W degO hu0W]
    by_cases hv0z : degO v0 = 0
    · have hrest : ∑ u ∈ W1, degO u = 0 :=
        Finset.sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hv0z ▸ hv0_max u hu))
      rw [hsplit, hrest, add_zero]
      have := hdegO_le u0; omega
    · have hv0_le : degO v0 ≤ degO u0 := hu0_max v0 hv0W
      have hXne : (NZ u0).Nonempty := Finset.card_pos.mp (by rw [hNZ_card]; omega)
      have hYne : (NZ v0).Nonempty := Finset.card_pos.mp (by rw [hNZ_card]; omega)
      have hp := hpair u0 hu0W v0 hv0W hv0_ne.symm hXne hYne
      have h4v0 : 4 * degO v0 ≤ L - A.card + d + 4 := by omega
      have hrest_le : 4 * ∑ u ∈ W1, degO u ≤ W1.card * (L - A.card + d + 4) := by
        calc 4 * ∑ u ∈ W1, degO u = ∑ u ∈ W1, 4 * degO u := by rw [Finset.mul_sum]
          _ ≤ ∑ _u ∈ W1, (L - A.card + d + 4) := Finset.sum_le_sum (fun u hu => by
              have := hv0_max u hu; omega)
          _ = W1.card * (L - A.card + d + 4) := by rw [Finset.sum_const, smul_eq_mul]
      have hu0_le := hdegO_le u0
      rw [hsplit, mul_add]
      have hmul : W1.card * (L - A.card + d + 4) ≤ W.card * (L - A.card + d + 4) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  have hA_bd := hside_bound A Finset.subset_union_left (by omega) hpaths.1
  have hB_bd := hside_bound B Finset.subset_union_right (by omega) hpaths.2.1
  change 4 * (∑ u ∈ A, degO u + ∑ v ∈ B, degO v) ≤ (A.card + B.card) * (L - A.card + d + 4) + 8 * L
  rw [mul_add, add_mul]
  omega

/-- **Lemma 6, Regime 2 (`k + 1 <= a`):**
`2 * (e(A, O) + e(B, O)) <= 2 * b * (d + 4) + L`. -/
theorem asym_dfly_cross_hi_a {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 30 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 50) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA_lo : k + 1 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    2 * (∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card +
         ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj v (f x))).card) ≤
      2 * B.card * (d + 4) + (2 * k + 1 + d) := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  rcases hd_ev with ⟨d2, hd_eq⟩
  have hLodd : Odd L := ⟨k + d2, by omega⟩
  let g : ℕ := d2 + 1
  have h2g : 2 * g = d + 2 := by omega
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let NZ : V → Finset (Fin L) := fun u => Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
  have hNZ_card : ∀ u, (NZ u).card = degO u := by
    intro u
    refine Finset.card_bij (fun z _ => dbl z) ?_ ?_ ?_
    · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · intro a _ b _ h; exact hdbl_bij.1 h
    · intro x hx
      obtain ⟨z, rfl⟩ := hdbl_bij.2 x
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  let gf : Fin L := ⟨g, by omega⟩
  have hno_g : ∀ w ∈ S, Disjoint (NZ w) ((NZ w).image (· + gf)) := by
    intro w hwS
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz2
    have h1 : G.Adj w (f (dbl z0)) := (Finset.mem_filter.mp hz0).2
    have h2 : G.Adj w (f (dbl (z0 + gf))) := (Finset.mem_filter.mp hz1).2
    have hdbl_g : dbl (z0 + gf) = dbl z0 + ⟨d + 2, by omega⟩ := by
      have h := doubling_add_mk z0 g (by omega : 2 * g < L)
      have hfg : (⟨d + 2, by omega⟩ : Fin L) = ⟨2 * g, by omega⟩ := Fin.ext (by simp [h2g])
      rw [hfg]; exact h
    rw [hdbl_g] at h2
    exact single_no_gap_d2 (by omega) hd_lo hno hfinj hcyc (hdisjO w hwS) h1 h2
  have hdeg_half : ∀ w ∈ S, 2 * degO w ≤ L := by
    intro w hwS
    have h := Finset.card_le_univ (NZ w ∪ (NZ w).image (· + gf))
    rw [Finset.card_union_of_disjoint (hno_g w hwS),
        Finset.card_image_of_injective _ (add_left_injective gf),
        hNZ_card, Fintype.card_fin] at h
    omega
  -- Same-side pair bound: if u != v on the same side BOTH have degO > 0, then degO v <= g + 1 = d2 + 2!
  have hsame_cap : ∀ (W : Finset V), W ⊆ S →
      (∀ u v : ↑S, u.val ∈ W → v.val ∈ W → u ≠ v →
        ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      ∀ u ∈ W, ∀ v ∈ W, u ≠ v → 0 < degO u → degO v ≤ d2 + 2 := by
    intro W hWS hWpaths u huW v hvW huv hupos
    have huS := hWS huW; have hvS := hWS hvW
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by rw [hNZ_card]; exact hupos)
    have hforb : ∀ z ∈ NZ v, (z - z0 + gf).val < 2 * g + 1 := by
      intro z hz
      by_contra hge
      push Not at hge
      -- Let t = (z - z0).val; then g + 1 <= t <= L - g - 1!
      have ht_lo : g + 1 ≤ (z - z0).val ∧ (z - z0).val ≤ L - g - 1 := by
        have hv1 := (z - z0).isLt
        have hadd : (z - z0 + gf).val = ((z - z0).val + g) % L := Fin.val_add _ _
        rw [hadd] at hge
        by_cases hlt : (z - z0).val + g < L
        · rw [Nat.mod_eq_of_lt hlt] at hge; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hge; omega
      by_cases hhalf : (z - z0).val ≤ g + (k - 1)
      · let j := (z - z0).val - g
        have h2gj : 2 * (g + j) < L := by dsimp only [L, g, j]; omega
        have hjeq : z = z0 + ⟨g + j, by omega⟩ := by
          have hsub : z - z0 = ⟨g + j, by omega⟩ := Fin.ext (by simp [j]; omega)
          exact eq_add_of_sub_eq' hsub
        have hdbl_eq : dbl z = dbl z0 + ⟨2 * (g + j), h2gj⟩ := by
          have h := doubling_add_mk z0 (g + j) h2gj
          rw [← hjeq] at h; exact h
        have hpath := hWpaths ⟨u, huS⟩ ⟨v, hvS⟩ huW hvW (fun h => huv (congrArg Subtype.val h))
          (2 * j) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hz).2)
      · -- Symmetric direction: z0 - z has value L - (z - z0).val ∈ [g + 1, g + k - 1]!
        have hrev : (z0 - z).val = L - (z - z0).val := by
          have h1 : (z - z0) + (z0 - z) = 0 := by abel
          have h2 := congrArg Fin.val h1
          rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
          have := (z - z0).isLt; have := (z0 - z).isLt
          by_cases hlt : (z - z0).val + (z0 - z).val < L
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        let j := (z0 - z).val - g
        have h2gj : 2 * (g + j) < L := by dsimp only [L, g, j]; omega
        have hjeq : z0 = z + ⟨g + j, by omega⟩ := by
          have hsub : z0 - z = ⟨g + j, by omega⟩ := Fin.ext (by simp [j]; omega)
          exact eq_add_of_sub_eq' hsub
        have hdbl_eq : dbl z0 = dbl z + ⟨2 * (g + j), h2gj⟩ := by
          have h := doubling_add_mk z (g + j) h2gj
          rw [← hjeq] at h; exact h
        have hpath := hWpaths ⟨v, hvS⟩ ⟨u, huS⟩ hvW huW (fun h => huv (congrArg Subtype.val h).symm)
          (2 * j) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz0).2)
    -- Map NZ v ∪ (NZ v + g) into [0, 3*g + 1)? Even better: map NZ v into Fin (2 * g + 1) and pair i with i + g!
    let M : Finset ℕ := (NZ v).image (fun z => (z - z0 + gf).val)
    have hM_card : M.card = degO v := by
      rw [← hNZ_card, Finset.card_image_of_injective]
      intro a b hab
      have h1 : a - z0 + gf = b - z0 + gf := Fin.ext hab
      have h2 := add_right_cancel h1
      exact sub_left_inj.mp h2
    have hM_sub : M ⊆ Finset.range (2 * g + 1) := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_range.mpr (hforb z hz)
    have hM_nog : ∀ t ∈ M, t + g ∉ M := by
      intro t ht htg
      obtain ⟨z1, hz1, ht1⟩ := Finset.mem_image.mp ht
      obtain ⟨z2, hz2, ht2⟩ := Finset.mem_image.mp htg
      have hlt1 := hforb z1 hz1
      have hlt2 := hforb z2 hz2
      have hfeq : z2 - z0 + gf = (z1 - z0 + gf) + gf := by
        apply Fin.ext; rw [ht2, Fin.val_add, ht1]; change t + g = (t + g) % L
        exact (Nat.mod_eq_of_lt (by omega)).symm
      have hz2eq : z2 = z1 + gf := by
        have := add_right_cancel hfeq
        have hsub : z2 - z0 = (z1 + gf) - z0 := by
          calc z2 - z0 = (z1 - z0) + gf := this
            _ = (z1 + gf) - z0 := by abel
        exact sub_left_inj.mp hsub
      exact Finset.disjoint_left.mp (hno_g v hvS) hz2 (Finset.mem_image.mpr ⟨z1, hz1, hz2eq.symm⟩)
    -- Disjoint union M ⊔ (M + g) ⊆ range (3 * g + 1)? Wait: M ⊆ range (2*g + 1) and M + g has elements up to 3*g!
    -- Even better: split M into M_lo = M ∩ range g and M_hi = M \ range g!
    -- Actually M_lo + g ⊆ [g, 2*g) is disjoint from M_hi ∩ [g, 2*g), so |M ∩ range (2*g)| <= g, plus {2*g} <= 1 => |M| <= g + 1!
    let M0 := M.filter (fun t => t < g)
    let M1 := M.filter (fun t => g ≤ t ∧ t < 2 * g)
    let M2 := M.filter (fun t => t = 2 * g)
    have hM_part : M.card ≤ M0.card + M1.card + M2.card := by
      have hsub : M ⊆ (M0 ∪ M1) ∪ M2 := by
        intro t ht
        have hlt := Finset.mem_range.mp (hM_sub ht)
        by_cases h1 : t < g
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h1⟩))
        · by_cases h2 : t < 2 * g
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, by omega, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, by omega⟩)
      calc M.card ≤ ((M0 ∪ M1) ∪ M2).card := Finset.card_le_card hsub
        _ ≤ (M0 ∪ M1).card + M2.card := Finset.card_union_le _ _
        _ ≤ M0.card + M1.card + M2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have h01 : M0.card + M1.card ≤ g := by
      have hdisj01 : Disjoint (M0.image (· + g)) M1 := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy1
        exact hM_nog t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hy2).1
      have hsub01 : M0.image (· + g) ∪ M1 ⊆ Finset.Ico g (2 * g) := by
        intro y hy
        rcases Finset.mem_union.mp hy with h | h
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
          have := (Finset.mem_filter.mp ht).2; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · have := (Finset.mem_filter.mp h).2; exact Finset.mem_Ico.mpr this
      have hc := Finset.card_le_card hsub01
      rw [Finset.card_union_of_disjoint hdisj01, Finset.card_image_of_injective _ (add_left_injective g),
          Nat.card_Ico] at hc
      omega
    have hM2_le : M2.card ≤ 1 := by
      have hsub2 : M2 ⊆ {2 * g} := fun t ht => Finset.mem_singleton.mpr (Finset.mem_filter.mp ht).2
      exact le_trans (Finset.card_le_card hsub2) (by simp)
    omega
  -- Opposite-side cap: if u ∈ A and v ∈ B BOTH have degO > 0, then degO u <= d + 5 and degO v <= d + 5!
  have hopp_cap : ∀ u ∈ A, ∀ v ∈ B, 0 < degO u → degO v ≤ d + 5 := by
    intro u huA v hvB hupos
    have huS := Finset.mem_union_left B huA
    have hvS := Finset.mem_union_right A hvB
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by rw [hNZ_card]; exact hupos)
    have hforb : ∀ z ∈ NZ v, (z - z0).val = 0 ∨ (k - 1 ≤ (z - z0).val ∧ (z - z0).val ≤ L - k + 1) := by
      intro z hz
      by_contra hbad
      push Not at hbad
      have hne0 : (z - z0).val ≠ 0 := hbad.1
      have hlt_L := (z - z0).isLt
      by_cases hlo : (z - z0).val ≤ k - 2
      · let m := (z - z0).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z = z0 + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z0 = dbl z + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z = dbl z0 + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z0 m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.2 ⟨v, hvS⟩ ⟨u, huS⟩ hvB huA
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz0).2)
      · have hhi : L - (k - 2) ≤ (z - z0).val := by have := hbad.2; omega
        have hrev : (z0 - z).val = L - (z - z0).val := by
          have h1 : (z - z0) + (z0 - z) = 0 := by abel
          have h2 := congrArg Fin.val h1
          rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
          have := (z0 - z).isLt
          by_cases hlt : (z - z0).val + (z0 - z).val < L
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        let m := (z0 - z).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z0 = z + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z = dbl z0 + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z0 = dbl z + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.1 ⟨u, huS⟩ ⟨v, hvS⟩ huA hvB
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hz).2)
    have hsub : (NZ v).image (fun z => (z - z0).val) ⊆ insert 0 (Finset.Icc (k - 1) (L - k + 1)) := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      rcases hforb z hz with h0 | hI
      · exact Finset.mem_insert_self 0 _ |> fun h => h0.symm ▸ h
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr hI)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hcard
    · rw [hNZ_card] at hcard
      have hcard2 := Finset.card_insert_le 0 (Finset.Icc (k - 1) (L - k + 1))
      rw [Nat.card_Icc] at hcard2
      omega
    · intro a b hab; exact sub_left_inj.mp (Fin.ext hab)
  have hopp_cap' : ∀ u ∈ A, ∀ v ∈ B, 0 < degO v → degO u ≤ d + 5 := by
    intro u huA v hvB hvpos
    have huS := Finset.mem_union_left B huA
    have hvS := Finset.mem_union_right A hvB
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by rw [hNZ_card]; exact hvpos)
    have hforb : ∀ z ∈ NZ u, (z - z0).val = 0 ∨ (k - 1 ≤ (z - z0).val ∧ (z - z0).val ≤ L - k + 1) := by
      intro z hz
      by_contra hbad
      push Not at hbad
      have hne0 : (z - z0).val ≠ 0 := hbad.1
      have hlt_L := (z - z0).isLt
      by_cases hlo : (z - z0).val ≤ k - 2
      · let m := (z - z0).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z = z0 + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z0 = dbl z + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z = dbl z0 + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z0 m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.1 ⟨u, huS⟩ ⟨v, hvS⟩ huA hvB
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz0).2)
      · have hhi : L - (k - 2) ≤ (z - z0).val := by have := hbad.2; omega
        have hrev : (z0 - z).val = L - (z - z0).val := by
          have h1 : (z - z0) + (z0 - z) = 0 := by abel
          have h2 := congrArg Fin.val h1
          rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
          have := (z0 - z).isLt
          by_cases hlt : (z - z0).val + (z0 - z).val < L
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        let m := (z0 - z).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z0 = z + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z = dbl z0 + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z0 = dbl z + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.2 ⟨v, hvS⟩ ⟨u, huS⟩ hvB huA
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hz).2)
    have hsub : (NZ u).image (fun z => (z - z0).val) ⊆ insert 0 (Finset.Icc (k - 1) (L - k + 1)) := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      rcases hforb z hz with h0 | hI
      · exact Finset.mem_insert_self 0 _ |> fun h => h0.symm ▸ h
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr hI)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hcard
    · rw [hNZ_card] at hcard
      have hcard2 := Finset.card_insert_le 0 (Finset.Icc (k - 1) (L - k + 1))
      rw [Nat.card_Icc] at hcard2
      omega
    · intro a b hab; exact sub_left_inj.mp (Fin.ext hab)
  -- Now split on |A_pos| >= 2 and |B_pos| >= 2!
  let Apos := A.filter (fun u => 0 < degO u)
  let Bpos := B.filter (fun v => 0 < degO v)
  have hsumA : ∑ u ∈ A, degO u = ∑ u ∈ Apos, degO u := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun u _ => ?_); split_ifs <;> omega
  have hsumB : ∑ v ∈ B, degO v = ∑ v ∈ Bpos, degO v := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun v _ => ?_); split_ifs <;> omega
  change 2 * (∑ u ∈ A, degO u + ∑ v ∈ B, degO v) ≤ 2 * B.card * (d + 4) + L
  rw [hsumA, hsumB]
  have hA2_bd : 2 ≤ Apos.card → ∑ u ∈ Apos, degO u ≤ A.card * (d2 + 2) := by
    intro h2
    calc ∑ u ∈ Apos, degO u ≤ ∑ _u ∈ Apos, (d2 + 2) := Finset.sum_le_sum (fun u hu => by
            have huA := (Finset.mem_filter.mp hu).1
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega : 0 < (Apos.erase u).card)
            have hwne := (Finset.mem_erase.mp hw).1
            have hwP := Finset.mem_filter.mp (Finset.mem_erase.mp hw).2
            exact hsame_cap A Finset.subset_union_left hpaths.1 w hwP.1 u huA hwne hwP.2)
      _ = Apos.card * (d2 + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ A.card * (d2 + 2) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hB2_bd : 2 ≤ Bpos.card → ∑ v ∈ Bpos, degO v ≤ B.card * (d2 + 2) := by
    intro h2
    calc ∑ v ∈ Bpos, degO v ≤ ∑ _v ∈ Bpos, (d2 + 2) := Finset.sum_le_sum (fun v hv => by
            have hvB := (Finset.mem_filter.mp hv).1
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega : 0 < (Bpos.erase v).card)
            have hwne := (Finset.mem_erase.mp hw).1
            have hwP := Finset.mem_filter.mp (Finset.mem_erase.mp hw).2
            exact hsame_cap B Finset.subset_union_right hpaths.2.1 w hwP.1 v hvB hwne hwP.2)
      _ = Bpos.card * (d2 + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ B.card * (d2 + 2) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hA1_bd : Apos.card ≤ 1 → 2 * ∑ u ∈ Apos, degO u ≤ L := by
    intro h1
    by_cases h0 : Apos.card = 0
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; omega
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : Apos.card = 1)
      have huA : u ∈ A := (Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)).1
      rw [hu, Finset.sum_singleton]
      exact hdeg_half u (Finset.mem_union_left B huA)
  have hB1_bd : Bpos.card ≤ 1 → 2 * ∑ v ∈ Bpos, degO v ≤ L := by
    intro h1
    by_cases h0 : Bpos.card = 0
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; omega
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : Bpos.card = 1)
      have hvB : v ∈ B := (Finset.mem_filter.mp (hv ▸ Finset.mem_singleton_self v)).1
      rw [hv, Finset.sum_singleton]
      exact hdeg_half v (Finset.mem_union_right A hvB)
  by_cases hA2 : 2 ≤ Apos.card <;> by_cases hB2 : 2 ≤ Bpos.card
  · have h1 := hA2_bd hA2; have h2 := hB2_bd hB2
    have hABmul : A.card * (d2 + 2) ≤ B.card * (d2 + 2) := Nat.mul_le_mul_right _ hAB
    have hmul4 : 2 * (B.card * (d2 + 2) + B.card * (d2 + 2)) = 2 * B.card * (d + 4) := by
      have : 4 * (d2 + 2) = 2 * (d + 4) := by omega
      nlinarith
    omega
  · have h1 := hA2_bd hA2; have h2 := hB1_bd (by omega)
    have hABmul : A.card * (d2 + 2) ≤ B.card * (d2 + 2) := Nat.mul_le_mul_right _ hAB
    have hmul : 2 * (B.card * (d2 + 2)) ≤ 2 * B.card * (d + 4) := by nlinarith
    omega
  · have h1 := hA1_bd (by omega); have h2 := hB2_bd hB2
    have hmul : 2 * (B.card * (d2 + 2)) ≤ 2 * B.card * (d + 4) := by nlinarith
    omega
  · -- Both Apos.card <= 1 and Bpos.card <= 1!
    by_cases hA0 : Apos.card = 0
    · rw [Finset.card_eq_zero.mp hA0, Finset.sum_empty, zero_add]
      have := hB1_bd (by omega); omega
    · by_cases hB0 : Bpos.card = 0
      · rw [Finset.card_eq_zero.mp hB0, Finset.sum_empty, add_zero]
        have := hA1_bd (by omega); omega
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : Apos.card = 1)
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : Bpos.card = 1)
        have huP := Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)
        have hvP := Finset.mem_filter.mp (hv ▸ Finset.mem_singleton_self v)
        have hdu := hopp_cap' u huP.1 v hvP.1 hvP.2
        have hdv := hopp_cap u huP.1 v hvP.1 huP.2
        rw [hu, hv, Finset.sum_singleton, Finset.sum_singleton]
        nlinarith

/-- **Sliding-Window Interval-Avoidance Bound on `Fin L`:**
If `W ⊆ Fin L` avoids all forward shifts `r ∈ [p, q]` (`1 ≤ p ≤ q`, `q + 1 ≤ L`),
then `(q + 1) * W.card ≤ p * L`. -/
private lemma card_avoid_interval_le {L p q : ℕ} [NeZero L]
    (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q + 1 ≤ L)
    (W : Finset (Fin L))
    (hforb : ∀ x ∈ W, ∀ y ∈ W, ∀ r : ℕ, p ≤ r → ∀ hr : r ≤ q, y ≠ x + ⟨r, by omega⟩) :
    (q + 1) * W.card ≤ p * L := by
  let P := ((Finset.univ : Finset (Fin L)) ×ˢ W).filter (fun sw => (sw.2 - sw.1).val < q + 1)
  have hL : P.card = (q + 1) * W.card := by
    have hsum : P.card = ∑ w ∈ W, ((Finset.univ : Finset (Fin L)).filter (fun s => (w - s).val < q + 1)).card := by
      simp only [P, Finset.card_filter, Finset.sum_product_right]
    rw [hsum]
    have hconst : ∀ w ∈ W, ((Finset.univ : Finset (Fin L)).filter (fun s => (w - s).val < q + 1)).card = q + 1 := by
      intro w _
      conv_rhs => rw [← Finset.card_range (q + 1)]
      symm
      refine Finset.card_bij (fun t ht => w - ⟨t, by have := Finset.mem_range.mp ht; omega⟩) ?_ ?_ ?_
      · intro t ht
        have ht' : t < q + 1 := Finset.mem_range.mp ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hsub : w - (w - ⟨t, by omega⟩) = ⟨t, by omega⟩ := by abel
        rw [hsub]; exact ht'
      · intro a ha b hb hab
        have h1 : (⟨a, by have := Finset.mem_range.mp ha; omega⟩ : Fin L) =
            ⟨b, by have := Finset.mem_range.mp hb; omega⟩ := sub_right_inj.mp hab
        exact congrArg Fin.val h1
      · intro s hs
        have hlt := (Finset.mem_filter.mp hs).2
        refine ⟨(w - s).val, Finset.mem_range.mpr hlt, ?_⟩
        have hws : (⟨(w - s).val, by omega⟩ : Fin L) = w - s := Fin.ext rfl
        rw [hws]; abel
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hU : P.card ≤ p * L := by
    have hsum : P.card = ∑ s : Fin L, (W.filter (fun w => (w - s).val < q + 1)).card := by
      simp only [P, Finset.card_filter, Finset.sum_product]
    rw [hsum]
    calc ∑ s : Fin L, (W.filter (fun w => (w - s).val < q + 1)).card
        ≤ ∑ _s : Fin L, p := by
          apply Finset.sum_le_sum
          intro s _
          let T := W.filter (fun w => (w - s).val < q + 1)
          change T.card ≤ p
          by_cases hne : T.Nonempty
          · obtain ⟨w0, hw0T, hw0_min⟩ := Finset.exists_min_image T (fun w => (w - s).val) hne
            have hw0W : w0 ∈ W := (Finset.mem_filter.mp hw0T).1
            have hw0_lt : (w0 - s).val < q + 1 := (Finset.mem_filter.mp hw0T).2
            have hinj : Set.InjOn (fun w : Fin L => (w - s).val - (w0 - s).val) (T : Set (Fin L)) := by
              intro a ha b hb hab
              have ha_ge : (w0 - s).val ≤ (a - s).val := hw0_min a ha
              have hb_ge : (w0 - s).val ≤ (b - s).val := hw0_min b hb
              have hv : (a - s).val = (b - s).val := by dsimp only at hab; omega
              exact sub_left_inj.mp (Fin.ext hv)
            have hmaps : Set.MapsTo (fun w : Fin L => (w - s).val - (w0 - s).val) (T : Set (Fin L))
                (Finset.range p : Set ℕ) := by
              intro w hw
              have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
              have hw_lt : (w - s).val < q + 1 := (Finset.mem_filter.mp hw).2
              have hw_ge : (w0 - s).val ≤ (w - s).val := hw0_min w hw
              simp only [Finset.mem_coe, Finset.mem_range]
              by_contra hge
              let r := (w - s).val - (w0 - s).val
              have hr_lo : p ≤ r := by omega
              have hr_hi : r ≤ q := by omega
              have hweq : w = w0 + ⟨r, by omega⟩ := by
                have hws : w - s = (w0 - s) + ⟨r, by omega⟩ := by
                  apply Fin.ext
                  rw [Fin.val_add]
                  dsimp only [r]
                  rw [Nat.mod_eq_of_lt (by omega)]
                  omega
                calc w = (w - s) + s := (sub_add_cancel w s).symm
                  _ = ((w0 - s) + ⟨r, by omega⟩) + s := by rw [hws]
                  _ = ((w0 - s) + s) + ⟨r, by omega⟩ := by abel
                  _ = w0 + ⟨r, by omega⟩ := by rw [sub_add_cancel]
              exact hforb w0 hw0W w hwW r hr_lo hr_hi hweq
            have hle := Finset.card_le_card_of_injOn _ hmaps hinj
            rw [Finset.card_range] at hle; exact hle
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      _ = p * L := by simp [mul_comm]
  omega

/-- **Sliding-Window Subthreshold AsymDFLY Bound (`2 <= a <= k`):**
`(d / 2 + a + 1) * (e(A, O) + e(B, O)) ≤ (a + b) * (d / 2 + 2) * L + 2 * (d / 2 + a + 1) * L`. -/
theorem asym_dfly_cross_win {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA_lo : 3 ≤ A.card) (hA_hi : A.card ≤ k) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    (d / 2 + A.card + 1) *
      (∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card +
       ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj v (f x))).card) ≤
      (A.card + B.card) * (d / 2 + 2) * (2 * k + 1 + d) +
      2 * (d / 2 + A.card + 1) * (2 * k + 1 + d) := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  rcases hd_ev with ⟨d2, hd_eq⟩
  have hLodd : Odd L := ⟨k + d2, by omega⟩
  let g : ℕ := d2 + 1
  have h2g : 2 * g = d + 2 := by omega
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  have hside : ∀ (W : Finset V), W ⊆ S →
      (∀ u v : ↑S, u.val ∈ W → v.val ∈ W → u ≠ v →
        ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (d2 + A.card + 1) * ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card ≤
        W.card * (d2 + 2) * L + (d2 + A.card + 1) * L := by
    intro W hWS hWpaths
    let degW : Fin L → ℕ := fun z => (W.filter (fun u => G.Adj u (f (dbl z)))).card
    have hsum_eq : ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
        ∑ z : Fin L, degW z := by
      have h1 : ∀ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
          (Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))).card := by
        intro u _
        symm
        refine Finset.card_bij (fun z _ => dbl z) ?_ ?_ ?_
        · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        · intro a _ b _ h; exact hdbl_bij.1 h
        · intro x hx
          obtain ⟨z, rfl⟩ := hdbl_bij.2 x
          exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      rw [Finset.sum_congr rfl h1]
      simp only [degW, Finset.card_filter]
      exact Finset.sum_comm
    let Heavy := (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW z)
    have hHeavy_le : (d2 + A.card + 1) * Heavy.card ≤ (d2 + 2) * L := by
      refine card_avoid_interval_le (p := d2 + 2) (q := d2 + A.card) (by omega) (by omega) (by omega) Heavy ?_
      intro z1 hz1 z2 hz2 r hr_lo hr_hi hzeq
      have h1_ge : 2 ≤ (W.filter (fun u => G.Adj u (f (dbl z1)))).card := (Finset.mem_filter.mp hz1).2
      have h2_ge : 2 ≤ (W.filter (fun u => G.Adj u (f (dbl z2)))).card := (Finset.mem_filter.mp hz2).2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (fun u => G.Adj u (f (dbl z1)))).card)
      have huW : u ∈ W := (Finset.mem_filter.mp hu).1
      have hu_adj : G.Adj u (f (dbl z1)) := (Finset.mem_filter.mp hu).2
      have her_pos : 0 < ((W.filter (fun v => G.Adj v (f (dbl z2)))).erase u).card := by
        have := Finset.card_erase_le (s := W.filter (fun v => G.Adj v (f (dbl z2)))) (a := u)
        by_cases hmem : u ∈ W.filter (fun v => G.Adj v (f (dbl z2)))
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp her_pos
      have huv : v ≠ u := (Finset.mem_erase.mp hv).1
      have hv_f := Finset.mem_filter.mp (Finset.mem_erase.mp hv).2
      have hvW : v ∈ W := hv_f.1
      have hv_adj : G.Adj v (f (dbl z2)) := hv_f.2
      let j := r - g
      have h2r_lt : 2 * r < L := by dsimp only [L, g]; omega
      have hdbl_eq : dbl z2 = dbl z1 + ⟨2 * r, h2r_lt⟩ := by
        rw [hzeq]; exact doubling_add_mk z1 r h2r_lt
      have hpath := hWpaths ⟨u, hWS huW⟩ ⟨v, hWS hvW⟩ huW hvW (fun h => huv (congrArg Subtype.val h).symm)
        (2 * j) (by dsimp only [j, g]; omega) (by dsimp only [j, g]; omega) (by omega)
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega)
        (by dsimp only [L, j, g]; omega) hfinj hcyc hdisjO hpath hdbl_eq hu_adj hv_adj)
    have hsum_le : ∑ z : Fin L, degW z ≤ Heavy.card * W.card + L := by
      calc ∑ z : Fin L, degW z
          ≤ ∑ z : Fin L, (if z ∈ Heavy then W.card else 1) := by
            apply Finset.sum_le_sum
            intro z _
            split_ifs with hz
            · exact Finset.card_filter_le _ _
            · have : ¬ (2 ≤ degW z) := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              omega
        _ ≤ ∑ z : Fin L, ((if z ∈ Heavy then W.card else 0) + 1) := by
            apply Finset.sum_le_sum; intro z _; split_ifs <;> omega
        _ = (∑ z : Fin L, if z ∈ Heavy then W.card else 0) + L := by
            rw [Finset.sum_add_distrib]; simp
        _ = Heavy.card * W.card + L := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    rw [hsum_eq]
    have hmul : (d2 + A.card + 1) * (Heavy.card * W.card) ≤ (d2 + 2) * L * W.card := by
      have := Nat.mul_le_mul_right W.card hHeavy_le
      linarith
    have hmul2 : (d2 + A.card + 1) * (Heavy.card * W.card + L) ≤ W.card * (d2 + 2) * L + (d2 + A.card + 1) * L := by
      nlinarith
    exact le_trans (Nat.mul_le_mul_left _ hsum_le) hmul2
  have hA := hside A Finset.subset_union_left (fun u v hu hv hne l hl1 hl2 hlev =>
    hpaths.1 u v hu hv hne l hl1 hl2 hlev)
  have hB := hside B Finset.subset_union_right (fun u v hu hv hne l hl1 hl2 hlev =>
    hpaths.2.1 u v hu hv hne l hl1 hl2 hlev)
  have hd2_eq : d / 2 = d2 := by omega
  rw [hd2_eq]
  change (d2 + A.card + 1) * (∑ u ∈ A, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card +
      ∑ v ∈ B, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card) ≤
    (A.card + B.card) * (d2 + 2) * L + 2 * (d2 + A.card + 1) * L
  linarith

end OddShiftDFLY

namespace OddProof1B

open SimpleGraph Finset


private lemma copy_univ_iff_local {V : Type*} {G : SimpleGraph V} {L : ℕ} :
    SimpleGraph.cycleGraph L ⊑ G.induce (Set.univ : Set V) ↔ SimpleGraph.cycleGraph L ⊑ G := by
  constructor
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => (c x).val, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (Subtype.ext h)⟩⟩
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => ⟨c x, Set.mem_univ _⟩, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (congrArg Subtype.val h)⟩⟩

private def fin_emb_cast {V : Type*} {L L' : ℕ} (h : L = L') (f : Fin L ↪ V) : Fin L' ↪ V :=
  ⟨fun i => f ⟨i.val, h ▸ i.isLt⟩, fun a b hab => Fin.ext (congrArg (Fin.val : Fin L → ℕ) (f.injective hab))⟩


private lemma poly_r1B_no_dfly (k d1 V : ℤ) (hk : 80 ≤ k)
    (hd1_lo : 14 ≤ d1) (hd1_hi : d1 ≤ 50) (_hV0 : 0 ≤ V)
    (hsum : (2 * k + 1 + d1) + V ≤ 8 * k + 1) :
    let L1 := 2 * k + 1 + d1
    5 * (L1 * L1 + L1 + 6 + 36 * k) + 6 * V * L1 <
    5 * (16 * k * k + 2 * k + 6 * k * L1) := by
  dsimp only; nlinarith

private lemma poly_r1B_yes_dfly_hi (k d1 V a b : ℤ) (hk : 80 ≤ k)
    (hd1_lo : 14 ≤ d1) (hd1_hi : d1 ≤ 50)
    (ha_lo : k + 1 ≤ a) (hab : a ≤ b) (hb_hi : b ≤ 3 * k + 1)
    (habV : a + b ≤ V) (hsum : (2 * k + 1 + d1) + V ≤ 8 * k + 1) :
    let L1 := 2 * k + 1 + d1
    20 * (L1 * L1 + L1 + 6 + 3 * a * b + 3 * V + 6 * b * (d1 + 4) + 3 * L1)
      + 15 * V * V + 24 * (V - a - b) * L1 <
    20 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) := by
  dsimp only
  have hV_hi : V ≤ 6 * k - d1 := by omega
  have h1 : 0 ≤ (3 * k + 1 - b) * (3 * k + 1 - a) := by nlinarith
  have h2 : 0 ≤ (a - (k + 1)) * (b - (k + 1)) := by nlinarith
  have h3 : 4 * a * b ≤ (a + b) * (a + b) := by nlinarith [sq_nonneg (a - b)]
  have h4 : (a + b) * (a + b) ≤ V * V := by nlinarith
  nlinarith [sq_nonneg (V - 6 * k), sq_nonneg (a + b - 2 * k)]

private lemma poly_r1B_yes_dfly_lo (k d1 V a b : ℤ) (hk : 80 ≤ k)
    (hd1_lo : 14 ≤ d1) (hd1_hi : d1 ≤ 50)
    (ha_lo : k + 1 ≤ a) (hab : a ≤ b) (hb_hi : b ≤ 3 * k + 1)
    (habV : a + b ≤ V) (hsum : (2 * k + 1 + d1) + V ≤ 8 * k + 1) :
    let L1 := 2 * k + 1 + d1
    20 * (L1 * L1 + L1 + 6 + 3 * a * b + 3 * V + 6 * b * (d1 + 4) + 3 * L1)
      + 15 * (a + b) * (a + b) + 24 * (V - a - b) * L1 <
    20 * (16 * k * k + 2 * k + 6 * k * (L1 + a + b)) := by
  dsimp only
  have h1 : 4 * a * b ≤ (a + b) * (a + b) := by nlinarith [sq_nonneg (a - b)]
  have h2 : 0 ≤ (a + b - 2 * k) * (6 * k + 2 - (a + b)) := by nlinarith
  nlinarith [sq_nonneg (a + b - 6 * k)]

lemma solve_1B : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n m hn hodd hm_lo hm_hi hvz G _ hind hno L1 hne1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1 hrem
  classical
  rcases hodd with ⟨k, rfl⟩
  have hk : 80 ≤ k := by omega
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv]
  let d1 := L1 - (2 * k + 1)
  have hd1_lo : 14 ≤ d1 := by dsimp only [d1]; omega
  have hd1_hi : d1 ≤ 50 := by dsimp only [d1]; omega
  have hd1_ev : Even d1 := by
    rcases hL1_odd with ⟨j, hj⟩; exact ⟨j - k, by dsimp only [d1]; omega⟩
  have hL1_eq : L1 = 2 * k + 1 + d1 := by dsimp only [d1]; omega
  let C1 : Finset (Fin m) := Finset.univ.image f1
  let S : Finset (Fin m) := Finset.univ.filter (fun v => v ∉ Set.range f1)
  have hdisj : Disjoint C1 S := by
    rw [Finset.disjoint_left]; intro v hv1 hvS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
    exact (Finset.mem_filter.mp hvS).2 ⟨i, rfl⟩
  have hcov : C1 ∪ S = Finset.univ := by
    ext v; simp only [C1, S, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_range, iff_true]
    exact em _
  have hC1c : C1.card = L1 := by
    rw [Finset.card_image_of_injective _ f1.injective, Finset.card_univ, Fintype.card_fin]
  have hSc : S.card = m - L1 := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hcov, Finset.card_univ, Fintype.card_fin, hC1c] at hu; omega
  have hpart := OddEdgeSplit.card_edgeFinset_partition2 G hdisj hcov
  rw [OddEdgeSplit.crossEdges_symm G C1 S] at hpart
  set V := S.card
  set eC1 := (G.induce (C1 : Set (Fin m))).edgeFinset.card
  set eS := (G.induce (S : Set (Fin m))).edgeFinset.card
  set cr := OddEdgeSplit.crossEdges G S C1
  suffices hgoal : 6 * (eC1 + eS + cr) < 16 * k * k + 2 * k + 6 * k * (L1 + V) by
    have h1 : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by omega
    have h2 : 4 * (2 * k + 1) - 4 = 8 * k := by omega
    have h3 : L1 + V = m := by omega
    rw [h1, h2, hpart]
    zify [show m ≤ 8 * k + 1 by omega] at hgoal ⊢
    have h3z : (L1 : ℤ) + (V : ℤ) = (m : ℤ) := by exact_mod_cast h3
    nlinarith
  have hno_univ : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L1 → ¬ (cycleGraph L' ⊑ G.induce (Set.univ : Set (Fin m))) :=
    fun L' ho hlo hlt hc => hmin1 L' hlo hlt ho (copy_univ_iff_local.mp hc)
  have hno_pred : ¬ (cycleGraph (L1 - 2) ⊑ G.induce (Set.univ : Set (Fin m))) := by
    refine hno_univ (L1 - 2) ?_ (by omega) (by omega)
    rcases hL1_odd with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩
  have heC1 : 6 * eC1 ≤ L1 * L1 + L1 + 6 := by
    have h1 := @OddCycleLibD1.thm_d1_chord_bound _ G _ Set.univ L1 hne1 hL1_odd (by omega) f1
      (fun _ => Set.mem_univ _) hf1 hno_pred
    have h2 := OddEdgeSplit.twice_induce_image_edges_eq_pairs G f1
    change 2 * eC1 = _ at h2; omega
  have hdeg_cap : ∀ u ∈ S, 5 * (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ L1 := by
    intro u hu
    have hout : ∀ j : Fin L1, f1 j ≠ u := fun j hj => (Finset.mem_filter.mp hu).2 ⟨j, hj⟩
    have hd_mod : d1 % 2 = 0 := by rcases hd1_ev with ⟨q, hq⟩; omega
    have hbd := (@OddCycleLibC1.external_deg_bound _ G _ Set.univ k d1 L1 hne1
      (by omega) hd_mod (by omega) hL1_eq f1 (fun _ => Set.mem_univ _) hf1 hno_univ u (Set.mem_univ _) hout).2
    have h20 : 20 * (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ 4 * L1 :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hbd
    omega
  -- Apply OddCaseA.c_odd_free_dfly_1B to G.induce S!
  have hV_pos : 1 ≤ V := by omega
  have hV_hi : V ≤ 6 * k - 14 := by omega
  have hvz' : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ V → ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
      (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
      (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ k := by
    intro r hr1 hr2 H _ hc hnb hnoH
    simpa [hdiv] using hvz r hr1 (by omega) H hc hnb hnoH
  have hindS : ∀ T : Finset ↑(S : Set (Fin m)), (∀ u ∈ T, ∀ v ∈ T, ¬ (G.induce (S : Set (Fin m))).Adj u v) → T.card ≤ 3 * k + 1 := by
    intro T hT
    have := hind (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
      intro u hu v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
      exact hT a ha b hb)
    simp only [Finset.card_map] at this; omega
  have hnoS : ∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ G.induce (S : Set (Fin m))) := by
    intro L hL ho ⟨c⟩
    have hsub : (S : Set (Fin m)) = {v | v ∉ Set.range f1} := by ext v; simp [S]
    refine hrem L hL ho ⟨⟨⟨fun i => ⟨(c i).val, hsub ▸ (c i).2⟩, fun h => c.toHom.map_rel' h⟩,
      fun _ _ h => c.injective (Subtype.ext (congrArg (Subtype.val : ↑{v : Fin m | v ∉ Set.range f1} → Fin m) h))⟩⟩
  rcases OddCaseA.c_odd_free_dfly_1B (by omega) hV_hi hvz' V (G.induce (S : Set (Fin m))) (Fintype.card_coe S) hV_pos (le_refl V) hindS hnoS with
    hno_core | ⟨A0, B0, hd0, hA0, hAB0, hB0hi, hdA0, hdB0, hbd0⟩
  · -- No (k+1)-DFLY core!
    have heS_bd : eS ≤ k * V + 6 * k := by
      have : k * (V - 1) ≤ k * V := Nat.mul_le_mul_left k (Nat.sub_le V 1)
      split_ifs at hno_core <;> omega
    have hcr_bd : 5 * cr ≤ V * L1 := by
      change 5 * OddEdgeSplit.crossEdges G S (Finset.univ.image f1) ≤ S.card * L1
      rw [OddEdgeSplit.crossEdges_image_eq_sum G S f1]
      exact OddEdgeSplit.cross_sum_of_deg_cap S _ 5 L1 hdeg_cap
    have hp := poly_r1B_no_dfly (k : ℤ) (d1 : ℤ) (V : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hp
    have hL1z : (L1 : ℤ) = 2 * (k : ℤ) + 1 + (d1 : ℤ) := by exact_mod_cast hL1_eq
    zify at heC1 heS_bd hcr_bd ⊢
    rw [hL1z] at heC1 hcr_bd ⊢
    linarith
  · -- Has (k+1)-DFLY core (A0, B0) in S!
    let embS : ↑(S : Set (Fin m)) ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
    let A := A0.map embS
    let B := B0.map embS
    have hAS : A ⊆ S := fun x hx => by obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact a.2
    have hBS : B ⊆ S := fun x hx => by obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx; exact b.2
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA
      obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hxB
      exact Finset.disjoint_left.mp hd0 ha ((Subtype.ext hab.symm) ▸ hb)
    have hcA : A.card = A0.card := Finset.card_map _
    have hcB : B.card = B0.card := Finset.card_map _
    have hAB_le_V : A.card + B.card ≤ V := by
      have hu := Finset.card_union_of_disjoint hdisjAB
      have := Finset.card_le_card (Finset.union_subset hAS hBS); omega
    have hdA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      have hcard : (B.filter (G.Adj a.val)).card = (B0.filter ((G.induce (S : Set (Fin m))).Adj a)).card := by
        refine Finset.card_bij (fun y hy => ⟨y, hBS (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
        · intro y hy; obtain ⟨b, hb, hby⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1
          refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hy).2⟩
          convert hb using 1; exact Subtype.ext hby.symm
        · intro y1 _ y2 _ h; exact congrArg Subtype.val h
        · intro b hb; exact ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩,
            (Finset.mem_filter.mp hb).2⟩, Subtype.ext rfl⟩
      change (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a.val)).card
      rw [hcB, hcard]; exact hdA0 a ha
    have hdB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card := by
      intro y hy; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      have hcard : (A.filter (G.Adj b.val)).card = (A0.filter ((G.induce (S : Set (Fin m))).Adj b)).card := by
        refine Finset.card_bij (fun x hx => ⟨x, hAS (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
        · intro x hx; obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hx).1
          refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hx).2⟩
          convert ha using 1; exact Subtype.ext hax.symm
        · intro x1 _ x2 _ h; exact congrArg Subtype.val h
        · intro a ha; exact ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩,
            (Finset.mem_filter.mp ha).2⟩, Subtype.ext rfl⟩
      change (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b.val)).card
      rw [hcA, hcard]; exact hdB0 b hb
    -- Split cross edges: S = (A ∪ B) ⊔ (S \ (A ∪ B))
    let W := S \ (A ∪ B)
    have hdisj_W : Disjoint (A ∪ B) W := disjoint_sdiff_self_right
    have hunion_W : (A ∪ B) ∪ W = S := Finset.union_sdiff_of_subset (Finset.union_subset hAS hBS)
    have hWc : W.card = V - (A.card + B.card) := by
      have := Finset.card_union_of_disjoint hdisj_W
      have hu2 := Finset.card_union_of_disjoint hdisjAB
      rw [hunion_W] at this; omega
    have hcr_split : cr = OddEdgeSplit.crossEdges G A C1 + OddEdgeSplit.crossEdges G B C1 + OddEdgeSplit.crossEdges G W C1 := by
      change OddEdgeSplit.crossEdges G S C1 = _
      rw [← hunion_W, OddEdgeSplit.crossEdges_union_left G hdisj_W, OddEdgeSplit.crossEdges_union_left G hdisjAB]
    -- ShiftDFLY hi_a bound on A ∪ B
    let f1' : Fin (2 * k + 1 + d1) ↪ Fin m := fin_emb_cast hL1_eq f1
    have hf1'_cyc : ∀ i : Fin (2 * k + 1 + d1), G.Adj (f1' i) (f1' (i + 1)) := by
      intro i
      have h1 := hf1 ⟨i.val, hL1_eq.symm ▸ i.isLt⟩
      have hsucc : (⟨(i + 1).val, hL1_eq.symm ▸ (i + 1).isLt⟩ : Fin L1) = ⟨i.val, hL1_eq.symm ▸ i.isLt⟩ + 1 := by
        apply Fin.ext
        rw [GraphLib.fin_val_add_one (by omega : 2 ≤ 2 * k + 1 + d1), GraphLib.fin_val_add_one (by omega : 2 ≤ L1)]
        simp [hL1_eq]
      change G.Adj (f1 ⟨i.val, _⟩) (f1 ⟨(i + 1).val, _⟩)
      rw [hsucc]; exact h1
    have hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d1), u ≠ f1' i := by
      intro u hu i heq
      have huS : u ∈ S := (Finset.union_subset hAS hBS) hu
      exact (Finset.mem_filter.mp huS).2 ⟨⟨i.val, hL1_eq.symm ▸ i.isLt⟩, heq.symm⟩
    have hshift := OddShiftDFLY.asym_dfly_cross_hi_a (by omega) (by omega) hd1_hi hd1_ev hno f1'.injective hf1'_cyc
      A B hdisjAB hdisjO (by omega) (by omega) hdA hdB
    have hcr_AB : 2 * (OddEdgeSplit.crossEdges G A C1 + OddEdgeSplit.crossEdges G B C1) ≤ 2 * B.card * (d1 + 4) + L1 := by
      have hA_eq : OddEdgeSplit.crossEdges G A C1 =
          ∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d1) => G.Adj u (f1' x))).card := by
        rw [OddEdgeSplit.crossEdges_image_eq_sum G A f1]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        refine Finset.card_bij (fun x _ => ⟨x.val, hL1_eq ▸ x.isLt⟩) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x1 _ x2 _ h; exact Fin.ext (congrArg (Fin.val : Fin (2 * k + 1 + d1) → ℕ) h)
        · intro y hy; exact ⟨⟨y.val, hL1_eq.symm ▸ y.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, Fin.ext rfl⟩
      have hB_eq : OddEdgeSplit.crossEdges G B C1 =
          ∑ u ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d1) => G.Adj u (f1' x))).card := by
        rw [OddEdgeSplit.crossEdges_image_eq_sum G B f1]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        refine Finset.card_bij (fun x _ => ⟨x.val, hL1_eq ▸ x.isLt⟩) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x1 _ x2 _ h; exact Fin.ext (congrArg (Fin.val : Fin (2 * k + 1 + d1) → ℕ) h)
        · intro y hy; exact ⟨⟨y.val, hL1_eq.symm ▸ y.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, Fin.ext rfl⟩
      rw [hA_eq, hB_eq, hL1_eq]; exact hshift
    have hcr_W : 5 * OddEdgeSplit.crossEdges G W C1 ≤ W.card * L1 := by
      rw [OddEdgeSplit.crossEdges_image_eq_sum G W f1]
      exact OddEdgeSplit.cross_sum_of_deg_cap W _ 5 L1 (fun u hu => hdeg_cap u (Finset.sdiff_subset hu))
    rw [← hcA, ← hcB] at hbd0
    have hL1z : (L1 : ℤ) = 2 * (k : ℤ) + 1 + (d1 : ℤ) := by exact_mod_cast hL1_eq
    rcases hbd0 with hsq | hlin
    · change 8 * eS ≤ V * V + 4 * A.card * B.card + 4 * V at hsq
      have hp := poly_r1B_yes_dfly_hi (k : ℤ) (d1 : ℤ) (V : ℤ) (A.card : ℤ) (B.card : ℤ)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp only at hp
      zify [hAB_le_V] at heC1 hsq hcr_AB hcr_W hcr_split hWc ⊢
      rw [hL1z] at heC1 hcr_AB hcr_W ⊢
      rw [hWc] at hcr_W
      linarith
    · change 8 * eS ≤ (A.card + B.card) * (A.card + B.card) + 4 * A.card * B.card + 8 * k * (V - (A.card + B.card)) + 4 * V at hlin
      have hp := poly_r1B_yes_dfly_lo (k : ℤ) (d1 : ℤ) (V : ℤ) (A.card : ℤ) (B.card : ℤ)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp only at hp
      zify [hAB_le_V] at heC1 hlin hcr_AB hcr_W hcr_split hWc ⊢
      rw [hL1z] at heC1 hcr_AB hcr_W ⊢
      rw [hWc] at hcr_W
      linarith

end OddProof1B

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 :=
  OddProof1B.solve_1B
