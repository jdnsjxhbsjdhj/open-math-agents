import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2`

Proves the `r_o = 0` block-cut + DFLY peeling edge bound `e(G) <= k * (m - 1) + 6 * k`
given a Voss-Zuluaga peeling oracle on graphs of order `r` (`n <= r <= m`).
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

namespace OMA.P_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2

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

/-- 2-line DFLY peeling lemma: if no `t`-AsymDFLY core exists inside `G`, then for any disjoint
`A, B : Finset V`, `2 * e(A, B) <= min(|A|, |B|) * max(|A|, |B|) + (t - 1) * max(|A|, |B|) + |A| + |B|`. -/
private lemma no_dfly_bip_edge_bound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hnodfly : ∀ A B : Finset V, Disjoint A B → t ≤ A.card → A.card ≤ B.card →
      (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) →
      (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) → False) :
    ∀ (s : ℕ) (A B : Finset V), A.card + B.card ≤ s → Disjoint A B →
      2 * (∑ a ∈ A, (B.filter (G.Adj a)).card) ≤
        min A.card B.card * max A.card B.card + (t - 1) * max A.card B.card + A.card + B.card := by
  intro s
  induction s with
  | zero =>
    intro A B hs _
    have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA; simp
  | succ s ih =>
    intro A B hs hdisj
    suffices hle : ∀ (X Y : Finset V), X.card + Y.card ≤ s + 1 → Disjoint X Y → X.card ≤ Y.card →
        2 * (∑ x ∈ X, (Y.filter (G.Adj x)).card) ≤
          X.card * Y.card + (t - 1) * Y.card + X.card + Y.card by
      by_cases hAB : A.card ≤ B.card
      · rw [min_eq_left hAB, max_eq_right hAB]; exact hle A B hs hdisj hAB
      · rw [min_eq_right (by omega), max_eq_left (by omega), bip_edge_sum_symm]
        have := hle B A (by omega) hdisj.symm (by omega)
        omega
    intro X Y hsXY hdisjXY hXY
    by_cases hXt : X.card < t
    · have htriv : ∑ x ∈ X, (Y.filter (G.Adj x)).card ≤ X.card * Y.card := by
        calc ∑ x ∈ X, (Y.filter (G.Adj x)).card
            ≤ ∑ _x ∈ X, Y.card := Finset.sum_le_sum (fun x _ => Finset.card_filter_le _ _)
          _ = X.card * Y.card := by rw [Finset.sum_const, smul_eq_mul]
      have hmul : X.card * Y.card ≤ (t - 1) * Y.card := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hXge : t ≤ X.card := by omega
      have hfail : (∃ x ∈ X, (Y.filter (G.Adj x)).card ≤ (Y.card + 1) / 2) ∨
          (∃ y ∈ Y, (X.filter (G.Adj y)).card ≤ (X.card + 1) / 2) := by
        by_contra hboth
        push Not at hboth
        exact hnodfly X Y hdisjXY hXge hXY
          (fun x hx => by have := hboth.1 x hx; omega)
          (fun y hy => by have := hboth.2 y hy; omega)
      rcases hfail with ⟨x, hxX, hdegx⟩ | ⟨y, hyY, hdegy⟩
      · let X' := X.erase x
        have hX'c : X'.card = X.card - 1 := Finset.card_erase_of_mem hxX
        have hdisj' : Disjoint X' Y := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisjXY
        have hih := ih X' Y (by omega) hdisj'
        rw [min_eq_left (by omega), max_eq_right (by omega), hX'c] at hih
        have hsplit : ∑ u ∈ X, (Y.filter (G.Adj u)).card =
            (Y.filter (G.Adj x)).card + ∑ u ∈ X', (Y.filter (G.Adj u)).card :=
          (Finset.add_sum_erase X (fun u => (Y.filter (G.Adj u)).card) hxX).symm
        rw [hsplit]
        have hmul : (X.card - 1) * Y.card + Y.card = X.card * Y.card := by
          cases hXc : X.card with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        omega
      · let Y' := Y.erase y
        have hY'c : Y'.card = Y.card - 1 := Finset.card_erase_of_mem hyY
        have hdisj' : Disjoint X Y' := Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdisjXY
        have hih := ih X Y' (by omega) hdisj'
        have hsplit : ∑ u ∈ X, (Y.filter (G.Adj u)).card =
            (X.filter (G.Adj y)).card + ∑ u ∈ X, (Y'.filter (G.Adj u)).card := by
          rw [bip_edge_sum_symm G X Y, bip_edge_sum_symm G X Y']
          exact (Finset.add_sum_erase Y (fun v => (X.filter (G.Adj v)).card) hyY).symm
        rw [hsplit]
        by_cases hlt : X.card < Y.card
        · rw [min_eq_left (by omega), max_eq_right (by omega), hY'c] at hih
          have h1 : X.card * (Y.card - 1) + X.card = X.card * Y.card := by
            cases hYc : Y.card with
            | zero => omega
            | succ m => simp [Nat.mul_succ]
          have h2 : (t - 1) * (Y.card - 1) ≤ (t - 1) * Y.card := Nat.mul_le_mul_left _ (by omega)
          omega
        · have heq : X.card = Y.card := by omega
          rw [min_eq_right (by omega), max_eq_left (by omega), hY'c] at hih
          rw [heq] at hih hdegy ⊢
          have h1 : (Y.card - 1) * Y.card + Y.card = Y.card * Y.card := by
            cases hYc : Y.card with
            | zero => omega
            | succ m => simp [Nat.succ_mul]
          omega

/-- Edge count of a bipartite graph equals the cross-edge sum between its color classes. -/
private lemma bip_card_edgeFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 2)) :
    let X := (Finset.univ : Finset V).filter (fun v => c v = 0)
    let Y := (Finset.univ : Finset V).filter (fun v => c v = 1)
    G.edgeFinset.card = ∑ x ∈ X, (Y.filter (G.Adj x)).card := by
  intro X Y
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro v hvX hvY
    have h0 := (Finset.mem_filter.mp hvX).2
    have h1 := (Finset.mem_filter.mp hvY).2
    rw [h0] at h1; exact absurd h1 (by decide)
  have hcov : X ∪ Y = Finset.univ := by
    ext v; simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : (c v).val = 0
    · left; exact Fin.ext h0
    · right; have := (c v).isLt; exact Fin.ext (by omega)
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
      by_cases hy0 : (c y).val = 0
      · have hy' : c y = 0 := Fin.ext hy0
        rw [hx0, hy'] at hne; exact absurd rfl hne
      · have := (c y).isLt; exact Fin.ext (by omega)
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
      by_cases hx0 : (c x).val = 0
      · exact Fin.ext hx0
      · have := (c x).isLt
        have hx' : c x = 1 := Fin.ext (by omega)
        rw [hy1, hx'] at hne; exact absurd rfl hne
    · exact fun h => h.2
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← hcov, Finset.sum_union hdisj,
      Finset.sum_congr rfl hdegX, Finset.sum_congr rfl hdegY,
      ← bip_edge_sum_symm G X Y] at hsum
  omega

/-- Vertex-deletion edge identity via `neighborFinset v -> E_in`. -/
private lemma card_edgeFinset_del_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeFinset.card =
      (G.induce {u : V | u ≠ v}).edgeFinset.card + G.degree v := by
  classical
  let E_in := G.edgeFinset.filter (fun e => v ∈ e)
  let E_out := G.edgeFinset.filter (fun e => v ∉ e)
  have hpart : G.edgeFinset.card = E_out.card + E_in.card := by
    have hcf := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e => v ∈ e)
    dsimp only [E_in, E_out]
    omega
  have hIn : G.degree v = E_in.card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
    · intro u hu
      have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by simp⟩
    · intro u1 _ u2 _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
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
    · intro e1 _ e2 _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      have hadj := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
      have hnot := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff, not_or] at hnot
        exact ⟨s(⟨a, Ne.symm hnot.1⟩, ⟨b, Ne.symm hnot.2⟩), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
  omega

private lemma r0_bip_alg_lo (k a b : ℤ) (hk : 5 ≤ k)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * k + 1) (hsum : a + b ≤ 4 * k + 1) :
    a * b + k * b + a + b ≤ 2 * k * (a + b - 1) := by
  have h1 : 0 ≤ (b - a) * (4 * k + 1 - (a + b)) := by nlinarith
  have h2 : 0 ≤ (a - 1) * (3 * k + 1 - b) := by nlinarith
  nlinarith [sq_nonneg (a - 2 * k), sq_nonneg (b - a)]

private lemma r0_bip_alg_hi (k a b : ℤ) (hk : 5 ≤ k)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * k + 1) :
    a * b + k * b + a + b ≤ 2 * k * (a + b - 1) + 12 * k := by
  have h1 : 0 ≤ (3 * k + 1 - b) * (3 * k + 1 - a) := by nlinarith
  have h2 : 0 ≤ (a - 1) * (b - a) := by nlinarith
  nlinarith [sq_nonneg (b - a)]

/-- Core inductive edge bound for `r_o = 0` given a Voss-Zuluaga peeling oracle. -/
lemma r0_edge_bound_of_vz {k m_max : ℕ} (hk : 250 ≤ k) (hm_max : m_max ≤ 8 * k + 1)
    (hvz : ∀ r : ℕ, 2 * k + 1 ≤ r → r ≤ m_max →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
        ∃ v : Fin r, H.degree v ≤ (2 * k + 1 - 1) / 2) :
    ∀ (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      Fintype.card V = r → 1 ≤ r → r ≤ m_max →
      (∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) → S.card ≤ 3 * k + 1) →
      (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) →
      (∀ A B : Finset V, Disjoint A B → k + 1 ≤ A.card → A.card ≤ B.card →
        (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (H.Adj a)).card) →
        (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (H.Adj b)).card) → False) →
      H.edgeFinset.card ≤ k * (r - 1) + if 4 * k + 2 ≤ r then 6 * k else 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro V _ _ H _ hr h1 hrhi hind hno hnodfly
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
      have hind_sub : ∀ (U : Set V),
          (∀ S : Finset (↑U), (∀ u ∈ S, ∀ v ∈ S, ¬ (H.induce U).Adj u v) → S.card ≤ 3 * k + 1) ∧
          (∀ L, 2 * k + 1 ≤ L → Odd L → ¬ (cycleGraph L ⊑ H.induce U)) ∧
          (∀ A B : Finset (↑U), Disjoint A B → k + 1 ≤ A.card → A.card ≤ B.card →
            (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter ((H.induce U).Adj a)).card) →
            (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter ((H.induce U).Adj b)).card) → False) := by
        intro U
        refine ⟨?_, ?_, ?_⟩
        · intro S hS
          have hmap := hind (S.map ⟨Subtype.val, Subtype.val_injective⟩) (by
            intro u hu v hv
            obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
            exact hS u' hu' v' hv')
          simpa using hmap
        · intro L hL ho hc; exact hno L hL ho (copy_induce_to_graph hc)
        · intro A B hdisj hA hAB hdegA hdegB
          let A' := A.map ⟨Subtype.val, Subtype.val_injective⟩
          let B' := B.map ⟨Subtype.val, Subtype.val_injective⟩
          have hdisj' : Disjoint A' B' := by
            rw [Finset.disjoint_left]; intro x hxA hxB
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA
            obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hxB
            exact Finset.disjoint_left.mp hdisj ha ((Subtype.ext hab.symm) ▸ hb)
          refine hnodfly A' B' hdisj' (by simpa [A'] using hA) (by simpa [A', B'] using hAB) ?_ ?_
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
                have hyU : y ∈ U := hby' ▸ b.2
                have heqb : (⟨y, hyU⟩ : ↑U) = b := Subtype.ext hby'.symm
                convert hb using 1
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
                have hxU : x ∈ U := hax' ▸ a.2
                have heqa : (⟨x, hxU⟩ : ↑U) = a := Subtype.ext hax'.symm
                convert ha using 1
              · intro x1 _ x2 _ heq; exact congrArg Subtype.val heq
              · intro a ha
                exact ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩,
                  (Finset.mem_filter.mp ha).2⟩, Subtype.ext rfl⟩
            simpa [A', hcard] using h1
      rcases GraphLib.exists_split_or_twoConn H hr2 with
        ⟨A, B, hcov, hinter, hA1, hAlt, hB1, hBlt, hno_cross⟩ |
        ⟨A, B, c, hcov, hinter, hA2, hAlt, hB2, hBlt, hno_cross⟩ |
        ⟨hcard2, _⟩ |
        h2conn
      · -- Case 1: Disconnected!
        have hsum_ab : A.card + B.card = r := by
          have := Finset.card_union_add_card_inter A B
          rw [hcov, hinter, Finset.card_univ, Finset.card_empty] at this; omega
        have heq := GraphLib.card_edgeFinset_split H A B hcov (by rw [hinter]; simp)
          (fun x hx y hy _ _ => hno_cross x hx y hy)
        have hsA := hind_sub (A : Set V); have hsB := hind_sub (B : Set V)
        have hihA := ih A.card (by omega) (H.induce (A : Set V)) (Fintype.card_coe A) hA1 (by omega) hsA.1 hsA.2.1 hsA.2.2
        have hihB := ih B.card (by omega) (H.induce (B : Set V)) (Fintype.card_coe B) hB1 (by omega) hsB.1 hsB.2.1 hsB.2.2
        have hmul : k * (A.card - 1) + k * (B.card - 1) ≤ k * (r - 1) := by
          have : (A.card - 1) + (B.card - 1) ≤ r - 1 := by omega
          calc k * (A.card - 1) + k * (B.card - 1) = k * ((A.card - 1) + (B.card - 1)) := (Nat.mul_add _ _ _).symm
            _ ≤ k * (r - 1) := Nat.mul_le_mul_left k this
        split_ifs at hihA hihB ⊢ <;> omega
      · -- Case 2: Cut-vertex split!
        have hsum_ab : A.card + B.card = r + 1 := by
          have := Finset.card_union_add_card_inter A B
          rw [hcov, hinter, Finset.card_univ, Finset.card_singleton] at this; omega
        have heq := GraphLib.card_edgeFinset_split H A B hcov (by rw [hinter]; simp)
          (fun x hx y hy hxB hyA => hno_cross x hx y hy
            (fun h => hxB (by have := Finset.mem_singleton.mpr h; rw [← hinter] at this; exact (Finset.mem_inter.mp this).2))
            (fun h => hyA (by have := Finset.mem_singleton.mpr h; rw [← hinter] at this; exact (Finset.mem_inter.mp this).1)))
        have hsA := hind_sub (A : Set V); have hsB := hind_sub (B : Set V)
        have hihA := ih A.card (by omega) (H.induce (A : Set V)) (Fintype.card_coe A) (by omega) (by omega) hsA.1 hsA.2.1 hsA.2.2
        have hihB := ih B.card (by omega) (H.induce (B : Set V)) (Fintype.card_coe B) (by omega) (by omega) hsB.1 hsB.2.1 hsB.2.2
        have hmul : k * (A.card - 1) + k * (B.card - 1) = k * (r - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        split_ifs at hihA hihB ⊢ <;> omega
      · -- Case 3: K_2 (r = 2)!
        have hr_eq2 : r = 2 := by omega
        have he_le : H.edgeFinset.card ≤ 1 := by
          have hsum := H.sum_degrees_eq_twice_card_edges
          have hle : ∑ v : V, H.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
            Finset.sum_le_sum (fun v _ => by have := H.degree_lt_card_verts v; omega)
          rw [Finset.sum_const, Finset.card_univ, hcard2, smul_eq_mul] at hle
          omega
        subst hr_eq2
        simp only [show (2 : ℕ) - 1 = 1 by omega, mul_one]
        omega
      · -- Case 4: 2-connected! Split on bipartite vs non-bipartite!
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
              by_cases h0 : (c v).val = 0
              · left; exact Fin.ext h0
              · right; have := (c v).isLt; exact Fin.ext (by omega)
            rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ, hr]
          have hX_ind : X.card ≤ 3 * k + 1 := hind X (fun u hu v hv hadj => by
            have hne := c.valid hadj
            rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2] at hne; exact hne rfl)
          have hY_ind : Y.card ≤ 3 * k + 1 := hind Y (fun u hu v hv hadj => by
            have hne := c.valid hadj
            rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2] at hne; exact hne rfl)
          have he_eq : H.edgeFinset.card = ∑ x ∈ X, (Y.filter (H.Adj x)).card := bip_card_edgeFinset_eq H c
          have hdfly := no_dfly_bip_edge_bound H (by omega : 1 ≤ k + 1) hnodfly (X.card + Y.card) X Y (le_refl _) hdisj
          rw [← he_eq] at hdfly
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
          · have ha1 : 1 ≤ a := by omega
            have hdfly' : 2 * H.edgeFinset.card ≤ a * b + k * b + a + b := by
              have h1 : k + 1 - 1 = k := by omega
              rw [h1] at hdfly
              dsimp only [a, b] at hab_sum ⊢
              have : min X.card Y.card + max X.card Y.card = X.card + Y.card := by omega
              omega
            split_ifs with hbig
            · have halg := r0_bip_alg_hi (k : ℤ) (a : ℤ) (b : ℤ) (by omega) (by omega) (by omega) (by omega)
              have hcast_nat : 2 * H.edgeFinset.card ≤ 2 * k * (r - 1) + 12 * k := by
                have h1 : (2 * H.edgeFinset.card : ℤ) ≤ (a : ℤ) * (b : ℤ) + (k : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) := by
                  exact_mod_cast hdfly'
                have h2 : (a : ℤ) + (b : ℤ) = (r : ℤ) := by exact_mod_cast hab_sum
                rw [h2] at halg
                have h3 : (2 * H.edgeFinset.card : ℤ) ≤ 2 * (k : ℤ) * ((r : ℤ) - 1) + 12 * (k : ℤ) := by linarith
                have h4 : (2 * k * (r - 1) + 12 * k : ℤ) = 2 * (k : ℤ) * ((r : ℤ) - 1) + 12 * (k : ℤ) := by
                  push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
                exact_mod_cast (show (2 * H.edgeFinset.card : ℤ) ≤ (2 * k * (r - 1) + 12 * k : ℤ) by linarith)
              have h2kr : 2 * k * (r - 1) = 2 * (k * (r - 1)) := by ring
              omega
            · have halg := r0_bip_alg_lo (k : ℤ) (a : ℤ) (b : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
              have hcast_nat : 2 * H.edgeFinset.card ≤ 2 * k * (r - 1) := by
                have h1 : (2 * H.edgeFinset.card : ℤ) ≤ (a : ℤ) * (b : ℤ) + (k : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) := by
                  exact_mod_cast hdfly'
                have h2 : (a : ℤ) + (b : ℤ) = (r : ℤ) := by exact_mod_cast hab_sum
                rw [h2] at halg
                have h3 : (2 * H.edgeFinset.card : ℤ) ≤ 2 * (k : ℤ) * ((r : ℤ) - 1) := by linarith
                have h4 : (2 * k * (r - 1) : ℤ) = 2 * (k : ℤ) * ((r : ℤ) - 1) := by
                  push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
                exact_mod_cast (show (2 * H.edgeFinset.card : ℤ) ≤ (2 * k * (r - 1) : ℤ) by linarith)
              have h2kr : 2 * k * (r - 1) = 2 * (k * (r - 1)) := by ring
              omega
        · -- Non-bipartite 2-connected!
          by_cases hr_lo : r ≤ 2 * k
          · have hsum := H.sum_degrees_eq_twice_card_edges
            have hle : ∑ v : V, H.degree v ≤ r * (r - 1) := by
              calc ∑ v : V, H.degree v ≤ ∑ _v : V, (r - 1) :=
                    Finset.sum_le_sum (fun v _ => by have := H.degree_lt_card_verts v; omega)
                _ = r * (r - 1) := by rw [Finset.sum_const, Finset.card_univ, hr, smul_eq_mul]
            have hmul : r * (r - 1) ≤ (2 * k) * (r - 1) := Nat.mul_le_mul_right _ hr_lo
            have h2k : (2 * k) * (r - 1) = 2 * (k * (r - 1)) := by ring
            omega
          · classical
            let eV : V ≃ Fin r := Fintype.equivFinOfCardEq hr
            let H' : SimpleGraph (Fin r) := SimpleGraph.comap eV.symm H
            let iso : H' ≃g H :=
              { toEquiv := eV.symm
                map_rel_iff' := Iff.rfl }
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
            obtain ⟨v0, hv0_deg⟩ := hvz r (by omega) (by omega) H' h2c' hnb' hno'
            let v := eV.symm v0
            have hv_deg : H.degree v ≤ k := by
              have hdeq : H'.degree v0 = H.degree v := (iso.degree_eq v0).symm
              omega
            have hdel := card_edgeFinset_del_vertex H v
            have hcard_sub : Fintype.card {u : V // u ≠ v} = r - 1 := by
              have h1 : Fintype.card {u : V // u ≠ v} = (Finset.univ.erase v).card := by
                refine Fintype.card_of_subtype (Finset.univ.erase v) (fun u => by simp)
              rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hr]
            have hsub := hind_sub {u : V | u ≠ v}
            have hih_del := ih (r - 1) (by omega) (H.induce {u : V | u ≠ v}) hcard_sub (by omega) (by omega)
              hsub.1 hsub.2.1 hsub.2.2
            have hmul : k * (r - 1 - 1) + k = k * (r - 1) := by
              have : 1 ≤ r - 1 := by omega
              cases hm : r - 1 with
              | zero => omega
              | succ m => simp [Nat.mul_succ]
            split_ifs at hih_del ⊢ <;> omega

end OMA.P_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n m hn hodd hm_lo hm_hi hvz G _ hind hno hnodfly
  rcases hodd with ⟨k, rfl⟩
  have hk : 250 ≤ k := by omega
  have hm_max : m ≤ 8 * k + 1 := by omega
  have hind' : ∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 3 * k + 1 :=
    fun S hS => by have := hind S hS; omega
  have hnodfly' : ∀ A B : Finset (Fin m), Disjoint A B → k + 1 ≤ A.card → A.card ≤ B.card →
      (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) →
      (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) → False :=
    fun A B hd hA hAB h1 h2 => hnodfly A B hd (by omega) hAB h1 h2
  have hbd := OMA.P_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2.r0_edge_bound_of_vz
    hk hm_max hvz m G (Fintype.card_fin m) (by omega) (le_refl m) hind' hno hnodfly'
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv]
  split_ifs at hbd <;> omega
