import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4`

Closes odd `r_o = 1` for `31 <= n <= 53` odd (`12` orders) via bundled
`BlockCut`, `OddFinDP`, `OddTinyClosure`, and chunked `by decide` certificates.
-/


/-!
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

/-! ### Section 1: Two-Connectivity and Induced Edge-Count Helpers -/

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

/-! ### Section 2: Master Cut-or-TwoConnected Dichotomy -/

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

/-! ### Section 3: Full Block-Cut Decomposition and Generic DP Bound -/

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


/-!
# Finite Block-Cut & Bipartite-Peeling DP Engine (`OddFinDP.lean`)

100% airtight, hereditary block-cut + bipartite-peeling + Williamson-peeling DP engine for
the tiny odd range `11 <= n <= 53` (`r_o = 1`, `P.H2`). Zero double quotes, zero `sorry`.
-/

namespace OddFinDP

open SimpleGraph Finset

/-- Cross-edge count between two disjoint vertex sets `A, B`. -/
def crossE {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ a ∈ A, (B.filter (G.Adj a)).card

/-- A `ts`-AsymDFLY core `(A, B)` in `G`: disjoint independent sets with `ts ≤ |A| ≤ |B|`
and strict half-plus-one bipartite minimum degrees on both sides. -/
def IsAsymDFLYCore {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ts : ℕ) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ts ≤ A.card ∧ A.card ≤ B.card ∧
  (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
  (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
  (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) ∧
  (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card)

/-- A Williamson subset `H0` (`|H0| ≥ 4`, minimum internal degree `≥ (|H0| + 1) / 2 + 1`). -/
def IsWilliamsonSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H0 : Finset V) : Prop :=
  4 ≤ H0.card ∧ ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card

/-- Exact closed-form maximum edges in a bipartite block of order `s0` peeling to core `(a, b)`
under `α(G) ≤ hi`. -/
def maxBipPeel (s0 a b hi : ℕ) : ℕ :=
  let lo := max a (s0 - hi)
  let hi0 := min hi (s0 - b)
  if hi0 < lo then 0
  else
    let a0 := min hi0 (max lo (s0 / 2))
    let b0 := s0 - a0
    min (a0 * b0) ((a0 * b0 + a * b + (s0 - a - b)) / 2)

lemma crossE_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossE G A B = crossE G B A := by
  unfold crossE
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by simp [G.adj_comm]))

lemma crossE_le_mul {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossE G A B ≤ A.card * B.card := by
  unfold crossE
  calc ∑ a ∈ A, (B.filter (G.Adj a)).card ≤ ∑ _a ∈ A, B.card := Finset.sum_le_sum (fun _ _ => Finset.card_filter_le _ _)
    _ = A.card * B.card := by simp

lemma crossE_erase_left {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {u : V} (hu : u ∈ A) :
    crossE G A B = crossE G (A.erase u) B + (B.filter (G.Adj u)).card := by
  unfold crossE; rw [← Finset.add_sum_erase _ _ hu]; omega

lemma crossE_erase_right {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {v : V} (hv : v ∈ B) :
    crossE G A B = crossE G A (B.erase v) + (A.filter (G.Adj v)).card := by
  rw [crossE_symm, crossE_erase_left G B A hv, crossE_symm]

lemma sum_induce_deg_eq_twice_edges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ u ∈ S, (S.filter (G.Adj u)).card = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges]
  symm
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => x.2) (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩) (fun x _ => ?_)
  rw [← (G.induce (S : Set V)).card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.val)
    (fun y hy => Finset.mem_filter.mpr ⟨y.2, (SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) x y).mp hy⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
      (SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) x _).mpr (Finset.mem_filter.mp hb).2, rfl⟩)

lemma edge_induce_le_complete {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤ S.card * (S.card - 1) / 2 := by
  have h2 := sum_induce_deg_eq_twice_edges G S
  have hle : ∑ u ∈ S, (S.filter (G.Adj u)).card ≤ S.card * (S.card - 1) := by
    calc ∑ u ∈ S, (S.filter (G.Adj u)).card
        ≤ ∑ u ∈ S, (S.erase u).card := Finset.sum_le_sum (fun u _ => Finset.card_le_card (fun v hv =>
            Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl u (h ▸ (Finset.mem_filter.mp hv).2), (Finset.mem_filter.mp hv).1⟩))
      _ = ∑ _u ∈ S, (S.card - 1) := Finset.sum_congr rfl (fun u hu => Finset.card_erase_of_mem hu)
      _ = S.card * (S.card - 1) := by simp
  omega

lemma edge_induce_partition2 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S A B : Finset V}
    (hdisj : Disjoint A B) (hcov : A ∪ B = S) :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card + crossE G A B := by
  have h2S := sum_induce_deg_eq_twice_edges G S
  have h2A := sum_induce_deg_eq_twice_edges G A
  have h2B := sum_induce_deg_eq_twice_edges G B
  have hsplit : ∀ u : V, (S.filter (G.Adj u)).card = (A.filter (G.Adj u)).card + (B.filter (G.Adj u)).card := fun u => by
    rw [← hcov, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj))]
  have h2S' : ∑ u ∈ A ∪ B, (S.filter (G.Adj u)).card = 2 * (G.induce (S : Set V)).edgeFinset.card := by rwa [hcov]
  rw [Finset.sum_union hdisj] at h2S'
  have hSA : ∑ a ∈ A, (S.filter (G.Adj a)).card = 2 * (G.induce (A : Set V)).edgeFinset.card + crossE G A B := by
    rw [Finset.sum_congr rfl (fun a _ => hsplit a), Finset.sum_add_distrib, h2A]; rfl
  have hSB : ∑ b ∈ B, (S.filter (G.Adj b)).card = crossE G B A + 2 * (G.induce (B : Set V)).edgeFinset.card := by
    rw [Finset.sum_congr rfl (fun b _ => hsplit b), Finset.sum_add_distrib, h2B]; rfl
  rw [hSA, hSB, crossE_symm G B A] at h2S'; omega

lemma edge_induce_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.induce ((S.erase v : Finset V) : Set V)).edgeFinset.card + (S.filter (G.Adj v)).card := by
  have hd : Disjoint ({v} : Finset V) (S.erase v) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v S)
  have hcov : ({v} : Finset V) ∪ S.erase v = S := by ext x; simp [hv]
  have hp := edge_induce_partition2 G hd hcov
  have hv0 : (G.induce (({v} : Finset V) : Set V)).edgeFinset.card = 0 := by
    have h1 := edge_induce_le_complete G {v}; simp only [Finset.card_singleton, Nat.sub_self, mul_zero, Nat.zero_div] at h1; omega
  have hcr : crossE G {v} (S.erase v) = (S.filter (G.Adj v)).card := by
    unfold crossE; rw [Finset.sum_singleton]
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hw⟩, h⟩ => ⟨hw, h⟩, fun ⟨hw, h⟩ => ⟨⟨fun he => G.loopless.irrefl v (he ▸ h), hw⟩, h⟩⟩
  omega

lemma edge_induce_bipartite {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hbip : (G.induce (S : Set V)).IsBipartite) :
    ∃ A0 B0 : Finset V, Disjoint A0 B0 ∧ A0 ∪ B0 = S ∧
      (∀ x ∈ A0, ∀ y ∈ A0, ¬ G.Adj x y) ∧
      (∀ x ∈ B0, ∀ y ∈ B0, ¬ G.Adj x y) ∧
      (G.induce (S : Set V)).edgeFinset.card = crossE G A0 B0 := by
  obtain ⟨col⟩ := hbip
  let A0 := S.filter (fun u => ∃ hu : u ∈ S, col ⟨u, hu⟩ = 0)
  let B0 := S.filter (fun u => ∃ hu : u ∈ S, col ⟨u, hu⟩ = 1)
  have hdisj : Disjoint A0 B0 := Finset.disjoint_left.mpr (fun u h1 h2 => by
    obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp h1).2; obtain ⟨_, hc2⟩ := (Finset.mem_filter.mp h2).2
    rw [hc1] at hc2; exact absurd hc2 (by decide))
  have hcov : A0 ∪ B0 = S := by
    ext u; simp only [Finset.mem_union, A0, B0, Finset.mem_filter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      have hlt := (col ⟨u, hu⟩).isLt
      by_cases h0 : (col ⟨u, hu⟩).val = 0
      · left; exact ⟨hu, hu, Fin.ext h0⟩
      · right; exact ⟨hu, hu, Fin.ext (by omega)⟩
  have hAind : ∀ x ∈ A0, ∀ y ∈ A0, ¬ G.Adj x y := fun x hx y hy hadj => by
    obtain ⟨hxS, hcx⟩ := (Finset.mem_filter.mp hx).2; obtain ⟨hyS, hcy⟩ := (Finset.mem_filter.mp hy).2
    exact col.valid (v := ⟨x, hxS⟩) (w := ⟨y, hyS⟩) hadj (by rw [hcx, hcy])
  have hBind : ∀ x ∈ B0, ∀ y ∈ B0, ¬ G.Adj x y := fun x hx y hy hadj => by
    obtain ⟨hxS, hcx⟩ := (Finset.mem_filter.mp hx).2; obtain ⟨hyS, hcy⟩ := (Finset.mem_filter.mp hy).2
    exact col.valid (v := ⟨x, hxS⟩) (w := ⟨y, hyS⟩) hadj (by rw [hcx, hcy])
  have hA0 : (G.induce (A0 : Set V)).edgeFinset.card = 0 := by
    have h2 := sum_induce_deg_eq_twice_edges G A0
    have hz : ∑ a ∈ A0, (A0.filter (G.Adj a)).card = 0 :=
      Finset.sum_eq_zero (fun a ha => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun b hb => hAind a ha b hb)))
    omega
  have hB0 : (G.induce (B0 : Set V)).edgeFinset.card = 0 := by
    have h2 := sum_induce_deg_eq_twice_edges G B0
    have hz : ∑ b ∈ B0, (B0.filter (G.Adj b)).card = 0 :=
      Finset.sum_eq_zero (fun b hb => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun a ha => hBind b hb a ha)))
    omega
  have hp := edge_induce_partition2 G hdisj hcov
  exact ⟨A0, B0, hdisj, hcov, hAind, hBind, by omega⟩

lemma bip_peel_dichotomy {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ts hi : ℕ} (hts : 1 ≤ ts) (peel : ℕ → ℕ → ℕ)
    (hbase : ∀ a b, a ≤ hi → b ≤ hi → (a < ts ∨ b < ts) → a * b ≤ peel a b)
    (hstep : ∀ a b, ts ≤ a → ts ≤ b → a ≤ hi → b ≤ hi →
      peel (a - 1) b + (b + 1) / 2 ≤ peel a b ∧ peel a (b - 1) + (a + 1) / 2 ≤ peel a b) :
    ∀ m : ℕ, ∀ A0 B0 : Finset V, A0.card + B0.card = m →
      Disjoint A0 B0 → A0.card ≤ hi → B0.card ≤ hi →
      (∀ x ∈ A0, ∀ y ∈ A0, ¬ G.Adj x y) → (∀ x ∈ B0, ∀ y ∈ B0, ¬ G.Adj x y) →
      crossE G A0 B0 ≤ peel A0.card B0.card ∨
      ∃ A B : Finset V, ((A ⊆ A0 ∧ B ⊆ B0) ∨ (A ⊆ B0 ∧ B ⊆ A0)) ∧
        IsAsymDFLYCore G ts A B ∧
        2 * crossE G A0 B0 ≤ A0.card * B0.card + A.card * B.card + (A0.card + B0.card - A.card - B.card) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro A0 B0 hm hdisj hAhi hBhi hAind hBind
    by_cases hlt : A0.card < ts ∨ B0.card < ts
    · left; exact le_trans (crossE_le_mul G A0 B0) (hbase A0.card B0.card hAhi hBhi hlt)
    · push Not at hlt
      by_cases hlowA : ∃ u ∈ A0, (B0.filter (G.Adj u)).card ≤ (B0.card + 1) / 2
      · obtain ⟨u, huA, hdu⟩ := hlowA
        have hcA : (A0.erase u).card = A0.card - 1 := Finset.card_erase_of_mem huA
        have hrec := ih (m - 1) (by omega) (A0.erase u) B0 (by omega)
          (Finset.disjoint_of_subset_left (Finset.erase_subset u A0) hdisj) (by omega) hBhi
          (fun x hx y hy => hAind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) hBind
        have her := crossE_erase_left G A0 B0 huA
        rcases hrec with hle | ⟨A, B, hsub, hcore, heq⟩
        · left; rw [hcA] at hle; have := (hstep A0.card B0.card hlt.1 hlt.2 hAhi hBhi).1; omega
        · right
          refine ⟨A, B, ?_, hcore, ?_⟩
          · rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Finset.Subset.trans h1 (Finset.erase_subset u A0), h2⟩
            · exact Or.inr ⟨h1, Finset.Subset.trans h2 (Finset.erase_subset u A0)⟩
          · have hABle : A.card + B.card ≤ (A0.erase u).card + B0.card := by
              rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := Finset.card_le_card h1; have := Finset.card_le_card h2; omega
              · have := Finset.card_le_card h1; have := Finset.card_le_card h2; omega
            have hmul : (A0.card - 1) * B0.card + B0.card = A0.card * B0.card := by
              cases hA : A0.card with
              | zero => omega
              | succ a' => simp [Nat.succ_mul]
            rw [hcA] at heq hABle
            have hsub1 : (A0.card - 1) + B0.card - A.card - B.card + 1 = A0.card + B0.card - A.card - B.card := by omega
            omega
      · by_cases hlowB : ∃ v ∈ B0, (A0.filter (G.Adj v)).card ≤ (A0.card + 1) / 2
        · obtain ⟨v, hvB, hdv⟩ := hlowB
          have hcB : (B0.erase v).card = B0.card - 1 := Finset.card_erase_of_mem hvB
          have hrec := ih (m - 1) (by omega) A0 (B0.erase v) (by omega)
            (Finset.disjoint_of_subset_right (Finset.erase_subset v B0) hdisj) hAhi (by omega)
            hAind (fun x hx y hy => hBind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
          have her := crossE_erase_right G A0 B0 hvB
          rcases hrec with hle | ⟨A, B, hsub, hcore, heq⟩
          · left; rw [hcB] at hle; have := (hstep A0.card B0.card hlt.1 hlt.2 hAhi hBhi).2; omega
          · right
            refine ⟨A, B, ?_, hcore, ?_⟩
            · rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1, Finset.Subset.trans h2 (Finset.erase_subset v B0)⟩
              · exact Or.inr ⟨Finset.Subset.trans h1 (Finset.erase_subset v B0), h2⟩
            · have hABle : A.card + B.card ≤ A0.card + (B0.erase v).card := by
                rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have := Finset.card_le_card h1; have := Finset.card_le_card h2; omega
                · have := Finset.card_le_card h1; have := Finset.card_le_card h2; omega
              have hmul : A0.card * (B0.card - 1) + A0.card = A0.card * B0.card := by
                cases hB : B0.card with
                | zero => omega
                | succ b' => simp [Nat.mul_succ]
              rw [hcB] at heq hABle
              have hsub1 : A0.card + (B0.card - 1) - A.card - B.card + 1 = A0.card + B0.card - A.card - B.card := by omega
              omega
        · push Not at hlowA hlowB
          right
          rcases le_total A0.card B0.card with hle | hle
          · refine ⟨A0, B0, Or.inl ⟨le_refl _, le_refl _⟩, ⟨hdisj, hlt.1, hle, hAind, hBind, fun a ha => by have := hlowA a ha; omega, fun b hb => by have := hlowB b hb; omega⟩, ?_⟩
            have := crossE_le_mul G A0 B0; omega
          · refine ⟨B0, A0, Or.inr ⟨le_refl _, le_refl _⟩, ⟨hdisj.symm, hlt.2, hle, hBind, hAind, fun b hb => by have := hlowB b hb; omega, fun a ha => by have := hlowA a ha; omega⟩, ?_⟩
            have := crossE_le_mul G A0 B0; rw [Nat.mul_comm B0.card A0.card]; omega

private lemma mul_le_half_sq {s0 x y : ℕ} (h : x + y = s0) : x * y ≤ (s0 / 2) * (s0 - s0 / 2) := by
  have h4 : 4 * (x * y) ≤ s0 * s0 := by
    rcases le_total x y with hxy | hxy
    · have hid : (y - x) * (y - x) + 4 * (x * y) = (x + y) * (x + y) := by zify [hxy]; ring
      rw [h] at hid; nlinarith
    · have hid : (x - y) * (x - y) + 4 * (x * y) = (x + y) * (x + y) := by zify [hxy]; ring
      rw [h] at hid; nlinarith
  have hrem : 2 * (s0 / 2) = s0 ∨ 2 * (s0 / 2) + 1 = s0 := by omega
  rcases hrem with he | ho
  · have hsq : 4 * ((s0 / 2) * (s0 - s0 / 2)) = s0 * s0 := by
      have : s0 - s0 / 2 = s0 / 2 := by omega
      rw [this]; nlinarith
    omega
  · have hsq : 4 * ((s0 / 2) * (s0 - s0 / 2)) + 1 = s0 * s0 := by
      have : s0 - s0 / 2 = s0 / 2 + 1 := by omega
      rw [this]; nlinarith
    omega

lemma maxBipPeel_ge {s0 a b hi a0 b0 e : ℕ}
    (hs0 : a0 + b0 = s0) (ha0 : a ≤ a0) (ha0hi : a0 ≤ hi) (hb0 : b ≤ b0) (hb0hi : b0 ≤ hi)
    (he1 : e ≤ a0 * b0) (he2 : 2 * e ≤ a0 * b0 + a * b + (s0 - a - b)) :
    e ≤ maxBipPeel s0 a b hi := by
  dsimp only [maxBipPeel]
  have hlo_le : max a (s0 - hi) ≤ a0 := max_le ha0 (by omega)
  have hhi_ge : a0 ≤ min hi (s0 - b) := le_min ha0hi (by omega)
  have hnotlt : ¬ (min hi (s0 - b) < max a (s0 - hi)) := by omega
  rw [if_neg hnotlt]
  let lo := max a (s0 - hi)
  let hi0 := min hi (s0 - b)
  let aopt := min hi0 (max lo (s0 / 2))
  have hprod : a0 * (s0 - a0) ≤ aopt * (s0 - aopt) := by
    have hlo_le' : lo ≤ a0 := hlo_le
    have hhi_ge' : a0 ≤ hi0 := hhi_ge
    have hlo_s0 : lo ≤ s0 := by omega
    have ha0_s0 : a0 ≤ s0 := by omega
    have hhi_s0 : hi0 ≤ s0 := by omega
    have hhalf_s0 : s0 / 2 ≤ s0 := by omega
    by_cases h1 : s0 / 2 < lo
    · have haopt : aopt = lo := by dsimp only [aopt]; rw [max_eq_left (by omega), min_eq_right (by omega)]
      have h1' : s0 < 2 * lo := by omega
      rw [haopt]; zify [hlo_s0, ha0_s0] at hlo_le' h1' ⊢; nlinarith
    · by_cases h2 : hi0 < s0 / 2
      · have haopt : aopt = hi0 := by dsimp only [aopt]; rw [max_eq_right (by omega), min_eq_left (by omega)]
        have h2' : 2 * hi0 < s0 := by omega
        rw [haopt]; zify [hhi_s0, ha0_s0] at hhi_ge' h2' ⊢; nlinarith
      · have haopt : aopt = s0 / 2 := by dsimp only [aopt]; rw [max_eq_right (by omega), min_eq_right (by omega)]
        rw [haopt]; exact mul_le_half_sq (by omega : a0 + (s0 - a0) = s0)
  have hb0eq : b0 = s0 - a0 := by omega
  rw [hb0eq] at he1 he2
  dsimp only [aopt, lo, hi0] at hprod
  exact le_min (le_trans he1 hprod) (by omega)

lemma nonbip_peel_williamson {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {t_max : ℕ} (ht3 : 3 ≤ t_max) (nb : ℕ → ℕ)
    (hbase : ∀ m, m ≤ t_max → m * (m - 1) / 2 ≤ nb m)
    (hstep : ∀ m, t_max < m → nb (m - 1) + (m + 1) / 2 ≤ nb m) :
    ∀ m : ℕ, ∀ S : Finset V, S.card = m →
      (G.induce (S : Set V)).edgeFinset.card ≤ nb m ∨
      ∃ H0 : Finset V, H0 ⊆ S ∧ IsWilliamsonSet G H0 ∧ t_max < H0.card ∧ H0.card ≤ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S hSm
    by_cases hle : m ≤ t_max
    · left; exact le_trans (by rw [← hSm]; exact edge_induce_le_complete G S) (hbase m hle)
    · by_cases hlow : ∃ u ∈ S, (S.filter (G.Adj u)).card < (S.card + 1) / 2 + 1
      · obtain ⟨u, huS, hdu⟩ := hlow
        have hce : (S.erase u).card = m - 1 := by rw [Finset.card_erase_of_mem huS, hSm]
        rcases ih (m - 1) (by omega) (S.erase u) hce with h1 | ⟨H0, hsub, hw, hgt, hle'⟩
        · left; have her := edge_induce_erase G S huS; have := hstep m (by omega); omega
        · right; exact ⟨H0, Finset.Subset.trans hsub (Finset.erase_subset u S), hw, hgt, by omega⟩
      · push Not at hlow
        right; exact ⟨S, le_refl _, ⟨by omega, hlow⟩, by omega, by omega⟩

lemma block_cut_any_eS {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n k hi Vlim : ℕ} (hn : n = 2 * k + 1) (hk : 1 ≤ k)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ hi)
    (hvz : ∀ S : Finset V, n ≤ S.card → GraphLib.IsTwoConnectedOn G S →
      ¬ (G.induce (S : Set V)).IsBipartite → ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ k)
    (any_eS : ℕ → ℕ)
    (hmono : ∀ a b, a ≤ b → b ≤ Vlim → any_eS a ≤ any_eS b)
    (h2 : 1 ≤ any_eS 2)
    (hsmall : ∀ m, 2 ≤ m → m ≤ n - 1 → m ≤ Vlim → m * (m - 1) / 2 ≤ any_eS m)
    (hbip : ∀ m, n ≤ m → m ≤ Vlim →
      (let a0 := min (m / 2) hi; m - a0 ≤ hi → a0 * (m - a0) ≤ any_eS m))
    (hvz_step : ∀ m, n ≤ m → m ≤ Vlim → any_eS (m - 1) + k ≤ any_eS m)
    (hcut : ∀ a b, 2 ≤ a → 2 ≤ b → a + b - 1 ≤ Vlim → any_eS a + any_eS b ≤ any_eS (a + b - 1)) :
    ∀ m : ℕ, m ≤ Vlim → ∀ S : Finset V, S.card = m → (G.induce (S : Set V)).edgeFinset.card ≤ any_eS m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmV S hSm
    by_cases hm1 : m ≤ 1
    · have := edge_induce_le_complete G S; rw [hSm] at this
      have : m * (m - 1) / 2 = 0 := by cases m with | zero => rfl | succ m' => cases m' with | zero => rfl | succ _ => omega
      omega
    · obtain ⟨Bs, hblks, hvsum, hesum, _⟩ := GraphLib.block_cut_decomp m (G.induce (S : Set V)) (by simp [Fintype.card_coe, hSm]) (by omega)
      let eBlk : Finset ↑S → ℕ := fun B => ((G.induce (S : Set V)).induce (B : Set ↑S)).edgeFinset.card
      let vBlk : Finset ↑S → ℕ := fun B => B.card - 1
      have hvsum' : (Bs.map vBlk).sum ≤ m - 1 := hvsum
      have hesum' : (G.induce (S : Set V)).edgeFinset.card = (Bs.map eBlk).sum := hesum
      have hlist : ∀ L : List (Finset ↑S), (∀ B ∈ L, GraphLib.IsBlock (G.induce (S : Set V)) B) →
          1 + (L.map vBlk).sum ≤ m → (L.map eBlk).sum ≤ any_eS (1 + (L.map vBlk).sum) := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons B L' ihL =>
          intro hBL hsumL
          have hB := hBL B List.mem_cons_self
          have hL' : ∀ B' ∈ L', GraphLib.IsBlock (G.induce (S : Set V)) B' := fun B' h => hBL B' (List.mem_cons_of_mem B h)
          have hBge2 : 2 ≤ B.card := GraphLib.card_ge_two_of_isBlock hB
          have hvb : vBlk B = B.card - 1 := rfl
          have hBlem : B.card ≤ m := by simp only [List.map_cons, List.sum_cons] at hsumL; omega
          have hBe : eBlk B ≤ any_eS B.card := by
            let B' : Finset V := B.map ⟨Subtype.val, Subtype.val_injective⟩
            have hBc : B'.card = B.card := Finset.card_map _
            have hmap : eBlk B = (G.induce (B' : Set V)).edgeFinset.card := GraphLib.card_edgeFinset_induce_map G S B
            rw [hmap]
            rcases hB with ⟨h2c, _⟩ | h2c
            · have h1 := edge_induce_le_complete G B'; rw [hBc, h2c] at h1; rw [h2c]; omega
            · have h2c' : GraphLib.IsTwoConnectedOn G B' := by
                rcases GraphLib.isBlock_map_val (G := G) (S := S) (Or.inr h2c) with ⟨h2', _⟩ | h
                · have h3 : 3 ≤ B.card := by simpa using h2c.1
                  change B'.card = 2 at h2'; omega
                · exact h
              by_cases hBn : B'.card ≤ n - 1
              · exact le_trans (edge_induce_le_complete G B') (by rw [← hBc]; exact hsmall B'.card (by omega) hBn (by omega))
              · by_cases hBbip : (G.induce (B' : Set V)).IsBipartite
                · obtain ⟨A0, B0, hdisj, hcov, hAind, hBind, heq⟩ := edge_induce_bipartite G B' hBbip
                  have hAc := hind A0 hAind; have hBc' := hind B0 hBind
                  have hsumAB : A0.card + B0.card = B'.card := by rw [← Finset.card_union_of_disjoint hdisj, hcov]
                  have hcr := crossE_le_mul G A0 B0
                  let aopt := min (B'.card / 2) hi
                  have haopt_le : A0.card * B0.card ≤ aopt * (B'.card - aopt) := by
                    by_cases hhalf : B'.card / 2 ≤ hi
                    · have ha : aopt = B'.card / 2 := min_eq_left hhalf
                      rw [ha]; exact mul_le_half_sq hsumAB
                    · have ha : aopt = hi := min_eq_right (by omega)
                      rw [ha]
                      have hhi_le : hi ≤ B'.card := by omega
                      have hB0_eq : B0.card = B'.card - A0.card := by omega
                      have hhi2 : 2 * hi < B'.card := by omega
                      rw [hB0_eq]; have hA_le : A0.card ≤ B'.card := by omega
                      zify [hhi_le, hA_le] at hAc hhi2 ⊢; nlinarith
                  rw [heq, ← hBc]; exact le_trans (le_trans hcr haopt_le) (hbip B'.card (by omega) (by omega) (by omega))
                · obtain ⟨u, huB', hdu⟩ := hvz B' (by omega) h2c' hBbip
                  have hce : (B'.erase u).card = B'.card - 1 := Finset.card_erase_of_mem huB'
                  have hrec := ih (B'.card - 1) (by omega) (by omega) (B'.erase u) hce
                  have her := edge_induce_erase G B' huB'
                  have hst := hvz_step B'.card (by omega) (by omega)
                  rw [← hBc]; omega
          have hihL := ihL hL' (by simp only [List.map_cons, List.sum_cons] at hsumL; omega)
          simp only [List.map_cons, List.sum_cons] at hsumL ⊢
          by_cases hL0 : (L'.map vBlk).sum = 0
          · have hLnil : L' = [] := by
              cases L' with
              | nil => rfl
              | cons B1 L1 => have := GraphLib.card_ge_two_of_isBlock (hL' B1 List.mem_cons_self); simp [vBlk] at hL0; omega
            subst hLnil; simp only [List.map_nil, List.sum_nil, add_zero]
            have : 1 + vBlk B = B.card := by omega
            rw [this]; exact hBe
          · have hc := hcut B.card (1 + (L'.map vBlk).sum) hBge2 (by omega) (by omega)
            have heq : B.card + (1 + (L'.map vBlk).sum) - 1 = 1 + (vBlk B + (L'.map vBlk).sum) := by omega
            rw [heq] at hc; omega
      rw [hesum']
      exact le_trans (hlist Bs hblks (by omega)) (hmono _ _ (by omega) hmV)

lemma block_cut_FA_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n k hi ts t_max Vlim : ℕ} (hn : n = 2 * k + 1) (hk : 1 ≤ k) (hts : 1 ≤ ts) (ht3 : 3 ≤ t_max)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ hi)
    (hvz : ∀ S : Finset V, n ≤ S.card → GraphLib.IsTwoConnectedOn G S →
      ¬ (G.induce (S : Set V)).IsBipartite → ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ k)
    (peel : ℕ → ℕ → ℕ)
    (hpeel_base : ∀ a b, a ≤ hi → b ≤ hi → (a < ts ∨ b < ts) → a * b ≤ peel a b)
    (hpeel_step : ∀ a b, ts ≤ a → ts ≤ b → a ≤ hi → b ≤ hi →
      peel (a - 1) b + (b + 1) / 2 ≤ peel a b ∧ peel a (b - 1) + (a + 1) / 2 ≤ peel a b)
    (nb : ℕ → ℕ)
    (hnb_base : ∀ m, m ≤ t_max → m * (m - 1) / 2 ≤ nb m)
    (hnb_step : ∀ m, t_max < m → nb (m - 1) + (m + 1) / 2 ≤ nb m)
    (FA : ℕ → ℕ)
    (hmono : ∀ a b, a ≤ b → b ≤ Vlim → FA a ≤ FA b)
    (h2 : 1 ≤ FA 2)
    (hbip_FA : ∀ m a b, 2 ≤ m → m ≤ Vlim → a + b = m → a ≤ hi → b ≤ hi → peel a b ≤ FA m)
    (hnb_FA : ∀ m, 2 ≤ m → m ≤ n - 1 → m ≤ Vlim → nb m ≤ FA m)
    (hvz_FA : ∀ m, n ≤ m → m ≤ Vlim → FA (m - 1) + k ≤ FA m)
    (hcut_FA : ∀ a b, 2 ≤ a → 2 ≤ b → a + b - 1 ≤ Vlim → FA a + FA b ≤ FA (a + b - 1)) :
    ∀ m : ℕ, m ≤ Vlim → ∀ S : Finset V, S.card = m →
      (∀ A B : Finset V, A ∪ B ⊆ S → ¬ IsAsymDFLYCore G ts A B) →
      (∀ H0 : Finset V, H0 ⊆ S → H0.card ≤ n - 1 → IsWilliamsonSet G H0 → H0.card ≤ t_max) →
      (G.induce (S : Set V)).edgeFinset.card ≤ FA m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmV S hSm hnoCore hnoWill
    by_cases hm1 : m ≤ 1
    · have := edge_induce_le_complete G S; rw [hSm] at this
      have : m * (m - 1) / 2 = 0 := by cases m with | zero => rfl | succ m' => cases m' with | zero => rfl | succ _ => omega
      omega
    · obtain ⟨Bs, hblks, hvsum, hesum, _⟩ := GraphLib.block_cut_decomp m (G.induce (S : Set V)) (by simp [Fintype.card_coe, hSm]) (by omega)
      let eBlk : Finset ↑S → ℕ := fun B => ((G.induce (S : Set V)).induce (B : Set ↑S)).edgeFinset.card
      let vBlk : Finset ↑S → ℕ := fun B => B.card - 1
      have hvsum' : (Bs.map vBlk).sum ≤ m - 1 := hvsum
      have hesum' : (G.induce (S : Set V)).edgeFinset.card = (Bs.map eBlk).sum := hesum
      have hlist : ∀ L : List (Finset ↑S), (∀ B ∈ L, GraphLib.IsBlock (G.induce (S : Set V)) B) →
          1 + (L.map vBlk).sum ≤ m → (L.map eBlk).sum ≤ FA (1 + (L.map vBlk).sum) := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons B L' ihL =>
          intro hBL hsumL
          have hB := hBL B List.mem_cons_self
          have hL' : ∀ B' ∈ L', GraphLib.IsBlock (G.induce (S : Set V)) B' := fun B' h => hBL B' (List.mem_cons_of_mem B h)
          have hBge2 : 2 ≤ B.card := GraphLib.card_ge_two_of_isBlock hB
          have hvb : vBlk B = B.card - 1 := rfl
          have hBlem : B.card ≤ m := by simp only [List.map_cons, List.sum_cons] at hsumL; omega
          have hBe : eBlk B ≤ FA B.card := by
            let B' : Finset V := B.map ⟨Subtype.val, Subtype.val_injective⟩
            have hBc : B'.card = B.card := Finset.card_map _
            have hB'sub : B' ⊆ S := fun v hv => by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
            have hmap : eBlk B = (G.induce (B' : Set V)).edgeFinset.card := GraphLib.card_edgeFinset_induce_map G S B
            rw [hmap]
            rcases hB with ⟨h2c, _⟩ | h2c
            · have h1 := edge_induce_le_complete G B'; rw [hBc, h2c] at h1; rw [h2c]; omega
            · have h2c' : GraphLib.IsTwoConnectedOn G B' := by
                rcases GraphLib.isBlock_map_val (G := G) (S := S) (Or.inr h2c) with ⟨h2', _⟩ | h
                · have h3 : 3 ≤ B.card := by simpa using h2c.1
                  change B'.card = 2 at h2'; omega
                · exact h
              by_cases hBbip : (G.induce (B' : Set V)).IsBipartite
              · obtain ⟨A0, B0, hdisj, hcov, hAind, hBind, heq⟩ := edge_induce_bipartite G B' hBbip
                have hAc := hind A0 hAind; have hBc' := hind B0 hBind
                have hsumAB : A0.card + B0.card = B'.card := by rw [← Finset.card_union_of_disjoint hdisj, hcov]
                rcases bip_peel_dichotomy G hts peel hpeel_base hpeel_step B'.card A0 B0 hsumAB hdisj hAc hBc' hAind hBind with hle | ⟨A, B1, hsub, hcore, _⟩
                · rw [heq, ← hBc]; exact le_trans hle (hbip_FA B'.card A0.card B0.card (by omega) (by omega) hsumAB hAc hBc')
                · exfalso; apply hnoCore A B1 ?_ hcore
                  rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Finset.Subset.trans (Finset.union_subset_union h1 h2) (hcov.symm ▸ hB'sub)
                  · exact Finset.Subset.trans (Finset.union_subset_union h1 h2) (by rw [Finset.union_comm]; exact hcov.symm ▸ hB'sub)
              · by_cases hBn : B'.card ≤ n - 1
                · rcases nonbip_peel_williamson G ht3 nb hnb_base hnb_step B'.card B' rfl with hle | ⟨H0, hsub, hw, hgt, hle'⟩
                  · rw [← hBc]; exact le_trans hle (hnb_FA B'.card (by omega) hBn (by omega))
                  · exfalso; have := hnoWill H0 (Finset.Subset.trans hsub hB'sub) (by omega) hw; omega
                · obtain ⟨u, huB', hdu⟩ := hvz B' (by omega) h2c' hBbip
                  have hce : (B'.erase u).card = B'.card - 1 := Finset.card_erase_of_mem huB'
                  have her_sub : B'.erase u ⊆ S := Finset.Subset.trans (Finset.erase_subset u B') hB'sub
                  have hrec := ih (B'.card - 1) (by omega) (by omega) (B'.erase u) hce
                    (fun A B1 hsub => hnoCore A B1 (Finset.Subset.trans hsub her_sub))
                    (fun H0 hsub => hnoWill H0 (Finset.Subset.trans hsub her_sub))
                  have her := edge_induce_erase G B' huB'
                  have hst := hvz_FA B'.card (by omega) (by omega)
                  rw [← hBc]; omega
          have hihL := ihL hL' (by simp only [List.map_cons, List.sum_cons] at hsumL; omega)
          simp only [List.map_cons, List.sum_cons] at hsumL ⊢
          by_cases hL0 : (L'.map vBlk).sum = 0
          · have hLnil : L' = [] := by
              cases L' with
              | nil => rfl
              | cons B1 L1 => have := GraphLib.card_ge_two_of_isBlock (hL' B1 List.mem_cons_self); simp [vBlk] at hL0; omega
            subst hLnil; simp only [List.map_nil, List.sum_nil, add_zero]
            have : 1 + vBlk B = B.card := by omega
            rw [this]; exact hBe
          · have hc := hcut_FA B.card (1 + (L'.map vBlk).sum) hBge2 (by omega) (by omega)
            have heq : B.card + (1 + (L'.map vBlk).sum) - 1 = 1 + (vBlk B + (L'.map vBlk).sum) := by omega
            rw [heq] at hc; omega
      rw [hesum']
      exact le_trans (hlist Bs hblks (by omega)) (hmono _ _ (by omega) hmV)

/-- **100% Airtight Hereditary Block-Cut DFLY Dichotomy (`t_exact7`, parameterized by `t_max`):**
For EVERY subset `S ⊆ S0` (`|S| ≤ Vlim`) where `S0` has no Williamson subset of size in `(t_max, n-1]`,
EITHER `e(G[S]) ≤ FA_t |S|`, OR `S` contains a `ts`-AsymDFLY core `(A, B)` (`A ∪ B ⊆ S`, `|A| ≤ hi, |B| ≤ hi`)
AND `e(G[S]) ≤ df_eS |A| |B| |S|`. -/
lemma block_cut_dfly_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n k hi ts t_max Vlim : ℕ} (hn : n = 2 * k + 1) (hk : 1 ≤ k) (hts : 1 ≤ ts) (ht3 : 3 ≤ t_max)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ hi)
    (hvz : ∀ S : Finset V, n ≤ S.card → GraphLib.IsTwoConnectedOn G S →
      ¬ (G.induce (S : Set V)).IsBipartite → ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ k)
    (peel : ℕ → ℕ → ℕ)
    (hpeel_base : ∀ a b, a ≤ hi → b ≤ hi → (a < ts ∨ b < ts) → a * b ≤ peel a b)
    (hpeel_step : ∀ a b, ts ≤ a → ts ≤ b → a ≤ hi → b ≤ hi →
      peel (a - 1) b + (b + 1) / 2 ≤ peel a b ∧ peel a (b - 1) + (a + 1) / 2 ≤ peel a b)
    (nb : ℕ → ℕ)
    (hnb_base : ∀ m, m ≤ t_max → m * (m - 1) / 2 ≤ nb m)
    (hnb_step : ∀ m, t_max < m → nb (m - 1) + (m + 1) / 2 ≤ nb m)
    (FA_t FA_full any_eS : ℕ → ℕ)
    (hany_bound : ∀ S : Finset V, S.card ≤ Vlim → (G.induce (S : Set V)).edgeFinset.card ≤ any_eS S.card)
    (hFA_le_full : ∀ m, m ≤ Vlim → FA_t m ≤ FA_full m)
    (hFA_mono : ∀ a b, a ≤ b → b ≤ Vlim → FA_t a ≤ FA_t b)
    (hFA_2 : 1 ≤ FA_t 2)
    (hFA_bip : ∀ m a b, 2 ≤ m → m ≤ Vlim → a + b = m → a ≤ hi → b ≤ hi → peel a b ≤ FA_t m)
    (hFA_nb : ∀ m, 2 ≤ m → m ≤ n - 1 → m ≤ Vlim → nb m ≤ FA_t m)
    (hFA_vz : ∀ m, n ≤ m → m ≤ Vlim → FA_t (m - 1) + k ≤ FA_t m)
    (hFA_cut : ∀ a b, 2 ≤ a → 2 ≤ b → a + b - 1 ≤ Vlim → FA_t a + FA_t b ≤ FA_t (a + b - 1))
    (rest : ℕ → ℕ → ℕ)
    (hrest_mono : ∀ s0 a b, 2 * ts ≤ s0 → s0 ≤ Vlim → a ≤ b → b ≤ Vlim - s0 + 1 → rest s0 a ≤ rest s0 b)
    (hrest_2 : ∀ s0, 2 * ts ≤ s0 → s0 ≤ Vlim → 1 ≤ rest s0 2)
    (hrest_le : ∀ s0 m, 2 * ts ≤ s0 → s0 ≤ Vlim → 2 ≤ m → m ≤ s0 → m ≤ Vlim - s0 + 1 → any_eS m ≤ rest s0 m)
    (hrest_gt : ∀ s0 m, 2 * ts ≤ s0 → s0 ≤ Vlim → s0 < m → m ≤ Vlim - s0 + 1 → FA_full m ≤ rest s0 m)
    (hrest_cut : ∀ s0 a b, 2 * ts ≤ s0 → s0 ≤ Vlim → 2 ≤ a → 2 ≤ b → a + b - 1 ≤ Vlim - s0 + 1 →
      rest s0 a + rest s0 b ≤ rest s0 (a + b - 1))
    (df_eS : ℕ → ℕ → ℕ → ℕ)
    (hdf_bip : ∀ a b s0 m, ts ≤ a → a ≤ b → b ≤ hi → a + b ≤ s0 → s0 ≤ m → m ≤ Vlim →
      maxBipPeel s0 a b hi + rest s0 (m - s0 + 1) ≤ df_eS a b m)
    (hdf_vz : ∀ a b s0 m, ts ≤ a → a ≤ b → b ≤ hi → n ≤ s0 → a + b < s0 → s0 ≤ m → m ≤ Vlim →
      df_eS a b (s0 - 1) + k + rest s0 (m - s0 + 1) ≤ df_eS a b m)
    (S0 : Finset V)
    (hnoWill : ∀ H0 : Finset V, H0 ⊆ S0 → H0.card ≤ n - 1 → IsWilliamsonSet G H0 → H0.card ≤ t_max) :
    ∀ m : ℕ, m ≤ Vlim → ∀ S : Finset V, S ⊆ S0 → S.card = m →
      (G.induce (S : Set V)).edgeFinset.card ≤ FA_t m ∨
      ∃ A B : Finset V, A ∪ B ⊆ S ∧ IsAsymDFLYCore G ts A B ∧ A.card ≤ hi ∧ B.card ≤ hi ∧
        (G.induce (S : Set V)).edgeFinset.card ≤ df_eS A.card B.card m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmV S hSS0 hSm
    by_cases hm1 : m ≤ 1
    · left; have := edge_induce_le_complete G S; rw [hSm] at this
      have : m * (m - 1) / 2 = 0 := by cases m with | zero => rfl | succ m' => cases m' with | zero => rfl | succ _ => omega
      omega
    · obtain ⟨Bs, hblks, hvsum, hesum, _⟩ := GraphLib.block_cut_decomp m (G.induce (S : Set V)) (by simp [Fintype.card_coe, hSm]) (by omega)
      let eBlk : Finset ↑S → ℕ := fun B => ((G.induce (S : Set V)).induce (B : Set ↑S)).edgeFinset.card
      let vBlk : Finset ↑S → ℕ := fun B => B.card - 1
      have hvsum' : (Bs.map vBlk).sum ≤ m - 1 := hvsum
      have hesum' : (G.induce (S : Set V)).edgeFinset.card = (Bs.map eBlk).sum := hesum
      -- Helper: bound any sublist of blocks using a superadditive dp
      have hlist_dp : ∀ (dp : ℕ → ℕ) (Mlim : ℕ),
          (∀ a b, 2 ≤ a → 2 ≤ b → a + b - 1 ≤ Mlim → dp a + dp b ≤ dp (a + b - 1)) →
          ∀ L : List (Finset ↑S), (∀ B ∈ L, GraphLib.IsBlock (G.induce (S : Set V)) B) →
          (∀ B ∈ L, eBlk B ≤ dp B.card) →
          1 + (L.map vBlk).sum ≤ Mlim →
          (L.map eBlk).sum ≤ dp (1 + (L.map vBlk).sum) := by
        intro dp Mlim hdp_cut L
        induction L with
        | nil => intro _ _ _; simp
        | cons B L' ihL =>
          intro hBL hBdp hsumL
          have hBge2 := GraphLib.card_ge_two_of_isBlock (hBL B List.mem_cons_self)
          have hvb : vBlk B = B.card - 1 := rfl
          have hBe := hBdp B List.mem_cons_self
          have hihL := ihL (fun B' h => hBL B' (List.mem_cons_of_mem B h))
            (fun B' h => hBdp B' (List.mem_cons_of_mem B h))
            (by simp only [List.map_cons, List.sum_cons] at hsumL; omega)
          simp only [List.map_cons, List.sum_cons] at hsumL ⊢
          by_cases hL0 : (L'.map vBlk).sum = 0
          · have hLnil : L' = [] := by
              cases L' with
              | nil => rfl
              | cons B1 L1 => have := GraphLib.card_ge_two_of_isBlock (hBL B1 (List.mem_cons_of_mem B List.mem_cons_self)); simp [vBlk] at hL0; omega
            subst hLnil; simp only [List.map_nil, List.sum_nil, add_zero]
            have : 1 + vBlk B = B.card := by omega
            rw [this]; exact hBe
          · have hc := hdp_cut B.card (1 + (L'.map vBlk).sum) hBge2 (by omega) (by omega)
            have heq : B.card + (1 + (L'.map vBlk).sum) - 1 = 1 + (vBlk B + (L'.map vBlk).sum) := by omega
            rw [heq] at hc; omega
      by_cases hall : ∀ B ∈ Bs, eBlk B ≤ FA_t B.card
      · left; rw [hesum']
        exact le_trans (hlist_dp FA_t m (fun a b ha hb hab => hFA_cut a b ha hb (by omega)) Bs hblks hall (by omega))
          (hFA_mono _ _ (by omega) hmV)
      · push Not at hall
        let Bad : List (Finset ↑S) := Bs.filter (fun B => decide (FA_t B.card < eBlk B))
        have hBad_ne : Bad ≠ [] := by
          obtain ⟨B0, hB0, hgt⟩ := hall
          intro hemp
          have hmem : B0 ∈ Bad := List.mem_filter.mpr ⟨hB0, decide_eq_true hgt⟩
          rw [hemp] at hmem; exact List.not_mem_nil hmem
        -- Pick B0 ∈ Bad with maximum cardinality s0 = B0.card!
        have hex_max : ∀ L : List (Finset ↑S), L ≠ [] → ∃ B0 ∈ L, ∀ B' ∈ L, B'.card ≤ B0.card := by
          intro L; induction L with
          | nil => intro h; exact absurd rfl h
          | cons x xs ihx =>
            intro _
            cases xs with
            | nil => exact ⟨x, List.mem_cons_self, fun B' h => by simp at h; subst h; exact le_refl _⟩
            | cons y ys =>
              obtain ⟨m0, hm0, hmax⟩ := ihx (List.cons_ne_nil y ys)
              by_cases hxm : x.card ≤ m0.card
              · exact ⟨m0, List.mem_cons_of_mem x hm0, fun B' h => by
                  rcases List.mem_cons.mp h with rfl | h'
                  · exact hxm
                  · exact hmax B' h'⟩
              · exact ⟨x, List.mem_cons_self, fun B' h => by
                  rcases List.mem_cons.mp h with rfl | h'
                  · exact le_refl _
                  · exact le_trans (hmax B' h') (by omega)⟩
        obtain ⟨B0, hB0_Bad, hB0_max⟩ := hex_max Bad hBad_ne
        have hB0_Bs : B0 ∈ Bs := (List.mem_filter.mp hB0_Bad).1
        have hB0_gt : FA_t B0.card < eBlk B0 :=
          of_decide_eq_true (List.mem_filter.mp hB0_Bad).2
        let s0 := B0.card
        change FA_t s0 < eBlk B0 at hB0_gt
        have hB0_blk := hblks B0 hB0_Bs
        have hs0_ge2 : 2 ≤ s0 := GraphLib.card_ge_two_of_isBlock hB0_blk
        -- Split Bs into B0 and Rest = Bs.erase B0!
        have hsplit_sum : ∀ f : Finset ↑S → ℕ, (Bs.map f).sum = f B0 + ((Bs.erase B0).map f).sum := fun f => by
          have hperm := List.perm_cons_erase hB0_Bs
          have h1 := (hperm.map f).sum_eq
          rw [List.map_cons, List.sum_cons] at h1; exact h1
        have hvsum_sp := hsplit_sum vBlk
        have hesum_sp := hsplit_sum eBlk
        have hvb0 : vBlk B0 = s0 - 1 := rfl
        have hs0_lem : s0 ≤ m := by omega
        -- Map B0 to B0' ⊆ S
        let B0' : Finset V := B0.map ⟨Subtype.val, Subtype.val_injective⟩
        have hB0'c : B0'.card = s0 := Finset.card_map _
        have hB0'sub : B0' ⊆ S := fun v hv => by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
        have hB0_e_eq : eBlk B0 = (G.induce (B0' : Set V)).edgeFinset.card :=
          GraphLib.card_edgeFinset_induce_map G S B0
        have hB0_2c : GraphLib.IsTwoConnectedOn G B0' := by
          rcases hB0_blk with ⟨h2c, _⟩ | h2c
          · exfalso; have h1 := edge_induce_le_complete G B0'; rw [hB0'c] at h1; rw [hB0_e_eq] at hB0_gt
            have hs02 : s0 = 2 := h2c; rw [hs02] at h1 hB0_gt; omega
          · rcases GraphLib.isBlock_map_val (G := G) (S := S) (Or.inr h2c) with ⟨h2', _⟩ | h
            · have h3 : 3 ≤ B0.card := by simpa using h2c.1
              change B0'.card = 2 at h2'; omega
            · exact h
        -- Helper to bound the remaining blocks Bs.erase B0 by rest s0 (m - s0 + 1) once 2 * ts ≤ s0:
        have hRest_le : 2 * ts ≤ s0 → ((Bs.erase B0).map eBlk).sum ≤ rest s0 (m - s0 + 1) := fun hs0_2ts => by
          have hRest_blks : ∀ B ∈ Bs.erase B0, GraphLib.IsBlock (G.induce (S : Set V)) B :=
            fun B hB => hblks B (List.mem_of_mem_erase hB)
          have hRest_each : ∀ B ∈ Bs.erase B0, eBlk B ≤ rest s0 B.card := fun B hB => by
            have hB_Bs := List.mem_of_mem_erase hB
            have hBge2 := GraphLib.card_ge_two_of_isBlock (hblks B hB_Bs)
            have hBsum : vBlk B ≤ ((Bs.erase B0).map vBlk).sum :=
              List.le_sum_of_mem (List.mem_map_of_mem hB)
            have hvbB : vBlk B = B.card - 1 := rfl
            have hB_lim : B.card ≤ Vlim - s0 + 1 := by omega
            by_cases hBle : B.card ≤ s0
            · let B' : Finset V := B.map ⟨Subtype.val, Subtype.val_injective⟩
              have hBc : B'.card = B.card := Finset.card_map _
              have hmap : eBlk B = (G.induce (B' : Set V)).edgeFinset.card :=
                GraphLib.card_edgeFinset_induce_map G S B
              rw [hmap]
              exact le_trans (hany_bound B' (by omega)) (by rw [hBc]; exact hrest_le s0 B.card hs0_2ts (by omega) hBge2 hBle hB_lim)
            · have hnotBad : B ∉ Bad := fun hmem => by have := hB0_max B hmem; omega
              have hleFA : eBlk B ≤ FA_t B.card := by
                by_contra hgt; push Not at hgt
                exact hnotBad (List.mem_filter.mpr ⟨hB_Bs, decide_eq_true hgt⟩)
              exact le_trans hleFA (le_trans (hFA_le_full B.card (by omega)) (hrest_gt s0 B.card hs0_2ts (by omega) (by omega) hB_lim))
          exact le_trans
            (hlist_dp (rest s0) (Vlim - s0 + 1) (fun a b ha hb hab => hrest_cut s0 a b hs0_2ts (by omega) ha hb hab)
              (Bs.erase B0) hRest_blks hRest_each (by omega))
            (hrest_mono s0 _ _ hs0_2ts (by omega) (by omega) (by omega))
        -- Now case-split on whether B0' is bipartite!
        by_cases hB0_bip : (G.induce (B0' : Set V)).IsBipartite
        · obtain ⟨A0, B1, hdisj, hcov, hAind, hBind, heq⟩ := edge_induce_bipartite G B0' hB0_bip
          have hAc := hind A0 hAind; have hBc := hind B1 hBind
          have hsumAB : A0.card + B1.card = s0 := by rw [← Finset.card_union_of_disjoint hdisj, hcov, hB0'c]
          rcases bip_peel_dichotomy G hts peel hpeel_base hpeel_step s0 A0 B1 hsumAB hdisj hAc hBc hAind hBind with hle | ⟨A, B, hsub, hcore, h2e⟩
          · exfalso
            have h1 := hFA_bip s0 A0.card B1.card hs0_ge2 (by omega) hsumAB hAc hBc
            rw [hB0_e_eq, heq] at hB0_gt; omega
          · have hAB_sub_B0' : A ∪ B ⊆ B0' := by
              rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Finset.Subset.trans (Finset.union_subset_union h1 h2) (by rw [hcov])
              · exact Finset.Subset.trans (Finset.union_subset_union h1 h2) (by rw [Finset.union_comm, hcov])
            have hAhi : A.card ≤ hi := hind A hcore.2.2.2.1
            have hBhi : B.card ≤ hi := hind B hcore.2.2.2.2.1
            have hAB_le_s0 : A.card + B.card ≤ s0 := by
              have := Finset.card_le_card hAB_sub_B0'; rw [Finset.card_union_of_disjoint hcore.1, hB0'c] at this; exact this
            have hB0_le : (G.induce (B0' : Set V)).edgeFinset.card ≤ maxBipPeel s0 A.card B.card hi := by
              rw [heq]
              rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact maxBipPeel_ge hsumAB (Finset.card_le_card h1) hAc (Finset.card_le_card h2) hBc (crossE_le_mul G A0 B1) (by rw [← hsumAB]; exact h2e)
              · exact maxBipPeel_ge (by omega : B1.card + A0.card = s0) (Finset.card_le_card h1) hBc (Finset.card_le_card h2) hAc
                  (by rw [Nat.mul_comm]; exact crossE_le_mul G A0 B1) (by rw [Nat.mul_comm B1.card A0.card]; omega)
            have hR := hRest_le (by have := hcore.2.1; have := hcore.2.2.1; omega)
            have htot := hdf_bip A.card B.card s0 m hcore.2.1 hcore.2.2.1 hBhi hAB_le_s0 hs0_lem hmV
            right; refine ⟨A, B, Finset.Subset.trans hAB_sub_B0' hB0'sub, hcore, hAhi, hBhi, ?_⟩
            rw [hesum', hesum_sp, hB0_e_eq]; omega
        · -- B0' is non-bipartite! Must have s0 >= n (else nonbip_peel_williamson gives e(B0') <= nb s0 <= FA_t s0 or Williamson > t_max)!
          have hs0_ge_n : n ≤ s0 := by
            by_contra hlt; push Not at hlt
            rcases nonbip_peel_williamson G ht3 nb hnb_base hnb_step s0 B0' hB0'c with hle | ⟨H0, hH0sub, hH0w, hgt, hle'⟩
            · have h2 := hFA_nb s0 hs0_ge2 (by omega) (by omega)
              rw [hB0_e_eq] at hB0_gt; omega
            · have := hnoWill H0 (Finset.Subset.trans hH0sub (Finset.Subset.trans hB0'sub hSS0)) (by omega) hH0w
              omega
          obtain ⟨u, huB0', hdu⟩ := hvz B0' (by omega) hB0_2c hB0_bip
          have hce : (B0'.erase u).card = s0 - 1 := by rw [Finset.card_erase_of_mem huB0', hB0'c]
          have her := edge_induce_erase G B0' huB0'
          have her_sub : B0'.erase u ⊆ S0 := Finset.Subset.trans (Finset.erase_subset u B0') (Finset.Subset.trans hB0'sub hSS0)
          rcases ih (s0 - 1) (by omega) (by omega) (B0'.erase u) her_sub hce with hleFA | ⟨A, B, hsub, hcore, hAhi, hBhi, hdf⟩
          · exfalso
            have h1 := hFA_vz s0 hs0_ge_n (by omega)
            rw [hB0_e_eq] at hB0_gt; omega
          · have hAB_lt_s0 : A.card + B.card < s0 := by
              have := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hcore.1, hce] at this; omega
            have hR := hRest_le (by have := hcore.2.1; have := hcore.2.2.1; omega)
            have htot := hdf_vz A.card B.card s0 m hcore.2.1 hcore.2.2.1 hBhi hs0_ge_n hAB_lt_s0 hs0_lem hmV
            right
            refine ⟨A, B, Finset.Subset.trans hsub (Finset.Subset.trans (Finset.erase_subset u B0') hB0'sub), hcore, hAhi, hBhi, ?_⟩
            rw [hesum', hesum_sp, hB0_e_eq]; omega

/-- `P_2`-free edge split for `H ⊆ S` (`S_lo = S \ H`): if every `w ∈ S` has at most 1 neighbor in `H`,
then `e(G[S]) ≤ e(G[S \ H]) + (S.card - H.card) + H.card / 2`.
Moreover, if `H ⊆ S \ C` (`C ⊆ S`) and `H` has no edges to `C`, then
`e(G[S]) ≤ e(G[S \ H]) + (S.card - C.card - H.card) + H.card / 2`. -/
lemma edge_split_Hbig {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S H : Finset V} (hHS : H ⊆ S)
    (hdeg1 : ∀ w ∈ S, (H.filter (G.Adj w)).card ≤ 1) :
    (G.induce (S : Set V)).edgeFinset.card ≤
      (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card + (S.card - H.card) + H.card / 2 ∧
    (∀ C : Finset V, C ⊆ S → Disjoint H C → (∀ u ∈ H, ∀ c ∈ C, ¬ G.Adj u c) →
      (G.induce (S : Set V)).edgeFinset.card ≤
        (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card + (S.card - C.card - H.card) + H.card / 2) := by
  have hd : Disjoint H (S \ H) := Finset.disjoint_sdiff
  have hcov : H ∪ (S \ H) = S := Finset.union_sdiff_of_subset hHS
  have hp := edge_induce_partition2 G hd hcov
  have hH_e : (G.induce (H : Set V)).edgeFinset.card ≤ H.card / 2 := by
    have h2 := sum_induce_deg_eq_twice_edges G H
    have hsum : ∑ u ∈ H, (H.filter (G.Adj u)).card ≤ H.card := by
      calc ∑ u ∈ H, (H.filter (G.Adj u)).card ≤ ∑ _u ∈ H, 1 := Finset.sum_le_sum (fun u hu => hdeg1 u (hHS hu))
        _ = H.card := by simp
    omega
  have hcr1 : crossE G H (S \ H) ≤ S.card - H.card := by
    rw [crossE_symm]; unfold crossE
    calc ∑ w ∈ S \ H, (H.filter (G.Adj w)).card ≤ ∑ _w ∈ S \ H, 1 := Finset.sum_le_sum (fun w hw => hdeg1 w (Finset.mem_sdiff.mp hw).1)
      _ = (S \ H).card := by simp
      _ = S.card - H.card := by have := Finset.card_sdiff_add_card_eq_card hHS; omega
  refine ⟨by omega, fun C hCS hHC hnoHC => ?_⟩
  have hcr2 : crossE G H (S \ H) ≤ S.card - C.card - H.card := by
    rw [crossE_symm]; unfold crossE
    have hsubC : C ⊆ S \ H := fun c hc => Finset.mem_sdiff.mpr ⟨hCS hc, Finset.disjoint_right.mp hHC hc⟩
    have hsp := (Finset.sum_sdiff hsubC (f := fun w => (H.filter (G.Adj w)).card)).symm
    have hC0 : ∑ c ∈ C, (H.filter (G.Adj c)).card = 0 :=
      Finset.sum_eq_zero (fun c hc => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u hu hadj => hnoHC u hu c hc hadj.symm)))
    have hrest : ∑ w ∈ (S \ H) \ C, (H.filter (G.Adj w)).card ≤ ((S \ H) \ C).card := by
      calc ∑ w ∈ (S \ H) \ C, (H.filter (G.Adj w)).card
          ≤ ∑ _w ∈ (S \ H) \ C, 1 := Finset.sum_le_sum (fun w hw => hdeg1 w (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1)
        _ = ((S \ H) \ C).card := by simp
    have hc1 := Finset.card_sdiff_add_card_eq_card hHS
    have hc2 := Finset.card_sdiff_add_card_eq_card hsubC
    omega
  omega

end OddFinDP


/-!
# Shared Closed-Form DP & Oracle Bridge Engine for Tiny Odd `r_o = 1` (`11 <= n <= 53`)

Self-contained engine bundled into `Q.R1.H4.R1.H3` (`11 <= n <= 29`) and `Q.R1.H4.R1.H4` (`31 <= n <= 53`):
1. Closed-form `peelCF`, `bestTsCF`, `nbCF`, `FATcf`, `anyCF`, `dfCF` + pure algebraic proofs
   of `peel`, `nb`, `rest`, `df` hypotheses of `OddFinDP.block_cut_dfly_dichotomy`.
2. 1D slope-monotonicity superadditivity (`superadd_of_slope_mono`) + `checkFA` / `checkOrder`
   boolean verifiers + soundness proofs (`checkFA_sound`, `checkOrder_sound`).
3. Oracle bridge (`close_order_of_certs`) turning `VZ11`, `EOOracle`, `CrossOracle`,
   `DFLYCrossOracle`, `WillCrossOracle`, and per-order `by decide` certificates into the final bound!
-/

namespace OddTinyClosure

open SimpleGraph Finset

/-! ### Section 1: Closed-Form Arithmetic Functions -/

def rClusterEff (L p q : ℕ) : ℕ :=
  if q < p then L
  else if L / 2 ≤ q ∧ 3 * (p - 1) < L then min (p - 1) L
  else if q < 2 * p - 1 then min L ((p * L) / (q + 1))
  else
    let pm := p - 1
    let t0 := L / (pm + q)
    let r := L % (pm + q)
    max (min pm L) (t0 * pm + (r - q))

def eOClean (n L : ℕ) : ℕ :=
  let k := (n - 1) / 2
  let M := (n - 5) / 2
  let ans := min (k * L) (L + 2 + (M / 3) * L + (M % 3) * ((L - 1) / 2))
  if n = 11 ∧ L = 13 then min ans 26 else ans

def alphaCap (n L world : ℕ) : ℕ :=
  let d := L - n
  let r := min ((L - 1) / 2) ((4 * L) / (d + 6))
  if world = 2 ∧ L = 19 then min r 7 else r

def alphaC1 (n L world : ℕ) : ℕ :=
  let a0 := alphaCap n L world
  let a1 := min a0 ((3 * L + 14) / 8)
  let a2 := if L = 13 then min a1 4 else a1
  if world = 1 ∧ L = 19 then min a2 6
  else if world = 2 ∧ L = 19 then min a2 7
  else a2

def alphaP2 (n L world : ℕ) : ℕ :=
  let a1 := alphaC1 n L world
  let p0 := if 4 ≤ L - n then L / 3 else (L + 4) / 3
  let p1 := if L = 15 then min p0 4
    else if L = 17 then min p0 5
    else if L = 21 then min p0 7
    else if L = 23 then min p0 8
    else if L = 29 then min p0 10
    else p0
  min a1 p1

def dflyCrForNp (np L a b cap hi : ℕ) : ℕ :=
  let kp := (np - 1) / 2
  let dp := L - np
  let b0 := (a + b) * cap
  let best := if kp + 1 ≤ a then min b0 ((2 * b * (dp + 4) + L) / 2) else b0
  let p := dp / 2 + 2
  let qA := min (dp / 2 + a) ((L - 1) / 2)
  let qB := min (dp / 2 + a + (if a < b then 1 else 0)) ((L - 1) / 2)
  let wA := rClusterEff L p qA
  let wB := rClusterEff L p qB
  let c1 := min (wA * a + (L - wA)) (a * cap)
  let c2 := min (wB * b + (L - wB)) (b * cap)
  let mf := min (a - 1) (kp - 2)
  let ncap := L - 2 * mf
  let wA2 := min wA ncap
  let wB2 := min wB ncap
  let cb0 := min (wA2 * a + (ncap - wA2)) (a * cap) + min (wB2 * b + (ncap - wB2)) (b * cap)
  let cb := if dp = 2 ∧ kp + 1 ≤ a then
    let cbu := if b = hi then 0
      else if b + 1 = hi ∧ (L = 13 ∨ L = 15 ∨ L = 17) then 2 * a + b + 4
      else if b + 2 = hi ∧ a = b ∧ (L = 13 ∨ L = 15 ∨ L = 17) then 2 * a + b + 4
      else 2 * a + 2 * b
    min cb0 cbu else cb0
  min best (max (max c1 c2) cb)

def dflyCrAllCap (n L a b ap cap world : ℕ) : ℕ :=
  let a1 := alphaC1 n L world
  let hi := (3 * n - 1) / 2
  let best := (a + b - 2) * ap + a1 + cap
  let r1 := dflyCrForNp n L a b cap hi
  let r2 := if L = n + 2 then r1 else dflyCrForNp (L - 2) L a b cap hi
  let r := min best (min r1 r2)
  if L = 19 ∧ a = 4 ∧ b = 4 then min r 40 else r

def willCrForNp (np L t cap : ℕ) : ℕ :=
  let kp := (np - 1) / 2
  let dp := L - np
  let b0 := t * cap
  let lo1 := dp + 4
  let hi1 := min (L - 1) (dp + t + 1)
  let lo2 := max 1 (np - t - 1)
  let hi2 := np - 4
  let len :=
    if lo1 ≤ hi1 then
      if lo2 ≤ hi2 ∧ lo2 ≤ hi1 + 1 ∧ lo1 ≤ hi2 + 1 then max hi1 hi2 - min lo1 lo2 + 1
      else hi1 - lo1 + 1
    else 0
  let b1 := if 4 ≤ t ∧ t ≤ L ∧ 0 < len ∧ len ≤ L + 1 then
      min b0 (((t - 1) * (L - len + 1)) / 2 + cap)
    else b0
  if 2 ≤ dp ∧ dp ≤ 12 ∧ dp + 7 ≤ 2 * kp ∧ dp + 6 ≤ t ∧ t ≤ 2 * kp ∧ t ≤ L + dp + 7 then
    min b1 (((t - 1) * (L - t + dp + 7) + 3 * cap) / 3)
  else b1

def willCrAllCap (n L t ap cap : ℕ) : ℕ :=
  let best := (t - 1) * ap + cap
  let r1 := willCrForNp n L t cap
  let r2 := if L = n + 2 then r1 else willCrForNp (L - 2) L t cap
  let r := min best (min r1 r2)
  if L = 19 ∧ 5 ≤ t then min r (5 * t) else r

def peelCF (ts a b : ℕ) : ℕ :=
  if a < ts ∨ b < ts then a * b
  else (a * b + (ts - 1) * max a b + min a b - (ts - 1)) / 2

def bestTsCF (hi ts m : ℕ) : ℕ :=
  let lo1 := max 1 (m - hi)
  let hi1 := min (ts - 1) (m / 2)
  let r1 := if lo1 ≤ hi1 then hi1 * (m - hi1) else 0
  let lo2 := max ts (m - hi)
  let hi2 := m / 2
  if lo2 ≤ hi2 then
    let c1 := peelCF ts lo2 (m - lo2)
    let c2 := peelCF ts hi2 (m - hi2)
    let c3 := let x := (m - ts + 2) / 2; if lo2 ≤ x ∧ x ≤ hi2 then peelCF ts x (m - x) else 0
    let c4 := let x := (m - ts + 3) / 2; if lo2 ≤ x ∧ x ≤ hi2 then peelCF ts x (m - x) else 0
    max r1 (max (max c1 c2) (max c3 c4))
  else r1

def sumHalfFloor (lo hi : ℕ) : ℕ :=
  if hi < lo then 0
  else
    let n1 := hi + 1
    (n1 / 2) * ((n1 + 1) / 2) - (lo / 2) * ((lo + 1) / 2)

def nbCF (t m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else if m ≤ t then m * (m - 1) / 2
  else t * (t - 1) / 2 + sumHalfFloor (t + 1) m

def FATcf (n k hi ts t m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else
    let bt := bestTsCF hi ts m
    if m ≤ n - 1 then max bt (nbCF t m)
    else
      let base := max (bestTsCF hi ts (n - 1)) (nbCF t (n - 1))
      max bt (base + k * (m - (n - 1)))

def anyCF (n k hi m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else if m ≤ n - 1 then m * (m - 1) / 2
  else
    let a := min (m / 2) hi
    let b := m - a
    max (k * (m - 1)) (if b ≤ hi then a * b else 0)

def dfCF (k hi a b m : ℕ) : ℕ :=
  max (OddFinDP.maxBipPeel m a b hi) (a * b + k * (m - a - b))

/-! ### Section 2: Pure Algebraic Proofs of DP Structural Hypotheses -/

private lemma peelCF_symm (ts a b : ℕ) : peelCF ts a b = peelCF ts b a := by
  unfold peelCF
  by_cases h : a < ts ∨ b < ts
  · have h' : b < ts ∨ a < ts := h.symm
    simp only [h, h', ↓reduceIte, Nat.mul_comm]
  · have h' : ¬ (b < ts ∨ a < ts) := fun hx => h hx.symm
    simp only [h, h', ↓reduceIte, Nat.mul_comm, max_comm, min_comm]

private lemma peelCF_base (ts a b : ℕ) (h : a < ts ∨ b < ts) : a * b ≤ peelCF ts a b := by
  unfold peelCF; simp only [h, ↓reduceIte, le_refl]

private lemma peelCF_step_left (ts a b : ℕ) (hts : 2 ≤ ts) (ha : ts ≤ a) (hb : ts ≤ b) :
    peelCF ts (a - 1) b + (b + 1) / 2 ≤ peelCF ts a b := by
  unfold peelCF
  have hnot : ¬ (a < ts ∨ b < ts) := by omega
  simp only [hnot, ↓reduceIte]
  by_cases ha1 : a - 1 < ts
  · have ha_eq : a = ts := by omega
    rw [ha_eq]
    have h1 : ts - 1 < ts ∨ b < ts := Or.inl (by omega)
    rw [if_pos h1]
    have hmax : max ts b = b := max_eq_right hb
    have hmin : min ts b = ts := min_eq_left hb
    rw [hmax, hmin]
    have hmul : ts * b = (ts - 1) * b + b := by cases ts with | zero => omega | succ t => simp [Nat.succ_mul]
    omega
  · have hnot' : ¬ (a - 1 < ts ∨ b < ts) := by omega
    rw [if_neg hnot']
    by_cases hle : a ≤ b
    · have h1 : max a b = b := max_eq_right hle
      have h2 : min a b = a := min_eq_left hle
      have h3 : max (a - 1) b = b := max_eq_right (by omega)
      have h4 : min (a - 1) b = a - 1 := min_eq_left (by omega)
      rw [h1, h2, h3, h4]
      have hmul : a * b = (a - 1) * b + b := by cases a with | zero => omega | succ a' => simp [Nat.succ_mul]
      have hge : ts - 1 ≤ (a - 1) * b + (ts - 1) * b + (a - 1) := by nlinarith
      omega
    · have h1 : max a b = a := max_eq_left (by omega)
      have h2 : min a b = b := min_eq_right (by omega)
      have h3 : max (a - 1) b = a - 1 := max_eq_left (by omega)
      have h4 : min (a - 1) b = b := min_eq_right (by omega)
      rw [h1, h2, h3, h4]
      have hmul : a * b = (a - 1) * b + b := by cases a with | zero => omega | succ a' => simp [Nat.succ_mul]
      have hmul2 : (ts - 1) * a = (ts - 1) * (a - 1) + (ts - 1) := by
        cases a with | zero => omega | succ a' => simp [Nat.mul_succ]
      have hge : ts - 1 ≤ (a - 1) * b + (ts - 1) * (a - 1) + b := by nlinarith
      omega

private lemma peelCF_step (ts a b : ℕ) (hts : 2 ≤ ts) (ha : ts ≤ a) (hb : ts ≤ b) :
    peelCF ts (a - 1) b + (b + 1) / 2 ≤ peelCF ts a b ∧
    peelCF ts a (b - 1) + (a + 1) / 2 ≤ peelCF ts a b := by
  refine ⟨peelCF_step_left ts a b hts ha hb, ?_⟩
  rw [peelCF_symm ts a (b - 1), peelCF_symm ts a b]
  exact peelCF_step_left ts b a hts hb ha

private lemma quad_mono_nat (m ts x y : ℕ) (hts : 1 ≤ ts) (htsm : ts ≤ m) (hx : x ≤ m) (hy : y ≤ m)
    (h1 : (y ≤ x ∧ 2 * x ≤ m - ts + 2) ∨ (x ≤ y ∧ m - ts + 2 ≤ 2 * x)) :
    y * (m - y) + (ts - 1) * (m - y) + y ≤ x * (m - x) + (ts - 1) * (m - x) + x := by
  rcases h1 with ⟨hle, hbd⟩ | ⟨hle, hbd⟩
  · zify [hts, htsm, hx, hy] at hle hbd ⊢
    nlinarith
  · zify [hts, htsm, hx, hy] at hle hbd ⊢
    nlinarith

private lemma peelCF_le_bestTsCF {hi ts m a b : ℕ} (hts : 1 ≤ ts) (hm : 2 ≤ m)
    (hsum : a + b = m) (ha : a ≤ hi) (hb : b ≤ hi) :
    peelCF ts a b ≤ bestTsCF hi ts m := by
  wlog hab : a ≤ b generalizing a b
  · rw [peelCF_symm]; exact this (by omega) hb ha (by omega)
  by_cases ha0 : a = 0
  · subst ha0; unfold peelCF; simp only [show (0 : ℕ) < ts ∨ b < ts from Or.inl (by omega), ↓reduceIte, zero_mul]
    exact Nat.zero_le _
  have ha_lo : max 1 (m - hi) ≤ a := by omega
  have ha_hi : a ≤ m / 2 := by omega
  unfold bestTsCF
  dsimp only
  by_cases hats : a < ts
  · have hlo1 : max 1 (m - hi) ≤ min (ts - 1) (m / 2) := by omega
    have hpeel : peelCF ts a b = a * (m - a) := by
      unfold peelCF; simp [hats, show b = m - a by omega]
    rw [hpeel]
    have hmono : a * (m - a) ≤ min (ts - 1) (m / 2) * (m - min (ts - 1) (m / 2)) := by
      set x := min (ts - 1) (m / 2)
      have h1 : a ≤ x := by omega
      have h2 : 2 * x ≤ m := by omega
      zify [show a ≤ m by omega, show x ≤ m by omega] at h1 h2 ⊢
      nlinarith
    have hr1 : a * (m - a) ≤ (if max 1 (m - hi) ≤ min (ts - 1) (m / 2) then min (ts - 1) (m / 2) * (m - min (ts - 1) (m / 2)) else 0) := by
      rw [if_pos hlo1]; exact hmono
    by_cases h2 : max ts (m - hi) ≤ m / 2
    · rw [if_pos h2]; exact le_trans hr1 (le_max_left _ _)
    · rw [if_neg h2]; exact hr1
  · have hlo2 : max ts (m - hi) ≤ m / 2 := by omega
    have htsm : ts ≤ m := by omega
    rw [if_pos hlo2]
    refine le_trans ?_ (le_max_right _ _)
    have hnum : ∀ x : ℕ, ts ≤ x → x ≤ m / 2 →
        peelCF ts x (m - x) = (x * (m - x) + (ts - 1) * (m - x) + x - (ts - 1)) / 2 := fun x hx1 hx2 => by
      unfold peelCF
      have h1 : ¬ (x < ts ∨ m - x < ts) := by omega
      have h2 : max x (m - x) = m - x := max_eq_right (by omega)
      have h3 : min x (m - x) = x := min_eq_left (by omega)
      rw [if_neg h1, h2, h3]
    have hquad : ∀ x y : ℕ, ts ≤ x → x ≤ m / 2 → ts ≤ y → y ≤ m / 2 →
        (y * (m - y) + (ts - 1) * (m - y) + y ≤ x * (m - x) + (ts - 1) * (m - x) + x) →
        peelCF ts y (m - y) ≤ peelCF ts x (m - x) := fun x y hx1 hx2 hy1 hy2 hle => by
      rw [hnum x hx1 hx2, hnum y hy1 hy2]; omega
    have hb_eq : b = m - a := by omega
    rw [hb_eq]
    set lo2 := max ts (m - hi)
    set hi2 := m / 2
    set p1 := (m - ts + 2) / 2
    set p2 := (m - ts + 3) / 2
    by_cases h1 : p1 < lo2
    · refine le_trans (hquad lo2 a (by omega) (by omega) (by omega) ha_hi
        (quad_mono_nat m ts lo2 a hts htsm (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · by_cases h2 : hi2 < p1
      · refine le_trans (hquad hi2 a (by omega) (by omega) (by omega) ha_hi
          (quad_mono_nat m ts hi2 a hts htsm (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)))
          (le_trans (le_max_right _ _) (le_max_left _ _))
      · by_cases h3 : p2 ≤ hi2
        · have hp1_in : lo2 ≤ p1 ∧ p1 ≤ hi2 := ⟨by omega, by omega⟩
          have hp2_in : lo2 ≤ p2 ∧ p2 ≤ hi2 := ⟨by omega, h3⟩
          by_cases hcmp : a ≤ p1
          · refine le_trans (hquad p1 a (by omega) (by omega) (by omega) ha_hi
              (quad_mono_nat m ts p1 a hts htsm (by omega) (by omega) (Or.inl ⟨hcmp, by omega⟩)))
              (le_trans (by rw [if_pos hp1_in]; exact le_max_left _ _) (le_max_right _ _))
          · refine le_trans (hquad p2 a (by omega) (by omega) (by omega) ha_hi
              (quad_mono_nat m ts p2 a hts htsm (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)))
              (le_trans (by rw [if_pos hp2_in]; exact le_max_right _ _) (le_max_right _ _))
        · refine le_trans (hquad hi2 a (by omega) (by omega) (by omega) ha_hi
            (quad_mono_nat m ts hi2 a hts htsm (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)))
            (le_trans (le_max_right _ _) (le_max_left _ _))

private lemma sumHalfFloor_succ (lo hi : ℕ) (h : lo ≤ hi + 1) :
    sumHalfFloor lo (hi + 1) = sumHalfFloor lo hi + (hi + 2) / 2 := by
  unfold sumHalfFloor
  dsimp only
  have hstep : ((hi + 2) / 2) * ((hi + 3) / 2) = ((hi + 1) / 2) * ((hi + 2) / 2) + (hi + 2) / 2 := by
    have : (hi + 3) / 2 = (hi + 1) / 2 + 1 := by omega
    rw [this, Nat.mul_succ, Nat.mul_comm]
  by_cases h0 : hi < lo
  · have heq : lo = hi + 1 := by omega
    subst heq
    have hnot : ¬ (hi + 1 < hi + 1) := by omega
    rw [if_neg hnot, if_pos h0, zero_add]
    have : hi + 1 + 1 = hi + 2 := by omega
    have : hi + 1 + 1 + 1 = hi + 3 := by omega
    rw [show hi + 1 + 1 = hi + 2 by omega, show hi + 2 + 1 = hi + 3 by omega, hstep]
    omega
  · have hnot : ¬ (hi + 1 < lo) := by omega
    rw [if_neg hnot, if_neg h0]
    have hmono : (lo / 2) * ((lo + 1) / 2) ≤ ((hi + 1) / 2) * ((hi + 2) / 2) :=
      Nat.mul_le_mul (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))
    rw [show hi + 1 + 1 = hi + 2 by omega, show hi + 2 + 1 = hi + 3 by omega, hstep]
    omega

private lemma nbCF_base (t m : ℕ) (hm : m ≤ t) : m * (m - 1) / 2 ≤ nbCF t m := by
  unfold nbCF
  by_cases hm1 : m ≤ 1
  · have : m * (m - 1) / 2 = 0 := by cases m with | zero => rfl | succ m' => cases m' with | zero => rfl | succ _ => omega
    rw [if_pos hm1]; omega
  · rw [if_neg hm1, if_pos hm]

private lemma nbCF_step (t m : ℕ) (ht : 3 ≤ t) (hm : t < m) :
    nbCF t (m - 1) + (m + 1) / 2 ≤ nbCF t m := by
  unfold nbCF
  have hm1 : ¬ (m ≤ 1) := by omega
  have hmt : ¬ (m ≤ t) := by omega
  have hm1' : ¬ (m - 1 ≤ 1) := by omega
  rw [if_neg hm1, if_neg hmt, if_neg hm1']
  by_cases heq : m - 1 ≤ t
  · have hme : m = t + 1 := by omega
    subst hme
    rw [if_pos (by omega : t + 1 - 1 ≤ t), Nat.add_sub_cancel]
    have hsh := sumHalfFloor_succ (t + 1) t (by omega)
    have hzero : sumHalfFloor (t + 1) t = 0 := by unfold sumHalfFloor; rw [if_pos (by omega)]
    rw [hzero, zero_add] at hsh
    rw [hsh]
  · rw [if_neg heq]
    have hsh := sumHalfFloor_succ (t + 1) (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at hsh
    rw [hsh]; omega

private lemma superadd_of_slope_mono (f : ℕ → ℕ) (Vlim : ℕ)
    (hslope : ∀ m, 2 ≤ m → m < Vlim → f m * m ≤ f (m + 1) * (m - 1)) :
    ∀ a b, 2 ≤ a → 2 ≤ b → a + b - 1 ≤ Vlim → f a + f b ≤ f (a + b - 1) := by
  have hgen : ∀ x y, 2 ≤ x → x ≤ y → y ≤ Vlim → f x * (y - 1) ≤ f y * (x - 1) := by
    intro x y hx hxy hyV
    induction y with
    | zero => omega
    | succ y' ih =>
      by_cases hxy' : x = y' + 1
      · subst hxy'; exact le_refl _
      · have h1 := ih (by omega) (by omega)
        have h2 := hslope y' (by omega) (by omega)
        have hmul1 : f x * y' * (y' - 1) ≤ f y' * (x - 1) * y' := by
          calc f x * y' * (y' - 1) = (f x * (y' - 1)) * y' := by ring
            _ ≤ (f y' * (x - 1)) * y' := Nat.mul_le_mul_right y' h1
        have hmul2 : f y' * (x - 1) * y' ≤ f (y' + 1) * (x - 1) * (y' - 1) := by
          calc f y' * (x - 1) * y' = (f y' * y') * (x - 1) := by ring
            _ ≤ (f (y' + 1) * (y' - 1)) * (x - 1) := Nat.mul_le_mul_right (x - 1) h2
            _ = f (y' + 1) * (x - 1) * (y' - 1) := by ring
        have hpos : 0 < y' - 1 := by omega
        exact Nat.le_of_mul_le_mul_right (le_trans hmul1 hmul2) hpos
  intro a b ha hb hab
  have h1 := hgen a (a + b - 1) ha (by omega) hab
  have h2 := hgen b (a + b - 1) hb (by omega) hab
  have hsum : (f a + f b) * (a + b - 2) ≤ f (a + b - 1) * (a + b - 2) := by
    have : a + b - 1 - 1 = a + b - 2 := by omega
    rw [this] at h1 h2
    have hadd : (a - 1) + (b - 1) = a + b - 2 := by omega
    nlinarith
  exact Nat.le_of_mul_le_mul_right hsum (by omega)

private lemma mono_of_slope_mono (f : ℕ → ℕ) (Vlim : ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hslope : ∀ m, 2 ≤ m → m < Vlim → f m * m ≤ f (m + 1) * (m - 1)) :
    ∀ a b, a ≤ b → b ≤ Vlim → f a ≤ f b := by
  have hstep : ∀ m, m < Vlim → f m ≤ f (m + 1) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [hf0]; exact Nat.zero_le _
    · by_cases hm1 : m = 1
      · subst hm1; rw [hf1]; exact Nat.zero_le _
      · have hs := hslope m (by omega) hm
        have hle : f m * (m - 1) ≤ f m * m := Nat.mul_le_mul_left _ (by omega)
        exact Nat.le_of_mul_le_mul_right (le_trans hle hs) (by omega)
  intro a b hab hbV
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b' ih =>
    by_cases heq : a = b' + 1
    · subst heq; exact le_refl _
    · exact le_trans (ih (by omega) (by omega)) (hstep b' (by omega))

private lemma prod_le_half_prod (m a : ℕ) (ha : a ≤ m) : a * (m - a) ≤ (m / 2) * (m - m / 2) := by
  set q := m / 2
  have h1 : 2 * q ≤ m := by omega
  have h2 : m ≤ 2 * q + 1 := by omega
  have hqm : q ≤ m := by omega
  zify [ha, hqm] at h1 h2 ⊢
  have hrem : (m : ℤ) - 2 * q = 0 ∨ (m : ℤ) - 2 * q = 1 := by omega
  rcases hrem with h0 | h1'
  · nlinarith [sq_nonneg ((a : ℤ) - q)]
  · by_cases hlt : (a : ℤ) ≤ q
    · nlinarith
    · have : (q : ℤ) + 1 ≤ a := by omega
      nlinarith

private lemma mul_pair_le_maxBipPeel_opt {s0 a b hi a1 b1 : ℕ}
    (ha1_lo : a ≤ a1) (ha1_hi : a1 ≤ hi) (hb1_lo : b ≤ b1) (hb1_hi : b1 ≤ hi) (hsum : a1 + b1 = s0) :
    let lo := max a (s0 - hi)
    let hi0 := min hi (s0 - b)
    let a0 := min hi0 (max lo (s0 / 2))
    lo ≤ hi0 ∧ a1 * b1 ≤ a0 * (s0 - a0) := by
  intro lo hi0 a0
  have h1 : lo ≤ a1 := by omega
  have h2 : a1 ≤ hi0 := by omega
  refine ⟨by omega, ?_⟩
  rw [show b1 = s0 - a1 by omega]
  by_cases hmid : s0 / 2 < lo
  · have ha0_eq : a0 = lo := by omega
    rw [ha0_eq]
    have h2lo : s0 ≤ 2 * lo := by omega
    zify [show a1 ≤ s0 by omega, show lo ≤ s0 by omega] at h1 h2lo ⊢
    nlinarith
  · by_cases hmid2 : hi0 < s0 / 2
    · have ha0_eq : a0 = hi0 := by omega
      rw [ha0_eq]
      have h2hi : 2 * hi0 ≤ s0 := by omega
      zify [show a1 ≤ s0 by omega, show hi0 ≤ s0 by omega] at h2 h2hi ⊢
      nlinarith
    · have ha0_eq : a0 = s0 / 2 := by omega
      rw [ha0_eq]
      exact prod_le_half_prod s0 a1 (by omega)

private lemma small_bip_peel_le {a b a0 b0 k s0 : ℕ}
    (ha : a ≤ a0) (hb : b ≤ b0) (hsum : a0 + b0 = s0) (h1 : a0 + 1 ≤ 2 * k) (h2 : b0 + 1 ≤ 2 * k) :
    a0 * b0 + a * b + (s0 - a - b) ≤ 2 * (a * b + k * (s0 - a - b)) := by
  have hsub : a0 - a + (b0 - b) = s0 - a - b := by omega
  have hba : a + b ≤ s0 := by omega
  have ha' : (a : ℤ) ≤ a0 := by omega
  have hb' : (b : ℤ) ≤ b0 := by omega
  zify [ha, hb, hba, show a ≤ s0 by omega, show b ≤ s0 - a by omega] at h1 h2 hsub hsum ⊢
  nlinarith

private lemma prod_extend_ge {k hi a0 b0 s0 m : ℕ}
    (_hsum : a0 + b0 = s0) (hle : s0 ≤ m) (ha : 2 * k ≤ a0) (hb : b0 ≤ hi) (hhi : 2 * k ≤ hi) (hcap : ¬ b0 + (m - s0) ≤ hi) :
    a0 * b0 + 2 * k * (m - s0) ≤ (a0 + (m - s0 - (hi - b0))) * hi := by
  set d1 := hi - b0
  set d2 := m - s0 - d1
  have hhi_eq : hi = b0 + d1 := by omega
  have hms_eq : m - s0 = d1 + d2 := by omega
  rw [hhi_eq, hms_eq]
  have h1 : d1 * (2 * k) ≤ d1 * a0 := Nat.mul_le_mul_left d1 ha
  have h2 : d2 * (2 * k) ≤ d2 * (b0 + d1) := Nat.mul_le_mul_left d2 (by omega)
  nlinarith

private lemma maxBipPeel_add_k_le_dfCF {k hi a b s0 m : ℕ}
    (hk : 1 ≤ k) (hhi : hi = 3 * k + 1) (hab : a ≤ b) (hb : b ≤ hi)
    (hs0 : a + b ≤ s0) (hm : s0 ≤ m) (hmV : m ≤ 6 * k - 1) :
    OddFinDP.maxBipPeel s0 a b hi + k * (m - s0) ≤ dfCF k hi a b m := by
  unfold dfCF
  unfold OddFinDP.maxBipPeel
  dsimp only
  set lo := max a (s0 - hi)
  set hi0 := min hi (s0 - b)
  by_cases hbad : hi0 < lo
  · rw [if_pos hbad, zero_add]
    exact le_trans (by omega : k * (m - s0) ≤ a * b + k * (m - a - b)) (le_max_right _ _)
  · rw [if_neg hbad]
    set a0 := min hi0 (max lo (s0 / 2))
    set b0 := s0 - a0
    have ha0_ge : a ≤ a0 := by omega
    have ha0_le : a0 ≤ hi := by omega
    have hb0_ge : b ≤ b0 := by omega
    have hb0_le : b0 ≤ hi := by omega
    have hsum0 : a0 + b0 = s0 := by omega
    by_cases hsmall : a0 < 2 * k ∧ b0 < 2 * k
    · have h1 : a0 * b0 + a * b + (s0 - a - b) ≤ 2 * (a * b + k * (s0 - a - b)) :=
        small_bip_peel_le ha0_ge hb0_ge hsum0 (by omega) (by omega)
      have h2 : min (a0 * b0) ((a0 * b0 + a * b + (s0 - a - b)) / 2) ≤ a * b + k * (s0 - a - b) :=
        le_trans (min_le_right _ _) (by omega)
      have h3 : a * b + k * (s0 - a - b) + k * (m - s0) = a * b + k * (m - a - b) := by
        have : (s0 - a - b) + (m - s0) = m - a - b := by omega
        rw [add_assoc, ← Nat.mul_add, this]
      exact le_trans (by omega : min (a0 * b0) ((a0 * b0 + a * b + (s0 - a - b)) / 2) + k * (m - s0) ≤ a * b + k * (m - a - b)) (le_max_right _ _)
    · have hbig : 2 * k ≤ a0 ∨ 2 * k ≤ b0 := by omega
      have hex_ext : ∃ a1 b1 : ℕ, a ≤ a1 ∧ a1 ≤ hi ∧ b ≤ b1 ∧ b1 ≤ hi ∧ a1 + b1 = m ∧
          a0 * b0 + 2 * k * (m - s0) ≤ a1 * b1 := by
        rcases hbig with ha2k | hb2k
        · let b1 := min hi (b0 + (m - s0))
          let a1 := m - b1
          refine ⟨a1, b1, by omega, by omega, by omega, by omega, by omega, ?_⟩
          by_cases hcap : b0 + (m - s0) ≤ hi
          · have hb1e : b1 = b0 + (m - s0) := min_eq_right hcap
            have ha1e : a1 = a0 := by omega
            rw [ha1e, hb1e]; nlinarith
          · have hb1e : b1 = hi := min_eq_left (by omega)
            have ha1e : a1 = a0 + (m - s0 - (hi - b0)) := by omega
            rw [ha1e, hb1e]
            exact prod_extend_ge hsum0 hm ha2k hb0_le (by omega) hcap
        · let a1 := min hi (a0 + (m - s0))
          let b1 := m - a1
          refine ⟨a1, b1, by omega, by omega, by omega, by omega, by omega, ?_⟩
          by_cases hcap : a0 + (m - s0) ≤ hi
          · have ha1e : a1 = a0 + (m - s0) := min_eq_right hcap
            have hb1e : b1 = b0 := by omega
            rw [ha1e, hb1e]; nlinarith
          · have ha1e : a1 = hi := min_eq_left (by omega)
            have hb1e : b1 = b0 + (m - s0 - (hi - a0)) := by omega
            rw [ha1e, hb1e, Nat.mul_comm hi, Nat.mul_comm a0 b0]
            exact prod_extend_ge (by omega : b0 + a0 = s0) hm hb2k ha0_le (by omega) hcap
      obtain ⟨a1, b1, ha1_lo, ha1_hi, hb1_lo, hb1_hi, hsum1, hprod⟩ := hex_ext
      obtain ⟨hlo_le, hopt⟩ := mul_pair_le_maxBipPeel_opt ha1_lo ha1_hi hb1_lo hb1_hi hsum1
      set loM := max a (m - hi)
      set hiM := min hi (m - b)
      set aM := min hiM (max loM (m / 2))
      have hnotbadM : ¬ (hiM < loM) := by omega
      refine le_trans ?_ (le_max_left _ _)
      rw [if_neg hnotbadM]
      have hprodM : a0 * b0 + 2 * k * (m - s0) ≤ aM * (m - aM) := le_trans hprod hopt
      have h1 : min (a0 * b0) ((a0 * b0 + a * b + (s0 - a - b)) / 2) + k * (m - s0) ≤ aM * (m - aM) := by
        have := min_le_left (a0 * b0) ((a0 * b0 + a * b + (s0 - a - b)) / 2); nlinarith
      have h2 : min (a0 * b0) ((a0 * b0 + a * b + (s0 - a - b)) / 2) + k * (m - s0) ≤
          (aM * (m - aM) + a * b + (m - a - b)) / 2 := by
        have := min_le_right (a0 * b0) ((a0 * b0 + a * b + (s0 - a - b)) / 2)
        have h2k : 2 * k * (m - s0) = 2 * (k * (m - s0)) := by rw [mul_assoc]
        omega
      exact le_min h1 h2

private lemma dfCF_vz_step {k hi a b s0 m : ℕ}
    (hk : 1 ≤ k) (hhi : hi = 3 * k + 1) (hab : a ≤ b) (hb : b ≤ hi)
    (hs0 : a + b < s0) (hm : s0 ≤ m) (hmV : m ≤ 6 * k - 1) :
    dfCF k hi a b (s0 - 1) + k + k * (m - s0) ≤ dfCF k hi a b m := by
  have hk_add : k + k * (m - s0) = k * (m - (s0 - 1)) := by
    have : m - (s0 - 1) = 1 + (m - s0) := by omega
    rw [this, Nat.mul_add, Nat.mul_one]
  rw [add_assoc, hk_add]
  unfold dfCF
  rcases max_choice (OddFinDP.maxBipPeel (s0 - 1) a b hi) (a * b + k * (s0 - 1 - a - b)) with hL | hR
  · rw [hL]; exact maxBipPeel_add_k_le_dfCF hk hhi hab hb (by omega) (by omega) hmV
  · rw [hR]
    have heq : a * b + k * (s0 - 1 - a - b) + k * (m - (s0 - 1)) = a * b + k * (m - a - b) := by
      have : (s0 - 1 - a - b) + (m - (s0 - 1)) = m - a - b := by omega
      rw [add_assoc, ← Nat.mul_add, this]
    rw [heq]; exact le_max_right _ _

private lemma restCF_le_any {n k hi s0 m : ℕ}
    (hn : n = 2 * k + 1) (hk : 2 ≤ k) (hm2 : 2 ≤ m) (hms0 : m ≤ s0) (hmR : m ≤ 3 * n - 4 - s0 + 1) :
    anyCF n k hi m ≤ k * (m - 1) := by
  have hm3k : m ≤ 3 * k := by omega
  unfold anyCF
  have hm1 : ¬ (m ≤ 1) := by omega
  rw [if_neg hm1]
  by_cases hmn : m ≤ n - 1
  · rw [if_pos hmn]
    have : m * (m - 1) ≤ 2 * (k * (m - 1)) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right (m - 1) (by omega)
    omega
  · rw [if_neg hmn]
    dsimp only
    refine max_le (le_refl _) ?_
    split_ifs with hbh
    · have h1 : min (m / 2) hi * (m - min (m / 2) hi) ≤ (m / 2) * (m - m / 2) :=
        prod_le_half_prod m (min (m / 2) hi) (by omega)
      have h2 : 4 * ((m / 2) * (m - m / 2)) ≤ m * m := by
        set q := m / 2
        have hqm : q ≤ m := by omega
        zify [hqm]
        nlinarith [sq_nonneg ((m : ℤ) - 2 * q)]
      have hm4 : 4 ≤ m := by omega
      have h3 : m * m ≤ 4 * (k * (m - 1)) := by
        zify [show 1 ≤ m by omega] at hm3k hm4 hk ⊢; nlinarith
      have h4 : 4 * (min (m / 2) hi * (m - min (m / 2) hi)) ≤ 4 * (k * (m - 1)) := by omega
      exact Nat.le_of_mul_le_mul_left h4 (by omega)
    · exact Nat.zero_le _

private lemma anyCF_small {n k hi m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n - 1) :
    m * (m - 1) / 2 ≤ anyCF n k hi m := by
  unfold anyCF; rw [if_neg (by omega), if_pos hmn]

private lemma anyCF_bip {n k hi m : ℕ} (hn : n = 2 * k + 1) (hk : 1 ≤ k) (hm : n ≤ m)
    (hmh : m - min (m / 2) hi ≤ hi) :
    min (m / 2) hi * (m - min (m / 2) hi) ≤ anyCF n k hi m := by
  unfold anyCF
  rw [if_neg (by omega), if_neg (by omega)]
  dsimp only
  rw [if_pos hmh]
  exact le_max_right _ _

/-! ### Section 3: Structural-Recursion Range Quantifier & Finite Certificates -/

def allRangeLin (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | fuel + 1, f => f lo && allRangeLin (lo + 1) fuel f

def allRangeAux : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | _, _, 0, _ => true
  | _, lo, 1, f => f lo
  | 0, _, _, _ => true
  | fuel + 1, lo, len, f =>
    let half := len / 2
    allRangeAux fuel lo half f && allRangeAux fuel (lo + half) (len - half) f

/-- Exact binary-split range quantifier (depth <= 10 for len <= 1024, ZERO wasted iterations!). -/
def allRange (lo len : ℕ) (f : ℕ → Bool) : Bool :=
  if len.ble 1024 then allRangeAux 10 lo len f
  else allRangeLin lo len f

private lemma allRangeLin_sound (lo fuel : ℕ) (f : ℕ → Bool) :
    allRangeLin lo fuel f = true → ∀ x, lo ≤ x → x < lo + fuel → f x = true := by
  induction fuel generalizing lo with
  | zero => intro _ x h1 h2; omega
  | succ n ih =>
    intro h x h1 h2
    simp only [allRangeLin, Bool.and_eq_true] at h
    by_cases heq : x = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 x (by omega) (by omega)

private lemma allRangeLin_of_forall (lo fuel : ℕ) (f : ℕ → Bool) :
    (∀ x, lo ≤ x → x < lo + fuel → f x = true) → allRangeLin lo fuel f = true := by
  induction fuel generalizing lo with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [allRangeLin, Bool.and_eq_true]
    exact ⟨h lo (le_refl _) (by omega), ih (lo + 1) (fun x h1 h2 => h x (by omega) (by omega))⟩

private lemma allRangeAux_sound (fuel lo len : ℕ) (f : ℕ → Bool) (hlen : len ≤ 2 ^ fuel) :
    allRangeAux fuel lo len f = true → ∀ x, lo ≤ x → x < lo + len → f x = true := by
  induction fuel generalizing lo len with
  | zero =>
    intro h x h1 h2
    have hl1 : len = 1 := by simp at hlen; omega
    subst hl1
    have hx : x = lo := by omega
    rw [hx]; exact h
  | succ d ih =>
    intro h x h1 h2
    match len with
    | 0 => omega
    | 1 =>
      have hx : x = lo := by omega
      rw [hx]; exact h
    | m + 2 =>
      simp only [allRangeAux, Bool.and_eq_true] at h
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      have hhalf1 : (m + 2) / 2 ≤ 2 ^ d := by omega
      have hhalf2 : (m + 2) - (m + 2) / 2 ≤ 2 ^ d := by omega
      by_cases hlt : x < lo + (m + 2) / 2
      · exact ih lo ((m + 2) / 2) hhalf1 h.1 x h1 hlt
      · exact ih (lo + (m + 2) / 2) ((m + 2) - (m + 2) / 2) hhalf2 h.2 x (by omega) (by omega)

private lemma allRangeAux_of_forall (fuel lo len : ℕ) (f : ℕ → Bool) :
    (∀ x, lo ≤ x → x < lo + len → f x = true) → allRangeAux fuel lo len f = true := by
  induction fuel generalizing lo len with
  | zero =>
    intro h
    match len with
    | 0 => rfl
    | 1 => exact h lo (le_refl _) (by omega)
    | _ + 2 => rfl
  | succ d ih =>
    intro h
    match len with
    | 0 => rfl
    | 1 => exact h lo (le_refl _) (by omega)
    | m + 2 =>
      simp only [allRangeAux, Bool.and_eq_true]
      exact ⟨ih lo ((m + 2) / 2) (fun x h1 h2 => h x h1 (by omega)),
             ih (lo + (m + 2) / 2) ((m + 2) - (m + 2) / 2) (fun x h1 h2 => h x (by omega) (by omega))⟩

private lemma allRange_sound (lo len : ℕ) (f : ℕ → Bool) :
    allRange lo len f = true → ∀ x, lo ≤ x → x < lo + len → f x = true := by
  intro h x h1 h2
  unfold allRange at h
  split_ifs at h with h1024
  · rw [Nat.ble_eq] at h1024
    exact allRangeAux_sound 10 lo len f (by norm_num; exact h1024) h x h1 h2
  · exact allRangeLin_sound lo len f h x h1 h2

theorem allRange_of_forall {lo len : ℕ} {f : ℕ → Bool}
    (h : ∀ x, lo ≤ x → x < lo + len → f x = true) : allRange lo len f = true := by
  unfold allRange
  split_ifs with h1024
  · exact allRangeAux_of_forall 10 lo len f h
  · exact allRangeLin_of_forall lo len f h

theorem allRange_mono {lo len : ℕ} {f g : ℕ → Bool}
    (hfg : ∀ x, f x = true → g x = true) (h : allRange lo len f = true) :
    allRange lo len g = true :=
  allRange_of_forall (fun x h1 h2 => hfg x (allRange_sound lo len f h x h1 h2))

theorem allRange_append {lo len1 len2 : ℕ} {f : ℕ → Bool}
    (h1 : allRange lo len1 f = true) (h2 : allRange (lo + len1) len2 f = true) :
    allRange lo (len1 + len2) f = true :=
  allRange_of_forall (fun x hx1 hx2 => by
    by_cases hlt : x < lo + len1
    · exact allRange_sound lo len1 f h1 x hx1 hlt
    · exact allRange_sound (lo + len1) len2 f h2 x (by omega) (by omega))

theorem allRange_cons {lo len : ℕ} {f : ℕ → Bool}
    (h0 : f lo = true) (h1 : allRange (lo + 1) len f = true) :
    allRange lo (len + 1) f = true :=
  allRange_of_forall (fun x hx1 hx2 => by
    by_cases heq : x = lo
    · subst heq; exact h0
    · exact allRange_sound (lo + 1) len f h1 x (by omega) (by omega))

theorem allRange_single {lo : ℕ} {f : ℕ → Bool} (h : f lo = true) : allRange lo 1 f = true :=
  allRange_of_forall (fun x hx1 hx2 => by
    have hx : x = lo := by omega
    rw [hx]; exact h)

theorem allRange_append_eq {lo1 len1 lo2 len2 len : ℕ} {f : ℕ → Bool}
    (hlo : lo1 + len1 = lo2) (hlen : len1 + len2 = len)
    (h1 : allRange lo1 len1 f = true) (h2 : allRange lo2 len2 f = true) :
    allRange lo1 len f = true := by
  subst hlo; subst hlen; exact allRange_append h1 h2

theorem allRange_cons_eq {lo lo1 len len1 : ℕ} {f : ℕ → Bool}
    (hlo : lo + 1 = lo1) (hlen : len + 1 = len1)
    (h0 : f lo = true) (h1 : allRange lo1 len f = true) :
    allRange lo len1 f = true := by
  subst hlo; subst hlen; exact allRange_cons h0 h1

/-- 1D verification of all `anyCF` and `FATcf` DP invariants for a single odd `n` and `ts`. -/
def checkFA (n ts : ℕ) : Bool :=
  let k := (n - 1) / 2
  let hi := (3 * n - 1) / 2
  let Vlim := 3 * n - 4
  let okAny :=
    decide (1 ≤ anyCF n k hi 2) &&
    allRange 2 (Vlim - 2) (fun m => decide (anyCF n k hi m * m ≤ anyCF n k hi (m + 1) * (m - 1))) &&
    allRange n (Vlim + 1 - n) (fun m => decide (anyCF n k hi (m - 1) + k ≤ anyCF n k hi m))
  let okFA := allRange 3 (n - 3) (fun t =>
    decide (1 ≤ FATcf n k hi ts t 2) &&
    allRange 2 (Vlim - 2) (fun m => decide (FATcf n k hi ts t m * m ≤ FATcf n k hi ts t (m + 1) * (m - 1))) &&
    allRange n (Vlim + 1 - n) (fun m => decide (FATcf n k hi ts t (m - 1) + k ≤ FATcf n k hi ts t m)) &&
    allRange 2 (Vlim - 1) (fun m =>
      decide (FATcf n k hi ts t m ≤ FATcf n k hi ts (n - 1) m) &&
      decide (FATcf n k hi ts t m ≤ k * (m - 1))))
  okAny && okFA

private lemma checkFA_sound {n ts : ℕ} (hn : 11 ≤ n) (hFA : checkFA n ts = true) :
    let k := (n - 1) / 2
    let hi := (3 * n - 1) / 2
    let Vlim := 3 * n - 4
    (1 ≤ anyCF n k hi 2 ∧
     (∀ m, 2 ≤ m → m < Vlim → anyCF n k hi m * m ≤ anyCF n k hi (m + 1) * (m - 1)) ∧
     (∀ m, n ≤ m → m ≤ Vlim → anyCF n k hi (m - 1) + k ≤ anyCF n k hi m)) ∧
    (∀ t, 3 ≤ t → t ≤ n - 1 →
      1 ≤ FATcf n k hi ts t 2 ∧
      (∀ m, 2 ≤ m → m < Vlim → FATcf n k hi ts t m * m ≤ FATcf n k hi ts t (m + 1) * (m - 1)) ∧
      (∀ m, n ≤ m → m ≤ Vlim → FATcf n k hi ts t (m - 1) + k ≤ FATcf n k hi ts t m) ∧
      (∀ m, 2 ≤ m → m ≤ Vlim → FATcf n k hi ts t m ≤ FATcf n k hi ts (n - 1) m ∧ FATcf n k hi ts t m ≤ k * (m - 1))) := by
  unfold checkFA at hFA
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFA
  refine ⟨⟨hFA.1.1.1, ?_, ?_⟩, ?_⟩
  · intro m hm1 hm2
    exact of_decide_eq_true (allRange_sound 2 (3 * n - 4 - 2) _ hFA.1.1.2 m hm1 (by omega))
  · intro m hm1 hm2
    exact of_decide_eq_true (allRange_sound n (3 * n - 4 + 1 - n) _ hFA.1.2 m hm1 (by omega))
  · intro t ht3 htn
    have ht := allRange_sound 3 (n - 3) _ hFA.2 t ht3 (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    refine ⟨ht.1.1.1, ?_, ?_, ?_⟩
    · intro m hm1 hm2
      exact of_decide_eq_true (allRange_sound 2 (3 * n - 4 - 2) _ ht.1.1.2 m hm1 (by omega))
    · intro m hm1 hm2
      exact of_decide_eq_true (allRange_sound n (3 * n - 4 + 1 - n) _ ht.1.2 m hm1 (by omega))
    · intro m hm1 hm2
      have hm := allRange_sound 2 (3 * n - 4 - 1) _ ht.2 m hm1 (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm

/-- Exact Case 3 max `FA_t(V)` over all `t ∈ [3, min V (n - 1)]` with `FATcf ... t (V - h) < df_sub`
via depth-7 binary search (zero `maxRecDepth` hits!). -/
def maxFACase3 (n k hi ts V Vsub df_sub : ℕ) : ℕ :=
  let tMax := min V (n - 1)
  if df_sub ≤ FATcf n k hi ts 3 Vsub then 0
  else if FATcf n k hi ts tMax Vsub < df_sub then FATcf n k hi ts tMax V
  else
    let rec bsearch (lo hi_t : ℕ) : ℕ → ℕ
      | 0 => FATcf n k hi ts hi_t V
      | fuel + 1 =>
        let mid := (lo + hi_t) / 2
        if mid.ble lo then FATcf n k hi ts lo V
        else if (FATcf n k hi ts mid Vsub).blt df_sub then bsearch mid hi_t fuel
        else bsearch lo mid fuel
    bsearch 3 tMax 7

private lemma maxFACase3_ge {n k hi ts V Vsub df_sub t : ℕ}
    (ht3 : 3 ≤ t) (htV : t ≤ min V (n - 1))
    (hmono : ∀ t1 t2, 3 ≤ t1 → t1 ≤ t2 → t2 ≤ min V (n - 1) →
      FATcf n k hi ts t1 Vsub ≤ FATcf n k hi ts t2 Vsub ∧
      FATcf n k hi ts t1 V ≤ FATcf n k hi ts t2 V)
    (hlt : FATcf n k hi ts t Vsub < df_sub) :
    FATcf n k hi ts t V ≤ maxFACase3 n k hi ts V Vsub df_sub := by
  unfold maxFACase3
  dsimp only
  have h3lt : ¬ (df_sub ≤ FATcf n k hi ts 3 Vsub) := by
    have := (hmono 3 t (le_refl 3) ht3 htV).1; omega
  rw [if_neg h3lt]
  by_cases htop : FATcf n k hi ts (min V (n - 1)) Vsub < df_sub
  · rw [if_pos htop]; exact (hmono t (min V (n - 1)) ht3 htV (le_refl _)).2
  · rw [if_neg htop]
    have hbs : ∀ (fuel lo hi_t : ℕ), 3 ≤ lo → lo ≤ hi_t → hi_t ≤ min V (n - 1) →
        t ≤ hi_t → df_sub ≤ FATcf n k hi ts hi_t Vsub →
        FATcf n k hi ts t V ≤ maxFACase3.bsearch n k hi ts V Vsub df_sub lo hi_t fuel := by
      intro fuel
      induction fuel with
      | zero =>
        intro lo hi_t _ _ hhi_le ht_le _
        exact (hmono t hi_t ht3 ht_le hhi_le).2
      | succ f' ih =>
        intro lo hi_t hlo3 hle hhi_le ht_le hhi_ge
        unfold maxFACase3.bsearch
        dsimp only
        split_ifs with hmid hltm
        · rw [Nat.ble_eq] at hmid
          have ht_lt : t < hi_t := by
            by_contra hge
            have : t = hi_t := by omega
            subst this; omega
          exact (hmono t lo ht3 (by omega) (by omega)).2
        · exact ih ((lo + hi_t) / 2) hi_t (by omega) (by omega) hhi_le ht_le hhi_ge
        · rw [Nat.blt_eq] at hltm
          have ht_le_mid : t ≤ (lo + hi_t) / 2 := by
            by_contra hgt; push Not at hgt
            have := (hmono ((lo + hi_t) / 2) t (by omega) (by omega) htV).1; omega
          exact ih lo ((lo + hi_t) / 2) hlo3 (by omega) (by omega) ht_le_mid (by omega)
    exact hbs 7 3 (min V (n - 1)) (le_refl 3) (by omega) (le_refl _) htV (by omega)

private lemma tri_succ (u : ℕ) : (u + 1) * u / 2 = u * (u - 1) / 2 + u := by
  cases u with
  | zero => rfl
  | succ u' =>
    have : (u' + 2) * (u' + 1) = (u' + 1) * u' + 2 * (u' + 1) := by ring
    rw [Nat.add_sub_cancel, this]
    omega

private lemma nbCF_mono_t {t1 t2 m : ℕ} (ht1 : 2 ≤ t1) (h12 : t1 ≤ t2) : nbCF t1 m ≤ nbCF t2 m := by
  unfold nbCF
  split_ifs with hm1 h1 h2
  · exact le_refl _
  · exact le_refl _
  · omega
  · have hstep : ∀ d : ℕ, t1 + d ≤ m →
        t1 * (t1 - 1) / 2 + sumHalfFloor (t1 + 1) (t1 + d) ≤ (t1 + d) * (t1 + d - 1) / 2 := by
      intro d
      induction d with
      | zero =>
        intro _; unfold sumHalfFloor; simp
      | succ d' ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := sumHalfFloor_succ (t1 + 1) (t1 + d') (by omega)
        have htri := tri_succ (t1 + d')
        rw [show t1 + (d' + 1) = t1 + d' + 1 by omega, h2, Nat.add_sub_cancel, htri]
        have hhalf : (t1 + d' + 2) / 2 ≤ t1 + d' := by omega
        omega
    have := hstep (m - t1) (by omega)
    rw [show t1 + (m - t1) = m by omega] at this; exact this
  · have hstep : ∀ d : ℕ, t1 + d ≤ t2 →
        t1 * (t1 - 1) / 2 + sumHalfFloor (t1 + 1) m ≤
        (t1 + d) * (t1 + d - 1) / 2 + sumHalfFloor (t1 + d + 1) m := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d' ih =>
        intro hd
        have h1 := ih (by omega)
        set u := t1 + d'
        have hsh : sumHalfFloor (u + 1) m = (u + 2) / 2 + sumHalfFloor (u + 2) m := by
          unfold sumHalfFloor
          dsimp only
          have hlt1 : ¬ (m < u + 1) := by omega
          have hlt2 : ¬ (m < u + 2) := by omega
          rw [if_neg hlt1, if_neg hlt2]
          have hm1 : ((u + 2) / 2) * ((u + 3) / 2) ≤ ((m + 1) / 2) * ((m + 2) / 2) :=
            Nat.mul_le_mul (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))
          have hst : ((u + 2) / 2) * ((u + 3) / 2) = ((u + 1) / 2) * ((u + 2) / 2) + (u + 2) / 2 := by
            have : (u + 3) / 2 = (u + 1) / 2 + 1 := by omega
            rw [this, Nat.mul_succ, Nat.mul_comm]
          rw [show u + 1 + 1 = u + 2 by omega, show u + 2 + 1 = u + 3 by omega,
              show m + 1 + 1 = m + 2 by omega]
          rw [hst] at hm1 ⊢
          omega
        have htri := tri_succ u
        rw [show t1 + (d' + 1) = u + 1 by omega, Nat.add_sub_cancel, htri, show u + 1 + 1 = u + 2 by omega]
        rw [hsh] at h1
        have hhalf : (u + 2) / 2 ≤ u := by omega
        omega
    have := hstep (t2 - t1) (by omega)
    rw [show t1 + (t2 - t1) = t2 by omega] at this; exact this

private lemma FATcf_mono_t {n k hi ts t1 t2 m : ℕ} (ht1 : 2 ≤ t1) (h12 : t1 ≤ t2) :
    FATcf n k hi ts t1 m ≤ FATcf n k hi ts t2 m := by
  unfold FATcf
  split_ifs
  · exact le_refl _
  · exact max_le_max_left _ (nbCF_mono_t ht1 h12)
  · exact max_le_max_left _ (Nat.add_le_add_right (max_le_max_left _ (nbCF_mono_t ht1 h12)) _)

/-- Check a single `(n, ts, world, L1)` across ALL `V` and `(t / a, b, h)` using 2-endpoint fast paths
and exact fallback! -/
def checkCrudeL (n world L1 : ℕ) : Bool :=
  let k := (n - 1) / 2
  let N := 4 * n - 3
  let hi := (3 * n - 1) / 2
  let eO := eOClean n L1
  let a0 := alphaCap n L1 world
  let a1 := alphaC1 n L1 world
  let Vlo := 2 * n + 1 - L1
  let Vhi := N - L1
  allRange Vlo (Vhi + 1 - Vlo) (fun V =>
    let rhs := 16 * k * k + 2 * k + 6 * k * (L1 + V)
    let cr := if V = 0 then 0 else (V - 1) * a1 + a0
    Nat.blt (6 * (eO + anyCF n k hi V + cr)) rhs)

def checkNoDFLYLAt (n ts world L1 V : ℕ) : Bool :=
  let k := (n - 1) / 2
  let hi := (3 * n - 1) / 2
  let eO := eOClean n L1
  let ap := alphaP2 n L1 world
  let a0 := alphaCap n L1 world
  let a1 := alphaC1 n L1 world
  let rhs := 16 * k * k + 2 * k + 6 * k * (L1 + V)
  let crC := if V = 0 then 0 else (V - 1) * a1 + a0
  if Nat.blt (6 * (eO + k * (V - 1) + crC)) rhs then true
  else
    let ok3 := allRange 0 (V + 1) (fun h =>
      let eS := min (FATcf n k hi ts 3 V) (FATcf n k hi ts 3 (V - h) + (V - h) + h / 2)
      let cr := if h = 0 then V * ap else (V - h) * ap + (h - 1) * a1 + a0
      Nat.blt (6 * (eO + eS + cr)) rhs)
    let tMax := min V (2 * k)
    let okT := allRange 4 (tMax + 1 - 4) (fun t =>
      let wcr0 := willCrAllCap n L1 t ap a0
      let wcr1 := willCrAllCap n L1 t ap a1
      let crM := if V = t then wcr0 else max (wcr0 + (V - t) * a1) (wcr1 + (V - t - 1) * a1 + a0)
      if Nat.blt (6 * (eO + FATcf n k hi ts t V + crM)) rhs then true
      else allRange 0 (V - t + 1) (fun h =>
        let eS := min (FATcf n k hi ts t V) (FATcf n k hi ts t (V - h) + (V - h) + h / 2)
        let cr := if h = 0 then wcr0 + (V - t) * ap
          else max (wcr0 + (V - t - h) * ap + h * a1) (wcr1 + (V - t - h) * ap + (h - 1) * a1 + a0)
        Nat.blt (6 * (eO + eS + cr)) rhs))
    ok3 && okT

def checkNoDFLYL (n ts world L1 : ℕ) : Bool :=
  let Vlo := 2 * n + 1 - L1
  let Vhi := 4 * n - 3 - L1
  allRange Vlo (Vhi + 1 - Vlo) (checkNoDFLYLAt n ts world L1)

def c3PtOk (k a b L1 eO dcrAp ap a1 a0 V h : ℕ) : Bool :=
  let rhs := 16 * k * k + 2 * k + 6 * k * (L1 + V)
  let s := V - h
  let cr3 := dcrAp + (V - a - b - h) * ap + (h - 1) * a1 + a0
  Nat.blt (3 * (s * s + 4 * a * b + 4 * (s - a - b)) + 24 * s + 12 * h + 24 * (eO + cr3)) (4 * rhs) &&
  Nat.blt (12 * (eO + a * b + k * (s - a - b) + s + cr3) + 6 * h) (2 * rhs)

def checkDFLYLAtB (n ts world L1 a b : ℕ) : Bool :=
  let k := (n - 1) / 2
  let N := 4 * n - 3
  let hi := (3 * n - 1) / 2
  let eO := eOClean n L1
  let ap := alphaP2 n L1 world
  let a0 := alphaCap n L1 world
  let a1 := alphaC1 n L1 world
  let Vlo := 2 * n + 1 - L1
  let Vhi := N - L1
  let dcr0 := dflyCrAllCap n L1 a b ap a0 world
  let dcr1 := dflyCrAllCap n L1 a b ap a1 world
  let dcrAp := min ((a + b) * ap) (dflyCrAllCap n L1 a b ap ap world)
  let C1 := max dcr0 (dcr1 + (a0 - a1))
  let V1 := max Vlo (a + b)
  let rhs1 := 16 * k * k + 2 * k + 6 * k * (L1 + V1)
  let rhsh := 16 * k * k + 2 * k + 6 * k * (L1 + Vhi)
  let f1Ok :=
    Nat.blt (3 * (V1 * V1 + 4 * a * b + 4 * (V1 - a - b)) + 24 * (eO + C1 + (V1 - a - b) * a1)) (4 * rhs1) &&
    Nat.blt (3 * (Vhi * Vhi + 4 * a * b + 4 * (Vhi - a - b)) + 24 * (eO + C1 + (Vhi - a - b) * a1)) (4 * rhsh) &&
    Nat.blt (6 * (eO + a * b + k * (Vhi - a - b) + C1 + (Vhi - a - b) * a1)) rhsh
  let f3Old :=
    Nat.blt (6 * (eO + k * (Vhi - 1) + dcrAp + (Vhi - a - b) * a1 + (a0 - a1))) rhsh
  let V3lo := max V1 (a + b + 1)
  let f3New := Nat.blt Vhi V3lo ||
    (c3PtOk k a b L1 eO dcrAp ap a1 a0 V3lo 1 &&
     c3PtOk k a b L1 eO dcrAp ap a1 a0 V3lo (V3lo - a - b) &&
     c3PtOk k a b L1 eO dcrAp ap a1 a0 Vhi 1 &&
     c3PtOk k a b L1 eO dcrAp ap a1 a0 Vhi (Vhi - a - b))
  if f1Ok && (f3Old || f3New) then true
  else allRange V1 (Vhi + 1 - V1) (fun V =>
    let rhs := 16 * k * k + 2 * k + 6 * k * (L1 + V)
    let Wrem := V - a - b
    let fullES := dfCF k hi a b V
    let crM1 := if Wrem = 0 then dcr0 else max (dcr0 + Wrem * a1) (dcr1 + (Wrem - 1) * a1 + a0)
    let crM3 := if Wrem = 0 then 0 else dcrAp + (Wrem - 1) * a1 + a0
    let c1Fast := f1Ok || Nat.blt (6 * (eO + fullES + crM1)) rhs
    let c3Fast := f3Old || f3New || Nat.beq Wrem 0 ||
      Nat.blt (6 * (eO + min (k * (V - 1)) (dfCF k hi a b (V - 1) + (V - 1)) + crM3)) rhs ||
      (c3PtOk k a b L1 eO dcrAp ap a1 a0 V 1 && c3PtOk k a b L1 eO dcrAp ap a1 a0 V Wrem)
    if c1Fast && c3Fast then true
    else allRange 0 (Wrem + 1) (fun h =>
      let ok1 := if c1Fast then true
        else
          let subES := anyCF n k hi (V - h)
          let eS := min fullES (subES + (V - h) + h / 2)
          let cr := if h = 0 then dcr0 + Wrem * ap
            else max (dcr0 + (Wrem - h) * ap + h * a1) (dcr1 + (Wrem - h) * ap + (h - 1) * a1 + a0)
          if Nat.blt (6 * (eO + eS + cr)) rhs then true
          else if Nat.beq L1 (n + 2) && Nat.ble (k + 1) a && Nat.ble 4 ap && Nat.blt 0 h then
            let crOne := 2 * b + L1 - 2 + (Wrem - h) * ap + (h - 1) * a1 + a0
            let eSBoth := min fullES (subES + (Wrem - h) + h / 2)
            Nat.blt (6 * (eO + eS + crOne)) rhs && Nat.blt (6 * (eO + eSBoth + cr)) rhs
          else false
      let ok3 := if c3Fast || Nat.beq h 0 then true
        else
          let dfSub := dfCF k hi a b (V - h)
          let cr3 := dcrAp + (Wrem - h) * ap + (h - 1) * a1 + a0
          if Nat.blt (6 * (eO + min (k * (V - 1)) (dfSub + (V - h) + h / 2) + cr3)) rhs then true
          else if Nat.ble dfSub (FATcf n k hi ts 3 (V - h)) then true
          else
            let maxFA := maxFACase3 n k hi ts V (V - h) dfSub
            let eS3 := min maxFA (dfSub + (V - h) + h / 2)
            if Nat.blt (6 * (eO + eS3 + cr3)) rhs then true
            else if Nat.beq L1 (n + 2) && Nat.ble (k + 1) a && Nat.ble 4 ap then
              let crOne := 2 * b + L1 - 2 + (Wrem - h) * ap + (h - 1) * a1 + a0
              let eS3b := min maxFA (dfSub + (Wrem - h) + h / 2)
              Nat.blt (6 * (eO + eS3 + crOne)) rhs && Nat.blt (6 * (eO + eS3b + cr3)) rhs
            else false
      ok1 && ok3))

def checkDFLYLAt (n ts world L1 a : ℕ) : Bool :=
  let hi := (3 * n - 1) / 2
  let Vhi := 4 * n - 3 - L1
  let bMax := min hi (Vhi - a)
  allRange a (bMax + 1 - a) (checkDFLYLAtB n ts world L1 a)

def checkDFLYL (n ts world L1 : ℕ) : Bool :=
  let hi := (3 * n - 1) / 2
  let Vhi := 4 * n - 3 - L1
  let aMax := min hi (Vhi / 2)
  allRange ts (aMax + 1 - ts) (checkDFLYLAt n ts world L1)

def checkWorldL (n ts world L1 : ℕ) : Bool :=
  if checkCrudeL n world L1 then true
  else if !checkNoDFLYL n ts world L1 then false
  else checkDFLYL n ts world L1

theorem checkWorldL_of_crude {n ts world L1 : ℕ} (h : checkCrudeL n world L1 = true) :
    checkWorldL n ts world L1 = true := by
  unfold checkWorldL; rw [h]; rfl

theorem checkWorldL_of_parts {n ts world L1 : ℕ}
    (h1 : checkNoDFLYL n ts world L1 = true) (h2 : checkDFLYL n ts world L1 = true) :
    checkWorldL n ts world L1 = true := by
  unfold checkWorldL
  by_cases hc : checkCrudeL n world L1 = true <;> simp [hc, h1, h2]

def checkOrder (n ts : ℕ) : Bool :=
  let N := 4 * n - 3
  let cntL := (N - (n + 2)) / 2 + 1
  let w1 := allRange 0 cntL (fun j => checkWorldL n ts 1 (n + 2 + 2 * j))
  let w2 := if n + 2 ≤ 19 ∧ 19 ≤ N then checkWorldL n ts 2 19 else true
  w1 && w2

theorem checkOrder_of_parts {n ts : ℕ}
    (h1 : allRange 0 ((4 * n - 3 - (n + 2)) / 2 + 1) (fun j => checkWorldL n ts 1 (n + 2 + 2 * j)) = true)
    (h2 : (if n + 2 ≤ 19 ∧ 19 ≤ 4 * n - 3 then checkWorldL n ts 2 19 else true) = true) :
    checkOrder n ts = true := by
  unfold checkOrder; dsimp only; rw [h1, h2]; rfl

theorem checkNoDFLYL_of_range {n ts world L1 lo len : ℕ}
    (hlo : 2 * n + 1 - L1 = lo) (hlen : 4 * n - 3 - L1 + 1 - (2 * n + 1 - L1) = len)
    (h : allRange lo len (checkNoDFLYLAt n ts world L1) = true) :
    checkNoDFLYL n ts world L1 = true := by
  unfold checkNoDFLYL; dsimp only; rw [hlen, hlo]; exact h

theorem checkDFLYLAt_of_range {n ts world L1 a len : ℕ}
    (hlen : min ((3 * n - 1) / 2) (4 * n - 3 - L1 - a) + 1 - a = len)
    (h : allRange a len (checkDFLYLAtB n ts world L1 a) = true) :
    checkDFLYLAt n ts world L1 a = true := by
  unfold checkDFLYLAt; dsimp only; rw [hlen]; exact h

theorem checkDFLYL_of_range {n ts world L1 len : ℕ}
    (hlen : min ((3 * n - 1) / 2) ((4 * n - 3 - L1) / 2) + 1 - ts = len)
    (h : allRange ts len (checkDFLYLAt n ts world L1) = true) :
    checkDFLYL n ts world L1 = true := by
  unfold checkDFLYL; dsimp only; rw [hlen]; exact h

theorem checkOrder_of_parts_len {n ts cntL : ℕ}
    (hcnt : (4 * n - 3 - (n + 2)) / 2 + 1 = cntL)
    (h1 : allRange 0 cntL (fun j => checkWorldL n ts 1 (n + 2 + 2 * j)) = true)
    (h2 : (if n + 2 ≤ 19 ∧ 19 ≤ 4 * n - 3 then checkWorldL n ts 2 19 else true) = true) :
    checkOrder n ts = true := by
  subst hcnt; exact checkOrder_of_parts h1 h2

private lemma ite_true_eq_true {c b : Bool} (h : (if c = true then true else b) = true) :
    c = true ∨ b = true := by
  cases c <;> simp at h ⊢; exact h

private lemma ite_false_eq_true {c b : Bool} (h : (if c = true then b else false) = true) :
    c = true ∧ b = true := by
  cases c <;> simp at h ⊢; exact h

private lemma ite_prop_false_eq_true {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then b else false) = true) : P ∧ b = true := by
  by_cases hp : P
  · rw [if_pos hp] at h; exact ⟨hp, h⟩
  · rw [if_neg hp] at h; cases h

private lemma checkCrudeL_sound {n k hi world L1 V : ℕ}
    (hk : (n - 1) / 2 = k) (hhi : (3 * n - 1) / 2 = hi)
    (hVlo : 2 * n + 1 - L1 ≤ V) (hVhi : V ≤ 4 * n - 3 - L1)
    (h : checkCrudeL n world L1 = true) :
    6 * (eOClean n L1 + anyCF n k hi V +
      (if V = 0 then 0 else (V - 1) * alphaC1 n L1 world + alphaCap n L1 world)) <
      16 * k * k + 2 * k + 6 * k * (L1 + V) := by
  subst hk; subst hhi
  exact Nat.blt_eq.mp (allRange_sound (2 * n + 1 - L1) (4 * n - 3 - L1 + 1 - (2 * n + 1 - L1)) _ h V hVlo (by omega))

private lemma checkNoDFLYL_sound {n k hi ts world L1 V : ℕ}
    (hk : (n - 1) / 2 = k) (hhi : (3 * n - 1) / 2 = hi)
    (hVlo : 2 * n + 1 - L1 ≤ V) (hVhi : V ≤ 4 * n - 3 - L1)
    (h : checkNoDFLYL n ts world L1 = true) :
    let eO := eOClean n L1
    let ap := alphaP2 n L1 world
    let a0 := alphaCap n L1 world
    let a1 := alphaC1 n L1 world
    let rhs := 16 * k * k + 2 * k + 6 * k * (L1 + V)
    (6 * (eO + k * (V - 1) + (if V = 0 then 0 else (V - 1) * a1 + a0)) < rhs) ∨
    ((∀ h0, h0 ≤ V →
        6 * (eO + min (FATcf n k hi ts 3 V) (FATcf n k hi ts 3 (V - h0) + (V - h0) + h0 / 2) +
          (if h0 = 0 then V * ap else (V - h0) * ap + (h0 - 1) * a1 + a0)) < rhs) ∧
     (∀ t, 4 ≤ t → t ≤ min V (2 * k) →
        let wcr0 := willCrAllCap n L1 t ap a0
        let wcr1 := willCrAllCap n L1 t ap a1
        (6 * (eO + FATcf n k hi ts t V +
          (if V = t then wcr0 else max (wcr0 + (V - t) * a1) (wcr1 + (V - t - 1) * a1 + a0))) < rhs) ∨
        (∀ h0, h0 ≤ V - t →
          6 * (eO + min (FATcf n k hi ts t V) (FATcf n k hi ts t (V - h0) + (V - h0) + h0 / 2) +
            (if h0 = 0 then wcr0 + (V - t) * ap
             else max (wcr0 + (V - t - h0) * ap + h0 * a1) (wcr1 + (V - t - h0) * ap + (h0 - 1) * a1 + a0))) < rhs))) := by
  subst hk; subst hhi
  have hV := allRange_sound (2 * n + 1 - L1) (4 * n - 3 - L1 + 1 - (2 * n + 1 - L1)) _ h V hVlo (by omega)
  rcases ite_true_eq_true hV with hcf | hV
  · left; exact Nat.blt_eq.mp hcf
  · right
    simp only [Bool.and_eq_true] at hV
    refine ⟨fun h0 hh0 => Nat.blt_eq.mp (allRange_sound 0 (V + 1) _ hV.1 h0 (Nat.zero_le _) (by omega)), ?_⟩
    intro t ht4 htt
    have ht := allRange_sound 4 (min V (2 * ((n - 1) / 2)) + 1 - 4) _ hV.2 t ht4 (by omega)
    rcases ite_true_eq_true ht with hfT | ht
    · left; exact Nat.blt_eq.mp hfT
    · right; intro h0 hh0
      exact Nat.blt_eq.mp (allRange_sound 0 (V - t + 1) _ ht h0 (Nat.zero_le _) (by omega))

private lemma maxBipPeel_mul4_le {V a b hi : ℕ} (hV : a + b ≤ V) :
    8 * OddFinDP.maxBipPeel V a b hi ≤ V * V + 4 * a * b + 4 * (V - a - b) := by
  unfold OddFinDP.maxBipPeel
  dsimp only
  split_ifs with hbad
  · omega
  · set a0 := min (min hi (V - b)) (max (max a (V - hi)) (V / 2))
    have ha0V : a0 ≤ V := by omega
    have h4prod : 4 * (a0 * (V - a0)) ≤ V * V := by
      zify [ha0V]; nlinarith [sq_nonneg ((V : ℤ) - 2 * a0)]
    have hmin := min_le_right (a0 * (V - a0)) ((a0 * (V - a0) + a * b + (V - a - b)) / 2)
    have h4ab : 4 * (a * b) = 4 * a * b := by ring
    omega

private lemma c3PtOk_sound {k hi a b L1 eO dcrAp ap a1 a0 V h : ℕ}
    (_hh1 : 1 ≤ h) (hhW : h ≤ V - a - b) (habV : a + b ≤ V)
    (hok : c3PtOk k a b L1 eO dcrAp ap a1 a0 V h = true) :
    6 * (eO + min (k * (V - 1)) (dfCF k hi a b (V - h) + (V - h) + h / 2) +
      (dcrAp + (V - a - b - h) * ap + (h - 1) * a1 + a0)) <
      16 * k * k + 2 * k + 6 * k * (L1 + V) := by
  unfold c3PtOk at hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok
  have hbip := maxBipPeel_mul4_le (V := V - h) (a := a) (b := b) (hi := hi) (by omega)
  have h2h : 2 * (h / 2) ≤ h := by omega
  have hmin : min (k * (V - 1)) (dfCF k hi a b (V - h) + (V - h) + h / 2) ≤
      dfCF k hi a b (V - h) + (V - h) + h / 2 := min_le_right _ _
  have hdf : dfCF k hi a b (V - h) = OddFinDP.maxBipPeel (V - h) a b hi ∨
      dfCF k hi a b (V - h) = a * b + k * (V - h - a - b) := max_choice _ _
  rcases hdf with hM | hM
  · rw [hM] at hmin
    have h1 := hok.1; omega
  · rw [hM] at hmin
    have h2 := hok.2; omega

private lemma quad1d_convex_lt {A B C x1 x2 x : ℤ}
    (hA : 0 ≤ A) (h1 : x1 ≤ x) (h2 : x ≤ x2)
    (hq1 : A * x1 * x1 + B * x1 + C < 0) (hq2 : A * x2 * x2 + B * x2 + C < 0) :
    A * x * x + B * x + C < 0 := by
  by_cases heq : x1 = x2
  · subst heq
    have hx : x = x1 := by omega
    rw [hx]; exact hq1
  · have hpos : 0 < x2 - x1 := by omega
    have hge1 : 0 ≤ x2 - x := by omega
    have hge2 : 0 ≤ x - x1 := by omega
    have hsq : 0 ≤ A * (x2 - x) * (x - x1) * (x2 - x1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hA hge1) hge2) (le_of_lt hpos)
    have hid : (x2 - x) * (A * x1 * x1 + B * x1 + C) + (x - x1) * (A * x2 * x2 + B * x2 + C) -
        (x2 - x1) * (A * x * x + B * x + C) = A * (x2 - x) * (x - x1) * (x2 - x1) := by ring
    have hm1 : (x2 - x) * (A * x1 * x1 + B * x1 + C) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hge1 (le_of_lt hq1)
    have hm2 : (x - x1) * (A * x2 * x2 + B * x2 + C) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hge2 (le_of_lt hq2)
    have hst : (x2 - x) * (A * x1 * x1 + B * x1 + C) + (x - x1) * (A * x2 * x2 + B * x2 + C) < 0 := by
      by_cases hx : x = x1
      · have := mul_neg_of_pos_of_neg (show 0 < x2 - x by omega) hq1
        linarith
      · have := mul_neg_of_pos_of_neg (show 0 < x - x1 by omega) hq2
        linarith
    have hlt : (x2 - x1) * (A * x * x + B * x + C) < 0 := by linarith
    nlinarith

private lemma c3PtOk_interval_h {k a b L1 eO dcrAp ap a1 a0 V h : ℕ}
    (habV : a + b < V) (hh1 : 1 ≤ h) (hhW : h ≤ V - a - b)
    (hlo : c3PtOk k a b L1 eO dcrAp ap a1 a0 V 1 = true)
    (hhi : c3PtOk k a b L1 eO dcrAp ap a1 a0 V (V - a - b) = true) :
    c3PtOk k a b L1 eO dcrAp ap a1 a0 V h = true := by
  unfold c3PtOk at hlo hhi ⊢
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.sub_self, zero_mul] at hlo hhi ⊢
  set W := V - a - b
  have h1W : 1 ≤ W := by omega
  have h1V : 1 ≤ V := by omega
  have hhV : h ≤ V := by omega
  have hWV : W ≤ V := by omega
  have haV : a ≤ V := by omega
  have hbV : b ≤ V - a := by omega
  have haVh : a ≤ V - h := by omega
  have hbVh : b ≤ V - h - a := by omega
  have haV1 : a ≤ V - 1 := by omega
  have hbV1 : b ≤ V - 1 - a := by omega
  have haVW : a ≤ V - W := by omega
  have hbVW : b ≤ V - W - a := by omega
  have hWz : (W : ℤ) = (V : ℤ) - a - b := by omega
  refine ⟨?_, ?_⟩
  · have hq1 := hlo.1
    have hq2 := hhi.1
    zify [h1W, h1V, haV1, hbV1] at hq1
    zify [h1W, hWV, haVW, hbVW] at hq2
    zify [haV, hbV, hhV, hh1, hhW, haVh, hbVh]
    set A : ℤ := 3
    set B : ℤ := -6 * V - 24 * ap + 24 * a1 - 24
    set C : ℤ := 3 * V * V + 12 * a * b + 12 * (V - a - b) + 24 * V +
      24 * (eO + dcrAp + (V - a - b) * ap - a1 + a0) - 4 * (16 * k * k + 2 * k + 6 * k * (L1 + V))
    have hc1 : A * (1 : ℤ) * 1 + B * 1 + C < 0 := by
      have : A * (1 : ℤ) * 1 + B * 1 + C =
          (3 * (((V : ℤ) - 1) * (V - 1) + 4 * a * b + 4 * (V - 1 - a - b)) + 24 * (V - 1) + 12 * 1 +
            24 * (eO + (dcrAp + (W - 1) * ap + 0 + a0))) - 4 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) := by
        rw [hWz]; ring
      linarith
    have hc2 : A * (W : ℤ) * W + B * W + C < 0 := by
      have : A * (W : ℤ) * W + B * W + C =
          (3 * (((V : ℤ) - W) * (V - W) + 4 * a * b + 4 * (V - W - a - b)) + 24 * (V - W) + 12 * W +
            24 * (eO + (dcrAp + 0 + (W - 1) * a1 + a0))) - 4 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) := by
        rw [hWz]; ring
      linarith
    have hres := quad1d_convex_lt (by omega : (0 : ℤ) ≤ A) (by omega : (1 : ℤ) ≤ h) (by omega : (h : ℤ) ≤ W) hc1 hc2
    have heq : A * (h : ℤ) * h + B * h + C =
        (3 * (((V : ℤ) - h) * (V - h) + 4 * a * b + 4 * (V - h - a - b)) + 24 * (V - h) + 12 * h +
          24 * (eO + (dcrAp + (W - h) * ap + (h - 1) * a1 + a0))) -
          4 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) := by rw [hWz]; ring
    linarith
  · have hl1 := hlo.2
    have hl2 := hhi.2
    zify [h1W, h1V, haV1, hbV1] at hl1
    zify [h1W, hWV, haVW, hbVW] at hl2
    zify [haV, hbV, hhV, hh1, hhW, haVh, hbVh]
    set B : ℤ := -12 * k - 12 * ap + 12 * a1 - 6
    set C : ℤ := 12 * (eO + a * b + k * (V - a - b) + V + dcrAp + (V - a - b) * ap - a1 + a0) -
      2 * (16 * k * k + 2 * k + 6 * k * (L1 + V))
    have hc1 : (0 : ℤ) * 1 * 1 + B * 1 + C < 0 := by
      have : (0 : ℤ) * 1 * 1 + B * 1 + C =
          (12 * (eO + a * b + k * (V - 1 - a - b) + (V - 1) + (dcrAp + (W - 1) * ap + 0 + a0)) + 6 * 1) -
          2 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) := by rw [hWz]; ring
      linarith
    have hc2 : (0 : ℤ) * W * W + B * W + C < 0 := by
      have : (0 : ℤ) * W * W + B * W + C =
          (12 * (eO + a * b + k * (V - W - a - b) + (V - W) + (dcrAp + 0 + (W - 1) * a1 + a0)) + 6 * W) -
          2 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) := by rw [hWz]; ring
      linarith
    have hres := quad1d_convex_lt (le_refl (0 : ℤ)) (by omega : (1 : ℤ) ≤ h) (by omega : (h : ℤ) ≤ W) hc1 hc2
    have heq : (0 : ℤ) * h * h + B * h + C =
        (12 * (eO + a * b + k * (V - h - a - b) + (V - h) + (dcrAp + (W - h) * ap + (h - 1) * a1 + a0)) + 6 * h) -
        2 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) := by rw [hWz]; ring
    linarith

private lemma c3PtOk_edge1 {k a b L1 eO dcrAp ap a1 a0 V3lo Vhi V : ℕ}
    (hV3lo : a + b + 1 ≤ V3lo) (hlo : V3lo ≤ V) (hhi : V ≤ Vhi)
    (hc1 : c3PtOk k a b L1 eO dcrAp ap a1 a0 V3lo 1 = true)
    (hc3 : c3PtOk k a b L1 eO dcrAp ap a1 a0 Vhi 1 = true) :
    c3PtOk k a b L1 eO dcrAp ap a1 a0 V 1 = true := by
  unfold c3PtOk at hc1 hc3 ⊢
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.sub_self, zero_mul] at hc1 hc3 ⊢
  have hs1 : 1 ≤ V3lo ∧ a ≤ V3lo - 1 ∧ b ≤ V3lo - 1 - a ∧ a ≤ V3lo ∧ b ≤ V3lo - a ∧ 1 ≤ V3lo - a - b := by omega
  have hsV : 1 ≤ V ∧ a ≤ V - 1 ∧ b ≤ V - 1 - a ∧ a ≤ V ∧ b ≤ V - a ∧ 1 ≤ V - a - b := by omega
  have hsh : 1 ≤ Vhi ∧ a ≤ Vhi - 1 ∧ b ≤ Vhi - 1 - a ∧ a ≤ Vhi ∧ b ≤ Vhi - a ∧ 1 ≤ Vhi - a - b := by omega
  refine ⟨?_, ?_⟩
  · have hq1 := hc1.1
    have hq3 := hc3.1
    zify [hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2] at hq1
    zify [hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2] at hq3
    zify [hsV.1, hsV.2.1, hsV.2.2.1, hsV.2.2.2.1, hsV.2.2.2.2.1, hsV.2.2.2.2.2]
    set A : ℤ := 3
    set B : ℤ := 30 + 24 * ap - 24 * k
    set C : ℤ := 12 * a * b - 12 * a - 12 * b - 21 + 24 * (eO + dcrAp - (a + b + 1) * ap + a0) -
      4 * (16 * k * k + 2 * k + 6 * k * L1)
    have he1 : A * V3lo * V3lo + B * V3lo + C < 0 := by
      rw [show A * V3lo * V3lo + B * V3lo + C =
          (3 * (((V3lo : ℤ) - 1) * (V3lo - 1) + 4 * a * b + 4 * (V3lo - 1 - a - b)) + 24 * (V3lo - 1) + 12 * 1 +
            24 * (eO + (dcrAp + (V3lo - a - b - 1) * ap + 0 + a0))) -
            4 * (16 * k * k + 2 * k + 6 * k * (L1 + V3lo)) by ring]
      exact sub_neg.mpr hq1
    have he3 : A * Vhi * Vhi + B * Vhi + C < 0 := by
      rw [show A * Vhi * Vhi + B * Vhi + C =
          (3 * (((Vhi : ℤ) - 1) * (Vhi - 1) + 4 * a * b + 4 * (Vhi - 1 - a - b)) + 24 * (Vhi - 1) + 12 * 1 +
            24 * (eO + (dcrAp + (Vhi - a - b - 1) * ap + 0 + a0))) -
            4 * (16 * k * k + 2 * k + 6 * k * (L1 + Vhi)) by ring]
      exact sub_neg.mpr hq3
    have hres := quad1d_convex_lt (by omega : (0 : ℤ) ≤ A) (by omega : (V3lo : ℤ) ≤ V) (by omega : (V : ℤ) ≤ Vhi) he1 he3
    rw [show A * V * V + B * V + C =
        (3 * (((V : ℤ) - 1) * (V - 1) + 4 * a * b + 4 * (V - 1 - a - b)) + 24 * (V - 1) + 12 * 1 +
          24 * (eO + (dcrAp + (V - a - b - 1) * ap + 0 + a0))) -
          4 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) by ring] at hres
    exact sub_neg.mp hres
  · have hl1 := hc1.2
    have hl3 := hc3.2
    zify [hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2] at hl1
    zify [hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2.1, hsh.2.2.2.2.2] at hl3
    zify [hsV.1, hsV.2.1, hsV.2.2.1, hsV.2.2.2.1, hsV.2.2.2.2.1, hsV.2.2.2.2.2]
    set B : ℤ := 12 + 12 * ap
    set C : ℤ := 12 * (eO + a * b - k * (a + b + 1) - 1 + dcrAp - (a + b + 1) * ap + a0) + 6 -
      2 * (16 * k * k + 2 * k + 6 * k * L1)
    have he1 : (0 : ℤ) * V3lo * V3lo + B * V3lo + C < 0 := by
      rw [show (0 : ℤ) * V3lo * V3lo + B * V3lo + C =
          (12 * (eO + a * b + k * (V3lo - 1 - a - b) + (V3lo - 1) +
            (dcrAp + (V3lo - a - b - 1) * ap + 0 + a0)) + 6 * 1) -
            2 * (16 * k * k + 2 * k + 6 * k * (L1 + V3lo)) by ring]
      exact sub_neg.mpr hl1
    have he3 : (0 : ℤ) * Vhi * Vhi + B * Vhi + C < 0 := by
      rw [show (0 : ℤ) * Vhi * Vhi + B * Vhi + C =
          (12 * (eO + a * b + k * (Vhi - 1 - a - b) + (Vhi - 1) +
            (dcrAp + (Vhi - a - b - 1) * ap + 0 + a0)) + 6 * 1) -
            2 * (16 * k * k + 2 * k + 6 * k * (L1 + Vhi)) by ring]
      exact sub_neg.mpr hl3
    have hres := quad1d_convex_lt (le_refl (0 : ℤ)) (by omega : (V3lo : ℤ) ≤ V) (by omega : (V : ℤ) ≤ Vhi) he1 he3
    rw [show (0 : ℤ) * V * V + B * V + C =
        (12 * (eO + a * b + k * (V - 1 - a - b) + (V - 1) +
          (dcrAp + (V - a - b - 1) * ap + 0 + a0)) + 6 * 1) -
          2 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) by ring] at hres
    exact sub_neg.mp hres

private lemma c3PtOk_edgeW {k a b L1 eO dcrAp ap a1 a0 V3lo Vhi V : ℕ}
    (hV3lo : a + b + 1 ≤ V3lo) (hlo : V3lo ≤ V) (hhi : V ≤ Vhi)
    (hc2 : c3PtOk k a b L1 eO dcrAp ap a1 a0 V3lo (V3lo - a - b) = true)
    (hc4 : c3PtOk k a b L1 eO dcrAp ap a1 a0 Vhi (Vhi - a - b) = true) :
    c3PtOk k a b L1 eO dcrAp ap a1 a0 V (V - a - b) = true := by
  unfold c3PtOk at hc2 hc4 ⊢
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.sub_self, zero_mul] at hc2 hc4 ⊢
  have he1 : V3lo - (V3lo - a - b) = a + b := by omega
  have heV : V - (V - a - b) = a + b := by omega
  have heh : Vhi - (Vhi - a - b) = a + b := by omega
  rw [he1, show a + b - a - b = 0 by omega] at hc2
  rw [heh, show a + b - a - b = 0 by omega] at hc4
  rw [heV, show a + b - a - b = 0 by omega]
  have hs1 : a ≤ V3lo ∧ b ≤ V3lo - a ∧ 1 ≤ V3lo - a - b := by omega
  have hsV : a ≤ V ∧ b ≤ V - a ∧ 1 ≤ V - a - b := by omega
  have hsh : a ≤ Vhi ∧ b ≤ Vhi - a ∧ 1 ≤ Vhi - a - b := by omega
  refine ⟨?_, ?_⟩
  · have hq2 := hc2.1
    have hq4 := hc4.1
    zify [hs1.1, hs1.2.1, hs1.2.2] at hq2
    zify [hsh.1, hsh.2.1, hsh.2.2] at hq4
    zify [hsV.1, hsV.2.1, hsV.2.2]
    set B : ℤ := 12 + 24 * a1 - 24 * k
    set C : ℤ := 3 * ((a + b) * (a + b) + 4 * a * b) + 12 * (a + b) +
      24 * (eO + dcrAp - (a + b + 1) * a1 + a0) - 4 * (16 * k * k + 2 * k + 6 * k * L1)
    have he2 : (0 : ℤ) * V3lo * V3lo + B * V3lo + C < 0 := by
      rw [show (0 : ℤ) * V3lo * V3lo + B * V3lo + C =
          (3 * (((a : ℤ) + b) * (a + b) + 4 * a * b + 4 * 0) + 24 * (a + b) +
            12 * (V3lo - a - b) + 24 * (eO + (dcrAp + 0 + (V3lo - a - b - 1) * a1 + a0))) -
            4 * (16 * k * k + 2 * k + 6 * k * (L1 + V3lo)) by ring]
      exact sub_neg.mpr hq2
    have he4 : (0 : ℤ) * Vhi * Vhi + B * Vhi + C < 0 := by
      rw [show (0 : ℤ) * Vhi * Vhi + B * Vhi + C =
          (3 * (((a : ℤ) + b) * (a + b) + 4 * a * b + 4 * 0) + 24 * (a + b) +
            12 * (Vhi - a - b) + 24 * (eO + (dcrAp + 0 + (Vhi - a - b - 1) * a1 + a0))) -
            4 * (16 * k * k + 2 * k + 6 * k * (L1 + Vhi)) by ring]
      exact sub_neg.mpr hq4
    have hres := quad1d_convex_lt (le_refl (0 : ℤ)) (by omega : (V3lo : ℤ) ≤ V) (by omega : (V : ℤ) ≤ Vhi) he2 he4
    rw [show (0 : ℤ) * V * V + B * V + C =
        (3 * (((a : ℤ) + b) * (a + b) + 4 * a * b + 4 * 0) + 24 * (a + b) +
          12 * (V - a - b) + 24 * (eO + (dcrAp + 0 + (V - a - b - 1) * a1 + a0))) -
          4 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) by ring] at hres
    exact sub_neg.mp hres
  · have hl2 := hc2.2
    have hl4 := hc4.2
    zify [hs1.1, hs1.2.1, hs1.2.2] at hl2
    zify [hsh.1, hsh.2.1, hsh.2.2] at hl4
    zify [hsV.1, hsV.2.1, hsV.2.2]
    set B : ℤ := 6 + 12 * a1 - 12 * k
    set C : ℤ := 12 * (eO + a * b + (a + b) + dcrAp - (a + b + 1) * a1 + a0) - 6 * (a + b) -
      2 * (16 * k * k + 2 * k + 6 * k * L1)
    have he2 : (0 : ℤ) * V3lo * V3lo + B * V3lo + C < 0 := by
      rw [show (0 : ℤ) * V3lo * V3lo + B * V3lo + C =
          (12 * (eO + a * b + k * 0 + (a + b) + (dcrAp + 0 + (V3lo - a - b - 1) * a1 + a0)) + 6 * (V3lo - a - b)) -
            2 * (16 * k * k + 2 * k + 6 * k * (L1 + V3lo)) by ring]
      exact sub_neg.mpr hl2
    have he4 : (0 : ℤ) * Vhi * Vhi + B * Vhi + C < 0 := by
      rw [show (0 : ℤ) * Vhi * Vhi + B * Vhi + C =
          (12 * (eO + a * b + k * 0 + (a + b) + (dcrAp + 0 + (Vhi - a - b - 1) * a1 + a0)) + 6 * (Vhi - a - b)) -
            2 * (16 * k * k + 2 * k + 6 * k * (L1 + Vhi)) by ring]
      exact sub_neg.mpr hl4
    have hres := quad1d_convex_lt (le_refl (0 : ℤ)) (by omega : (V3lo : ℤ) ≤ V) (by omega : (V : ℤ) ≤ Vhi) he2 he4
    rw [show (0 : ℤ) * V * V + B * V + C =
        (12 * (eO + a * b + k * 0 + (a + b) + (dcrAp + 0 + (V - a - b - 1) * a1 + a0)) + 6 * (V - a - b)) -
          2 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) by ring] at hres
    exact sub_neg.mp hres

private lemma c3PtOk_trapezoid {k a b L1 eO dcrAp ap a1 a0 V3lo Vhi V h : ℕ}
    (hV3lo : a + b + 1 ≤ V3lo) (hlo : V3lo ≤ V) (hhi : V ≤ Vhi) (hh1 : 1 ≤ h) (hhW : h ≤ V - a - b)
    (hc1 : c3PtOk k a b L1 eO dcrAp ap a1 a0 V3lo 1 = true)
    (hc2 : c3PtOk k a b L1 eO dcrAp ap a1 a0 V3lo (V3lo - a - b) = true)
    (hc3 : c3PtOk k a b L1 eO dcrAp ap a1 a0 Vhi 1 = true)
    (hc4 : c3PtOk k a b L1 eO dcrAp ap a1 a0 Vhi (Vhi - a - b) = true) :
    c3PtOk k a b L1 eO dcrAp ap a1 a0 V h = true :=
  c3PtOk_interval_h (by omega) hh1 hhW
    (c3PtOk_edge1 hV3lo hlo hhi hc1 hc3) (c3PtOk_edgeW hV3lo hlo hhi hc2 hc4)

private lemma checkDFLYL_sound {n k hi ts world L1 a b V h0 : ℕ}
    (hk : (n - 1) / 2 = k) (hhi : (3 * n - 1) / 2 = hi)
    (ha_lo : ts ≤ a) (hab : a ≤ b) (hb_hi : b ≤ hi)
    (hVlo : 2 * n + 1 - L1 ≤ V) (habV : a + b ≤ V) (hVhi : V ≤ 4 * n - 3 - L1)
    (hh0 : h0 ≤ V - a - b)
    (h : checkDFLYL n ts world L1 = true) :
    let eO := eOClean n L1
    let ap := alphaP2 n L1 world
    let a0 := alphaCap n L1 world
    let a1 := alphaC1 n L1 world
    let dcr0 := dflyCrAllCap n L1 a b ap a0 world
    let dcr1 := dflyCrAllCap n L1 a b ap a1 world
    let dcrAp := min ((a + b) * ap) (dflyCrAllCap n L1 a b ap ap world)
    let C1 := max dcr0 (dcr1 + (a0 - a1))
    let V1 := max (2 * n + 1 - L1) (a + b)
    let Vhi := 4 * n - 3 - L1
    let rhs1 := 16 * k * k + 2 * k + 6 * k * (L1 + V1)
    let rhsh := 16 * k * k + 2 * k + 6 * k * (L1 + Vhi)
    let rhs := 16 * k * k + 2 * k + 6 * k * (L1 + V)
    let Wrem := V - a - b
    let fullES := dfCF k hi a b V
    ((3 * (V1 * V1 + 4 * a * b + 4 * (V1 - a - b)) + 24 * (eO + C1 + (V1 - a - b) * a1) < 4 * rhs1 ∧
      3 * (Vhi * Vhi + 4 * a * b + 4 * (Vhi - a - b)) + 24 * (eO + C1 + (Vhi - a - b) * a1) < 4 * rhsh ∧
      6 * (eO + a * b + k * (Vhi - a - b) + C1 + (Vhi - a - b) * a1) < rhsh) ∨
     6 * (eO + fullES + (if Wrem = 0 then dcr0 else max (dcr0 + Wrem * a1) (dcr1 + (Wrem - 1) * a1 + a0))) < rhs ∨
     (let subES := anyCF n k hi (V - h0)
      let eS := min fullES (subES + (V - h0) + h0 / 2)
      let cr := if h0 = 0 then dcr0 + Wrem * ap
        else max (dcr0 + (Wrem - h0) * ap + h0 * a1) (dcr1 + (Wrem - h0) * ap + (h0 - 1) * a1 + a0)
      6 * (eO + eS + cr) < rhs ∨
      ((L1 = n + 2 ∧ k + 1 ≤ a ∧ 4 ≤ ap ∧ 0 < h0) ∧
       6 * (eO + eS + (2 * b + L1 - 2 + (Wrem - h0) * ap + (h0 - 1) * a1 + a0)) < rhs ∧
       6 * (eO + min fullES (subES + (Wrem - h0) + h0 / 2) + cr) < rhs))) ∧
    (6 * (eO + k * (Vhi - 1) + dcrAp + (Vhi - a - b) * a1 + (a0 - a1)) < rhsh ∨
     ((Wrem = 0 ∨
       6 * (eO + min (k * (V - 1)) (dfCF k hi a b (V - 1) + (V - 1)) +
         (if Wrem = 0 then 0 else dcrAp + (Wrem - 1) * a1 + a0)) < rhs) ∨
      h0 = 0 ∨
      6 * (eO + min (k * (V - 1)) (dfCF k hi a b (V - h0) + (V - h0) + h0 / 2) +
        (dcrAp + (Wrem - h0) * ap + (h0 - 1) * a1 + a0)) < rhs ∨
      dfCF k hi a b (V - h0) ≤ FATcf n k hi ts 3 (V - h0) ∨
      (let dfSub := dfCF k hi a b (V - h0)
       let maxFA := maxFACase3 n k hi ts V (V - h0) dfSub
       let eS3 := min maxFA (dfSub + (V - h0) + h0 / 2)
       let cr3 := dcrAp + (Wrem - h0) * ap + (h0 - 1) * a1 + a0
       6 * (eO + eS3 + cr3) < rhs ∨
       ((L1 = n + 2 ∧ k + 1 ≤ a ∧ 4 ≤ ap) ∧
        6 * (eO + eS3 + (2 * b + L1 - 2 + (Wrem - h0) * ap + (h0 - 1) * a1 + a0)) < rhs ∧
        6 * (eO + min maxFA (dfSub + (Wrem - h0) + h0 / 2) + cr3) < rhs)))) := by
  subst hk; subst hhi
  have hA := allRange_sound ts (min ((3 * n - 1) / 2) ((4 * n - 3 - L1) / 2) + 1 - ts) _ h a ha_lo (by omega)
  have hAB := allRange_sound a (min ((3 * n - 1) / 2) (4 * n - 3 - L1 - a) + 1 - a) _ hA b hab (by omega)
  have hf3New_lift :
      (Nat.blt (4 * n - 3 - L1) (max (max (2 * n + 1 - L1) (a + b)) (a + b + 1)) ||
       (c3PtOk ((n - 1) / 2) a b L1 (eOClean n L1)
          (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world))
          (alphaP2 n L1 world) (alphaC1 n L1 world) (alphaCap n L1 world)
          (max (max (2 * n + 1 - L1) (a + b)) (a + b + 1)) 1 &&
        c3PtOk ((n - 1) / 2) a b L1 (eOClean n L1)
          (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world))
          (alphaP2 n L1 world) (alphaC1 n L1 world) (alphaCap n L1 world)
          (max (max (2 * n + 1 - L1) (a + b)) (a + b + 1)) (max (max (2 * n + 1 - L1) (a + b)) (a + b + 1) - a - b) &&
        c3PtOk ((n - 1) / 2) a b L1 (eOClean n L1)
          (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world))
          (alphaP2 n L1 world) (alphaC1 n L1 world) (alphaCap n L1 world) (4 * n - 3 - L1) 1 &&
        c3PtOk ((n - 1) / 2) a b L1 (eOClean n L1)
          (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world))
          (alphaP2 n L1 world) (alphaC1 n L1 world) (alphaCap n L1 world) (4 * n - 3 - L1) (4 * n - 3 - L1 - a - b))) = true →
      h0 = 0 ∨
      6 * (eOClean n L1 +
        min ((n - 1) / 2 * (V - 1)) (dfCF ((n - 1) / 2) ((3 * n - 1) / 2) a b (V - h0) + (V - h0) + h0 / 2) +
        (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world) +
          (V - a - b - h0) * alphaP2 n L1 world + (h0 - 1) * alphaC1 n L1 world + alphaCap n L1 world)) <
        16 * ((n - 1) / 2) * ((n - 1) / 2) + 2 * ((n - 1) / 2) + 6 * ((n - 1) / 2) * (L1 + V) := by
    intro hf3n
    by_cases hh0z : h0 = 0
    · exact Or.inl hh0z
    · right
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at hf3n
      rcases hf3n with hlt | ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩
      · omega
      · exact c3PtOk_sound (by omega) hh0 habV (c3PtOk_trapezoid (by omega) (by omega) hVhi (by omega) hh0 hc1 hc2 hc3 hc4)
  rcases ite_true_eq_true hAB with hfast | hAB
  · rcases Bool.and_eq_true _ _ |>.mp hfast with ⟨hf1, hf3⟩
    refine ⟨Or.inl ?_, ?_⟩
    · simp only [Bool.and_eq_true, Nat.blt_eq] at hf1
      exact ⟨hf1.1.1, hf1.1.2, hf1.2⟩
    · rcases Bool.or_eq_true _ _ |>.mp hf3 with hf3o | hf3n
      · exact Or.inl (Nat.blt_eq.mp hf3o)
      · rcases hf3New_lift hf3n with hh0z | hbd
        · exact Or.inr (Or.inr (Or.inl hh0z))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hbd)))
  · have hV := allRange_sound (max (2 * n + 1 - L1) (a + b)) (4 * n - 3 - L1 + 1 - max (2 * n + 1 - L1) (a + b)) _
      hAB V (max_le hVlo habV) (by omega)
    have liftC3Fast :
        (Nat.blt (6 * (eOClean n L1 + (n - 1) / 2 * (4 * n - 3 - L1 - 1) +
            min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world) +
            (4 * n - 3 - L1 - a - b) * alphaC1 n L1 world + (alphaCap n L1 world - alphaC1 n L1 world)))
            (16 * ((n - 1) / 2) * ((n - 1) / 2) + 2 * ((n - 1) / 2) + 6 * ((n - 1) / 2) * (L1 + (4 * n - 3 - L1))) ||
         (Nat.blt (4 * n - 3 - L1) (max (max (2 * n + 1 - L1) (a + b)) (a + b + 1)) ||
          (c3PtOk ((n - 1) / 2) a b L1 (eOClean n L1)
             (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world))
             (alphaP2 n L1 world) (alphaC1 n L1 world) (alphaCap n L1 world)
             (max (max (2 * n + 1 - L1) (a + b)) (a + b + 1)) 1 &&
           c3PtOk ((n - 1) / 2) a b L1 (eOClean n L1)
             (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world))
             (alphaP2 n L1 world) (alphaC1 n L1 world) (alphaCap n L1 world)
             (max (max (2 * n + 1 - L1) (a + b)) (a + b + 1)) (max (max (2 * n + 1 - L1) (a + b)) (a + b + 1) - a - b) &&
           c3PtOk ((n - 1) / 2) a b L1 (eOClean n L1)
             (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world))
             (alphaP2 n L1 world) (alphaC1 n L1 world) (alphaCap n L1 world) (4 * n - 3 - L1) 1 &&
           c3PtOk ((n - 1) / 2) a b L1 (eOClean n L1)
             (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world))
             (alphaP2 n L1 world) (alphaC1 n L1 world) (alphaCap n L1 world) (4 * n - 3 - L1) (4 * n - 3 - L1 - a - b))) ||
         Nat.beq (V - a - b) 0 ||
         Nat.blt (6 * (eOClean n L1 +
            min ((n - 1) / 2 * (V - 1)) (dfCF ((n - 1) / 2) ((3 * n - 1) / 2) a b (V - 1) + (V - 1)) +
            (if V - a - b = 0 then 0 else
              min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world) +
              (V - a - b - 1) * alphaC1 n L1 world + alphaCap n L1 world)))
            (16 * ((n - 1) / 2) * ((n - 1) / 2) + 2 * ((n - 1) / 2) + 6 * ((n - 1) / 2) * (L1 + V)) ||
         (c3PtOk ((n - 1) / 2) a b L1 (eOClean n L1)
            (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world))
            (alphaP2 n L1 world) (alphaC1 n L1 world) (alphaCap n L1 world) V 1 &&
          c3PtOk ((n - 1) / 2) a b L1 (eOClean n L1)
            (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world))
            (alphaP2 n L1 world) (alphaC1 n L1 world) (alphaCap n L1 world) V (V - a - b))) = true →
        6 * (eOClean n L1 + (n - 1) / 2 * (4 * n - 3 - L1 - 1) +
          min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world) +
          (4 * n - 3 - L1 - a - b) * alphaC1 n L1 world + (alphaCap n L1 world - alphaC1 n L1 world)) <
          16 * ((n - 1) / 2) * ((n - 1) / 2) + 2 * ((n - 1) / 2) + 6 * ((n - 1) / 2) * (L1 + (4 * n - 3 - L1)) ∨
        ((V - a - b = 0 ∨
          6 * (eOClean n L1 + min ((n - 1) / 2 * (V - 1)) (dfCF ((n - 1) / 2) ((3 * n - 1) / 2) a b (V - 1) + (V - 1)) +
            (if V - a - b = 0 then 0 else
              min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world) +
              (V - a - b - 1) * alphaC1 n L1 world + alphaCap n L1 world)) <
            16 * ((n - 1) / 2) * ((n - 1) / 2) + 2 * ((n - 1) / 2) + 6 * ((n - 1) / 2) * (L1 + V)) ∨
         h0 = 0 ∨
         6 * (eOClean n L1 + min ((n - 1) / 2 * (V - 1)) (dfCF ((n - 1) / 2) ((3 * n - 1) / 2) a b (V - h0) + (V - h0) + h0 / 2) +
           (min ((a + b) * alphaP2 n L1 world) (dflyCrAllCap n L1 a b (alphaP2 n L1 world) (alphaP2 n L1 world) world) +
            (V - a - b - h0) * alphaP2 n L1 world + (h0 - 1) * alphaC1 n L1 world + alphaCap n L1 world)) <
           16 * ((n - 1) / 2) * ((n - 1) / 2) + 2 * ((n - 1) / 2) + 6 * ((n - 1) / 2) * (L1 + V)) := by
      intro h3
      rcases Bool.or_eq_true _ _ |>.mp h3 with h3 | h2pt
      · rcases Bool.or_eq_true _ _ |>.mp h3 with h3 | hVfast
        · rcases Bool.or_eq_true _ _ |>.mp h3 with h3 | hW0
          · rcases Bool.or_eq_true _ _ |>.mp h3 with hf3o | hf3n
            · exact Or.inl (Nat.blt_eq.mp hf3o)
            · rcases hf3New_lift hf3n with hh0z | hbd
              · exact Or.inr (Or.inr (Or.inl hh0z))
              · exact Or.inr (Or.inr (Or.inr hbd))
          · exact Or.inr (Or.inl (Or.inl (Nat.beq_eq.mp hW0)))
        · exact Or.inr (Or.inl (Or.inr (Nat.blt_eq.mp hVfast)))
      · by_cases hh0z : h0 = 0
        · exact Or.inr (Or.inr (Or.inl hh0z))
        · simp only [Bool.and_eq_true] at h2pt
          exact Or.inr (Or.inr (Or.inr (c3PtOk_sound (by omega) hh0 habV (c3PtOk_interval_h (by omega) (by omega) hh0 h2pt.1 h2pt.2))))
    rcases ite_true_eq_true hV with hboth | hV
    · simp only [Bool.and_eq_true] at hboth
      refine ⟨?_, ?_⟩
      · rcases Bool.or_eq_true _ _ |>.mp hboth.1 with hf1 | hV1
        · simp only [Bool.and_eq_true, Nat.blt_eq] at hf1
          exact Or.inl ⟨hf1.1.1, hf1.1.2, hf1.2⟩
        · exact Or.inr (Or.inl (Nat.blt_eq.mp hV1))
      · rcases liftC3Fast hboth.2 with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · have hh := allRange_sound 0 (V - a - b + 1) _ hV h0 (Nat.zero_le _) (by omega)
      simp only [Bool.and_eq_true] at hh
      refine ⟨?_, ?_⟩
      · rcases ite_true_eq_true hh.1 with hc1 | hok1
        · rcases Bool.or_eq_true _ _ |>.mp hc1 with hf1 | hV1
          · simp only [Bool.and_eq_true, Nat.blt_eq] at hf1
            exact Or.inl ⟨hf1.1.1, hf1.1.2, hf1.2⟩
          · exact Or.inr (Or.inl (Nat.blt_eq.mp hV1))
        · right; right
          rcases ite_true_eq_true hok1 with hd1 | hok1
          · exact Or.inl (Nat.blt_eq.mp hd1)
          · right
            obtain ⟨hd2, hok1⟩ := ite_prop_false_eq_true hok1
            simp only [Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hd2
            simp only [Bool.and_eq_true, Nat.blt_eq] at hok1
            exact ⟨⟨hd2.1.1.1, hd2.1.1.2, hd2.1.2, hd2.2⟩, hok1.1, hok1.2⟩
      · rcases ite_true_eq_true hh.2 with hc30 | hok3
        · rcases Bool.or_eq_true _ _ |>.mp hc30 with h3 | hh0z
          · rcases liftC3Fast h3 with h1 | h2 | h3 | h4
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · exact Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp hh0z)))
        · right; right; right
          rcases ite_true_eq_true hok3 with hmin3 | hok3
          · exact Or.inl (Nat.blt_eq.mp hmin3)
          · right
            rcases ite_true_eq_true hok3 with hle3 | hok3
            · exact Or.inl (Nat.ble_eq.mp hle3)
            · right
              rcases ite_true_eq_true hok3 with hd1 | hok3
              · exact Or.inl (Nat.blt_eq.mp hd1)
              · right
                obtain ⟨hd2, hok3⟩ := ite_prop_false_eq_true hok3
                simp only [Nat.ble_eq, Nat.beq_eq] at hd2
                simp only [Bool.and_eq_true, Nat.blt_eq] at hok3
                exact ⟨⟨hd2.1.1, hd2.1.2, hd2.2⟩, hok3.1, hok3.2⟩

/-! ### Section 4: Fast-Path Convexity Soundness & Oracle Bridge -/

private lemma fast_dfly_quad_sound {k a b V1 Vhi V eO C1 a1 L1 : ℕ}
    (hV1 : a + b ≤ V1) (hlo : V1 ≤ V) (hhi : V ≤ Vhi)
    (hq1 : 3 * (V1 * V1 + 4 * a * b + 4 * (V1 - a - b)) + 24 * (eO + C1 + (V1 - a - b) * a1) <
      4 * (16 * k * k + 2 * k + 6 * k * (L1 + V1)))
    (hqh : 3 * (Vhi * Vhi + 4 * a * b + 4 * (Vhi - a - b)) + 24 * (eO + C1 + (Vhi - a - b) * a1) <
      4 * (16 * k * k + 2 * k + 6 * k * (L1 + Vhi))) :
    3 * (V * V + 4 * a * b + 4 * (V - a - b)) + 24 * (eO + C1 + (V - a - b) * a1) <
      4 * (16 * k * k + 2 * k + 6 * k * (L1 + V)) := by
  by_cases heq : V1 = Vhi
  · have : V = V1 := by omega
    subst this; exact hq1
  · have hpos : (0 : ℤ) < (Vhi : ℤ) - V1 := by omega
    have h1 : (V : ℤ) * V * ((Vhi : ℤ) - V1) ≤
        ((Vhi : ℤ) - V) * (V1 * V1) + ((V : ℤ) - V1) * (Vhi * Vhi) := by
      have hid : ((Vhi : ℤ) - V) * (V1 * V1) + ((V : ℤ) - V1) * (Vhi * Vhi) -
          (V : ℤ) * V * ((Vhi : ℤ) - V1) = ((Vhi : ℤ) - V) * ((V : ℤ) - V1) * ((Vhi : ℤ) - V1) := by ring
      have hge1 : (0 : ℤ) ≤ (Vhi : ℤ) - V := by omega
      have hge2 : (0 : ℤ) ≤ (V : ℤ) - V1 := by omega
      have hprod : (0 : ℤ) ≤ ((Vhi : ℤ) - V) * ((V : ℤ) - V1) * ((Vhi : ℤ) - V1) :=
        mul_nonneg (mul_nonneg hge1 hge2) (le_of_lt hpos)
      linarith
    have hsub1 : a ≤ V1 ∧ b ≤ V1 - a := ⟨by omega, by omega⟩
    have hsubV : a ≤ V ∧ b ≤ V - a := ⟨by omega, by omega⟩
    have hsubh : a ≤ Vhi ∧ b ≤ Vhi - a := ⟨by omega, by omega⟩
    zify [hsub1.1, hsub1.2, hsubV.1, hsubV.2, hsubh.1, hsubh.2] at hq1 hqh ⊢
    have hge1 : (0 : ℤ) ≤ (Vhi : ℤ) - V := by omega
    have hge2 : (0 : ℤ) ≤ (V : ℤ) - V1 := by omega
    have hm1 : ((Vhi : ℤ) - V) * (3 * ((V1 : ℤ) * V1 + 4 * a * b + 4 * (V1 - a - b)) + 24 * (eO + C1 + (V1 - a - b) * a1)) ≤
        ((Vhi : ℤ) - V) * (4 * (16 * k * k + 2 * k + 6 * k * (L1 + V1))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hq1) hge1
    have hm2 : ((V : ℤ) - V1) * (3 * ((Vhi : ℤ) * Vhi + 4 * a * b + 4 * (Vhi - a - b)) + 24 * (eO + C1 + (Vhi - a - b) * a1)) ≤
        ((V : ℤ) - V1) * (4 * (16 * k * k + 2 * k + 6 * k * (L1 + Vhi))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hqh) hge2
    have hstrict : ((Vhi : ℤ) - V) * (3 * ((V1 : ℤ) * V1 + 4 * a * b + 4 * (V1 - a - b)) + 24 * (eO + C1 + (V1 - a - b) * a1)) +
        ((V : ℤ) - V1) * (3 * ((Vhi : ℤ) * Vhi + 4 * a * b + 4 * (Vhi - a - b)) + 24 * (eO + C1 + (Vhi - a - b) * a1)) <
        ((Vhi : ℤ) - V) * (4 * (16 * k * k + 2 * k + 6 * k * (L1 + V1))) +
        ((V : ℤ) - V1) * (4 * (16 * k * k + 2 * k + 6 * k * (L1 + Vhi))) := by
      by_cases hv : V = V1
      · have hpos1 : (0 : ℤ) < (Vhi : ℤ) - V := by omega
        have hm1' := mul_lt_mul_of_pos_left hq1 hpos1
        linarith
      · have hpos2 : (0 : ℤ) < (V : ℤ) - V1 := by omega
        have hm2' := mul_lt_mul_of_pos_left hqh hpos2
        linarith
    have hcomb : ((Vhi : ℤ) - V1) * (3 * ((V : ℤ) * V + 4 * a * b + 4 * (V - a - b)) + 24 * (eO + C1 + (V - a - b) * a1)) <
        ((Vhi : ℤ) - V1) * (4 * (16 * k * k + 2 * k + 6 * k * (L1 + V))) := by
      linarith
    nlinarith

private lemma vz_on_finset {n m : ℕ}
    (hvz : ∀ n' r : ℕ, 11 ≤ n' → Odd n' → n' ≤ r →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, n' ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ (n' - 1) / 2)
    (hn : 11 ≤ n) (hodd : Odd n)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (S0 : Finset (Fin m))
    (hrem : ∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce (S0 : Set (Fin m)))) :
    ∀ S : Finset (Fin m), S ⊆ S0 → n ≤ S.card → GraphLib.IsTwoConnectedOn G S →
      ¬ (G.induce (S : Set (Fin m))).IsBipartite → ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ (n - 1) / 2 := by
  intro S hSS0 hSc h2c hnb
  let e : Fin S.card ≃ ↑S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let H : SimpleGraph (Fin S.card) := (G.induce (S : Set (Fin m))).comap e
  let iso : H ≃g G.induce (S : Set (Fin m)) :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hconn : ∀ v : Fin S.card, (H.induce {u | u ≠ v}).Connected := by
    intro v
    have h2v := h2c.2 (e v)
    let e' : {u : Fin S.card // u ≠ v} ≃ {w : ↑S // w ≠ e v} :=
      { toFun := fun x => ⟨e x.1, fun h => x.2 (e.injective h)⟩
        invFun := fun y => ⟨e.symm y.1, fun h => y.2 ((e.apply_symm_apply y.1).symm.trans (congrArg e h))⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
    let iso' : H.induce {u | u ≠ v} ≃g (G.induce (S : Set (Fin m))).induce {w | w ≠ e v} :=
      { toEquiv := e', map_rel_iff' := Iff.rfl }
    exact iso'.symm.connected_iff.mp h2v
  have hnbH : ¬ H.IsBipartite := fun ⟨c⟩ => hnb ⟨c.comp iso.symm.toHom⟩
  have hnoH : ∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ H) := by
    intro L hL hLo hsub
    have hsubS : cycleGraph L ⊑ G.induce (S : Set (Fin m)) := hsub.trans ⟨iso.toEmbedding.toCopy⟩
    have hinc : G.induce (S : Set (Fin m)) ↪g G.induce (S0 : Set (Fin m)) :=
      { toFun := fun x => ⟨x.1, hSS0 x.2⟩
        inj' := fun a b h => Subtype.ext (congrArg (Subtype.val : ↑S0 → Fin m) h)
        map_rel_iff' := Iff.rfl }
    exact hrem L hL hLo (hsubS.trans ⟨hinc.toCopy⟩)
  obtain ⟨v, hv⟩ := hvz n S.card hn hodd hSc H hconn hnbH hnoH
  refine ⟨(e v).1, (e v).2, ?_⟩
  have hdeg_eq : (S.filter (G.Adj (e v).1)).card = H.degree v := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => e.symm ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
    · intro w hw
      have hwS := (Finset.mem_filter.mp hw).1
      have hwadj := (Finset.mem_filter.mp hw).2
      rw [SimpleGraph.mem_neighborFinset]
      change G.Adj (e v).1 (e (e.symm ⟨w, hwS⟩)).1
      simpa using hwadj
    · intro a ha b hb hab
      have := e.symm.injective hab
      exact congrArg Subtype.val this
    · intro u hu
      have huadj : G.Adj (e v).1 (e u).1 := (SimpleGraph.mem_neighborFinset H v u).mp hu
      refine ⟨(e u).1, Finset.mem_filter.mpr ⟨(e u).2, huadj⟩, ?_⟩
      simp
  omega

private lemma cross_sum_split {V : Type*} [DecidableEq V]
    (dO : V → ℕ) (U : Finset V) (ap a1 a0 : ℕ) (hap : ap ≤ a1) (ha10 : a1 ≤ a0)
    (ha0 : ∀ u ∈ U, dO u ≤ a0)
    (hc1 : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → min (dO u) (dO v) ≤ a1) :
    let H := U.filter (fun u => ap < dO u)
    (H.card = 0 → ∑ u ∈ U, dO u ≤ U.card * ap) ∧
    (0 < H.card → ∑ u ∈ U, dO u ≤ (U.card - H.card) * ap + (H.card - 1) * a1 + a0) ∧
    ((∀ u ∈ H, dO u ≤ a1) → ∑ u ∈ U, dO u ≤ (U.card - H.card) * ap + H.card * a1) := by
  intro H
  let L := U \ H
  have hdisj : Disjoint H L := Finset.disjoint_sdiff
  have hcov : H ∪ L = U := Finset.union_sdiff_of_subset (Finset.filter_subset _ U)
  have hsum_sp : ∑ u ∈ U, dO u = ∑ u ∈ H, dO u + ∑ u ∈ L, dO u := by
    rw [← hcov, Finset.sum_union hdisj]
  have hL_card : L.card = U.card - H.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => ap < dO u) U)
    change L.card + H.card = U.card at h1; omega
  have hL_sum : ∑ u ∈ L, dO u ≤ (U.card - H.card) * ap := by
    calc ∑ u ∈ L, dO u ≤ ∑ _u ∈ L, ap := Finset.sum_le_sum (fun u hu => by
            have huU := (Finset.mem_sdiff.mp hu).1
            have hunH := (Finset.mem_sdiff.mp hu).2
            by_contra hgt; push Not at hgt
            exact hunH (Finset.mem_filter.mpr ⟨huU, hgt⟩))
      _ = L.card * ap := by simp
      _ = (U.card - H.card) * ap := by rw [hL_card]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hH0 : H = ∅ := Finset.card_eq_zero.mp h0
    rw [h0, Nat.sub_zero] at hL_sum
    rw [hsum_sp, hH0, Finset.sum_empty, zero_add]; exact hL_sum
  · intro hpos
    obtain ⟨u0, hu0H, hu0max⟩ := Finset.exists_max_image H dO (Finset.card_pos.mp hpos)
    have hu0U : u0 ∈ U := (Finset.mem_filter.mp hu0H).1
    have hspH : ∑ u ∈ H, dO u = dO u0 + ∑ u ∈ H.erase u0, dO u := (Finset.add_sum_erase H dO hu0H).symm
    have hrest : ∑ u ∈ H.erase u0, dO u ≤ (H.card - 1) * a1 := by
      calc ∑ u ∈ H.erase u0, dO u ≤ ∑ _u ∈ H.erase u0, a1 := Finset.sum_le_sum (fun u hu => by
              have hne : u ≠ u0 := (Finset.mem_erase.mp hu).1
              have huH : u ∈ H := (Finset.mem_erase.mp hu).2
              have huU : u ∈ U := (Finset.mem_filter.mp huH).1
              have hmin := hc1 u huU u0 hu0U hne
              have hle := hu0max u huH
              omega)
        _ = (H.erase u0).card * a1 := by simp
        _ = (H.card - 1) * a1 := by rw [Finset.card_erase_of_mem hu0H]
    have hu0le := ha0 u0 hu0U
    omega
  · intro hall
    have hH : ∑ u ∈ H, dO u ≤ H.card * a1 := by
      calc ∑ u ∈ H, dO u ≤ ∑ _u ∈ H, a1 := Finset.sum_le_sum hall
        _ = H.card * a1 := by simp
    omega

private lemma will_cr_from_oracle {m n L1 ap cap : ℕ} [NeZero L1]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hn : 11 ≤ n) (hodd : Odd n) (hL1_ge : n + 2 ≤ L1) (hL1_odd : Odd L1)
    (f1 : Fin L1 ↪ Fin m) (hf1 : ∀ j, G.Adj (f1 j) (f1 (j + 1)))
    (hmin1 : ∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G))
    (hwill : ∀ (m' k' d' : ℕ), 5 ≤ k' → 2 ≤ d' →
      ∀ (G' : SimpleGraph (Fin m')) [DecidableRel G'.Adj],
        ¬ (cycleGraph (2 * k' + 1) ⊑ G') →
        ∀ (f : Fin (2 * k' + 1 + d') → Fin m'), Function.Injective f →
          (∀ i, G'.Adj (f i) (f (i + 1))) →
          ∀ (H0 : Finset (Fin m')), (∀ u ∈ H0, ∀ i, u ≠ f i) →
            4 ≤ H0.card →
            (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G'.Adj u)).card) →
            let L := 2 * k' + 1 + d'
            let dO : Fin m' → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G'.Adj u (f x))).card
            let eH := ∑ u ∈ H0, dO u
            (d' ≤ 12 → d' + 7 ≤ 2 * k' → d' + 6 ≤ H0.card → H0.card ≤ 2 * k' →
              ∀ a0, (∀ u ∈ H0, dO u ≤ a0) → 3 * eH ≤ (H0.card - 1) * (L - H0.card + d' + 7) + 3 * a0) ∧
            (H0.card ≤ L → ∀ a0, (∀ u ∈ H0, dO u ≤ a0) →
              ∀ lo hi : ℕ, 1 ≤ lo → hi ≤ L - 1 → lo ≤ hi →
                (∀ r, lo ≤ r → r ≤ hi → (d' + 4 ≤ r ∧ r ≤ d' + H0.card + 1) ∨ (2 * k' + 1 - H0.card - 1 ≤ r ∧ r ≤ 2 * k' - 3)) →
                2 * eH ≤ (H0.card - 1) * (L - (hi - lo + 1) + 1) + 2 * a0) ∧
            (k' = 8 → d' = 2 → 5 ≤ H0.card → eH ≤ 5 * H0.card))
    (H0 : Finset (Fin m)) (hH0O : ∀ u ∈ H0, u ∉ Set.range f1)
    (hH0w : OddFinDP.IsWilliamsonSet G H0)
    (hcap : ∀ u ∈ H0, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ cap)
    (hp2 : ∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
      u ≠ v → G.Adj u w → G.Adj w v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ ap) :
    ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤
      willCrAllCap n L1 H0.card ap cap := by
  let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
  -- Part 1: (t - 1) * ap + cap (any 2 distinct u, v in H0 share a common neighbor w in H0!)
  have hpair_H0 : ∀ u ∈ H0, ∀ v ∈ H0, u ≠ v → min (dO u) (dO v) ≤ ap := by
    intro u hu v hv huv
    have hdu := hH0w.2 u hu; have hdv := hH0w.2 v hv
    have hdisj_or : ¬ Disjoint (H0.filter (G.Adj u)) (H0.filter (G.Adj v)) := by
      intro hd
      have hcard := Finset.card_union_of_disjoint hd
      have hsub : (H0.filter (G.Adj u)) ∪ (H0.filter (G.Adj v)) ⊆ H0 :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hsub; omega
    obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hdisj_or
    have hwH := (Finset.mem_filter.mp hw1).1
    exact hp2 u w v (hH0O u hu) (hH0O w hwH) (hH0O v hv) huv (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2.symm
  have hb_ap : ∑ u ∈ H0, dO u ≤ (H0.card - 1) * ap + cap := by
    obtain ⟨u0, hu0H, hu0max⟩ := Finset.exists_max_image H0 dO (Finset.card_pos.mp (by have := hH0w.1; omega))
    have hsp := (Finset.add_sum_erase H0 dO hu0H).symm
    have hrest : ∑ u ∈ H0.erase u0, dO u ≤ (H0.card - 1) * ap := by
      calc ∑ u ∈ H0.erase u0, dO u ≤ ∑ _u ∈ H0.erase u0, ap := Finset.sum_le_sum (fun u hu => by
              have h1 := hpair_H0 u (Finset.mem_erase.mp hu).2 u0 hu0H (Finset.mem_erase.mp hu).1
              have h2 := hu0max u (Finset.mem_erase.mp hu).2; omega)
        _ = (H0.erase u0).card * ap := by simp
        _ = (H0.card - 1) * ap := by rw [Finset.card_erase_of_mem hu0H]
    have hu0c : dO u0 ≤ cap := hcap u0 hu0H; omega
  -- Helper for any np ∈ [n, L1 - 2] odd
  have hfor_np : ∀ (np : ℕ), n ≤ np → np + 2 ≤ L1 → Odd np → ¬ (cycleGraph np ⊑ G) →
      ∑ u ∈ H0, dO u ≤ willCrForNp np L1 H0.card cap := by
    intro np hnp_lo hnp_hi hnp_odd hno_np
    rcases hnp_odd with ⟨kp, rfl⟩
    let dp := L1 - (2 * kp + 1)
    have hLeq : 2 * kp + 1 + dp = L1 := by omega
    let f' : Fin (2 * kp + 1 + dp) → Fin m := fun i => f1 (Fin.cast hLeq i)
    have hf'inj : Function.Injective f' := fun a b h => Fin.cast_injective hLeq (f1.injective h)
    have hf'cyc : ∀ i : Fin (2 * kp + 1 + dp), G.Adj (f' i) (f' (i + 1)) := fun i => by
      have hcast : Fin.cast hLeq (i + 1) = Fin.cast hLeq i + 1 := by
        apply Fin.ext; simp [Fin.val_add, hLeq]
      dsimp only [f']; rw [hcast]; exact hf1 _
    have hdisj' : ∀ u ∈ H0, ∀ i : Fin (2 * kp + 1 + dp), u ≠ f' i := fun u hu i h =>
      hH0O u hu ⟨Fin.cast hLeq i, h.symm⟩
    have hdO_eq : ∀ u, (Finset.univ.filter (fun x : Fin (2 * kp + 1 + dp) => G.Adj u (f' x))).card = dO u := fun u =>
      Finset.card_bij (fun x _ => Fin.cast hLeq x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => Fin.cast_injective hLeq h)
        (fun y hy => ⟨Fin.cast hLeq.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [f']; simpa using (Finset.mem_filter.mp hy).2⟩, by simp⟩)
    have hor := hwill m kp dp (by omega) (by omega) G hno_np f' hf'inj hf'cyc H0 hdisj' hH0w.1 hH0w.2
    have hcap' : ∀ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * kp + 1 + dp) => G.Adj u (f' x))).card ≤ cap :=
      fun u hu => by rw [hdO_eq u]; exact hcap u hu
    have hsum_eq : ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * kp + 1 + dp) => G.Adj u (f' x))).card =
        ∑ u ∈ H0, dO u := Finset.sum_congr rfl (fun u _ => hdO_eq u)
    have hb0 : ∑ u ∈ H0, dO u ≤ H0.card * cap := by
      calc ∑ u ∈ H0, dO u ≤ ∑ _u ∈ H0, cap := Finset.sum_le_sum hcap
        _ = H0.card * cap := by simp
    unfold willCrForNp
    dsimp only
    have hkp_eq : (2 * kp + 1 - 1) / 2 = kp := by omega
    rw [hkp_eq]
    set lo1 := dp + 4
    set hi1 := min (L1 - 1) (dp + H0.card + 1)
    set lo2 := max 1 (2 * kp + 1 - H0.card - 1)
    set hi2 := 2 * kp + 1 - 4
    set len := if lo1 ≤ hi1 then
      if lo2 ≤ hi2 ∧ lo2 ≤ hi1 + 1 ∧ lo1 ≤ hi2 + 1 then max hi1 hi2 - min lo1 lo2 + 1
      else hi1 - lo1 + 1 else 0
    set b1 := if 4 ≤ H0.card ∧ H0.card ≤ L1 ∧ 0 < len ∧ len ≤ L1 + 1 then
      min (H0.card * cap) (((H0.card - 1) * (L1 - len + 1)) / 2 + cap) else H0.card * cap
    have hle_b1 : ∑ u ∈ H0, dO u ≤ b1 := by
      dsimp only [b1]
      split_ifs with hcond
      · refine le_min hb0 ?_
        by_cases h1 : lo1 ≤ hi1
        · by_cases h2 : lo2 ≤ hi2 ∧ lo2 ≤ hi1 + 1 ∧ lo1 ≤ hi2 + 1
          · have hlen_eq : len = max hi1 hi2 - min lo1 lo2 + 1 := by dsimp only [len]; rw [if_pos h1, if_pos h2]
            have hsh := hor.2.1 (by omega) cap hcap' (min lo1 lo2) (max hi1 hi2) (by omega) (by omega) (by omega)
              (fun r hr1 hr2 => by omega)
            rw [hsum_eq, hLeq] at hsh
            rw [hlen_eq]; omega
          · have hlen_eq : len = hi1 - lo1 + 1 := by dsimp only [len]; rw [if_pos h1, if_neg h2]
            have hsh := hor.2.1 (by omega) cap hcap' lo1 hi1 (by omega) (by omega) h1
              (fun r hr1 hr2 => Or.inl ⟨by omega, by omega⟩)
            rw [hsum_eq, hLeq] at hsh
            rw [hlen_eq]; omega
        · have hlen_eq : len = 0 := by dsimp only [len]; rw [if_neg h1]
          omega
      · exact hb0
    change ∑ u ∈ H0, dO u ≤ if 2 ≤ dp ∧ dp ≤ 12 ∧ dp + 7 ≤ 2 * kp ∧ dp + 6 ≤ H0.card ∧ H0.card ≤ 2 * kp ∧ H0.card ≤ L1 + dp + 7 then
      min b1 (((H0.card - 1) * (L1 - H0.card + dp + 7) + 3 * cap) / 3) else b1
    split_ifs with h3
    · refine le_min hle_b1 ?_
      have h3b := hor.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1 cap hcap'
      rw [hsum_eq, hLeq] at h3b
      omega
    · exact hle_b1
  have hr1 : ∑ u ∈ H0, dO u ≤ willCrForNp n L1 H0.card cap :=
    hfor_np n (le_refl n) hL1_ge hodd (hmin1 n (le_refl n) (by omega) hodd)
  have hr2 : ∑ u ∈ H0, dO u ≤ willCrForNp (L1 - 2) L1 H0.card cap := by
    have hL2odd : Odd (L1 - 2) := by rcases hL1_odd with ⟨j, rfl⟩; exact ⟨j - 1, by omega⟩
    exact hfor_np (L1 - 2) (by omega) (by omega) hL2odd (hmin1 (L1 - 2) (by omega) (by omega) hL2odd)
  unfold willCrAllCap
  dsimp only
  have hmain : ∑ u ∈ H0, dO u ≤ min ((H0.card - 1) * ap + cap)
      (min (willCrForNp n L1 H0.card cap) (if L1 = n + 2 then willCrForNp n L1 H0.card cap else willCrForNp (L1 - 2) L1 H0.card cap)) := by
    refine le_min hb_ap (le_min hr1 ?_)
    split_ifs <;> assumption
  by_cases h19 : L1 = 19 ∧ 5 ≤ H0.card
  · rw [if_pos h19]; refine le_min hmain ?_
    rcases h19 with ⟨hL19, ht5⟩
    subst hL19
    have hno17 : ¬ (cycleGraph 17 ⊑ G) := hmin1 17 (by omega) (by omega) ⟨8, rfl⟩
    have hor := hwill m 8 2 (by omega) (by omega) G hno17 f1 f1.injective hf1 H0
      (fun u hu i h => hH0O u hu ⟨i, h.symm⟩) hH0w.1 hH0w.2
    exact hor.2.2 rfl rfl ht5
  · rw [if_neg h19]; exact hmain

private lemma dfly_cr_from_oracle {m n L1 ap cap world : ℕ} [NeZero L1]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hn : 11 ≤ n) (hodd : Odd n) (hL1_ge : n + 2 ≤ L1) (hL1_odd : Odd L1)
    (hind : ∀ I : Finset (Fin m), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ (3 * n - 1) / 2)
    (f1 : Fin L1 ↪ Fin m) (hf1 : ∀ j, G.Adj (f1 j) (f1 (j + 1)))
    (hmin1 : ∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G))
    (heO : (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ eOClean n L1)
    (hdfly : ∀ (m' k' d' : ℕ), 5 ≤ k' → 2 ≤ d' → Even d' →
      ∀ (G' : SimpleGraph (Fin m')) [DecidableRel G'.Adj],
        ¬ (cycleGraph (2 * k' + 1) ⊑ G') →
        ∀ (f : Fin (2 * k' + 1 + d') → Fin m'), Function.Injective f →
          (∀ i, G'.Adj (f i) (f (i + 1))) →
          ∀ (A B : Finset (Fin m')), Disjoint A B →
            (∀ u ∈ A ∪ B, ∀ i, u ≠ f i) →
            3 ≤ A.card → A.card ≤ B.card →
            (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G'.Adj a)).card) →
            (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G'.Adj b)).card) →
            let L := 2 * k' + 1 + d'
            let dO : Fin m' → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G'.Adj u (f x))).card
            let eA := ∑ u ∈ A, dO u
            let eB := ∑ v ∈ B, dO v
            let eAB := ∑ u ∈ A, (B.filter (G'.Adj u)).card
            let eO := (G'.induce ((Finset.univ.image f : Finset (Fin m')) : Set (Fin m'))).edgeFinset.card
            (k' + 1 ≤ A.card → 2 * (eA + eB) ≤ 2 * B.card * (d' + 4) + L) ∧
            (∀ cap0 : ℕ, (∀ u ∈ A ∪ B, dO u ≤ cap0) →
              let p := d' / 2 + 2
              let qA := min (d' / 2 + A.card) ((L - 1) / 2)
              let qB := min (d' / 2 + A.card + (if A.card < B.card then 1 else 0)) ((L - 1) / 2)
              let wA := rClusterEff L p qA
              let wB := rClusterEff L p qB
              let ncap := L - 2 * min (A.card - 1) (k' - 2)
              let wA2 := min wA ncap
              let wB2 := min wB ncap
              (eB = 0 → eA + eB ≤ min (wA * A.card + (L - wA)) (A.card * cap0)) ∧
              (eA = 0 → eA + eB ≤ min (wB * B.card + (L - wB)) (B.card * cap0)) ∧
              (0 < eA → 0 < eB → eA + eB ≤
                min (wA2 * A.card + (ncap - wA2)) (A.card * cap0) +
                min (wB2 * B.card + (ncap - wB2)) (B.card * cap0))) ∧
            (d' = 2 → k' + 1 ≤ A.card → 0 < eA → 0 < eB →
              (∀ w : Fin m', w ∉ A ∪ B → (∀ i, w ≠ f i) → (∃ u ∈ A ∪ B, G'.Adj w u) → dO w ≤ 4) ∧
              eA ≤ 2 * A.card ∧ eB ≤ 2 * B.card ∧
              (∀ hi : ℕ,
                (∀ I : Finset (Fin m'), (∀ x ∈ I, ∀ y ∈ I, ¬ G'.Adj x y) → I.card ≤ hi) →
                (∀ x ∈ A, ∀ y ∈ A, ¬ G'.Adj x y) →
                (∀ x ∈ B, ∀ y ∈ B, ¬ G'.Adj x y) →
                (B.card = hi → False) ∧
                (B.card + 1 = hi → eO < (2 * k' - 1) * (2 * k' - 2) / 2 → eB ≤ B.card + 4) ∧
                (B.card + 2 = hi → A.card = B.card →
                  ((k' = 5 ∧ eO ≤ 26) ∨ (k' = 6 ∧ eO ≤ 39) ∨ (k' = 7 ∧ eO ≤ 52)) →
                  eAB + eA + eB ≤ A.card * B.card + 2 * A.card + B.card + 4))) ∧
            (k' = 8 → d' = 2 → A.card = 4 → B.card = 4 → eA + eB ≤ 40))
    (A B : Finset (Fin m)) (hABO : ∀ u ∈ A ∪ B, u ∉ Set.range f1)
    (hcore : OddFinDP.IsAsymDFLYCore G 3 A B)
    (hcap : ∀ u ∈ A ∪ B, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ cap)
    (hc1 : ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, u ≠ v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ alphaC1 n L1 world)
    (hp2 : ∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
      u ≠ v → G.Adj u w → G.Adj w v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ ap)
    (hap_le : ap ≤ alphaC1 n L1 world) (ha1_le : alphaC1 n L1 world ≤ cap ∨ ∀ u ∈ A ∪ B, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ ap) :
    let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
    let eA := ∑ u ∈ A, dO u
    let eB := ∑ v ∈ B, dO v
    let eAB := ∑ u ∈ A, (B.filter (G.Adj u)).card
    let hi := (3 * n - 1) / 2
    eA + eB ≤ dflyCrAllCap n L1 A.card B.card ap cap world ∨
    (B.card + 2 = hi ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) ∧ 0 < eA ∧ 0 < eB ∧
      eAB + eA + eB ≤ A.card * B.card + dflyCrAllCap n L1 A.card B.card ap cap world) := by
  intro dO eA eB eAB hi
  have hdisj := hcore.1; have hA3 := hcore.2.1; have hAB := hcore.2.2.1
  have hAind := hcore.2.2.2.1; have hBind := hcore.2.2.2.2.1
  have hdegA := hcore.2.2.2.2.2.1; have hdegB := hcore.2.2.2.2.2.2
  -- Same-side pairs share a common neighbor on the opposite side => P2 bound!
  have hpair_same : ∀ (X Y : Finset (Fin m)), X ∪ Y ⊆ A ∪ B →
      (∀ x ∈ X, (Y.card + 1) / 2 + 1 ≤ (Y.filter (G.Adj x)).card) →
      ∀ u ∈ X, ∀ v ∈ X, u ≠ v → min (dO u) (dO v) ≤ ap := by
    intro X Y hXY hdegX u hu v hv huv
    have hdu := hdegX u hu; have hdv := hdegX v hv
    have hnd : ¬ Disjoint (Y.filter (G.Adj u)) (Y.filter (G.Adj v)) := by
      intro hd
      have hcard := Finset.card_union_of_disjoint hd
      have hle := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj u) Y) (Finset.filter_subset (G.Adj v) Y))
      omega
    obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnd
    have hwY := (Finset.mem_filter.mp hw1).1
    exact hp2 u w v (hABO u (hXY (Finset.mem_union_left Y hu))) (hABO w (hXY (Finset.mem_union_right X hwY)))
      (hABO v (hXY (Finset.mem_union_left Y hv))) huv (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2.symm
  -- At most 1 vertex in A has dO > ap and at most 1 vertex in B has dO > ap, and by C1 at most 1 of those 2 has dO > a1!
  have hside_max : ∀ (X : Finset (Fin m)), 1 ≤ X.card → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → min (dO u) (dO v) ≤ ap) →
      ∃ u0 ∈ X, ∑ u ∈ X, dO u ≤ (X.card - 1) * ap + dO u0 := by
    intro X hX hpair
    obtain ⟨u0, hu0X, hu0m⟩ := Finset.exists_max_image X dO (Finset.card_pos.mp (by omega))
    refine ⟨u0, hu0X, ?_⟩
    rw [← Finset.add_sum_erase X dO hu0X]
    have hrest : ∑ u ∈ X.erase u0, dO u ≤ (X.card - 1) * ap := by
      calc ∑ u ∈ X.erase u0, dO u ≤ ∑ _u ∈ X.erase u0, ap := Finset.sum_le_sum (fun u hu => by
              have h1 := hpair u (Finset.mem_erase.mp hu).2 u0 hu0X (Finset.mem_erase.mp hu).1
              have h2 := hu0m u (Finset.mem_erase.mp hu).2; omega)
        _ = (X.erase u0).card * ap := by simp
        _ = (X.card - 1) * ap := by rw [Finset.card_erase_of_mem hu0X]
    omega
  have hbest_ap : eA + eB ≤ (A.card + B.card - 2) * ap + alphaC1 n L1 world + cap := by
    obtain ⟨uA, huA, hsumA⟩ := hside_max A (by omega) (hpair_same A B (Subset.refl _) hdegA)
    obtain ⟨uB, huB, hsumB⟩ := hside_max B (by omega) (hpair_same B A (by rw [Finset.union_comm]) hdegB)
    have hne : uA ≠ uB := fun h => Finset.disjoint_left.mp hdisj huA (h ▸ huB)
    have hmin : min (dO uA) (dO uB) ≤ alphaC1 n L1 world :=
      hc1 uA (Finset.mem_union_left B huA) uB (Finset.mem_union_right A huB) hne
    have hcuA : dO uA ≤ cap := hcap uA (Finset.mem_union_left B huA)
    have hcuB : dO uB ≤ cap := hcap uB (Finset.mem_union_right A huB)
    have heq : (A.card - 1) * ap + (B.card - 1) * ap = (A.card + B.card - 2) * ap := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  -- Helper for np ∈ [n, L1 - 2] odd
  have hfor_np : ∀ (np : ℕ), n ≤ np → np + 2 ≤ L1 → Odd np → ¬ (cycleGraph np ⊑ G) →
      eA + eB ≤ dflyCrForNp np L1 A.card B.card cap hi ∨
      (B.card + 2 = hi ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) ∧ 0 < eA ∧ 0 < eB ∧
        eAB + eA + eB ≤ A.card * B.card + dflyCrForNp np L1 A.card B.card cap hi) := by
    intro np hnp_lo hnp_hi hnp_odd hno_np
    rcases hnp_odd with ⟨kp, rfl⟩
    let dp := L1 - (2 * kp + 1)
    have hLeq : 2 * kp + 1 + dp = L1 := by omega
    have hdev : Even dp := by rcases hL1_odd with ⟨j, rfl⟩; exact ⟨j - kp, by omega⟩
    let f' : Fin (2 * kp + 1 + dp) → Fin m := fun i => f1 (Fin.cast hLeq i)
    have hf'inj : Function.Injective f' := fun a b h => Fin.cast_injective hLeq (f1.injective h)
    have hf'cyc : ∀ i : Fin (2 * kp + 1 + dp), G.Adj (f' i) (f' (i + 1)) := fun i => by
      have hcast : Fin.cast hLeq (i + 1) = Fin.cast hLeq i + 1 := by
        apply Fin.ext; simp [Fin.val_add, hLeq]
      dsimp only [f']; rw [hcast]; exact hf1 _
    have hdisj' : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * kp + 1 + dp), u ≠ f' i := fun u hu i h =>
      hABO u hu ⟨Fin.cast hLeq i, h.symm⟩
    have hdO_eq : ∀ u, (Finset.univ.filter (fun x : Fin (2 * kp + 1 + dp) => G.Adj u (f' x))).card = dO u := fun u =>
      Finset.card_bij (fun x _ => Fin.cast hLeq x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => Fin.cast_injective hLeq h)
        (fun y hy => ⟨Fin.cast hLeq.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [f']; simpa using (Finset.mem_filter.mp hy).2⟩, by simp⟩)
    have hsumA_eq : ∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * kp + 1 + dp) => G.Adj u (f' x))).card = eA :=
      Finset.sum_congr rfl (fun u _ => hdO_eq u)
    have hsumB_eq : ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * kp + 1 + dp) => G.Adj v (f' x))).card = eB :=
      Finset.sum_congr rfl (fun v _ => hdO_eq v)
    have himg_eq : Finset.univ.image f' = Finset.univ.image f1 := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi'⟩ => ⟨Fin.cast hLeq i, hi'⟩, fun ⟨j, hj⟩ => ⟨Fin.cast hLeq.symm j, by dsimp [f']; simpa using hj⟩⟩
    have hor := hdfly m kp dp (by omega) (by omega) hdev G hno_np f' hf'inj hf'cyc A B hdisj hdisj' hA3 hAB hdegA hdegB
    have hcap' : ∀ u ∈ A ∪ B, (Finset.univ.filter (fun x : Fin (2 * kp + 1 + dp) => G.Adj u (f' x))).card ≤ cap :=
      fun u hu => by rw [hdO_eq u]; exact hcap u hu
    have hb_cap : eA + eB ≤ (A.card + B.card) * cap := by
      have hA : eA ≤ A.card * cap := calc eA ≤ ∑ _u ∈ A, cap := Finset.sum_le_sum (fun u hu => hcap u (Finset.mem_union_left B hu))
        _ = A.card * cap := by simp
      have hB : eB ≤ B.card * cap := calc eB ≤ ∑ _v ∈ B, cap := Finset.sum_le_sum (fun v hv => hcap v (Finset.mem_union_right A hv))
        _ = B.card * cap := by simp
      rw [Nat.add_mul]; omega
    unfold dflyCrForNp
    dsimp only
    have hkp_eq : (2 * kp + 1 - 1) / 2 = kp := by omega
    rw [hkp_eq]
    set best := if kp + 1 ≤ A.card then min ((A.card + B.card) * cap) ((2 * B.card * (dp + 4) + L1) / 2) else (A.card + B.card) * cap
    set p := dp / 2 + 2
    set qA := min (dp / 2 + A.card) ((L1 - 1) / 2)
    set qB := min (dp / 2 + A.card + if A.card < B.card then 1 else 0) ((L1 - 1) / 2)
    set wA := rClusterEff L1 p qA
    set wB := rClusterEff L1 p qB
    set c1 := min (wA * A.card + (L1 - wA)) (A.card * cap)
    set c2 := min (wB * B.card + (L1 - wB)) (B.card * cap)
    set ncap := L1 - 2 * min (A.card - 1) (kp - 2)
    set wA2 := min wA ncap
    set wB2 := min wB ncap
    set cb0 := min (wA2 * A.card + (ncap - wA2)) (A.card * cap) + min (wB2 * B.card + (ncap - wB2)) (B.card * cap)
    have hb_best : eA + eB ≤ best := by
      dsimp only [best]
      split_ifs with hkp
      · refine le_min hb_cap ?_
        have hhi_a := hor.1 hkp
        rw [hsumA_eq, hsumB_eq, hLeq] at hhi_a; omega
      · exact hb_cap
    have hrcl := hor.2.1 cap hcap'
    rw [hsumA_eq, hsumB_eq, hLeq] at hrcl
    have hrc1 : eB = 0 → eA + eB ≤ c1 := hrcl.1
    have hrc2 : eA = 0 → eA + eB ≤ c2 := hrcl.2.1
    have hrcb : 0 < eA → 0 < eB → eA + eB ≤ cb0 := hrcl.2.2
    change eA + eB ≤ min best (max (max c1 c2) (if dp = 2 ∧ kp + 1 ≤ A.card then
        min cb0 (if B.card = hi then 0
          else if B.card + 1 = hi ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) then 2 * A.card + B.card + 4
          else if B.card + 2 = hi ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) then 2 * A.card + B.card + 4
          else 2 * A.card + 2 * B.card)
      else cb0)) ∨
      (B.card + 2 = hi ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) ∧ 0 < eA ∧ 0 < eB ∧
        eAB + eA + eB ≤ A.card * B.card + min best (max (max c1 c2) (if dp = 2 ∧ kp + 1 ≤ A.card then
          min cb0 (if B.card = hi then 0
            else if B.card + 1 = hi ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) then 2 * A.card + B.card + 4
            else if B.card + 2 = hi ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) then 2 * A.card + B.card + 4
            else 2 * A.card + 2 * B.card)
        else cb0)))
    by_cases heB0 : eB = 0
    · left; exact le_min hb_best (le_trans (hrc1 heB0) (le_trans (le_max_left _ _) (le_max_left _ _)))
    · by_cases heA0 : eA = 0
      · left; exact le_min hb_best (le_trans (hrc2 heA0) (le_trans (le_max_right _ _) (le_max_left _ _)))
      · have hApos : 0 < eA := by omega
        have hBpos : 0 < eB := by omega
        have hcb0 := hrcb hApos hBpos
        by_cases hsh_cond : dp = 2 ∧ kp + 1 ≤ A.card
        · rcases hsh_cond with ⟨hdp2, hAkp⟩
          have hsh := hor.2.2.1 hdp2 hAkp (by rwa [hsumA_eq]) (by rwa [hsumB_eq])
          rw [hsumA_eq, hsumB_eq, himg_eq] at hsh
          have hsh2 := hsh.2.2.2 hi hind hAind hBind
          rw [if_pos ⟨hdp2, hAkp⟩]
          by_cases hBeq : B.card = hi
          · exact False.elim (hsh2.1 hBeq)
          · rw [if_neg hBeq]
            have heO_13 : L1 = 13 → (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ 26 := by
              intro h13; have hn11 : n = 11 := by omega
              subst hn11; subst h13; have h := heO; norm_num [eOClean] at h; omega
            have heO_15 : L1 = 15 → (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ 39 := by
              intro h15; subst h15
              have hn_c : n = 11 ∨ n = 13 := by rcases hodd with ⟨k0, rfl⟩; omega
              rcases hn_c with rfl | rfl <;> (have h := heO; norm_num [eOClean] at h; omega)
            have heO_17 : L1 = 17 → (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ 52 := by
              intro h17; subst h17
              have hn_c : n = 11 ∨ n = 13 ∨ n = 15 := by rcases hodd with ⟨k0, rfl⟩; omega
              rcases hn_c with rfl | rfl | rfl <;> (have h := heO; norm_num [eOClean] at h; omega)
            by_cases hB1 : B.card + 1 = hi ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17)
            · left; rw [if_pos hB1]
              have heO_lt : (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card <
                  (2 * kp - 1) * (2 * kp - 2) / 2 := by
                rcases hB1.2 with h13 | h15 | h17
                · have hkp5 : kp = 5 := by omega
                  have := heO_13 h13; rw [hkp5]; omega
                · have hkp6 : kp = 6 := by omega
                  have := heO_15 h15; rw [hkp6]; omega
                · have hkp7 : kp = 7 := by omega
                  have := heO_17 h17; rw [hkp7]; omega
              have heB_le := hsh2.2.1 hB1.1 heO_lt
              have heA_le := hsh.2.1
              exact le_min hb_best (le_trans (le_min hcb0 (by omega)) (le_max_right _ _))
            · rw [if_neg hB1]
              by_cases hB2 : B.card + 2 = hi ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17)
              · right; rw [if_pos hB2]
                refine ⟨hB2.1, hB2.2.1, hB2.2.2, hApos, hBpos, ?_⟩
                have heO_c : (kp = 5 ∧ (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ 26) ∨
                    (kp = 6 ∧ (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ 39) ∨
                    (kp = 7 ∧ (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ 52) := by
                  rcases hB2.2.2 with h13 | h15 | h17
                  · exact Or.inl ⟨by omega, heO_13 h13⟩
                  · exact Or.inr (Or.inl ⟨by omega, heO_15 h15⟩)
                  · exact Or.inr (Or.inr ⟨by omega, heO_17 h17⟩)
                have h3 := hsh2.2.2 hB2.1 hB2.2.1 heO_c
                have hABle : eAB ≤ A.card * B.card := OddFinDP.crossE_le_mul G A B
                have hadd_min : ∀ x y z : ℕ, x + min y z = min (x + y) (x + z) := fun _ _ _ => by omega
                rw [hadd_min]
                refine le_min (by omega) (le_trans ?_ (Nat.add_le_add_left (le_max_right _ _) _))
                rw [hadd_min]; exact le_min (by omega) (by omega)
              · left; rw [if_neg hB2]
                exact le_min hb_best (le_trans (le_min hcb0 (by have := hsh.2.1; have := hsh.2.2.1; omega)) (le_max_right _ _))
        · left; rw [if_neg hsh_cond]
          exact le_min hb_best (le_trans hcb0 (le_max_right _ _))
  -- Combine hbest_ap, hfor_np n, hfor_np (L1 - 2), and L1 = 19, a = 4, b = 4!
  have hr1 := hfor_np n (le_refl n) hL1_ge hodd (hmin1 n (le_refl n) (by omega) hodd)
  have hL2odd : Odd (L1 - 2) := by rcases hL1_odd with ⟨j, rfl⟩; exact ⟨j - 1, by omega⟩
  have hr2 := hfor_np (L1 - 2) (by omega) (by omega) hL2odd (hmin1 (L1 - 2) (by omega) (by omega) hL2odd)
  have hL19 : L1 = 19 → A.card = 4 → B.card = 4 → eA + eB ≤ 40 := by
    intro hL19 hA4 hB4; subst hL19
    have hno17 : ¬ (cycleGraph 17 ⊑ G) := hmin1 17 (by omega) (by omega) ⟨8, rfl⟩
    have hor := hdfly m 8 2 (by omega) (by omega) ⟨1, rfl⟩ G hno17 f1 f1.injective hf1 A B hdisj
      (fun u hu i h => hABO u hu ⟨i, h.symm⟩) hA3 hAB hdegA hdegB
    exact hor.2.2.2 rfl rfl hA4 hB4
  have hABle : eAB ≤ A.card * B.card := OddFinDP.crossE_le_mul G A B
  unfold dflyCrAllCap
  dsimp only
  dsimp only [hi] at hr1 hr2
  rcases hr1 with h1 | ⟨hb2, hab, hL13, hAp, hBp, h1'⟩
  · rcases hr2 with h2 | ⟨hb2, hab, hL13, hAp, hBp, h2'⟩
    · left
      have hm : eA + eB ≤ min ((A.card + B.card - 2) * ap + alphaC1 n L1 world + cap)
          (min (dflyCrForNp n L1 A.card B.card cap hi)
               (if L1 = n + 2 then dflyCrForNp n L1 A.card B.card cap hi else dflyCrForNp (L1 - 2) L1 A.card B.card cap hi)) := by
        refine le_min hbest_ap (le_min h1 ?_); split_ifs <;> assumption
      by_cases h19 : L1 = 19 ∧ A.card = 4 ∧ B.card = 4
      · rw [if_pos h19]; exact le_min hm (hL19 h19.1 h19.2.1 h19.2.2)
      · rw [if_neg h19]; exact hm
    · right
      refine ⟨hb2, hab, hL13, hAp, hBp, ?_⟩
      have hnot19 : ¬ (L1 = 19 ∧ A.card = 4 ∧ B.card = 4) := by omega
      have hadd_min : ∀ x y z : ℕ, x + min y z = min (x + y) (x + z) := fun _ _ _ => by omega
      rw [if_neg hnot19, hadd_min, hadd_min]
      refine le_min (by omega) (le_min (by omega) ?_)
      split_ifs <;> omega
  · right
    refine ⟨hb2, hab, hL13, hAp, hBp, ?_⟩
    have hnot19 : ¬ (L1 = 19 ∧ A.card = 4 ∧ B.card = 4) := by omega
    have hadd_min : ∀ x y z : ℕ, x + min y z = min (x + y) (x + z) := fun _ _ _ => by omega
    rw [if_neg hnot19, hadd_min, hadd_min]
    refine le_min (by omega) (le_min h1' ?_)
    split_ifs
    · exact h1'
    · rcases hr2 with h2 | ⟨_, _, _, _, _, h2'⟩
      · omega
      · exact h2'

private lemma edge_partition_OS {m L1 : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (f1 : Fin L1 ↪ Fin m) :
    let O : Finset (Fin m) := Finset.univ.image f1
    let S : Finset (Fin m) := Finset.univ \ O
    G.edgeFinset.card =
      (G.induce (O : Set (Fin m))).edgeFinset.card +
      (G.induce (S : Set (Fin m))).edgeFinset.card +
      ∑ u ∈ S, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card := by
  intro O S
  have hdisj : Disjoint O S := Finset.disjoint_sdiff
  have hcov : O ∪ S = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ O)
  have hp := OddFinDP.edge_induce_partition2 G hdisj hcov
  have huniv_eq : (G.induce ((Finset.univ : Finset (Fin m)) : Set (Fin m))).edgeFinset.card = G.edgeFinset.card := by
    let iso : G.induce ((Finset.univ : Finset (Fin m)) : Set (Fin m)) ≃g G :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    refine Finset.card_bij (fun e _ => Sym2.map iso.toEquiv e)
      (fun e he => by induction e using Sym2.ind with | _ a b =>
        rw [Sym2.map_mk]; exact SimpleGraph.mem_edgeFinset.mpr (iso.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp he)))
      (fun _ _ _ _ h => Sym2.map.injective iso.injective h)
      (fun e he => by induction e using Sym2.ind with | _ a b =>
        refine ⟨s(iso.symm a, iso.symm b), SimpleGraph.mem_edgeFinset.mpr (iso.symm.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp he)), ?_⟩
        rw [Sym2.map_mk]; simp)
  rw [huniv_eq, OddFinDP.crossE_symm] at hp
  have hcr_eq : OddFinDP.crossE G S O = ∑ u ∈ S, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card := by
    unfold OddFinDP.crossE
    refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.card_bij (fun y hy => (Finset.mem_image.mp (Finset.mem_filter.mp hy).1).choose)
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_image.mp (Finset.mem_filter.mp hy).1).choose_spec.2
        rw [this]; exact (Finset.mem_filter.mp hy).2⟩)
      (fun a ha b hb hab => by
        have ha' := (Finset.mem_image.mp (Finset.mem_filter.mp ha).1).choose_spec.2
        have hb' := (Finset.mem_image.mp (Finset.mem_filter.mp hb).1).choose_spec.2
        rw [← ha', ← hb', hab])
      (fun x hx => ⟨f1 x, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, (Finset.mem_filter.mp hx).2⟩,
        f1.injective (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)).choose_spec.2⟩)
  omega

private lemma lift_any_to_S {n k m : ℕ} (hn_eq : n = 2 * k + 1) (hk5 : 5 ≤ k)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (S : Finset (Fin m))
    (hind : ∀ I : Finset (Fin m), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ (3 * n - 1) / 2)
    (hvzS : ∀ W : Finset (Fin m), W ⊆ S → n ≤ W.card → GraphLib.IsTwoConnectedOn G W →
      ¬ (G.induce (W : Set (Fin m))).IsBipartite → ∃ u ∈ W, (W.filter (G.Adj u)).card ≤ (n - 1) / 2)
    (hany2 : 1 ≤ anyCF n k ((3 * n - 1) / 2) 2)
    (hany_sl : ∀ m0, 2 ≤ m0 → m0 < 3 * n - 4 → anyCF n k ((3 * n - 1) / 2) m0 * m0 ≤ anyCF n k ((3 * n - 1) / 2) (m0 + 1) * (m0 - 1))
    (hany_vz : ∀ m0, n ≤ m0 → m0 ≤ 3 * n - 4 → anyCF n k ((3 * n - 1) / 2) (m0 - 1) + k ≤ anyCF n k ((3 * n - 1) / 2) m0) :
    ∀ U : Finset (Fin m), U ⊆ S → U.card ≤ 3 * n - 4 →
      (G.induce (U : Set (Fin m))).edgeFinset.card ≤ anyCF n k ((3 * n - 1) / 2) U.card := by
  set hi := (3 * n - 1) / 2
  set Vlim := 3 * n - 4
  have hk_def : (n - 1) / 2 = k := by omega
  have hany_mono : ∀ a b, a ≤ b → b ≤ Vlim → anyCF n k hi a ≤ anyCF n k hi b :=
    mono_of_slope_mono (anyCF n k hi) Vlim (by simp [anyCF]) (by simp [anyCF]) hany_sl
  have hany_cut : ∀ a b, 2 ≤ a → 2 ≤ b → a + b - 1 ≤ Vlim → anyCF n k hi a + anyCF n k hi b ≤ anyCF n k hi (a + b - 1) :=
    superadd_of_slope_mono (anyCF n k hi) Vlim hany_sl
  intro U hUS hUV
  let U' : Finset ↑S := Finset.univ.filter (fun x : ↑S => x.val ∈ U)
  have hU'c : U'.card = U.card := by
    refine Finset.card_bij (fun x _ => x.val) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, hUS hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
  have hmap : U'.map ⟨Subtype.val, Subtype.val_injective⟩ = U := by
    ext u; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, U', Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun hu => ⟨⟨u, hUS hu⟩, hu, rfl⟩⟩
  have heq_e : (G.induce (U : Set (Fin m))).edgeFinset.card = ((G.induce (S : Set (Fin m))).induce (U' : Set ↑S)).edgeFinset.card := by
    rw [← hmap]; exact (GraphLib.card_edgeFinset_induce_map G S U').symm
  rw [heq_e, ← hU'c]
  have hindS : ∀ I : Finset ↑S, (∀ x ∈ I, ∀ y ∈ I, ¬ (G.induce (S : Set (Fin m))).Adj x y) → I.card ≤ hi := by
    intro I hI
    let I' : Finset (Fin m) := I.map ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩ (s := I)]
    exact hind I' (fun x hx y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy; exact hI a ha b hb)
  have hvzS' : ∀ W : Finset ↑S, n ≤ W.card → GraphLib.IsTwoConnectedOn (G.induce (S : Set (Fin m))) W →
      ¬ ((G.induce (S : Set (Fin m))).induce (W : Set ↑S)).IsBipartite →
      ∃ u ∈ W, (W.filter ((G.induce (S : Set (Fin m))).Adj u)).card ≤ k := by
    intro W hWn hW2c hWnb
    let W' : Finset (Fin m) := W.map ⟨Subtype.val, Subtype.val_injective⟩
    have hW'c : W'.card = W.card := Finset.card_map _
    have hW'S : W' ⊆ S := fun v hv => by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
    have hW'2c : GraphLib.IsTwoConnectedOn G W' := by
      rcases GraphLib.isBlock_map_val (G := G) (S := S) (Or.inr hW2c) with ⟨h2, _⟩ | h
      · change W'.card = 2 at h2; omega
      · exact h
    have hW'nb : ¬ (G.induce (W' : Set (Fin m))).IsBipartite := by
      intro hb
      let iso : (G.induce (S : Set (Fin m))).induce (W : Set ↑S) ≃g G.induce (W' : Set (Fin m)) :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨⟨y.1, hW'S y.2⟩, by
            obtain ⟨z, hz, hzeq⟩ := Finset.mem_map.mp y.2
            have : (⟨y.1, hW'S y.2⟩ : ↑S) = z := Subtype.ext hzeq.symm; rwa [this]⟩
          left_inv := fun x => Subtype.ext (Subtype.ext rfl)
          right_inv := fun y => Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      exact hWnb ⟨hb.some.comp iso.toHom⟩
    obtain ⟨u, huW', hdu⟩ := hvzS W' hW'S (by omega) hW'2c hW'nb
    obtain ⟨u0, hu0W, rfl⟩ := Finset.mem_map.mp huW'
    refine ⟨u0, hu0W, ?_⟩
    dsimp only [Function.Embedding.coeFn_mk] at hdu
    have hdeg_eq : (W.filter ((G.induce (S : Set (Fin m))).Adj u0)).card = (W'.filter (G.Adj u0.1)).card :=
      Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => by obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1
                        exact ⟨z, Finset.mem_filter.mpr ⟨hz, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    omega
  exact OddFinDP.block_cut_any_eS (G.induce (S : Set (Fin m))) hn_eq (by omega) hindS hvzS' (anyCF n k hi)
    hany_mono hany2
    (fun m0 hm2 hmn _ => anyCF_small hm2 hmn)
    (fun m0 hmn _ hmh => anyCF_bip hn_eq (by omega) hmn hmh)
    hany_vz hany_cut U'.card (by omega) U' rfl

private lemma lift_dich_to_S {n k ts m t : ℕ} (hn_eq : n = 2 * k + 1) (hk5 : 5 ≤ k) (hts : 3 ≤ ts)
    (ht3 : 3 ≤ t) (htn : t ≤ n - 1)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (S : Finset (Fin m)) (hSV : S.card ≤ 3 * n - 4)
    (hind : ∀ I : Finset (Fin m), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ (3 * n - 1) / 2)
    (hvzS : ∀ W : Finset (Fin m), W ⊆ S → n ≤ W.card → GraphLib.IsTwoConnectedOn G W →
      ¬ (G.induce (W : Set (Fin m))).IsBipartite → ∃ u ∈ W, (W.filter (G.Adj u)).card ≤ (n - 1) / 2)
    (hany_bound : ∀ U : Finset (Fin m), U ⊆ S → U.card ≤ 3 * n - 4 →
      (G.induce (U : Set (Fin m))).edgeFinset.card ≤ anyCF n k ((3 * n - 1) / 2) U.card)
    (hFA_all : ∀ t0, 3 ≤ t0 → t0 ≤ n - 1 →
      1 ≤ FATcf n k ((3 * n - 1) / 2) ts t0 2 ∧
      (∀ m0, 2 ≤ m0 → m0 < 3 * n - 4 → FATcf n k ((3 * n - 1) / 2) ts t0 m0 * m0 ≤ FATcf n k ((3 * n - 1) / 2) ts t0 (m0 + 1) * (m0 - 1)) ∧
      (∀ m0, n ≤ m0 → m0 ≤ 3 * n - 4 → FATcf n k ((3 * n - 1) / 2) ts t0 (m0 - 1) + k ≤ FATcf n k ((3 * n - 1) / 2) ts t0 m0) ∧
      (∀ m0, 2 ≤ m0 → m0 ≤ 3 * n - 4 → FATcf n k ((3 * n - 1) / 2) ts t0 m0 ≤ FATcf n k ((3 * n - 1) / 2) ts (n - 1) m0 ∧
        FATcf n k ((3 * n - 1) / 2) ts t0 m0 ≤ k * (m0 - 1)))
    (hnoW : ∀ H0 : Finset (Fin m), H0 ⊆ S → H0.card ≤ n - 1 → OddFinDP.IsWilliamsonSet G H0 → H0.card ≤ t) :
    ∀ U : Finset (Fin m), U ⊆ S →
      (G.induce (U : Set (Fin m))).edgeFinset.card ≤ FATcf n k ((3 * n - 1) / 2) ts t U.card ∨
      ∃ A B : Finset (Fin m), A ∪ B ⊆ U ∧ OddFinDP.IsAsymDFLYCore G ts A B ∧
        A.card ≤ (3 * n - 1) / 2 ∧ B.card ≤ (3 * n - 1) / 2 ∧
        (G.induce (U : Set (Fin m))).edgeFinset.card ≤ dfCF k ((3 * n - 1) / 2) A.card B.card U.card := by
  set hi := (3 * n - 1) / 2
  set Vlim := 3 * n - 4
  have hhi_eq : hi = 3 * k + 1 := by omega
  have hk_def : (n - 1) / 2 = k := by omega
  obtain ⟨hFA2, hFA_sl, hFA_vz, hFA_bd⟩ := hFA_all t ht3 htn
  have hFA_mono : ∀ a b, a ≤ b → b ≤ Vlim → FATcf n k hi ts t a ≤ FATcf n k hi ts t b :=
    mono_of_slope_mono (FATcf n k hi ts t) Vlim (by simp [FATcf]) (by simp [FATcf]) hFA_sl
  have hFA_cut : ∀ a b, 2 ≤ a → 2 ≤ b → a + b - 1 ≤ Vlim → FATcf n k hi ts t a + FATcf n k hi ts t b ≤ FATcf n k hi ts t (a + b - 1) :=
    superadd_of_slope_mono (FATcf n k hi ts t) Vlim hFA_sl
  intro U hUS
  let G' := G.induce (S : Set (Fin m))
  let U' : Finset ↑S := Finset.univ.filter (fun x : ↑S => x.val ∈ U)
  have hU'c : U'.card = U.card := by
    refine Finset.card_bij (fun x _ => x.val) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, hUS hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
  have hmapU : U'.map ⟨Subtype.val, Subtype.val_injective⟩ = U := by
    ext u; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, U', Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun hu => ⟨⟨u, hUS hu⟩, hu, rfl⟩⟩
  have heU : (G.induce (U : Set (Fin m))).edgeFinset.card = (G'.induce (U' : Set ↑S)).edgeFinset.card := by
    rw [← hmapU]; exact (GraphLib.card_edgeFinset_induce_map G S U').symm
  have hindS : ∀ I : Finset ↑S, (∀ x ∈ I, ∀ y ∈ I, ¬ G'.Adj x y) → I.card ≤ hi := by
    intro I hI
    let I' : Finset (Fin m) := I.map ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩ (s := I)]
    exact hind I' (fun x hx y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy; exact hI a ha b hb)
  have hvzS' : ∀ W : Finset ↑S, n ≤ W.card → GraphLib.IsTwoConnectedOn G' W →
      ¬ (G'.induce (W : Set ↑S)).IsBipartite → ∃ u ∈ W, (W.filter (G'.Adj u)).card ≤ k := by
    intro W hWn hW2c hWnb
    let W' : Finset (Fin m) := W.map ⟨Subtype.val, Subtype.val_injective⟩
    have hW'c : W'.card = W.card := Finset.card_map _
    have hW'S : W' ⊆ S := fun v hv => by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
    have hW'2c : GraphLib.IsTwoConnectedOn G W' := by
      rcases GraphLib.isBlock_map_val (G := G) (S := S) (Or.inr hW2c) with ⟨h2, _⟩ | h
      · change W'.card = 2 at h2; omega
      · exact h
    have hW'nb : ¬ (G.induce (W' : Set (Fin m))).IsBipartite := by
      intro hb
      let iso : G'.induce (W : Set ↑S) ≃g G.induce (W' : Set (Fin m)) :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨⟨y.1, hW'S y.2⟩, by
            obtain ⟨z, hz, hzeq⟩ := Finset.mem_map.mp y.2
            have : (⟨y.1, hW'S y.2⟩ : ↑S) = z := Subtype.ext hzeq.symm; rwa [this]⟩
          left_inv := fun x => Subtype.ext (Subtype.ext rfl)
          right_inv := fun y => Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      exact hWnb ⟨hb.some.comp iso.toHom⟩
    obtain ⟨u, huW', hdu⟩ := hvzS W' hW'S (by omega) hW'2c hW'nb
    obtain ⟨u0, hu0W, rfl⟩ := Finset.mem_map.mp huW'
    refine ⟨u0, hu0W, ?_⟩
    dsimp only [Function.Embedding.coeFn_mk] at hdu
    have hdeg_eq : (W.filter (G'.Adj u0)).card = (W'.filter (G.Adj u0.1)).card :=
      Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => by obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1
                        exact ⟨z, Finset.mem_filter.mpr ⟨hz, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    omega
  have hanyS' : ∀ W : Finset ↑S, W.card ≤ Vlim → (G'.induce (W : Set ↑S)).edgeFinset.card ≤ anyCF n k hi W.card := by
    intro W hWV
    let W' : Finset (Fin m) := W.map ⟨Subtype.val, Subtype.val_injective⟩
    have hW'c : W'.card = W.card := Finset.card_map _
    have hW'S : W' ⊆ S := fun v hv => by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
    have heW' : (G'.induce (W : Set ↑S)).edgeFinset.card = (G.induce (W' : Set (Fin m))).edgeFinset.card :=
      GraphLib.card_edgeFinset_induce_map G S W
    rw [heW', ← hW'c]; exact hany_bound W' hW'S (by omega)
  have hnoW' : ∀ H0 : Finset ↑S, H0 ⊆ Finset.univ → H0.card ≤ n - 1 → OddFinDP.IsWilliamsonSet G' H0 → H0.card ≤ t := by
    intro H0 _ hH0n hH0w
    let H0' : Finset (Fin m) := H0.map ⟨Subtype.val, Subtype.val_injective⟩
    have hH0'c : H0'.card = H0.card := Finset.card_map _
    have hH0'S : H0' ⊆ S := fun v hv => by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
    have hH04 : 4 ≤ H0.card := hH0w.1
    have hH0'w : OddFinDP.IsWilliamsonSet G H0' := ⟨by omega, fun u hu => by
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_map.mp hu
      dsimp only [Function.Embedding.coeFn_mk]
      have hdeg_eq : (H0.filter (G'.Adj u0)).card = (H0'.filter (G.Adj u0.1)).card :=
        Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => by obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1
                          exact ⟨z, Finset.mem_filter.mpr ⟨hz, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
      have := hH0w.2 u0 hu0; omega⟩
    have := hnoW H0' hH0'S (by omega) hH0'w; omega
  have hres := OddFinDP.block_cut_dfly_dichotomy G' hn_eq (by omega) (by omega) ht3 hindS hvzS'
    (peelCF ts) (fun a b _ _ h => peelCF_base ts a b h) (fun a b ha hb _ _ => peelCF_step ts a b (by omega) ha hb)
    (nbCF t) (fun m0 hm0 => nbCF_base t m0 hm0) (fun m0 hm0 => nbCF_step t m0 ht3 hm0)
    (FATcf n k hi ts t) (FATcf n k hi ts (n - 1)) (anyCF n k hi) hanyS'
    (fun m0 hmV => by
      by_cases hm1 : m0 ≤ 1
      · simp [FATcf, hm1]
      · exact (hFA_bd m0 (by omega) hmV).1)
    hFA_mono hFA2
    (fun m0 a b hm2 _ hsum ha hb => by
      unfold FATcf; rw [if_neg (by omega)]
      split_ifs <;> exact le_trans (peelCF_le_bestTsCF (by omega) hm2 hsum ha hb) (le_max_left _ _))
    (fun m0 hm2 hmn _ => by
      unfold FATcf; rw [if_neg (by omega), if_pos hmn]; exact le_max_right _ _)
    hFA_vz hFA_cut
    (fun _s0 m0 => k * (m0 - 1))
    (fun _ a b _ _ hab _ => Nat.mul_le_mul_left k (by omega))
    (fun _ _ _ => by omega)
    (fun s0 m0 _ _ hm2 hms0 hmR => restCF_le_any hn_eq (by omega) hm2 hms0 hmR)
    (fun _ m0 _ _ hs0m hmR => by
      obtain ⟨_, _, _, hfull⟩ := hFA_all (n - 1) (by omega) (le_refl _)
      exact (hfull m0 (by omega) (by omega)).2)
    (fun _ a b _ _ ha hb _ => by
      have : (a - 1) + (b - 1) = a + b - 1 - 1 := by omega
      exact le_of_eq (by rw [← Nat.mul_add, this]))
    (dfCF k hi)
    (fun a b s0 m0 _ hab hb h1 h2 hmV => by
      have : m0 - s0 + 1 - 1 = m0 - s0 := by omega
      rw [this]; exact maxBipPeel_add_k_le_dfCF (by omega) hhi_eq hab hb h1 h2 (by omega))
    (fun a b s0 m0 _ hab hb _ h1 h2 hmV => by
      have : m0 - s0 + 1 - 1 = m0 - s0 := by omega
      rw [this]; exact dfCF_vz_step (by omega) hhi_eq hab hb h1 h2 (by omega))
    Finset.univ hnoW' U'.card (by have := Finset.card_le_card hUS; omega) U' (Finset.subset_univ _) rfl
  rcases hres with hle | ⟨A', B', hAB'sub, hcore', hA'hi, hB'hi, hdf'⟩
  · left; rwa [heU, ← hU'c]
  · right
    let A : Finset (Fin m) := A'.map ⟨Subtype.val, Subtype.val_injective⟩
    let B : Finset (Fin m) := B'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hAc : A.card = A'.card := Finset.card_map _
    have hBc : B.card = B'.card := Finset.card_map _
    have htsA' : ts ≤ A'.card := hcore'.2.1
    have hAB' : A'.card ≤ B'.card := hcore'.2.2.1
    refine ⟨A, B, ?_, ?_, by omega, by omega, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA
        exact (Finset.mem_filter.mp (hAB'sub (Finset.mem_union_left B' ha))).2
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hxB
        exact (Finset.mem_filter.mp (hAB'sub (Finset.mem_union_right A' hb))).2
    · refine ⟨Finset.disjoint_left.mpr (fun x hxA hxB => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA; obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp hxB
        exact Finset.disjoint_left.mp hcore'.1 ha ((Subtype.ext heq.symm) ▸ hb)),
        by omega, by omega,
        fun x hx y hy => by obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy; exact hcore'.2.2.2.1 a ha b hb,
        fun x hx y hy => by obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy; exact hcore'.2.2.2.2.1 a ha b hb,
        fun x hx => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
          dsimp only [Function.Embedding.coeFn_mk]
          have hdeg := hcore'.2.2.2.2.2.1 a ha
          have heq : (B'.filter (G'.Adj a)).card = (B.filter (G.Adj a.1)).card :=
            Finset.card_bij (fun y _ => y.1)
              (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨y, (Finset.mem_filter.mp hy).1, rfl⟩, (Finset.mem_filter.mp hy).2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun z hz => by obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hz).1
                              exact ⟨y, Finset.mem_filter.mpr ⟨hy, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
          omega,
        fun y hy => by
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
          dsimp only [Function.Embedding.coeFn_mk]
          have hdeg := hcore'.2.2.2.2.2.2 b hb
          have heq : (A'.filter (G'.Adj b)).card = (A.filter (G.Adj b.1)).card :=
            Finset.card_bij (fun x _ => x.1)
              (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun z hz => by obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hz).1
                              exact ⟨x, Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
          omega⟩
    · rwa [heU, hAc, hBc, ← hU'c]

/-! ### Section 5: Master Per-Order Closure Theorem (`close_order_of_certs`) -/

private lemma mul_split_ub {W h ap a1 a0 : ℕ} (hap : ap ≤ a1) (ha10 : a1 ≤ a0) (hh : h ≤ W) :
    (h = 0 → W * ap ≤ W * a1) ∧
    (0 < h → (W - h) * ap + h * a1 ≤ W * a1 ∧
             (W - h) * ap + (h - 1) * a1 + a0 ≤ W * a1 + (a0 - a1) ∧
             (W - h) * ap + (h - 1) * a1 + a0 ≤ (W - 1) * a1 + a0) := by
  refine ⟨fun _ => Nat.mul_le_mul_left W hap, fun hpos => ?_⟩
  have h1 : (W - h) * ap ≤ (W - h) * a1 := Nat.mul_le_mul_left _ hap
  have h2 : (W - h) * a1 + h * a1 = W * a1 := by rw [← Nat.add_mul]; congr 1; omega
  have h3 : (W - h) * a1 + (h - 1) * a1 = (W - 1) * a1 := by rw [← Nat.add_mul]; congr 1; omega
  have h4 : (W - 1) * a1 + a1 = W * a1 := by
    have : (W - 1) + 1 = W := by omega
    calc (W - 1) * a1 + a1 = ((W - 1) + 1) * a1 := by ring
      _ = W * a1 := by rw [this]
  omega

private lemma dfly_fast_case1 {n k hi L1 a b V h ap a1 a0 dcr0 dcr1 eO eS cr : ℕ}
    (hap : ap ≤ a1) (ha10 : a1 ≤ a0) (habV : a + b ≤ V) (hh : h ≤ V - a - b)
    (hVlo : 2 * n + 1 - L1 ≤ V) (hVhi : V ≤ 4 * n - 3 - L1)
    (heO : eO ≤ eOClean n L1)
    (htot : eS + cr ≤ dfCF k hi a b V + (if h = 0 then dcr0 + (V - a - b) * ap
      else max (dcr0 + (V - a - b - h) * ap + h * a1) (dcr1 + (V - a - b - h) * ap + (h - 1) * a1 + a0)))
    (hf1q : 3 * (max (2 * n + 1 - L1) (a + b) * max (2 * n + 1 - L1) (a + b) + 4 * a * b +
        4 * (max (2 * n + 1 - L1) (a + b) - a - b)) +
      24 * (eOClean n L1 + max dcr0 (dcr1 + (a0 - a1)) + (max (2 * n + 1 - L1) (a + b) - a - b) * a1) <
      4 * (16 * k * k + 2 * k + 6 * k * (L1 + max (2 * n + 1 - L1) (a + b))))
    (hf2q : 3 * ((4 * n - 3 - L1) * (4 * n - 3 - L1) + 4 * a * b + 4 * (4 * n - 3 - L1 - a - b)) +
      24 * (eOClean n L1 + max dcr0 (dcr1 + (a0 - a1)) + (4 * n - 3 - L1 - a - b) * a1) <
      4 * (16 * k * k + 2 * k + 6 * k * (L1 + (4 * n - 3 - L1))))
    (hflin1 : 6 * (eOClean n L1 + a * b + k * (4 * n - 3 - L1 - a - b) + max dcr0 (dcr1 + (a0 - a1)) +
        (4 * n - 3 - L1 - a - b) * a1) <
      16 * k * k + 2 * k + 6 * k * (L1 + (4 * n - 3 - L1))) :
    6 * (eO + eS + cr) < 16 * k * k + 2 * k + 6 * k * (L1 + V) := by
  set C1 := max dcr0 (dcr1 + (a0 - a1))
  have hmu := mul_split_ub hap ha10 hh
  have hcr_ub : (if h = 0 then dcr0 + (V - a - b) * ap
      else max (dcr0 + (V - a - b - h) * ap + h * a1) (dcr1 + (V - a - b - h) * ap + (h - 1) * a1 + a0)) ≤
      C1 + (V - a - b) * a1 := by
    split_ifs with hh0
    · have := hmu.1 hh0; have : dcr0 ≤ C1 := le_max_left _ _; omega
    · have hm := hmu.2 (by omega)
      have : dcr0 ≤ C1 := le_max_left _ _
      have : dcr1 + (a0 - a1) ≤ C1 := le_max_right _ _
      exact max_le (by omega) (by omega)
  unfold dfCF at htot
  rcases max_choice (OddFinDP.maxBipPeel V a b hi) (a * b + k * (V - a - b)) with hM | hL
  · rw [hM] at htot
    have hq := fast_dfly_quad_sound (V1 := max (2 * n + 1 - L1) (a + b)) (Vhi := 4 * n - 3 - L1) (V := V)
      (le_max_right _ _) (max_le hVlo habV) hVhi hf1q hf2q
    have hmb := maxBipPeel_mul4_le (hi := hi) habV
    omega
  · rw [hL] at htot
    have hlin_V : 6 * (eOClean n L1 + a * b + k * (V - a - b) + C1 + (V - a - b) * a1) +
        6 * k * (4 * n - 3 - L1 - V) ≤
        6 * (eOClean n L1 + a * b + k * (4 * n - 3 - L1 - a - b) + C1 + (4 * n - 3 - L1 - a - b) * a1) := by
      have h1 : (V - a - b) + (4 * n - 3 - L1 - V) = 4 * n - 3 - L1 - a - b := by omega
      have h2 : (V - a - b) * a1 ≤ (4 * n - 3 - L1 - a - b) * a1 := Nat.mul_le_mul_right a1 (by omega)
      have hm1 : 6 * (k * (V - a - b)) + 6 * k * (4 * n - 3 - L1 - V) = 6 * (k * (4 * n - 3 - L1 - a - b)) := by
        calc 6 * (k * (V - a - b)) + 6 * k * (4 * n - 3 - L1 - V)
            = 6 * (k * ((V - a - b) + (4 * n - 3 - L1 - V))) := by ring
          _ = 6 * (k * (4 * n - 3 - L1 - a - b)) := by rw [h1]
      omega
    have hrhs_eq : (16 * k * k + 2 * k + 6 * k * (L1 + V)) + 6 * k * (4 * n - 3 - L1 - V) =
        16 * k * k + 2 * k + 6 * k * (L1 + (4 * n - 3 - L1)) := by
      have h1 : (L1 + V) + (4 * n - 3 - L1 - V) = L1 + (4 * n - 3 - L1) := by omega
      rw [add_assoc, ← Nat.mul_add, h1]
    omega

private lemma dfly_fast_case3 {n k L1 a b V h ap a1 a0 dcrAp eO eS cr : ℕ}
    (hap : ap ≤ a1) (ha10 : a1 ≤ a0) (habV : a + b ≤ V) (hhpos : 0 < h) (hh : h ≤ V - a - b)
    (hVhi : V ≤ 4 * n - 3 - L1) (heO : eO ≤ eOClean n L1) (heS : eS ≤ k * (V - 1))
    (hcr : cr ≤ dcrAp + ((V - a - b - h) * ap + (h - 1) * a1 + a0))
    (hflin3 : 6 * (eOClean n L1 + k * (4 * n - 3 - L1 - 1) + dcrAp + (4 * n - 3 - L1 - a - b) * a1 + (a0 - a1)) <
      16 * k * k + 2 * k + 6 * k * (L1 + (4 * n - 3 - L1))) :
    6 * (eO + eS + cr) < 16 * k * k + 2 * k + 6 * k * (L1 + V) := by
  have hWub := (mul_split_ub hap ha10 hh).2 hhpos |>.2.1
  have hmono3 : 6 * (eOClean n L1 + k * (V - 1) + dcrAp + (V - a - b) * a1 + (a0 - a1)) +
      6 * k * (4 * n - 3 - L1 - V) ≤
      6 * (eOClean n L1 + k * (4 * n - 3 - L1 - 1) + dcrAp + (4 * n - 3 - L1 - a - b) * a1 + (a0 - a1)) := by
    have h1 : (V - 1) + (4 * n - 3 - L1 - V) = 4 * n - 3 - L1 - 1 := by omega
    have h2 : (V - a - b) * a1 ≤ (4 * n - 3 - L1 - a - b) * a1 := Nat.mul_le_mul_right a1 (by omega)
    have hm1 : 6 * (k * (V - 1)) + 6 * k * (4 * n - 3 - L1 - V) = 6 * (k * (4 * n - 3 - L1 - 1)) := by
      calc 6 * (k * (V - 1)) + 6 * k * (4 * n - 3 - L1 - V)
          = 6 * (k * ((V - 1) + (4 * n - 3 - L1 - V))) := by ring
        _ = 6 * (k * (4 * n - 3 - L1 - 1)) := by rw [h1]
    omega
  have hrhs_eq : (16 * k * k + 2 * k + 6 * k * (L1 + V)) + 6 * k * (4 * n - 3 - L1 - V) =
      16 * k * k + 2 * k + 6 * k * (L1 + (4 * n - 3 - L1)) := by
    have h1 : (L1 + V) + (4 * n - 3 - L1 - V) = L1 + (4 * n - 3 - L1) := by omega
    rw [add_assoc, ← Nat.mul_add, h1]
  omega

private lemma dfly_dp2_dichotomy {n k m L1 ap a0 : ℕ} [NeZero L1]
    (hn_eq : n = 2 * k + 1) (hk5 : 5 ≤ k) (hL1_dp2 : L1 = n + 2)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph n ⊑ G))
    (f1 : Fin L1 ↪ Fin m) (hf1 : ∀ j, G.Adj (f1 j) (f1 (j + 1)))
    (A B H : Finset (Fin m))
    (hdisj : Disjoint A B) (hABO : ∀ u ∈ A ∪ B, u ∉ Set.range f1)
    (ha_k1 : k + 1 ≤ A.card) (hab : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card)
    (hap4 : 4 ≤ ap)
    (hH_notAB : ∀ u ∈ H, u ∉ A ∪ B) (hH_notO : ∀ u ∈ H, u ∉ Set.range f1)
    (hH_gt : ∀ u ∈ H, ap < (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)
    (ha0_AB : ∀ u ∈ A ∪ B, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ a0)
    (hdfly_or : ∀ (m' k' d' : ℕ), 5 ≤ k' → 2 ≤ d' → Even d' →
      ∀ (G' : SimpleGraph (Fin m')) [DecidableRel G'.Adj],
        ¬ (cycleGraph (2 * k' + 1) ⊑ G') →
        ∀ (f : Fin (2 * k' + 1 + d') → Fin m'), Function.Injective f →
          (∀ i, G'.Adj (f i) (f (i + 1))) →
          ∀ (A B : Finset (Fin m')), Disjoint A B →
            (∀ u ∈ A ∪ B, ∀ i, u ≠ f i) →
            3 ≤ A.card → A.card ≤ B.card →
            (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G'.Adj a)).card) →
            (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G'.Adj b)).card) →
            let L := 2 * k' + 1 + d'
            let dO : Fin m' → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G'.Adj u (f x))).card
            let eA := ∑ u ∈ A, dO u
            let eB := ∑ v ∈ B, dO v
            let eAB := ∑ u ∈ A, (B.filter (G'.Adj u)).card
            let eO := (G'.induce ((Finset.univ.image f : Finset (Fin m')) : Set (Fin m'))).edgeFinset.card
            (k' + 1 ≤ A.card → 2 * (eA + eB) ≤ 2 * B.card * (d' + 4) + L) ∧
            (∀ cap0 : ℕ, (∀ u ∈ A ∪ B, dO u ≤ cap0) →
              let p := d' / 2 + 2
              let qA := min (d' / 2 + A.card) ((L - 1) / 2)
              let qB := min (d' / 2 + A.card + (if A.card < B.card then 1 else 0)) ((L - 1) / 2)
              let wA := rClusterEff L p qA
              let wB := rClusterEff L p qB
              let ncap := L - 2 * min (A.card - 1) (k' - 2)
              let wA2 := min wA ncap
              let wB2 := min wB ncap
              (eB = 0 → eA + eB ≤ min (wA * A.card + (L - wA)) (A.card * cap0)) ∧
              (eA = 0 → eA + eB ≤ min (wB * B.card + (L - wB)) (B.card * cap0)) ∧
              (0 < eA → 0 < eB → eA + eB ≤
                min (wA2 * A.card + (ncap - wA2)) (A.card * cap0) +
                min (wB2 * B.card + (ncap - wB2)) (B.card * cap0))) ∧
            (d' = 2 → k' + 1 ≤ A.card → 0 < eA → 0 < eB →
              (∀ w : Fin m', w ∉ A ∪ B → (∀ i, w ≠ f i) → (∃ u ∈ A ∪ B, G'.Adj w u) → dO w ≤ 4) ∧
              eA ≤ 2 * A.card ∧ eB ≤ 2 * B.card ∧
              (∀ hi : ℕ,
                (∀ I : Finset (Fin m'), (∀ x ∈ I, ∀ y ∈ I, ¬ G'.Adj x y) → I.card ≤ hi) →
                (∀ x ∈ A, ∀ y ∈ A, ¬ G'.Adj x y) →
                (∀ x ∈ B, ∀ y ∈ B, ¬ G'.Adj x y) →
                (B.card = hi → False) ∧
                (B.card + 1 = hi → eO < (2 * k' - 1) * (2 * k' - 2) / 2 → eB ≤ B.card + 4) ∧
                (B.card + 2 = hi → A.card = B.card →
                  ((k' = 5 ∧ eO ≤ 26) ∨ (k' = 6 ∧ eO ≤ 39) ∨ (k' = 7 ∧ eO ≤ 52)) →
                  eAB + eA + eB ≤ A.card * B.card + 2 * A.card + B.card + 4))) ∧
            (k' = 8 → d' = 2 → A.card = 4 → B.card = 4 → eA + eB ≤ 40)) :
    (∀ u ∈ H, ∀ c ∈ A ∪ B, ¬ G.Adj u c) ∨
    (∑ u ∈ A, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card +
     ∑ v ∈ B, (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ 2 * B.card + L1 - 2) := by
  let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
  have hdp2 : L1 = 2 * k + 1 + 2 := by omega
  let f2 : Fin (2 * k + 1 + 2) → Fin m := fun i => f1 (Fin.cast hdp2.symm i)
  have hf2inj : Function.Injective f2 := fun x y hxy => Fin.cast_injective hdp2.symm (f1.injective hxy)
  have hf2cyc : ∀ i : Fin (2 * k + 1 + 2), G.Adj (f2 i) (f2 (i + 1)) := fun i => by
    have hc : Fin.cast hdp2.symm (i + 1) = Fin.cast hdp2.symm i + 1 := by apply Fin.ext; simp [Fin.val_add, hdp2]
    dsimp only [f2]; rw [hc]; exact hf1 _
  have hdO2 : ∀ u, (Finset.univ.filter (fun x : Fin (2 * k + 1 + 2) => G.Adj u (f2 x))).card = dO u := fun u =>
    Finset.card_bij (fun x _ => Fin.cast hdp2.symm x)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ hxy => Fin.cast_injective hdp2.symm hxy)
      (fun y hy => ⟨Fin.cast hdp2 y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f2]; simpa using (Finset.mem_filter.mp hy).2⟩, by simp⟩)
  have hor2 := hdfly_or m k 2 hk5 (le_refl 2) ⟨1, rfl⟩ G (hn_eq ▸ hno) f2 hf2inj hf2cyc A B hdisj
    (fun u hu i heq => hABO u hu ⟨Fin.cast hdp2.symm i, heq.symm⟩) (by omega) hab hdegA hdegB
  by_cases hboth : 0 < ∑ u ∈ A, dO u ∧ 0 < ∑ v ∈ B, dO v
  · left
    have hApos' : 0 < ∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + 2) => G.Adj u (f2 x))).card := by
      rw [Finset.sum_congr rfl (fun u _ => hdO2 u)]; exact hboth.1
    have hBpos' : 0 < ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + 2) => G.Adj v (f2 x))).card := by
      rw [Finset.sum_congr rfl (fun v _ => hdO2 v)]; exact hboth.2
    have hext4 := (hor2.2.2.1 rfl ha_k1 hApos' hBpos').1
    intro u hu c hc hadj
    have hu_notO : ∀ i : Fin (2 * k + 1 + 2), u ≠ f2 i := fun i heq =>
      hH_notO u hu ⟨Fin.cast hdp2.symm i, heq.symm⟩
    have hd4 := hext4 u (hH_notAB u hu) hu_notO ⟨c, hc, hadj⟩
    dsimp only at hd4
    rw [hdO2 u] at hd4
    have hgt := hH_gt u hu; dsimp only [dO] at hd4; omega
  · right
    have hrcl2 := hor2.2.1 a0 (fun u hu => by dsimp only; rw [hdO2 u]; exact ha0_AB u hu)
    dsimp only at hrcl2
    rw [Finset.sum_congr rfl (fun u _ => hdO2 u), Finset.sum_congr rfl (fun v _ => hdO2 v)] at hrcl2
    have hrc2 : rClusterEff (2 * k + 1 + 2) (2 / 2 + 2) (k + 1) = 2 := by
      unfold rClusterEff
      have h1 : ¬ (k + 1 < 2 / 2 + 2) := by omega
      have h2' : (2 * k + 1 + 2) / 2 ≤ k + 1 ∧ 3 * (2 / 2 + 2 - 1) < 2 * k + 1 + 2 := by omega
      simp only [h1, h2', and_self, ↓reduceIte]; omega
    have hqA : min (2 / 2 + A.card) ((2 * k + 1 + 2 - 1) / 2) = k + 1 := by omega
    have hqB : min (2 / 2 + A.card + if A.card < B.card then 1 else 0) ((2 * k + 1 + 2 - 1) / 2) = k + 1 := by split_ifs <;> omega
    change ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ 2 * B.card + L1 - 2
    by_cases hA0 : ∑ u ∈ A, dO u = 0
    · have h := le_trans (hrcl2.2.1 hA0) (min_le_left _ _); rw [hqB, hrc2] at h
      change ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ _ at h; omega
    · have hB0 : ∑ v ∈ B, dO v = 0 := by omega
      have h := le_trans (hrcl2.1 hB0) (min_le_left _ _); rw [hqA, hrc2] at h
      change ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ _ at h; omega

private lemma dfly_special_hany_ge {n k hi a b V : ℕ}
    (hn_eq : n = 2 * k + 1) (hk5 : 5 ≤ k) (hhi : hi = 3 * k + 1)
    (hb2 : b + 2 = hi) (hab : a = b) (hV : V = a + b) :
    dfCF k hi a b V ≤ anyCF n k hi V + V := by
  have h1 : a * b + k * (V - a - b) = a * b := by
    rw [show V - a - b = 0 by omega, Nat.mul_zero, add_zero]
  have h2 : OddFinDP.maxBipPeel V a b hi ≤ a * b := by
    unfold OddFinDP.maxBipPeel; dsimp only; split_ifs; · omega
    · set a0' := min (min hi (V - b)) (max (max a (V - hi)) (V / 2))
      have : a0' = a := by omega
      rw [this]; exact le_trans (min_le_left _ _) (by rw [show V - a = b by omega])
  have h3 : dfCF k hi a b V = a * b := by unfold dfCF; omega
  have hminV : min (V / 2) hi = a := by omega
  have h4' := anyCF_bip hn_eq (by omega) (by omega : n ≤ V) (by omega : V - min (V / 2) hi ≤ hi)
  rw [hminV, show V - a = b by omega] at h4'
  omega

private lemma dfCF_mono_sub {k hi a b V h : ℕ}
    (hk : 1 ≤ k) (hhi : hi = 3 * k + 1) (hab : a ≤ b) (hb : b ≤ hi)
    (hhpos : 0 < h) (hh : h ≤ V - a - b) (hV : V ≤ 6 * k) :
    dfCF k hi a b (V - h) + (V - h) + h / 2 ≤ dfCF k hi a b (V - 1) + (V - 1) := by
  have h1 : dfCF k hi a b (V - h) ≤ dfCF k hi a b (V - 1) := by
    have hsub1 : V - h ≤ V - 1 := by omega
    unfold dfCF
    rcases max_choice (OddFinDP.maxBipPeel (V - h) a b hi) (a * b + k * (V - h - a - b)) with hL | hR
    · rw [hL]
      have := maxBipPeel_add_k_le_dfCF (k := k) (hi := hi) (a := a) (b := b) (s0 := V - h) (m := V - 1)
        hk hhi hab hb (by omega) hsub1 (by omega)
      unfold dfCF at this; omega
    · rw [hR]; exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left k (by omega)) _) (le_max_right _ _)
  omega

private lemma close_dfly_case3_slow {n k hi ts m world L1 t : ℕ} [NeZero L1]
    (hn : 11 ≤ n) (hn_eq : n = 2 * k + 1) (hk5 : 5 ≤ k) (hhi_eq : hi = 3 * k + 1) (hhi_def : hi = (3 * n - 1) / 2)
    (ht3 : 3 ≤ t) (htn : t ≤ n - 1)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hind : ∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2)
    (hno : ¬ (cycleGraph n ⊑ G))
    (f1 : Fin L1 ↪ Fin m) (hL1_ge : n + 2 ≤ L1) (hL1_odd : Odd L1)
    (hf1 : ∀ j, G.Adj (f1 j) (f1 (j + 1)))
    (hmin1 : ∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G))
    (heO_or : (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ eOClean n L1)
    (hdfly_or : ∀ (m' k' d' : ℕ), 5 ≤ k' → 2 ≤ d' → Even d' →
      ∀ (G' : SimpleGraph (Fin m')) [DecidableRel G'.Adj],
        ¬ (cycleGraph (2 * k' + 1) ⊑ G') →
        ∀ (f : Fin (2 * k' + 1 + d') → Fin m'), Function.Injective f →
          (∀ i, G'.Adj (f i) (f (i + 1))) →
          ∀ (A B : Finset (Fin m')), Disjoint A B →
            (∀ u ∈ A ∪ B, ∀ i, u ≠ f i) →
            3 ≤ A.card → A.card ≤ B.card →
            (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G'.Adj a)).card) →
            (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G'.Adj b)).card) →
            let L := 2 * k' + 1 + d'
            let dO : Fin m' → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G'.Adj u (f x))).card
            let eA := ∑ u ∈ A, dO u
            let eB := ∑ v ∈ B, dO v
            let eAB := ∑ u ∈ A, (B.filter (G'.Adj u)).card
            let eO := (G'.induce ((Finset.univ.image f : Finset (Fin m')) : Set (Fin m'))).edgeFinset.card
            (k' + 1 ≤ A.card → 2 * (eA + eB) ≤ 2 * B.card * (d' + 4) + L) ∧
            (∀ cap0 : ℕ, (∀ u ∈ A ∪ B, dO u ≤ cap0) →
              let p := d' / 2 + 2
              let qA := min (d' / 2 + A.card) ((L - 1) / 2)
              let qB := min (d' / 2 + A.card + (if A.card < B.card then 1 else 0)) ((L - 1) / 2)
              let wA := rClusterEff L p qA
              let wB := rClusterEff L p qB
              let ncap := L - 2 * min (A.card - 1) (k' - 2)
              let wA2 := min wA ncap
              let wB2 := min wB ncap
              (eB = 0 → eA + eB ≤ min (wA * A.card + (L - wA)) (A.card * cap0)) ∧
              (eA = 0 → eA + eB ≤ min (wB * B.card + (L - wB)) (B.card * cap0)) ∧
              (0 < eA → 0 < eB → eA + eB ≤
                min (wA2 * A.card + (ncap - wA2)) (A.card * cap0) +
                min (wB2 * B.card + (ncap - wB2)) (B.card * cap0))) ∧
            (d' = 2 → k' + 1 ≤ A.card → 0 < eA → 0 < eB →
              (∀ w : Fin m', w ∉ A ∪ B → (∀ i, w ≠ f i) → (∃ u ∈ A ∪ B, G'.Adj w u) → dO w ≤ 4) ∧
              eA ≤ 2 * A.card ∧ eB ≤ 2 * B.card ∧
              (∀ hi : ℕ,
                (∀ I : Finset (Fin m'), (∀ x ∈ I, ∀ y ∈ I, ¬ G'.Adj x y) → I.card ≤ hi) →
                (∀ x ∈ A, ∀ y ∈ A, ¬ G'.Adj x y) →
                (∀ x ∈ B, ∀ y ∈ B, ¬ G'.Adj x y) →
                (B.card = hi → False) ∧
                (B.card + 1 = hi → eO < (2 * k' - 1) * (2 * k' - 2) / 2 → eB ≤ B.card + 4) ∧
                (B.card + 2 = hi → A.card = B.card →
                  ((k' = 5 ∧ eO ≤ 26) ∨ (k' = 6 ∧ eO ≤ 39) ∨ (k' = 7 ∧ eO ≤ 52)) →
                  eAB + eA + eB ≤ A.card * B.card + 2 * A.card + B.card + 4))) ∧
            (k' = 8 → d' = 2 → A.card = 4 → B.card = 4 → eA + eB ≤ 40))
    (S A B : Finset (Fin m)) (hABS : A ∪ B ⊆ S) (hcore : OddFinDP.IsAsymDFLYCore G 3 A B)
    (hBhi : B.card ≤ hi) (hV_hi : S.card ≤ 4 * n - 3 - L1)
    (hS_mem : ∀ u : Fin m, u ∈ S ↔ u ∉ Set.range f1)
    (ha0_w : ∀ u ∈ S, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ alphaCap n L1 world)
    (hc1_w : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ alphaC1 n L1 world)
    (hp2_w : ∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
      u ≠ v → G.Adj u w → G.Adj w v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ alphaP2 n L1 world)
    (htV : t ≤ min S.card (n - 1))
    (hFA_km1 : FATcf n k hi ts t S.card ≤ k * (S.card - 1))
    (hallAB_ap : ∀ u ∈ A ∪ B, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ alphaP2 n L1 world)
    (hHall_pos : 0 < (S.filter (fun u => alphaP2 n L1 world < (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)).card)
    (heS_FA : (G.induce (S : Set (Fin m))).edgeFinset.card ≤ FATcf n k hi ts t S.card)
    (heSub_df : let Hall := S.filter (fun u => alphaP2 n L1 world < (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)
      (G.induce ((S \ Hall : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ dfCF k hi A.card B.card (S.card - Hall.card))
    (hFA_lt_df : let Hall := S.filter (fun u => alphaP2 n L1 world < (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)
      FATcf n k hi ts t (S.card - Hall.card) < dfCF k hi A.card B.card (S.card - Hall.card))
    (hc3_ok :
      let V := S.card; let a := A.card; let b := B.card
      let W := S \ (A ∪ B); let h := (W.filter (fun u => alphaP2 n L1 world < (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)).card
      let eO := eOClean n L1; let ap := alphaP2 n L1 world; let a0 := alphaCap n L1 world; let a1 := alphaC1 n L1 world
      let dcrAp := min ((a + b) * ap) (dflyCrAllCap n L1 a b ap ap world)
      let rhs := 16 * k * k + 2 * k + 6 * k * (L1 + V); let Wrem := V - a - b
      ((Wrem = 0 ∨
        6 * (eO + min (k * (V - 1)) (dfCF k hi a b (V - 1) + (V - 1)) +
          (if Wrem = 0 then 0 else dcrAp + (Wrem - 1) * a1 + a0)) < rhs) ∨
       h = 0 ∨
       6 * (eO + min (k * (V - 1)) (dfCF k hi a b (V - h) + (V - h) + h / 2) +
         (dcrAp + (Wrem - h) * ap + (h - 1) * a1 + a0)) < rhs ∨
       dfCF k hi a b (V - h) ≤ FATcf n k hi ts 3 (V - h) ∨
       let dfSub := dfCF k hi a b (V - h)
       let maxFA := maxFACase3 n k hi ts V (V - h) dfSub
       let eS3 := min maxFA (dfSub + (V - h) + h / 2)
       let cr3 := dcrAp + (Wrem - h) * ap + (h - 1) * a1 + a0
       6 * (eO + eS3 + cr3) < rhs ∨
       ((L1 = n + 2 ∧ k + 1 ≤ a ∧ 4 ≤ ap) ∧
        6 * (eO + eS3 + (2 * b + L1 - 2 + (Wrem - h) * ap + (h - 1) * a1 + a0)) < rhs ∧
        6 * (eO + min maxFA (dfSub + (Wrem - h) + h / 2) + cr3) < rhs))) :
    6 * ((G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card +
         (G.induce (S : Set (Fin m))).edgeFinset.card +
         ∑ u ∈ S, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card) <
      16 * k * k + 2 * k + 6 * k * (L1 + S.card) := by
  set V := S.card; set a := A.card; set b := B.card
  set a0 := alphaCap n L1 world; set a1 := alphaC1 n L1 world; set ap := alphaP2 n L1 world
  set dcrAp := min ((a + b) * ap) (dflyCrAllCap n L1 a b ap ap world)
  set rhs := 16 * k * k + 2 * k + 6 * k * (L1 + V)
  let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
  change ∀ u ∈ S, dO u ≤ a0 at ha0_w
  change ∀ u ∈ S, ∀ v ∈ S, u ≠ v → min (dO u) (dO v) ≤ a1 at hc1_w
  change ∀ u ∈ A ∪ B, dO u ≤ ap at hallAB_ap
  change 0 < (S.filter (fun u => ap < dO u)).card at hHall_pos
  change 6 * ((G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card +
       (G.induce (S : Set (Fin m))).edgeFinset.card + ∑ u ∈ S, dO u) < rhs
  have ha1_le_a0 : a1 ≤ a0 := by unfold a1 a0 alphaC1; dsimp only; split_ifs <;> omega
  have hap_le_a1 : ap ≤ a1 := by unfold ap a1 alphaP2; exact min_le_left _ _
  have hab_le_V : a + b ≤ V := by
    have := Finset.card_le_card hABS; rwa [Finset.card_union_of_disjoint hcore.1] at this
  have hab : a ≤ b := hcore.2.2.1
  have hABO : ∀ u ∈ A ∪ B, u ∉ Set.range f1 := fun u hu => (hS_mem u).mp (hABS hu)
  let W := S \ (A ∪ B)
  have hW_card : W.card = V - a - b := by
    have h1 : W.card + (A ∪ B).card = V := Finset.card_sdiff_add_card_eq_card hABS
    rw [Finset.card_union_of_disjoint hcore.1] at h1; omega
  let H := W.filter (fun u => ap < dO u)
  set h := H.card
  have hH_def : (W.filter (fun u => ap < dO u)).card = h := rfl
  have hH_le_W : h ≤ V - a - b := by have := Finset.card_filter_le W (fun u => ap < dO u); omega
  have hHall_eq : S.filter (fun u => ap < dO u) = H := by
    ext u; simp only [H, W, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨huS, hgt⟩ => ⟨⟨huS, fun huAB => by have := hallAB_ap u huAB; omega⟩, hgt⟩,
           fun ⟨⟨huS, _⟩, hgt⟩ => ⟨huS, hgt⟩⟩
  have hh_pos : 0 < h := by rw [hHall_eq] at hHall_pos; exact hHall_pos
  have hsumS_sp : ∑ u ∈ S, dO u = (∑ u ∈ A, dO u + ∑ v ∈ B, dO v) + ∑ u ∈ W, dO u := by
    rw [← Finset.union_sdiff_of_subset hABS, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union hcore.1]
  have hcr_W := cross_sum_split dO W ap a1 a0 hap_le_a1 ha1_le_a0
    (fun u hu => ha0_w u (Finset.sdiff_subset hu))
    (fun u hu v hv huv => hc1_w u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) huv)
  dsimp only at hcr_W; rw [hH_def] at hcr_W
  have hWle := hcr_W.2.1 hh_pos; rw [hW_card] at hWle
  have hcrAp_AB := dfly_cr_from_oracle G hn ⟨k, hn_eq⟩ hL1_ge hL1_odd hind f1 hf1 hmin1 heO_or hdfly_or
    A B hABO hcore hallAB_ap (fun u hu v hv huv => hc1_w u (hABS hu) v (hABS hv) huv) hp2_w hap_le_a1 (Or.inr hallAB_ap)
  change (∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ dflyCrAllCap n L1 a b ap ap world) ∨
    (B.card + 2 = (3 * n - 1) / 2 ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) ∧
     0 < ∑ u ∈ A, dO u ∧ 0 < ∑ v ∈ B, dO v ∧
     OddFinDP.crossE G A B + ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ a * b + dflyCrAllCap n L1 a b ap ap world) at hcrAp_AB
  have hcr_ap_le : ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ dcrAp := by
    have htriv : ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ (a + b) * ap := by
      have hA : ∑ u ∈ A, dO u ≤ a * ap := calc _ ≤ ∑ _u ∈ A, ap := Finset.sum_le_sum (fun u hu => hallAB_ap u (Finset.mem_union_left B hu))
        _ = a * ap := by simp [a]
      have hB : ∑ v ∈ B, dO v ≤ b * ap := calc _ ≤ ∑ _v ∈ B, ap := Finset.sum_le_sum (fun v hv => hallAB_ap v (Finset.mem_union_right A hv))
        _ = b * ap := by simp [b]
      rw [Nat.add_mul]; exact Nat.add_le_add hA hB
    rcases hcrAp_AB with hcr | ⟨hb2, hab_eq, _, _, _, _⟩
    · exact le_min htriv hcr
    · exfalso; clear hc3_ok htriv heS_FA hFA_km1 hcr_W heSub_df hFA_lt_df; omega
  have hH_sub_S : H ⊆ S := Finset.Subset.trans (Finset.filter_subset _ W) Finset.sdiff_subset
  have hP2_H : ∀ w ∈ S, (H.filter (G.Adj w)).card ≤ 1 := by
    intro w hwS; refine Finset.card_le_one.mpr (fun u hu v hv => ?_); by_contra huv
    have huH := (Finset.mem_filter.mp hu).1; have hvH := (Finset.mem_filter.mp hv).1
    have hmin : min (dO u) (dO v) ≤ ap := hp2_w u w v ((hS_mem u).mp (hH_sub_S huH)) ((hS_mem w).mp hwS) ((hS_mem v).mp (hH_sub_S hvH))
      huv (Finset.mem_filter.mp hu).2.symm (Finset.mem_filter.mp hv).2
    have := (Finset.mem_filter.mp huH).2; have := (Finset.mem_filter.mp hvH).2; omega
  have hspH := OddFinDP.edge_split_Hbig G hH_sub_S hP2_H
  change (G.induce ((S \ S.filter (fun u => ap < dO u) : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤
    dfCF k hi a b (V - (S.filter (fun u => ap < dO u)).card) at heSub_df
  change FATcf n k hi ts t (V - (S.filter (fun u => ap < dO u)).card) <
    dfCF k hi a b (V - (S.filter (fun u => ap < dO u)).card) at hFA_lt_df
  rw [hHall_eq] at heSub_df hFA_lt_df
  change (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ dfCF k hi a b (V - h) at heSub_df
  change FATcf n k hi ts t (V - h) < dfCF k hi a b (V - h) at hFA_lt_df
  have heS_sub : (G.induce (S : Set (Fin m))).edgeFinset.card ≤ dfCF k hi a b (V - h) + (V - h) + h / 2 := by
    have h1 := hspH.1; change (G.induce (S : Set (Fin m))).edgeFinset.card ≤
      (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + (V - h) + h / 2 at h1; omega
  rcases hc3_ok with (hW0 | h3b) | hh0z | h3h | hle3 | hok3
  · omega
  · have hdf_mono := dfCF_mono_sub (k := k) (hi := hi) (a := a) (b := b) (V := V) (h := h)
      (by omega) hhi_eq hab hBhi hh_pos hH_le_W (by omega)
    have hcr3_le := (mul_split_ub hap_le_a1 ha1_le_a0 hH_le_W).2 hh_pos |>.2.2
    have heS_le_min : (G.induce (S : Set (Fin m))).edgeFinset.card ≤ min (k * (V - 1)) (dfCF k hi a b (V - 1) + (V - 1)) :=
      le_min (le_trans heS_FA hFA_km1) (le_trans heS_sub hdf_mono)
    change 6 * (eOClean n L1 + min (k * (V - 1)) (dfCF k hi a b (V - 1) + (V - 1)) +
      (if V - a - b = 0 then 0 else dcrAp + (V - a - b - 1) * a1 + a0)) < rhs at h3b
    simp only [show ¬ (V - a - b = 0) by omega, ↓reduceIte] at h3b
    omega
  · change h = 0 at hh0z; omega
  · have heS_le_min : (G.induce (S : Set (Fin m))).edgeFinset.card ≤
        min (k * (V - 1)) (dfCF k hi a b (V - h) + (V - h) + h / 2) :=
      le_min (le_trans heS_FA hFA_km1) heS_sub
    change 6 * (eOClean n L1 + min (k * (V - 1)) (dfCF k hi a b (V - h) + (V - h) + h / 2) +
      (dcrAp + (V - a - b - h) * ap + (h - 1) * a1 + a0)) < rhs at h3h
    omega
  · change dfCF k hi a b (V - h) ≤ FATcf n k hi ts 3 (V - h) at hle3
    have := FATcf_mono_t (n := n) (k := k) (hi := hi) (ts := ts) (m := V - h) (by omega) ht3; omega
  · have hmaxFA : FATcf n k hi ts t V ≤ maxFACase3 n k hi ts V (V - h) (dfCF k hi a b (V - h)) :=
      maxFACase3_ge ht3 htV (fun t1 t2 ht1 h12 _ => ⟨FATcf_mono_t (by omega) h12, FATcf_mono_t (by omega) h12⟩) hFA_lt_df
    have heS3 : (G.induce (S : Set (Fin m))).edgeFinset.card ≤
        min (maxFACase3 n k hi ts V (V - h) (dfCF k hi a b (V - h))) (dfCF k hi a b (V - h) + (V - h) + h / 2) :=
      le_min (le_trans heS_FA hmaxFA) heS_sub
    rcases hok3 with hd1 | ⟨hd2, hok3_1, hok3_2⟩
    · change 6 * (eOClean n L1 + min (maxFACase3 n k hi ts V (V - h) (dfCF k hi a b (V - h))) (dfCF k hi a b (V - h) + (V - h) + h / 2) +
        (dcrAp + (V - a - b - h) * ap + (h - 1) * a1 + a0)) < rhs at hd1
      omega
    · have hdich := dfly_dp2_dichotomy hn_eq hk5 hd2.1 G hno f1 hf1 A B H hcore.1 hABO hd2.2.1 hab
        hcore.2.2.2.2.2.1 hcore.2.2.2.2.2.2 hd2.2.2
        (fun u hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2)
        (fun u hu => (hS_mem u).mp (Finset.sdiff_subset (Finset.mem_filter.mp hu).1))
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u hu => ha0_w u (hABS hu)) hdfly_or
      rcases hdich with hnoHAB | hcore_one
      · have hdisjHAB : Disjoint H (A ∪ B) := Finset.disjoint_left.mpr (fun u hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2)
        have heS_both := hspH.2 (A ∪ B) hABS hdisjHAB hnoHAB
        rw [Finset.card_union_of_disjoint hcore.1] at heS_both
        have heS3b : (G.induce (S : Set (Fin m))).edgeFinset.card ≤
            min (maxFACase3 n k hi ts V (V - h) (dfCF k hi a b (V - h))) (dfCF k hi a b (V - h) + (V - a - b - h) + h / 2) :=
          le_min (le_trans heS_FA hmaxFA) (by
            change (G.induce (S : Set (Fin m))).edgeFinset.card ≤
              (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + (V - (a + b) - h) + h / 2 at heS_both
            omega)
        change 6 * (eOClean n L1 + min (maxFACase3 n k hi ts V (V - h) (dfCF k hi a b (V - h))) (dfCF k hi a b (V - h) + (V - a - b - h) + h / 2) +
          (dcrAp + (V - a - b - h) * ap + (h - 1) * a1 + a0)) < rhs at hok3_2
        omega
      · change ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ 2 * b + L1 - 2 at hcore_one
        change 6 * (eOClean n L1 + min (maxFACase3 n k hi ts V (V - h) (dfCF k hi a b (V - h))) (dfCF k hi a b (V - h) + (V - h) + h / 2) +
          (2 * b + L1 - 2 + (V - a - b - h) * ap + (h - 1) * a1 + a0)) < rhs at hok3_1
        omega

private lemma close_dfly_case1_slow {n k hi m world L1 : ℕ} [NeZero L1]
    (hn : 11 ≤ n) (hn_eq : n = 2 * k + 1) (hk5 : 5 ≤ k) (hhi_eq : hi = 3 * k + 1) (hhi_def : hi = (3 * n - 1) / 2)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hind : ∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2)
    (hno : ¬ (cycleGraph n ⊑ G))
    (f1 : Fin L1 ↪ Fin m) (hL1_ge : n + 2 ≤ L1) (hL1_odd : Odd L1)
    (hf1 : ∀ j, G.Adj (f1 j) (f1 (j + 1)))
    (hmin1 : ∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G))
    (heO_or : (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ eOClean n L1)
    (hdfly_or : ∀ (m' k' d' : ℕ), 5 ≤ k' → 2 ≤ d' → Even d' →
      ∀ (G' : SimpleGraph (Fin m')) [DecidableRel G'.Adj],
        ¬ (cycleGraph (2 * k' + 1) ⊑ G') →
        ∀ (f : Fin (2 * k' + 1 + d') → Fin m'), Function.Injective f →
          (∀ i, G'.Adj (f i) (f (i + 1))) →
          ∀ (A B : Finset (Fin m')), Disjoint A B →
            (∀ u ∈ A ∪ B, ∀ i, u ≠ f i) →
            3 ≤ A.card → A.card ≤ B.card →
            (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G'.Adj a)).card) →
            (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G'.Adj b)).card) →
            let L := 2 * k' + 1 + d'
            let dO : Fin m' → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G'.Adj u (f x))).card
            let eA := ∑ u ∈ A, dO u
            let eB := ∑ v ∈ B, dO v
            let eAB := ∑ u ∈ A, (B.filter (G'.Adj u)).card
            let eO := (G'.induce ((Finset.univ.image f : Finset (Fin m')) : Set (Fin m'))).edgeFinset.card
            (k' + 1 ≤ A.card → 2 * (eA + eB) ≤ 2 * B.card * (d' + 4) + L) ∧
            (∀ cap0 : ℕ, (∀ u ∈ A ∪ B, dO u ≤ cap0) →
              let p := d' / 2 + 2
              let qA := min (d' / 2 + A.card) ((L - 1) / 2)
              let qB := min (d' / 2 + A.card + (if A.card < B.card then 1 else 0)) ((L - 1) / 2)
              let wA := rClusterEff L p qA
              let wB := rClusterEff L p qB
              let ncap := L - 2 * min (A.card - 1) (k' - 2)
              let wA2 := min wA ncap
              let wB2 := min wB ncap
              (eB = 0 → eA + eB ≤ min (wA * A.card + (L - wA)) (A.card * cap0)) ∧
              (eA = 0 → eA + eB ≤ min (wB * B.card + (L - wB)) (B.card * cap0)) ∧
              (0 < eA → 0 < eB → eA + eB ≤
                min (wA2 * A.card + (ncap - wA2)) (A.card * cap0) +
                min (wB2 * B.card + (ncap - wB2)) (B.card * cap0))) ∧
            (d' = 2 → k' + 1 ≤ A.card → 0 < eA → 0 < eB →
              (∀ w : Fin m', w ∉ A ∪ B → (∀ i, w ≠ f i) → (∃ u ∈ A ∪ B, G'.Adj w u) → dO w ≤ 4) ∧
              eA ≤ 2 * A.card ∧ eB ≤ 2 * B.card ∧
              (∀ hi : ℕ,
                (∀ I : Finset (Fin m'), (∀ x ∈ I, ∀ y ∈ I, ¬ G'.Adj x y) → I.card ≤ hi) →
                (∀ x ∈ A, ∀ y ∈ A, ¬ G'.Adj x y) →
                (∀ x ∈ B, ∀ y ∈ B, ¬ G'.Adj x y) →
                (B.card = hi → False) ∧
                (B.card + 1 = hi → eO < (2 * k' - 1) * (2 * k' - 2) / 2 → eB ≤ B.card + 4) ∧
                (B.card + 2 = hi → A.card = B.card →
                  ((k' = 5 ∧ eO ≤ 26) ∨ (k' = 6 ∧ eO ≤ 39) ∨ (k' = 7 ∧ eO ≤ 52)) →
                  eAB + eA + eB ≤ A.card * B.card + 2 * A.card + B.card + 4))) ∧
            (k' = 8 → d' = 2 → A.card = 4 → B.card = 4 → eA + eB ≤ 40))
    (S A B : Finset (Fin m)) (hABS : A ∪ B ⊆ S) (hcore : OddFinDP.IsAsymDFLYCore G 3 A B)
    (hV_hi : S.card ≤ 4 * n - 3 - L1) (hV_lim : S.card ≤ 3 * n - 4)
    (hS_mem : ∀ u : Fin m, u ∈ S ↔ u ∉ Set.range f1)
    (hany_bound : ∀ U : Finset (Fin m), U ⊆ S → U.card ≤ 3 * n - 4 →
      (G.induce (U : Set (Fin m))).edgeFinset.card ≤ anyCF n k hi U.card)
    (ha0_w : ∀ u ∈ S, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ alphaCap n L1 world)
    (hc1_w : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ alphaC1 n L1 world)
    (hp2_w : ∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
      u ≠ v → G.Adj u w → G.Adj w v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ alphaP2 n L1 world)
    (heS_df : (G.induce (S : Set (Fin m))).edgeFinset.card ≤ dfCF k hi A.card B.card S.card)
    (hok1 :
      let V := S.card; let a := A.card; let b := B.card
      let W := S \ (A ∪ B); let h := (W.filter (fun u => alphaP2 n L1 world < (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)).card
      let eO := eOClean n L1; let ap := alphaP2 n L1 world; let a0 := alphaCap n L1 world; let a1 := alphaC1 n L1 world
      let dcr0 := dflyCrAllCap n L1 a b ap a0 world; let dcr1 := dflyCrAllCap n L1 a b ap a1 world
      let rhs := 16 * k * k + 2 * k + 6 * k * (L1 + V); let Wrem := V - a - b
      let fullES := dfCF k hi a b V; let subES := anyCF n k hi (V - h)
      let eS := min fullES (subES + (V - h) + h / 2)
      let cr := if h = 0 then dcr0 + Wrem * ap
        else max (dcr0 + (Wrem - h) * ap + h * a1) (dcr1 + (Wrem - h) * ap + (h - 1) * a1 + a0)
      6 * (eO + eS + cr) < rhs ∨
      ((L1 = n + 2 ∧ k + 1 ≤ a ∧ 4 ≤ ap ∧ 0 < h) ∧
       6 * (eO + eS + (2 * b + L1 - 2 + (Wrem - h) * ap + (h - 1) * a1 + a0)) < rhs ∧
       6 * (eO + min fullES (subES + (Wrem - h) + h / 2) + cr) < rhs)) :
    6 * ((G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card +
         (G.induce (S : Set (Fin m))).edgeFinset.card +
         ∑ u ∈ S, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card) <
      16 * k * k + 2 * k + 6 * k * (L1 + S.card) := by
  set V := S.card; set a := A.card; set b := B.card
  set a0 := alphaCap n L1 world; set a1 := alphaC1 n L1 world; set ap := alphaP2 n L1 world
  set dcr0 := dflyCrAllCap n L1 a b ap a0 world; set dcr1 := dflyCrAllCap n L1 a b ap a1 world
  set fullES := dfCF k hi a b V; set rhs := 16 * k * k + 2 * k + 6 * k * (L1 + V)
  let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
  change ∀ u ∈ S, dO u ≤ a0 at ha0_w
  change ∀ u ∈ S, ∀ v ∈ S, u ≠ v → min (dO u) (dO v) ≤ a1 at hc1_w
  change 6 * ((G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card +
       (G.induce (S : Set (Fin m))).edgeFinset.card + ∑ u ∈ S, dO u) < rhs
  have ha1_le_a0 : a1 ≤ a0 := by unfold a1 a0 alphaC1; dsimp only; split_ifs <;> omega
  have hap_le_a1 : ap ≤ a1 := by unfold ap a1 alphaP2; exact min_le_left _ _
  have hab_le_V : a + b ≤ V := by
    have := Finset.card_le_card hABS; rwa [Finset.card_union_of_disjoint hcore.1] at this
  have hab : a ≤ b := hcore.2.2.1
  have hABO : ∀ u ∈ A ∪ B, u ∉ Set.range f1 := fun u hu => (hS_mem u).mp (hABS hu)
  have hc1_AB : ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, u ≠ v → min (dO u) (dO v) ≤ a1 :=
    fun u hu v hv huv => hc1_w u (hABS hu) v (hABS hv) huv
  let W := S \ (A ∪ B)
  have hW_card : W.card = V - a - b := by
    have h1 : W.card + (A ∪ B).card = V := Finset.card_sdiff_add_card_eq_card hABS
    rw [Finset.card_union_of_disjoint hcore.1] at h1; omega
  let H := W.filter (fun u => ap < dO u)
  set h := H.card
  have hH_def : (W.filter (fun u => ap < dO u)).card = h := rfl
  have hH_le_W : h ≤ V - a - b := by have := Finset.card_filter_le W (fun u => ap < dO u); omega
  have hsumS_sp : ∑ u ∈ S, dO u = (∑ u ∈ A, dO u + ∑ v ∈ B, dO v) + ∑ u ∈ W, dO u := by
    rw [← Finset.union_sdiff_of_subset hABS, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union hcore.1]
  have hcr_W := cross_sum_split dO W ap a1 a0 hap_le_a1 ha1_le_a0
    (fun u hu => ha0_w u (Finset.sdiff_subset hu))
    (fun u hu v hv huv => hc1_w u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) huv)
  dsimp only at hcr_W; rw [hH_def] at hcr_W
  have hH_sub_S : H ⊆ S := Finset.Subset.trans (Finset.filter_subset _ W) Finset.sdiff_subset
  have hP2_H : ∀ w ∈ S, (H.filter (G.Adj w)).card ≤ 1 := by
    intro w hwS; refine Finset.card_le_one.mpr (fun u hu v hv => ?_); by_contra huv
    have huH := (Finset.mem_filter.mp hu).1; have hvH := (Finset.mem_filter.mp hv).1
    have hmin : min (dO u) (dO v) ≤ ap := hp2_w u w v ((hS_mem u).mp (hH_sub_S huH)) ((hS_mem w).mp hwS) ((hS_mem v).mp (hH_sub_S hvH))
      huv (Finset.mem_filter.mp hu).2.symm (Finset.mem_filter.mp hv).2
    have := (Finset.mem_filter.mp huH).2; have := (Finset.mem_filter.mp hvH).2; omega
  have hspH := OddFinDP.edge_split_Hbig G hH_sub_S hP2_H
  have hsub_any : (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ anyCF n k hi (V - h) := by
    have hc : (S \ H).card = V - h := by have := Finset.card_sdiff_add_card_eq_card hH_sub_S; omega
    rw [← hc]; exact hany_bound (S \ H) Finset.sdiff_subset (by omega)
  have heS_min : (G.induce (S : Set (Fin m))).edgeFinset.card ≤ min fullES (anyCF n k hi (V - h) + (V - h) + h / 2) :=
    le_min heS_df (by
      have h1 := hspH.1; change (G.induce (S : Set (Fin m))).edgeFinset.card ≤
        (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + (V - h) + h / 2 at h1; omega)
  have hcr0_AB := dfly_cr_from_oracle G hn ⟨k, hn_eq⟩ hL1_ge hL1_odd hind f1 hf1 hmin1 heO_or hdfly_or
    A B hABO hcore (fun u hu => ha0_w u (hABS hu)) hc1_AB hp2_w hap_le_a1 (Or.inl ha1_le_a0)
  change (∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ dcr0) ∨
    (B.card + 2 = (3 * n - 1) / 2 ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) ∧
     0 < ∑ u ∈ A, dO u ∧ 0 < ∑ v ∈ B, dO v ∧
     OddFinDP.crossE G A B + ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ a * b + dcr0) at hcr0_AB
  rcases hcr0_AB with hcr0 | ⟨hb2, hab_eq, _, _, _, hsp⟩
  · -- Normal Case 1
    have hcr_norm : ∑ u ∈ S, dO u ≤
        (if h = 0 then dcr0 + (V - a - b) * ap
         else max (dcr0 + (V - a - b - h) * ap + h * a1) (dcr1 + (V - a - b - h) * ap + (h - 1) * a1 + a0)) := by
      split_ifs with hh0
      · have := hcr_W.1 hh0; rw [hW_card] at this; omega
      · by_cases hexAB : ∃ u ∈ A ∪ B, a1 < dO u
        · obtain ⟨u0, hu0AB, hu0gt⟩ := hexAB
          have hallH : ∀ w ∈ H, dO w ≤ a1 := fun w hw => by
            have hwW := (Finset.mem_filter.mp hw).1
            have hne : w ≠ u0 := fun heq => (Finset.mem_sdiff.mp hwW).2 (heq ▸ hu0AB)
            have : min (dO w) (dO u0) ≤ a1 := hc1_w w (Finset.sdiff_subset hwW) u0 (hABS hu0AB) hne; omega
          have hWle := hcr_W.2.2 hallH; rw [hW_card] at hWle
          exact le_trans (by omega) (le_max_left _ _)
        · push Not at hexAB
          have hcr1_AB := dfly_cr_from_oracle G hn ⟨k, hn_eq⟩ hL1_ge hL1_odd hind f1 hf1 hmin1 heO_or hdfly_or
            A B hABO hcore hexAB hc1_AB hp2_w hap_le_a1 (Or.inl (le_refl _))
          change (∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ dcr1) ∨
            (B.card + 2 = (3 * n - 1) / 2 ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) ∧
             0 < ∑ u ∈ A, dO u ∧ 0 < ∑ v ∈ B, dO v ∧
             OddFinDP.crossE G A B + ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ a * b + dcr1) at hcr1_AB
          rcases hcr1_AB with hcr1 | ⟨hb2', hab_eq', _, _, _, _⟩
          · have hWle := hcr_W.2.1 (by omega); rw [hW_card] at hWle
            exact le_trans (by omega) (le_max_right _ _)
          · exfalso; clear hok1 hspH hsub_any heS_min hcr0 hcr_W; omega
    rcases hok1 with hd1 | ⟨hd2, hok1_1, hok1_2⟩
    · change 6 * (eOClean n L1 + min fullES (anyCF n k hi (V - h) + (V - h) + h / 2) +
        (if h = 0 then dcr0 + (V - a - b) * ap else max (dcr0 + (V - a - b - h) * ap + h * a1) (dcr1 + (V - a - b - h) * ap + (h - 1) * a1 + a0))) < rhs at hd1
      omega
    · have hdich := dfly_dp2_dichotomy hn_eq hk5 hd2.1 G hno f1 hf1 A B H hcore.1 hABO hd2.2.1 hab
        hcore.2.2.2.2.2.1 hcore.2.2.2.2.2.2 hd2.2.2.1
        (fun u hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2)
        (fun u hu => (hS_mem u).mp (Finset.sdiff_subset (Finset.mem_filter.mp hu).1))
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u hu => ha0_w u (hABS hu)) hdfly_or
      rcases hdich with hnoHAB | hcore_one
      · have hdisjHAB : Disjoint H (A ∪ B) := Finset.disjoint_left.mpr (fun u hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2)
        have heS_both := hspH.2 (A ∪ B) hABS hdisjHAB hnoHAB
        rw [Finset.card_union_of_disjoint hcore.1] at heS_both
        have heS_b2 : (G.induce (S : Set (Fin m))).edgeFinset.card ≤ min fullES (anyCF n k hi (V - h) + (V - a - b - h) + h / 2) :=
          le_min heS_df (by
            change (G.induce (S : Set (Fin m))).edgeFinset.card ≤
              (G.induce ((S \ H : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + (V - (a + b) - h) + h / 2 at heS_both
            omega)
        change 6 * (eOClean n L1 + min fullES (anyCF n k hi (V - h) + (V - a - b - h) + h / 2) +
          (if h = 0 then dcr0 + (V - a - b) * ap else max (dcr0 + (V - a - b - h) * ap + h * a1) (dcr1 + (V - a - b - h) * ap + (h - 1) * a1 + a0))) < rhs at hok1_2
        omega
      · have hWle := hcr_W.2.1 hd2.2.2.2; rw [hW_card] at hWle
        change ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ 2 * b + L1 - 2 at hcore_one
        change 6 * (eOClean n L1 + min fullES (anyCF n k hi (V - h) + (V - h) + h / 2) +
          (2 * b + L1 - 2 + (V - a - b - h) * ap + (h - 1) * a1 + a0)) < rhs at hok1_1
        omega
  · -- Special Case 1: b + 2 = hi, a = b => V = a + b, h = 0, W = ∅
    have hVeq : V = a + b := by clear hok1 hspH hsub_any heS_min hcr_W hsp; omega
    have hh0 : h = 0 := Nat.eq_zero_of_le_zero (by rw [hVeq, Nat.add_sub_cancel_left, Nat.sub_self] at hH_le_W; exact hH_le_W)
    have hS_eq_AB : A ∪ B = S := Finset.eq_of_subset_of_card_le hABS (by rw [Finset.card_union_of_disjoint hcore.1]; omega)
    have heS_eq_eAB : (G.induce (S : Set (Fin m))).edgeFinset.card = OddFinDP.crossE G A B := by
      have hp := OddFinDP.edge_induce_partition2 G hcore.1 hS_eq_AB
      have hAe0 : (G.induce (A : Set (Fin m))).edgeFinset.card = 0 := by
        have h2 := OddFinDP.sum_induce_deg_eq_twice_edges G A
        have hs0 : ∑ u ∈ A, (A.filter (G.Adj u)).card = 0 :=
          Finset.sum_eq_zero (fun u hu => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v hv => hcore.2.2.2.1 u hu v hv)))
        omega
      have hBe0 : (G.induce (B : Set (Fin m))).edgeFinset.card = 0 := by
        have h2 := OddFinDP.sum_induce_deg_eq_twice_edges G B
        have hs0 : ∑ u ∈ B, (B.filter (G.Adj u)).card = 0 :=
          Finset.sum_eq_zero (fun u hu => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v hv => hcore.2.2.2.2.1 u hu v hv)))
        omega
      omega
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    have htot : (G.induce (S : Set (Fin m))).edgeFinset.card + ∑ u ∈ S, dO u ≤ fullES + dcr0 := by
      rw [hsumS_sp, hW0, Finset.sum_empty, add_zero, heS_eq_eAB]
      have hdf_ge : a * b ≤ fullES := le_trans (by omega) (le_max_right _ _)
      omega
    have hany_ge : fullES ≤ anyCF n k hi (V - h) + (V - h) + h / 2 := by
      have heq : V - h = V := by omega
      rw [heq]
      have hge : fullES ≤ anyCF n k hi V + V := dfly_special_hany_ge hn_eq hk5 hhi_eq (by omega) hab_eq hVeq
      omega
    have hmin_eq : min fullES (anyCF n k hi (V - h) + (V - h) + h / 2) = fullES := min_eq_left hany_ge
    rcases hok1 with hd1 | ⟨hd2, _, _⟩
    · change 6 * (eOClean n L1 + min fullES (anyCF n k hi (V - h) + (V - h) + h / 2) +
        (if h = 0 then dcr0 + (V - a - b) * ap else max (dcr0 + (V - a - b - h) * ap + h * a1) (dcr1 + (V - a - b - h) * ap + (h - 1) * a1 + a0))) < rhs at hd1
      rw [hmin_eq] at hd1; simp only [hh0, ↓reduceIte, show V - a - b = 0 by omega, zero_mul, add_zero] at hd1; omega
    · change L1 = n + 2 ∧ k + 1 ≤ a ∧ 4 ≤ ap ∧ 0 < h at hd2; omega

private lemma close_dfly_branch {n k ts m world L1 : ℕ} [NeZero L1]
    (hn : 11 ≤ n) (hn_eq : n = 2 * k + 1) (hk5 : 5 ≤ k) (hts : 3 ≤ ts)
    (hm_lo : 2 * n + 1 ≤ m) (hm_hi : m ≤ 4 * n - 3)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hind : ∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2)
    (hno : ¬ (cycleGraph n ⊑ G))
    (f1 : Fin L1 ↪ Fin m) (hL1_ge : n + 2 ≤ L1) (hL1_odd : Odd L1)
    (hf1 : ∀ j, G.Adj (f1 j) (f1 (j + 1)))
    (hmin1 : ∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G))
    (heO_or : (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ eOClean n L1)
    (hdfly_or : ∀ (m' k' d' : ℕ), 5 ≤ k' → 2 ≤ d' → Even d' →
      ∀ (G' : SimpleGraph (Fin m')) [DecidableRel G'.Adj],
        ¬ (cycleGraph (2 * k' + 1) ⊑ G') →
        ∀ (f : Fin (2 * k' + 1 + d') → Fin m'), Function.Injective f →
          (∀ i, G'.Adj (f i) (f (i + 1))) →
          ∀ (A B : Finset (Fin m')), Disjoint A B →
            (∀ u ∈ A ∪ B, ∀ i, u ≠ f i) →
            3 ≤ A.card → A.card ≤ B.card →
            (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G'.Adj a)).card) →
            (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G'.Adj b)).card) →
            let L := 2 * k' + 1 + d'
            let dO : Fin m' → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G'.Adj u (f x))).card
            let eA := ∑ u ∈ A, dO u
            let eB := ∑ v ∈ B, dO v
            let eAB := ∑ u ∈ A, (B.filter (G'.Adj u)).card
            let eO := (G'.induce ((Finset.univ.image f : Finset (Fin m')) : Set (Fin m'))).edgeFinset.card
            (k' + 1 ≤ A.card → 2 * (eA + eB) ≤ 2 * B.card * (d' + 4) + L) ∧
            (∀ cap0 : ℕ, (∀ u ∈ A ∪ B, dO u ≤ cap0) →
              let p := d' / 2 + 2
              let qA := min (d' / 2 + A.card) ((L - 1) / 2)
              let qB := min (d' / 2 + A.card + (if A.card < B.card then 1 else 0)) ((L - 1) / 2)
              let wA := rClusterEff L p qA
              let wB := rClusterEff L p qB
              let ncap := L - 2 * min (A.card - 1) (k' - 2)
              let wA2 := min wA ncap
              let wB2 := min wB ncap
              (eB = 0 → eA + eB ≤ min (wA * A.card + (L - wA)) (A.card * cap0)) ∧
              (eA = 0 → eA + eB ≤ min (wB * B.card + (L - wB)) (B.card * cap0)) ∧
              (0 < eA → 0 < eB → eA + eB ≤
                min (wA2 * A.card + (ncap - wA2)) (A.card * cap0) +
                min (wB2 * B.card + (ncap - wB2)) (B.card * cap0))) ∧
            (d' = 2 → k' + 1 ≤ A.card → 0 < eA → 0 < eB →
              (∀ w : Fin m', w ∉ A ∪ B → (∀ i, w ≠ f i) → (∃ u ∈ A ∪ B, G'.Adj w u) → dO w ≤ 4) ∧
              eA ≤ 2 * A.card ∧ eB ≤ 2 * B.card ∧
              (∀ hi : ℕ,
                (∀ I : Finset (Fin m'), (∀ x ∈ I, ∀ y ∈ I, ¬ G'.Adj x y) → I.card ≤ hi) →
                (∀ x ∈ A, ∀ y ∈ A, ¬ G'.Adj x y) →
                (∀ x ∈ B, ∀ y ∈ B, ¬ G'.Adj x y) →
                (B.card = hi → False) ∧
                (B.card + 1 = hi → eO < (2 * k' - 1) * (2 * k' - 2) / 2 → eB ≤ B.card + 4) ∧
                (B.card + 2 = hi → A.card = B.card →
                  ((k' = 5 ∧ eO ≤ 26) ∨ (k' = 6 ∧ eO ≤ 39) ∨ (k' = 7 ∧ eO ≤ 52)) →
                  eAB + eA + eB ≤ A.card * B.card + 2 * A.card + B.card + 4))) ∧
            (k' = 8 → d' = 2 → A.card = 4 → B.card = 4 → eA + eB ≤ 40))
    (hany_bound : ∀ U : Finset (Fin m), U ⊆ Finset.univ \ (Finset.univ.image f1) → U.card ≤ 3 * n - 4 →
      (G.induce (U : Set (Fin m))).edgeFinset.card ≤ anyCF n k ((3 * n - 1) / 2) U.card)
    (hFA_all : ∀ t0, 3 ≤ t0 → t0 ≤ n - 1 →
      1 ≤ FATcf n k ((3 * n - 1) / 2) ts t0 2 ∧
      (∀ m0, 2 ≤ m0 → m0 < 3 * n - 4 → FATcf n k ((3 * n - 1) / 2) ts t0 m0 * m0 ≤ FATcf n k ((3 * n - 1) / 2) ts t0 (m0 + 1) * (m0 - 1)) ∧
      (∀ m0, n ≤ m0 → m0 ≤ 3 * n - 4 → FATcf n k ((3 * n - 1) / 2) ts t0 (m0 - 1) + k ≤ FATcf n k ((3 * n - 1) / 2) ts t0 m0) ∧
      (∀ m0, 2 ≤ m0 → m0 ≤ 3 * n - 4 → FATcf n k ((3 * n - 1) / 2) ts t0 m0 ≤ FATcf n k ((3 * n - 1) / 2) ts (n - 1) m0 ∧
        FATcf n k ((3 * n - 1) / 2) ts t0 m0 ≤ k * (m0 - 1)))
    (ha0_w : ∀ u ∈ Finset.univ \ (Finset.univ.image f1), (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ alphaCap n L1 world)
    (hc1_w : ∀ u ∈ Finset.univ \ (Finset.univ.image f1), ∀ v ∈ Finset.univ \ (Finset.univ.image f1), u ≠ v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ alphaC1 n L1 world)
    (hp2_w : ∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
      u ≠ v → G.Adj u w → G.Adj w v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ alphaP2 n L1 world)
    (hchkD : checkDFLYL n ts world L1 = true)
    (A B : Finset (Fin m)) (hABS : A ∪ B ⊆ Finset.univ \ (Finset.univ.image f1))
    (hcore : OddFinDP.IsAsymDFLYCore G ts A B)
    (hAhi : A.card ≤ (3 * n - 1) / 2) (hBhi : B.card ≤ (3 * n - 1) / 2)
    (hcase :
      (G.induce ((Finset.univ \ (Finset.univ.image f1) : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤
        dfCF k ((3 * n - 1) / 2) A.card B.card (Finset.univ \ (Finset.univ.image f1)).card ∨
      ∃ t : ℕ, 3 ≤ t ∧ t ≤ min (Finset.univ \ (Finset.univ.image f1)).card (n - 1) ∧
        (∀ u ∈ A ∪ B, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ alphaP2 n L1 world) ∧
        let Hall := (Finset.univ \ (Finset.univ.image f1)).filter (fun u => alphaP2 n L1 world < (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)
        0 < Hall.card ∧
        (G.induce ((Finset.univ \ (Finset.univ.image f1) : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤
          FATcf n k ((3 * n - 1) / 2) ts t (Finset.univ \ (Finset.univ.image f1)).card ∧
        (G.induce (((Finset.univ \ (Finset.univ.image f1)) \ Hall : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤
          dfCF k ((3 * n - 1) / 2) A.card B.card ((Finset.univ \ (Finset.univ.image f1)).card - Hall.card) ∧
        FATcf n k ((3 * n - 1) / 2) ts t ((Finset.univ \ (Finset.univ.image f1)).card - Hall.card) <
          dfCF k ((3 * n - 1) / 2) A.card B.card ((Finset.univ \ (Finset.univ.image f1)).card - Hall.card)) :
    6 * ((G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card +
         (G.induce ((Finset.univ \ (Finset.univ.image f1) : Finset (Fin m)) : Set (Fin m))).edgeFinset.card +
         ∑ u ∈ Finset.univ \ (Finset.univ.image f1), (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card) <
      16 * k * k + 2 * k + 6 * k * (L1 + (Finset.univ \ (Finset.univ.image f1)).card) := by
  revert hcase
  have hk_def : (n - 1) / 2 = k := by omega
  set hi := (3 * n - 1) / 2
  have hhi_eq : hi = 3 * k + 1 := by omega
  set Vlim := 3 * n - 4
  let O : Finset (Fin m) := Finset.univ.image f1
  let S : Finset (Fin m) := Finset.univ \ O
  change A ∪ B ⊆ S at hABS
  have heO_le : (G.induce (O : Set (Fin m))).edgeFinset.card ≤ eOClean n L1 := heO_or
  have hO_card : O.card = L1 := by
    rw [Finset.card_image_of_injective _ f1.injective, Finset.card_univ, Fintype.card_fin]
  have hL1_le_m : L1 ≤ m := by
    have := Finset.card_le_univ O; rw [hO_card, Fintype.card_fin] at this; exact this
  have hS_card : S.card = m - L1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ O)
    rw [Finset.card_univ, Fintype.card_fin, hO_card] at h1; change S.card + L1 = m at h1; omega
  set V := S.card with hV_def
  have hV_lo : 2 * n + 1 - L1 ≤ V := by omega
  have hV_hi : V ≤ 4 * n - 3 - L1 := by omega
  have hV_lim : V ≤ Vlim := by omega
  have hS_mem : ∀ u : Fin m, u ∈ S ↔ u ∉ Set.range f1 := fun u => by
    simp only [S, O, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, Set.mem_range]
  let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
  set a0 := alphaCap n L1 world
  set a1 := alphaC1 n L1 world
  set ap := alphaP2 n L1 world
  change ∀ u ∈ S, dO u ≤ a0 at ha0_w
  change ∀ u ∈ S, ∀ v ∈ S, u ≠ v → min (dO u) (dO v) ≤ a1 at hc1_w
  have ha1_le_a0 : a1 ≤ a0 := by unfold a1 a0 alphaC1; dsimp only; split_ifs <;> omega
  have hap_le_a1 : ap ≤ a1 := by unfold ap a1 alphaP2; exact min_le_left _ _
  have hP2_deg1 : ∀ H : Finset (Fin m), H ⊆ S → (∀ u ∈ H, ap < dO u) → ∀ w ∈ S, (H.filter (G.Adj w)).card ≤ 1 := by
    intro H hHS hHgt w hwS
    refine Finset.card_le_one.mpr (fun u hu v hv => ?_)
    by_contra huv
    have huH := (Finset.mem_filter.mp hu).1; have hvH := (Finset.mem_filter.mp hv).1
    have hmin : min (dO u) (dO v) ≤ ap := hp2_w u w v ((hS_mem u).mp (hHS huH)) ((hS_mem w).mp hwS) ((hS_mem v).mp (hHS hvH))
      huv (Finset.mem_filter.mp hu).2.symm (Finset.mem_filter.mp hv).2
    have := hHgt u huH; have := hHgt v hvH; omega
  set a := A.card; set b := B.card
  have hab_le_V : a + b ≤ V := by
    have := Finset.card_le_card hABS; rwa [Finset.card_union_of_disjoint hcore.1] at this
  have ha_lo : ts ≤ a := hcore.2.1; have hab : a ≤ b := hcore.2.2.1
  have hcore3 : OddFinDP.IsAsymDFLYCore G 3 A B :=
    ⟨hcore.1, by omega, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2⟩
  have hABO : ∀ u ∈ A ∪ B, u ∉ Set.range f1 := fun u hu => (hS_mem u).mp (hABS hu)
  have hc1_AB : ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, u ≠ v → min (dO u) (dO v) ≤ a1 :=
    fun u hu v hv huv => hc1_w u (hABS hu) v (hABS hv) huv
  -- Split S into A ∪ B and W = S \ (A ∪ B), with H = W.filter (> ap)
  let W := S \ (A ∪ B)
  have hW_card : W.card = V - a - b := by
    have h1 : W.card + (A ∪ B).card = V := Finset.card_sdiff_add_card_eq_card hABS
    rw [Finset.card_union_of_disjoint hcore.1] at h1; omega
  let H := W.filter (fun u => ap < dO u)
  set h := H.card
  have hH_def : (W.filter (fun u => ap < dO u)).card = h := rfl
  have hH_le_W : h ≤ V - a - b := by have := Finset.card_filter_le W (fun u => ap < dO u); omega
  have hsumS_sp : ∑ u ∈ S, dO u = (∑ u ∈ A, dO u + ∑ v ∈ B, dO v) + ∑ u ∈ W, dO u := by
    have hdisjW : Disjoint (A ∪ B) W := Finset.disjoint_sdiff
    have hcovW : (A ∪ B) ∪ W = S := Finset.union_sdiff_of_subset hABS
    rw [← hcovW, Finset.sum_union hdisjW, Finset.sum_union hcore.1]
  have hcr_W := cross_sum_split dO W ap a1 a0 hap_le_a1 ha1_le_a0
    (fun u hu => ha0_w u (Finset.sdiff_subset hu))
    (fun u hu v hv huv => hc1_w u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) huv)
  dsimp only at hcr_W
  rw [hH_def] at hcr_W
  -- Core cross bounds for cap = a0 and cap = a1 (if all <= a1)
  have hcr0_AB := dfly_cr_from_oracle G hn ⟨k, hn_eq⟩ hL1_ge hL1_odd hind f1 hf1 hmin1 heO_or hdfly_or
    A B hABO hcore3 (fun u hu => ha0_w u (hABS hu)) hc1_AB hp2_w hap_le_a1 (Or.inl ha1_le_a0)
  change (∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ dflyCrAllCap n L1 a b ap a0 world) ∨
    (B.card + 2 = hi ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) ∧
     0 < ∑ u ∈ A, dO u ∧ 0 < ∑ v ∈ B, dO v ∧
     OddFinDP.crossE G A B + ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ a * b + dflyCrAllCap n L1 a b ap a0 world) at hcr0_AB
  -- Handle the exact special case where eAB + eA + eB <= a*b + dflyCr (b + 2 = hi ∧ a = b => V = a + b, W = ∅, S = A ∪ B!)
  have hspecial_close : ∀ (cap : ℕ),
      (B.card + 2 = hi ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) ∧
       0 < ∑ u ∈ A, dO u ∧ 0 < ∑ v ∈ B, dO v ∧
       OddFinDP.crossE G A B + ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ a * b + dflyCrAllCap n L1 a b ap cap world) →
      (G.induce (S : Set (Fin m))).edgeFinset.card + ∑ u ∈ S, dO u ≤ dfCF k hi a b V + dflyCrAllCap n L1 a b ap cap world := by
    intro cap ⟨hb2, hab_eq, _, _, _, hsp⟩
    have hV_eq_ab : V = a + b := by omega
    have hS_eq_AB : A ∪ B = S := Finset.eq_of_subset_of_card_le hABS (by rw [Finset.card_union_of_disjoint hcore.1]; omega)
    have heS_eq_eAB : (G.induce (S : Set (Fin m))).edgeFinset.card = OddFinDP.crossE G A B := by
      have hp := OddFinDP.edge_induce_partition2 G hcore.1 hS_eq_AB
      have hAe0 : (G.induce (A : Set (Fin m))).edgeFinset.card = 0 := by
        have h2 := OddFinDP.sum_induce_deg_eq_twice_edges G A
        have hs0 : ∑ u ∈ A, (A.filter (G.Adj u)).card = 0 :=
          Finset.sum_eq_zero (fun u hu => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v hv => hcore.2.2.2.1 u hu v hv)))
        omega
      have hBe0 : (G.induce (B : Set (Fin m))).edgeFinset.card = 0 := by
        have h2 := OddFinDP.sum_induce_deg_eq_twice_edges G B
        have hs0 : ∑ u ∈ B, (B.filter (G.Adj u)).card = 0 :=
          Finset.sum_eq_zero (fun u hu => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v hv => hcore.2.2.2.2.1 u hu v hv)))
        omega
      omega
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hsumS_sp, hW0, Finset.sum_empty, add_zero, heS_eq_eAB]
    have hdf_ge : a * b ≤ dfCF k hi a b V := le_trans (by omega) (le_max_right _ _)
    omega
  -- Helper: bound e(S) + cr in Case 1 (or Case 3) uniformly!
  -- First derive core+W cross bound for Case 1:
  have hcr_case1 : (G.induce (S : Set (Fin m))).edgeFinset.card ≤ dfCF k hi a b V →
      (G.induce (S : Set (Fin m))).edgeFinset.card + ∑ u ∈ S, dO u ≤
        dfCF k hi a b V + (if h = 0 then dflyCrAllCap n L1 a b ap a0 world + (V - a - b) * ap
          else max (dflyCrAllCap n L1 a b ap a0 world + (V - a - b - h) * ap + h * a1)
                   (dflyCrAllCap n L1 a b ap a1 world + (V - a - b - h) * ap + (h - 1) * a1 + a0)) := by
    intro heS_df
    rcases hcr0_AB with hcr0 | hsp0
    · split_ifs with hh0
      · have := hcr_W.1 hh0; rw [hW_card] at this; omega
      · by_cases hexAB : ∃ u ∈ A ∪ B, a1 < dO u
        · obtain ⟨u0, hu0AB, hu0gt⟩ := hexAB
          have hallH : ∀ w ∈ H, dO w ≤ a1 := fun w hw => by
            have hwW := (Finset.mem_filter.mp hw).1
            have hwS := Finset.sdiff_subset hwW
            have hne : w ≠ u0 := fun heq => (Finset.mem_sdiff.mp hwW).2 (heq ▸ hu0AB)
            have hmin : min (dO w) (dO u0) ≤ a1 := hc1_w w hwS u0 (hABS hu0AB) hne; omega
          have hWle := hcr_W.2.2 hallH; rw [hW_card] at hWle
          exact le_trans (by omega : _ ≤ dfCF k hi a b V + (dflyCrAllCap n L1 a b ap a0 world + (V - a - b - h) * ap + h * a1))
            (Nat.add_le_add_left (le_max_left _ _) _)
        · push Not at hexAB
          have hcr1_AB := dfly_cr_from_oracle G hn ⟨k, hn_eq⟩ hL1_ge hL1_odd hind f1 hf1 hmin1 heO_or hdfly_or
            A B hABO hcore3 hexAB hc1_AB hp2_w hap_le_a1 (Or.inl (le_refl _))
          change (∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ dflyCrAllCap n L1 a b ap a1 world) ∨
            (B.card + 2 = hi ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) ∧
             0 < ∑ u ∈ A, dO u ∧ 0 < ∑ v ∈ B, dO v ∧
             OddFinDP.crossE G A B + ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ a * b + dflyCrAllCap n L1 a b ap a1 world) at hcr1_AB
          rcases hcr1_AB with hcr1 | hsp1
          · have hWle := hcr_W.2.1 (by omega); rw [hW_card] at hWle
            exact le_trans (by omega : _ ≤ dfCF k hi a b V + (dflyCrAllCap n L1 a b ap a1 world + (V - a - b - h) * ap + (h - 1) * a1 + a0))
              (Nat.add_le_add_left (le_max_right _ _) _)
          · have : V = a + b := by have := hsp1.1; have := hsp1.2.1; omega
            omega
    · have hVeq : V = a + b := by have := hsp0.1; have := hsp0.2.1; omega
      have hh0 : h = 0 := by omega
      simp only [hh0, ↓reduceIte, show V - a - b = 0 by omega, zero_mul, add_zero]
      exact hspecial_close a0 hsp0
  -- Now unpack checkDFLYL_sound: either fastOk (4 Prop inequalities), or slow fallback (c1_ok ∧ c3_ok)!
  intro hcase
  change 6 * ((G.induce (O : Set (Fin m))).edgeFinset.card +
       (G.induce (S : Set (Fin m))).edgeFinset.card + ∑ u ∈ S, dO u) <
      16 * k * k + 2 * k + 6 * k * (L1 + V)
  rcases checkDFLYL_sound (k := k) (hi := hi) (a := a) (b := b) (V := V) (h0 := h)
    hk_def rfl ha_lo hab hBhi hV_lo hab_le_V hV_hi hH_le_W hchkD with ⟨hc1_ok, hc3_ok⟩
  clear hchkD
  set dcr0 := dflyCrAllCap n L1 a b ap a0 world
  set dcr1 := dflyCrAllCap n L1 a b ap a1 world
  set dcrAp := min ((a + b) * ap) (dflyCrAllCap n L1 a b ap ap world)
  set fullES := dfCF k hi a b V
  set rhs := 16 * k * k + 2 * k + 6 * k * (L1 + V)
  rcases hcase with heS_df | ⟨t, ht3, htV, hallAB_ap, hHall_pos, heS_FA, heSub_df, hFA_lt_df⟩
  · -- Case 1
    clear hc3_ok
    change (G.induce (S : Set (Fin m))).edgeFinset.card ≤ dfCF k hi a b V at heS_df
    rcases hc1_ok with ⟨hf1q, hf2q, hflin1⟩ | h1 | hok1
    · exact dfly_fast_case1 hap_le_a1 ha1_le_a0 hab_le_V hH_le_W hV_lo hV_hi heO_le (hcr_case1 heS_df) hf1q hf2q hflin1
    · change 6 * (eOClean n L1 + fullES + (if V - a - b = 0 then dcr0 else max (dcr0 + (V - a - b) * a1) (dcr1 + (V - a - b - 1) * a1 + a0))) < rhs at h1
      have htot := hcr_case1 heS_df
      have hcr_le : (if h = 0 then dcr0 + (V - a - b) * ap
          else max (dcr0 + (V - a - b - h) * ap + h * a1) (dcr1 + (V - a - b - h) * ap + (h - 1) * a1 + a0)) ≤
          (if V - a - b = 0 then dcr0 else max (dcr0 + (V - a - b) * a1) (dcr1 + (V - a - b - 1) * a1 + a0)) := by
        have hmu := mul_split_ub hap_le_a1 ha1_le_a0 hH_le_W
        split_ifs with hh0 hW0 hW0'
        · simp [hW0]
        · exact le_trans (by have := hmu.1 hh0; omega) (le_max_left _ _)
        · omega
        · have hm := hmu.2 (by omega)
          exact max_le (le_trans (by omega) (le_max_left _ _)) (le_trans (by omega) (le_max_right _ _))
      omega
    · exact close_dfly_case1_slow hn hn_eq hk5 hhi_eq rfl G hind hno f1 hL1_ge hL1_odd hf1 hmin1
        heO_or hdfly_or S A B hABS hcore3 hV_hi hV_lim hS_mem hany_bound ha0_w hc1_w hp2_w heS_df hok1
  · -- Case 3
    clear hc1_ok
    have hFA_km1 : FATcf n k hi ts t V ≤ k * (V - 1) := by
      by_cases hV1 : V ≤ 1; · unfold FATcf; rw [if_pos hV1]; exact Nat.zero_le _
      · exact ((hFA_all t ht3 (by omega)).2.2.2 V (by omega) hV_lim).2
    rcases hc3_ok with hflin3 | hc3_rest
    · change ∀ u ∈ A ∪ B, dO u ≤ ap at hallAB_ap
      change 0 < (S.filter (fun u => ap < dO u)).card at hHall_pos
      have hHall_eq : S.filter (fun u => ap < dO u) = H := by
        ext u; simp only [H, W, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨huS, hgt⟩ => ⟨⟨huS, fun huAB => by have := hallAB_ap u huAB; omega⟩, hgt⟩,
               fun ⟨⟨huS, _⟩, hgt⟩ => ⟨huS, hgt⟩⟩
      have hh_pos : 0 < h := by rw [hHall_eq] at hHall_pos; exact hHall_pos
      have hcrAp_AB := dfly_cr_from_oracle G hn ⟨k, hn_eq⟩ hL1_ge hL1_odd hind f1 hf1 hmin1 heO_or hdfly_or
        A B hABO hcore3 hallAB_ap hc1_AB hp2_w hap_le_a1 (Or.inr hallAB_ap)
      change (∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ dflyCrAllCap n L1 a b ap ap world) ∨
        (B.card + 2 = hi ∧ A.card = B.card ∧ (L1 = 13 ∨ L1 = 15 ∨ L1 = 17) ∧
         0 < ∑ u ∈ A, dO u ∧ 0 < ∑ v ∈ B, dO v ∧
         OddFinDP.crossE G A B + ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ a * b + dflyCrAllCap n L1 a b ap ap world) at hcrAp_AB
      have hcr_ap_le : ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ min ((a + b) * ap) (dflyCrAllCap n L1 a b ap ap world) := by
        have htriv : ∑ u ∈ A, dO u + ∑ v ∈ B, dO v ≤ (a + b) * ap := by
          have hA : ∑ u ∈ A, dO u ≤ a * ap := calc _ ≤ ∑ _u ∈ A, ap := Finset.sum_le_sum (fun u hu => hallAB_ap u (Finset.mem_union_left B hu))
            _ = a * ap := by simp [a]
          have hB : ∑ v ∈ B, dO v ≤ b * ap := calc _ ≤ ∑ _v ∈ B, ap := Finset.sum_le_sum (fun v hv => hallAB_ap v (Finset.mem_union_right A hv))
            _ = b * ap := by simp [b]
          rw [Nat.add_mul]; exact Nat.add_le_add hA hB
        rcases hcrAp_AB with hcr | ⟨hb2, hab_eq, _, _, _, _⟩
        · exact le_min htriv hcr
        · exfalso; clear hflin3 htriv heS_FA hFA_km1 hcr_W hcr0_AB hspecial_close hcr_case1 heSub_df hFA_lt_df
          omega
      have hWle := hcr_W.2.1 hh_pos; rw [hW_card] at hWle
      exact dfly_fast_case3 hap_le_a1 ha1_le_a0 hab_le_V hh_pos hH_le_W hV_hi heO_le (le_trans heS_FA hFA_km1)
        (by rw [hsumS_sp]; exact Nat.add_le_add hcr_ap_le hWle) hflin3
    · exact close_dfly_case3_slow hn hn_eq hk5 hhi_eq rfl ht3 (by omega) G hind hno f1 hL1_ge hL1_odd hf1 hmin1
        heO_or hdfly_or S A B hABS hcore3 hBhi hV_hi hS_mem ha0_w hc1_w hp2_w htV hFA_km1 hallAB_ap hHall_pos heS_FA heSub_df hFA_lt_df hc3_rest

private lemma select_world {n ts m L1 : ℕ} [NeZero L1]
    (hodd : Odd n) (hOrd_cert : checkOrder n ts = true)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (f1 : Fin L1 ↪ Fin m) (hL1_ge : n + 2 ≤ L1) (hL1_hi : L1 ≤ 4 * n - 3) (hL1_odd : Odd L1)
    (ha0_or : ∀ u, u ∉ Set.range f1 →
      (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ min ((L1 - 1) / 2) ((4 * L1) / (L1 - n + 6)))
    (hc1_or : ∀ u v, u ∉ Set.range f1 → v ∉ Set.range f1 → u ≠ v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ (3 * L1 + 14) / 8 ∧
      (L1 = 13 → min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ 4) ∧
      (L1 = 19 →
        min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
            (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ 7 ∧
        (8 ≤ max (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
                 (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card →
          min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
              (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ 6)))
    (hp2_or : ∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
      u ≠ v → G.Adj u w → G.Adj w v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ (if 4 ≤ L1 - n then L1 / 3 else (L1 + 4) / 3) ∧
      (L1 = 15 → min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ 4) ∧
      (L1 = 17 → min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ 5) ∧
      ((L1 = 21 ∨ L1 = 23 ∨ L1 = 29) →
        3 * min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
                (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ L1 + 2)) :
    let S : Finset (Fin m) := Finset.univ \ (Finset.univ.image f1)
    let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
    ∃ world : ℕ, (world = 1 ∨ (world = 2 ∧ L1 = 19)) ∧
      (∀ u ∈ S, dO u ≤ alphaCap n L1 world) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → min (dO u) (dO v) ≤ alphaC1 n L1 world) ∧
      (∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
        u ≠ v → G.Adj u w → G.Adj w v → min (dO u) (dO v) ≤ alphaP2 n L1 world) ∧
      checkWorldL n ts world L1 = true := by
  intro S dO
  have hS_mem : ∀ u : Fin m, u ∈ S ↔ u ∉ Set.range f1 := fun u => by
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, Set.mem_range]
  unfold checkOrder at hOrd_cert
  simp only [Bool.and_eq_true] at hOrd_cert
  have hL1_even : (L1 - (n + 2)) % 2 = 0 := by rcases hodd with ⟨k, rfl⟩; rcases hL1_odd with ⟨j, rfl⟩; omega
  have hw1_ok : checkWorldL n ts 1 L1 = true := by
    have hj := allRange_sound 0 ((4 * n - 3 - (n + 2)) / 2 + 1) _ hOrd_cert.1 ((L1 - (n + 2)) / 2) (Nat.zero_le _) (by omega)
    have heq : n + 2 + 2 * ((L1 - (n + 2)) / 2) = L1 := by omega
    rwa [heq] at hj
  have hp2_gen : ∀ world, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → min (dO u) (dO v) ≤ alphaC1 n L1 world) →
      ∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
        u ≠ v → G.Adj u w → G.Adj w v → min (dO u) (dO v) ≤ alphaP2 n L1 world := by
    intro world hc1w u w v hu hw hv huv huw hwv
    unfold alphaP2
    refine le_min (hc1w u ((hS_mem u).mpr hu) v ((hS_mem v).mpr hv) huv) ?_
    have hp := hp2_or u w v hu hw hv huv huw hwv
    by_cases h15 : L1 = 15
    · rw [if_pos h15]; exact le_min hp.1 (hp.2.1 h15)
    · rw [if_neg h15]
      by_cases h17 : L1 = 17
      · rw [if_pos h17]; exact le_min hp.1 (hp.2.2.1 h17)
      · rw [if_neg h17]
        by_cases h21 : L1 = 21
        · rw [if_pos h21]; exact le_min hp.1 (by have := hp.2.2.2 (Or.inl h21); dsimp only [dO]; omega)
        · rw [if_neg h21]
          by_cases h23 : L1 = 23
          · rw [if_pos h23]; exact le_min hp.1 (by have := hp.2.2.2 (Or.inr (Or.inl h23)); dsimp only [dO]; omega)
          · rw [if_neg h23]
            by_cases h29 : L1 = 29
            · rw [if_pos h29]; exact le_min hp.1 (by have := hp.2.2.2 (Or.inr (Or.inr h29)); dsimp only [dO]; omega)
            · rw [if_neg h29]; exact hp.1
  by_cases hw2 : L1 = 19 ∧ ∀ u ∈ S, dO u ≤ 7
  · refine ⟨2, Or.inr ⟨rfl, hw2.1⟩, ?_, ?_, ?_, ?_⟩
    · intro u hu; unfold alphaCap
      simp only [hw2.1, and_self, ↓reduceIte]
      exact le_min (by rw [← hw2.1]; exact ha0_or u ((hS_mem u).mp hu)) (hw2.2 u hu)
    · intro u hu v hv huv; unfold alphaC1
      have ha0u := ha0_or u ((hS_mem u).mp hu)
      have hc := hc1_or u v ((hS_mem u).mp hu) ((hS_mem v).mp hv) huv
      simp only [hw2.1, show (19 : ℕ) ≠ 13 by omega, ↓reduceIte, and_self, show (2 : ℕ) ≠ 1 by omega, false_and]
      unfold alphaCap; simp only [and_self, ↓reduceIte]
      have hmin7 : min (dO u) (dO v) ≤ 7 := (hc.2.2 hw2.1).1
      have hmina0 : min (dO u) (dO v) ≤ min ((19 - 1) / 2) ((4 * 19) / (19 - n + 6)) :=
        le_trans (min_le_left _ _) (by rw [← hw2.1]; exact ha0u)
      exact le_min (le_min (le_min hmina0 hmin7) (by rw [← hw2.1]; exact hc.1)) hmin7
    · exact hp2_gen 2 (fun u hu v hv huv => by
        unfold alphaC1; have ha0u := ha0_or u ((hS_mem u).mp hu)
        have hc := hc1_or u v ((hS_mem u).mp hu) ((hS_mem v).mp hv) huv
        simp only [hw2.1, show (19 : ℕ) ≠ 13 by omega, ↓reduceIte, and_self, show (2 : ℕ) ≠ 1 by omega, false_and]
        unfold alphaCap; simp only [and_self, ↓reduceIte]
        have hmin7 : min (dO u) (dO v) ≤ 7 := (hc.2.2 hw2.1).1
        have hmina0 : min (dO u) (dO v) ≤ min ((19 - 1) / 2) ((4 * 19) / (19 - n + 6)) :=
          le_trans (min_le_left _ _) (by rw [← hw2.1]; exact ha0u)
        exact le_min (le_min (le_min hmina0 hmin7) (by rw [← hw2.1]; exact hc.1)) hmin7)
    · have hcond : n + 2 ≤ 19 ∧ 19 ≤ 4 * n - 3 := ⟨by omega, by omega⟩
      have h2 := hOrd_cert.2; simp only [hcond, and_self, ↓reduceIte] at h2
      rwa [hw2.1]
  · have hc1_w1 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → min (dO u) (dO v) ≤ alphaC1 n L1 1 := by
      intro u hu v hv huv
      have ha0u := ha0_or u ((hS_mem u).mp hu)
      have hc := hc1_or u v ((hS_mem u).mp hu) ((hS_mem v).mp hv) huv
      unfold alphaC1 alphaCap
      simp only [show (1 : ℕ) ≠ 2 by omega, false_and, ↓reduceIte, true_and]
      have hmina0 : min (dO u) (dO v) ≤ min ((L1 - 1) / 2) ((4 * L1) / (L1 - n + 6)) :=
        le_trans (min_le_left _ _) ha0u
      have hbase : min (dO u) (dO v) ≤ min (min ((L1 - 1) / 2) ((4 * L1) / (L1 - n + 6))) ((3 * L1 + 14) / 8) :=
        le_min hmina0 hc.1
      by_cases h13 : L1 = 13
      · rw [if_pos h13, if_neg (by omega : L1 ≠ 19)]; exact le_min hbase (hc.2.1 h13)
      · rw [if_neg h13]
        by_cases h19 : L1 = 19
        · rw [if_pos h19]
          refine le_min hbase ?_
          push Not at hw2
          obtain ⟨z, hzS, hzgt⟩ := hw2 h19
          have hz8 : 8 ≤ dO z := by omega
          by_cases huz : u = z
          · subst huz; exact (hc.2.2 h19).2 (le_trans hz8 (le_max_left _ _))
          · by_cases hvz : v = z
            · subst hvz; exact (hc.2.2 h19).2 (le_trans hz8 (le_max_right _ _))
            · have hcz := hc1_or u z ((hS_mem u).mp hu) ((hS_mem z).mp hzS) huz
              have hu6 : min (dO u) (dO z) ≤ 6 := (hcz.2.2 h19).2 (le_trans hz8 (le_max_right _ _))
              have : dO u ≤ 6 := by omega
              exact le_trans (min_le_left _ _) this
        · rw [if_neg h19]; exact hbase
    refine ⟨1, Or.inl rfl, ?_, hc1_w1, hp2_gen 1 hc1_w1, hw1_ok⟩
    intro u hu; unfold alphaCap
    simp only [show (1 : ℕ) ≠ 2 by omega, false_and, ↓reduceIte]
    exact ha0_or u ((hS_mem u).mp hu)

private lemma close_crude_sum {α : Type*} [DecidableEq α] (S : Finset α) (dO : α → ℕ) (a1 a0 : ℕ)
    (ha0 : ∀ u ∈ S, dO u ≤ a0) (hc1 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → min (dO u) (dO v) ≤ a1) :
    ∑ u ∈ S, dO u ≤ if S.card = 0 then 0 else (S.card - 1) * a1 + a0 := by
  split_ifs with hV0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hV0; rw [hSe, Finset.sum_empty]
  · obtain ⟨u0, hu0S, hu0m⟩ := Finset.exists_max_image S dO (Finset.card_pos.mp (by omega))
    rw [← Finset.add_sum_erase S dO hu0S]
    have hrest : ∑ u ∈ S.erase u0, dO u ≤ (S.card - 1) * a1 := by
      calc ∑ u ∈ S.erase u0, dO u ≤ ∑ _u ∈ S.erase u0, a1 := Finset.sum_le_sum (fun u hu => by
              have h1 := hc1 u (Finset.mem_erase.mp hu).2 u0 hu0S (Finset.mem_erase.mp hu).1
              have h2 := hu0m u (Finset.mem_erase.mp hu).2; omega)
        _ = (S.erase u0).card * a1 := by simp
        _ = (S.card - 1) * a1 := by rw [Finset.card_erase_of_mem hu0S]
    have := ha0 u0 hu0S; omega

private lemma close_no_dfly_t4 {n k hi ts m L1 world t : ℕ} [NeZero L1]
    (hn : 11 ≤ n) (hn_eq : n = 2 * k + 1) (ht4 : 4 ≤ t) (htn : t ≤ n - 1)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (f1 : Fin L1 ↪ Fin m) (hL1_ge : n + 2 ≤ L1) (hL1_odd : Odd L1)
    (hf1 : ∀ j, G.Adj (f1 j) (f1 (j + 1)))
    (hmin1 : ∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G))
    (hwill_or : ∀ (m' k' d' : ℕ), 5 ≤ k' → 2 ≤ d' →
      ∀ (G' : SimpleGraph (Fin m')) [DecidableRel G'.Adj],
        ¬ (cycleGraph (2 * k' + 1) ⊑ G') →
        ∀ (f : Fin (2 * k' + 1 + d') → Fin m'), Function.Injective f →
          (∀ i, G'.Adj (f i) (f (i + 1))) →
          ∀ (H0 : Finset (Fin m')), (∀ u ∈ H0, ∀ i, u ≠ f i) →
            4 ≤ H0.card →
            (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G'.Adj u)).card) →
            let L := 2 * k' + 1 + d'
            let dO : Fin m' → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G'.Adj u (f x))).card
            let eH := ∑ u ∈ H0, dO u
            (d' ≤ 12 → d' + 7 ≤ 2 * k' → d' + 6 ≤ H0.card → H0.card ≤ 2 * k' →
              ∀ a0, (∀ u ∈ H0, dO u ≤ a0) → 3 * eH ≤ (H0.card - 1) * (L - H0.card + d' + 7) + 3 * a0) ∧
            (H0.card ≤ L → ∀ a0, (∀ u ∈ H0, dO u ≤ a0) →
              ∀ lo hi : ℕ, 1 ≤ lo → hi ≤ L - 1 → lo ≤ hi →
                (∀ r, lo ≤ r → r ≤ hi → (d' + 4 ≤ r ∧ r ≤ d' + H0.card + 1) ∨ (2 * k' + 1 - H0.card - 1 ≤ r ∧ r ≤ 2 * k' - 3)) →
                2 * eH ≤ (H0.card - 1) * (L - (hi - lo + 1) + 1) + 2 * a0) ∧
            (k' = 8 → d' = 2 → 5 ≤ H0.card → eH ≤ 5 * H0.card))
    (S H0 : Finset (Fin m)) (hH0S : H0 ⊆ S) (ht_eq : H0.card = t)
    (hS_mem : ∀ u : Fin m, u ∈ S ↔ u ∉ Set.range f1)
    (hH0w : OddFinDP.IsWilliamsonSet G H0)
    (hSV : S.card ≤ 3 * n - 4)
    (hFA_sl : ∀ m0, 2 ≤ m0 → m0 < 3 * n - 4 → FATcf n k hi ts t m0 * m0 ≤ FATcf n k hi ts t (m0 + 1) * (m0 - 1))
    (heO : (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ eOClean n L1)
    (ha0_w : ∀ u ∈ S, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ alphaCap n L1 world)
    (hc1_w : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ alphaC1 n L1 world)
    (hp2_w : ∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
      u ≠ v → G.Adj u w → G.Adj w v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ alphaP2 n L1 world)
    (heS_FA : (G.induce (S : Set (Fin m))).edgeFinset.card ≤ FATcf n k hi ts t S.card)
    (hsub_le : let Hall := S.filter (fun u => alphaP2 n L1 world < (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)
      (G.induce ((S \ Hall : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ FATcf n k hi ts t (S.card - Hall.card))
    (hspHall1 : let Hall := S.filter (fun u => alphaP2 n L1 world < (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card)
      (G.induce (S : Set (Fin m))).edgeFinset.card ≤
        (G.induce ((S \ Hall : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + (S.card - Hall.card) + Hall.card / 2)
    (ht_ok :
      let ap := alphaP2 n L1 world; let a0 := alphaCap n L1 world; let a1 := alphaC1 n L1 world
      let wcr0 := willCrAllCap n L1 t ap a0; let wcr1 := willCrAllCap n L1 t ap a1
      (6 * (eOClean n L1 + FATcf n k hi ts t S.card +
        (if S.card = t then wcr0 else max (wcr0 + (S.card - t) * a1) (wcr1 + (S.card - t - 1) * a1 + a0))) <
        16 * k * k + 2 * k + 6 * k * (L1 + S.card)) ∨
      (∀ h0, h0 ≤ S.card - t →
        6 * (eOClean n L1 + min (FATcf n k hi ts t S.card) (FATcf n k hi ts t (S.card - h0) + (S.card - h0) + h0 / 2) +
          (if h0 = 0 then wcr0 + (S.card - t) * ap
           else max (wcr0 + (S.card - t - h0) * ap + h0 * a1) (wcr1 + (S.card - t - h0) * ap + (h0 - 1) * a1 + a0))) <
        16 * k * k + 2 * k + 6 * k * (L1 + S.card))) :
    6 * ((G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card +
         (G.induce (S : Set (Fin m))).edgeFinset.card +
         ∑ u ∈ S, (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card) <
      16 * k * k + 2 * k + 6 * k * (L1 + S.card) := by
  set V := S.card
  set a0 := alphaCap n L1 world
  set a1 := alphaC1 n L1 world
  set ap := alphaP2 n L1 world
  let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
  change ∀ u ∈ S, dO u ≤ a0 at ha0_w
  change ∀ u ∈ S, ∀ v ∈ S, u ≠ v → min (dO u) (dO v) ≤ a1 at hc1_w
  have ha1_le_a0 : a1 ≤ a0 := by unfold a1 a0 alphaC1; dsimp only; split_ifs <;> omega
  have hap_le_a1 : ap ≤ a1 := by unfold ap a1 alphaP2; exact min_le_left _ _
  let Hall := S.filter (fun u => ap < dO u)
  change (G.induce ((S \ Hall : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ FATcf n k hi ts t (V - Hall.card) at hsub_le
  change (G.induce (S : Set (Fin m))).edgeFinset.card ≤
      (G.induce ((S \ Hall : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + (V - Hall.card) + Hall.card / 2 at hspHall1
  change 6 * ((G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card +
       (G.induce (S : Set (Fin m))).edgeFinset.card + ∑ u ∈ S, dO u) <
      16 * k * k + 2 * k + 6 * k * (L1 + V)
  let W0 := S \ H0
  have hW0_card : W0.card = V - t := by
    have h1 : W0.card + H0.card = V := Finset.card_sdiff_add_card_eq_card hH0S; omega
  let H' := W0.filter (fun u => ap < dO u)
  set h' := H'.card
  have hH'_def : (W0.filter (fun u => ap < dO u)).card = h' := rfl
  have hH'_sub_Hall : H' ⊆ Hall := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.sdiff_subset (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  have hh'_le_Hall : h' ≤ Hall.card := Finset.card_le_card hH'_sub_Hall
  have hh'_le_W0 : h' ≤ V - t := by have := Finset.card_filter_le W0 (fun u => ap < dO u); omega
  have hsum_H0W : ∑ u ∈ S, dO u = ∑ u ∈ H0, dO u + ∑ u ∈ W0, dO u := by
    rw [← Finset.union_sdiff_of_subset hH0S, Finset.sum_union Finset.disjoint_sdiff]
  have hwcr0 : ∑ u ∈ H0, dO u ≤ willCrAllCap n L1 t ap a0 := by
    rw [← ht_eq]
    exact will_cr_from_oracle G hn ⟨k, hn_eq⟩ hL1_ge hL1_odd f1 hf1 hmin1 hwill_or H0
      (fun u hu => (hS_mem u).mp (hH0S hu)) hH0w (fun u hu => ha0_w u (hH0S hu)) hp2_w
  have hcrW0 := cross_sum_split dO W0 ap a1 a0 hap_le_a1 ha1_le_a0
    (fun u hu => ha0_w u (Finset.sdiff_subset hu))
    (fun u hu v hv huv => hc1_w u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) huv)
  dsimp only at hcrW0
  rw [hH'_def] at hcrW0
  have hcr_tot : ∑ u ∈ S, dO u ≤
      (if h' = 0 then willCrAllCap n L1 t ap a0 + (V - t) * ap
       else max (willCrAllCap n L1 t ap a0 + (V - t - h') * ap + h' * a1)
                (willCrAllCap n L1 t ap a1 + (V - t - h') * ap + (h' - 1) * a1 + a0)) := by
    split_ifs with hh0
    · have := hcrW0.1 hh0; rw [hW0_card] at this; omega
    · by_cases hexH0 : ∃ u ∈ H0, a1 < dO u
      · obtain ⟨u0, hu0H, hu0gt⟩ := hexH0
        have hallH' : ∀ w ∈ H', dO w ≤ a1 := fun w hw => by
          have hwW := (Finset.mem_filter.mp hw).1
          have hne : w ≠ u0 := fun heq => (Finset.mem_sdiff.mp hwW).2 (heq ▸ hu0H)
          have : min (dO w) (dO u0) ≤ a1 := hc1_w w (Finset.sdiff_subset hwW) u0 (hH0S hu0H) hne; omega
        have hWle := hcrW0.2.2 hallH'; rw [hW0_card] at hWle
        exact le_trans (by omega) (le_max_left _ _)
      · push Not at hexH0
        have hwcr1 : ∑ u ∈ H0, dO u ≤ willCrAllCap n L1 t ap a1 := by
          rw [← ht_eq]
          exact will_cr_from_oracle G hn ⟨k, hn_eq⟩ hL1_ge hL1_odd f1 hf1 hmin1 hwill_or H0
            (fun u hu => (hS_mem u).mp (hH0S hu)) hH0w hexH0 hp2_w
        have hWle := hcrW0.2.1 (by omega); rw [hW0_card] at hWle
        exact le_trans (by omega) (le_max_right _ _)
  rcases ht_ok with hfT | hh'all
  · have hmu := mul_split_ub hap_le_a1 ha1_le_a0 hh'_le_W0
    have hcr_le_M : (if h' = 0 then willCrAllCap n L1 t ap a0 + (V - t) * ap
        else max (willCrAllCap n L1 t ap a0 + (V - t - h') * ap + h' * a1)
                 (willCrAllCap n L1 t ap a1 + (V - t - h') * ap + (h' - 1) * a1 + a0)) ≤
        (if V = t then willCrAllCap n L1 t ap a0
         else max (willCrAllCap n L1 t ap a0 + (V - t) * a1) (willCrAllCap n L1 t ap a1 + (V - t - 1) * a1 + a0)) := by
      split_ifs with hh0 hVt hVt'
      · simp [show V - t = 0 by omega]
      · exact le_trans (by have := hmu.1 hh0; omega) (le_max_left _ _)
      · omega
      · have hm := hmu.2 (by omega)
        exact max_le (le_trans (by omega) (le_max_left _ _)) (le_trans (by omega) (le_max_right _ _))
    omega
  · have hh'ok := hh'all h' hh'_le_W0
    have hFA_mono : ∀ a b, a ≤ b → b ≤ 3 * n - 4 → FATcf n k hi ts t a ≤ FATcf n k hi ts t b :=
      mono_of_slope_mono (FATcf n k hi ts t) (3 * n - 4) (by simp [FATcf]) (by simp [FATcf]) hFA_sl
    have hHall_le_V : Hall.card ≤ V := Finset.card_le_card (Finset.filter_subset _ S)
    have hmon1 : FATcf n k hi ts t (V - Hall.card) ≤ FATcf n k hi ts t (V - h') :=
      hFA_mono (V - Hall.card) (V - h') (by omega) (by omega)
    have hmon2 : (V - Hall.card) + Hall.card / 2 ≤ (V - h') + h' / 2 := by omega
    have heS_min : (G.induce (S : Set (Fin m))).edgeFinset.card ≤
        min (FATcf n k hi ts t V) (FATcf n k hi ts t (V - h') + (V - h') + h' / 2) :=
      le_min heS_FA (le_trans hspHall1 (by
        calc (G.induce ((S \ Hall : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + (V - Hall.card) + Hall.card / 2
            ≤ FATcf n k hi ts t (V - Hall.card) + ((V - Hall.card) + Hall.card / 2) := by
              rw [add_assoc]; exact Nat.add_le_add_right hsub_le _
          _ ≤ FATcf n k hi ts t (V - h') + ((V - h') + h' / 2) := Nat.add_le_add hmon1 hmon2
          _ = FATcf n k hi ts t (V - h') + (V - h') + h' / 2 := by rw [add_assoc]))
    omega

theorem close_order_of_certs {n ts m : ℕ}
    (hn : 11 ≤ n) (hn53 : n ≤ 53) (hodd : Odd n) (hts : 3 ≤ ts)
    (hFA_cert : checkFA n ts = true) (hOrd_cert : checkOrder n ts = true)
    (hm_lo : 2 * n + 1 ≤ m) (hm_hi : m ≤ 4 * n - 3)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hind : ∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2)
    (hno : ¬ (cycleGraph n ⊑ G))
    (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m)
    (hL1_ge : n + 2 ≤ L1) (hL1_odd : Odd L1)
    (hf1 : ∀ j, G.Adj (f1 j) (f1 (j + 1)))
    (hmin1 : ∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G))
    (hrem : ∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1}))
    (hvz_or : ∀ n' r : ℕ, 11 ≤ n' → Odd n' → n' ≤ r →
      ∀ (H : SimpleGraph (Fin r)) [DecidableRel H.Adj],
        (∀ v : Fin r, (H.induce {u | u ≠ v}).Connected) → ¬ H.IsBipartite →
        (∀ L, n' ≤ L → Odd L → ¬ (cycleGraph L ⊑ H)) → ∃ v : Fin r, H.degree v ≤ (n' - 1) / 2)
    (heO_or : (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ eOClean n L1)
    (ha0_or : ∀ u, u ∉ Set.range f1 →
      (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card ≤ min ((L1 - 1) / 2) ((4 * L1) / (L1 - n + 6)))
    (hc1_or : ∀ u v, u ∉ Set.range f1 → v ∉ Set.range f1 → u ≠ v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ (3 * L1 + 14) / 8 ∧
      (L1 = 13 → min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ 4) ∧
      (L1 = 19 →
        min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
            (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ 7 ∧
        (8 ≤ max (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
                 (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card →
          min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
              (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ 6)))
    (hp2_or : ∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
      u ≠ v → G.Adj u w → G.Adj w v →
      min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ (if 4 ≤ L1 - n then L1 / 3 else (L1 + 4) / 3) ∧
      (L1 = 15 → min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ 4) ∧
      (L1 = 17 → min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
          (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ 5) ∧
      ((L1 = 21 ∨ L1 = 23 ∨ L1 = 29) →
        3 * min (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
                (Finset.univ.filter (fun x : Fin L1 => G.Adj v (f1 x))).card ≤ L1 + 2))
    (hdfly_or : ∀ (m' k' d' : ℕ), 5 ≤ k' → 2 ≤ d' → Even d' →
      ∀ (G' : SimpleGraph (Fin m')) [DecidableRel G'.Adj],
        ¬ (cycleGraph (2 * k' + 1) ⊑ G') →
        ∀ (f : Fin (2 * k' + 1 + d') → Fin m'), Function.Injective f →
          (∀ i, G'.Adj (f i) (f (i + 1))) →
          ∀ (A B : Finset (Fin m')), Disjoint A B →
            (∀ u ∈ A ∪ B, ∀ i, u ≠ f i) →
            3 ≤ A.card → A.card ≤ B.card →
            (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G'.Adj a)).card) →
            (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G'.Adj b)).card) →
            let L := 2 * k' + 1 + d'
            let dO : Fin m' → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G'.Adj u (f x))).card
            let eA := ∑ u ∈ A, dO u
            let eB := ∑ v ∈ B, dO v
            let eAB := ∑ u ∈ A, (B.filter (G'.Adj u)).card
            let eO := (G'.induce ((Finset.univ.image f : Finset (Fin m')) : Set (Fin m'))).edgeFinset.card
            (k' + 1 ≤ A.card → 2 * (eA + eB) ≤ 2 * B.card * (d' + 4) + L) ∧
            (∀ cap0 : ℕ, (∀ u ∈ A ∪ B, dO u ≤ cap0) →
              let p := d' / 2 + 2
              let qA := min (d' / 2 + A.card) ((L - 1) / 2)
              let qB := min (d' / 2 + A.card + (if A.card < B.card then 1 else 0)) ((L - 1) / 2)
              let wA := rClusterEff L p qA
              let wB := rClusterEff L p qB
              let ncap := L - 2 * min (A.card - 1) (k' - 2)
              let wA2 := min wA ncap
              let wB2 := min wB ncap
              (eB = 0 → eA + eB ≤ min (wA * A.card + (L - wA)) (A.card * cap0)) ∧
              (eA = 0 → eA + eB ≤ min (wB * B.card + (L - wB)) (B.card * cap0)) ∧
              (0 < eA → 0 < eB → eA + eB ≤
                min (wA2 * A.card + (ncap - wA2)) (A.card * cap0) +
                min (wB2 * B.card + (ncap - wB2)) (B.card * cap0))) ∧
            (d' = 2 → k' + 1 ≤ A.card → 0 < eA → 0 < eB →
              (∀ w : Fin m', w ∉ A ∪ B → (∀ i, w ≠ f i) → (∃ u ∈ A ∪ B, G'.Adj w u) → dO w ≤ 4) ∧
              eA ≤ 2 * A.card ∧ eB ≤ 2 * B.card ∧
              (∀ hi : ℕ,
                (∀ I : Finset (Fin m'), (∀ x ∈ I, ∀ y ∈ I, ¬ G'.Adj x y) → I.card ≤ hi) →
                (∀ x ∈ A, ∀ y ∈ A, ¬ G'.Adj x y) →
                (∀ x ∈ B, ∀ y ∈ B, ¬ G'.Adj x y) →
                (B.card = hi → False) ∧
                (B.card + 1 = hi → eO < (2 * k' - 1) * (2 * k' - 2) / 2 → eB ≤ B.card + 4) ∧
                (B.card + 2 = hi → A.card = B.card →
                  ((k' = 5 ∧ eO ≤ 26) ∨ (k' = 6 ∧ eO ≤ 39) ∨ (k' = 7 ∧ eO ≤ 52)) →
                  eAB + eA + eB ≤ A.card * B.card + 2 * A.card + B.card + 4))) ∧
            (k' = 8 → d' = 2 → A.card = 4 → B.card = 4 → eA + eB ≤ 40))
    (hwill_or : ∀ (m' k' d' : ℕ), 5 ≤ k' → 2 ≤ d' →
      ∀ (G' : SimpleGraph (Fin m')) [DecidableRel G'.Adj],
        ¬ (cycleGraph (2 * k' + 1) ⊑ G') →
        ∀ (f : Fin (2 * k' + 1 + d') → Fin m'), Function.Injective f →
          (∀ i, G'.Adj (f i) (f (i + 1))) →
          ∀ (H0 : Finset (Fin m')), (∀ u ∈ H0, ∀ i, u ≠ f i) →
            4 ≤ H0.card →
            (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G'.Adj u)).card) →
            let L := 2 * k' + 1 + d'
            let dO : Fin m' → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G'.Adj u (f x))).card
            let eH := ∑ u ∈ H0, dO u
            (d' ≤ 12 → d' + 7 ≤ 2 * k' → d' + 6 ≤ H0.card → H0.card ≤ 2 * k' →
              ∀ a0, (∀ u ∈ H0, dO u ≤ a0) → 3 * eH ≤ (H0.card - 1) * (L - H0.card + d' + 7) + 3 * a0) ∧
            (H0.card ≤ L → ∀ a0, (∀ u ∈ H0, dO u ≤ a0) →
              ∀ lo hi : ℕ, 1 ≤ lo → hi ≤ L - 1 → lo ≤ hi →
                (∀ r, lo ≤ r → r ≤ hi → (d' + 4 ≤ r ∧ r ≤ d' + H0.card + 1) ∨ (2 * k' + 1 - H0.card - 1 ≤ r ∧ r ≤ 2 * k' - 3)) →
                2 * eH ≤ (H0.card - 1) * (L - (hi - lo + 1) + 1) + 2 * a0) ∧
            (k' = 8 → d' = 2 → 5 ≤ H0.card → eH ≤ 5 * H0.card)) :
    6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4) := by
  rcases hodd with ⟨k, hn_eq⟩
  have hk5 : 5 ≤ k := by omega
  have hk_def : (n - 1) / 2 = k := by omega
  set hi := (3 * n - 1) / 2
  have hhi_eq : hi = 3 * k + 1 := by omega
  set Vlim := 3 * n - 4
  let O : Finset (Fin m) := Finset.univ.image f1
  let S : Finset (Fin m) := Finset.univ \ O
  have heO_le : (G.induce (O : Set (Fin m))).edgeFinset.card ≤ eOClean n L1 := heO_or
  have hO_card : O.card = L1 := by
    rw [Finset.card_image_of_injective _ f1.injective, Finset.card_univ, Fintype.card_fin]
  have hL1_le_m : L1 ≤ m := by
    have := Finset.card_le_univ O; rw [hO_card, Fintype.card_fin] at this; exact this
  have hS_card : S.card = m - L1 := by
    have hsub : O ⊆ Finset.univ := Finset.subset_univ O
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, Fintype.card_fin, hO_card] at h1
    change S.card + L1 = m at h1; omega
  set V := S.card with hV_def
  have hV_lo : 2 * n + 1 - L1 ≤ V := by omega
  have hV_hi : V ≤ 4 * n - 3 - L1 := by omega
  have hV_lim : V ≤ Vlim := by omega
  have hS_mem : ∀ u : Fin m, u ∈ S ↔ u ∉ Set.range f1 := fun u => by
    simp only [S, O, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, Set.mem_range]
  -- Edge partition: e(G) = e(O) + e(S) + ∑ u ∈ S, dO u
  let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
  have hpart : G.edgeFinset.card =
      (G.induce (O : Set (Fin m))).edgeFinset.card +
      (G.induce (S : Set (Fin m))).edgeFinset.card +
      ∑ u ∈ S, dO u := edge_partition_OS G f1
  -- Target equivalence: 6 * (e(G) + k*(4n-3-m)) < (4n-3)*(4n-4) <=> 6 * (eO + eS + cr) < 16*k^2 + 2*k + 6*k*(L1 + V)
  have hgoal_iff : 6 * ((G.induce (O : Set (Fin m))).edgeFinset.card +
      (G.induce (S : Set (Fin m))).edgeFinset.card + ∑ u ∈ S, dO u) <
      16 * k * k + 2 * k + 6 * k * (L1 + V) →
      6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4) := by
    intro hlt
    rw [hpart, hk_def]
    have hm_eq : m = L1 + V := by omega
    have hrhs : (4 * n - 3) * (4 * n - 4) = 16 * k * k + 2 * k + 6 * k * (4 * n - 3) := by
      have : 4 * n - 3 = 8 * k + 1 := by omega
      have : 4 * n - 4 = 8 * k := by omega
      nlinarith
    have hadd : (L1 + V) + (4 * n - 3 - m) = 4 * n - 3 := by omega
    have hmul : 6 * k * (L1 + V) + 6 * k * (4 * n - 3 - m) = 6 * k * (4 * n - 3) := by
      rw [← Nat.mul_add, hadd]
    have hmul2 : 6 * (k * (4 * n - 3 - m)) = 6 * k * (4 * n - 3 - m) := by rw [mul_assoc]
    omega
  apply hgoal_iff
  -- Lift VZ to subsets of S
  have hremS : ∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce (S : Set (Fin m))) := by
    intro L' hL' hLo hsub
    have hset : (S : Set (Fin m)) = {v | v ∉ Set.range f1} := Set.ext (fun v => by simpa using hS_mem v)
    rw [hset] at hsub; exact hrem L' hL' hLo hsub
  have hvzS := vz_on_finset hvz_or hn ⟨k, hn_eq⟩ G S hremS
  -- Unpack checkFA_sound
  obtain ⟨⟨hany2, hany_sl, hany_vz⟩, hFA_all⟩ := checkFA_sound hn hFA_cert
  have hany2_k : 1 ≤ anyCF n k hi 2 := by rw [← hk_def]; exact hany2
  have hany_sl_k : ∀ m0, 2 ≤ m0 → m0 < Vlim → anyCF n k hi m0 * m0 ≤ anyCF n k hi (m0 + 1) * (m0 - 1) := by
    rw [← hk_def]; exact hany_sl
  have hany_vz_k : ∀ m0, n ≤ m0 → m0 ≤ Vlim → anyCF n k hi (m0 - 1) + k ≤ anyCF n k hi m0 := by
    rw [← hk_def]; exact hany_vz
  have hFA_all_k : ∀ t0, 3 ≤ t0 → t0 ≤ n - 1 →
      1 ≤ FATcf n k hi ts t0 2 ∧
      (∀ m0, 2 ≤ m0 → m0 < Vlim → FATcf n k hi ts t0 m0 * m0 ≤ FATcf n k hi ts t0 (m0 + 1) * (m0 - 1)) ∧
      (∀ m0, n ≤ m0 → m0 ≤ Vlim → FATcf n k hi ts t0 (m0 - 1) + k ≤ FATcf n k hi ts t0 m0) ∧
      (∀ m0, 2 ≤ m0 → m0 ≤ Vlim → FATcf n k hi ts t0 m0 ≤ FATcf n k hi ts (n - 1) m0 ∧
        FATcf n k hi ts t0 m0 ≤ k * (m0 - 1)) := by
    rw [← hk_def]; exact hFA_all
  have hany_bound : ∀ U : Finset (Fin m), U ⊆ S → U.card ≤ Vlim →
      (G.induce (U : Set (Fin m))).edgeFinset.card ≤ anyCF n k hi U.card :=
    lift_any_to_S hn_eq hk5 G S hind hvzS hany2_k hany_sl_k hany_vz_k
  -- Choose world: world = 2 iff L1 = 19 ∧ ∀ u ∈ S, dO u ≤ 7, else world = 1
  have hworld_ex := select_world ⟨k, hn_eq⟩ hOrd_cert G f1 hL1_ge (by omega) hL1_odd ha0_or hc1_or hp2_or
  obtain ⟨world, hworld_c, ha0_w, hc1_w, hp2_w, hchkW⟩ := hworld_ex
  set a0 := alphaCap n L1 world
  set a1 := alphaC1 n L1 world
  set ap := alphaP2 n L1 world
  change ∀ u ∈ S, dO u ≤ a0 at ha0_w
  change ∀ u ∈ S, ∀ v ∈ S, u ≠ v → min (dO u) (dO v) ≤ a1 at hc1_w
  change ∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
    u ≠ v → G.Adj u w → G.Adj w v → min (dO u) (dO v) ≤ ap at hp2_w
  have ha1_le_a0 : a1 ≤ a0 := by
    unfold a1 a0 alphaC1; dsimp only; split_ifs <;> omega
  have hap_le_a1 : ap ≤ a1 := by
    unfold ap a1 alphaP2; exact min_le_left _ _
  -- Unpack checkWorldL!
  unfold checkWorldL at hchkW
  -- Step 1: Check if checkCrudeL = true!
  by_cases hcrude : checkCrudeL n world L1 = true
  · have hVok := checkCrudeL_sound (k := k) (hi := hi) hk_def rfl hV_lo hV_hi hcrude
    have heS : (G.induce (S : Set (Fin m))).edgeFinset.card ≤ anyCF n k hi V := hany_bound S (Subset.refl S) hV_lim
    have hcr : ∑ u ∈ S, dO u ≤ if V = 0 then 0 else (V - 1) * a1 + a0 :=
      close_crude_sum S dO a1 a0 ha0_w hc1_w
    dsimp only [a0, a1] at hcr
    omega
  · -- Crude failed: both checkNoDFLYL and checkDFLYL are true!
    rw [if_neg hcrude] at hchkW
    have hnoOk : checkNoDFLYL n ts world L1 = true := by
      by_contra h
      have hf : checkNoDFLYL n ts world L1 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.not_false, ↓reduceIte] at hchkW; exact Bool.noConfusion hchkW
    simp only [hnoOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchkW
    -- Helper: lift block_cut_dfly_dichotomy(FATcf t) to subsets U ⊆ S (via G.induce S)!
    have hdich_t : ∀ (t : ℕ), 3 ≤ t → t ≤ n - 1 →
        (∀ H0 : Finset (Fin m), H0 ⊆ S → H0.card ≤ n - 1 → OddFinDP.IsWilliamsonSet G H0 → H0.card ≤ t) →
        ∀ U : Finset (Fin m), U ⊆ S →
          (G.induce (U : Set (Fin m))).edgeFinset.card ≤ FATcf n k hi ts t U.card ∨
          ∃ A B : Finset (Fin m), A ∪ B ⊆ U ∧ OddFinDP.IsAsymDFLYCore G ts A B ∧
            A.card ≤ hi ∧ B.card ≤ hi ∧
            (G.induce (U : Set (Fin m))).edgeFinset.card ≤ dfCF k hi A.card B.card U.card :=
      fun t ht3 htn hnoW =>
        lift_dich_to_S hn_eq hk5 hts ht3 htn G S hV_lim hind hvzS hany_bound hFA_all_k hnoW
    -- Helper: P2 edge-split degree-1 condition for ANY H ⊆ S with ∀ u ∈ H, ap < dO u
    have hP2_deg1 : ∀ H : Finset (Fin m), H ⊆ S → (∀ u ∈ H, ap < dO u) → ∀ w ∈ S, (H.filter (G.Adj w)).card ≤ 1 := by
      intro H hHS hHgt w hwS
      refine Finset.card_le_one.mpr (fun u hu v hv => ?_)
      by_contra huv
      have huH := (Finset.mem_filter.mp hu).1; have hvH := (Finset.mem_filter.mp hv).1
      have hmin := hp2_w u w v ((hS_mem u).mp (hHS huH)) ((hS_mem w).mp hwS) ((hS_mem v).mp (hHS hvH))
        huv (Finset.mem_filter.mp hu).2.symm (Finset.mem_filter.mp hv).2
      have := hHgt u huH; have := hHgt v hvH; omega
    -- NOW RUN THE 100% AIRTIGHT 3-CASE STRUCTURAL DICHOTOMY ON S!
    -- Step A: Find maximum Williamson subset H0 ⊆ S of size <= n - 1 (or t = 3 if none)
    have hW_ex : (∀ H0 : Finset (Fin m), H0 ⊆ S → H0.card ≤ n - 1 → OddFinDP.IsWilliamsonSet G H0 → H0.card ≤ 3) ∨
        (∃ H0 : Finset (Fin m), H0 ⊆ S ∧ 4 ≤ H0.card ∧ H0.card ≤ min V (n - 1) ∧ OddFinDP.IsWilliamsonSet G H0 ∧
          ∀ H1 : Finset (Fin m), H1 ⊆ S → H1.card ≤ n - 1 → OddFinDP.IsWilliamsonSet G H1 → H1.card ≤ H0.card) := by
      classical
      by_cases hne : (S.powerset.filter (fun H0 => H0.card ≤ n - 1 ∧ OddFinDP.IsWilliamsonSet G H0)).Nonempty
      · obtain ⟨H0, hH0m, hH0max⟩ := Finset.exists_max_image _ Finset.card hne
        have hH0p := Finset.mem_filter.mp hH0m
        have hH0S : H0 ⊆ S := Finset.mem_powerset.mp hH0p.1
        have hH0V : H0.card ≤ V := Finset.card_le_card hH0S
        right
        refine ⟨H0, hH0S, hH0p.2.2.1, le_min hH0V hH0p.2.1, hH0p.2.2, fun H1 hH1S hH1n hH1w => ?_⟩
        exact hH0max H1 (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH1S, hH1n, hH1w⟩)
      · left
        intro H0 hH0S hH0n hH0w
        exfalso
        exact hne ⟨H0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH0S, hH0n, hH0w⟩⟩
    -- Helper: if e(S) <= k*(V-1) and crude FA_full passes at V, done immediately!
    have hno_crude : ∀ (_ : (G.induce (S : Set (Fin m))).edgeFinset.card ≤ k * (V - 1)),
        6 * (eOClean n L1 + k * (V - 1) + (if V = 0 then 0 else (V - 1) * a1 + a0)) < 16 * k * k + 2 * k + 6 * k * (L1 + V) →
        6 * ((G.induce (O : Set (Fin m))).edgeFinset.card +
             (G.induce (S : Set (Fin m))).edgeFinset.card + ∑ u ∈ S, dO u) <
          16 * k * k + 2 * k + 6 * k * (L1 + V) := by
      intro heS h1
      have hcr : ∑ u ∈ S, dO u ≤ if V = 0 then 0 else (V - 1) * a1 + a0 :=
        close_crude_sum S dO a1 a0 ha0_w hc1_w
      omega
    -- Now dispatch W_ex: either t = 3 (no Williamson) or t = H0.card >= 4!
    let Hall := S.filter (fun u => ap < dO u)
    have hHall_sub : Hall ⊆ S := Finset.filter_subset _ S
    have hHall_card : (S \ Hall).card = V - Hall.card := by
      have := Finset.card_sdiff_add_card_eq_card hHall_sub; omega
    have hspHall := OddFinDP.edge_split_Hbig G hHall_sub (hP2_deg1 Hall hHall_sub (fun u hu => (Finset.mem_filter.mp hu).2))
    have hspHall1 : (G.induce (S : Set (Fin m))).edgeFinset.card ≤
        (G.induce ((S \ Hall : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + (V - Hall.card) + Hall.card / 2 :=
      hspHall.1
    rcases hW_ex with hnoW3 | ⟨H0, hH0S, ht4, ht_le, hH0w, hnoWt⟩
    · -- t = 3!
      rcases hdich_t 3 (le_refl 3) (by omega) hnoW3 S (Subset.refl S) with heS_FA | ⟨A, B, hABS, hcore, hAhi, hBhi, heS_df⟩
      · -- e(S) <= FATcf 3 V! Check if S \ Hall <= FATcf 3 (V - Hall.card)
        change (G.induce (S : Set (Fin m))).edgeFinset.card ≤ FATcf n k hi ts 3 V at heS_FA
        by_cases hsub_le : (G.induce ((S \ Hall : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ FATcf n k hi ts 3 (V - Hall.card)
        · -- Case 2 (t = 3): NO-DFLY!
          have hh_le_V : Hall.card ≤ V := Finset.card_le_card hHall_sub
          rcases checkNoDFLYL_sound (k := k) (hi := hi) hk_def rfl hV_lo hV_hi hnoOk with hcf | ⟨h3all, _⟩
          · have hkm1 : FATcf n k hi ts 3 V ≤ k * (V - 1) := by
              by_cases hV1 : V ≤ 1; · unfold FATcf; rw [if_pos hV1]; exact Nat.zero_le _
              · exact ((hFA_all_k 3 (le_refl 3) (by omega)).2.2.2 V (by omega) hV_lim).2
            exact hno_crude (le_trans heS_FA hkm1) hcf
          · have h3ok := h3all Hall.card hh_le_V
            clear h3all hnoOk
            change 6 * (eOClean n L1 + min (FATcf n k hi ts 3 V) (FATcf n k hi ts 3 (V - Hall.card) + (V - Hall.card) + Hall.card / 2) +
              (if Hall.card = 0 then V * ap else (V - Hall.card) * ap + (Hall.card - 1) * a1 + a0)) <
              16 * k * k + 2 * k + 6 * k * (L1 + V) at h3ok
            have heS_min : (G.induce (S : Set (Fin m))).edgeFinset.card ≤
                min (FATcf n k hi ts 3 V) (FATcf n k hi ts 3 (V - Hall.card) + (V - Hall.card) + Hall.card / 2) :=
              le_min heS_FA (le_trans hspHall1 (Nat.add_le_add_right (Nat.add_le_add_right hsub_le _) _))
            have hcrS := cross_sum_split dO S ap a1 a0 hap_le_a1 ha1_le_a0 ha0_w hc1_w
            dsimp only at hcrS
            have hHall_def : (S.filter (fun u => ap < dO u)).card = Hall.card := rfl
            rw [hHall_def] at hcrS
            have hcr_le : ∑ u ∈ S, dO u ≤ if Hall.card = 0 then V * ap else (V - Hall.card) * ap + (Hall.card - 1) * a1 + a0 := by
              split_ifs with hh0
              · exact hcrS.1 hh0
              · exact hcrS.2.1 (by omega)
            omega
        · -- Case 3 (t = 3): S \ Hall > FATcf 3 (V - Hall.card) => Hall.card >= 1, core (A, B) in S \ Hall!
          clear hnoOk
          push Not at hsub_le
          have hh_pos : 0 < Hall.card := by
            by_contra h0; push Not at h0
            have hHe : Hall = ∅ := Finset.card_eq_zero.mp (by omega)
            have hSeq : S \ Hall = S := by simp [hHe]
            rw [hSeq, show Hall.card = 0 by omega, Nat.sub_zero] at hsub_le; omega
          rcases hdich_t 3 (le_refl 3) (by omega) hnoW3 (S \ Hall) Finset.sdiff_subset with hle | ⟨A, B, hABsub, hcore, hAhi, hBhi, heSub_df⟩
          · rw [hHall_card] at hle; omega
          · rw [hHall_card] at heSub_df
            have hallAB_ap : ∀ u ∈ A ∪ B, dO u ≤ ap := fun u hu => by
              have huSH := hABsub hu
              have huS := (Finset.mem_sdiff.mp huSH).1
              have hunH := (Finset.mem_sdiff.mp huSH).2
              by_contra hgt; push Not at hgt
              exact hunH (Finset.mem_filter.mpr ⟨huS, hgt⟩)
            have hV3 : 3 ≤ V := by
              have := Finset.card_le_card hABsub; rw [Finset.card_union_of_disjoint hcore.1] at this
              have := hcore.2.1; omega
            exact close_dfly_branch hn hn_eq hk5 hts hm_lo hm_hi G hind hno f1 hL1_ge hL1_odd hf1 hmin1
              heO_or hdfly_or hany_bound hFA_all_k ha0_w hc1_w hp2_w hchkW
              A B (Finset.Subset.trans hABsub Finset.sdiff_subset) hcore hAhi hBhi
              (Or.inr ⟨3, le_refl 3, le_min hV3 (by omega), hallAB_ap, hh_pos, heS_FA, heSub_df, lt_of_lt_of_le hsub_le heSub_df⟩)
      · -- Case 1: core (A, B) in S!
        exact close_dfly_branch hn hn_eq hk5 hts hm_lo hm_hi G hind hno f1 hL1_ge hL1_odd hf1 hmin1
          heO_or hdfly_or hany_bound hFA_all_k ha0_w hc1_w hp2_w hchkW A B hABS hcore hAhi hBhi (Or.inl heS_df)
    · -- t = H0.card >= 4!
      set t := H0.card
      have ht3 : 3 ≤ t := le_trans (by decide) ht4
      have htn : t ≤ n - 1 := le_trans ht_le (min_le_right _ _)
      rcases hdich_t t ht3 htn hnoWt S (Subset.refl S) with heS_FA | ⟨A, B, hABS, hcore, hAhi, hBhi, heS_df⟩
      · -- e(S) <= FATcf t V! Check if S \ Hall <= FATcf t (V - Hall.card)
        change (G.induce (S : Set (Fin m))).edgeFinset.card ≤ FATcf n k hi ts t V at heS_FA
        by_cases hsub_le : (G.induce ((S \ Hall : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ FATcf n k hi ts t (V - Hall.card)
        · -- Case 2 (t >= 4): NO-DFLY with Williamson witness H0!
          have ht_min : t ≤ min V (2 * k) := by rw [hn_eq, Nat.add_sub_cancel] at ht_le; exact ht_le
          rcases checkNoDFLYL_sound (k := k) (hi := hi) hk_def rfl hV_lo hV_hi hnoOk with hcf | ⟨_, htall⟩
          · have hkm1 : FATcf n k hi ts t V ≤ k * (V - 1) := by
              by_cases hV1 : V ≤ 1; · unfold FATcf; rw [if_pos hV1]; exact Nat.zero_le _
              · exact ((hFA_all_k t ht3 htn).2.2.2 V (by omega) hV_lim).2
            exact hno_crude (le_trans heS_FA hkm1) hcf
          · have ht_ok := htall t ht4 ht_min
            clear htall hnoOk
            exact close_no_dfly_t4 hn hn_eq ht4 htn G f1 hL1_ge hL1_odd hf1 hmin1 hwill_or S H0 hH0S rfl
              hS_mem hH0w hV_lim (hFA_all_k t ht3 htn).2.1 heO_or ha0_w hc1_w hp2_w heS_FA hsub_le hspHall1 ht_ok
        · -- Case 3 (t >= 4): S \ Hall > FATcf t (V - Hall.card) => Hall.card >= 1, core (A, B) in S \ Hall!
          clear hnoOk
          push Not at hsub_le
          have hh_pos : 0 < Hall.card := by
            by_contra h0; push Not at h0
            have hHe : Hall = ∅ := Finset.card_eq_zero.mp (by omega)
            have hSeq : S \ Hall = S := by simp [hHe]
            rw [hSeq, show Hall.card = 0 by omega, Nat.sub_zero] at hsub_le; omega
          rcases hdich_t t ht3 htn hnoWt (S \ Hall) Finset.sdiff_subset with hle | ⟨A, B, hABsub, hcore, hAhi, hBhi, heSub_df⟩
          · rw [hHall_card] at hle; omega
          · rw [hHall_card] at heSub_df
            have hallAB_ap : ∀ u ∈ A ∪ B, dO u ≤ ap := fun u hu => by
              have huSH := hABsub hu
              have huS := (Finset.mem_sdiff.mp huSH).1
              have hunH := (Finset.mem_sdiff.mp huSH).2
              by_contra hgt; push Not at hgt
              exact hunH (Finset.mem_filter.mpr ⟨huS, hgt⟩)
            exact close_dfly_branch hn hn_eq hk5 hts hm_lo hm_hi G hind hno f1 hL1_ge hL1_odd hf1 hmin1
              heO_or hdfly_or hany_bound hFA_all_k ha0_w hc1_w hp2_w hchkW
              A B (Finset.Subset.trans hABsub Finset.sdiff_subset) hcore hAhi hBhi
              (Or.inr ⟨t, ht3, ht_le, hallAB_ap, hh_pos, heS_FA, heSub_df, lt_of_lt_of_le hsub_le heSub_df⟩)
      · -- Case 1: core (A, B) in S!
        exact close_dfly_branch hn hn_eq hk5 hts hm_lo hm_hi G hind hno f1 hL1_ge hL1_odd hf1 hmin1
          heO_or hdfly_or hany_bound hFA_all_k ha0_w hc1_w hp2_w hchkW A B hABS hcore hAhi hBhi (Or.inl heS_df)

end OddTinyClosure

private theorem cert_FA_31 : OddTinyClosure.checkFA 31 7 = true := by decide
private theorem cert_cr_31 : OddTinyClosure.allRange 6 39 (fun j => OddTinyClosure.checkCrudeL 31 1 (31 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_31_1_33_c0 : OddTinyClosure.allRange 30 44 (OddTinyClosure.checkNoDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_nd_31_1_33_c1 : OddTinyClosure.allRange 74 7 (OddTinyClosure.checkNoDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_nd_31_1_33_c2 : OddTinyClosure.allRange 81 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_nd_31_1_33_c3 : OddTinyClosure.allRange 82 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_nd_31_1_33_c4 : OddTinyClosure.allRange 83 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_nd_31_1_33_c5 : OddTinyClosure.allRange 84 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_nd_31_1_33_c6 : OddTinyClosure.allRange 85 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_nd_31_1_33_c7 : OddTinyClosure.allRange 86 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_nd_31_1_33_c8 : OddTinyClosure.allRange 87 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_nd_31_1_33_c9 : OddTinyClosure.allRange 88 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_nd_31_1_33 : OddTinyClosure.checkNoDFLYL 31 7 1 33 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 59) rfl rfl (OddTinyClosure.allRange_append_eq (len := 58) rfl rfl (OddTinyClosure.allRange_append_eq (len := 57) rfl rfl (OddTinyClosure.allRange_append_eq (len := 56) rfl rfl (OddTinyClosure.allRange_append_eq (len := 55) rfl rfl (OddTinyClosure.allRange_append_eq (len := 54) rfl rfl (OddTinyClosure.allRange_append_eq (len := 53) rfl rfl (OddTinyClosure.allRange_append_eq (len := 52) rfl rfl (OddTinyClosure.allRange_append_eq (len := 51) rfl rfl (cert_nd_31_1_33_c0) cert_nd_31_1_33_c1) cert_nd_31_1_33_c2) cert_nd_31_1_33_c3) cert_nd_31_1_33_c4) cert_nd_31_1_33_c5) cert_nd_31_1_33_c6) cert_nd_31_1_33_c7) cert_nd_31_1_33_c8) cert_nd_31_1_33_c9)
private theorem cert_df_31_1_33_c0_b0 : OddTinyClosure.allRange 7 2 (OddTinyClosure.checkDFLYLAtB 31 7 1 33 7) = true := by decide
private theorem cert_df_31_1_33_c0_b1 : OddTinyClosure.allRange 9 38 (OddTinyClosure.checkDFLYLAtB 31 7 1 33 7) = true := by decide
private theorem cert_df_31_1_33_c0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 31 7 1 33) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 40) rfl rfl (cert_df_31_1_33_c0_b0) cert_df_31_1_33_c0_b1))
private theorem cert_df_31_1_33_c1 : OddTinyClosure.allRange 8 26 (OddTinyClosure.checkDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_df_31_1_33_c2 : OddTinyClosure.allRange 34 11 (OddTinyClosure.checkDFLYLAt 31 7 1 33) = true := by decide
private theorem cert_df_31_1_33 : OddTinyClosure.checkDFLYL 31 7 1 33 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 38) rfl rfl (OddTinyClosure.allRange_append_eq (len := 27) rfl rfl (cert_df_31_1_33_c0) cert_df_31_1_33_c1) cert_df_31_1_33_c2)
private theorem cert_w_31_1_33 : OddTinyClosure.checkWorldL 31 7 1 33 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_31_1_33 cert_df_31_1_33
private theorem cert_nd_31_1_35_c0 : OddTinyClosure.allRange 28 47 (OddTinyClosure.checkNoDFLYLAt 31 7 1 35) = true := by decide
private theorem cert_nd_31_1_35_c1 : OddTinyClosure.allRange 75 7 (OddTinyClosure.checkNoDFLYLAt 31 7 1 35) = true := by decide
private theorem cert_nd_31_1_35_c2 : OddTinyClosure.allRange 82 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 35) = true := by decide
private theorem cert_nd_31_1_35_c3 : OddTinyClosure.allRange 83 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 35) = true := by decide
private theorem cert_nd_31_1_35_c4 : OddTinyClosure.allRange 84 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 35) = true := by decide
private theorem cert_nd_31_1_35_c5 : OddTinyClosure.allRange 85 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 35) = true := by decide
private theorem cert_nd_31_1_35_c6 : OddTinyClosure.allRange 86 1 (OddTinyClosure.checkNoDFLYLAt 31 7 1 35) = true := by decide
private theorem cert_nd_31_1_35 : OddTinyClosure.checkNoDFLYL 31 7 1 35 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 59) rfl rfl (OddTinyClosure.allRange_append_eq (len := 58) rfl rfl (OddTinyClosure.allRange_append_eq (len := 57) rfl rfl (OddTinyClosure.allRange_append_eq (len := 56) rfl rfl (OddTinyClosure.allRange_append_eq (len := 55) rfl rfl (OddTinyClosure.allRange_append_eq (len := 54) rfl rfl (cert_nd_31_1_35_c0) cert_nd_31_1_35_c1) cert_nd_31_1_35_c2) cert_nd_31_1_35_c3) cert_nd_31_1_35_c4) cert_nd_31_1_35_c5) cert_nd_31_1_35_c6)
private theorem cert_df_31_1_35_c0 : OddTinyClosure.allRange 7 24 (OddTinyClosure.checkDFLYLAt 31 7 1 35) = true := by decide
private theorem cert_df_31_1_35_c1 : OddTinyClosure.allRange 31 13 (OddTinyClosure.checkDFLYLAt 31 7 1 35) = true := by decide
private theorem cert_df_31_1_35 : OddTinyClosure.checkDFLYL 31 7 1 35 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 37) rfl rfl (cert_df_31_1_35_c0) cert_df_31_1_35_c1)
private theorem cert_w_31_1_35 : OddTinyClosure.checkWorldL 31 7 1 35 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_31_1_35 cert_df_31_1_35
private theorem cert_nd_31_1_37 : OddTinyClosure.checkNoDFLYL 31 7 1 37 = true := by decide
private theorem cert_df_31_1_37 : OddTinyClosure.checkDFLYL 31 7 1 37 = true := by decide
private theorem cert_w_31_1_37 : OddTinyClosure.checkWorldL 31 7 1 37 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_31_1_37 cert_df_31_1_37
private theorem cert_nd_31_1_39 : OddTinyClosure.checkNoDFLYL 31 7 1 39 = true := by decide
private theorem cert_df_31_1_39 : OddTinyClosure.checkDFLYL 31 7 1 39 = true := by decide
private theorem cert_w_31_1_39 : OddTinyClosure.checkWorldL 31 7 1 39 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_31_1_39 cert_df_31_1_39
private theorem cert_nd_31_1_41 : OddTinyClosure.checkNoDFLYL 31 7 1 41 = true := by decide
private theorem cert_df_31_1_41 : OddTinyClosure.checkDFLYL 31 7 1 41 = true := by decide
private theorem cert_w_31_1_41 : OddTinyClosure.checkWorldL 31 7 1 41 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_31_1_41 cert_df_31_1_41
private theorem cert_nd_31_1_43 : OddTinyClosure.checkNoDFLYL 31 7 1 43 = true := by decide
private theorem cert_df_31_1_43 : OddTinyClosure.checkDFLYL 31 7 1 43 = true := by decide
private theorem cert_w_31_1_43 : OddTinyClosure.checkWorldL 31 7 1 43 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_31_1_43 cert_df_31_1_43
private theorem cert_Ord_31 : OddTinyClosure.checkOrder 31 7 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 45) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 45) rfl rfl (by rw [show 31 + 2 + 2 * 0 = 33 from rfl]; exact cert_w_31_1_33) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 44) rfl rfl (by rw [show 31 + 2 + 2 * 1 = 35 from rfl]; exact cert_w_31_1_35) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 43) rfl rfl (by rw [show 31 + 2 + 2 * 2 = 37 from rfl]; exact cert_w_31_1_37) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 42) rfl rfl (by rw [show 31 + 2 + 2 * 3 = 39 from rfl]; exact cert_w_31_1_39) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 41) rfl rfl (by rw [show 31 + 2 + 2 * 4 = 41 from rfl]; exact cert_w_31_1_41) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 40) rfl rfl (by rw [show 31 + 2 + 2 * 5 = 43 from rfl]; exact cert_w_31_1_43) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_31))))))) (by rw [if_neg (by omega)])

private theorem cert_FA_33 : OddTinyClosure.checkFA 33 7 = true := by decide
private theorem cert_cr_33 : OddTinyClosure.allRange 6 42 (fun j => OddTinyClosure.checkCrudeL 33 1 (33 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_33_1_35_c0 : OddTinyClosure.allRange 32 49 (OddTinyClosure.checkNoDFLYLAt 33 7 1 35) = true := by decide
private theorem cert_nd_33_1_35_c1 : OddTinyClosure.allRange 81 6 (OddTinyClosure.checkNoDFLYLAt 33 7 1 35) = true := by decide
private theorem cert_nd_33_1_35_c2 : OddTinyClosure.allRange 87 5 (OddTinyClosure.checkNoDFLYLAt 33 7 1 35) = true := by decide
private theorem cert_nd_33_1_35_c3 : OddTinyClosure.allRange 92 1 (OddTinyClosure.checkNoDFLYLAt 33 7 1 35) = true := by decide
private theorem cert_nd_33_1_35_c4 : OddTinyClosure.allRange 93 1 (OddTinyClosure.checkNoDFLYLAt 33 7 1 35) = true := by decide
private theorem cert_nd_33_1_35_c5 : OddTinyClosure.allRange 94 1 (OddTinyClosure.checkNoDFLYLAt 33 7 1 35) = true := by decide
private theorem cert_nd_33_1_35 : OddTinyClosure.checkNoDFLYL 33 7 1 35 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 63) rfl rfl (OddTinyClosure.allRange_append_eq (len := 62) rfl rfl (OddTinyClosure.allRange_append_eq (len := 61) rfl rfl (OddTinyClosure.allRange_append_eq (len := 60) rfl rfl (OddTinyClosure.allRange_append_eq (len := 55) rfl rfl (cert_nd_33_1_35_c0) cert_nd_33_1_35_c1) cert_nd_33_1_35_c2) cert_nd_33_1_35_c3) cert_nd_33_1_35_c4) cert_nd_33_1_35_c5)
private theorem cert_df_33_1_35_c0 : OddTinyClosure.allRange 7 19 (OddTinyClosure.checkDFLYLAt 33 7 1 35) = true := by decide
private theorem cert_df_33_1_35_c1 : OddTinyClosure.allRange 26 22 (OddTinyClosure.checkDFLYLAt 33 7 1 35) = true := by decide
private theorem cert_df_33_1_35 : OddTinyClosure.checkDFLYL 33 7 1 35 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 41) rfl rfl (cert_df_33_1_35_c0) cert_df_33_1_35_c1)
private theorem cert_w_33_1_35 : OddTinyClosure.checkWorldL 33 7 1 35 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_33_1_35 cert_df_33_1_35
private theorem cert_nd_33_1_37_c0 : OddTinyClosure.allRange 30 53 (OddTinyClosure.checkNoDFLYLAt 33 7 1 37) = true := by decide
private theorem cert_nd_33_1_37_c1 : OddTinyClosure.allRange 83 6 (OddTinyClosure.checkNoDFLYLAt 33 7 1 37) = true := by decide
private theorem cert_nd_33_1_37_c2 : OddTinyClosure.allRange 89 4 (OddTinyClosure.checkNoDFLYLAt 33 7 1 37) = true := by decide
private theorem cert_nd_33_1_37 : OddTinyClosure.checkNoDFLYL 33 7 1 37 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 63) rfl rfl (OddTinyClosure.allRange_append_eq (len := 59) rfl rfl (cert_nd_33_1_37_c0) cert_nd_33_1_37_c1) cert_nd_33_1_37_c2)
private theorem cert_df_33_1_37 : OddTinyClosure.checkDFLYL 33 7 1 37 = true := by decide
private theorem cert_w_33_1_37 : OddTinyClosure.checkWorldL 33 7 1 37 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_33_1_37 cert_df_33_1_37
private theorem cert_nd_33_1_39_c0 : OddTinyClosure.allRange 28 62 (OddTinyClosure.checkNoDFLYLAt 33 7 1 39) = true := by decide
private theorem cert_nd_33_1_39_c1 : OddTinyClosure.allRange 90 1 (OddTinyClosure.checkNoDFLYLAt 33 7 1 39) = true := by decide
private theorem cert_nd_33_1_39 : OddTinyClosure.checkNoDFLYL 33 7 1 39 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 63) rfl rfl (cert_nd_33_1_39_c0) cert_nd_33_1_39_c1)
private theorem cert_df_33_1_39 : OddTinyClosure.checkDFLYL 33 7 1 39 = true := by decide
private theorem cert_w_33_1_39 : OddTinyClosure.checkWorldL 33 7 1 39 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_33_1_39 cert_df_33_1_39
private theorem cert_nd_33_1_41 : OddTinyClosure.checkNoDFLYL 33 7 1 41 = true := by decide
private theorem cert_df_33_1_41 : OddTinyClosure.checkDFLYL 33 7 1 41 = true := by decide
private theorem cert_w_33_1_41 : OddTinyClosure.checkWorldL 33 7 1 41 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_33_1_41 cert_df_33_1_41
private theorem cert_nd_33_1_43 : OddTinyClosure.checkNoDFLYL 33 7 1 43 = true := by decide
private theorem cert_df_33_1_43 : OddTinyClosure.checkDFLYL 33 7 1 43 = true := by decide
private theorem cert_w_33_1_43 : OddTinyClosure.checkWorldL 33 7 1 43 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_33_1_43 cert_df_33_1_43
private theorem cert_nd_33_1_45 : OddTinyClosure.checkNoDFLYL 33 7 1 45 = true := by decide
private theorem cert_df_33_1_45 : OddTinyClosure.checkDFLYL 33 7 1 45 = true := by decide
private theorem cert_w_33_1_45 : OddTinyClosure.checkWorldL 33 7 1 45 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_33_1_45 cert_df_33_1_45
private theorem cert_Ord_33 : OddTinyClosure.checkOrder 33 7 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 48) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 48) rfl rfl (by rw [show 33 + 2 + 2 * 0 = 35 from rfl]; exact cert_w_33_1_35) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 47) rfl rfl (by rw [show 33 + 2 + 2 * 1 = 37 from rfl]; exact cert_w_33_1_37) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 46) rfl rfl (by rw [show 33 + 2 + 2 * 2 = 39 from rfl]; exact cert_w_33_1_39) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 45) rfl rfl (by rw [show 33 + 2 + 2 * 3 = 41 from rfl]; exact cert_w_33_1_41) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 44) rfl rfl (by rw [show 33 + 2 + 2 * 4 = 43 from rfl]; exact cert_w_33_1_43) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 43) rfl rfl (by rw [show 33 + 2 + 2 * 5 = 45 from rfl]; exact cert_w_33_1_45) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_33))))))) (by rw [if_neg (by omega)])

private theorem cert_FA_35 : OddTinyClosure.checkFA 35 6 = true := by decide
private theorem cert_cr_35 : OddTinyClosure.allRange 6 45 (fun j => OddTinyClosure.checkCrudeL 35 1 (35 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_35_1_37_c0 : OddTinyClosure.allRange 34 52 (OddTinyClosure.checkNoDFLYLAt 35 6 1 37) = true := by decide
private theorem cert_nd_35_1_37_c1 : OddTinyClosure.allRange 86 6 (OddTinyClosure.checkNoDFLYLAt 35 6 1 37) = true := by decide
private theorem cert_nd_35_1_37_c2 : OddTinyClosure.allRange 92 5 (OddTinyClosure.checkNoDFLYLAt 35 6 1 37) = true := by decide
private theorem cert_nd_35_1_37_c3 : OddTinyClosure.allRange 97 1 (OddTinyClosure.checkNoDFLYLAt 35 6 1 37) = true := by decide
private theorem cert_nd_35_1_37_c4 : OddTinyClosure.allRange 98 1 (OddTinyClosure.checkNoDFLYLAt 35 6 1 37) = true := by decide
private theorem cert_nd_35_1_37_c5 : OddTinyClosure.allRange 99 1 (OddTinyClosure.checkNoDFLYLAt 35 6 1 37) = true := by decide
private theorem cert_nd_35_1_37_c6 : OddTinyClosure.allRange 100 1 (OddTinyClosure.checkNoDFLYLAt 35 6 1 37) = true := by decide
private theorem cert_nd_35_1_37 : OddTinyClosure.checkNoDFLYL 35 6 1 37 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 67) rfl rfl (OddTinyClosure.allRange_append_eq (len := 66) rfl rfl (OddTinyClosure.allRange_append_eq (len := 65) rfl rfl (OddTinyClosure.allRange_append_eq (len := 64) rfl rfl (OddTinyClosure.allRange_append_eq (len := 63) rfl rfl (OddTinyClosure.allRange_append_eq (len := 58) rfl rfl (cert_nd_35_1_37_c0) cert_nd_35_1_37_c1) cert_nd_35_1_37_c2) cert_nd_35_1_37_c3) cert_nd_35_1_37_c4) cert_nd_35_1_37_c5) cert_nd_35_1_37_c6)
private theorem cert_df_35_1_37_c0_b0 : OddTinyClosure.allRange 6 1 (OddTinyClosure.checkDFLYLAtB 35 6 1 37 6) = true := by decide
private theorem cert_df_35_1_37_c0_b1 : OddTinyClosure.allRange 7 2 (OddTinyClosure.checkDFLYLAtB 35 6 1 37 6) = true := by decide
private theorem cert_df_35_1_37_c0_b2 : OddTinyClosure.allRange 9 44 (OddTinyClosure.checkDFLYLAtB 35 6 1 37 6) = true := by decide
private theorem cert_df_35_1_37_c0 : OddTinyClosure.allRange 6 1 (OddTinyClosure.checkDFLYLAt 35 6 1 37) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 47) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (cert_df_35_1_37_c0_b0) cert_df_35_1_37_c0_b1) cert_df_35_1_37_c0_b2))
private theorem cert_df_35_1_37_c1 : OddTinyClosure.allRange 7 5 (OddTinyClosure.checkDFLYLAt 35 6 1 37) = true := by decide
private theorem cert_df_35_1_37_c2 : OddTinyClosure.allRange 12 39 (OddTinyClosure.checkDFLYLAt 35 6 1 37) = true := by decide
private theorem cert_df_35_1_37 : OddTinyClosure.checkDFLYL 35 6 1 37 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 45) rfl rfl (OddTinyClosure.allRange_append_eq (len := 6) rfl rfl (cert_df_35_1_37_c0) cert_df_35_1_37_c1) cert_df_35_1_37_c2)
private theorem cert_w_35_1_37 : OddTinyClosure.checkWorldL 35 6 1 37 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_35_1_37 cert_df_35_1_37
private theorem cert_nd_35_1_39_c0 : OddTinyClosure.allRange 32 56 (OddTinyClosure.checkNoDFLYLAt 35 6 1 39) = true := by decide
private theorem cert_nd_35_1_39_c1 : OddTinyClosure.allRange 88 6 (OddTinyClosure.checkNoDFLYLAt 35 6 1 39) = true := by decide
private theorem cert_nd_35_1_39_c2 : OddTinyClosure.allRange 94 5 (OddTinyClosure.checkNoDFLYLAt 35 6 1 39) = true := by decide
private theorem cert_nd_35_1_39 : OddTinyClosure.checkNoDFLYL 35 6 1 39 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 67) rfl rfl (OddTinyClosure.allRange_append_eq (len := 62) rfl rfl (cert_nd_35_1_39_c0) cert_nd_35_1_39_c1) cert_nd_35_1_39_c2)
private theorem cert_df_35_1_39_c0 : OddTinyClosure.allRange 6 1 (OddTinyClosure.checkDFLYLAt 35 6 1 39) = true := by decide
private theorem cert_df_35_1_39_c1 : OddTinyClosure.allRange 7 30 (OddTinyClosure.checkDFLYLAt 35 6 1 39) = true := by decide
private theorem cert_df_35_1_39_c2 : OddTinyClosure.allRange 37 13 (OddTinyClosure.checkDFLYLAt 35 6 1 39) = true := by decide
private theorem cert_df_35_1_39 : OddTinyClosure.checkDFLYL 35 6 1 39 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 44) rfl rfl (OddTinyClosure.allRange_append_eq (len := 31) rfl rfl (cert_df_35_1_39_c0) cert_df_35_1_39_c1) cert_df_35_1_39_c2)
private theorem cert_w_35_1_39 : OddTinyClosure.checkWorldL 35 6 1 39 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_35_1_39 cert_df_35_1_39
private theorem cert_nd_35_1_41 : OddTinyClosure.checkNoDFLYL 35 6 1 41 = true := by decide
private theorem cert_df_35_1_41_c0 : OddTinyClosure.allRange 6 40 (OddTinyClosure.checkDFLYLAt 35 6 1 41) = true := by decide
private theorem cert_df_35_1_41_c1 : OddTinyClosure.allRange 46 3 (OddTinyClosure.checkDFLYLAt 35 6 1 41) = true := by decide
private theorem cert_df_35_1_41 : OddTinyClosure.checkDFLYL 35 6 1 41 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 43) rfl rfl (cert_df_35_1_41_c0) cert_df_35_1_41_c1)
private theorem cert_w_35_1_41 : OddTinyClosure.checkWorldL 35 6 1 41 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_35_1_41 cert_df_35_1_41
private theorem cert_nd_35_1_43 : OddTinyClosure.checkNoDFLYL 35 6 1 43 = true := by decide
private theorem cert_df_35_1_43 : OddTinyClosure.checkDFLYL 35 6 1 43 = true := by decide
private theorem cert_w_35_1_43 : OddTinyClosure.checkWorldL 35 6 1 43 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_35_1_43 cert_df_35_1_43
private theorem cert_nd_35_1_45 : OddTinyClosure.checkNoDFLYL 35 6 1 45 = true := by decide
private theorem cert_df_35_1_45 : OddTinyClosure.checkDFLYL 35 6 1 45 = true := by decide
private theorem cert_w_35_1_45 : OddTinyClosure.checkWorldL 35 6 1 45 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_35_1_45 cert_df_35_1_45
private theorem cert_nd_35_1_47 : OddTinyClosure.checkNoDFLYL 35 6 1 47 = true := by decide
private theorem cert_df_35_1_47 : OddTinyClosure.checkDFLYL 35 6 1 47 = true := by decide
private theorem cert_w_35_1_47 : OddTinyClosure.checkWorldL 35 6 1 47 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_35_1_47 cert_df_35_1_47
private theorem cert_Ord_35 : OddTinyClosure.checkOrder 35 6 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 51) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 51) rfl rfl (by rw [show 35 + 2 + 2 * 0 = 37 from rfl]; exact cert_w_35_1_37) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 50) rfl rfl (by rw [show 35 + 2 + 2 * 1 = 39 from rfl]; exact cert_w_35_1_39) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 49) rfl rfl (by rw [show 35 + 2 + 2 * 2 = 41 from rfl]; exact cert_w_35_1_41) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 48) rfl rfl (by rw [show 35 + 2 + 2 * 3 = 43 from rfl]; exact cert_w_35_1_43) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 47) rfl rfl (by rw [show 35 + 2 + 2 * 4 = 45 from rfl]; exact cert_w_35_1_45) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 46) rfl rfl (by rw [show 35 + 2 + 2 * 5 = 47 from rfl]; exact cert_w_35_1_47) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_35))))))) (by rw [if_neg (by omega)])

private theorem cert_FA_37 : OddTinyClosure.checkFA 37 7 = true := by decide
private theorem cert_cr_37 : OddTinyClosure.allRange 7 47 (fun j => OddTinyClosure.checkCrudeL 37 1 (37 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_37_1_39_c0 : OddTinyClosure.allRange 36 53 (OddTinyClosure.checkNoDFLYLAt 37 7 1 39) = true := by decide
private theorem cert_nd_37_1_39_c1 : OddTinyClosure.allRange 89 5 (OddTinyClosure.checkNoDFLYLAt 37 7 1 39) = true := by decide
private theorem cert_nd_37_1_39_c2 : OddTinyClosure.allRange 94 5 (OddTinyClosure.checkNoDFLYLAt 37 7 1 39) = true := by decide
private theorem cert_nd_37_1_39_c3 : OddTinyClosure.allRange 99 3 (OddTinyClosure.checkNoDFLYLAt 37 7 1 39) = true := by decide
private theorem cert_nd_37_1_39_c4 : OddTinyClosure.allRange 102 1 (OddTinyClosure.checkNoDFLYLAt 37 7 1 39) = true := by decide
private theorem cert_nd_37_1_39_c5 : OddTinyClosure.allRange 103 1 (OddTinyClosure.checkNoDFLYLAt 37 7 1 39) = true := by decide
private theorem cert_nd_37_1_39_c6 : OddTinyClosure.allRange 104 1 (OddTinyClosure.checkNoDFLYLAt 37 7 1 39) = true := by decide
private theorem cert_nd_37_1_39_c7 : OddTinyClosure.allRange 105 1 (OddTinyClosure.checkNoDFLYLAt 37 7 1 39) = true := by decide
private theorem cert_nd_37_1_39_c8 : OddTinyClosure.allRange 106 1 (OddTinyClosure.checkNoDFLYLAt 37 7 1 39) = true := by decide
private theorem cert_nd_37_1_39 : OddTinyClosure.checkNoDFLYL 37 7 1 39 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 71) rfl rfl (OddTinyClosure.allRange_append_eq (len := 70) rfl rfl (OddTinyClosure.allRange_append_eq (len := 69) rfl rfl (OddTinyClosure.allRange_append_eq (len := 68) rfl rfl (OddTinyClosure.allRange_append_eq (len := 67) rfl rfl (OddTinyClosure.allRange_append_eq (len := 66) rfl rfl (OddTinyClosure.allRange_append_eq (len := 63) rfl rfl (OddTinyClosure.allRange_append_eq (len := 58) rfl rfl (cert_nd_37_1_39_c0) cert_nd_37_1_39_c1) cert_nd_37_1_39_c2) cert_nd_37_1_39_c3) cert_nd_37_1_39_c4) cert_nd_37_1_39_c5) cert_nd_37_1_39_c6) cert_nd_37_1_39_c7) cert_nd_37_1_39_c8)
private theorem cert_df_37_1_39_c0_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 37 7 1 39 7) = true := by decide
private theorem cert_df_37_1_39_c0_b1 : OddTinyClosure.allRange 8 2 (OddTinyClosure.checkDFLYLAtB 37 7 1 39 7) = true := by decide
private theorem cert_df_37_1_39_c0_b2 : OddTinyClosure.allRange 10 46 (OddTinyClosure.checkDFLYLAtB 37 7 1 39 7) = true := by decide
private theorem cert_df_37_1_39_c0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 37 7 1 39) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 49) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (cert_df_37_1_39_c0_b0) cert_df_37_1_39_c0_b1) cert_df_37_1_39_c0_b2))
private theorem cert_df_37_1_39_c1 : OddTinyClosure.allRange 8 11 (OddTinyClosure.checkDFLYLAt 37 7 1 39) = true := by decide
private theorem cert_df_37_1_39_c2 : OddTinyClosure.allRange 19 35 (OddTinyClosure.checkDFLYLAt 37 7 1 39) = true := by decide
private theorem cert_df_37_1_39 : OddTinyClosure.checkDFLYL 37 7 1 39 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 47) rfl rfl (OddTinyClosure.allRange_append_eq (len := 12) rfl rfl (cert_df_37_1_39_c0) cert_df_37_1_39_c1) cert_df_37_1_39_c2)
private theorem cert_w_37_1_39 : OddTinyClosure.checkWorldL 37 7 1 39 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_37_1_39 cert_df_37_1_39
private theorem cert_nd_37_1_41_c0 : OddTinyClosure.allRange 34 56 (OddTinyClosure.checkNoDFLYLAt 37 7 1 41) = true := by decide
private theorem cert_nd_37_1_41_c1 : OddTinyClosure.allRange 90 5 (OddTinyClosure.checkNoDFLYLAt 37 7 1 41) = true := by decide
private theorem cert_nd_37_1_41_c2 : OddTinyClosure.allRange 95 5 (OddTinyClosure.checkNoDFLYLAt 37 7 1 41) = true := by decide
private theorem cert_nd_37_1_41_c3 : OddTinyClosure.allRange 100 4 (OddTinyClosure.checkNoDFLYLAt 37 7 1 41) = true := by decide
private theorem cert_nd_37_1_41_c4 : OddTinyClosure.allRange 104 1 (OddTinyClosure.checkNoDFLYLAt 37 7 1 41) = true := by decide
private theorem cert_nd_37_1_41 : OddTinyClosure.checkNoDFLYL 37 7 1 41 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 71) rfl rfl (OddTinyClosure.allRange_append_eq (len := 70) rfl rfl (OddTinyClosure.allRange_append_eq (len := 66) rfl rfl (OddTinyClosure.allRange_append_eq (len := 61) rfl rfl (cert_nd_37_1_41_c0) cert_nd_37_1_41_c1) cert_nd_37_1_41_c2) cert_nd_37_1_41_c3) cert_nd_37_1_41_c4)
private theorem cert_df_37_1_41_c0 : OddTinyClosure.allRange 7 9 (OddTinyClosure.checkDFLYLAt 37 7 1 41) = true := by decide
private theorem cert_df_37_1_41_c1 : OddTinyClosure.allRange 16 37 (OddTinyClosure.checkDFLYLAt 37 7 1 41) = true := by decide
private theorem cert_df_37_1_41 : OddTinyClosure.checkDFLYL 37 7 1 41 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 46) rfl rfl (cert_df_37_1_41_c0) cert_df_37_1_41_c1)
private theorem cert_w_37_1_41 : OddTinyClosure.checkWorldL 37 7 1 41 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_37_1_41 cert_df_37_1_41
private theorem cert_nd_37_1_43 : OddTinyClosure.checkNoDFLYL 37 7 1 43 = true := by decide
private theorem cert_df_37_1_43_c0 : OddTinyClosure.allRange 7 33 (OddTinyClosure.checkDFLYLAt 37 7 1 43) = true := by decide
private theorem cert_df_37_1_43_c1 : OddTinyClosure.allRange 40 12 (OddTinyClosure.checkDFLYLAt 37 7 1 43) = true := by decide
private theorem cert_df_37_1_43 : OddTinyClosure.checkDFLYL 37 7 1 43 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 45) rfl rfl (cert_df_37_1_43_c0) cert_df_37_1_43_c1)
private theorem cert_w_37_1_43 : OddTinyClosure.checkWorldL 37 7 1 43 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_37_1_43 cert_df_37_1_43
private theorem cert_nd_37_1_45 : OddTinyClosure.checkNoDFLYL 37 7 1 45 = true := by decide
private theorem cert_df_37_1_45_c0 : OddTinyClosure.allRange 7 33 (OddTinyClosure.checkDFLYLAt 37 7 1 45) = true := by decide
private theorem cert_df_37_1_45_c1 : OddTinyClosure.allRange 40 11 (OddTinyClosure.checkDFLYLAt 37 7 1 45) = true := by decide
private theorem cert_df_37_1_45 : OddTinyClosure.checkDFLYL 37 7 1 45 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 44) rfl rfl (cert_df_37_1_45_c0) cert_df_37_1_45_c1)
private theorem cert_w_37_1_45 : OddTinyClosure.checkWorldL 37 7 1 45 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_37_1_45 cert_df_37_1_45
private theorem cert_nd_37_1_47 : OddTinyClosure.checkNoDFLYL 37 7 1 47 = true := by decide
private theorem cert_df_37_1_47_c0 : OddTinyClosure.allRange 7 33 (OddTinyClosure.checkDFLYLAt 37 7 1 47) = true := by decide
private theorem cert_df_37_1_47_c1 : OddTinyClosure.allRange 40 10 (OddTinyClosure.checkDFLYLAt 37 7 1 47) = true := by decide
private theorem cert_df_37_1_47 : OddTinyClosure.checkDFLYL 37 7 1 47 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 43) rfl rfl (cert_df_37_1_47_c0) cert_df_37_1_47_c1)
private theorem cert_w_37_1_47 : OddTinyClosure.checkWorldL 37 7 1 47 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_37_1_47 cert_df_37_1_47
private theorem cert_nd_37_1_49 : OddTinyClosure.checkNoDFLYL 37 7 1 49 = true := by decide
private theorem cert_df_37_1_49_c0 : OddTinyClosure.allRange 7 33 (OddTinyClosure.checkDFLYLAt 37 7 1 49) = true := by decide
private theorem cert_df_37_1_49_c1 : OddTinyClosure.allRange 40 9 (OddTinyClosure.checkDFLYLAt 37 7 1 49) = true := by decide
private theorem cert_df_37_1_49 : OddTinyClosure.checkDFLYL 37 7 1 49 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 42) rfl rfl (cert_df_37_1_49_c0) cert_df_37_1_49_c1)
private theorem cert_w_37_1_49 : OddTinyClosure.checkWorldL 37 7 1 49 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_37_1_49 cert_df_37_1_49
private theorem cert_nd_37_1_51 : OddTinyClosure.checkNoDFLYL 37 7 1 51 = true := by decide
private theorem cert_df_37_1_51_c0 : OddTinyClosure.allRange 7 33 (OddTinyClosure.checkDFLYLAt 37 7 1 51) = true := by decide
private theorem cert_df_37_1_51_c1 : OddTinyClosure.allRange 40 8 (OddTinyClosure.checkDFLYLAt 37 7 1 51) = true := by decide
private theorem cert_df_37_1_51 : OddTinyClosure.checkDFLYL 37 7 1 51 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 41) rfl rfl (cert_df_37_1_51_c0) cert_df_37_1_51_c1)
private theorem cert_w_37_1_51 : OddTinyClosure.checkWorldL 37 7 1 51 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_37_1_51 cert_df_37_1_51
private theorem cert_Ord_37 : OddTinyClosure.checkOrder 37 7 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 54) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 54) rfl rfl (by rw [show 37 + 2 + 2 * 0 = 39 from rfl]; exact cert_w_37_1_39) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 53) rfl rfl (by rw [show 37 + 2 + 2 * 1 = 41 from rfl]; exact cert_w_37_1_41) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 52) rfl rfl (by rw [show 37 + 2 + 2 * 2 = 43 from rfl]; exact cert_w_37_1_43) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 51) rfl rfl (by rw [show 37 + 2 + 2 * 3 = 45 from rfl]; exact cert_w_37_1_45) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 50) rfl rfl (by rw [show 37 + 2 + 2 * 4 = 47 from rfl]; exact cert_w_37_1_47) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 49) rfl rfl (by rw [show 37 + 2 + 2 * 5 = 49 from rfl]; exact cert_w_37_1_49) (OddTinyClosure.allRange_cons_eq (lo := 6) (len1 := 48) rfl rfl (by rw [show 37 + 2 + 2 * 6 = 51 from rfl]; exact cert_w_37_1_51) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_37)))))))) (by rw [if_neg (by omega)])

private theorem cert_FA_39 : OddTinyClosure.checkFA 39 8 = true := by decide
private theorem cert_cr_39 : OddTinyClosure.allRange 6 51 (fun j => OddTinyClosure.checkCrudeL 39 1 (39 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_39_1_41_c0 : OddTinyClosure.allRange 38 54 (OddTinyClosure.checkNoDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_nd_39_1_41_c1 : OddTinyClosure.allRange 92 5 (OddTinyClosure.checkNoDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_nd_39_1_41_c2 : OddTinyClosure.allRange 97 5 (OddTinyClosure.checkNoDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_nd_39_1_41_c3 : OddTinyClosure.allRange 102 5 (OddTinyClosure.checkNoDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_nd_39_1_41_c4 : OddTinyClosure.allRange 107 1 (OddTinyClosure.checkNoDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_nd_39_1_41_c5 : OddTinyClosure.allRange 108 1 (OddTinyClosure.checkNoDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_nd_39_1_41_c6 : OddTinyClosure.allRange 109 1 (OddTinyClosure.checkNoDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_nd_39_1_41_c7 : OddTinyClosure.allRange 110 1 (OddTinyClosure.checkNoDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_nd_39_1_41_c8 : OddTinyClosure.allRange 111 1 (OddTinyClosure.checkNoDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_nd_39_1_41_c9 : OddTinyClosure.allRange 112 1 (OddTinyClosure.checkNoDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_nd_39_1_41 : OddTinyClosure.checkNoDFLYL 39 8 1 41 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 75) rfl rfl (OddTinyClosure.allRange_append_eq (len := 74) rfl rfl (OddTinyClosure.allRange_append_eq (len := 73) rfl rfl (OddTinyClosure.allRange_append_eq (len := 72) rfl rfl (OddTinyClosure.allRange_append_eq (len := 71) rfl rfl (OddTinyClosure.allRange_append_eq (len := 70) rfl rfl (OddTinyClosure.allRange_append_eq (len := 69) rfl rfl (OddTinyClosure.allRange_append_eq (len := 64) rfl rfl (OddTinyClosure.allRange_append_eq (len := 59) rfl rfl (cert_nd_39_1_41_c0) cert_nd_39_1_41_c1) cert_nd_39_1_41_c2) cert_nd_39_1_41_c3) cert_nd_39_1_41_c4) cert_nd_39_1_41_c5) cert_nd_39_1_41_c6) cert_nd_39_1_41_c7) cert_nd_39_1_41_c8) cert_nd_39_1_41_c9)
private theorem cert_df_39_1_41_c0_b0 : OddTinyClosure.allRange 8 2 (OddTinyClosure.checkDFLYLAtB 39 8 1 41 8) = true := by decide
private theorem cert_df_39_1_41_c0_b1 : OddTinyClosure.allRange 10 49 (OddTinyClosure.checkDFLYLAtB 39 8 1 41 8) = true := by decide
private theorem cert_df_39_1_41_c0 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAt 39 8 1 41) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 51) rfl rfl (cert_df_39_1_41_c0_b0) cert_df_39_1_41_c0_b1))
private theorem cert_df_39_1_41_c1 : OddTinyClosure.allRange 9 15 (OddTinyClosure.checkDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_df_39_1_41_c2 : OddTinyClosure.allRange 24 33 (OddTinyClosure.checkDFLYLAt 39 8 1 41) = true := by decide
private theorem cert_df_39_1_41 : OddTinyClosure.checkDFLYL 39 8 1 41 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 49) rfl rfl (OddTinyClosure.allRange_append_eq (len := 16) rfl rfl (cert_df_39_1_41_c0) cert_df_39_1_41_c1) cert_df_39_1_41_c2)
private theorem cert_w_39_1_41 : OddTinyClosure.checkWorldL 39 8 1 41 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_39_1_41 cert_df_39_1_41
private theorem cert_nd_39_1_43_c0 : OddTinyClosure.allRange 36 58 (OddTinyClosure.checkNoDFLYLAt 39 8 1 43) = true := by decide
private theorem cert_nd_39_1_43_c1 : OddTinyClosure.allRange 94 5 (OddTinyClosure.checkNoDFLYLAt 39 8 1 43) = true := by decide
private theorem cert_nd_39_1_43_c2 : OddTinyClosure.allRange 99 5 (OddTinyClosure.checkNoDFLYLAt 39 8 1 43) = true := by decide
private theorem cert_nd_39_1_43_c3 : OddTinyClosure.allRange 104 4 (OddTinyClosure.checkNoDFLYLAt 39 8 1 43) = true := by decide
private theorem cert_nd_39_1_43_c4 : OddTinyClosure.allRange 108 1 (OddTinyClosure.checkNoDFLYLAt 39 8 1 43) = true := by decide
private theorem cert_nd_39_1_43_c5 : OddTinyClosure.allRange 109 1 (OddTinyClosure.checkNoDFLYLAt 39 8 1 43) = true := by decide
private theorem cert_nd_39_1_43_c6 : OddTinyClosure.allRange 110 1 (OddTinyClosure.checkNoDFLYLAt 39 8 1 43) = true := by decide
private theorem cert_nd_39_1_43 : OddTinyClosure.checkNoDFLYL 39 8 1 43 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 75) rfl rfl (OddTinyClosure.allRange_append_eq (len := 74) rfl rfl (OddTinyClosure.allRange_append_eq (len := 73) rfl rfl (OddTinyClosure.allRange_append_eq (len := 72) rfl rfl (OddTinyClosure.allRange_append_eq (len := 68) rfl rfl (OddTinyClosure.allRange_append_eq (len := 63) rfl rfl (cert_nd_39_1_43_c0) cert_nd_39_1_43_c1) cert_nd_39_1_43_c2) cert_nd_39_1_43_c3) cert_nd_39_1_43_c4) cert_nd_39_1_43_c5) cert_nd_39_1_43_c6)
private theorem cert_df_39_1_43_c0 : OddTinyClosure.allRange 8 15 (OddTinyClosure.checkDFLYLAt 39 8 1 43) = true := by decide
private theorem cert_df_39_1_43_c1 : OddTinyClosure.allRange 23 33 (OddTinyClosure.checkDFLYLAt 39 8 1 43) = true := by decide
private theorem cert_df_39_1_43 : OddTinyClosure.checkDFLYL 39 8 1 43 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 48) rfl rfl (cert_df_39_1_43_c0) cert_df_39_1_43_c1)
private theorem cert_w_39_1_43 : OddTinyClosure.checkWorldL 39 8 1 43 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_39_1_43 cert_df_39_1_43
private theorem cert_nd_39_1_45_c0 : OddTinyClosure.allRange 34 72 (OddTinyClosure.checkNoDFLYLAt 39 8 1 45) = true := by decide
private theorem cert_nd_39_1_45_c1 : OddTinyClosure.allRange 106 3 (OddTinyClosure.checkNoDFLYLAt 39 8 1 45) = true := by decide
private theorem cert_nd_39_1_45 : OddTinyClosure.checkNoDFLYL 39 8 1 45 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 75) rfl rfl (cert_nd_39_1_45_c0) cert_nd_39_1_45_c1)
private theorem cert_df_39_1_45_c0 : OddTinyClosure.allRange 8 30 (OddTinyClosure.checkDFLYLAt 39 8 1 45) = true := by decide
private theorem cert_df_39_1_45_c1 : OddTinyClosure.allRange 38 17 (OddTinyClosure.checkDFLYLAt 39 8 1 45) = true := by decide
private theorem cert_df_39_1_45 : OddTinyClosure.checkDFLYL 39 8 1 45 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 47) rfl rfl (cert_df_39_1_45_c0) cert_df_39_1_45_c1)
private theorem cert_w_39_1_45 : OddTinyClosure.checkWorldL 39 8 1 45 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_39_1_45 cert_df_39_1_45
private theorem cert_nd_39_1_47 : OddTinyClosure.checkNoDFLYL 39 8 1 47 = true := by decide
private theorem cert_df_39_1_47_c0 : OddTinyClosure.allRange 8 30 (OddTinyClosure.checkDFLYLAt 39 8 1 47) = true := by decide
private theorem cert_df_39_1_47_c1 : OddTinyClosure.allRange 38 16 (OddTinyClosure.checkDFLYLAt 39 8 1 47) = true := by decide
private theorem cert_df_39_1_47 : OddTinyClosure.checkDFLYL 39 8 1 47 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 46) rfl rfl (cert_df_39_1_47_c0) cert_df_39_1_47_c1)
private theorem cert_w_39_1_47 : OddTinyClosure.checkWorldL 39 8 1 47 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_39_1_47 cert_df_39_1_47
private theorem cert_nd_39_1_49 : OddTinyClosure.checkNoDFLYL 39 8 1 49 = true := by decide
private theorem cert_df_39_1_49_c0 : OddTinyClosure.allRange 8 30 (OddTinyClosure.checkDFLYLAt 39 8 1 49) = true := by decide
private theorem cert_df_39_1_49_c1 : OddTinyClosure.allRange 38 15 (OddTinyClosure.checkDFLYLAt 39 8 1 49) = true := by decide
private theorem cert_df_39_1_49 : OddTinyClosure.checkDFLYL 39 8 1 49 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 45) rfl rfl (cert_df_39_1_49_c0) cert_df_39_1_49_c1)
private theorem cert_w_39_1_49 : OddTinyClosure.checkWorldL 39 8 1 49 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_39_1_49 cert_df_39_1_49
private theorem cert_nd_39_1_51 : OddTinyClosure.checkNoDFLYL 39 8 1 51 = true := by decide
private theorem cert_df_39_1_51_c0 : OddTinyClosure.allRange 8 30 (OddTinyClosure.checkDFLYLAt 39 8 1 51) = true := by decide
private theorem cert_df_39_1_51_c1 : OddTinyClosure.allRange 38 14 (OddTinyClosure.checkDFLYLAt 39 8 1 51) = true := by decide
private theorem cert_df_39_1_51 : OddTinyClosure.checkDFLYL 39 8 1 51 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 44) rfl rfl (cert_df_39_1_51_c0) cert_df_39_1_51_c1)
private theorem cert_w_39_1_51 : OddTinyClosure.checkWorldL 39 8 1 51 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_39_1_51 cert_df_39_1_51
private theorem cert_Ord_39 : OddTinyClosure.checkOrder 39 8 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 57) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 57) rfl rfl (by rw [show 39 + 2 + 2 * 0 = 41 from rfl]; exact cert_w_39_1_41) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 56) rfl rfl (by rw [show 39 + 2 + 2 * 1 = 43 from rfl]; exact cert_w_39_1_43) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 55) rfl rfl (by rw [show 39 + 2 + 2 * 2 = 45 from rfl]; exact cert_w_39_1_45) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 54) rfl rfl (by rw [show 39 + 2 + 2 * 3 = 47 from rfl]; exact cert_w_39_1_47) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 53) rfl rfl (by rw [show 39 + 2 + 2 * 4 = 49 from rfl]; exact cert_w_39_1_49) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 52) rfl rfl (by rw [show 39 + 2 + 2 * 5 = 51 from rfl]; exact cert_w_39_1_51) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_39))))))) (by rw [if_neg (by omega)])

private theorem cert_FA_41 : OddTinyClosure.checkFA 41 6 = true := by decide
private theorem cert_cr_41 : OddTinyClosure.allRange 7 53 (fun j => OddTinyClosure.checkCrudeL 41 1 (41 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_41_1_43_c0 : OddTinyClosure.allRange 40 62 (OddTinyClosure.checkNoDFLYLAt 41 6 1 43) = true := by decide
private theorem cert_nd_41_1_43_c1 : OddTinyClosure.allRange 102 5 (OddTinyClosure.checkNoDFLYLAt 41 6 1 43) = true := by decide
private theorem cert_nd_41_1_43_c2 : OddTinyClosure.allRange 107 5 (OddTinyClosure.checkNoDFLYLAt 41 6 1 43) = true := by decide
private theorem cert_nd_41_1_43_c3 : OddTinyClosure.allRange 112 4 (OddTinyClosure.checkNoDFLYLAt 41 6 1 43) = true := by decide
private theorem cert_nd_41_1_43_c4 : OddTinyClosure.allRange 116 3 (OddTinyClosure.checkNoDFLYLAt 41 6 1 43) = true := by decide
private theorem cert_nd_41_1_43 : OddTinyClosure.checkNoDFLYL 41 6 1 43 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 79) rfl rfl (OddTinyClosure.allRange_append_eq (len := 76) rfl rfl (OddTinyClosure.allRange_append_eq (len := 72) rfl rfl (OddTinyClosure.allRange_append_eq (len := 67) rfl rfl (cert_nd_41_1_43_c0) cert_nd_41_1_43_c1) cert_nd_41_1_43_c2) cert_nd_41_1_43_c3) cert_nd_41_1_43_c4)
private theorem cert_df_41_1_43_c0_b0 : OddTinyClosure.allRange 6 1 (OddTinyClosure.checkDFLYLAtB 41 6 1 43 6) = true := by decide
private theorem cert_df_41_1_43_c0_b1 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 41 6 1 43 6) = true := by decide
private theorem cert_df_41_1_43_c0_b2 : OddTinyClosure.allRange 8 2 (OddTinyClosure.checkDFLYLAtB 41 6 1 43 6) = true := by decide
private theorem cert_df_41_1_43_c0_b3 : OddTinyClosure.allRange 10 52 (OddTinyClosure.checkDFLYLAtB 41 6 1 43 6) = true := by decide
private theorem cert_df_41_1_43_c0 : OddTinyClosure.allRange 6 1 (OddTinyClosure.checkDFLYLAt 41 6 1 43) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 56) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_41_1_43_c0_b0) cert_df_41_1_43_c0_b1) cert_df_41_1_43_c0_b2) cert_df_41_1_43_c0_b3))
private theorem cert_df_41_1_43_c1_b0 : OddTinyClosure.allRange 7 2 (OddTinyClosure.checkDFLYLAtB 41 6 1 43 7) = true := by decide
private theorem cert_df_41_1_43_c1_b1 : OddTinyClosure.allRange 9 53 (OddTinyClosure.checkDFLYLAtB 41 6 1 43 7) = true := by decide
private theorem cert_df_41_1_43_c1 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 41 6 1 43) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 55) rfl rfl (cert_df_41_1_43_c1_b0) cert_df_41_1_43_c1_b1))
private theorem cert_df_41_1_43_c2 : OddTinyClosure.allRange 8 20 (OddTinyClosure.checkDFLYLAt 41 6 1 43) = true := by decide
private theorem cert_df_41_1_43_c3 : OddTinyClosure.allRange 28 32 (OddTinyClosure.checkDFLYLAt 41 6 1 43) = true := by decide
private theorem cert_df_41_1_43 : OddTinyClosure.checkDFLYL 41 6 1 43 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 54) rfl rfl (OddTinyClosure.allRange_append_eq (len := 22) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_41_1_43_c0) cert_df_41_1_43_c1) cert_df_41_1_43_c2) cert_df_41_1_43_c3)
private theorem cert_w_41_1_43 : OddTinyClosure.checkWorldL 41 6 1 43 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_41_1_43 cert_df_41_1_43
private theorem cert_nd_41_1_45_c0 : OddTinyClosure.allRange 38 61 (OddTinyClosure.checkNoDFLYLAt 41 6 1 45) = true := by decide
private theorem cert_nd_41_1_45_c1 : OddTinyClosure.allRange 99 5 (OddTinyClosure.checkNoDFLYLAt 41 6 1 45) = true := by decide
private theorem cert_nd_41_1_45_c2 : OddTinyClosure.allRange 104 5 (OddTinyClosure.checkNoDFLYLAt 41 6 1 45) = true := by decide
private theorem cert_nd_41_1_45_c3 : OddTinyClosure.allRange 109 5 (OddTinyClosure.checkNoDFLYLAt 41 6 1 45) = true := by decide
private theorem cert_nd_41_1_45_c4 : OddTinyClosure.allRange 114 1 (OddTinyClosure.checkNoDFLYLAt 41 6 1 45) = true := by decide
private theorem cert_nd_41_1_45_c5 : OddTinyClosure.allRange 115 1 (OddTinyClosure.checkNoDFLYLAt 41 6 1 45) = true := by decide
private theorem cert_nd_41_1_45_c6 : OddTinyClosure.allRange 116 1 (OddTinyClosure.checkNoDFLYLAt 41 6 1 45) = true := by decide
private theorem cert_nd_41_1_45 : OddTinyClosure.checkNoDFLYL 41 6 1 45 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 79) rfl rfl (OddTinyClosure.allRange_append_eq (len := 78) rfl rfl (OddTinyClosure.allRange_append_eq (len := 77) rfl rfl (OddTinyClosure.allRange_append_eq (len := 76) rfl rfl (OddTinyClosure.allRange_append_eq (len := 71) rfl rfl (OddTinyClosure.allRange_append_eq (len := 66) rfl rfl (cert_nd_41_1_45_c0) cert_nd_41_1_45_c1) cert_nd_41_1_45_c2) cert_nd_41_1_45_c3) cert_nd_41_1_45_c4) cert_nd_41_1_45_c5) cert_nd_41_1_45_c6)
private theorem cert_df_41_1_45_c0_b0 : OddTinyClosure.allRange 6 1 (OddTinyClosure.checkDFLYLAtB 41 6 1 45 6) = true := by decide
private theorem cert_df_41_1_45_c0_b1 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 41 6 1 45 6) = true := by decide
private theorem cert_df_41_1_45_c0_b2 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 41 6 1 45 6) = true := by decide
private theorem cert_df_41_1_45_c0_b3 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 41 6 1 45 6) = true := by decide
private theorem cert_df_41_1_45_c0_b4 : OddTinyClosure.allRange 10 2 (OddTinyClosure.checkDFLYLAtB 41 6 1 45 6) = true := by decide
private theorem cert_df_41_1_45_c0_b5 : OddTinyClosure.allRange 12 50 (OddTinyClosure.checkDFLYLAtB 41 6 1 45 6) = true := by decide
private theorem cert_df_41_1_45_c0 : OddTinyClosure.allRange 6 1 (OddTinyClosure.checkDFLYLAt 41 6 1 45) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 56) rfl rfl (OddTinyClosure.allRange_append_eq (len := 6) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_41_1_45_c0_b0) cert_df_41_1_45_c0_b1) cert_df_41_1_45_c0_b2) cert_df_41_1_45_c0_b3) cert_df_41_1_45_c0_b4) cert_df_41_1_45_c0_b5))
private theorem cert_df_41_1_45_c1_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 41 6 1 45 7) = true := by decide
private theorem cert_df_41_1_45_c1_b1 : OddTinyClosure.allRange 8 2 (OddTinyClosure.checkDFLYLAtB 41 6 1 45 7) = true := by decide
private theorem cert_df_41_1_45_c1_b2 : OddTinyClosure.allRange 10 52 (OddTinyClosure.checkDFLYLAtB 41 6 1 45 7) = true := by decide
private theorem cert_df_41_1_45_c1 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 41 6 1 45) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 55) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (cert_df_41_1_45_c1_b0) cert_df_41_1_45_c1_b1) cert_df_41_1_45_c1_b2))
private theorem cert_df_41_1_45_c2 : OddTinyClosure.allRange 8 6 (OddTinyClosure.checkDFLYLAt 41 6 1 45) = true := by decide
private theorem cert_df_41_1_45_c3 : OddTinyClosure.allRange 14 36 (OddTinyClosure.checkDFLYLAt 41 6 1 45) = true := by decide
private theorem cert_df_41_1_45_c4 : OddTinyClosure.allRange 50 9 (OddTinyClosure.checkDFLYLAt 41 6 1 45) = true := by decide
private theorem cert_df_41_1_45 : OddTinyClosure.checkDFLYL 41 6 1 45 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 53) rfl rfl (OddTinyClosure.allRange_append_eq (len := 44) rfl rfl (OddTinyClosure.allRange_append_eq (len := 8) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_41_1_45_c0) cert_df_41_1_45_c1) cert_df_41_1_45_c2) cert_df_41_1_45_c3) cert_df_41_1_45_c4)
private theorem cert_w_41_1_45 : OddTinyClosure.checkWorldL 41 6 1 45 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_41_1_45 cert_df_41_1_45
private theorem cert_nd_41_1_47 : OddTinyClosure.checkNoDFLYL 41 6 1 47 = true := by decide
private theorem cert_df_41_1_47_c0 : OddTinyClosure.allRange 6 25 (OddTinyClosure.checkDFLYLAt 41 6 1 47) = true := by decide
private theorem cert_df_41_1_47_c1 : OddTinyClosure.allRange 31 27 (OddTinyClosure.checkDFLYLAt 41 6 1 47) = true := by decide
private theorem cert_df_41_1_47 : OddTinyClosure.checkDFLYL 41 6 1 47 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 52) rfl rfl (cert_df_41_1_47_c0) cert_df_41_1_47_c1)
private theorem cert_w_41_1_47 : OddTinyClosure.checkWorldL 41 6 1 47 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_41_1_47 cert_df_41_1_47
private theorem cert_nd_41_1_49 : OddTinyClosure.checkNoDFLYL 41 6 1 49 = true := by decide
private theorem cert_df_41_1_49_c0 : OddTinyClosure.allRange 6 25 (OddTinyClosure.checkDFLYLAt 41 6 1 49) = true := by decide
private theorem cert_df_41_1_49_c1 : OddTinyClosure.allRange 31 26 (OddTinyClosure.checkDFLYLAt 41 6 1 49) = true := by decide
private theorem cert_df_41_1_49 : OddTinyClosure.checkDFLYL 41 6 1 49 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 51) rfl rfl (cert_df_41_1_49_c0) cert_df_41_1_49_c1)
private theorem cert_w_41_1_49 : OddTinyClosure.checkWorldL 41 6 1 49 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_41_1_49 cert_df_41_1_49
private theorem cert_nd_41_1_51 : OddTinyClosure.checkNoDFLYL 41 6 1 51 = true := by decide
private theorem cert_df_41_1_51_c0 : OddTinyClosure.allRange 6 25 (OddTinyClosure.checkDFLYLAt 41 6 1 51) = true := by decide
private theorem cert_df_41_1_51_c1 : OddTinyClosure.allRange 31 25 (OddTinyClosure.checkDFLYLAt 41 6 1 51) = true := by decide
private theorem cert_df_41_1_51 : OddTinyClosure.checkDFLYL 41 6 1 51 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 50) rfl rfl (cert_df_41_1_51_c0) cert_df_41_1_51_c1)
private theorem cert_w_41_1_51 : OddTinyClosure.checkWorldL 41 6 1 51 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_41_1_51 cert_df_41_1_51
private theorem cert_nd_41_1_53 : OddTinyClosure.checkNoDFLYL 41 6 1 53 = true := by decide
private theorem cert_df_41_1_53_c0 : OddTinyClosure.allRange 6 25 (OddTinyClosure.checkDFLYLAt 41 6 1 53) = true := by decide
private theorem cert_df_41_1_53_c1 : OddTinyClosure.allRange 31 24 (OddTinyClosure.checkDFLYLAt 41 6 1 53) = true := by decide
private theorem cert_df_41_1_53 : OddTinyClosure.checkDFLYL 41 6 1 53 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 49) rfl rfl (cert_df_41_1_53_c0) cert_df_41_1_53_c1)
private theorem cert_w_41_1_53 : OddTinyClosure.checkWorldL 41 6 1 53 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_41_1_53 cert_df_41_1_53
private theorem cert_nd_41_1_55 : OddTinyClosure.checkNoDFLYL 41 6 1 55 = true := by decide
private theorem cert_df_41_1_55_c0 : OddTinyClosure.allRange 6 25 (OddTinyClosure.checkDFLYLAt 41 6 1 55) = true := by decide
private theorem cert_df_41_1_55_c1 : OddTinyClosure.allRange 31 23 (OddTinyClosure.checkDFLYLAt 41 6 1 55) = true := by decide
private theorem cert_df_41_1_55 : OddTinyClosure.checkDFLYL 41 6 1 55 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 48) rfl rfl (cert_df_41_1_55_c0) cert_df_41_1_55_c1)
private theorem cert_w_41_1_55 : OddTinyClosure.checkWorldL 41 6 1 55 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_41_1_55 cert_df_41_1_55
private theorem cert_Ord_41 : OddTinyClosure.checkOrder 41 6 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 60) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 60) rfl rfl (by rw [show 41 + 2 + 2 * 0 = 43 from rfl]; exact cert_w_41_1_43) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 59) rfl rfl (by rw [show 41 + 2 + 2 * 1 = 45 from rfl]; exact cert_w_41_1_45) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 58) rfl rfl (by rw [show 41 + 2 + 2 * 2 = 47 from rfl]; exact cert_w_41_1_47) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 57) rfl rfl (by rw [show 41 + 2 + 2 * 3 = 49 from rfl]; exact cert_w_41_1_49) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 56) rfl rfl (by rw [show 41 + 2 + 2 * 4 = 51 from rfl]; exact cert_w_41_1_51) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 55) rfl rfl (by rw [show 41 + 2 + 2 * 5 = 53 from rfl]; exact cert_w_41_1_53) (OddTinyClosure.allRange_cons_eq (lo := 6) (len1 := 54) rfl rfl (by rw [show 41 + 2 + 2 * 6 = 55 from rfl]; exact cert_w_41_1_55) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_41)))))))) (by rw [if_neg (by omega)])

private theorem cert_FA_43 : OddTinyClosure.checkFA 43 7 = true := by decide
private theorem cert_cr_43 : OddTinyClosure.allRange 7 56 (fun j => OddTinyClosure.checkCrudeL 43 1 (43 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_43_1_45_c0 : OddTinyClosure.allRange 42 63 (OddTinyClosure.checkNoDFLYLAt 43 7 1 45) = true := by decide
private theorem cert_nd_43_1_45_c1 : OddTinyClosure.allRange 105 5 (OddTinyClosure.checkNoDFLYLAt 43 7 1 45) = true := by decide
private theorem cert_nd_43_1_45_c2 : OddTinyClosure.allRange 110 4 (OddTinyClosure.checkNoDFLYLAt 43 7 1 45) = true := by decide
private theorem cert_nd_43_1_45_c3 : OddTinyClosure.allRange 114 4 (OddTinyClosure.checkNoDFLYLAt 43 7 1 45) = true := by decide
private theorem cert_nd_43_1_45_c4 : OddTinyClosure.allRange 118 4 (OddTinyClosure.checkNoDFLYLAt 43 7 1 45) = true := by decide
private theorem cert_nd_43_1_45_c5 : OddTinyClosure.allRange 122 1 (OddTinyClosure.checkNoDFLYLAt 43 7 1 45) = true := by decide
private theorem cert_nd_43_1_45_c6 : OddTinyClosure.allRange 123 1 (OddTinyClosure.checkNoDFLYLAt 43 7 1 45) = true := by decide
private theorem cert_nd_43_1_45_c7 : OddTinyClosure.allRange 124 1 (OddTinyClosure.checkNoDFLYLAt 43 7 1 45) = true := by decide
private theorem cert_nd_43_1_45 : OddTinyClosure.checkNoDFLYL 43 7 1 45 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 83) rfl rfl (OddTinyClosure.allRange_append_eq (len := 82) rfl rfl (OddTinyClosure.allRange_append_eq (len := 81) rfl rfl (OddTinyClosure.allRange_append_eq (len := 80) rfl rfl (OddTinyClosure.allRange_append_eq (len := 76) rfl rfl (OddTinyClosure.allRange_append_eq (len := 72) rfl rfl (OddTinyClosure.allRange_append_eq (len := 68) rfl rfl (cert_nd_43_1_45_c0) cert_nd_43_1_45_c1) cert_nd_43_1_45_c2) cert_nd_43_1_45_c3) cert_nd_43_1_45_c4) cert_nd_43_1_45_c5) cert_nd_43_1_45_c6) cert_nd_43_1_45_c7)
private theorem cert_df_43_1_45_c0_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 43 7 1 45 7) = true := by decide
private theorem cert_df_43_1_45_c0_b1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 43 7 1 45 7) = true := by decide
private theorem cert_df_43_1_45_c0_b2 : OddTinyClosure.allRange 9 2 (OddTinyClosure.checkDFLYLAtB 43 7 1 45 7) = true := by decide
private theorem cert_df_43_1_45_c0_b3 : OddTinyClosure.allRange 11 54 (OddTinyClosure.checkDFLYLAtB 43 7 1 45 7) = true := by decide
private theorem cert_df_43_1_45_c0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 43 7 1 45) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 58) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_43_1_45_c0_b0) cert_df_43_1_45_c0_b1) cert_df_43_1_45_c0_b2) cert_df_43_1_45_c0_b3))
private theorem cert_df_43_1_45_c1 : OddTinyClosure.allRange 8 5 (OddTinyClosure.checkDFLYLAt 43 7 1 45) = true := by decide
private theorem cert_df_43_1_45_c2 : OddTinyClosure.allRange 13 28 (OddTinyClosure.checkDFLYLAt 43 7 1 45) = true := by decide
private theorem cert_df_43_1_45_c3 : OddTinyClosure.allRange 41 22 (OddTinyClosure.checkDFLYLAt 43 7 1 45) = true := by decide
private theorem cert_df_43_1_45 : OddTinyClosure.checkDFLYL 43 7 1 45 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 56) rfl rfl (OddTinyClosure.allRange_append_eq (len := 34) rfl rfl (OddTinyClosure.allRange_append_eq (len := 6) rfl rfl (cert_df_43_1_45_c0) cert_df_43_1_45_c1) cert_df_43_1_45_c2) cert_df_43_1_45_c3)
private theorem cert_w_43_1_45 : OddTinyClosure.checkWorldL 43 7 1 45 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_43_1_45 cert_df_43_1_45
private theorem cert_nd_43_1_47_c0 : OddTinyClosure.allRange 40 67 (OddTinyClosure.checkNoDFLYLAt 43 7 1 47) = true := by decide
private theorem cert_nd_43_1_47_c1 : OddTinyClosure.allRange 107 5 (OddTinyClosure.checkNoDFLYLAt 43 7 1 47) = true := by decide
private theorem cert_nd_43_1_47_c2 : OddTinyClosure.allRange 112 4 (OddTinyClosure.checkNoDFLYLAt 43 7 1 47) = true := by decide
private theorem cert_nd_43_1_47_c3 : OddTinyClosure.allRange 116 4 (OddTinyClosure.checkNoDFLYLAt 43 7 1 47) = true := by decide
private theorem cert_nd_43_1_47_c4 : OddTinyClosure.allRange 120 3 (OddTinyClosure.checkNoDFLYLAt 43 7 1 47) = true := by decide
private theorem cert_nd_43_1_47 : OddTinyClosure.checkNoDFLYL 43 7 1 47 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 83) rfl rfl (OddTinyClosure.allRange_append_eq (len := 80) rfl rfl (OddTinyClosure.allRange_append_eq (len := 76) rfl rfl (OddTinyClosure.allRange_append_eq (len := 72) rfl rfl (cert_nd_43_1_47_c0) cert_nd_43_1_47_c1) cert_nd_43_1_47_c2) cert_nd_43_1_47_c3) cert_nd_43_1_47_c4)
private theorem cert_df_43_1_47_c0 : OddTinyClosure.allRange 7 3 (OddTinyClosure.checkDFLYLAt 43 7 1 47) = true := by decide
private theorem cert_df_43_1_47_c1 : OddTinyClosure.allRange 10 25 (OddTinyClosure.checkDFLYLAt 43 7 1 47) = true := by decide
private theorem cert_df_43_1_47_c2 : OddTinyClosure.allRange 35 27 (OddTinyClosure.checkDFLYLAt 43 7 1 47) = true := by decide
private theorem cert_df_43_1_47 : OddTinyClosure.checkDFLYL 43 7 1 47 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 55) rfl rfl (OddTinyClosure.allRange_append_eq (len := 28) rfl rfl (cert_df_43_1_47_c0) cert_df_43_1_47_c1) cert_df_43_1_47_c2)
private theorem cert_w_43_1_47 : OddTinyClosure.checkWorldL 43 7 1 47 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_43_1_47 cert_df_43_1_47
private theorem cert_nd_43_1_49 : OddTinyClosure.checkNoDFLYL 43 7 1 49 = true := by decide
private theorem cert_df_43_1_49_c0 : OddTinyClosure.allRange 7 23 (OddTinyClosure.checkDFLYLAt 43 7 1 49) = true := by decide
private theorem cert_df_43_1_49_c1 : OddTinyClosure.allRange 30 31 (OddTinyClosure.checkDFLYLAt 43 7 1 49) = true := by decide
private theorem cert_df_43_1_49 : OddTinyClosure.checkDFLYL 43 7 1 49 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 54) rfl rfl (cert_df_43_1_49_c0) cert_df_43_1_49_c1)
private theorem cert_w_43_1_49 : OddTinyClosure.checkWorldL 43 7 1 49 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_43_1_49 cert_df_43_1_49
private theorem cert_nd_43_1_51 : OddTinyClosure.checkNoDFLYL 43 7 1 51 = true := by decide
private theorem cert_df_43_1_51_c0 : OddTinyClosure.allRange 7 23 (OddTinyClosure.checkDFLYLAt 43 7 1 51) = true := by decide
private theorem cert_df_43_1_51_c1 : OddTinyClosure.allRange 30 30 (OddTinyClosure.checkDFLYLAt 43 7 1 51) = true := by decide
private theorem cert_df_43_1_51 : OddTinyClosure.checkDFLYL 43 7 1 51 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 53) rfl rfl (cert_df_43_1_51_c0) cert_df_43_1_51_c1)
private theorem cert_w_43_1_51 : OddTinyClosure.checkWorldL 43 7 1 51 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_43_1_51 cert_df_43_1_51
private theorem cert_nd_43_1_53 : OddTinyClosure.checkNoDFLYL 43 7 1 53 = true := by decide
private theorem cert_df_43_1_53_c0 : OddTinyClosure.allRange 7 23 (OddTinyClosure.checkDFLYLAt 43 7 1 53) = true := by decide
private theorem cert_df_43_1_53_c1 : OddTinyClosure.allRange 30 29 (OddTinyClosure.checkDFLYLAt 43 7 1 53) = true := by decide
private theorem cert_df_43_1_53 : OddTinyClosure.checkDFLYL 43 7 1 53 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 52) rfl rfl (cert_df_43_1_53_c0) cert_df_43_1_53_c1)
private theorem cert_w_43_1_53 : OddTinyClosure.checkWorldL 43 7 1 53 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_43_1_53 cert_df_43_1_53
private theorem cert_nd_43_1_55 : OddTinyClosure.checkNoDFLYL 43 7 1 55 = true := by decide
private theorem cert_df_43_1_55_c0 : OddTinyClosure.allRange 7 23 (OddTinyClosure.checkDFLYLAt 43 7 1 55) = true := by decide
private theorem cert_df_43_1_55_c1 : OddTinyClosure.allRange 30 28 (OddTinyClosure.checkDFLYLAt 43 7 1 55) = true := by decide
private theorem cert_df_43_1_55 : OddTinyClosure.checkDFLYL 43 7 1 55 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 51) rfl rfl (cert_df_43_1_55_c0) cert_df_43_1_55_c1)
private theorem cert_w_43_1_55 : OddTinyClosure.checkWorldL 43 7 1 55 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_43_1_55 cert_df_43_1_55
private theorem cert_nd_43_1_57 : OddTinyClosure.checkNoDFLYL 43 7 1 57 = true := by decide
private theorem cert_df_43_1_57_c0 : OddTinyClosure.allRange 7 23 (OddTinyClosure.checkDFLYLAt 43 7 1 57) = true := by decide
private theorem cert_df_43_1_57_c1 : OddTinyClosure.allRange 30 27 (OddTinyClosure.checkDFLYLAt 43 7 1 57) = true := by decide
private theorem cert_df_43_1_57 : OddTinyClosure.checkDFLYL 43 7 1 57 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 50) rfl rfl (cert_df_43_1_57_c0) cert_df_43_1_57_c1)
private theorem cert_w_43_1_57 : OddTinyClosure.checkWorldL 43 7 1 57 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_43_1_57 cert_df_43_1_57
private theorem cert_Ord_43 : OddTinyClosure.checkOrder 43 7 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 63) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 63) rfl rfl (by rw [show 43 + 2 + 2 * 0 = 45 from rfl]; exact cert_w_43_1_45) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 62) rfl rfl (by rw [show 43 + 2 + 2 * 1 = 47 from rfl]; exact cert_w_43_1_47) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 61) rfl rfl (by rw [show 43 + 2 + 2 * 2 = 49 from rfl]; exact cert_w_43_1_49) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 60) rfl rfl (by rw [show 43 + 2 + 2 * 3 = 51 from rfl]; exact cert_w_43_1_51) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 59) rfl rfl (by rw [show 43 + 2 + 2 * 4 = 53 from rfl]; exact cert_w_43_1_53) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 58) rfl rfl (by rw [show 43 + 2 + 2 * 5 = 55 from rfl]; exact cert_w_43_1_55) (OddTinyClosure.allRange_cons_eq (lo := 6) (len1 := 57) rfl rfl (by rw [show 43 + 2 + 2 * 6 = 57 from rfl]; exact cert_w_43_1_57) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_43)))))))) (by rw [if_neg (by omega)])

private theorem cert_FA_45 : OddTinyClosure.checkFA 45 7 = true := by decide
private theorem cert_cr_45 : OddTinyClosure.allRange 7 59 (fun j => OddTinyClosure.checkCrudeL 45 1 (45 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_45_1_47_c0 : OddTinyClosure.allRange 44 64 (OddTinyClosure.checkNoDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_nd_45_1_47_c1 : OddTinyClosure.allRange 108 4 (OddTinyClosure.checkNoDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_nd_45_1_47_c2 : OddTinyClosure.allRange 112 4 (OddTinyClosure.checkNoDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_nd_45_1_47_c3 : OddTinyClosure.allRange 116 4 (OddTinyClosure.checkNoDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_nd_45_1_47_c4 : OddTinyClosure.allRange 120 4 (OddTinyClosure.checkNoDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_nd_45_1_47_c5 : OddTinyClosure.allRange 124 4 (OddTinyClosure.checkNoDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_nd_45_1_47_c6 : OddTinyClosure.allRange 128 1 (OddTinyClosure.checkNoDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_nd_45_1_47_c7 : OddTinyClosure.allRange 129 1 (OddTinyClosure.checkNoDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_nd_45_1_47_c8 : OddTinyClosure.allRange 130 1 (OddTinyClosure.checkNoDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_nd_45_1_47 : OddTinyClosure.checkNoDFLYL 45 7 1 47 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 87) rfl rfl (OddTinyClosure.allRange_append_eq (len := 86) rfl rfl (OddTinyClosure.allRange_append_eq (len := 85) rfl rfl (OddTinyClosure.allRange_append_eq (len := 84) rfl rfl (OddTinyClosure.allRange_append_eq (len := 80) rfl rfl (OddTinyClosure.allRange_append_eq (len := 76) rfl rfl (OddTinyClosure.allRange_append_eq (len := 72) rfl rfl (OddTinyClosure.allRange_append_eq (len := 68) rfl rfl (cert_nd_45_1_47_c0) cert_nd_45_1_47_c1) cert_nd_45_1_47_c2) cert_nd_45_1_47_c3) cert_nd_45_1_47_c4) cert_nd_45_1_47_c5) cert_nd_45_1_47_c6) cert_nd_45_1_47_c7) cert_nd_45_1_47_c8)
private theorem cert_df_45_1_47_c0_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 45 7 1 47 7) = true := by decide
private theorem cert_df_45_1_47_c0_b1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 45 7 1 47 7) = true := by decide
private theorem cert_df_45_1_47_c0_b2 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 45 7 1 47 7) = true := by decide
private theorem cert_df_45_1_47_c0_b3 : OddTinyClosure.allRange 10 2 (OddTinyClosure.checkDFLYLAtB 45 7 1 47 7) = true := by decide
private theorem cert_df_45_1_47_c0_b4 : OddTinyClosure.allRange 12 56 (OddTinyClosure.checkDFLYLAtB 45 7 1 47 7) = true := by decide
private theorem cert_df_45_1_47_c0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 45 7 1 47) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 61) rfl rfl (OddTinyClosure.allRange_append_eq (len := 5) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_45_1_47_c0_b0) cert_df_45_1_47_c0_b1) cert_df_45_1_47_c0_b2) cert_df_45_1_47_c0_b3) cert_df_45_1_47_c0_b4))
private theorem cert_df_45_1_47_c1_b0 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 45 7 1 47 8) = true := by decide
private theorem cert_df_45_1_47_c1_b1 : OddTinyClosure.allRange 9 2 (OddTinyClosure.checkDFLYLAtB 45 7 1 47 8) = true := by decide
private theorem cert_df_45_1_47_c1_b2 : OddTinyClosure.allRange 11 57 (OddTinyClosure.checkDFLYLAtB 45 7 1 47 8) = true := by decide
private theorem cert_df_45_1_47_c1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAt 45 7 1 47) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 60) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (cert_df_45_1_47_c1_b0) cert_df_45_1_47_c1_b1) cert_df_45_1_47_c1_b2))
private theorem cert_df_45_1_47_c2 : OddTinyClosure.allRange 9 10 (OddTinyClosure.checkDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_df_45_1_47_c3 : OddTinyClosure.allRange 19 33 (OddTinyClosure.checkDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_df_45_1_47_c4 : OddTinyClosure.allRange 52 14 (OddTinyClosure.checkDFLYLAt 45 7 1 47) = true := by decide
private theorem cert_df_45_1_47 : OddTinyClosure.checkDFLYL 45 7 1 47 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 59) rfl rfl (OddTinyClosure.allRange_append_eq (len := 45) rfl rfl (OddTinyClosure.allRange_append_eq (len := 12) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_45_1_47_c0) cert_df_45_1_47_c1) cert_df_45_1_47_c2) cert_df_45_1_47_c3) cert_df_45_1_47_c4)
private theorem cert_w_45_1_47 : OddTinyClosure.checkWorldL 45 7 1 47 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_45_1_47 cert_df_45_1_47
private theorem cert_nd_45_1_49_c0 : OddTinyClosure.allRange 42 68 (OddTinyClosure.checkNoDFLYLAt 45 7 1 49) = true := by decide
private theorem cert_nd_45_1_49_c1 : OddTinyClosure.allRange 110 4 (OddTinyClosure.checkNoDFLYLAt 45 7 1 49) = true := by decide
private theorem cert_nd_45_1_49_c2 : OddTinyClosure.allRange 114 4 (OddTinyClosure.checkNoDFLYLAt 45 7 1 49) = true := by decide
private theorem cert_nd_45_1_49_c3 : OddTinyClosure.allRange 118 4 (OddTinyClosure.checkNoDFLYLAt 45 7 1 49) = true := by decide
private theorem cert_nd_45_1_49_c4 : OddTinyClosure.allRange 122 4 (OddTinyClosure.checkNoDFLYLAt 45 7 1 49) = true := by decide
private theorem cert_nd_45_1_49_c5 : OddTinyClosure.allRange 126 3 (OddTinyClosure.checkNoDFLYLAt 45 7 1 49) = true := by decide
private theorem cert_nd_45_1_49 : OddTinyClosure.checkNoDFLYL 45 7 1 49 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 87) rfl rfl (OddTinyClosure.allRange_append_eq (len := 84) rfl rfl (OddTinyClosure.allRange_append_eq (len := 80) rfl rfl (OddTinyClosure.allRange_append_eq (len := 76) rfl rfl (OddTinyClosure.allRange_append_eq (len := 72) rfl rfl (cert_nd_45_1_49_c0) cert_nd_45_1_49_c1) cert_nd_45_1_49_c2) cert_nd_45_1_49_c3) cert_nd_45_1_49_c4) cert_nd_45_1_49_c5)
private theorem cert_df_45_1_49_c0_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 45 7 1 49 7) = true := by decide
private theorem cert_df_45_1_49_c0_b1 : OddTinyClosure.allRange 8 2 (OddTinyClosure.checkDFLYLAtB 45 7 1 49 7) = true := by decide
private theorem cert_df_45_1_49_c0_b2 : OddTinyClosure.allRange 10 58 (OddTinyClosure.checkDFLYLAtB 45 7 1 49 7) = true := by decide
private theorem cert_df_45_1_49_c0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 45 7 1 49) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 61) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (cert_df_45_1_49_c0_b0) cert_df_45_1_49_c0_b1) cert_df_45_1_49_c0_b2))
private theorem cert_df_45_1_49_c1 : OddTinyClosure.allRange 8 8 (OddTinyClosure.checkDFLYLAt 45 7 1 49) = true := by decide
private theorem cert_df_45_1_49_c2 : OddTinyClosure.allRange 16 28 (OddTinyClosure.checkDFLYLAt 45 7 1 49) = true := by decide
private theorem cert_df_45_1_49_c3 : OddTinyClosure.allRange 44 21 (OddTinyClosure.checkDFLYLAt 45 7 1 49) = true := by decide
private theorem cert_df_45_1_49 : OddTinyClosure.checkDFLYL 45 7 1 49 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 58) rfl rfl (OddTinyClosure.allRange_append_eq (len := 37) rfl rfl (OddTinyClosure.allRange_append_eq (len := 9) rfl rfl (cert_df_45_1_49_c0) cert_df_45_1_49_c1) cert_df_45_1_49_c2) cert_df_45_1_49_c3)
private theorem cert_w_45_1_49 : OddTinyClosure.checkWorldL 45 7 1 49 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_45_1_49 cert_df_45_1_49
private theorem cert_nd_45_1_51_c0 : OddTinyClosure.allRange 40 84 (OddTinyClosure.checkNoDFLYLAt 45 7 1 51) = true := by decide
private theorem cert_nd_45_1_51_c1 : OddTinyClosure.allRange 124 3 (OddTinyClosure.checkNoDFLYLAt 45 7 1 51) = true := by decide
private theorem cert_nd_45_1_51 : OddTinyClosure.checkNoDFLYL 45 7 1 51 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 87) rfl rfl (cert_nd_45_1_51_c0) cert_nd_45_1_51_c1)
private theorem cert_df_45_1_51_c0 : OddTinyClosure.allRange 7 21 (OddTinyClosure.checkDFLYLAt 45 7 1 51) = true := by decide
private theorem cert_df_45_1_51_c1 : OddTinyClosure.allRange 28 36 (OddTinyClosure.checkDFLYLAt 45 7 1 51) = true := by decide
private theorem cert_df_45_1_51 : OddTinyClosure.checkDFLYL 45 7 1 51 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 57) rfl rfl (cert_df_45_1_51_c0) cert_df_45_1_51_c1)
private theorem cert_w_45_1_51 : OddTinyClosure.checkWorldL 45 7 1 51 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_45_1_51 cert_df_45_1_51
private theorem cert_nd_45_1_53 : OddTinyClosure.checkNoDFLYL 45 7 1 53 = true := by decide
private theorem cert_df_45_1_53_c0 : OddTinyClosure.allRange 7 21 (OddTinyClosure.checkDFLYLAt 45 7 1 53) = true := by decide
private theorem cert_df_45_1_53_c1 : OddTinyClosure.allRange 28 35 (OddTinyClosure.checkDFLYLAt 45 7 1 53) = true := by decide
private theorem cert_df_45_1_53 : OddTinyClosure.checkDFLYL 45 7 1 53 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 56) rfl rfl (cert_df_45_1_53_c0) cert_df_45_1_53_c1)
private theorem cert_w_45_1_53 : OddTinyClosure.checkWorldL 45 7 1 53 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_45_1_53 cert_df_45_1_53
private theorem cert_nd_45_1_55 : OddTinyClosure.checkNoDFLYL 45 7 1 55 = true := by decide
private theorem cert_df_45_1_55_c0 : OddTinyClosure.allRange 7 21 (OddTinyClosure.checkDFLYLAt 45 7 1 55) = true := by decide
private theorem cert_df_45_1_55_c1 : OddTinyClosure.allRange 28 34 (OddTinyClosure.checkDFLYLAt 45 7 1 55) = true := by decide
private theorem cert_df_45_1_55 : OddTinyClosure.checkDFLYL 45 7 1 55 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 55) rfl rfl (cert_df_45_1_55_c0) cert_df_45_1_55_c1)
private theorem cert_w_45_1_55 : OddTinyClosure.checkWorldL 45 7 1 55 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_45_1_55 cert_df_45_1_55
private theorem cert_nd_45_1_57 : OddTinyClosure.checkNoDFLYL 45 7 1 57 = true := by decide
private theorem cert_df_45_1_57_c0 : OddTinyClosure.allRange 7 21 (OddTinyClosure.checkDFLYLAt 45 7 1 57) = true := by decide
private theorem cert_df_45_1_57_c1 : OddTinyClosure.allRange 28 33 (OddTinyClosure.checkDFLYLAt 45 7 1 57) = true := by decide
private theorem cert_df_45_1_57 : OddTinyClosure.checkDFLYL 45 7 1 57 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 54) rfl rfl (cert_df_45_1_57_c0) cert_df_45_1_57_c1)
private theorem cert_w_45_1_57 : OddTinyClosure.checkWorldL 45 7 1 57 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_45_1_57 cert_df_45_1_57
private theorem cert_nd_45_1_59 : OddTinyClosure.checkNoDFLYL 45 7 1 59 = true := by decide
private theorem cert_df_45_1_59_c0 : OddTinyClosure.allRange 7 21 (OddTinyClosure.checkDFLYLAt 45 7 1 59) = true := by decide
private theorem cert_df_45_1_59_c1 : OddTinyClosure.allRange 28 32 (OddTinyClosure.checkDFLYLAt 45 7 1 59) = true := by decide
private theorem cert_df_45_1_59 : OddTinyClosure.checkDFLYL 45 7 1 59 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 53) rfl rfl (cert_df_45_1_59_c0) cert_df_45_1_59_c1)
private theorem cert_w_45_1_59 : OddTinyClosure.checkWorldL 45 7 1 59 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_45_1_59 cert_df_45_1_59
private theorem cert_Ord_45 : OddTinyClosure.checkOrder 45 7 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 66) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 66) rfl rfl (by rw [show 45 + 2 + 2 * 0 = 47 from rfl]; exact cert_w_45_1_47) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 65) rfl rfl (by rw [show 45 + 2 + 2 * 1 = 49 from rfl]; exact cert_w_45_1_49) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 64) rfl rfl (by rw [show 45 + 2 + 2 * 2 = 51 from rfl]; exact cert_w_45_1_51) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 63) rfl rfl (by rw [show 45 + 2 + 2 * 3 = 53 from rfl]; exact cert_w_45_1_53) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 62) rfl rfl (by rw [show 45 + 2 + 2 * 4 = 55 from rfl]; exact cert_w_45_1_55) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 61) rfl rfl (by rw [show 45 + 2 + 2 * 5 = 57 from rfl]; exact cert_w_45_1_57) (OddTinyClosure.allRange_cons_eq (lo := 6) (len1 := 60) rfl rfl (by rw [show 45 + 2 + 2 * 6 = 59 from rfl]; exact cert_w_45_1_59) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_45)))))))) (by rw [if_neg (by omega)])

private theorem cert_FA_47 : OddTinyClosure.checkFA 47 6 = true := by decide
private theorem cert_cr_47 : OddTinyClosure.allRange 7 62 (fun j => OddTinyClosure.checkCrudeL 47 1 (47 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_47_1_49_c0 : OddTinyClosure.allRange 46 67 (OddTinyClosure.checkNoDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_nd_47_1_49_c1 : OddTinyClosure.allRange 113 4 (OddTinyClosure.checkNoDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_nd_47_1_49_c2 : OddTinyClosure.allRange 117 4 (OddTinyClosure.checkNoDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_nd_47_1_49_c3 : OddTinyClosure.allRange 121 4 (OddTinyClosure.checkNoDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_nd_47_1_49_c4 : OddTinyClosure.allRange 125 4 (OddTinyClosure.checkNoDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_nd_47_1_49_c5 : OddTinyClosure.allRange 129 4 (OddTinyClosure.checkNoDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_nd_47_1_49_c6 : OddTinyClosure.allRange 133 1 (OddTinyClosure.checkNoDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_nd_47_1_49_c7 : OddTinyClosure.allRange 134 1 (OddTinyClosure.checkNoDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_nd_47_1_49_c8 : OddTinyClosure.allRange 135 1 (OddTinyClosure.checkNoDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_nd_47_1_49_c9 : OddTinyClosure.allRange 136 1 (OddTinyClosure.checkNoDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_nd_47_1_49 : OddTinyClosure.checkNoDFLYL 47 6 1 49 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 91) rfl rfl (OddTinyClosure.allRange_append_eq (len := 90) rfl rfl (OddTinyClosure.allRange_append_eq (len := 89) rfl rfl (OddTinyClosure.allRange_append_eq (len := 88) rfl rfl (OddTinyClosure.allRange_append_eq (len := 87) rfl rfl (OddTinyClosure.allRange_append_eq (len := 83) rfl rfl (OddTinyClosure.allRange_append_eq (len := 79) rfl rfl (OddTinyClosure.allRange_append_eq (len := 75) rfl rfl (OddTinyClosure.allRange_append_eq (len := 71) rfl rfl (cert_nd_47_1_49_c0) cert_nd_47_1_49_c1) cert_nd_47_1_49_c2) cert_nd_47_1_49_c3) cert_nd_47_1_49_c4) cert_nd_47_1_49_c5) cert_nd_47_1_49_c6) cert_nd_47_1_49_c7) cert_nd_47_1_49_c8) cert_nd_47_1_49_c9)
private theorem cert_df_47_1_49_c0_b0 : OddTinyClosure.allRange 6 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 6) = true := by decide
private theorem cert_df_47_1_49_c0_b1 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 6) = true := by decide
private theorem cert_df_47_1_49_c0_b2 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 6) = true := by decide
private theorem cert_df_47_1_49_c0_b3 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 6) = true := by decide
private theorem cert_df_47_1_49_c0_b4 : OddTinyClosure.allRange 10 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 6) = true := by decide
private theorem cert_df_47_1_49_c0_b5 : OddTinyClosure.allRange 11 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 6) = true := by decide
private theorem cert_df_47_1_49_c0_b6 : OddTinyClosure.allRange 12 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 6) = true := by decide
private theorem cert_df_47_1_49_c0_b7 : OddTinyClosure.allRange 13 2 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 6) = true := by decide
private theorem cert_df_47_1_49_c0_b8 : OddTinyClosure.allRange 15 56 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 6) = true := by decide
private theorem cert_df_47_1_49_c0 : OddTinyClosure.allRange 6 1 (OddTinyClosure.checkDFLYLAt 47 6 1 49) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 65) rfl rfl (OddTinyClosure.allRange_append_eq (len := 9) rfl rfl (OddTinyClosure.allRange_append_eq (len := 7) rfl rfl (OddTinyClosure.allRange_append_eq (len := 6) rfl rfl (OddTinyClosure.allRange_append_eq (len := 5) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_47_1_49_c0_b0) cert_df_47_1_49_c0_b1) cert_df_47_1_49_c0_b2) cert_df_47_1_49_c0_b3) cert_df_47_1_49_c0_b4) cert_df_47_1_49_c0_b5) cert_df_47_1_49_c0_b6) cert_df_47_1_49_c0_b7) cert_df_47_1_49_c0_b8))
private theorem cert_df_47_1_49_c1_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 7) = true := by decide
private theorem cert_df_47_1_49_c1_b1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 7) = true := by decide
private theorem cert_df_47_1_49_c1_b2 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 7) = true := by decide
private theorem cert_df_47_1_49_c1_b3 : OddTinyClosure.allRange 10 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 7) = true := by decide
private theorem cert_df_47_1_49_c1_b4 : OddTinyClosure.allRange 11 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 7) = true := by decide
private theorem cert_df_47_1_49_c1_b5 : OddTinyClosure.allRange 12 59 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 7) = true := by decide
private theorem cert_df_47_1_49_c1 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 47 6 1 49) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 64) rfl rfl (OddTinyClosure.allRange_append_eq (len := 5) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_47_1_49_c1_b0) cert_df_47_1_49_c1_b1) cert_df_47_1_49_c1_b2) cert_df_47_1_49_c1_b3) cert_df_47_1_49_c1_b4) cert_df_47_1_49_c1_b5))
private theorem cert_df_47_1_49_c2_b0 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 8) = true := by decide
private theorem cert_df_47_1_49_c2_b1 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 8) = true := by decide
private theorem cert_df_47_1_49_c2_b2 : OddTinyClosure.allRange 10 2 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 8) = true := by decide
private theorem cert_df_47_1_49_c2_b3 : OddTinyClosure.allRange 12 59 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 8) = true := by decide
private theorem cert_df_47_1_49_c2 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAt 47 6 1 49) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 63) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_47_1_49_c2_b0) cert_df_47_1_49_c2_b1) cert_df_47_1_49_c2_b2) cert_df_47_1_49_c2_b3))
private theorem cert_df_47_1_49_c3_b0 : OddTinyClosure.allRange 9 5 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 9) = true := by decide
private theorem cert_df_47_1_49_c3_b1 : OddTinyClosure.allRange 14 57 (OddTinyClosure.checkDFLYLAtB 47 6 1 49 9) = true := by decide
private theorem cert_df_47_1_49_c3 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAt 47 6 1 49) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 62) rfl rfl (cert_df_47_1_49_c3_b0) cert_df_47_1_49_c3_b1))
private theorem cert_df_47_1_49_c4 : OddTinyClosure.allRange 10 21 (OddTinyClosure.checkDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_df_47_1_49_c5 : OddTinyClosure.allRange 31 38 (OddTinyClosure.checkDFLYLAt 47 6 1 49) = true := by decide
private theorem cert_df_47_1_49 : OddTinyClosure.checkDFLYL 47 6 1 49 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 63) rfl rfl (OddTinyClosure.allRange_append_eq (len := 25) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_47_1_49_c0) cert_df_47_1_49_c1) cert_df_47_1_49_c2) cert_df_47_1_49_c3) cert_df_47_1_49_c4) cert_df_47_1_49_c5)
private theorem cert_w_47_1_49 : OddTinyClosure.checkWorldL 47 6 1 49 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_47_1_49 cert_df_47_1_49
private theorem cert_nd_47_1_51_c0 : OddTinyClosure.allRange 44 71 (OddTinyClosure.checkNoDFLYLAt 47 6 1 51) = true := by decide
private theorem cert_nd_47_1_51_c1 : OddTinyClosure.allRange 115 4 (OddTinyClosure.checkNoDFLYLAt 47 6 1 51) = true := by decide
private theorem cert_nd_47_1_51_c2 : OddTinyClosure.allRange 119 4 (OddTinyClosure.checkNoDFLYLAt 47 6 1 51) = true := by decide
private theorem cert_nd_47_1_51_c3 : OddTinyClosure.allRange 123 4 (OddTinyClosure.checkNoDFLYLAt 47 6 1 51) = true := by decide
private theorem cert_nd_47_1_51_c4 : OddTinyClosure.allRange 127 4 (OddTinyClosure.checkNoDFLYLAt 47 6 1 51) = true := by decide
private theorem cert_nd_47_1_51_c5 : OddTinyClosure.allRange 131 4 (OddTinyClosure.checkNoDFLYLAt 47 6 1 51) = true := by decide
private theorem cert_nd_47_1_51 : OddTinyClosure.checkNoDFLYL 47 6 1 51 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 91) rfl rfl (OddTinyClosure.allRange_append_eq (len := 87) rfl rfl (OddTinyClosure.allRange_append_eq (len := 83) rfl rfl (OddTinyClosure.allRange_append_eq (len := 79) rfl rfl (OddTinyClosure.allRange_append_eq (len := 75) rfl rfl (cert_nd_47_1_51_c0) cert_nd_47_1_51_c1) cert_nd_47_1_51_c2) cert_nd_47_1_51_c3) cert_nd_47_1_51_c4) cert_nd_47_1_51_c5)
private theorem cert_df_47_1_51_c0_b0 : OddTinyClosure.allRange 6 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 6) = true := by decide
private theorem cert_df_47_1_51_c0_b1 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 6) = true := by decide
private theorem cert_df_47_1_51_c0_b2 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 6) = true := by decide
private theorem cert_df_47_1_51_c0_b3 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 6) = true := by decide
private theorem cert_df_47_1_51_c0_b4 : OddTinyClosure.allRange 10 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 6) = true := by decide
private theorem cert_df_47_1_51_c0_b5 : OddTinyClosure.allRange 11 12 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 6) = true := by decide
private theorem cert_df_47_1_51_c0_b6 : OddTinyClosure.allRange 23 48 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 6) = true := by decide
private theorem cert_df_47_1_51_c0 : OddTinyClosure.allRange 6 1 (OddTinyClosure.checkDFLYLAt 47 6 1 51) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 65) rfl rfl (OddTinyClosure.allRange_append_eq (len := 17) rfl rfl (OddTinyClosure.allRange_append_eq (len := 5) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_47_1_51_c0_b0) cert_df_47_1_51_c0_b1) cert_df_47_1_51_c0_b2) cert_df_47_1_51_c0_b3) cert_df_47_1_51_c0_b4) cert_df_47_1_51_c0_b5) cert_df_47_1_51_c0_b6))
private theorem cert_df_47_1_51_c1_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 7) = true := by decide
private theorem cert_df_47_1_51_c1_b1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 7) = true := by decide
private theorem cert_df_47_1_51_c1_b2 : OddTinyClosure.allRange 9 2 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 7) = true := by decide
private theorem cert_df_47_1_51_c1_b3 : OddTinyClosure.allRange 11 60 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 7) = true := by decide
private theorem cert_df_47_1_51_c1 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 47 6 1 51) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 64) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_47_1_51_c1_b0) cert_df_47_1_51_c1_b1) cert_df_47_1_51_c1_b2) cert_df_47_1_51_c1_b3))
private theorem cert_df_47_1_51_c2_b0 : OddTinyClosure.allRange 8 5 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 8) = true := by decide
private theorem cert_df_47_1_51_c2_b1 : OddTinyClosure.allRange 13 58 (OddTinyClosure.checkDFLYLAtB 47 6 1 51 8) = true := by decide
private theorem cert_df_47_1_51_c2 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAt 47 6 1 51) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 63) rfl rfl (cert_df_47_1_51_c2_b0) cert_df_47_1_51_c2_b1))
private theorem cert_df_47_1_51_c3 : OddTinyClosure.allRange 9 16 (OddTinyClosure.checkDFLYLAt 47 6 1 51) = true := by decide
private theorem cert_df_47_1_51_c4 : OddTinyClosure.allRange 25 43 (OddTinyClosure.checkDFLYLAt 47 6 1 51) = true := by decide
private theorem cert_df_47_1_51 : OddTinyClosure.checkDFLYL 47 6 1 51 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 62) rfl rfl (OddTinyClosure.allRange_append_eq (len := 19) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_47_1_51_c0) cert_df_47_1_51_c1) cert_df_47_1_51_c2) cert_df_47_1_51_c3) cert_df_47_1_51_c4)
private theorem cert_w_47_1_51 : OddTinyClosure.checkWorldL 47 6 1 51 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_47_1_51 cert_df_47_1_51
private theorem cert_nd_47_1_53 : OddTinyClosure.checkNoDFLYL 47 6 1 53 = true := by decide
private theorem cert_df_47_1_53_c0 : OddTinyClosure.allRange 6 19 (OddTinyClosure.checkDFLYLAt 47 6 1 53) = true := by decide
private theorem cert_df_47_1_53_c1 : OddTinyClosure.allRange 25 42 (OddTinyClosure.checkDFLYLAt 47 6 1 53) = true := by decide
private theorem cert_df_47_1_53 : OddTinyClosure.checkDFLYL 47 6 1 53 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 61) rfl rfl (cert_df_47_1_53_c0) cert_df_47_1_53_c1)
private theorem cert_w_47_1_53 : OddTinyClosure.checkWorldL 47 6 1 53 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_47_1_53 cert_df_47_1_53
private theorem cert_nd_47_1_55 : OddTinyClosure.checkNoDFLYL 47 6 1 55 = true := by decide
private theorem cert_df_47_1_55_c0 : OddTinyClosure.allRange 6 19 (OddTinyClosure.checkDFLYLAt 47 6 1 55) = true := by decide
private theorem cert_df_47_1_55_c1 : OddTinyClosure.allRange 25 41 (OddTinyClosure.checkDFLYLAt 47 6 1 55) = true := by decide
private theorem cert_df_47_1_55 : OddTinyClosure.checkDFLYL 47 6 1 55 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 60) rfl rfl (cert_df_47_1_55_c0) cert_df_47_1_55_c1)
private theorem cert_w_47_1_55 : OddTinyClosure.checkWorldL 47 6 1 55 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_47_1_55 cert_df_47_1_55
private theorem cert_nd_47_1_57 : OddTinyClosure.checkNoDFLYL 47 6 1 57 = true := by decide
private theorem cert_df_47_1_57_c0 : OddTinyClosure.allRange 6 19 (OddTinyClosure.checkDFLYLAt 47 6 1 57) = true := by decide
private theorem cert_df_47_1_57_c1 : OddTinyClosure.allRange 25 40 (OddTinyClosure.checkDFLYLAt 47 6 1 57) = true := by decide
private theorem cert_df_47_1_57 : OddTinyClosure.checkDFLYL 47 6 1 57 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 59) rfl rfl (cert_df_47_1_57_c0) cert_df_47_1_57_c1)
private theorem cert_w_47_1_57 : OddTinyClosure.checkWorldL 47 6 1 57 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_47_1_57 cert_df_47_1_57
private theorem cert_nd_47_1_59 : OddTinyClosure.checkNoDFLYL 47 6 1 59 = true := by decide
private theorem cert_df_47_1_59_c0 : OddTinyClosure.allRange 6 19 (OddTinyClosure.checkDFLYLAt 47 6 1 59) = true := by decide
private theorem cert_df_47_1_59_c1 : OddTinyClosure.allRange 25 39 (OddTinyClosure.checkDFLYLAt 47 6 1 59) = true := by decide
private theorem cert_df_47_1_59 : OddTinyClosure.checkDFLYL 47 6 1 59 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 58) rfl rfl (cert_df_47_1_59_c0) cert_df_47_1_59_c1)
private theorem cert_w_47_1_59 : OddTinyClosure.checkWorldL 47 6 1 59 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_47_1_59 cert_df_47_1_59
private theorem cert_nd_47_1_61 : OddTinyClosure.checkNoDFLYL 47 6 1 61 = true := by decide
private theorem cert_df_47_1_61_c0 : OddTinyClosure.allRange 6 19 (OddTinyClosure.checkDFLYLAt 47 6 1 61) = true := by decide
private theorem cert_df_47_1_61_c1 : OddTinyClosure.allRange 25 38 (OddTinyClosure.checkDFLYLAt 47 6 1 61) = true := by decide
private theorem cert_df_47_1_61 : OddTinyClosure.checkDFLYL 47 6 1 61 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 57) rfl rfl (cert_df_47_1_61_c0) cert_df_47_1_61_c1)
private theorem cert_w_47_1_61 : OddTinyClosure.checkWorldL 47 6 1 61 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_47_1_61 cert_df_47_1_61
private theorem cert_Ord_47 : OddTinyClosure.checkOrder 47 6 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 69) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 69) rfl rfl (by rw [show 47 + 2 + 2 * 0 = 49 from rfl]; exact cert_w_47_1_49) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 68) rfl rfl (by rw [show 47 + 2 + 2 * 1 = 51 from rfl]; exact cert_w_47_1_51) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 67) rfl rfl (by rw [show 47 + 2 + 2 * 2 = 53 from rfl]; exact cert_w_47_1_53) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 66) rfl rfl (by rw [show 47 + 2 + 2 * 3 = 55 from rfl]; exact cert_w_47_1_55) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 65) rfl rfl (by rw [show 47 + 2 + 2 * 4 = 57 from rfl]; exact cert_w_47_1_57) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 64) rfl rfl (by rw [show 47 + 2 + 2 * 5 = 59 from rfl]; exact cert_w_47_1_59) (OddTinyClosure.allRange_cons_eq (lo := 6) (len1 := 63) rfl rfl (by rw [show 47 + 2 + 2 * 6 = 61 from rfl]; exact cert_w_47_1_61) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_47)))))))) (by rw [if_neg (by omega)])

private theorem cert_FA_49 : OddTinyClosure.checkFA 49 7 = true := by decide
private theorem cert_cr_49 : OddTinyClosure.allRange 7 65 (fun j => OddTinyClosure.checkCrudeL 49 1 (49 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_49_1_51_c0 : OddTinyClosure.allRange 48 74 (OddTinyClosure.checkNoDFLYLAt 49 7 1 51) = true := by decide
private theorem cert_nd_49_1_51_c1 : OddTinyClosure.allRange 122 4 (OddTinyClosure.checkNoDFLYLAt 49 7 1 51) = true := by decide
private theorem cert_nd_49_1_51_c2 : OddTinyClosure.allRange 126 4 (OddTinyClosure.checkNoDFLYLAt 49 7 1 51) = true := by decide
private theorem cert_nd_49_1_51_c3 : OddTinyClosure.allRange 130 4 (OddTinyClosure.checkNoDFLYLAt 49 7 1 51) = true := by decide
private theorem cert_nd_49_1_51_c4 : OddTinyClosure.allRange 134 4 (OddTinyClosure.checkNoDFLYLAt 49 7 1 51) = true := by decide
private theorem cert_nd_49_1_51_c5 : OddTinyClosure.allRange 138 4 (OddTinyClosure.checkNoDFLYLAt 49 7 1 51) = true := by decide
private theorem cert_nd_49_1_51_c6 : OddTinyClosure.allRange 142 1 (OddTinyClosure.checkNoDFLYLAt 49 7 1 51) = true := by decide
private theorem cert_nd_49_1_51 : OddTinyClosure.checkNoDFLYL 49 7 1 51 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 95) rfl rfl (OddTinyClosure.allRange_append_eq (len := 94) rfl rfl (OddTinyClosure.allRange_append_eq (len := 90) rfl rfl (OddTinyClosure.allRange_append_eq (len := 86) rfl rfl (OddTinyClosure.allRange_append_eq (len := 82) rfl rfl (OddTinyClosure.allRange_append_eq (len := 78) rfl rfl (cert_nd_49_1_51_c0) cert_nd_49_1_51_c1) cert_nd_49_1_51_c2) cert_nd_49_1_51_c3) cert_nd_49_1_51_c4) cert_nd_49_1_51_c5) cert_nd_49_1_51_c6)
private theorem cert_df_49_1_51_c0_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 49 7 1 51 7) = true := by decide
private theorem cert_df_49_1_51_c0_b1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 49 7 1 51 7) = true := by decide
private theorem cert_df_49_1_51_c0_b2 : OddTinyClosure.allRange 9 2 (OddTinyClosure.checkDFLYLAtB 49 7 1 51 7) = true := by decide
private theorem cert_df_49_1_51_c0_b3 : OddTinyClosure.allRange 11 63 (OddTinyClosure.checkDFLYLAtB 49 7 1 51 7) = true := by decide
private theorem cert_df_49_1_51_c0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 49 7 1 51) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 67) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_49_1_51_c0_b0) cert_df_49_1_51_c0_b1) cert_df_49_1_51_c0_b2) cert_df_49_1_51_c0_b3))
private theorem cert_df_49_1_51_c1_b0 : OddTinyClosure.allRange 8 61 (OddTinyClosure.checkDFLYLAtB 49 7 1 51 8) = true := by decide
private theorem cert_df_49_1_51_c1_b1 : OddTinyClosure.allRange 69 5 (OddTinyClosure.checkDFLYLAtB 49 7 1 51 8) = true := by decide
private theorem cert_df_49_1_51_c1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAt 49 7 1 51) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 66) rfl rfl (cert_df_49_1_51_c1_b0) cert_df_49_1_51_c1_b1))
private theorem cert_df_49_1_51_c2 : OddTinyClosure.allRange 9 19 (OddTinyClosure.checkDFLYLAt 49 7 1 51) = true := by decide
private theorem cert_df_49_1_51_c3 : OddTinyClosure.allRange 28 44 (OddTinyClosure.checkDFLYLAt 49 7 1 51) = true := by decide
private theorem cert_df_49_1_51 : OddTinyClosure.checkDFLYL 49 7 1 51 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 65) rfl rfl (OddTinyClosure.allRange_append_eq (len := 21) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_49_1_51_c0) cert_df_49_1_51_c1) cert_df_49_1_51_c2) cert_df_49_1_51_c3)
private theorem cert_w_49_1_51 : OddTinyClosure.checkWorldL 49 7 1 51 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_49_1_51 cert_df_49_1_51
private theorem cert_nd_49_1_53_c0 : OddTinyClosure.allRange 46 72 (OddTinyClosure.checkNoDFLYLAt 49 7 1 53) = true := by decide
private theorem cert_nd_49_1_53_c1 : OddTinyClosure.allRange 118 4 (OddTinyClosure.checkNoDFLYLAt 49 7 1 53) = true := by decide
private theorem cert_nd_49_1_53_c2 : OddTinyClosure.allRange 122 4 (OddTinyClosure.checkNoDFLYLAt 49 7 1 53) = true := by decide
private theorem cert_nd_49_1_53_c3 : OddTinyClosure.allRange 126 4 (OddTinyClosure.checkNoDFLYLAt 49 7 1 53) = true := by decide
private theorem cert_nd_49_1_53_c4 : OddTinyClosure.allRange 130 4 (OddTinyClosure.checkNoDFLYLAt 49 7 1 53) = true := by decide
private theorem cert_nd_49_1_53_c5 : OddTinyClosure.allRange 134 4 (OddTinyClosure.checkNoDFLYLAt 49 7 1 53) = true := by decide
private theorem cert_nd_49_1_53_c6 : OddTinyClosure.allRange 138 2 (OddTinyClosure.checkNoDFLYLAt 49 7 1 53) = true := by decide
private theorem cert_nd_49_1_53_c7 : OddTinyClosure.allRange 140 1 (OddTinyClosure.checkNoDFLYLAt 49 7 1 53) = true := by decide
private theorem cert_nd_49_1_53 : OddTinyClosure.checkNoDFLYL 49 7 1 53 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 95) rfl rfl (OddTinyClosure.allRange_append_eq (len := 94) rfl rfl (OddTinyClosure.allRange_append_eq (len := 92) rfl rfl (OddTinyClosure.allRange_append_eq (len := 88) rfl rfl (OddTinyClosure.allRange_append_eq (len := 84) rfl rfl (OddTinyClosure.allRange_append_eq (len := 80) rfl rfl (OddTinyClosure.allRange_append_eq (len := 76) rfl rfl (cert_nd_49_1_53_c0) cert_nd_49_1_53_c1) cert_nd_49_1_53_c2) cert_nd_49_1_53_c3) cert_nd_49_1_53_c4) cert_nd_49_1_53_c5) cert_nd_49_1_53_c6) cert_nd_49_1_53_c7)
private theorem cert_df_49_1_53_c0_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 49 7 1 53 7) = true := by decide
private theorem cert_df_49_1_53_c0_b1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 49 7 1 53 7) = true := by decide
private theorem cert_df_49_1_53_c0_b2 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 49 7 1 53 7) = true := by decide
private theorem cert_df_49_1_53_c0_b3 : OddTinyClosure.allRange 10 1 (OddTinyClosure.checkDFLYLAtB 49 7 1 53 7) = true := by decide
private theorem cert_df_49_1_53_c0_b4 : OddTinyClosure.allRange 11 2 (OddTinyClosure.checkDFLYLAtB 49 7 1 53 7) = true := by decide
private theorem cert_df_49_1_53_c0_b5 : OddTinyClosure.allRange 13 61 (OddTinyClosure.checkDFLYLAtB 49 7 1 53 7) = true := by decide
private theorem cert_df_49_1_53_c0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 49 7 1 53) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 67) rfl rfl (OddTinyClosure.allRange_append_eq (len := 6) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_49_1_53_c0_b0) cert_df_49_1_53_c0_b1) cert_df_49_1_53_c0_b2) cert_df_49_1_53_c0_b3) cert_df_49_1_53_c0_b4) cert_df_49_1_53_c0_b5))
private theorem cert_df_49_1_53_c1_b0 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 49 7 1 53 8) = true := by decide
private theorem cert_df_49_1_53_c1_b1 : OddTinyClosure.allRange 9 2 (OddTinyClosure.checkDFLYLAtB 49 7 1 53 8) = true := by decide
private theorem cert_df_49_1_53_c1_b2 : OddTinyClosure.allRange 11 63 (OddTinyClosure.checkDFLYLAtB 49 7 1 53 8) = true := by decide
private theorem cert_df_49_1_53_c1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAt 49 7 1 53) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 66) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (cert_df_49_1_53_c1_b0) cert_df_49_1_53_c1_b1) cert_df_49_1_53_c1_b2))
private theorem cert_df_49_1_53_c2 : OddTinyClosure.allRange 9 4 (OddTinyClosure.checkDFLYLAt 49 7 1 53) = true := by decide
private theorem cert_df_49_1_53_c3 : OddTinyClosure.allRange 13 21 (OddTinyClosure.checkDFLYLAt 49 7 1 53) = true := by decide
private theorem cert_df_49_1_53_c4 : OddTinyClosure.allRange 34 37 (OddTinyClosure.checkDFLYLAt 49 7 1 53) = true := by decide
private theorem cert_df_49_1_53 : OddTinyClosure.checkDFLYL 49 7 1 53 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 64) rfl rfl (OddTinyClosure.allRange_append_eq (len := 27) rfl rfl (OddTinyClosure.allRange_append_eq (len := 6) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_49_1_53_c0) cert_df_49_1_53_c1) cert_df_49_1_53_c2) cert_df_49_1_53_c3) cert_df_49_1_53_c4)
private theorem cert_w_49_1_53 : OddTinyClosure.checkWorldL 49 7 1 53 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_49_1_53 cert_df_49_1_53
private theorem cert_nd_49_1_55_c0 : OddTinyClosure.allRange 44 94 (OddTinyClosure.checkNoDFLYLAt 49 7 1 55) = true := by decide
private theorem cert_nd_49_1_55_c1 : OddTinyClosure.allRange 138 1 (OddTinyClosure.checkNoDFLYLAt 49 7 1 55) = true := by decide
private theorem cert_nd_49_1_55 : OddTinyClosure.checkNoDFLYL 49 7 1 55 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 95) rfl rfl (cert_nd_49_1_55_c0) cert_nd_49_1_55_c1)
private theorem cert_df_49_1_55_c0 : OddTinyClosure.allRange 7 18 (OddTinyClosure.checkDFLYLAt 49 7 1 55) = true := by decide
private theorem cert_df_49_1_55_c1 : OddTinyClosure.allRange 25 33 (OddTinyClosure.checkDFLYLAt 49 7 1 55) = true := by decide
private theorem cert_df_49_1_55_c2 : OddTinyClosure.allRange 58 12 (OddTinyClosure.checkDFLYLAt 49 7 1 55) = true := by decide
private theorem cert_df_49_1_55 : OddTinyClosure.checkDFLYL 49 7 1 55 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 63) rfl rfl (OddTinyClosure.allRange_append_eq (len := 51) rfl rfl (cert_df_49_1_55_c0) cert_df_49_1_55_c1) cert_df_49_1_55_c2)
private theorem cert_w_49_1_55 : OddTinyClosure.checkWorldL 49 7 1 55 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_49_1_55 cert_df_49_1_55
private theorem cert_nd_49_1_57 : OddTinyClosure.checkNoDFLYL 49 7 1 57 = true := by decide
private theorem cert_df_49_1_57_c0 : OddTinyClosure.allRange 7 18 (OddTinyClosure.checkDFLYLAt 49 7 1 57) = true := by decide
private theorem cert_df_49_1_57_c1 : OddTinyClosure.allRange 25 33 (OddTinyClosure.checkDFLYLAt 49 7 1 57) = true := by decide
private theorem cert_df_49_1_57_c2 : OddTinyClosure.allRange 58 11 (OddTinyClosure.checkDFLYLAt 49 7 1 57) = true := by decide
private theorem cert_df_49_1_57 : OddTinyClosure.checkDFLYL 49 7 1 57 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 62) rfl rfl (OddTinyClosure.allRange_append_eq (len := 51) rfl rfl (cert_df_49_1_57_c0) cert_df_49_1_57_c1) cert_df_49_1_57_c2)
private theorem cert_w_49_1_57 : OddTinyClosure.checkWorldL 49 7 1 57 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_49_1_57 cert_df_49_1_57
private theorem cert_nd_49_1_59 : OddTinyClosure.checkNoDFLYL 49 7 1 59 = true := by decide
private theorem cert_df_49_1_59_c0 : OddTinyClosure.allRange 7 18 (OddTinyClosure.checkDFLYLAt 49 7 1 59) = true := by decide
private theorem cert_df_49_1_59_c1 : OddTinyClosure.allRange 25 33 (OddTinyClosure.checkDFLYLAt 49 7 1 59) = true := by decide
private theorem cert_df_49_1_59_c2 : OddTinyClosure.allRange 58 10 (OddTinyClosure.checkDFLYLAt 49 7 1 59) = true := by decide
private theorem cert_df_49_1_59 : OddTinyClosure.checkDFLYL 49 7 1 59 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 61) rfl rfl (OddTinyClosure.allRange_append_eq (len := 51) rfl rfl (cert_df_49_1_59_c0) cert_df_49_1_59_c1) cert_df_49_1_59_c2)
private theorem cert_w_49_1_59 : OddTinyClosure.checkWorldL 49 7 1 59 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_49_1_59 cert_df_49_1_59
private theorem cert_nd_49_1_61 : OddTinyClosure.checkNoDFLYL 49 7 1 61 = true := by decide
private theorem cert_df_49_1_61_c0 : OddTinyClosure.allRange 7 18 (OddTinyClosure.checkDFLYLAt 49 7 1 61) = true := by decide
private theorem cert_df_49_1_61_c1 : OddTinyClosure.allRange 25 33 (OddTinyClosure.checkDFLYLAt 49 7 1 61) = true := by decide
private theorem cert_df_49_1_61_c2 : OddTinyClosure.allRange 58 9 (OddTinyClosure.checkDFLYLAt 49 7 1 61) = true := by decide
private theorem cert_df_49_1_61 : OddTinyClosure.checkDFLYL 49 7 1 61 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 60) rfl rfl (OddTinyClosure.allRange_append_eq (len := 51) rfl rfl (cert_df_49_1_61_c0) cert_df_49_1_61_c1) cert_df_49_1_61_c2)
private theorem cert_w_49_1_61 : OddTinyClosure.checkWorldL 49 7 1 61 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_49_1_61 cert_df_49_1_61
private theorem cert_nd_49_1_63 : OddTinyClosure.checkNoDFLYL 49 7 1 63 = true := by decide
private theorem cert_df_49_1_63_c0 : OddTinyClosure.allRange 7 18 (OddTinyClosure.checkDFLYLAt 49 7 1 63) = true := by decide
private theorem cert_df_49_1_63_c1 : OddTinyClosure.allRange 25 33 (OddTinyClosure.checkDFLYLAt 49 7 1 63) = true := by decide
private theorem cert_df_49_1_63_c2 : OddTinyClosure.allRange 58 8 (OddTinyClosure.checkDFLYLAt 49 7 1 63) = true := by decide
private theorem cert_df_49_1_63 : OddTinyClosure.checkDFLYL 49 7 1 63 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 59) rfl rfl (OddTinyClosure.allRange_append_eq (len := 51) rfl rfl (cert_df_49_1_63_c0) cert_df_49_1_63_c1) cert_df_49_1_63_c2)
private theorem cert_w_49_1_63 : OddTinyClosure.checkWorldL 49 7 1 63 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_49_1_63 cert_df_49_1_63
private theorem cert_Ord_49 : OddTinyClosure.checkOrder 49 7 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 72) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 72) rfl rfl (by rw [show 49 + 2 + 2 * 0 = 51 from rfl]; exact cert_w_49_1_51) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 71) rfl rfl (by rw [show 49 + 2 + 2 * 1 = 53 from rfl]; exact cert_w_49_1_53) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 70) rfl rfl (by rw [show 49 + 2 + 2 * 2 = 55 from rfl]; exact cert_w_49_1_55) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 69) rfl rfl (by rw [show 49 + 2 + 2 * 3 = 57 from rfl]; exact cert_w_49_1_57) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 68) rfl rfl (by rw [show 49 + 2 + 2 * 4 = 59 from rfl]; exact cert_w_49_1_59) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 67) rfl rfl (by rw [show 49 + 2 + 2 * 5 = 61 from rfl]; exact cert_w_49_1_61) (OddTinyClosure.allRange_cons_eq (lo := 6) (len1 := 66) rfl rfl (by rw [show 49 + 2 + 2 * 6 = 63 from rfl]; exact cert_w_49_1_63) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_49)))))))) (by rw [if_neg (by omega)])

private theorem cert_FA_51 : OddTinyClosure.checkFA 51 7 = true := by decide
private theorem cert_cr_51 : OddTinyClosure.allRange 8 67 (fun j => OddTinyClosure.checkCrudeL 51 1 (51 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_51_1_53_c0 : OddTinyClosure.allRange 50 75 (OddTinyClosure.checkNoDFLYLAt 51 7 1 53) = true := by decide
private theorem cert_nd_51_1_53_c1 : OddTinyClosure.allRange 125 4 (OddTinyClosure.checkNoDFLYLAt 51 7 1 53) = true := by decide
private theorem cert_nd_51_1_53_c2 : OddTinyClosure.allRange 129 4 (OddTinyClosure.checkNoDFLYLAt 51 7 1 53) = true := by decide
private theorem cert_nd_51_1_53_c3 : OddTinyClosure.allRange 133 4 (OddTinyClosure.checkNoDFLYLAt 51 7 1 53) = true := by decide
private theorem cert_nd_51_1_53_c4 : OddTinyClosure.allRange 137 4 (OddTinyClosure.checkNoDFLYLAt 51 7 1 53) = true := by decide
private theorem cert_nd_51_1_53_c5 : OddTinyClosure.allRange 141 3 (OddTinyClosure.checkNoDFLYLAt 51 7 1 53) = true := by decide
private theorem cert_nd_51_1_53_c6 : OddTinyClosure.allRange 144 3 (OddTinyClosure.checkNoDFLYLAt 51 7 1 53) = true := by decide
private theorem cert_nd_51_1_53_c7 : OddTinyClosure.allRange 147 2 (OddTinyClosure.checkNoDFLYLAt 51 7 1 53) = true := by decide
private theorem cert_nd_51_1_53 : OddTinyClosure.checkNoDFLYL 51 7 1 53 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 99) rfl rfl (OddTinyClosure.allRange_append_eq (len := 97) rfl rfl (OddTinyClosure.allRange_append_eq (len := 94) rfl rfl (OddTinyClosure.allRange_append_eq (len := 91) rfl rfl (OddTinyClosure.allRange_append_eq (len := 87) rfl rfl (OddTinyClosure.allRange_append_eq (len := 83) rfl rfl (OddTinyClosure.allRange_append_eq (len := 79) rfl rfl (cert_nd_51_1_53_c0) cert_nd_51_1_53_c1) cert_nd_51_1_53_c2) cert_nd_51_1_53_c3) cert_nd_51_1_53_c4) cert_nd_51_1_53_c5) cert_nd_51_1_53_c6) cert_nd_51_1_53_c7)
private theorem cert_df_51_1_53_c0_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 53 7) = true := by decide
private theorem cert_df_51_1_53_c0_b1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 53 7) = true := by decide
private theorem cert_df_51_1_53_c0_b2 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 53 7) = true := by decide
private theorem cert_df_51_1_53_c0_b3 : OddTinyClosure.allRange 10 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 53 7) = true := by decide
private theorem cert_df_51_1_53_c0_b4 : OddTinyClosure.allRange 11 25 (OddTinyClosure.checkDFLYLAtB 51 7 1 53 7) = true := by decide
private theorem cert_df_51_1_53_c0_b5 : OddTinyClosure.allRange 36 41 (OddTinyClosure.checkDFLYLAtB 51 7 1 53 7) = true := by decide
private theorem cert_df_51_1_53_c0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 51 7 1 53) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 70) rfl rfl (OddTinyClosure.allRange_append_eq (len := 29) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_51_1_53_c0_b0) cert_df_51_1_53_c0_b1) cert_df_51_1_53_c0_b2) cert_df_51_1_53_c0_b3) cert_df_51_1_53_c0_b4) cert_df_51_1_53_c0_b5))
private theorem cert_df_51_1_53_c1_b0 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 53 8) = true := by decide
private theorem cert_df_51_1_53_c1_b1 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 53 8) = true := by decide
private theorem cert_df_51_1_53_c1_b2 : OddTinyClosure.allRange 10 67 (OddTinyClosure.checkDFLYLAtB 51 7 1 53 8) = true := by decide
private theorem cert_df_51_1_53_c1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAt 51 7 1 53) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 69) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_51_1_53_c1_b0) cert_df_51_1_53_c1_b1) cert_df_51_1_53_c1_b2))
private theorem cert_df_51_1_53_c2 : OddTinyClosure.allRange 9 5 (OddTinyClosure.checkDFLYLAt 51 7 1 53) = true := by decide
private theorem cert_df_51_1_53_c3 : OddTinyClosure.allRange 14 20 (OddTinyClosure.checkDFLYLAt 51 7 1 53) = true := by decide
private theorem cert_df_51_1_53_c4 : OddTinyClosure.allRange 34 41 (OddTinyClosure.checkDFLYLAt 51 7 1 53) = true := by decide
private theorem cert_df_51_1_53 : OddTinyClosure.checkDFLYL 51 7 1 53 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 68) rfl rfl (OddTinyClosure.allRange_append_eq (len := 27) rfl rfl (OddTinyClosure.allRange_append_eq (len := 7) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_51_1_53_c0) cert_df_51_1_53_c1) cert_df_51_1_53_c2) cert_df_51_1_53_c3) cert_df_51_1_53_c4)
private theorem cert_w_51_1_53 : OddTinyClosure.checkWorldL 51 7 1 53 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_51_1_53 cert_df_51_1_53
private theorem cert_nd_51_1_55_c0 : OddTinyClosure.allRange 48 74 (OddTinyClosure.checkNoDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_nd_51_1_55_c1 : OddTinyClosure.allRange 122 4 (OddTinyClosure.checkNoDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_nd_51_1_55_c2 : OddTinyClosure.allRange 126 4 (OddTinyClosure.checkNoDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_nd_51_1_55_c3 : OddTinyClosure.allRange 130 4 (OddTinyClosure.checkNoDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_nd_51_1_55_c4 : OddTinyClosure.allRange 134 4 (OddTinyClosure.checkNoDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_nd_51_1_55_c5 : OddTinyClosure.allRange 138 4 (OddTinyClosure.checkNoDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_nd_51_1_55_c6 : OddTinyClosure.allRange 142 3 (OddTinyClosure.checkNoDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_nd_51_1_55_c7 : OddTinyClosure.allRange 145 1 (OddTinyClosure.checkNoDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_nd_51_1_55_c8 : OddTinyClosure.allRange 146 1 (OddTinyClosure.checkNoDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_nd_51_1_55 : OddTinyClosure.checkNoDFLYL 51 7 1 55 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 99) rfl rfl (OddTinyClosure.allRange_append_eq (len := 98) rfl rfl (OddTinyClosure.allRange_append_eq (len := 97) rfl rfl (OddTinyClosure.allRange_append_eq (len := 94) rfl rfl (OddTinyClosure.allRange_append_eq (len := 90) rfl rfl (OddTinyClosure.allRange_append_eq (len := 86) rfl rfl (OddTinyClosure.allRange_append_eq (len := 82) rfl rfl (OddTinyClosure.allRange_append_eq (len := 78) rfl rfl (cert_nd_51_1_55_c0) cert_nd_51_1_55_c1) cert_nd_51_1_55_c2) cert_nd_51_1_55_c3) cert_nd_51_1_55_c4) cert_nd_51_1_55_c5) cert_nd_51_1_55_c6) cert_nd_51_1_55_c7) cert_nd_51_1_55_c8)
private theorem cert_df_51_1_55_c0_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 7) = true := by decide
private theorem cert_df_51_1_55_c0_b1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 7) = true := by decide
private theorem cert_df_51_1_55_c0_b2 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 7) = true := by decide
private theorem cert_df_51_1_55_c0_b3 : OddTinyClosure.allRange 10 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 7) = true := by decide
private theorem cert_df_51_1_55_c0_b4 : OddTinyClosure.allRange 11 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 7) = true := by decide
private theorem cert_df_51_1_55_c0_b5 : OddTinyClosure.allRange 12 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 7) = true := by decide
private theorem cert_df_51_1_55_c0_b6 : OddTinyClosure.allRange 13 2 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 7) = true := by decide
private theorem cert_df_51_1_55_c0_b7 : OddTinyClosure.allRange 15 62 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 7) = true := by decide
private theorem cert_df_51_1_55_c0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 51 7 1 55) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 70) rfl rfl (OddTinyClosure.allRange_append_eq (len := 8) rfl rfl (OddTinyClosure.allRange_append_eq (len := 6) rfl rfl (OddTinyClosure.allRange_append_eq (len := 5) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_51_1_55_c0_b0) cert_df_51_1_55_c0_b1) cert_df_51_1_55_c0_b2) cert_df_51_1_55_c0_b3) cert_df_51_1_55_c0_b4) cert_df_51_1_55_c0_b5) cert_df_51_1_55_c0_b6) cert_df_51_1_55_c0_b7))
private theorem cert_df_51_1_55_c1_b0 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 8) = true := by decide
private theorem cert_df_51_1_55_c1_b1 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 8) = true := by decide
private theorem cert_df_51_1_55_c1_b2 : OddTinyClosure.allRange 10 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 8) = true := by decide
private theorem cert_df_51_1_55_c1_b3 : OddTinyClosure.allRange 11 2 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 8) = true := by decide
private theorem cert_df_51_1_55_c1_b4 : OddTinyClosure.allRange 13 64 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 8) = true := by decide
private theorem cert_df_51_1_55_c1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAt 51 7 1 55) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 69) rfl rfl (OddTinyClosure.allRange_append_eq (len := 5) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_51_1_55_c1_b0) cert_df_51_1_55_c1_b1) cert_df_51_1_55_c1_b2) cert_df_51_1_55_c1_b3) cert_df_51_1_55_c1_b4))
private theorem cert_df_51_1_55_c2_b0 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 9) = true := by decide
private theorem cert_df_51_1_55_c2_b1 : OddTinyClosure.allRange 10 2 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 9) = true := by decide
private theorem cert_df_51_1_55_c2_b2 : OddTinyClosure.allRange 12 65 (OddTinyClosure.checkDFLYLAtB 51 7 1 55 9) = true := by decide
private theorem cert_df_51_1_55_c2 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAt 51 7 1 55) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 68) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (cert_df_51_1_55_c2_b0) cert_df_51_1_55_c2_b1) cert_df_51_1_55_c2_b2))
private theorem cert_df_51_1_55_c3 : OddTinyClosure.allRange 10 12 (OddTinyClosure.checkDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_df_51_1_55_c4 : OddTinyClosure.allRange 22 25 (OddTinyClosure.checkDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_df_51_1_55_c5 : OddTinyClosure.allRange 47 27 (OddTinyClosure.checkDFLYLAt 51 7 1 55) = true := by decide
private theorem cert_df_51_1_55 : OddTinyClosure.checkDFLYL 51 7 1 55 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 67) rfl rfl (OddTinyClosure.allRange_append_eq (len := 40) rfl rfl (OddTinyClosure.allRange_append_eq (len := 15) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_51_1_55_c0) cert_df_51_1_55_c1) cert_df_51_1_55_c2) cert_df_51_1_55_c3) cert_df_51_1_55_c4) cert_df_51_1_55_c5)
private theorem cert_w_51_1_55 : OddTinyClosure.checkWorldL 51 7 1 55 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_51_1_55 cert_df_51_1_55
private theorem cert_nd_51_1_57_c0 : OddTinyClosure.allRange 46 95 (OddTinyClosure.checkNoDFLYLAt 51 7 1 57) = true := by decide
private theorem cert_nd_51_1_57_c1 : OddTinyClosure.allRange 141 3 (OddTinyClosure.checkNoDFLYLAt 51 7 1 57) = true := by decide
private theorem cert_nd_51_1_57_c2 : OddTinyClosure.allRange 144 1 (OddTinyClosure.checkNoDFLYLAt 51 7 1 57) = true := by decide
private theorem cert_nd_51_1_57 : OddTinyClosure.checkNoDFLYL 51 7 1 57 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 99) rfl rfl (OddTinyClosure.allRange_append_eq (len := 98) rfl rfl (cert_nd_51_1_57_c0) cert_nd_51_1_57_c1) cert_nd_51_1_57_c2)
private theorem cert_df_51_1_57_c0 : OddTinyClosure.allRange 7 17 (OddTinyClosure.checkDFLYLAt 51 7 1 57) = true := by decide
private theorem cert_df_51_1_57_c1 : OddTinyClosure.allRange 24 27 (OddTinyClosure.checkDFLYLAt 51 7 1 57) = true := by decide
private theorem cert_df_51_1_57_c2 : OddTinyClosure.allRange 51 22 (OddTinyClosure.checkDFLYLAt 51 7 1 57) = true := by decide
private theorem cert_df_51_1_57 : OddTinyClosure.checkDFLYL 51 7 1 57 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 66) rfl rfl (OddTinyClosure.allRange_append_eq (len := 44) rfl rfl (cert_df_51_1_57_c0) cert_df_51_1_57_c1) cert_df_51_1_57_c2)
private theorem cert_w_51_1_57 : OddTinyClosure.checkWorldL 51 7 1 57 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_51_1_57 cert_df_51_1_57
private theorem cert_nd_51_1_59 : OddTinyClosure.checkNoDFLYL 51 7 1 59 = true := by decide
private theorem cert_df_51_1_59_c0 : OddTinyClosure.allRange 7 17 (OddTinyClosure.checkDFLYLAt 51 7 1 59) = true := by decide
private theorem cert_df_51_1_59_c1 : OddTinyClosure.allRange 24 27 (OddTinyClosure.checkDFLYLAt 51 7 1 59) = true := by decide
private theorem cert_df_51_1_59_c2 : OddTinyClosure.allRange 51 21 (OddTinyClosure.checkDFLYLAt 51 7 1 59) = true := by decide
private theorem cert_df_51_1_59 : OddTinyClosure.checkDFLYL 51 7 1 59 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 65) rfl rfl (OddTinyClosure.allRange_append_eq (len := 44) rfl rfl (cert_df_51_1_59_c0) cert_df_51_1_59_c1) cert_df_51_1_59_c2)
private theorem cert_w_51_1_59 : OddTinyClosure.checkWorldL 51 7 1 59 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_51_1_59 cert_df_51_1_59
private theorem cert_nd_51_1_61 : OddTinyClosure.checkNoDFLYL 51 7 1 61 = true := by decide
private theorem cert_df_51_1_61_c0 : OddTinyClosure.allRange 7 17 (OddTinyClosure.checkDFLYLAt 51 7 1 61) = true := by decide
private theorem cert_df_51_1_61_c1 : OddTinyClosure.allRange 24 27 (OddTinyClosure.checkDFLYLAt 51 7 1 61) = true := by decide
private theorem cert_df_51_1_61_c2 : OddTinyClosure.allRange 51 20 (OddTinyClosure.checkDFLYLAt 51 7 1 61) = true := by decide
private theorem cert_df_51_1_61 : OddTinyClosure.checkDFLYL 51 7 1 61 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 64) rfl rfl (OddTinyClosure.allRange_append_eq (len := 44) rfl rfl (cert_df_51_1_61_c0) cert_df_51_1_61_c1) cert_df_51_1_61_c2)
private theorem cert_w_51_1_61 : OddTinyClosure.checkWorldL 51 7 1 61 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_51_1_61 cert_df_51_1_61
private theorem cert_nd_51_1_63 : OddTinyClosure.checkNoDFLYL 51 7 1 63 = true := by decide
private theorem cert_df_51_1_63_c0 : OddTinyClosure.allRange 7 17 (OddTinyClosure.checkDFLYLAt 51 7 1 63) = true := by decide
private theorem cert_df_51_1_63_c1 : OddTinyClosure.allRange 24 27 (OddTinyClosure.checkDFLYLAt 51 7 1 63) = true := by decide
private theorem cert_df_51_1_63_c2 : OddTinyClosure.allRange 51 19 (OddTinyClosure.checkDFLYLAt 51 7 1 63) = true := by decide
private theorem cert_df_51_1_63 : OddTinyClosure.checkDFLYL 51 7 1 63 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 63) rfl rfl (OddTinyClosure.allRange_append_eq (len := 44) rfl rfl (cert_df_51_1_63_c0) cert_df_51_1_63_c1) cert_df_51_1_63_c2)
private theorem cert_w_51_1_63 : OddTinyClosure.checkWorldL 51 7 1 63 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_51_1_63 cert_df_51_1_63
private theorem cert_nd_51_1_65 : OddTinyClosure.checkNoDFLYL 51 7 1 65 = true := by decide
private theorem cert_df_51_1_65_c0 : OddTinyClosure.allRange 7 17 (OddTinyClosure.checkDFLYLAt 51 7 1 65) = true := by decide
private theorem cert_df_51_1_65_c1 : OddTinyClosure.allRange 24 27 (OddTinyClosure.checkDFLYLAt 51 7 1 65) = true := by decide
private theorem cert_df_51_1_65_c2 : OddTinyClosure.allRange 51 18 (OddTinyClosure.checkDFLYLAt 51 7 1 65) = true := by decide
private theorem cert_df_51_1_65 : OddTinyClosure.checkDFLYL 51 7 1 65 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 62) rfl rfl (OddTinyClosure.allRange_append_eq (len := 44) rfl rfl (cert_df_51_1_65_c0) cert_df_51_1_65_c1) cert_df_51_1_65_c2)
private theorem cert_w_51_1_65 : OddTinyClosure.checkWorldL 51 7 1 65 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_51_1_65 cert_df_51_1_65
private theorem cert_nd_51_1_67 : OddTinyClosure.checkNoDFLYL 51 7 1 67 = true := by decide
private theorem cert_df_51_1_67_c0 : OddTinyClosure.allRange 7 17 (OddTinyClosure.checkDFLYLAt 51 7 1 67) = true := by decide
private theorem cert_df_51_1_67_c1 : OddTinyClosure.allRange 24 27 (OddTinyClosure.checkDFLYLAt 51 7 1 67) = true := by decide
private theorem cert_df_51_1_67_c2 : OddTinyClosure.allRange 51 17 (OddTinyClosure.checkDFLYLAt 51 7 1 67) = true := by decide
private theorem cert_df_51_1_67 : OddTinyClosure.checkDFLYL 51 7 1 67 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 61) rfl rfl (OddTinyClosure.allRange_append_eq (len := 44) rfl rfl (cert_df_51_1_67_c0) cert_df_51_1_67_c1) cert_df_51_1_67_c2)
private theorem cert_w_51_1_67 : OddTinyClosure.checkWorldL 51 7 1 67 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_51_1_67 cert_df_51_1_67
private theorem cert_Ord_51 : OddTinyClosure.checkOrder 51 7 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 75) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 75) rfl rfl (by rw [show 51 + 2 + 2 * 0 = 53 from rfl]; exact cert_w_51_1_53) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 74) rfl rfl (by rw [show 51 + 2 + 2 * 1 = 55 from rfl]; exact cert_w_51_1_55) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 73) rfl rfl (by rw [show 51 + 2 + 2 * 2 = 57 from rfl]; exact cert_w_51_1_57) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 72) rfl rfl (by rw [show 51 + 2 + 2 * 3 = 59 from rfl]; exact cert_w_51_1_59) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 71) rfl rfl (by rw [show 51 + 2 + 2 * 4 = 61 from rfl]; exact cert_w_51_1_61) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 70) rfl rfl (by rw [show 51 + 2 + 2 * 5 = 63 from rfl]; exact cert_w_51_1_63) (OddTinyClosure.allRange_cons_eq (lo := 6) (len1 := 69) rfl rfl (by rw [show 51 + 2 + 2 * 6 = 65 from rfl]; exact cert_w_51_1_65) (OddTinyClosure.allRange_cons_eq (lo := 7) (len1 := 68) rfl rfl (by rw [show 51 + 2 + 2 * 7 = 67 from rfl]; exact cert_w_51_1_67) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_51))))))))) (by rw [if_neg (by omega)])

private theorem cert_FA_53 : OddTinyClosure.checkFA 53 7 = true := by decide
private theorem cert_cr_53 : OddTinyClosure.allRange 7 71 (fun j => OddTinyClosure.checkCrudeL 53 1 (53 + 2 + 2 * j)) = true := by decide
private theorem cert_nd_53_1_55_c0 : OddTinyClosure.allRange 52 77 (OddTinyClosure.checkNoDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_nd_53_1_55_c1 : OddTinyClosure.allRange 129 4 (OddTinyClosure.checkNoDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_nd_53_1_55_c2 : OddTinyClosure.allRange 133 4 (OddTinyClosure.checkNoDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_nd_53_1_55_c3 : OddTinyClosure.allRange 137 3 (OddTinyClosure.checkNoDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_nd_53_1_55_c4 : OddTinyClosure.allRange 140 3 (OddTinyClosure.checkNoDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_nd_53_1_55_c5 : OddTinyClosure.allRange 143 3 (OddTinyClosure.checkNoDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_nd_53_1_55_c6 : OddTinyClosure.allRange 146 3 (OddTinyClosure.checkNoDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_nd_53_1_55_c7 : OddTinyClosure.allRange 149 3 (OddTinyClosure.checkNoDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_nd_53_1_55_c8 : OddTinyClosure.allRange 152 3 (OddTinyClosure.checkNoDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_nd_53_1_55 : OddTinyClosure.checkNoDFLYL 53 7 1 55 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 103) rfl rfl (OddTinyClosure.allRange_append_eq (len := 100) rfl rfl (OddTinyClosure.allRange_append_eq (len := 97) rfl rfl (OddTinyClosure.allRange_append_eq (len := 94) rfl rfl (OddTinyClosure.allRange_append_eq (len := 91) rfl rfl (OddTinyClosure.allRange_append_eq (len := 88) rfl rfl (OddTinyClosure.allRange_append_eq (len := 85) rfl rfl (OddTinyClosure.allRange_append_eq (len := 81) rfl rfl (cert_nd_53_1_55_c0) cert_nd_53_1_55_c1) cert_nd_53_1_55_c2) cert_nd_53_1_55_c3) cert_nd_53_1_55_c4) cert_nd_53_1_55_c5) cert_nd_53_1_55_c6) cert_nd_53_1_55_c7) cert_nd_53_1_55_c8)
private theorem cert_df_53_1_55_c0_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 7) = true := by decide
private theorem cert_df_53_1_55_c0_b1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 7) = true := by decide
private theorem cert_df_53_1_55_c0_b2 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 7) = true := by decide
private theorem cert_df_53_1_55_c0_b3 : OddTinyClosure.allRange 10 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 7) = true := by decide
private theorem cert_df_53_1_55_c0_b4 : OddTinyClosure.allRange 11 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 7) = true := by decide
private theorem cert_df_53_1_55_c0_b5 : OddTinyClosure.allRange 12 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 7) = true := by decide
private theorem cert_df_53_1_55_c0_b6 : OddTinyClosure.allRange 13 67 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 7) = true := by decide
private theorem cert_df_53_1_55_c0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 53 7 1 55) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 73) rfl rfl (OddTinyClosure.allRange_append_eq (len := 6) rfl rfl (OddTinyClosure.allRange_append_eq (len := 5) rfl rfl (OddTinyClosure.allRange_append_eq (len := 4) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_53_1_55_c0_b0) cert_df_53_1_55_c0_b1) cert_df_53_1_55_c0_b2) cert_df_53_1_55_c0_b3) cert_df_53_1_55_c0_b4) cert_df_53_1_55_c0_b5) cert_df_53_1_55_c0_b6))
private theorem cert_df_53_1_55_c1_b0 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 8) = true := by decide
private theorem cert_df_53_1_55_c1_b1 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 8) = true := by decide
private theorem cert_df_53_1_55_c1_b2 : OddTinyClosure.allRange 10 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 8) = true := by decide
private theorem cert_df_53_1_55_c1_b3 : OddTinyClosure.allRange 11 69 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 8) = true := by decide
private theorem cert_df_53_1_55_c1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAt 53 7 1 55) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 72) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_53_1_55_c1_b0) cert_df_53_1_55_c1_b1) cert_df_53_1_55_c1_b2) cert_df_53_1_55_c1_b3))
private theorem cert_df_53_1_55_c2_b0 : OddTinyClosure.allRange 9 2 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 9) = true := by decide
private theorem cert_df_53_1_55_c2_b1 : OddTinyClosure.allRange 11 69 (OddTinyClosure.checkDFLYLAtB 53 7 1 55 9) = true := by decide
private theorem cert_df_53_1_55_c2 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAt 53 7 1 55) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 71) rfl rfl (cert_df_53_1_55_c2_b0) cert_df_53_1_55_c2_b1))
private theorem cert_df_53_1_55_c3 : OddTinyClosure.allRange 10 13 (OddTinyClosure.checkDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_df_53_1_55_c4 : OddTinyClosure.allRange 23 24 (OddTinyClosure.checkDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_df_53_1_55_c5 : OddTinyClosure.allRange 47 31 (OddTinyClosure.checkDFLYLAt 53 7 1 55) = true := by decide
private theorem cert_df_53_1_55 : OddTinyClosure.checkDFLYL 53 7 1 55 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 71) rfl rfl (OddTinyClosure.allRange_append_eq (len := 40) rfl rfl (OddTinyClosure.allRange_append_eq (len := 16) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_53_1_55_c0) cert_df_53_1_55_c1) cert_df_53_1_55_c2) cert_df_53_1_55_c3) cert_df_53_1_55_c4) cert_df_53_1_55_c5)
private theorem cert_w_53_1_55 : OddTinyClosure.checkWorldL 53 7 1 55 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_53_1_55 cert_df_53_1_55
private theorem cert_nd_53_1_57_c0 : OddTinyClosure.allRange 50 81 (OddTinyClosure.checkNoDFLYLAt 53 7 1 57) = true := by decide
private theorem cert_nd_53_1_57_c1 : OddTinyClosure.allRange 131 4 (OddTinyClosure.checkNoDFLYLAt 53 7 1 57) = true := by decide
private theorem cert_nd_53_1_57_c2 : OddTinyClosure.allRange 135 4 (OddTinyClosure.checkNoDFLYLAt 53 7 1 57) = true := by decide
private theorem cert_nd_53_1_57_c3 : OddTinyClosure.allRange 139 3 (OddTinyClosure.checkNoDFLYLAt 53 7 1 57) = true := by decide
private theorem cert_nd_53_1_57_c4 : OddTinyClosure.allRange 142 3 (OddTinyClosure.checkNoDFLYLAt 53 7 1 57) = true := by decide
private theorem cert_nd_53_1_57_c5 : OddTinyClosure.allRange 145 3 (OddTinyClosure.checkNoDFLYLAt 53 7 1 57) = true := by decide
private theorem cert_nd_53_1_57_c6 : OddTinyClosure.allRange 148 3 (OddTinyClosure.checkNoDFLYLAt 53 7 1 57) = true := by decide
private theorem cert_nd_53_1_57_c7 : OddTinyClosure.allRange 151 2 (OddTinyClosure.checkNoDFLYLAt 53 7 1 57) = true := by decide
private theorem cert_nd_53_1_57 : OddTinyClosure.checkNoDFLYL 53 7 1 57 = true := OddTinyClosure.checkNoDFLYL_of_range rfl rfl (OddTinyClosure.allRange_append_eq (len := 103) rfl rfl (OddTinyClosure.allRange_append_eq (len := 101) rfl rfl (OddTinyClosure.allRange_append_eq (len := 98) rfl rfl (OddTinyClosure.allRange_append_eq (len := 95) rfl rfl (OddTinyClosure.allRange_append_eq (len := 92) rfl rfl (OddTinyClosure.allRange_append_eq (len := 89) rfl rfl (OddTinyClosure.allRange_append_eq (len := 85) rfl rfl (cert_nd_53_1_57_c0) cert_nd_53_1_57_c1) cert_nd_53_1_57_c2) cert_nd_53_1_57_c3) cert_nd_53_1_57_c4) cert_nd_53_1_57_c5) cert_nd_53_1_57_c6) cert_nd_53_1_57_c7)
private theorem cert_df_53_1_57_c0_b0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 57 7) = true := by decide
private theorem cert_df_53_1_57_c0_b1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 57 7) = true := by decide
private theorem cert_df_53_1_57_c0_b2 : OddTinyClosure.allRange 9 1 (OddTinyClosure.checkDFLYLAtB 53 7 1 57 7) = true := by decide
private theorem cert_df_53_1_57_c0_b3 : OddTinyClosure.allRange 10 70 (OddTinyClosure.checkDFLYLAtB 53 7 1 57 7) = true := by decide
private theorem cert_df_53_1_57_c0 : OddTinyClosure.allRange 7 1 (OddTinyClosure.checkDFLYLAt 53 7 1 57) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 73) rfl rfl (OddTinyClosure.allRange_append_eq (len := 3) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_53_1_57_c0_b0) cert_df_53_1_57_c0_b1) cert_df_53_1_57_c0_b2) cert_df_53_1_57_c0_b3))
private theorem cert_df_53_1_57_c1_b0 : OddTinyClosure.allRange 8 2 (OddTinyClosure.checkDFLYLAtB 53 7 1 57 8) = true := by decide
private theorem cert_df_53_1_57_c1_b1 : OddTinyClosure.allRange 10 70 (OddTinyClosure.checkDFLYLAtB 53 7 1 57 8) = true := by decide
private theorem cert_df_53_1_57_c1 : OddTinyClosure.allRange 8 1 (OddTinyClosure.checkDFLYLAt 53 7 1 57) = true := OddTinyClosure.allRange_single (OddTinyClosure.checkDFLYLAt_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 72) rfl rfl (cert_df_53_1_57_c1_b0) cert_df_53_1_57_c1_b1))
private theorem cert_df_53_1_57_c2 : OddTinyClosure.allRange 9 17 (OddTinyClosure.checkDFLYLAt 53 7 1 57) = true := by decide
private theorem cert_df_53_1_57_c3 : OddTinyClosure.allRange 26 26 (OddTinyClosure.checkDFLYLAt 53 7 1 57) = true := by decide
private theorem cert_df_53_1_57_c4 : OddTinyClosure.allRange 52 25 (OddTinyClosure.checkDFLYLAt 53 7 1 57) = true := by decide
private theorem cert_df_53_1_57 : OddTinyClosure.checkDFLYL 53 7 1 57 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 70) rfl rfl (OddTinyClosure.allRange_append_eq (len := 45) rfl rfl (OddTinyClosure.allRange_append_eq (len := 19) rfl rfl (OddTinyClosure.allRange_append_eq (len := 2) rfl rfl (cert_df_53_1_57_c0) cert_df_53_1_57_c1) cert_df_53_1_57_c2) cert_df_53_1_57_c3) cert_df_53_1_57_c4)
private theorem cert_w_53_1_57 : OddTinyClosure.checkWorldL 53 7 1 57 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_53_1_57 cert_df_53_1_57
private theorem cert_nd_53_1_59 : OddTinyClosure.checkNoDFLYL 53 7 1 59 = true := by decide
private theorem cert_df_53_1_59_c0 : OddTinyClosure.allRange 7 16 (OddTinyClosure.checkDFLYLAt 53 7 1 59) = true := by decide
private theorem cert_df_53_1_59_c1 : OddTinyClosure.allRange 23 24 (OddTinyClosure.checkDFLYLAt 53 7 1 59) = true := by decide
private theorem cert_df_53_1_59_c2 : OddTinyClosure.allRange 47 29 (OddTinyClosure.checkDFLYLAt 53 7 1 59) = true := by decide
private theorem cert_df_53_1_59 : OddTinyClosure.checkDFLYL 53 7 1 59 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 69) rfl rfl (OddTinyClosure.allRange_append_eq (len := 40) rfl rfl (cert_df_53_1_59_c0) cert_df_53_1_59_c1) cert_df_53_1_59_c2)
private theorem cert_w_53_1_59 : OddTinyClosure.checkWorldL 53 7 1 59 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_53_1_59 cert_df_53_1_59
private theorem cert_nd_53_1_61 : OddTinyClosure.checkNoDFLYL 53 7 1 61 = true := by decide
private theorem cert_df_53_1_61_c0 : OddTinyClosure.allRange 7 16 (OddTinyClosure.checkDFLYLAt 53 7 1 61) = true := by decide
private theorem cert_df_53_1_61_c1 : OddTinyClosure.allRange 23 24 (OddTinyClosure.checkDFLYLAt 53 7 1 61) = true := by decide
private theorem cert_df_53_1_61_c2 : OddTinyClosure.allRange 47 28 (OddTinyClosure.checkDFLYLAt 53 7 1 61) = true := by decide
private theorem cert_df_53_1_61 : OddTinyClosure.checkDFLYL 53 7 1 61 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 68) rfl rfl (OddTinyClosure.allRange_append_eq (len := 40) rfl rfl (cert_df_53_1_61_c0) cert_df_53_1_61_c1) cert_df_53_1_61_c2)
private theorem cert_w_53_1_61 : OddTinyClosure.checkWorldL 53 7 1 61 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_53_1_61 cert_df_53_1_61
private theorem cert_nd_53_1_63 : OddTinyClosure.checkNoDFLYL 53 7 1 63 = true := by decide
private theorem cert_df_53_1_63_c0 : OddTinyClosure.allRange 7 16 (OddTinyClosure.checkDFLYLAt 53 7 1 63) = true := by decide
private theorem cert_df_53_1_63_c1 : OddTinyClosure.allRange 23 24 (OddTinyClosure.checkDFLYLAt 53 7 1 63) = true := by decide
private theorem cert_df_53_1_63_c2 : OddTinyClosure.allRange 47 27 (OddTinyClosure.checkDFLYLAt 53 7 1 63) = true := by decide
private theorem cert_df_53_1_63 : OddTinyClosure.checkDFLYL 53 7 1 63 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 67) rfl rfl (OddTinyClosure.allRange_append_eq (len := 40) rfl rfl (cert_df_53_1_63_c0) cert_df_53_1_63_c1) cert_df_53_1_63_c2)
private theorem cert_w_53_1_63 : OddTinyClosure.checkWorldL 53 7 1 63 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_53_1_63 cert_df_53_1_63
private theorem cert_nd_53_1_65 : OddTinyClosure.checkNoDFLYL 53 7 1 65 = true := by decide
private theorem cert_df_53_1_65_c0 : OddTinyClosure.allRange 7 16 (OddTinyClosure.checkDFLYLAt 53 7 1 65) = true := by decide
private theorem cert_df_53_1_65_c1 : OddTinyClosure.allRange 23 24 (OddTinyClosure.checkDFLYLAt 53 7 1 65) = true := by decide
private theorem cert_df_53_1_65_c2 : OddTinyClosure.allRange 47 26 (OddTinyClosure.checkDFLYLAt 53 7 1 65) = true := by decide
private theorem cert_df_53_1_65 : OddTinyClosure.checkDFLYL 53 7 1 65 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 66) rfl rfl (OddTinyClosure.allRange_append_eq (len := 40) rfl rfl (cert_df_53_1_65_c0) cert_df_53_1_65_c1) cert_df_53_1_65_c2)
private theorem cert_w_53_1_65 : OddTinyClosure.checkWorldL 53 7 1 65 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_53_1_65 cert_df_53_1_65
private theorem cert_nd_53_1_67 : OddTinyClosure.checkNoDFLYL 53 7 1 67 = true := by decide
private theorem cert_df_53_1_67_c0 : OddTinyClosure.allRange 7 16 (OddTinyClosure.checkDFLYLAt 53 7 1 67) = true := by decide
private theorem cert_df_53_1_67_c1 : OddTinyClosure.allRange 23 24 (OddTinyClosure.checkDFLYLAt 53 7 1 67) = true := by decide
private theorem cert_df_53_1_67_c2 : OddTinyClosure.allRange 47 25 (OddTinyClosure.checkDFLYLAt 53 7 1 67) = true := by decide
private theorem cert_df_53_1_67 : OddTinyClosure.checkDFLYL 53 7 1 67 = true := OddTinyClosure.checkDFLYL_of_range (by decide) (OddTinyClosure.allRange_append_eq (len := 65) rfl rfl (OddTinyClosure.allRange_append_eq (len := 40) rfl rfl (cert_df_53_1_67_c0) cert_df_53_1_67_c1) cert_df_53_1_67_c2)
private theorem cert_w_53_1_67 : OddTinyClosure.checkWorldL 53 7 1 67 = true := OddTinyClosure.checkWorldL_of_parts cert_nd_53_1_67 cert_df_53_1_67
private theorem cert_Ord_53 : OddTinyClosure.checkOrder 53 7 = true := OddTinyClosure.checkOrder_of_parts_len (cntL := 78) rfl (OddTinyClosure.allRange_cons_eq (lo := 0) (len1 := 78) rfl rfl (by rw [show 53 + 2 + 2 * 0 = 55 from rfl]; exact cert_w_53_1_55) (OddTinyClosure.allRange_cons_eq (lo := 1) (len1 := 77) rfl rfl (by rw [show 53 + 2 + 2 * 1 = 57 from rfl]; exact cert_w_53_1_57) (OddTinyClosure.allRange_cons_eq (lo := 2) (len1 := 76) rfl rfl (by rw [show 53 + 2 + 2 * 2 = 59 from rfl]; exact cert_w_53_1_59) (OddTinyClosure.allRange_cons_eq (lo := 3) (len1 := 75) rfl rfl (by rw [show 53 + 2 + 2 * 3 = 61 from rfl]; exact cert_w_53_1_61) (OddTinyClosure.allRange_cons_eq (lo := 4) (len1 := 74) rfl rfl (by rw [show 53 + 2 + 2 * 4 = 63 from rfl]; exact cert_w_53_1_63) (OddTinyClosure.allRange_cons_eq (lo := 5) (len1 := 73) rfl rfl (by rw [show 53 + 2 + 2 * 5 = 65 from rfl]; exact cert_w_53_1_65) (OddTinyClosure.allRange_cons_eq (lo := 6) (len1 := 72) rfl rfl (by rw [show 53 + 2 + 2 * 6 = 67 from rfl]; exact cert_w_53_1_67) (OddTinyClosure.allRange_mono (fun _ h => OddTinyClosure.checkWorldL_of_crude h) cert_cr_53)))))))) (by rw [if_neg (by omega)])


theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro hdfl hwill hvz heo hcr n m hn hnhi hodd hm_lo hm_hi G _ hind hno L1 hne1 f1 hL1_ge hL1_odd hf1 hmin1 hrem
  have hn11 : 11 ≤ n := by omega
  have hn53 : n ≤ 53 := by omega
  have heO_pair := heo n m hn11 hn53 hodd hm_lo hm_hi G L1 f1 hL1_ge hL1_odd hf1 hmin1
  have heO_or : (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ OddTinyClosure.eOClean n L1 := by
    unfold OddTinyClosure.eOClean
    dsimp only
    split_ifs with h11
    · exact le_min heO_pair.1 (heO_pair.2 h11.1 h11.2)
    · exact heO_pair.1
  have hcr_all := hcr n m hn11 hn53 hodd hm_lo hm_hi G L1 f1 hL1_ge hL1_odd hf1 hmin1
  have hodd_copy := hodd
  rcases hodd with ⟨k, rfl⟩
  have hk_lo : 15 ≤ k := by omega
  have hk_hi : k ≤ 26 := by omega
  interval_cases k
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_31 cert_Ord_31
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_33 cert_Ord_33
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_35 cert_Ord_35
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_37 cert_Ord_37
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_39 cert_Ord_39
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_41 cert_Ord_41
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_43 cert_Ord_43
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_45 cert_Ord_45
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_47 cert_Ord_47
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_49 cert_Ord_49
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_51 cert_Ord_51
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
  · exact OddTinyClosure.close_order_of_certs hn11 hn53 hodd_copy (by decide) cert_FA_53 cert_Ord_53
      hm_lo hm_hi G hind hno L1 f1 hL1_ge hL1_odd hf1 hmin1 hrem hvz heO_or hcr_all.1 hcr_all.2.1 hcr_all.2.2 hdfl hwill
