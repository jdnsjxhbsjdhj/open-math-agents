import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R2

/-!
# Proof of `opg-subgraph-of-large-average-degree-and-large-average-degree.R2.H2.R2.H1`

Every finite simple graph with sufficiently large average degree contains a nonempty bipartite
subgraph of average degree at least `k` and girth greater than `5` (i.e., `C₄`-free).

We formalize the short proof of Kühn–Osthus's theorem from Section 2 of Montgomery, Pokrovskiy,
and Sudakov, *$C_4$-free subgraphs with large average degree*, arXiv:2004.03564 (2020), using
explicit integer power parameters (`m^20`, `m^15`, `m^5`, `m^4`) and an exact finite Bernoulli
powerset average in place of measure-theoretic probability:
1. `BipSub`: explicit bipartite subgraphs with disjoint parts `A, B` and directed edge set
   `E ⊆ A ×ˢ B`, with conversion to `SimpleGraph.Subgraph` showing `C4Free → 5 < egirth`.
2. `exists_bipSub_half_edges`: finite averaging over `V → Bool` produces a spanning bipartite
   subgraph retaining at least half of all edges.
3. `c4Free_of_biclique`: affine plane `AG(2, q)` incidence graph inside `K_{q², q²}` for prime
   `q ≥ k` gives a `C₄`-free bipartite subgraph of average degree `q ≥ k`.
4. `twocases` (MPS Lemma 2.2): iterative codegree-pruning dichotomy on a bipartite graph.
5. `prob_c4_free` (MPS Lemma 2.3): exact weighted sum over `E.powerset` with `p = 3 / m^10`
   followed by deleting one edge per `C₄`.
6. `cor_step` (MPS Corollary 2.4): minimum-degree pruning, degree capping on the larger part,
   and combining `twocases` with `prob_c4_free`.
7. `OMA.solution`: iterating `cor_step` `2 * q^2` times yields either the desired `C₄`-free
   bipartite subgraph or a `K_{q², q²}` biclique handled by `c4Free_of_biclique`.
-/

namespace C4FreeAvgDeg

open SimpleGraph Finset
open scoped BigOperators

/-! ### Part 1: Explicit Bipartite Subgraphs and `egirth > 5` -/

/-- A bipartite subgraph of `G` with explicit disjoint finite parts `A, B` and edge set
`E ⊆ A ×ˢ B` whose pairs are adjacent in `G`. -/
structure BipSub {V : Type*} [DecidableEq V] (G : SimpleGraph V) where
  A : Finset V
  B : Finset V
  disj : Disjoint A B
  E : Finset (V × V)
  sub : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2

namespace BipSub

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Swap the two vertex classes of a `BipSub`. -/
def swap (H : BipSub G) : BipSub G where
  A := H.B
  B := H.A
  disj := H.disj.symm
  E := H.E.image Prod.swap
  sub := by
    intro p hp
    rcases mem_image.mp hp with ⟨q, hq, rfl⟩
    obtain ⟨hqA, hqB, hadj⟩ := H.sub q hq
    exact ⟨hqB, hqA, hadj.symm⟩

lemma swap_E_card (H : BipSub G) : H.swap.E.card = H.E.card :=
  card_image_of_injective H.E Prod.swap_injective

/-- Induced bipartite subgraph of `G` between two disjoint vertex sets `A` and `B`. -/
def induced (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (hdisj : Disjoint A B) :
    BipSub G where
  A := A
  B := B
  disj := hdisj
  E := (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)
  sub := by
    intro p hp
    simp only [mem_filter, mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩

/-- `C₄`-freeness expressed directly on the directed edge set `H.E ⊆ A ×ˢ B`. -/
def C4Free (H : BipSub G) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : V, a₁ ≠ a₂ → b₁ ≠ b₂ →
    ¬ ((a₁, b₁) ∈ H.E ∧ (a₁, b₂) ∈ H.E ∧ (a₂, b₁) ∈ H.E ∧ (a₂, b₂) ∈ H.E)

lemma mem_A_not_B (H : BipSub G) {x : V} (hx : x ∈ H.A) : x ∉ H.B :=
  Finset.disjoint_left.mp H.disj hx

lemma mem_B_not_A (H : BipSub G) {x : V} (hx : x ∈ H.B) : x ∉ H.A :=
  Finset.disjoint_right.mp H.disj hx

/-- Convert a `BipSub G` into a `SimpleGraph.Subgraph G`. -/
def toSubgraph (H : BipSub G) : G.Subgraph where
  verts := (H.A ∪ H.B : Finset V)
  Adj u v := (u, v) ∈ H.E ∨ (v, u) ∈ H.E
  adj_sub := by
    intro u v huv
    rcases huv with h | h
    · exact (H.sub _ h).2.2
    · exact (H.sub _ h).2.2.symm
  edge_vert := by
    intro u v huv
    simp only [mem_coe, mem_union]
    rcases huv with h | h
    · exact Or.inl (H.sub _ h).1
    · exact Or.inr (H.sub _ h).2.1
  symm := ⟨fun _ _ huv => huv.symm⟩

lemma toSubgraph_verts_ncard (H : BipSub G) :
    H.toSubgraph.verts.ncard = H.A.card + H.B.card := by
  change ((H.A ∪ H.B : Finset V) : Set V).ncard = H.A.card + H.B.card
  rw [Set.ncard_coe_finset, card_union_of_disjoint H.disj]

lemma toSubgraph_edgeSet_ncard (H : BipSub G) :
    H.toSubgraph.edgeSet.ncard = H.E.card := by
  have heq : H.toSubgraph.edgeSet = ((H.E.image (fun p => s(p.1, p.2)) : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Subgraph.mem_edgeSet, toSubgraph, mem_coe, mem_image, Prod.exists, Sym2.eq_iff]
      constructor
      · rintro (h | h)
        · exact ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨v, u, h, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl hab
        · exact Or.inr hab
  rw [heq, Set.ncard_coe_finset]
  refine card_image_of_injOn ?_
  intro p hp q hq hpq
  have hp' := H.sub p hp
  have hq' := H.sub q hq
  rw [Sym2.eq_iff] at hpq
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    exact H.mem_A_not_B hp'.1 (h1 ▸ hq'.2.1)

lemma toSubgraph_isBipartite (H : BipSub G) : H.toSubgraph.coe.IsBipartite := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun x => if x.val ∈ H.A then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy
  change (x.val, y.val) ∈ H.E ∨ (y.val, x.val) ∈ H.E at hxy
  rcases hxy with h | h
  · have hx := (H.sub _ h).1
    have hy := H.mem_B_not_A (H.sub _ h).2.1
    simp [hx, hy]
  · have hy := (H.sub _ h).1
    have hx := H.mem_B_not_A (H.sub _ h).2.1
    simp [hx, hy]

lemma toSubgraph_egirth_gt_five (H : BipSub G) (hc4 : H.C4Free) :
    (5 : ℕ∞) < H.toSubgraph.coe.egirth := by
  classical
  by_contra hle
  push Not at hle
  have hnot : ¬ H.toSubgraph.coe.IsAcyclic := by
    intro ha
    rw [ha.egirth_eq_top] at hle
    simp at hle
  obtain ⟨a, w, hw, hlen⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot
  have hw_le5 : w.length ≤ 5 := by
    rw [hlen] at hle
    exact_mod_cast hle
  have hw_ge3 : 3 ≤ w.length := hw.three_le_length
  have hw_even : Even w.length :=
    two_colorable_iff_forall_loop_even.mp H.toSubgraph_isBipartite a w
  have hw_eq4 : w.length = 4 := by
    obtain ⟨r, hr⟩ := hw_even
    omega
  cases w with
  | nil => simp at hw_eq4
  | cons h01 w1 =>
    cases w1 with
    | nil => simp at hw_eq4
    | cons h12 w2 =>
      cases w2 with
      | nil => simp at hw_eq4
      | cons h23 w3 =>
        cases w3 with
        | nil => simp at hw_eq4
        | cons h34 w4 =>
          cases w4 with
          | cons _ _ => simp at hw_eq4
          | nil =>
            rename_i v1 v2 v3
            have hnodup := hw.support_nodup
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil,
              or_false, not_or] at hnodup
            have hv1v3 : v1 ≠ v3 := hnodup.1.2.1
            have hv2a : v2 ≠ a := hnodup.2.1.2
            have hv1v3' : v1.val ≠ v3.val := fun h => hv1v3 (Subtype.ext h)
            have hv2a' : v2.val ≠ a.val := fun h => hv2a (Subtype.ext h)
            change (a.val, v1.val) ∈ H.E ∨ (v1.val, a.val) ∈ H.E at h01
            change (v1.val, v2.val) ∈ H.E ∨ (v2.val, v1.val) ∈ H.E at h12
            change (v2.val, v3.val) ∈ H.E ∨ (v3.val, v2.val) ∈ H.E at h23
            change (v3.val, a.val) ∈ H.E ∨ (a.val, v3.val) ∈ H.E at h34
            rcases h01 with h01 | h01
            · have haA := (H.sub _ h01).1
              have hv1B := (H.sub _ h01).2.1
              have h21 : (v2.val, v1.val) ∈ H.E :=
                h12.resolve_left (fun h => H.mem_B_not_A hv1B (H.sub _ h).1)
              have hv2A := (H.sub _ h21).1
              have h23' : (v2.val, v3.val) ∈ H.E :=
                h23.resolve_right (fun h => H.mem_A_not_B hv2A (H.sub _ h).2.1)
              have h03 : (a.val, v3.val) ∈ H.E :=
                h34.resolve_left (fun h => H.mem_A_not_B haA (H.sub _ h).2.1)
              exact hc4 a.val v2.val v1.val v3.val hv2a'.symm hv1v3' ⟨h01, h03, h21, h23'⟩
            · have hv1A := (H.sub _ h01).1
              have haB := (H.sub _ h01).2.1
              have h12' : (v1.val, v2.val) ∈ H.E :=
                h12.resolve_right (fun h => H.mem_A_not_B hv1A (H.sub _ h).2.1)
              have hv2B := (H.sub _ h12').2.1
              have h32 : (v3.val, v2.val) ∈ H.E :=
                h23.resolve_left (fun h => H.mem_B_not_A hv2B (H.sub _ h).1)
              have h30 : (v3.val, a.val) ∈ H.E :=
                h34.resolve_right (fun h => H.mem_B_not_A haB (H.sub _ h).1)
              exact hc4 v1.val v3.val a.val v2.val hv1v3' hv2a'.symm ⟨h01, h12', h30, h32⟩

lemma to_goal (H : BipSub G) (k : ℕ) (hc4 : H.C4Free)
    (hne : 0 < H.A.card + H.B.card)
    (hd : k * (H.A.card + H.B.card) ≤ 2 * H.E.card) :
    ∃ K : G.Subgraph, K.verts.Nonempty ∧ K.coe.IsBipartite ∧
      (k : ℝ) ≤ 2 * (K.edgeSet.ncard : ℝ) / (K.verts.ncard : ℝ) ∧ (5 : ℕ∞) < K.coe.egirth := by
  refine ⟨H.toSubgraph, ?_, H.toSubgraph_isBipartite, ?_, H.toSubgraph_egirth_gt_five hc4⟩
  · have hpos : 0 < (H.A ∪ H.B).card := by rwa [card_union_of_disjoint H.disj]
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    exact ⟨v, mem_coe.mpr hv⟩
  · rw [H.toSubgraph_edgeSet_ncard, H.toSubgraph_verts_ncard]
    have hpos : (0 : ℝ) < (H.A.card + H.B.card : ℕ) := by exact_mod_cast hne
    rw [le_div_iff₀ (by exact_mod_cast hne : (0 : ℝ) < ((H.A.card + H.B.card : ℕ) : ℝ))]
    have hd' : ((k * (H.A.card + H.B.card) : ℕ) : ℝ) ≤ ((2 * H.E.card : ℕ) : ℝ) := by
      exact_mod_cast hd
    push_cast at hd' ⊢
    linarith

end BipSub

/-! ### Part 2: Spanning Bipartite Subgraph with Half the Edges -/

/-- Every finite simple graph has a spanning bipartite subgraph with at least half its edges. -/
lemma exists_bipSub_half_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ H : BipSub G, H.A.card + H.B.card = Fintype.card V ∧
      G.edgeSet.ncard ≤ 2 * H.E.card := by
  classical
  let cross (c : V → Bool) (e : Sym2 V) : Prop :=
    Sym2.lift ⟨fun u v => c u ≠ c v, fun _ _ => propext ne_comm⟩ e
  have hhalf : ∀ e ∈ G.edgeFinset,
      2 * (Finset.univ.filter (fun c : V → Bool => cross c e)).card =
        Fintype.card (V → Bool) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      let S1 := Finset.univ.filter (fun c : V → Bool => c u ≠ c v)
      let S2 := Finset.univ.filter (fun c : V → Bool => c u = c v)
      have hcard_eq : S1.card = S2.card := by
        refine Finset.card_bij (fun c _ => Function.update c u (!c u)) ?_ ?_ ?_
        · intro c hc
          simp only [S1, S2, mem_filter, mem_univ, true_and] at hc ⊢
          rw [Function.update_self, Function.update_of_ne huv.symm]
          cases hcu : c u <;> cases hcv : c v <;> simp_all
        · intro c₁ _ c₂ _ h
          funext w
          by_cases hw : w = u
          · subst hw
            have := congrFun h w
            simp only [Function.update_self] at this
            cases h1 : c₁ w <;> cases h2 : c₂ w <;> simp_all
          · have := congrFun h w
            simpa [Function.update_of_ne hw] using this
        · intro c hc
          refine ⟨Function.update c u (!c u), ?_, ?_⟩
          · simp only [S1, S2, mem_filter, mem_univ, true_and] at hc ⊢
            rw [Function.update_self, Function.update_of_ne huv.symm]
            cases hcu : c u <;> cases hcv : c v <;> simp_all
          · funext w
            by_cases hw : w = u
            · subst hw; simp [Function.update_self]
            · simp [Function.update_of_ne hw]
      have hsum : S1.card + S2.card = Fintype.card (V → Bool) := by
        rw [← card_union_of_disjoint]
        · convert Finset.card_univ (α := V → Bool)
          ext c
          simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and]
          exact iff_true_intro (em' (c u = c v))
        · rw [Finset.disjoint_left]
          intro c h1 h2
          simp only [S1, S2, mem_filter, mem_univ, true_and] at h1 h2
          exact h1 h2
      have hS1_eq : Finset.univ.filter (fun c : V → Bool => cross c s(u, v)) = S1 := by
        ext c
        dsimp only [S1]
        rw [mem_filter, mem_filter]
        simp only [cross, Sym2.lift_mk]
      rw [hS1_eq]
      omega
  have hsum_all :
      ∑ c : V → Bool, 2 * (G.edgeFinset.filter (fun e => cross c e)).card =
        Fintype.card (V → Bool) * G.edgeFinset.card := by
    calc
      ∑ c : V → Bool, 2 * (G.edgeFinset.filter (fun e => cross c e)).card
          = 2 * ∑ c : V → Bool, ∑ e ∈ G.edgeFinset, if cross c e then 1 else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.card_filter]
      _ = 2 * ∑ e ∈ G.edgeFinset, ∑ c : V → Bool, if cross c e then 1 else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ e ∈ G.edgeFinset, 2 * (Finset.univ.filter (fun c : V → Bool => cross c e)).card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.card_filter]
      _ = ∑ _e ∈ G.edgeFinset, Fintype.card (V → Bool) :=
            Finset.sum_congr rfl hhalf
      _ = Fintype.card (V → Bool) * G.edgeFinset.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, mem_univ _⟩
  obtain ⟨c, _, hcmax⟩ := Finset.exists_max_image Finset.univ
    (fun c : V → Bool => (G.edgeFinset.filter (fun e => cross c e)).card) hne
  have hc_ge : G.edgeFinset.card ≤ 2 * (G.edgeFinset.filter (fun e => cross c e)).card := by
    have hle : ∑ c' : V → Bool, 2 * (G.edgeFinset.filter (fun e => cross c' e)).card ≤
        Fintype.card (V → Bool) * (2 * (G.edgeFinset.filter (fun e => cross c e)).card) := by
      calc
        ∑ c' : V → Bool, 2 * (G.edgeFinset.filter (fun e => cross c' e)).card
            ≤ ∑ _c' : V → Bool, 2 * (G.edgeFinset.filter (fun e => cross c e)).card :=
              Finset.sum_le_sum fun c' _ => Nat.mul_le_mul_left 2 (hcmax c' (mem_univ c'))
        _ = Fintype.card (V → Bool) * (2 * (G.edgeFinset.filter (fun e => cross c e)).card) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hsum_all] at hle
    exact Nat.le_of_mul_le_mul_left hle Fintype.card_pos
  let A : Finset V := Finset.univ.filter (fun v => c v = false)
  let B : Finset V := Finset.univ.filter (fun v => c v = true)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A, B, mem_filter, mem_univ, true_and] at hvA hvB
    rw [hvA] at hvB; contradiction
  have hAB : A.card + B.card = Fintype.card V := by
    rw [← card_union_of_disjoint hdisj]
    convert Finset.card_univ (α := V)
    ext v
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
    cases c v <;> simp
  let H : BipSub G := BipSub.induced G A B hdisj
  have hEcard : H.E.card = (G.edgeFinset.filter (fun e => cross c e)).card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [H, BipSub.induced, mem_filter, mem_product, A, B, mem_univ, true_and] at hp
      simp only [mem_filter, G.mem_edgeFinset]
      refine ⟨hp.2, ?_⟩
      change c p.1 ≠ c p.2
      rw [hp.1.1, hp.1.2]; decide
    · intro p hp q hq hpq
      have hp' := H.sub p hp
      have hq' := H.sub q hq
      rw [Sym2.eq_iff] at hpq
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact H.mem_A_not_B hp'.1 (h1 ▸ hq'.2.1)
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_filter, G.mem_edgeFinset] at he
        have huv : c u ≠ c v := he.2
        have hadj : G.Adj u v := G.mem_edgeSet.mp he.1
        cases hcu : c u <;> cases hcv : c v
        · exact (huv (by rw [hcu, hcv])).elim
        · refine ⟨(u, v), ?_, rfl⟩
          simp [H, BipSub.induced, A, B, hcu, hcv, hadj]
        · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
          simp [H, BipSub.induced, A, B, hcu, hcv, hadj.symm]
        · exact (huv (by rw [hcu, hcv])).elim
  refine ⟨H, hAB, ?_⟩
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hEcard]
  exact hc_ge

/-! ### Part 3: Affine Plane `AG(2, q)` inside `K_{q², q²}` (MPS Lemma 2.1) -/

/-- Inside any complete bipartite subgraph `K_{q², q²}` of `G` (for prime `q`), the point-line
incidence graph of the affine plane `AG(2, q)` yields a `C₄`-free bipartite subgraph of `G`
with average degree `q`. -/
lemma c4Free_of_biclique {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (q : ℕ) [Fact q.Prime] (X Y : Finset V) (hdisj : Disjoint X Y)
    (hX : q ^ 2 ≤ X.card) (hY : q ^ 2 ≤ Y.card)
    (hcomplete : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ∃ H : BipSub G, H.C4Free ∧ 0 < H.A.card + H.B.card ∧
      q * (H.A.card + H.B.card) ≤ 2 * H.E.card := by
  classical
  obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq hX
  obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq hY
  have hdisj' : Disjoint X' Y' := hdisj.mono hX'sub hY'sub
  have hcard_pair : Fintype.card (ZMod q × ZMod q) = q ^ 2 := by
    simp [ZMod.card, sq]
  have eX : ZMod q × ZMod q ≃ X' :=
    Fintype.equivOfCardEq (by rw [hcard_pair, Fintype.card_coe, hX'card])
  have eY : ZMod q × ZMod q ≃ Y' :=
    Fintype.equivOfCardEq (by rw [hcard_pair, Fintype.card_coe, hY'card])
  let φ : ZMod q × ZMod q × ZMod q → V × V :=
    fun ⟨x, a, b⟩ => ((eX (x, a * x + b)).val, (eY (a, b)).val)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨x₁, a₁, b₁⟩ ⟨x₂, a₂, b₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    have hXeq : (x₁, a₁ * x₁ + b₁) = (x₂, a₂ * x₂ + b₂) := eX.injective (Subtype.ext h.1)
    have hYeq : (a₁, b₁) = (a₂, b₂) := eY.injective (Subtype.ext h.2)
    simp only [Prod.mk.injEq] at hXeq hYeq
    exact Prod.ext hXeq.1 (Prod.ext hYeq.1 hYeq.2)
  let E : Finset (V × V) := Finset.univ.image φ
  let H : BipSub G :=
    { A := X'
      B := Y'
      disj := hdisj'
      E := E
      sub := by
        intro p hp
        rcases mem_image.mp hp with ⟨⟨x, a, b⟩, _, rfl⟩
        exact ⟨(eX _).property, (eY _).property,
          hcomplete _ (hX'sub (eX _).property) _ (hY'sub (eY _).property)⟩ }
  have hEcard : H.E.card = q ^ 3 := by
    change (Finset.univ.image φ).card = q ^ 3
    rw [card_image_of_injective _ hφ_inj, Finset.card_univ]
    simp [ZMod.card, pow_succ, mul_assoc]
  have hmem_iff : ∀ (u v : V), (u, v) ∈ H.E ↔
      ∃ (x a b : ZMod q), (eX (x, a * x + b)).val = u ∧ (eY (a, b)).val = v := by
    intro u v
    simp only [H, E, mem_image, mem_univ, true_and, φ, Prod.exists, Prod.mk.injEq]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro u₁ u₂ v₁ v₂ hu hv ⟨h11, h12, h21, h22⟩
    rcases (hmem_iff _ _).mp h11 with ⟨x₁, a₁, b₁, hx₁, hy₁⟩
    rcases (hmem_iff _ _).mp h12 with ⟨x₁', a₂, b₂, hx₁', hy₂⟩
    rcases (hmem_iff _ _).mp h21 with ⟨x₂, a₁', b₁', hx₂, hy₁'⟩
    rcases (hmem_iff _ _).mp h22 with ⟨x₂', a₂', b₂', hx₂', hy₂'⟩
    have hpt1 : (x₁, a₁ * x₁ + b₁) = (x₁', a₂ * x₁' + b₂) :=
      eX.injective (Subtype.ext (hx₁.trans hx₁'.symm))
    have hpt2 : (x₂, a₁' * x₂ + b₁') = (x₂', a₂' * x₂' + b₂') :=
      eX.injective (Subtype.ext (hx₂.trans hx₂'.symm))
    have hln1 : (a₁, b₁) = (a₁', b₁') :=
      eY.injective (Subtype.ext (hy₁.trans hy₁'.symm))
    have hln2 : (a₂, b₂) = (a₂', b₂') :=
      eY.injective (Subtype.ext (hy₂.trans hy₂'.symm))
    simp only [Prod.mk.injEq] at hpt1 hpt2 hln1 hln2
    rcases hln1 with ⟨rfl, rfl⟩
    rcases hln2 with ⟨rfl, rfl⟩
    rcases hpt1 with ⟨rfl, heq1⟩
    rcases hpt2 with ⟨rfl, heq2⟩
    have hmul : (a₁ - a₂) * (x₁ - x₂) = 0 := by linear_combination heq1 - heq2
    rcases mul_eq_zero.mp hmul with ha | hx
    · have haeq : a₁ = a₂ := sub_eq_zero.mp ha
      subst haeq
      have hbeq : b₁ = b₂ := by linear_combination heq1
      subst hbeq
      exact hv (hy₁.symm.trans hy₂)
    · have hxeq : x₁ = x₂ := sub_eq_zero.mp hx
      subst hxeq
      exact hu (hx₁.symm.trans hx₂)
  · have hqpos : 0 < q := (Fact.out : q.Prime).pos
    change 0 < X'.card + Y'.card
    rw [hX'card, hY'card]
    positivity
  · change q * (X'.card + Y'.card) ≤ 2 * H.E.card
    rw [hX'card, hY'card, hEcard]
    have : q * (q ^ 2 + q ^ 2) = 2 * q ^ 3 := by ring
    omega

/-! ### Part 4: Iterative Codegree-Pruning Dichotomy (MPS Lemma 2.2) -/

/-- Helper induction on a duplicate-free list `L` of vertices in `H.B` for MPS Lemma 2.2. -/
private lemma twocases_list {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : BipSub G) (lam : ℕ) (_hlam : 1 ≤ lam) :
    ∀ (L : List V), L.Nodup → (∀ v ∈ L, v ∈ H.B) →
    ∀ (F : Finset (V × V)), F ⊆ H.E →
      (∃ v ∈ H.B, ∃ A' ⊆ H.A, ∃ B' ⊆ H.B.erase v,
        (∀ a ∈ A', (a, v) ∈ H.E) ∧ 0 < A'.card + B'.card ∧
        lam * (A'.card + B'.card) ≤ 2 * (H.E.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')).card) ∨
      (∃ F' ⊆ F,
        F.card ≤ F'.card + lam * (F'.filter (fun p => p.2 ∈ L)).card ∧
        (∀ p ∈ F, p.2 ∉ L → p ∈ F') ∧
        (∀ x ∈ L, ∀ y ∈ L, x ≠ y →
          (H.A.filter (fun a => (a, x) ∈ F' ∧ (a, y) ∈ F')).card ≤ lam)) := by
  intro L
  induction L with
  | nil =>
    intro _ _ F _
    exact Or.inr ⟨F, Subset.refl F, by simp, fun p hp _ => hp, fun x hx => by simp at hx⟩
  | cons v rest ih =>
    intro hnodup hsub F hFsub
    rw [List.nodup_cons] at hnodup
    obtain ⟨hv_not_rest, hrest_nodup⟩ := hnodup
    have hvB : v ∈ H.B := hsub v List.mem_cons_self
    have hrest_sub : ∀ u ∈ rest, u ∈ H.B := fun u hu => hsub u (List.mem_cons_of_mem v hu)
    let Nv : Finset V := H.A.filter (fun a => (a, v) ∈ F)
    let Vi : Finset V := rest.toFinset.filter (fun u => lam ≤ (Nv.filter (fun a => (a, u) ∈ F)).card)
    let Rem : Finset (V × V) := F.filter (fun p => p.1 ∈ Nv ∧ p.2 ∈ Vi)
    by_cases hdense : Vi.Nonempty ∧ lam * Nv.card ≤ Rem.card
    · left
      have hNv_sub : Nv ⊆ H.A := filter_subset _ _
      have hVi_sub : Vi ⊆ H.B.erase v := by
        intro u hu
        simp only [Vi, mem_filter, List.mem_toFinset] at hu
        exact mem_erase.mpr ⟨fun h => hv_not_rest (h ▸ hu.1), hrest_sub u hu.1⟩
      have hNv_adj : ∀ a ∈ Nv, (a, v) ∈ H.E := fun a ha =>
        hFsub (mem_filter.mp ha).2
      have hRem_ge_Vi : lam * Vi.card ≤ Rem.card := by
        have hfib : Rem.card = ∑ u ∈ Vi, (Nv.filter (fun a => (a, u) ∈ F)).card := by
          have hdisj_fib :
              Rem = Vi.biUnion (fun u => (Nv.filter (fun a => (a, u) ∈ F)).image (fun a => (a, u))) := by
            ext ⟨a, u⟩
            simp only [Rem, mem_filter, mem_biUnion, mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨hF, haNv, huVi⟩
              exact ⟨u, huVi, a, ⟨haNv, hF⟩, rfl, rfl⟩
            · rintro ⟨u', hu'Vi, a', ⟨ha'Nv, hF⟩, rfl, rfl⟩
              exact ⟨hF, ha'Nv, hu'Vi⟩
          rw [hdisj_fib, card_biUnion]
          · refine Finset.sum_congr rfl fun u _ => ?_
            exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
          · intro u₁ _ u₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
            rcases mem_image.mp hp2 with ⟨_, _, h2⟩
            exact hne (Prod.mk.inj h2).2.symm
        rw [hfib]
        calc
          lam * Vi.card = ∑ _u ∈ Vi, lam := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ Vi, (Nv.filter (fun a => (a, u) ∈ F)).card :=
            Finset.sum_le_sum fun u hu => (mem_filter.mp hu).2
      have hRem_le_H : Rem.card ≤ (H.E.filter (fun p => p.1 ∈ Nv ∧ p.2 ∈ Vi)).card := by
        refine card_le_card fun p hp => ?_
        simp only [Rem, mem_filter] at hp ⊢
        exact ⟨hFsub hp.1, hp.2⟩
      refine ⟨v, hvB, Nv, hNv_sub, Vi, hVi_sub, hNv_adj, ?_, ?_⟩
      · have := card_pos.mpr hdense.1; omega
      · rw [mul_add]; omega
    · have hRem_le : Rem.card ≤ lam * Nv.card := by
        by_cases hVi : Vi.Nonempty
        · have : ¬ (lam * Nv.card ≤ Rem.card) := fun h => hdense ⟨hVi, h⟩
          omega
        · have hVi_empty : Vi = ∅ := not_nonempty_iff_eq_empty.mp hVi
          have hRem_empty : Rem = ∅ := by
            ext p; simp [Rem, hVi_empty]
          rw [hRem_empty, card_empty]
          exact Nat.zero_le _
      let F₁ : Finset (V × V) := F \ Rem
      have hF₁_sub : F₁ ⊆ H.E := Subset.trans sdiff_subset hFsub
      rcases ih hrest_nodup hrest_sub F₁ hF₁_sub with hleft | ⟨F', hF'sub, hF'card, hF'keep, hF'codeg⟩
      · exact Or.inl hleft
      · right
        have hF'_sub_F : F' ⊆ F := Subset.trans hF'sub sdiff_subset
        have hRem_not_v : ∀ p ∈ Rem, p.2 ≠ v := by
          intro p hp hv_eq
          have hpVi : p.2 ∈ Vi := (mem_filter.mp hp).2.2
          have hp_rest : p.2 ∈ rest := List.mem_toFinset.mp (mem_filter.mp hpVi).1
          exact hv_not_rest (hv_eq ▸ hp_rest)
        have hRem_in_rest : ∀ p ∈ Rem, p.2 ∈ rest := fun p hp =>
          List.mem_toFinset.mp (mem_filter.mp (mem_filter.mp hp).2.2).1
        have hF'_v_eq : (F'.filter (fun p => p.2 = v)).card = Nv.card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            simp only [mem_filter] at hp
            have hpF : p ∈ F := hF'_sub_F hp.1
            have hpA : p.1 ∈ H.A := (H.sub p (hFsub hpF)).1
            have hpv : (p.1, v) ∈ F := by rwa [← hp.2]
            exact mem_filter.mpr ⟨hpA, hpv⟩
          · intro p hp q hq hpq
            simp only [mem_filter] at hp hq
            exact Prod.ext hpq (hp.2.trans hq.2.symm)
          · intro a ha
            have haF : (a, v) ∈ F := (mem_filter.mp ha).2
            have haF₁ : (a, v) ∈ F₁ :=
              mem_sdiff.mpr ⟨haF, fun hrem => hRem_not_v (a, v) hrem rfl⟩
            exact ⟨(a, v), mem_filter.mpr ⟨hF'keep (a, v) haF₁ hv_not_rest, rfl⟩, rfl⟩
        have hsplit : (F'.filter (fun p => p.2 ∈ v :: rest)).card =
            Nv.card + (F'.filter (fun p => p.2 ∈ rest)).card := by
          rw [← hF'_v_eq, ← card_union_of_disjoint]
          · congr 1
            ext p
            simp only [mem_filter, mem_union, List.mem_cons]
            tauto
          · rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [mem_filter] at hp1 hp2
            exact hv_not_rest (hp1.2 ▸ hp2.2)
        have hF_split : F.card = F₁.card + Rem.card := by
          dsimp only [F₁]
          exact (card_sdiff_add_card_eq_card (filter_subset _ _)).symm
        refine ⟨F', hF'_sub_F, ?_, ?_, ?_⟩
        · rw [hF_split, hsplit, mul_add]
          omega
        · intro p hp hnot
          have hnot_v : p.2 ≠ v := fun h => hnot (List.mem_cons.mpr (Or.inl h))
          have hnot_rest : p.2 ∉ rest := fun h => hnot (List.mem_cons.mpr (Or.inr h))
          have hpF₁ : p ∈ F₁ := mem_sdiff.mpr ⟨hp, fun hrem => hnot_rest (hRem_in_rest p hrem)⟩
          exact hF'keep p hpF₁ hnot_rest
        · intro x hx y hy hxy
          have hcodeg_v : ∀ u ∈ rest,
              (H.A.filter (fun a => (a, v) ∈ F' ∧ (a, u) ∈ F')).card ≤ lam := by
            intro u hu
            by_cases huVi : u ∈ Vi
            · have hempty : H.A.filter (fun a => (a, v) ∈ F' ∧ (a, u) ∈ F') = ∅ := by
                ext a
                simp only [mem_filter, notMem_empty, iff_false, not_and]
                intro haA hav hau
                have haNv : a ∈ Nv := mem_filter.mpr ⟨haA, hF'_sub_F hav⟩
                have hau_rem : (a, u) ∈ Rem := mem_filter.mpr ⟨hF'_sub_F hau, haNv, huVi⟩
                exact (mem_sdiff.mp (hF'sub hau)).2 hau_rem
              rw [hempty, card_empty]
              exact Nat.zero_le _
            · have hlt : (Nv.filter (fun a => (a, u) ∈ F)).card < lam := by
                simp only [Vi, mem_filter, List.mem_toFinset, not_and] at huVi
                exact Nat.lt_of_not_ge (huVi hu)
              have hsub_c : H.A.filter (fun a => (a, v) ∈ F' ∧ (a, u) ∈ F') ⊆
                  Nv.filter (fun a => (a, u) ∈ F) := by
                intro a ha
                simp only [mem_filter] at ha ⊢
                exact ⟨mem_filter.mpr ⟨ha.1, hF'_sub_F ha.2.1⟩, hF'_sub_F ha.2.2⟩
              exact le_trans (card_le_card hsub_c) (le_of_lt hlt)
          rcases List.mem_cons.mp hx with rfl | hx' <;>
            rcases List.mem_cons.mp hy with rfl | hy'
          · exact (hxy rfl).elim
          · exact hcodeg_v y hy'
          · have hcomm : H.A.filter (fun a => (a, x) ∈ F' ∧ (a, y) ∈ F') =
                H.A.filter (fun a => (a, y) ∈ F' ∧ (a, x) ∈ F') := by
              ext a; simp only [mem_filter]; tauto
            rw [hcomm]
            exact hcodeg_v x hx'
          · exact hF'codeg x hx' y hy' hxy

/-- MPS Lemma 2.2: every bipartite subgraph either has a dense induced subgraph inside the
neighborhood of some `v ∈ H.B`, or a spanning subgraph losing at most a factor `lam + 1` of edges
in which all pairs in `H.B` have codegree at most `lam`. -/
lemma twocases {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : BipSub G) (lam : ℕ) (hlam : 1 ≤ lam) :
    (∃ v ∈ H.B, ∃ A' ⊆ H.A, ∃ B' ⊆ H.B.erase v,
      (∀ a ∈ A', (a, v) ∈ H.E) ∧ 0 < A'.card + B'.card ∧
      lam * (A'.card + B'.card) ≤ 2 * (H.E.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')).card) ∨
    (∃ H' : BipSub G, H'.A = H.A ∧ H'.B = H.B ∧ H'.E ⊆ H.E ∧
      H.E.card ≤ (lam + 1) * H'.E.card ∧
      ∀ x ∈ H'.B, ∀ y ∈ H'.B, x ≠ y →
        (H'.A.filter (fun a => (a, x) ∈ H'.E ∧ (a, y) ∈ H'.E)).card ≤ lam) := by
  rcases twocases_list H lam hlam H.B.toList (Finset.nodup_toList H.B)
      (fun v hv => Finset.mem_toList.mp hv) H.E (Subset.refl H.E) with
      hleft | ⟨F', hF'sub, hF'card, _, hF'codeg⟩
  · exact Or.inl hleft
  · right
    have hfilt_eq : F'.filter (fun p => p.2 ∈ H.B.toList) = F' := by
      ext p
      simp only [mem_filter, Finset.mem_toList, and_iff_left_iff_imp]
      intro hp
      exact (H.sub p (hF'sub hp)).2.1
    rw [hfilt_eq] at hF'card
    refine ⟨⟨H.A, H.B, H.disj, F', fun p hp => H.sub p (hF'sub hp)⟩, rfl, rfl, hF'sub, ?_, ?_⟩
    · change H.E.card ≤ (lam + 1) * F'.card
      rw [show (lam + 1) * F'.card = F'.card + lam * F'.card by ring]
      exact hF'card
    · intro x hx y hy hxy
      exact hF'codeg x (Finset.mem_toList.mpr hx) y (Finset.mem_toList.mpr hy) hxy

/-! ### Part 5: Finite Bernoulli Powerset Average & `C₄` Deletion (MPS Lemma 2.3) -/

/-- The Bernoulli weights over `E.powerset` sum to `1`. -/
lemma bernoulli_sum_one {α : Type*} [DecidableEq α] (E : Finset α) (p : ℝ) :
    ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) = 1 := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : (insert a E).card = E.card + 1 := card_insert_of_notMem ha
      have h1 : ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ ((insert a E).card - S.card) =
          (1 - p) * ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hle : S.card ≤ E.card := card_le_card (mem_powerset.mp hS)
        rw [hcard, show E.card + 1 - S.card = (E.card - S.card) + 1 by omega, pow_succ]
        ring
      have h2 : ∑ S ∈ E.powerset.image (insert a),
          p ^ S.card * (1 - p) ^ ((insert a E).card - S.card) =
          p * ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
          rw [hcard, card_insert_of_notMem haS, Nat.add_sub_add_right, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h => ha (mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (mem_powerset.mp hS₂ h)
          have := congrArg (fun T => T.erase a) heq
          simpa [erase_insert ha₁, erase_insert ha₂] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (mem_powerset.mp hS1 (mem_insert_self a T))

/-- The total Bernoulli weight of subsets of `E` containing a fixed `F ⊆ E` is `p ^ F.card`. -/
lemma bernoulli_sum_superset {α : Type*} [DecidableEq α] {E F : Finset α}
    (hFE : F ⊆ E) (p : ℝ) :
    ∑ S ∈ E.powerset.filter (fun S => F ⊆ S), p ^ S.card * (1 - p) ^ (E.card - S.card) =
      p ^ F.card := by
  have hbij :
      ∑ S ∈ E.powerset.filter (fun S => F ⊆ S), p ^ S.card * (1 - p) ^ (E.card - S.card) =
        ∑ T ∈ (E \ F).powerset,
          p ^ F.card * (p ^ T.card * (1 - p) ^ ((E \ F).card - T.card)) := by
    refine Finset.sum_bij (fun S _ => S \ F) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 (Subset.refl F)
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 : F ⊆ S₁ := (mem_filter.mp hS₁).2
      have h2 : F ⊆ S₂ := (mem_filter.mp hS₂).2
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, h]
    · intro T hT
      have hTsub : T ⊆ E \ F := mem_powerset.mp hT
      have hdisj : Disjoint T F := disjoint_sdiff_self_left.mono_left hTsub
      refine ⟨T ∪ F, ?_, ?_⟩
      · simp only [mem_filter, mem_powerset]
        exact ⟨union_subset (Subset.trans hTsub sdiff_subset) hFE, subset_union_right⟩
      · exact union_sdiff_cancel_right hdisj
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      have hScard : S.card = (S \ F).card + F.card := (card_sdiff_add_card_eq_card hS.2).symm
      have hEcard : E.card = (E \ F).card + F.card := (card_sdiff_add_card_eq_card hFE).symm
      rw [hScard, hEcard, Nat.add_sub_add_right, pow_add]
      ring
  rw [hbij, ← Finset.mul_sum, bernoulli_sum_one, mul_one]

/-- MPS Lemma 2.3 (integer power form, `m ≥ 162`): a bipartite subgraph with `|A| ≥ |B|`,
`deg_A ≤ m^20`, `codeg_B ≤ m^4`, and average degree `≥ m^15` contains a `C₄`-free spanning
subgraph of average degree at least `m^5`. -/
lemma prob_c4_free {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : BipSub G) (m : ℕ) (hm : 162 ≤ m)
    (hAB : H.B.card ≤ H.A.card)
    (hdegA : ∀ a ∈ H.A, (H.B.filter (fun b => (a, b) ∈ H.E)).card ≤ m ^ 20)
    (hcodegB : ∀ b₁ ∈ H.B, ∀ b₂ ∈ H.B, b₁ ≠ b₂ →
      (H.A.filter (fun a => (a, b₁) ∈ H.E ∧ (a, b₂) ∈ H.E)).card ≤ m ^ 4)
    (havg : m ^ 15 * (H.A.card + H.B.card) ≤ 2 * H.E.card) :
    ∃ H' : BipSub G, H'.C4Free ∧ H'.A = H.A ∧ H'.B = H.B ∧
      m ^ 5 * (H'.A.card + H'.B.card) ≤ 2 * H'.E.card := by
  classical
  -- Construct the set of all 4-element edge sets of C₄'s in H.
  let mkC4 (q : V × V × V × V) : Finset (V × V) :=
    {(q.1, q.2.2.1), (q.1, q.2.2.2), (q.2.1, q.2.2.1), (q.2.1, q.2.2.2)}
  let quads : Finset (V × V × V × V) :=
    (H.A ×ˢ (H.A ×ˢ (H.B ×ˢ H.B))).filter fun q =>
      q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      (q.1, q.2.2.1) ∈ H.E ∧ (q.1, q.2.2.2) ∈ H.E ∧
      (q.2.1, q.2.2.1) ∈ H.E ∧ (q.2.1, q.2.2.2) ∈ H.E
  let C4s : Finset (Finset (V × V)) := quads.image mkC4
  have hC4_sub : ∀ C ∈ C4s, C ⊆ H.E := by
    intro C hC
    rcases mem_image.mp hC with ⟨q, hq, rfl⟩
    simp only [quads, mem_filter] at hq
    intro e he
    simp only [mkC4, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hq.2.2.2.1
    · exact hq.2.2.2.2.1
    · exact hq.2.2.2.2.2.1
    · exact hq.2.2.2.2.2.2
  have hC4_card4 : ∀ C ∈ C4s, C.card = 4 := by
    intro C hC
    rcases mem_image.mp hC with ⟨⟨a₁, a₂, b₁, b₂⟩, hq, rfl⟩
    simp only [quads, mem_filter] at hq
    have ha : a₁ ≠ a₂ := hq.2.1
    have hb : b₁ ≠ b₂ := hq.2.2.1
    simp only [mkC4]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton, Prod.mk.injEq, not_and]; tauto
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]; tauto
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]; tauto
  -- Upper bound on |C4s| ≤ |quads| ≤ |A| * m^44.
  have hC4_bound : C4s.card ≤ H.A.card * m ^ 44 := by
    have h1 : C4s.card ≤ quads.card := card_image_le
    -- Fiber quads over a₁ ∈ A, b₁ ∈ N(a₁), b₂ ∈ N(a₁) \ {b₁}, a₂ ∈ N(b₁) ∩ N(b₂).
    let fib : Finset (V × V × V × V) :=
      H.A.biUnion fun a₁ =>
        (H.B.filter (fun b₁ => (a₁, b₁) ∈ H.E)).biUnion fun b₁ =>
          ((H.B.filter (fun b₂ => (a₁, b₂) ∈ H.E)).erase b₁).biUnion fun b₂ =>
            (H.A.filter (fun a₂ => (a₂, b₁) ∈ H.E ∧ (a₂, b₂) ∈ H.E)).image fun a₂ =>
              (a₁, a₂, b₁, b₂)
    have hq_sub : quads ⊆ fib := by
      intro ⟨a₁, a₂, b₁, b₂⟩ hq
      simp only [quads, mem_filter, mem_product] at hq
      simp only [fib, mem_biUnion, mem_filter, mem_erase, mem_image, Prod.mk.injEq]
      refine ⟨a₁, hq.1.1, b₁, ⟨hq.1.2.2.1, hq.2.2.2.1⟩, b₂,
        ⟨hq.2.2.1.symm, hq.1.2.2.2, hq.2.2.2.2.1⟩, a₂,
        ⟨hq.1.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2⟩, rfl, rfl, rfl, rfl⟩
    have hfib_le : fib.card ≤ H.A.card * m ^ 44 := by
      calc
        fib.card
            ≤ ∑ a₁ ∈ H.A,
                ((H.B.filter (fun b₁ => (a₁, b₁) ∈ H.E)).biUnion fun b₁ =>
                  ((H.B.filter (fun b₂ => (a₁, b₂) ∈ H.E)).erase b₁).biUnion fun b₂ =>
                    (H.A.filter (fun a₂ => (a₂, b₁) ∈ H.E ∧ (a₂, b₂) ∈ H.E)).image fun a₂ =>
                      (a₁, a₂, b₁, b₂)).card := card_biUnion_le
        _ ≤ ∑ _a₁ ∈ H.A, m ^ 44 := by
          refine Finset.sum_le_sum fun a₁ ha₁ => ?_
          calc
            _ ≤ ∑ b₁ ∈ H.B.filter (fun b₁ => (a₁, b₁) ∈ H.E),
                  (((H.B.filter (fun b₂ => (a₁, b₂) ∈ H.E)).erase b₁).biUnion fun b₂ =>
                    (H.A.filter (fun a₂ => (a₂, b₁) ∈ H.E ∧ (a₂, b₂) ∈ H.E)).image fun a₂ =>
                      (a₁, a₂, b₁, b₂)).card := card_biUnion_le
            _ ≤ ∑ _b₁ ∈ H.B.filter (fun b₁ => (a₁, b₁) ∈ H.E), m ^ 24 := by
              refine Finset.sum_le_sum fun b₁ hb₁ => ?_
              have hb₁B : b₁ ∈ H.B := (mem_filter.mp hb₁).1
              calc
                _ ≤ ∑ b₂ ∈ (H.B.filter (fun b₂ => (a₁, b₂) ∈ H.E)).erase b₁,
                      ((H.A.filter (fun a₂ => (a₂, b₁) ∈ H.E ∧ (a₂, b₂) ∈ H.E)).image fun a₂ =>
                        (a₁, a₂, b₁, b₂)).card := card_biUnion_le
                _ ≤ ∑ _b₂ ∈ (H.B.filter (fun b₂ => (a₁, b₂) ∈ H.E)).erase b₁, m ^ 4 := by
                  refine Finset.sum_le_sum fun b₂ hb₂ => ?_
                  have hne : b₁ ≠ b₂ := (mem_erase.mp hb₂).1.symm
                  have hb₂B : b₂ ∈ H.B := (mem_filter.mp (mem_erase.mp hb₂).2).1
                  exact le_trans card_image_le (hcodegB b₁ hb₁B b₂ hb₂B hne)
                _ = ((H.B.filter (fun b₂ => (a₁, b₂) ∈ H.E)).erase b₁).card * m ^ 4 := by
                  rw [Finset.sum_const, smul_eq_mul]
                _ ≤ (H.B.filter (fun b₂ => (a₁, b₂) ∈ H.E)).card * m ^ 4 :=
                  Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
                _ ≤ m ^ 20 * m ^ 4 := Nat.mul_le_mul_right _ (hdegA a₁ ha₁)
                _ = m ^ 24 := by ring
            _ = (H.B.filter (fun b₁ => (a₁, b₁) ∈ H.E)).card * m ^ 24 := by
              rw [Finset.sum_const, smul_eq_mul]
            _ ≤ m ^ 20 * m ^ 24 := Nat.mul_le_mul_right _ (hdegA a₁ ha₁)
            _ = m ^ 44 := by ring
        _ = H.A.card * m ^ 44 := by rw [Finset.sum_const, smul_eq_mul]
    exact le_trans h1 (le_trans (card_le_card hq_sub) hfib_le)
  -- Finite Bernoulli expectation with p = 3 / m^10.
  let p : ℝ := 3 / (m : ℝ) ^ 10
  have hmR : (162 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm10_pos : (0 : ℝ) < (m : ℝ) ^ 10 := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one hm10_pos]
    have h1 : (3 : ℝ) ≤ (m : ℝ) := by linarith
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ 10 := by
      calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  let w (S : Finset (V × V)) : ℝ := p ^ S.card * (1 - p) ^ (H.E.card - S.card)
  have hw_nonneg : ∀ S, 0 ≤ w S := fun S =>
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hw_sum : ∑ S ∈ H.E.powerset, w S = 1 := bernoulli_sum_one H.E p
  have hexp_edges : ∑ S ∈ H.E.powerset, w S * (S.card : ℝ) = p * (H.E.card : ℝ) := by
    calc
      ∑ S ∈ H.E.powerset, w S * (S.card : ℝ)
          = ∑ S ∈ H.E.powerset, ∑ e ∈ H.E, if e ∈ S then w S else 0 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hsub : S ⊆ H.E := mem_powerset.mp hS
            rw [← Finset.sum_filter, show H.E.filter (fun e => e ∈ S) = S by
              ext e; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩,
              Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ e ∈ H.E, ∑ S ∈ H.E.powerset, if e ∈ S then w S else 0 := Finset.sum_comm
      _ = ∑ e ∈ H.E, ∑ S ∈ H.E.powerset.filter (fun S => ({e} : Finset (V × V)) ⊆ S), w S := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext S; simp
      _ = ∑ _e ∈ H.E, p := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [bernoulli_sum_superset (singleton_subset_iff.mpr he) p, card_singleton, pow_one]
      _ = p * (H.E.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hexp_c4 : ∑ S ∈ H.E.powerset, w S * ((C4s.filter (fun C => C ⊆ S)).card : ℝ) =
      p ^ 4 * (C4s.card : ℝ) := by
    calc
      ∑ S ∈ H.E.powerset, w S * ((C4s.filter (fun C => C ⊆ S)).card : ℝ)
          = ∑ S ∈ H.E.powerset, ∑ C ∈ C4s, if C ⊆ S then w S else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ C ∈ C4s, ∑ S ∈ H.E.powerset, if C ⊆ S then w S else 0 := Finset.sum_comm
      _ = ∑ C ∈ C4s, ∑ S ∈ H.E.powerset.filter (fun S => C ⊆ S), w S := by
            refine Finset.sum_congr rfl fun C _ => ?_
            rw [← Finset.sum_filter]
      _ = ∑ _C ∈ C4s, p ^ 4 := by
            refine Finset.sum_congr rfl fun C hC => ?_
            rw [bernoulli_sum_superset (hC4_sub C hC) p, hC4_card4 C hC]
      _ = p ^ 4 * (C4s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Lower bound on E[|S| - X(S)] ≥ m^5 * |A|.
  have hE_ge_A : (m : ℝ) ^ 15 * (H.A.card : ℝ) ≤ 2 * (H.E.card : ℝ) := by
    have h1 : m ^ 15 * H.A.card ≤ 2 * H.E.card :=
      le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) havg
    exact_mod_cast h1
  have hC4_boundR : (C4s.card : ℝ) ≤ (H.A.card : ℝ) * (m : ℝ) ^ 44 := by exact_mod_cast hC4_bound
  have hexp_ge : (m : ℝ) ^ 5 * (H.A.card : ℝ) ≤
      ∑ S ∈ H.E.powerset, w S * ((S.card : ℝ) - ((C4s.filter (fun C => C ⊆ S)).card : ℝ)) := by
    have hlin : ∑ S ∈ H.E.powerset,
        w S * ((S.card : ℝ) - ((C4s.filter (fun C => C ⊆ S)).card : ℝ)) =
        p * (H.E.card : ℝ) - p ^ 4 * (C4s.card : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hexp_edges, hexp_c4]
    rw [hlin]
    have hterm1 : (3 / 2 : ℝ) * (m : ℝ) ^ 5 * (H.A.card : ℝ) ≤ p * (H.E.card : ℝ) := by
      dsimp only [p]
      have hne : (m : ℝ) ^ 10 ≠ 0 := ne_of_gt hm10_pos
      have hpow : (m : ℝ) ^ 15 = (m : ℝ) ^ 5 * (m : ℝ) ^ 10 := by ring
      rw [hpow] at hE_ge_A
      have : (3 / (m : ℝ) ^ 10) * ((m : ℝ) ^ 5 * (m : ℝ) ^ 10 * (H.A.card : ℝ) / 2) =
          (3 / 2 : ℝ) * (m : ℝ) ^ 5 * (H.A.card : ℝ) := by
        field_simp [hne]
      nlinarith [div_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (le_of_lt hm10_pos)]
    have hterm2 : p ^ 4 * (C4s.card : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 5 * (H.A.card : ℝ) := by
      dsimp only [p]
      have hne : (m : ℝ) ^ 10 ≠ 0 := ne_of_gt hm10_pos
      have hp4 : (3 / (m : ℝ) ^ 10) ^ 4 = 81 / (m : ℝ) ^ 40 := by ring
      rw [hp4]
      have hcalc : (81 / (m : ℝ) ^ 40) * ((H.A.card : ℝ) * (m : ℝ) ^ 44) =
          81 * (m : ℝ) ^ 4 * (H.A.card : ℝ) := by
        have h40 : (m : ℝ) ^ 40 ≠ 0 := by positivity
        field_simp [h40]
      have h162 : 81 * (m : ℝ) ^ 4 ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 5 := by
        have hm4 : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
        nlinarith [show (m : ℝ) ^ 5 = (m : ℝ) * (m : ℝ) ^ 4 by ring]
      have hle1 : (81 / (m : ℝ) ^ 40) * (C4s.card : ℝ) ≤
          (81 / (m : ℝ) ^ 40) * ((H.A.card : ℝ) * (m : ℝ) ^ 44) :=
        mul_le_mul_of_nonneg_left hC4_boundR (by positivity)
      rw [hcalc] at hle1
      exact le_trans hle1 (mul_le_mul_of_nonneg_right h162 (Nat.cast_nonneg _))
    linarith
  -- Extract a witness S ∈ H.E.powerset attaining at least the average.
  have hexists : ∃ S ∈ H.E.powerset,
      (m : ℝ) ^ 5 * (H.A.card : ℝ) ≤ (S.card : ℝ) - ((C4s.filter (fun C => C ⊆ S)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ S ∈ H.E.powerset,
        w S * ((S.card : ℝ) - ((C4s.filter (fun C => C ⊆ S)).card : ℝ)) <
        ∑ S ∈ H.E.powerset, w S * ((m : ℝ) ^ 5 * (H.A.card : ℝ)) := by
      have hne_w : ∃ S ∈ H.E.powerset, 0 < w S := by
        by_contra hzero
        push Not at hzero
        have : ∑ S ∈ H.E.powerset, w S = 0 :=
          Finset.sum_eq_zero fun S hS => le_antisymm (hzero S hS) (hw_nonneg S)
        linarith [hw_sum]
      obtain ⟨S₀, hS₀, hw₀⟩ := hne_w
      refine Finset.sum_lt_sum (fun S hS => ?_) ⟨S₀, hS₀, ?_⟩
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hall S hS)) (hw_nonneg S)
      · exact mul_lt_mul_of_pos_left (hall S₀ hS₀) hw₀
    rw [← Finset.sum_mul, hw_sum, one_mul] at hlt
    linarith
  obtain ⟨S, hSpow, hSgood⟩ := hexists
  have hSsub : S ⊆ H.E := mem_powerset.mp hSpow
  let bad : Finset (Finset (V × V)) := C4s.filter (fun C => C ⊆ S)
  have hS_nat : bad.card + m ^ 5 * H.A.card ≤ S.card := by
    have hR : ((bad.card + m ^ 5 * H.A.card : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR
  -- Pick one edge from each C₄ contained in S and delete it.
  have hnonempty_C : ∀ C : Finset (V × V), C ∈ C4s → C.Nonempty := fun C hC =>
    card_pos.mp (by rw [hC4_card4 C hC]; omega)
  let pick (C : Finset (V × V)) : Option (V × V) :=
    if h : C.Nonempty then some h.choose else none
  let del : Finset (V × V) := bad.biUnion fun C =>
    if h : C.Nonempty then {h.choose} else ∅
  have hdel_le : del.card ≤ bad.card := by
    calc
      del.card ≤ ∑ C ∈ bad, (if h : C.Nonempty then ({h.choose} : Finset (V × V)) else ∅).card :=
        card_biUnion_le
      _ ≤ ∑ _C ∈ bad, 1 := by
        refine Finset.sum_le_sum fun C _ => ?_
        split_ifs <;> simp
      _ = bad.card := by simp
  let S' : Finset (V × V) := S \ del
  have hS'_sub : S' ⊆ H.E := Subset.trans sdiff_subset hSsub
  have hS'_card : m ^ 5 * H.A.card ≤ S'.card := by
    have hsd : S.card - del.card ≤ S'.card := le_card_sdiff del S
    omega
  refine ⟨⟨H.A, H.B, H.disj, S', fun p hp => H.sub p (hS'_sub hp)⟩, ?_, rfl, rfl, ?_⟩
  · intro a₁ a₂ b₁ b₂ ha hb ⟨h11, h12, h21, h22⟩
    have hq_mem : (a₁, a₂, b₁, b₂) ∈ quads := by
      simp only [quads, mem_filter, mem_product]
      exact ⟨⟨(H.sub _ (hS'_sub h11)).1, (H.sub _ (hS'_sub h21)).1,
        (H.sub _ (hS'_sub h11)).2.1, (H.sub _ (hS'_sub h12)).2.1⟩,
        ha, hb, hS'_sub h11, hS'_sub h12, hS'_sub h21, hS'_sub h22⟩
    let C := mkC4 (a₁, a₂, b₁, b₂)
    have hC_C4 : C ∈ C4s := mem_image.mpr ⟨(a₁, a₂, b₁, b₂), hq_mem, rfl⟩
    have hC_sub_S' : C ⊆ S' := by
      intro e he
      simp only [C, mkC4, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    have hC_bad : C ∈ bad := mem_filter.mpr ⟨hC_C4, Subset.trans hC_sub_S' sdiff_subset⟩
    have hC_ne : C.Nonempty := hnonempty_C C hC_C4
    have hch_in_C : hC_ne.choose ∈ C := hC_ne.choose_spec
    have hch_in_del : hC_ne.choose ∈ del := by
      refine mem_biUnion.mpr ⟨C, hC_bad, ?_⟩
      simp [hC_ne]
    exact (mem_sdiff.mp (hC_sub_S' hch_in_C)).2 hch_in_del
  · change m ^ 5 * (H.A.card + H.B.card) ≤ 2 * S'.card
    have : m ^ 5 * (H.A.card + H.B.card) ≤ 2 * (m ^ 5 * H.A.card) := by
      have : H.A.card + H.B.card ≤ 2 * H.A.card := by omega
      calc
        m ^ 5 * (H.A.card + H.B.card) ≤ m ^ 5 * (2 * H.A.card) := Nat.mul_le_mul_left _ this
        _ = 2 * (m ^ 5 * H.A.card) := by ring
    omega

/-! ### Part 6: Minimum-Degree Pruning & Iteration Step (MPS Corollary 2.4) -/

/-- Minimum-degree pruning on a bipartite subgraph: if `M * (|A| + |B|) ≤ |E|` with `1 ≤ M`
and `0 < |A| + |B|`, there exist subsets `A₀ ⊆ A`, `B₀ ⊆ B` such that `A₀ ∪ B₀` is nonempty
and every vertex in `A₀` and `B₀` has degree at least `M` in the induced subgraph `H[A₀, B₀]`. -/
lemma min_deg_prune {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : BipSub G) (M : ℕ) (hM : 1 ≤ M)
    (hne : 0 < H.A.card + H.B.card)
    (havg : M * (H.A.card + H.B.card) ≤ H.E.card) :
    ∃ A₀ ⊆ H.A, ∃ B₀ ⊆ H.B,
      let E₀ := H.E.filter (fun p => p.1 ∈ A₀ ∧ p.2 ∈ B₀)
      0 < A₀.card + B₀.card ∧
      (∀ a ∈ A₀, M ≤ (B₀.filter (fun b => (a, b) ∈ E₀)).card) ∧
      (∀ b ∈ B₀, M ≤ (A₀.filter (fun a => (a, b) ∈ E₀)).card) := by
  classical
  let good : Finset (Finset V × Finset V) :=
    (H.A.powerset ×ˢ H.B.powerset).filter fun P =>
      0 < P.1.card + P.2.card ∧
      (M - 1) * (P.1.card + P.2.card) <
        (H.E.filter (fun p => p.1 ∈ P.1 ∧ p.2 ∈ P.2)).card
  have hAB_good : (H.A, H.B) ∈ good := by
    simp only [good, mem_filter, mem_product, mem_powerset]
    refine ⟨⟨Subset.refl _, Subset.refl _⟩, hne, ?_⟩
    have heq : H.E.filter (fun p => p.1 ∈ H.A ∧ p.2 ∈ H.B) = H.E := by
      ext p; simp only [mem_filter, and_iff_left_iff_imp]
      intro hp; exact ⟨(H.sub p hp).1, (H.sub p hp).2.1⟩
    rw [heq]
    have hlt : (M - 1) * (H.A.card + H.B.card) < M * (H.A.card + H.B.card) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hne
    omega
  obtain ⟨⟨A₀, B₀⟩, hP_mem, hP_min⟩ :=
    Finset.exists_min_image good (fun P => P.1.card + P.2.card) ⟨(H.A, H.B), hAB_good⟩
  simp only [good, mem_filter, mem_product, mem_powerset] at hP_mem
  obtain ⟨⟨hA₀, hB₀⟩, hP_pos, hP_strict⟩ := hP_mem
  let E₀ : Finset (V × V) := H.E.filter (fun p => p.1 ∈ A₀ ∧ p.2 ∈ B₀)
  refine ⟨A₀, hA₀, B₀, hB₀, hP_pos, ?_, ?_⟩
  · intro a ha
    by_contra hlt
    push Not at hlt
    let A₁ := A₀.erase a
    let E₁ := H.E.filter (fun p => p.1 ∈ A₁ ∧ p.2 ∈ B₀)
    have hA₁_card : A₁.card + 1 = A₀.card := card_erase_add_one ha
    have hE_split : E₀.card = E₁.card + (B₀.filter (fun b => (a, b) ∈ E₀)).card := by
      let Ea := E₀.filter (fun p => p.1 = a)
      have hEa_card : Ea.card = (B₀.filter (fun b => (a, b) ∈ E₀)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · rintro ⟨x, y⟩ hp
          simp only [Ea, E₀, mem_filter] at hp ⊢
          rcases hp with ⟨⟨hE, hx, hy⟩, rfl⟩
          exact ⟨hy, hE, hx, hy⟩
        · intro p hp q hq hpq
          simp only [Ea, mem_filter] at hp hq
          exact Prod.ext (hp.2.trans hq.2.symm) hpq
        · intro b hb
          simp only [mem_filter] at hb
          exact ⟨(a, b), mem_filter.mpr ⟨hb.2, rfl⟩, rfl⟩
      rw [← hEa_card, ← card_union_of_disjoint]
      · congr 1
        ext p
        simp only [E₀, E₁, Ea, A₁, mem_union, mem_filter, mem_erase]
        by_cases hpa : p.1 = a <;> simp [hpa]
      · rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [E₁, Ea, A₁, mem_filter, mem_erase] at h1 h2
        exact h1.2.1.1 h2.2
    have hE₁_strict : (M - 1) * (A₁.card + B₀.card) < E₁.card := by
      change (M - 1) * (A₀.card + B₀.card) < E₀.card at hP_strict
      change (B₀.filter (fun b => (a, b) ∈ E₀)).card < M at hlt
      have : (M - 1) * (A₀.card + B₀.card) = (M - 1) * (A₁.card + B₀.card) + (M - 1) := by
        rw [← hA₁_card]; ring
      omega
    have hP₁_pos : 0 < A₁.card + B₀.card := by
      by_contra hz
      have hA1z : A₁.card = 0 := by omega
      have hB0z : B₀.card = 0 := by omega
      have hA1e : A₁ = ∅ := card_eq_zero.mp hA1z
      have hE1e : E₁ = ∅ := by ext p; simp [E₁, hA1e]
      rw [hE1e, card_empty] at hE₁_strict
      omega
    have hP₁_good : (A₁, B₀) ∈ good := by
      simp only [good, mem_filter, mem_product, mem_powerset]
      exact ⟨⟨Subset.trans (erase_subset _ _) hA₀, hB₀⟩, hP₁_pos, hE₁_strict⟩
    have := hP_min (A₁, B₀) hP₁_good
    dsimp only at this
    omega
  · intro b hb
    by_contra hlt
    push Not at hlt
    let B₁ := B₀.erase b
    let E₁ := H.E.filter (fun p => p.1 ∈ A₀ ∧ p.2 ∈ B₁)
    have hB₁_card : B₁.card + 1 = B₀.card := card_erase_add_one hb
    have hE_split : E₀.card = E₁.card + (A₀.filter (fun a => (a, b) ∈ E₀)).card := by
      let Eb := E₀.filter (fun p => p.2 = b)
      have hEb_card : Eb.card = (A₀.filter (fun a => (a, b) ∈ E₀)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · rintro ⟨x, y⟩ hp
          simp only [Eb, E₀, mem_filter] at hp ⊢
          rcases hp with ⟨⟨hE, hx, hy⟩, rfl⟩
          exact ⟨hx, hE, hx, hy⟩
        · intro p hp q hq hpq
          simp only [Eb, mem_filter] at hp hq
          exact Prod.ext hpq (hp.2.trans hq.2.symm)
        · intro a ha
          simp only [mem_filter] at ha
          exact ⟨(a, b), mem_filter.mpr ⟨ha.2, rfl⟩, rfl⟩
      rw [← hEb_card, ← card_union_of_disjoint]
      · congr 1
        ext p
        simp only [E₀, E₁, Eb, B₁, mem_union, mem_filter, mem_erase]
        by_cases hpb : p.2 = b <;> simp [hpb]
      · rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [E₁, Eb, B₁, mem_filter, mem_erase] at h1 h2
        exact h1.2.2.1 h2.2
    have hE₁_strict : (M - 1) * (A₀.card + B₁.card) < E₁.card := by
      change (M - 1) * (A₀.card + B₀.card) < E₀.card at hP_strict
      change (A₀.filter (fun a => (a, b) ∈ E₀)).card < M at hlt
      have : (M - 1) * (A₀.card + B₀.card) = (M - 1) * (A₀.card + B₁.card) + (M - 1) := by
        rw [← hB₁_card]; ring
      omega
    have hP₁_pos : 0 < A₀.card + B₁.card := by
      by_contra hz
      have hB1z : B₁.card = 0 := by omega
      have hB1e : B₁ = ∅ := card_eq_zero.mp hB1z
      have hE1e : E₁ = ∅ := by ext p; simp [E₁, hB1e]
      rw [hE1e, card_empty] at hE₁_strict
      omega
    have hP₁_good : (A₀, B₁) ∈ good := by
      simp only [good, mem_filter, mem_product, mem_powerset]
      exact ⟨⟨hA₀, Subset.trans (erase_subset _ _) hB₀⟩, hP₁_pos, hE₁_strict⟩
    have := hP_min (A₀, B₁) hP₁_good
    dsimp only at this
    omega

/-- Helper for MPS Corollary 2.4 when `|A| ≥ |B|` and every `a ∈ A` has degree at least `m^20`. -/
private lemma cor_step_balanced {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : BipSub G) (m : ℕ) (hm : 162 ≤ m)
    (hne : 0 < H.A.card + H.B.card)
    (hAB : H.B.card ≤ H.A.card)
    (hdegA : ∀ a ∈ H.A, m ^ 20 ≤ (H.B.filter (fun b => (a, b) ∈ H.E)).card) :
    (∃ H' : BipSub G, H'.C4Free ∧ 0 < H'.A.card + H'.B.card ∧
      m ^ 5 * (H'.A.card + H'.B.card) ≤ 2 * H'.E.card) ∨
    (∃ v ∈ H.B, ∃ A' ⊆ H.A, ∃ B' ⊆ H.B.erase v,
      (∀ a ∈ A', (a, v) ∈ H.E) ∧ 0 < A'.card + B'.card ∧
      m ^ 4 * (A'.card + B'.card) ≤ 2 * (H.E.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')).card) := by
  classical
  -- Select exactly m^20 incident edges for each a ∈ H.A to form G₁.
  have hpick : ∀ a ∈ H.A, ∃ S ⊆ H.B.filter (fun b => (a, b) ∈ H.E), S.card = m ^ 20 :=
    fun a ha => Finset.exists_subset_card_eq (hdegA a ha)
  let N1 (a : V) : Finset V :=
    if h : a ∈ H.A then (hpick a h).choose else ∅
  have hN1_sub : ∀ a ∈ H.A, N1 a ⊆ H.B.filter (fun b => (a, b) ∈ H.E) := by
    intro a ha; simp only [N1, dif_pos ha]; exact (hpick a ha).choose_spec.1
  have hN1_card : ∀ a ∈ H.A, (N1 a).card = m ^ 20 := by
    intro a ha; simp only [N1, dif_pos ha]; exact (hpick a ha).choose_spec.2
  let E1 : Finset (V × V) := H.A.biUnion fun a => (N1 a).image fun b => (a, b)
  have hE1_sub : E1 ⊆ H.E := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨a, ha, hp'⟩
    rcases mem_image.mp hp' with ⟨b, hb, rfl⟩
    exact (mem_filter.mp (hN1_sub a ha hb)).2
  let G1 : BipSub G := ⟨H.A, H.B, H.disj, E1, fun p hp => H.sub p (hE1_sub hp)⟩
  have hG1_Ecard : G1.E.card = H.A.card * m ^ 20 := by
    change E1.card = H.A.card * m ^ 20
    rw [card_biUnion]
    · calc
        ∑ a ∈ H.A, ((N1 a).image fun b => (a, b)).card
            = ∑ a ∈ H.A, (N1 a).card :=
              Finset.sum_congr rfl fun a _ =>
                card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        _ = ∑ _a ∈ H.A, m ^ 20 := Finset.sum_congr rfl fun a ha => hN1_card a ha
        _ = H.A.card * m ^ 20 := by rw [Finset.sum_const, smul_eq_mul]
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases mem_image.mp hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hG1_degA : ∀ a ∈ G1.A, (G1.B.filter (fun b => (a, b) ∈ G1.E)).card = m ^ 20 := by
    intro a ha
    have heq : G1.B.filter (fun b => (a, b) ∈ G1.E) = N1 a := by
      ext b
      simp only [G1, E1, mem_filter, mem_biUnion, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨_, a', _, b', hb', rfl, rfl⟩; exact hb'
      · intro hb
        exact ⟨(mem_filter.mp (hN1_sub a ha hb)).1, a, ha, b, hb, rfl, rfl⟩
    rw [heq]
    exact hN1_card a ha
  -- Apply MPS Lemma 2.2 with λ = m^4.
  have hlam1 : 1 ≤ m ^ 4 := by
    have : 1 ≤ m := by omega
    exact one_le_pow₀ this
  rcases twocases G1 (m ^ 4) hlam1 with
      ⟨v, hvB, A', hA', B', hB', hNv, hpos, hdense⟩ |
      ⟨H1, hH1A, hH1B, hH1sub, hH1card, hH1codeg⟩
  · right
    refine ⟨v, hvB, A', hA', B', hB', fun a ha => hE1_sub (hNv a ha), hpos, ?_⟩
    refine le_trans hdense (Nat.mul_le_mul_left 2 (card_le_card fun p hp => ?_))
    simp only [mem_filter] at hp ⊢
    exact ⟨hE1_sub hp.1, hp.2⟩
  · left
    -- Check that H1 satisfies all hypotheses of MPS Lemma 2.3.
    have hH1_AB : H1.B.card ≤ H1.A.card := by rw [hH1A, hH1B]; exact hAB
    have hH1_degA : ∀ a ∈ H1.A, (H1.B.filter (fun b => (a, b) ∈ H1.E)).card ≤ m ^ 20 := by
      intro a ha
      have haG1 : a ∈ G1.A := hH1A ▸ ha
      rw [← hG1_degA a haG1]
      refine card_le_card fun b hb => ?_
      simp only [mem_filter] at hb ⊢
      exact ⟨hH1B ▸ hb.1, hH1sub hb.2⟩
    have hH1_avg : m ^ 15 * (H1.A.card + H1.B.card) ≤ 2 * H1.E.card := by
      have hfactor : m ^ 15 * (m ^ 4 + 1) ≤ m ^ 20 := by
        have h1 : m ^ 4 + 1 ≤ m ^ 5 := by
          have : 1 ≤ m ^ 4 := hlam1
          have : m ^ 5 = m * m ^ 4 := by ring
          nlinarith
        calc
          m ^ 15 * (m ^ 4 + 1) ≤ m ^ 15 * m ^ 5 := Nat.mul_le_mul_left _ h1
          _ = m ^ 20 := by ring
      have hmul : (m ^ 4 + 1) * (m ^ 15 * (H1.A.card + H1.B.card)) ≤
          (m ^ 4 + 1) * (2 * H1.E.card) := by
        calc
          (m ^ 4 + 1) * (m ^ 15 * (H1.A.card + H1.B.card))
              = (m ^ 15 * (m ^ 4 + 1)) * (H1.A.card + H1.B.card) := by ring
          _ ≤ m ^ 20 * (H1.A.card + H1.B.card) := Nat.mul_le_mul_right _ hfactor
          _ ≤ m ^ 20 * (2 * H1.A.card) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (H.A.card * m ^ 20) := by rw [hH1A]; ring
          _ = 2 * G1.E.card := by rw [hG1_Ecard]
          _ ≤ 2 * ((m ^ 4 + 1) * H1.E.card) := Nat.mul_le_mul_left 2 hH1card
          _ = (m ^ 4 + 1) * (2 * H1.E.card) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    obtain ⟨H', hC4, hH'A, hH'B, hH'avg⟩ := prob_c4_free H1 m hm hH1_AB hH1_degA hH1codeg hH1_avg
    have hH'_pos : 0 < H'.A.card + H'.B.card := by
      rw [hH'A, hH'B, hH1A, hH1B]
      exact hne
    exact ⟨H', hC4, hH'_pos, hH'avg⟩

/-- MPS Corollary 2.4 (symmetric form preserving original sides `A` and `B`):
given disjoint `A, B` with `0 < |A| + |B|` and `2 * m^20 * (|A| + |B|) ≤ 2 * e_G(A, B)` (`m ≥ 162`),
either `G` has a `C₄`-free bipartite subgraph of average degree `≥ m^5`, or we can peel a vertex `v`
from either `B` (making `A' ⊆ A ∩ N(v)`, `B' ⊆ B \ {v}`) or `A` (making `A' ⊆ A \ {v}`, `B' ⊆ B ∩ N(v)`)
while retaining average degree `≥ m^4`. -/
lemma cor_step {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B) (m : ℕ) (hm : 162 ≤ m)
    (hne : 0 < A.card + B.card)
    (havg : m ^ 20 * (A.card + B.card) ≤ (BipSub.induced G A B hdisj).E.card) :
    (∃ H' : BipSub G, H'.C4Free ∧ 0 < H'.A.card + H'.B.card ∧
      m ^ 5 * (H'.A.card + H'.B.card) ≤ 2 * H'.E.card) ∨
    (∃ (v : V) (A' B' : Finset V) (hd : Disjoint A' B'),
      ((v ∈ B ∧ A' ⊆ A ∧ B' ⊆ B.erase v ∧ ∀ a ∈ A', G.Adj v a) ∨
       (v ∈ A ∧ A' ⊆ A.erase v ∧ B' ⊆ B ∧ ∀ b ∈ B', G.Adj v b)) ∧
      0 < A'.card + B'.card ∧
      m ^ 4 * (A'.card + B'.card) ≤ 2 * (BipSub.induced G A' B' hd).E.card) := by
  classical
  let H := BipSub.induced G A B hdisj
  have hM1 : 1 ≤ m ^ 20 := one_le_pow₀ (by omega)
  obtain ⟨A₀, hA₀, B₀, hB₀, hpos₀, hdegA₀, hdegB₀⟩ :=
    min_deg_prune H (m ^ 20) hM1 hne havg
  let E₀ := H.E.filter (fun p => p.1 ∈ A₀ ∧ p.2 ∈ B₀)
  have hdisj₀ : Disjoint A₀ B₀ := hdisj.mono hA₀ hB₀
  let H₀ : BipSub G := ⟨A₀, B₀, hdisj₀, E₀, fun p hp =>
    ⟨(mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2, (H.sub p (mem_filter.mp hp).1).2.2⟩⟩
  by_cases hle : B₀.card ≤ A₀.card
  · rcases cor_step_balanced H₀ m hm hpos₀ hle hdegA₀ with hleft | ⟨v, hvB, A', hA', B', hB', hNv, hpos', hdense⟩
    · exact Or.inl hleft
    · right
      have hA'_A : A' ⊆ A := Subset.trans hA' hA₀
      have hB'_B : B' ⊆ B.erase v := Subset.trans hB' (erase_subset_erase v hB₀)
      have hdisj' : Disjoint A' B' := hdisj.mono hA'_A (Subset.trans hB'_B (erase_subset _ _))
      refine ⟨v, A', B', hdisj', Or.inl ⟨hB₀ hvB, hA'_A, hB'_B, fun a ha => (H₀.sub _ (hNv a ha)).2.2.symm⟩,
        hpos', ?_⟩
      refine le_trans hdense (Nat.mul_le_mul_left 2 (card_le_card fun p hp => ?_))
      simp only [BipSub.induced, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.2.1, hp.2.2⟩, (H₀.sub p hp.1).2.2⟩
  · have hle' : A₀.card ≤ B₀.card := by omega
    have hdegB_swap : ∀ b ∈ H₀.swap.A, m ^ 20 ≤ (H₀.swap.B.filter (fun a => (b, a) ∈ H₀.swap.E)).card := by
      intro b hb
      have heq : H₀.swap.B.filter (fun a => (b, a) ∈ H₀.swap.E) = A₀.filter (fun a => (a, b) ∈ E₀) := by
        ext a
        simp only [BipSub.swap, H₀, mem_filter, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨ha, x, y, hxy, rfl, rfl⟩; exact ⟨ha, hxy⟩
        · rintro ⟨ha, hab⟩; exact ⟨ha, a, b, hab, rfl, rfl⟩
      rw [heq]
      exact hdegB₀ b hb
    rcases cor_step_balanced H₀.swap m hm (by change 0 < B₀.card + A₀.card; omega) hle' hdegB_swap with
        hleft | ⟨v, hvA, B', hB', A', hA', hNv, hpos', hdense⟩
    · exact Or.inl hleft
    · right
      have hA'_A : A' ⊆ A.erase v := Subset.trans hA' (erase_subset_erase v hA₀)
      have hB'_B : B' ⊆ B := Subset.trans hB' hB₀
      have hdisj' : Disjoint A' B' := hdisj.mono (Subset.trans hA'_A (erase_subset _ _)) hB'_B
      have hcard_swap : (H₀.swap.E.filter (fun p => p.1 ∈ B' ∧ p.2 ∈ A')).card ≤
          (BipSub.induced G A' B' hdisj').E.card := by
        have hbij : (H₀.swap.E.filter (fun p => p.1 ∈ B' ∧ p.2 ∈ A')).card =
            ((H₀.swap.E.filter (fun p => p.1 ∈ B' ∧ p.2 ∈ A')).image Prod.swap).card :=
          (card_image_of_injective _ Prod.swap_injective).symm
        rw [hbij]
        refine card_le_card fun p hp => ?_
        rcases mem_image.mp hp with ⟨q, hq, rfl⟩
        simp only [mem_filter] at hq
        simp only [BipSub.induced, mem_filter, mem_product]
        exact ⟨⟨hq.2.2, hq.2.1⟩, (H₀.swap.sub q hq.1).2.2.symm⟩
      refine ⟨v, A', B', hdisj', Or.inr ⟨hA₀ hvA, hA'_A, hB'_B, fun b hb => (H₀.swap.sub _ (hNv b hb)).2.2.symm⟩,
        by omega, ?_⟩
      have : A'.card + B'.card = B'.card + A'.card := add_comm _ _
      rw [this]
      exact le_trans hdense (Nat.mul_le_mul_left 2 hcard_swap)

/-! ### Part 7: Iterated Biclique Extraction and Main Solution -/

/-- Explicit integer degree tower: `tower base 0 = base`, `tower base (r + 1) = 2 * (tower base r)^20`. -/
def degTower (base : ℕ) : ℕ → ℕ
  | 0 => base
  | r + 1 => 2 * (degTower base r) ^ 20

lemma degTower_ge_base (base : ℕ) (hb : 1 ≤ base) : ∀ r, base ≤ degTower base r
  | 0 => le_refl _
  | r + 1 => by
    have ih := degTower_ge_base base hb r
    have h1 : 1 ≤ degTower base r := le_trans hb ih
    have hpow : degTower base r ≤ (degTower base r) ^ 20 := by
      calc degTower base r = (degTower base r) ^ 1 := (pow_one _).symm
        _ ≤ (degTower base r) ^ 20 := Nat.pow_le_pow_right h1 (by omega)
    dsimp only [degTower]
    omega

/-- Induction on the number of peeled common-neighbor vertices `i ≤ R`. -/
lemma iter_peel {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (base R : ℕ) (hbase : 162 ≤ base)
    (A₀ B₀ : Finset V) (hdisj₀ : Disjoint A₀ B₀)
    (hne₀ : 0 < A₀.card + B₀.card)
    (havg₀ : degTower base R * (A₀.card + B₀.card) ≤ 2 * (BipSub.induced G A₀ B₀ hdisj₀).E.card) :
    ∀ i ≤ R,
      (∃ H' : BipSub G, H'.C4Free ∧ 0 < H'.A.card + H'.B.card ∧
        base * (H'.A.card + H'.B.card) ≤ 2 * H'.E.card) ∨
      (∃ (U W A B : Finset V) (hAB : Disjoint A B),
        Disjoint U A ∧ Disjoint U B ∧ Disjoint W A ∧ Disjoint W B ∧ Disjoint U W ∧
        U.card + W.card = i ∧
        (∀ u ∈ U, ∀ a ∈ A, G.Adj u a) ∧
        (∀ w ∈ W, ∀ b ∈ B, G.Adj w b) ∧
        0 < A.card + B.card ∧
        degTower base (R - i) * (A.card + B.card) ≤ 2 * (BipSub.induced G A B hAB).E.card) := by
  intro i
  induction i with
  | zero =>
    intro _
    right
    refine ⟨∅, ∅, A₀, B₀, hdisj₀, disjoint_empty_left _, disjoint_empty_left _, disjoint_empty_left _,
      disjoint_empty_left _, disjoint_empty_left _, by simp, fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim, hne₀, by simpa using havg₀⟩
  | succ i ih =>
    intro hiR
    rcases ih (by omega) with hleft |
      ⟨U, W, A, B, hAB, hUA, hUB, hWA, hWB, hUW, hcard, hUadj, hWadj, hne, havg⟩
    · exact Or.inl hleft
    · have hsub_eq : R - i = (R - (i + 1)) + 1 := by omega
      rw [hsub_eq] at havg
      dsimp only [degTower] at havg
      let m := degTower base (R - (i + 1))
      have hm_ge : base ≤ m := degTower_ge_base base (by omega) _
      have hm162 : 162 ≤ m := le_trans hbase hm_ge
      have havg' : m ^ 20 * (A.card + B.card) ≤ (BipSub.induced G A B hAB).E.card := by
        change 2 * m ^ 20 * (A.card + B.card) ≤ 2 * (BipSub.induced G A B hAB).E.card at havg
        rw [mul_assoc] at havg
        exact Nat.le_of_mul_le_mul_left havg (by omega)
      rcases cor_step G A B hAB m hm162 hne havg' with
          ⟨H', hC4, hpos', havgH'⟩ | ⟨v, A', B', hA'B', hcases, hpos', havg'⟩
      · left
        have hbase_le : base ≤ m ^ 5 := by
          have hm1 : 1 ≤ m := by omega
          calc base ≤ m := hm_ge
            _ = m ^ 1 := (pow_one _).symm
            _ ≤ m ^ 5 := Nat.pow_le_pow_right hm1 (by omega)
        exact ⟨H', hC4, hpos', le_trans (Nat.mul_le_mul_right _ hbase_le) havgH'⟩
      · right
        have hm_le_m4 : m ≤ m ^ 4 := by
          have hm1 : 1 ≤ m := by omega
          calc m = m ^ 1 := (pow_one _).symm
            _ ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by omega)
        have havg_next : degTower base (R - (i + 1)) * (A'.card + B'.card) ≤
            2 * (BipSub.induced G A' B' hA'B').E.card :=
          le_trans (Nat.mul_le_mul_right _ hm_le_m4) havg'
        rcases hcases with ⟨hvB, hA'sub, hB'sub, hvadj⟩ | ⟨hvA, hA'sub, hB'sub, hvadj⟩
        · have hv_not_U : v ∉ U := Finset.disjoint_right.mp hUB hvB
          have hv_not_W : v ∉ W := Finset.disjoint_right.mp hWB hvB
          have hv_not_A' : v ∉ A' := fun h => Finset.disjoint_right.mp hAB hvB (hA'sub h)
          have hv_not_B' : v ∉ B' := fun h => (mem_erase.mp (hB'sub h)).1 rfl
          have hB'subB : B' ⊆ B := Subset.trans hB'sub (erase_subset _ _)
          refine ⟨insert v U, W, A', B', hA'B',
            disjoint_insert_left.mpr ⟨hv_not_A', hUA.mono_right hA'sub⟩,
            disjoint_insert_left.mpr ⟨hv_not_B', hUB.mono_right hB'subB⟩,
            hWA.mono_right hA'sub, hWB.mono_right hB'subB,
            disjoint_insert_left.mpr ⟨hv_not_W, hUW⟩, ?_, ?_, ?_, hpos', havg_next⟩
          · rw [card_insert_of_notMem hv_not_U]; omega
          · intro u hu a ha
            rcases mem_insert.mp hu with rfl | hu'
            · exact hvadj a ha
            · exact hUadj u hu' a (hA'sub ha)
          · intro w hw b hb
            exact hWadj w hw b (hB'subB hb)
        · have hv_not_U : v ∉ U := Finset.disjoint_right.mp hUA hvA
          have hv_not_W : v ∉ W := Finset.disjoint_right.mp hWA hvA
          have hv_not_A' : v ∉ A' := fun h => (mem_erase.mp (hA'sub h)).1 rfl
          have hv_not_B' : v ∉ B' := fun h => Finset.disjoint_left.mp hAB hvA (hB'sub h)
          have hA'subA : A' ⊆ A := Subset.trans hA'sub (erase_subset _ _)
          refine ⟨U, insert v W, A', B', hA'B',
            hUA.mono_right hA'subA, hUB.mono_right hB'sub,
            disjoint_insert_left.mpr ⟨hv_not_A', hWA.mono_right hA'subA⟩,
            disjoint_insert_left.mpr ⟨hv_not_B', hWB.mono_right hB'sub⟩,
            disjoint_insert_right.mpr ⟨hv_not_U, hUW⟩, ?_, ?_, ?_, hpos', havg_next⟩
          · rw [card_insert_of_notMem hv_not_W]; omega
          · intro u hu a ha
            exact hUadj u hu a (hA'subA ha)
          · intro w hw b hb
            rcases mem_insert.mp hw with rfl | hw'
            · exact hvadj b hb
            · exact hWadj w hw' b (hB'sub hb)

end C4FreeAvgDeg

open C4FreeAvgDeg

theorem OMA.solution :
    OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R2.H1 := by
  intro k hk
  obtain ⟨q, hkq, hqprime⟩ := Nat.exists_infinite_primes k
  have : Fact q.Prime := ⟨hqprime⟩
  let s : ℕ := q ^ 2
  let base : ℕ := max (max 162 k) (2 * s)
  let d : ℕ := 2 * degTower base (2 * s)
  refine ⟨d, ?_⟩
  intro V _ G havg
  classical
  have hbase162 : 162 ≤ base := le_trans (le_max_left _ _) (le_max_left _ _)
  have hbasek : k ≤ base := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbase2s : 2 * s ≤ base := le_max_right _ _
  have hd_pos : 0 < d := by
    have : base ≤ degTower base (2 * s) := degTower_ge_base base (by omega) _
    dsimp only [d]
    omega
  have hV_pos : 0 < Fintype.card V := by
    by_contra h0
    have hcard0 : Fintype.card V = 0 := by omega
    rw [hcard0, Nat.cast_zero, div_zero] at havg
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    linarith
  have hG_nat : d * Fintype.card V ≤ 2 * G.edgeSet.ncard := by
    have hV_posR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV_pos
    rw [le_div_iff₀ hV_posR] at havg
    exact_mod_cast havg
  obtain ⟨G₀, hG₀_card, hG₀_edges⟩ := exists_bipSub_half_edges G
  have hG₀_pos : 0 < G₀.A.card + G₀.B.card := by omega
  have hG₀_avg : degTower base (2 * s) * (G₀.A.card + G₀.B.card) ≤ 2 * G₀.E.card := by
    dsimp only [d] at hG_nat
    rw [hG₀_card]
    rw [mul_assoc] at hG_nat
    omega
  -- Note G₀ is already the induced subgraph on G₀.A, G₀.B, so induced has at least as many edges.
  have hG₀_ind : degTower base (2 * s) * (G₀.A.card + G₀.B.card) ≤
      2 * (BipSub.induced G G₀.A G₀.B G₀.disj).E.card := by
    refine le_trans hG₀_avg (Nat.mul_le_mul_left 2 (Finset.card_le_card fun p hp => ?_))
    simp only [BipSub.induced, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨(G₀.sub p hp).1, (G₀.sub p hp).2.1⟩, (G₀.sub p hp).2.2⟩
  rcases iter_peel G base (2 * s) hbase162 G₀.A G₀.B G₀.disj hG₀_pos hG₀_ind (2 * s) (le_refl _) with
      ⟨H', hC4, hpos', havg'⟩ |
      ⟨U, W, A, B, hAB, hUA, _, _, hWB, _, hUW_card, hUadj, hWadj, hne, havg_end⟩
  · exact H'.to_goal k hC4 hpos' (le_trans (Nat.mul_le_mul_right _ hbasek) havg')
  · -- At step 2*s, degTower base 0 = base ≥ 2*s, so both |A| ≥ s and |B| ≥ s.
    rw [Nat.sub_self] at havg_end
    dsimp only [degTower] at havg_end
    have hE_le : (BipSub.induced G A B hAB).E.card ≤ A.card * B.card := by
      calc
        (BipSub.induced G A B hAB).E.card ≤ (A ×ˢ B).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = A.card * B.card := Finset.card_product A B
    have h2s_le : 2 * s * (A.card + B.card) ≤ 2 * (A.card * B.card) :=
      le_trans (Nat.mul_le_mul_right _ hbase2s) (le_trans havg_end (Nat.mul_le_mul_left 2 hE_le))
    have hs_pos : 0 < s := by
      have : 0 < q := hqprime.pos
      positivity
    have hA_ge_s : s ≤ A.card := by
      by_contra hlt
      push Not at hlt
      have hB_pos : 0 < B.card := by
        by_contra hB0
        have hB0' : B.card = 0 := by omega
        rw [hB0', mul_zero, add_zero] at h2s_le
        have hA_pos : 0 < A.card := by omega
        have : 0 < 2 * s * A.card := by positivity
        omega
      have : A.card * B.card < s * B.card := Nat.mul_lt_mul_of_pos_right hlt hB_pos
      nlinarith
    have hB_ge_s : s ≤ B.card := by
      by_contra hlt
      push Not at hlt
      have hA_pos : 0 < A.card := by omega
      have : A.card * B.card < A.card * s := Nat.mul_lt_mul_of_pos_left hlt hA_pos
      nlinarith
    by_cases hUs : s ≤ U.card
    · obtain ⟨H', hC4, hpos', havg'⟩ := c4Free_of_biclique G q U A hUA hUs hA_ge_s hUadj
      exact H'.to_goal k hC4 hpos' (le_trans (Nat.mul_le_mul_right _ hkq) havg')
    · have hWs : s ≤ W.card := by omega
      obtain ⟨H', hC4, hpos', havg'⟩ := c4Free_of_biclique G q W B hWB hWs hB_ge_s hWadj
      exact H'.to_goal k hC4 hpos' (le_trans (Nat.mul_le_mul_right _ hkq) havg')
